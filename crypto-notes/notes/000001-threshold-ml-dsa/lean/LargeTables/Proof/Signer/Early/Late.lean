import LargeTables.Proof.Signer.Early.Defs

/-! # From the late game to the chained game -/
noncomputable section
namespace LargeTables.Signer.Chain
open MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal redraw redraw_redraw redraw_comm)
open scoped ENNReal
variable {F : Form} {p : Profile} {s s' : Seen F p} {test : Test F}

theorem mem_left {e : Entry p.base} {x c} (h : (x, c) ∈ left e) : ∃ i : ℕ, e.list.positions[i]? = some x ∧ e.picks[i]? = some c := by
  obtain ⟨i, h⟩ := List.mem_iff_getElem?.1 (List.mem_of_mem_drop h)
  exact ⟨i, List.getElem?_zip_eq_some.1 h⟩
theorem left_at {e : Entry p.base} {i x c} (l : e.asked ≤ i) (a : e.list.positions[i]? = some x) (b : e.picks[i]? = some c) :
    (left e)[i - e.asked]? = some (x, c) := by
  rw [left, List.getElem?_drop, Nat.add_sub_cancel' l]; exact List.getElem?_zip_eq_some.2 ⟨a, b⟩
theorem post_eq {n : Name} (hl : s'.lists n = s.lists n) (h : ∀ e, s.lists n = some e → e.passed = none → ∀ x ∈ e.list.positions,
    s'.masks x.kit = s.masks x.kit ∧ s'.covers x.attempt = s.covers x.attempt ∧ s'.faces x.kit = s.faces x.kit ∧
    s'.commits x.attempt = s.commits x.attempt) : post s' test n = post s test n := by
  rw [post, post, hl]
  cases y : s.lists n with
  | none => rfl
  | some e =>
    simp only [Option.elim_some]
    split_ifs with np
    · refine chain_congr fun x c m => ?_
      obtain ⟨i, a, -⟩ := mem_left m
      obtain ⟨a, b, c, d⟩ := h e y np x (List.mem_of_getElem? a)
      exact ⟨by rw [maskLaw, maskLaw, a], funext fun D => by simp only [testAt, Seen.cover, Seen.face, Seen.commit, b, c, d]⟩
    · rfl

/-- The number `D` of one position may be drawn first. -/
theorem chain_mask {law : Position → Chal → PMF F.M} {tst} {law' : F.M → Position → Chal → PMF F.M} {x c} (hl : law x c = unif F.M)
    (h' : ∀ D, law' D x c = .pure D) (l : List (Position × Option Chal)) (j : ℕ) (hj : l[j]? = some (x, some c))
    (others : ∀ D (i : ℕ) y c', l[i]? = some (y, some c') → i ≠ j → law' D y c' = law y c') (f : F.M → List (Cell F) → ℝ≥0∞) :
    mean (chain law tst l) (fun m => mean (unif F.M) fun D => f (m[j]?.elim D (·.1)) m) =
      mean (unif F.M) fun D => mean (chain (law' D) tst l) (f D) := by
  induction l generalizing j f with
  | nil => simp at hj
  | cons y l ih =>
    obtain ⟨y, _ | c'⟩ := y
    · simp [chain]
    rcases j with _ | j
    · obtain ⟨rfl, rfl⟩ : y = x ∧ c' = c := by simpa using hj
      have e (D) : chain (law' D) tst l = chain law tst l := chain_congr fun y c' m => by
        obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
        exact ⟨others D (i + 1) y c' m (by omega), rfl⟩
      simp only [chain, hl, h', e, mean_bind, mean_pure]
      refine congrArg _ (funext fun D => congrArg _ (funext fun z => ?_))
      split_ifs <;> simp
    · simp only [chain, fun D => others D 0 y c' rfl (by omega), mean_bind]
      rw [mean_comm (unif F.M)]
      refine congrArg _ (funext fun D₀ => ?_)
      rw [mean_comm (unif F.M)]
      refine congrArg _ (funext fun z => ?_)
      split_ifs
      · simpa using ih j hj (fun D i y c' m n => others D (i + 1) y c' m (by omega)) fun D m => f D ((D₀, z) :: m)
      · simp

variable (test) in
/-- The cells have their distribution, given the record. -/
def Given (s : Seen F p) (μ : PMF (Seen F p × Cells F)) : Prop :=
  Sound s ∧ ∃ ν : PMF (Cells F), μ = ν.map (s, ·) ∧ ∀ n, redraw n (post s test n) ν = ν
theorem Given.next {ν : PMF (Cells F)} (hν : ∀ n, redraw n (post s test n) ν = ν) (h : Sound s') (n : Name)
    (others : ∀ n', n' ≠ n → post s' test n' = post s test n') {g : ℝ≥0∞} {G : Seen F p × Cells F → ℝ≥0∞}
    (le : ∀ μ', Given test s' μ' → g ≤ mean μ' G) : g ≤ mean ν fun m => mean (post s' test n) fun c => G (s', update m n c) := by
  refine (le _ ⟨h, redraw n (post s' test n) ν, rfl, fun n' => ?_⟩).trans_eq (by simp only [redraw, mean_map, mean_bind]; congr!)
  by_cases e : n' = n
  · rw [e, redraw_redraw]
  · rw [others n' e, redraw_comm e, hν]

theorem mask_key (h : Sound s) {a κ c e i} (mk : s.masks κ = none) (w : s.At a κ e i) (f : F.M → List (Cell F) → ℝ≥0∞) :
    mean (post s test e.list.coin) (fun m => mean (unif F.M) fun D =>
        f ((if e.picks[i]? = some (some c) then m[i - e.asked]? else none).elim D (·.1)) m) =
      mean (unif F.M) fun D => mean (post (s.note (.mask a κ c) D) test e.list.coin) (f D) := by
  obtain ⟨-, hl, x, hx, rfl, rfl⟩ := w
  obtain ⟨-, -, nk, -, -, -, u⟩ := h.entry _ e hl
  have law (D y c') : maskLaw (s.note (.mask x.attempt x.kit c) D) y c' = if y.kit = x.kit then
      (if x.attempt = y.attempt ∧ c = c' then .pure D else unif F.M) else maskLaw s y c' := by
    simp only [maskLaw, Seen.note, Seen.after, update_apply]; split_ifs <;> simp [*]
  have law₀ (y c') (z : y.kit = x.kit) : maskLaw s y c' = unif F.M := by rw [maskLaw, z, mk]; rfl
  have ps (D) : post (s.note (.mask x.attempt x.kit c) D) test e.list.coin = if e.passed = none then
      chain (maskLaw (s.note (.mask x.attempt x.kit c) D)) (testAt s test) (left e) else .pure [] := by
    rw [post, show (s.note (.mask x.attempt x.kit c) D).lists = s.lists from rfl, hl]; rfl
  simp only [ps]
  rw [post, hl, Option.elim_some]
  by_cases np : e.passed = none
  · simp only [if_pos np]
    by_cases pk : e.picks[i]? = some (some c)
    · simp only [if_pos pk]
      have le : e.asked ≤ i := not_lt.1 fun l => (u i x hx).2 l mk
      refine chain_mask (law₀ x c rfl) (fun D => by rw [law]; simp) _ _ (left_at le hx pk) (fun D j y c' m n => ?_) f
      rw [left, List.getElem?_drop, List.getElem?_zip_eq_some] at m
      rw [law, if_neg fun z => n (by have := same_place nk m.1 hx z; omega)]
    · simp only [if_neg pk, Option.elim_none]
      rw [mean_comm]
      refine congrArg _ (funext fun D => congrArg (mean · _) (chain_congr fun y c' m => ⟨?_, rfl⟩))
      obtain ⟨j, a, b⟩ := mem_left m
      rw [law]
      split_ifs with z t
      · exact absurd (same_place nk a hx z ▸ t.2 ▸ b) pk
      · exact law₀ y c' z
      · rfl
  · simp [if_neg np]

theorem verdict_key {k a κ c D e} (mk : s.masks κ = some (a, c, D)) (w : s.At a κ e e.asked) (np : e.passed = none)
    (pk : e.picks[e.asked]? = some (some c)) (f : Option (Vec 5 Fq) → List (Cell F) → ℝ≥0∞) :
    mean (post s test e.list.coin) (fun m => mean (s.finish k a c (m[0]?.bind (·.2))) fun z => f z m.tail) =
      mean (test (s.cover a) (s.face κ) c D (s.commit a).1) fun y => mean (s.finish k a c y) fun z =>
        mean (post (s.note (.verdict a κ c D) z) test e.list.coin) (f z) := by
  obtain ⟨hm, hl, x, hx, rfl, rfl⟩ := w
  have ps (z) : post (s.note (.verdict x.attempt x.kit c D) z) test e.list.coin = if z = none then
      chain (maskLaw s) (testAt s test) ((e.list.positions.zip e.picks).drop (e.asked + 1)) else .pure [] := by
    simp only [post, Seen.note, Seen.after, hm, hl, Option.map_some, if_true, Option.elim_some, Option.map_eq_none_iff]; rfl
  have le : left e = (x, some c) :: (e.list.positions.zip e.picks).drop (e.asked + 1) := by
    obtain ⟨b, y⟩ := List.getElem?_eq_some_iff.1 (List.getElem?_zip_eq_some.2 ⟨hx, pk⟩ : (e.list.positions.zip e.picks)[e.asked]? = some (x, some c))
    rw [left, List.drop_eq_getElem_cons b, y]
  simp only [ps]
  rw [post, hl, Option.elim_some, if_pos np, le]
  simp only [chain, maskLaw, mk, Option.elim_some, and_self, if_true, mean_bind, mean_pure, testAt]
  refine congrArg _ (funext fun y => ?_)
  cases y <;> simp [Seen.finish]

variable {N : Counts} {ball : Seed → Out} {k : Public}
theorem given_step (x : Use F p) (s : Seen F p) (μ) (h : Given test s μ) (hx : s.Allows N x) (g : x.Shown → Seen F p → ℝ≥0∞)
    (G : x.Shown → Seen F p × Cells F → ℝ≥0∞) (le : ∀ r s' μ', Given test s' μ' → g r s' ≤ mean μ' (G r)) :
    mean (lateAnswer ball k test x s) (fun r => r.2.elim 0 (g r.1)) ≤ mean μ fun t => mean (answer test ball k x t) fun r => r.2.elim 0 (G r.1) := by
  obtain ⟨h, ν, rfl, hν⟩ := h
  rw [mean_map]
  have plain (law : PMF x.Reply) (e : lateAnswer ball k test x s = law.map fun r => ((r, []), some (s.note x r)))
      (e' : ∀ m, answer test ball k x (s, m) = (lateAnswer ball k test x s).map fun r => (r.1, r.2.map (·, m)))
      (no : ∀ l, x ≠ .complete l) (same : ∀ r n, post (s.note x r) test n = post s test n) :
      mean (lateAnswer ball k test x s) (fun r => r.2.elim 0 (g r.1)) ≤
        mean ν fun m => mean (answer test ball k x (s, m)) fun r => r.2.elim 0 (G r.1) := by
    simp only [e', e, mean_map, Option.elim_some, Option.map_some]
    rw [mean_comm]
    exact mean_mono _ fun r _ => (le _ _ _ ⟨h.note hx.1 r [] fun l t => (no l t).elim, ν, rfl, fun n => by rw [same, hν]⟩).trans_eq (mean_map ..)
  cases x with
  | key | coin | plus => exact plain _ rfl (fun _ => rfl) nofun fun _ _ => rfl
  | nonce a v =>
    refine plain _ rfl (fun _ => rfl) nofun fun r n => post_eq rfl fun e y _ x m => ⟨rfl, update_of_ne (fun z => ?_) .., rfl, rfl⟩
    exact h.covered _ ((h.entry n e y).2.2.2.2.1 x m).1 (z ▸ hx.1)
  | kit κ v =>
    refine plain _ rfl (fun _ => rfl) nofun fun r n => post_eq rfl fun e y _ x m => ⟨rfl, rfl, update_of_ne (fun z => ?_) .., rfl⟩
    exact ((h.entry n e y).2.2.2.2.1 x m).2 (z ▸ hx.1)
  | commit a v =>
    refine plain _ rfl (fun _ => rfl) nofun fun r n => post_eq rfl fun e y _ x m => ⟨rfl, rfl, rfl, update_of_ne (fun z => ?_) ..⟩
    exact ((h.entry n e y).2.2.2.2.1 x m).1 (z ▸ hx.1.2.1)
  | complete l =>
    simp only [answer, lateAnswer, mean_bind, mean_bind']
    rw [mean_comm]
    refine mean_mono _ fun κ _ => ?_
    split_ifs
    · simp
    simp only [mean_map', Option.elim_some, mean_map]
    rw [mean_comm]
    exact mean_mono _ fun w hw => Given.next hν (h.note hx.1 κ w.2 fun _ t => by cases t; exact length_openAll ball _ _ _ w hw) l.coin
      (fun n t => post_eq (update_of_ne t ..) fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) (le _ _)
  | mask a κ c =>
    obtain ⟨-, mk, e, i, w⟩ := hx.1
    rw [mean_redraw (hν e.list.coin)]
    simp only [answer, lateAnswer, mean_map, mean_map', Option.elim_some, cellOf, w.1, w.2.1, Option.bind_some, update_self]
    refine le_trans ?_ (mean_mono _ fun m _ => (mask_key (test := test) (c := c) h mk w
      fun D t => G (D, []) (s.note (.mask a κ c) D, update m e.list.coin t)).ge)
    rw [mean_comm]
    refine mean_mono _ fun D _ => Given.next hν (h.note hx.1 D [] nofun) _
      (fun n t => post_eq rfl fun e' y np x m => ⟨update_of_ne (fun z => t ?_) .., rfl, rfl, rfl⟩) (le _ _)
    obtain ⟨j, m⟩ := List.mem_iff_getElem?.1 m
    have := ((h.entry n e' y).2.2.2.2.2.2 j x m).1 np
    rw [z, w.1] at this
    exact (Prod.mk.inj (Option.some.inj this)).1.symm
  | verdict a κ c D =>
    obtain ⟨mk, e, w, np, pk⟩ := hx.1
    rw [mean_redraw (hν e.list.coin)]
    have up (m : Cells F) (t) : (fun n => if e.list.coin = n then (update m e.list.coin t n).tail else update m e.list.coin t n) =
        update m e.list.coin t.tail := funext fun n => by simp only [update_apply]; grind
    simp only [answer, lateAnswer, mean_map, mean_map', mean_bind', Option.elim_some, cellOf, w.1, w.2.1, Option.bind_some, update_self, if_pos pk,
      Nat.sub_self, Option.map_some, Option.some.injEq, up]
    refine le_trans ?_ (mean_mono _ fun m _ => (verdict_key (test := test) (k := k) mk w np pk
      fun z t => G (z, []) (s.note (.verdict a κ c D) z, update m e.list.coin t)).ge)
    rw [mean_comm]
    refine mean_mono _ fun y _ => ?_
    rw [mean_comm]
    refine mean_mono _ fun z _ => Given.next hν (h.note hx.1 z [] nofun) _ (fun n t => post_eq ?_ fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) (le _ _)
    simp only [Seen.note, Seen.after, w.1, Option.map_some, Option.some.injEq, if_neg t.symm]

theorem late_le (D : Prog (Use F p) Use.Shown Prop) :
    value (late N ball k test) D (some {}) ≤ value (chained test N ball k) D (some ({}, fun _ => [])) := by
  have := couple (no := fun x => (x.refuse, [])) (no' := fun x => (x.refuse, [])) (ok' := fun x (t : Seen F p × Cells F) => t.1.Allows N x) (Given test)
    (fun x s μ ⟨_, ν, e, _⟩ hx t ht => by
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ ht); exact hx)
    (given_step (N := N) (ball := ball) (k := k)) D {} (.pure ({}, fun _ => []))
    ⟨⟨nofun, nofun, nofun⟩, .pure fun _ => [], (PMF.pure_map ..).symm, fun n => MoulinCores.redraw_pure n fun _ => []⟩
  rwa [mean_pure] at this

end LargeTables.Signer.Chain
