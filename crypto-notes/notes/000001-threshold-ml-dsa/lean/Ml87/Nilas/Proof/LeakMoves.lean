import Ml87.Nilas.Proof.LeakRel
-- A copy of `Nilas.Proof.LeakMoves` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Offers, corruptions and Leaks through `spread`, and the end of the run -/
noncomputable section
namespace Nilas.Leak
open Common ShortLived Classical Function Nilas.Plan Nilas.Split
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) (a : Rho × Mat)
  {K : List (I.PK × I.SK)} {U : ℕ} {g : Seen P I} {s : Kept P I} {t : State P I}

theorem answers_corrupt (K) {g : State P I} {p k} (h : g.keys[p]? = some k) : answers γ a K (.corrupt p) g =
    .pure (some (k.2, (List.range g.next).filterMap fun ℓ => (g.runs ℓ).filter (·.p = p)), { g with corrupt := p :: g.corrupt }) := by
  simp only [answers, Nilas.host, h]; rfl
theorem answers_nobody (K) {g : State P I} {p} (h : g.keys[p]? = none) : answers γ a K (.corrupt p) g = .pure (none, g) := by
  simp only [answers, Nilas.host, h]; rfl
/-- A number below holds one run. -/
theorem head_run {n ℓ p : ℕ} {t : State P I} {r} (hp : p < n) (e : t.runs ℓ = some r) (er : r.p = number n ℓ p) (lt : ℓ < t.next)
    (own : ∀ ℓ r, t.runs ℓ = some r → ∃ p < n, r.p = number n ℓ p) :
    ((List.range t.next).filterMap fun m => (t.runs m).filter (·.p = number n ℓ p)).head? = some r := by
  have mem : r ∈ (List.range t.next).filterMap fun m => (t.runs m).filter (·.p = number n ℓ p) :=
    List.mem_filterMap.2 ⟨ℓ, List.mem_range.2 lt, by simp [e, Option.filter, er]⟩
  cases hl : (List.range t.next).filterMap fun m => (t.runs m).filter (·.p = number n ℓ p) with
  | nil => rw [hl] at mem; cases mem
  | cons y l =>
    obtain ⟨m, -, hm⟩ := List.mem_filterMap.1 (hl ▸ List.mem_cons_self : y ∈ _)
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hm
    obtain ⟨q, hq, eq⟩ := own m y h1
    obtain ⟨rfl, -⟩ := number_inj hq hp (eq.symm.trans (of_decide_eq_true h2))
    rw [e] at h1; cases h1; rfl
/-- The runs of a list are taken over. -/
theorem law_fold (h : Rel K U g s t) : ∀ (l : List (ℕ × ℕ)) (G : State P I) (c : List ℕ), (∀ e ∈ l, e ∈ s.2) →
    lawWith (answers γ a (copies U K)) (l.foldlM (fun (g : State P I) e => (do
      let r ← call (Move.corrupt (K.length * (e.1 + 1) + e.2))
      pure { g with runs := update g.runs e.1 ((r.bind (·.2.head?)).map fun r => { r with p := e.2 }) } : Below P I _)) G)
      { t with corrupt := c } = .pure ({ G with runs := fun ℓ => if ℓ ∈ l.map (·.1) then g.1.runs ℓ else G.runs ℓ },
        { t with corrupt := (l.map fun e => number K.length e.1 e.2).reverse ++ c })
  | [], G, c, _ => by simp [List.foldlM]
  | e :: l, G, c, sub => by
    obtain ⟨k1, r, k2, k3⟩ := h.listed e (sub e List.mem_cons_self)
    obtain ⟨n1, n2⟩ := h.numbered _ r k2
    obtain ⟨-, -, f3, -⟩ := h.free _ r k1 k2
    rw [k3] at n2 f3
    have key : ({ t with corrupt := c } : State P I).keys[K.length * (e.1 + 1) + e.2]? = some K[e.2] := by
      show t.keys[_]? = _
      rw [h.below, copies_get K n2 U _ (n1.trans_le h.le), List.getElem?_eq_getElem n2]
    have hd := head_run (t := t) n2 f3 rfl (h.next' ▸ n1) h.own
    rw [List.foldlM_cons, lawWith_seq, lawWith_call_seq, answers_corrupt γ a _ key, PMF.pure_bind, lawWith_pure, PMF.pure_bind]
    refine (law_fold h l _ _ fun x hx => sub x (List.mem_cons_of_mem _ hx)).trans ?_
    simp only [Option.bind_some, hd, Option.map_some, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 3
    funext ℓ
    by_cases c1 : ℓ ∈ l.map (·.1)
    · simp only [List.mem_cons, c1, or_true, if_true]
    · by_cases c2 : ℓ = e.1
      · subst c2; simp only [c1, if_false, update_self, List.mem_cons, true_or, if_true, k2, ← k3]
      · simp only [c1, if_false, update_of_ne c2, List.mem_cons, c2, or_false]
/-- What `spread` keeps, and the state below, after the picked runs are taken over. -/
def tookKept (g : Seen P I) (pick : ℕ × ℕ → Bool) (s : Kept P I) : Kept P I :=
  ({ s.1 with runs := fun ℓ => if ℓ ∈ (s.2.filter pick).map (·.1) then g.1.runs ℓ else s.1.runs ℓ }, s.2.filter (!pick ·))
def tookBelow (n : ℕ) (pick : ℕ × ℕ → Bool) (s : Kept P I) (t : State P I) : State P I :=
  { t with corrupt := ((s.2.filter pick).map fun e => number n e.1 e.2).reverse ++ t.corrupt }
theorem law_takeOver (h : Rel K U g s t) (pick) : lawWith (answers γ a (copies U K)) (takeOver P I K.length pick s) t =
    .pure (tookKept g pick s, tookBelow K.length pick s t) := by
  rw [takeOver, lawWith_seq, law_fold γ a h _ s.1 t.corrupt fun e he => (List.mem_filter.1 he).1, PMF.pure_bind]; rfl
theorem Rel.take (h : Rel K U g s t) (pick : ℕ × ℕ → Bool) (c l : List ℕ) (hc : ∀ q ∈ g.1.corrupt, q ∈ c) (hl : ∀ ℓ ∈ g.2, ℓ ∈ l)
    (yes : ∀ e ∈ s.2, pick e → e.1 ∈ l ∨ e.2 ∈ c) (no : ∀ e ∈ s.2, ¬ pick e → e.2 ∉ c) :
    Rel K U ({ g.1 with corrupt := c }, l) ({ (tookKept g pick s).1 with corrupt := c }, (tookKept g pick s).2)
      (tookBelow K.length pick s t) := by
  have one {ℓ p p'} (m : (ℓ, p) ∈ s.2) (m' : (ℓ, p') ∈ s.2) : p = p' := by
    obtain ⟨-, r, e, rfl⟩ := h.listed _ m
    obtain ⟨-, r', e', rfl⟩ := h.listed _ m'
    rw [e] at e'; cases e'; rfl
  refine ⟨h.keys, h.kept, h.below, rfl, h.next, h.next', h.le, h.numbered, fun ℓ r e => ?_, h.absent, fun ℓ r e eg => ?_,
    fun x hx => ?_, h.own, fun j hj => ?_, h.log⟩
  all_goals simp only [tookKept, tookBelow] at *
  · split_ifs at e with m
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
      obtain ⟨m1, m2⟩ := List.mem_filter.1 hx
      obtain ⟨-, r', e', hp⟩ := h.listed x m1
      rw [e] at e'; cases e'
      exact ⟨e, hp ▸ yes x m1 m2⟩
    · exact ⟨(h.taken ℓ r e).1, (h.taken ℓ r e).2.imp (hl _) (hc _)⟩
  · split_ifs at e with m
    · rw [e] at eg; cases eg
    obtain ⟨-, f2, f3, f4⟩ := h.free ℓ r e eg
    have np : ¬ pick (ℓ, r.p) := fun c => m (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨f2, c⟩, rfl⟩)
    refine ⟨no _ f2 np, List.mem_filter.2 ⟨f2, by simpa using np⟩, f3, fun c => (List.mem_append.1 c).elim (fun c => ?_) f4⟩
    obtain ⟨x, hx, ex⟩ := List.mem_map.1 (List.mem_reverse.1 c)
    obtain ⟨-, y, ey, hp⟩ := h.listed x (List.mem_filter.1 hx).1
    exact m (List.mem_map.2 ⟨x, hx, (number_inj (hp ▸ (h.numbered _ y ey).2) (h.numbered _ r eg).2 ex).1⟩)
  · obtain ⟨m1, m2⟩ := List.mem_filter.1 hx
    refine ⟨?_, (h.listed x m1).2⟩
    rw [if_neg, (h.listed x m1).1]
    intro m
    obtain ⟨y, hy, ey⟩ := List.mem_map.1 m
    obtain ⟨m3, m4⟩ := List.mem_filter.1 hy
    obtain ⟨ℓ, p⟩ := x
    obtain ⟨ℓ', p'⟩ := y
    cases ey
    cases one m1 m3
    simp [m4] at m2
  · refine (List.mem_append.1 hj).elim (fun c => ?_) (h.low j)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 c)
    obtain ⟨-, y, ey, hp⟩ := h.listed x (List.mem_filter.1 hx).1
    obtain ⟨n1, n2⟩ := h.numbered _ y ey
    have := Nat.mul_le_mul_left K.length (show x.1 + 1 + 1 ≤ g.1.next + 1 by omega)
    rw [Nat.mul_succ] at this
    unfold number; omega
theorem Rel.take' (h : Rel K U g s t) (pick : ℕ × ℕ → Bool) (l : List ℕ) (hl : ∀ ℓ ∈ g.2, ℓ ∈ l)
    (yes : ∀ e ∈ s.2, pick e → e.1 ∈ l) : Rel K U (g.1, l) (tookKept g pick s) (tookBelow K.length pick s t) := by
  have := h.take pick g.1.corrupt l (fun _ m => m) hl (fun e he c => .inl (yes e he c)) fun e he _ => by
    obtain ⟨k1, r, er, hp⟩ := h.listed e he
    exact hp ▸ (h.free _ r k1 er).1
  have e : (({ (tookKept g pick s).1 with corrupt := g.1.corrupt }, (tookKept g pick s).2) : Kept P I) = tookKept g pick s := by
    rw [← h.corrupt]; rfl
  exact e ▸ this
theorem pure_le {β β' : Type} {x : β} {y : β'} {F : β → ℝ≥0∞} {F' : β' → ℝ≥0∞} (h : F x ≤ F' y) :
    mean (.pure x) F ≤ mean (.pure y) F' := by rwa [mean_pure, mean_pure]
/-- After the take-over, each run that `pick` names is kept as it stands in the game. -/
theorem took_eq (h : Rel K U g s t) (pick : ℕ × ℕ → Bool) (ℓ : ℕ) (hp : ∀ r, g.1.runs ℓ = some r → pick (ℓ, r.p)) :
    (tookKept g pick s).1.runs ℓ = g.1.runs ℓ := by
  simp only [tookKept]
  split_ifs with m
  · rfl
  cases e : s.1.runs ℓ with
  | some r => exact (h.taken ℓ r e).1.symm
  | none =>
    cases eg : g.1.runs ℓ with
    | none => rfl
    | some r => exact (m (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨(h.free ℓ r e eg).2.1, hp r eg⟩, rfl⟩)).elim
theorem took_sub (h : Rel K U g s t) (pick : ℕ × ℕ → Bool) {ℓ r} (e : (tookKept g pick s).1.runs ℓ = some r) :
    g.1.runs ℓ = some r := by
  simp only [tookKept] at e
  split_ifs at e
  · exact e
  · exact (h.taken ℓ r e).1

theorem Rel.offer (h : Rel K U g s t) {p : ℕ} {r : Run I.PK P.b} (hp : p < K.length) (er : r.p = p) (hc : p ∉ g.1.corrupt)
    (lt : g.1.next < U) : Rel K U ({ g.1 with runs := update g.1.runs g.1.next (some r), next := g.1.next + 1 }, g.2)
      ({ s.1 with next := s.1.next + 1 }, (s.1.next, p) :: s.2)
      { t with runs := update t.runs t.next (some (renumber (number K.length g.1.next p) r)), next := t.next + 1 } := by
  have fresh : g.1.runs g.1.next = none := by
    cases e : g.1.runs g.1.next with
    | none => rfl
    | some y => exact absurd (h.numbered _ y e).1 (lt_irrefl _)
  have fresh' : s.1.runs g.1.next = none := by
    cases e : s.1.runs g.1.next with
    | none => rfl
    | some y => rw [(h.taken _ y e).1] at fresh; cases fresh
  refine ⟨h.keys, h.kept, h.below, h.corrupt, congrArg (· + 1) h.next, congrArg (· + 1) h.next', lt, fun m y hy => ?_,
    fun m y hy => ?_, fun m hm => ?_, fun m y h1 h2 => ?_, fun x hx => ?_, fun m y hy => ?_, fun j hj => ?_, h.log⟩
  all_goals simp only [h.next, h.next'] at *
  · by_cases c : m = g.1.next
    · subst c; rw [update_self] at hy; cases hy; exact ⟨Nat.lt_succ_self _, er ▸ hp⟩
    · rw [update_of_ne c] at hy; exact ⟨Nat.lt_succ_of_lt (h.numbered m y hy).1, (h.numbered m y hy).2⟩
  · have c : m ≠ g.1.next := fun c => by rw [c, fresh'] at hy; cases hy
    rw [update_of_ne c]; exact h.taken m y hy
  · by_cases c : m = g.1.next
    · subst c; rw [update_self] at hm; cases hm
    · rw [update_of_ne c] at hm ⊢; exact h.absent m hm
  · by_cases c : m = g.1.next
    · subst c; rw [update_self] at h2 ⊢; cases h2; subst er
      exact ⟨hc, List.mem_cons_self, rfl, fun c => absurd (h.low _ c) (by unfold number; omega)⟩
    · rw [update_of_ne c] at h2 ⊢
      obtain ⟨f1, f2, f3⟩ := h.free m y h1 h2
      exact ⟨f1, List.mem_cons_of_mem _ f2, f3⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨fresh', r, update_self .., er⟩
    · obtain ⟨k1, y, k2, k3⟩ := h.listed x hx
      exact ⟨k1, y, (update_of_ne (h.numbered _ y k2).1.ne ..).trans k2, k3⟩
  · by_cases c : m = g.1.next
    · subst c; rw [update_self] at hy; cases hy; exact ⟨p, hp, rfl⟩
    · exact h.own m y (by rwa [update_of_ne c] at hy)
  · exact (h.low j hj).trans_le (Nat.mul_le_mul_left _ (by omega))

theorem mean_onKept (K) (x : Move P I) (s : Kept P I) (t : State P I) (F : x.Reply × Kept P I × State P I → ℝ≥0∞) :
    mean ((lawWith (answers γ a K) (onKept P I a x s) t).map fun r => (r.1.1, r.1.2, r.2)) F =
      mean (answers γ a s.1.keys x s.1) fun r => F (r.1, (r.2, s.2), t) := by
  rw [law_onKept, mean_map, mean_map]
theorem law_corrupt (h : Rel K U g s t) (p : ℕ) : lawWith (answers γ a (copies U K))
    (takeOver P I K.length (·.2 = p) s >>= onKept P I a (.corrupt p)) t = lawWith (answers γ a (copies U K))
      (onKept P I a (.corrupt p) (tookKept g (·.2 = p) s)) (tookBelow K.length (·.2 = p) s t) := by
  rw [lawWith_seq, law_takeOver γ a h, PMF.pure_bind]
theorem answers_refused (K) {g : State P I} {p L i} (h : ∀ k, g.keys[p]? = some k →
    ¬ (p ∉ g.corrupt ∧ L.Ok ∧ L.t = P.T ∧ L.key i = some k.1)) : answers γ a K (.offer p L i) g = .pure (.error .malformed, g) := by
  simp only [answers, Nilas.host]
  cases e : g.keys[p]? with
  | none => rfl
  | some k => dsimp only; rw [if_neg (h k e)]; rfl
theorem answers_offer (K) {g : State P I} {p L i k} (q : ℕ) (e : g.keys[p]? = some k)
    (h : p ∉ g.corrupt ∧ L.Ok ∧ L.t = P.T ∧ L.key i = some k.1) (F : Except Abort (Dig × Vec 8 Fq) × State P I → ℝ≥0∞) :
    mean (answers γ a K (.offer p L i) g) F = mean P.share fun s => mean (unif Seed) fun op =>
      mean (fixed γ (offer P a q L i s op)) fun x =>
        F (.ok x.2, { g with runs := update g.runs g.next (some (renumber p x.1)), next := g.next + 1 }) := by
  simp only [answers, Nilas.host, e, if_pos h, offer, via_bind, via_sample, via_pure, lift_via, fixed_seq, fixed_sample,
    fixed_pure, mean_bind, mean_pure]
theorem within_refused {p L i} (c : ¬ (p < K.length ∧ p ∉ s.1.corrupt ∧ s.1.next < U)) :
    within γ a K U (.inl (.offer p L i)) (s, t) = .pure (.error .malformed, s, t) :=
  (congrArg (fun d => PMF.map _ (lawWith _ d t)) (if_neg c)).trans (PMF.pure_map ..)
theorem within_offer {p L i} (c : p < K.length ∧ p ∉ s.1.corrupt ∧ s.1.next < U)
    (F : Except Abort (Dig × Vec 8 Fq) × Kept P I × State P I → ℝ≥0∞) :
    mean (within γ a K U (.inl (.offer p L i)) (s, t)) F =
      mean (answers γ a (copies U K) (.offer (K.length * (s.1.next + 1) + p) L i) t) fun r => match r.1 with
        | .ok y => F (.ok y, ({ s.1 with next := s.1.next + 1 }, (s.1.next, p) :: s.2), r.2)
        | .error e => F (.error e, s, r.2) := by
  refine (congrArg (fun d => mean (PMF.map _ (lawWith _ d t)) F) (if_pos c)).trans ((mean_map ..).trans
    ((congrArg (mean · _) (lawWith_call_seq ..)).trans ((mean_bind ..).trans (congrArg _ (funext fun r => ?_)))))
  obtain ⟨e | y, t'⟩ := r <;> exact mean_pure ..
/-- One move. -/
theorem step_le (x : Call P I) (g : Seen P I) (u : Kept P I × State P I) (F : Reply P I x × Seen P I → ℝ≥0∞)
    (F' : Reply P I x × Kept P I × State P I → ℝ≥0∞) (h : Rel K U g u.1 u.2) (Z : ∀ r g', U < g'.1.next → F (r, g') = 0)
    (H : ∀ r g' u, Rel K U g' u.1 u.2 → F (r, g') ≤ F' (r, u)) : mean (above γ a K x g) F ≤ mean (within γ a K U x u) F' := by
  obtain ⟨s, t⟩ := u
  dsimp only at h
  rcases x with x | ℓ
  swap
  · simp only [above, within, host, relay, via_pure, fixed_pure, lawWith_map, law_takeOver γ a h, PMF.pure_map, mean_pure]
    rw [took_eq h _ ℓ fun _ _ => by simp]
    refine H _ _ (_, _) (h.take' (·.1 = ℓ) _ (fun m hm => ?_) fun e he c => ?_)
    · split_ifs
      · exact List.mem_cons_of_mem _ hm
      · exact hm
    · obtain ⟨-, r, er, -⟩ := h.listed e he
      obtain rfl : e.1 = ℓ := by simpa using c
      simp [er]
  rw [above_inl]
  cases x with
  | point x =>
    simp only [within, relay, lawWith_map, lawWith_call, mean_map]
    exact pure_le (H _ g (s, t) h)
  | «open» ℓ S ds salt sum τ => exact step_run γ a (onRun_open γ a ..) h H
  | commit ℓ => exact step_run γ a (onRun_commit γ a ℓ) h H
  | finish ℓ ops => exact step_run γ a (onRun_finish γ a ..) h H
  | reveal ℓ k salt ds sum ctx M => exact step_run γ a (onRun_reveal γ a ..) h H
  | answer ℓ k ops => exact step_run γ a (onRun_answer γ a ..) h H
  | other p ctx M =>
    refine le_trans ?_ (mean_onKept γ a _ (.other p ctx M) s t F').ge
    simp only [mean_map, h.kept, answers, Nilas.host, h.keys, h.corrupt]
    cases K[p]? with
    | none => simp only [via_pure, fixed_pure, mean_pure]; exact H _ g (s, t) h
    | some k =>
      dsimp only
      split_ifs
      · simp only [via_map, fixed_map, mean_map]
        exact mean_mono _ fun y _ => H _ g (s, t) h
      · simp only [via_pure, fixed_pure, mean_pure]; exact H _ g (s, t) h
  | corrupt p =>
    refine le_trans ?_ ((congrArg (fun d => mean (PMF.map (fun r => (r.1.1, r.1.2, r.2)) d) F') (law_corrupt γ a h p)).trans
      (mean_onKept γ a _ (.corrupt p) _ _ F')).ge
    rw [mean_map]
    have kk : (tookKept g (fun e => decide (e.2 = p)) s).1.keys = K := h.kept
    cases e : K[p]? with
    | none =>
      rw [answers_nobody γ a _ (h.keys ▸ e), answers_nobody γ a _ (kk ▸ e), mean_pure, mean_pure]
      refine H _ g (_, _) (h.take' (·.2 = p) g.2 (fun _ m => m) fun x hx c => ?_)
      obtain ⟨-, r, er, hp⟩ := h.listed x hx
      have := (h.numbered _ r er).2
      have := List.getElem?_eq_none_iff.1 e
      have : x.2 = p := by simpa using c
      omega
    | some k =>
      rw [answers_corrupt γ a _ (h.keys ▸ e), answers_corrupt γ a _ (kk ▸ e), mean_pure, mean_pure]
      have same (ℓ : ℕ) : ((tookKept g (fun e => decide (e.2 = p)) s).1.runs ℓ).filter (·.p = p) = (g.1.runs ℓ).filter (·.p = p) := by
        by_cases c : ∀ r, g.1.runs ℓ = some r → r.p = p
        · rw [took_eq h _ ℓ fun r er => by simpa using c r er]
        · push Not at c
          obtain ⟨r, er, ne⟩ := c
          cases e' : (tookKept g (fun e => decide (e.2 = p)) s).1.runs ℓ with
          | none => simp [er, Option.filter, ne]
          | some y => rw [took_sub h _ e']
      have nx : (tookKept g (fun e => decide (e.2 = p)) s).1.next = g.1.next := h.next
      have cr : (tookKept g (fun e => decide (e.2 = p)) s).1.corrupt = g.1.corrupt := h.corrupt
      have e2 := congrArg List.range nx
      simp only [same, cr, e2]
      refine (H _ _ (_, _) (h.take (·.2 = p) (p :: g.1.corrupt) g.2 (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m)
        (fun x hx c => .inr (List.mem_cons.2 (.inl (by simpa using c)))) fun x hx c m => ?_))
      obtain ⟨k1, r, er, hp⟩ := h.listed x hx
      exact (List.mem_cons.1 m).elim (fun e => c (by simpa using e)) (hp ▸ (h.free _ r k1 er).1)
  | offer p L i =>
    rw [mean_map]
    by_cases c : p < K.length ∧ p ∉ g.1.corrupt
    swap
    · rw [within_refused γ a fun d => c ⟨d.1, h.corrupt ▸ d.2.1⟩, answers_refused γ a K fun k e d =>
        c ⟨(List.getElem?_eq_some_iff.1 (h.keys ▸ e)).1, d.1⟩]
      exact pure_le (H _ g (s, t) h)
    have key : g.1.keys[p]? = some K[p] := h.keys ▸ List.getElem?_eq_getElem c.1
    by_cases lt : g.1.next < U
    swap
    · by_cases d : L.Ok ∧ L.t = P.T ∧ L.key i = some K[p].1
      · refine (answers_offer γ a K p key ⟨c.2, d⟩ _).trans_le ?_
        exact (mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => (Z _ _ (by dsimp only; omega)).le).trans zero_le
      · rw [within_refused γ a fun d => lt (h.next ▸ d.2.2),
          answers_refused γ a K fun k e d' => d (Option.some.inj (key.symm.trans e) ▸ d'.2)]
        exact pure_le (H _ g (s, t) h)
    have key' : t.keys[K.length * (g.1.next + 1) + p]? = some K[p] := by
      rw [h.below, copies_get K c.1 U _ lt, List.getElem?_eq_getElem c.1]
    refine le_trans ?_ (within_offer γ a ⟨c.1, h.corrupt ▸ c.2, h.next ▸ lt⟩ F').ge
    rw [h.next]
    by_cases d : L.Ok ∧ L.t = P.T ∧ L.key i = some K[p].1
    swap
    · rw [answers_refused γ a K fun k e d' => d (Option.some.inj (key.symm.trans e) ▸ d'.2),
        answers_refused γ a _ fun k e d' => d (Option.some.inj (key'.symm.trans e) ▸ d'.2)]
      exact pure_le (H _ g (s, t) h)
    refine (answers_offer γ a K p key ⟨c.2, d⟩ _).trans_le ?_
    refine le_trans ?_ (answers_offer γ a _ p key' ⟨fun m => absurd (h.low _ m) (by omega), d⟩ _).ge
    refine mean_mono _ fun sh _ => mean_mono _ fun op _ => mean_mono _ fun y _ => H _ _ (_, _) ?_
    have := h.offer (r := renumber p y.1) c.1 rfl c.2 lt
    rwa [h.next] at this
end Nilas.Leak
