import LargeTables.Proof.Signer.Early.Walk

/-! # The early draws -/
noncomputable section
namespace LargeTables.Signer.Chain
open MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal redraw redraw_redraw redraw_comm)
open scoped ENNReal
variable {F : Form} {p : Profile}

/-- The plan of a kit, as the cells give it. -/
def planOf (s : Seen F p) (m : Cells F) (κ : Name) : Option (Name × Chal × F.M × Option Pair) :=
  (s.home κ).bind fun y => (s.lists y.1).bind fun e => e.list.positions[y.2]?.bind fun x =>
    e.picks[y.2]?.join.bind fun c => (m y.1)[y.2 - e.asked]?.map fun d => (x.attempt, c, d)
/-- The position is dead, by what has shown or by the cells. -/
def Dead (e : Entry p.base) (m : List (Cell F)) (i : ℕ) : Prop :=
  (∃ j < i, e.passed = some j) ∨ e.passed = none ∧ ∃ j, e.asked ≤ j ∧ j < i ∧ ∀ D, m[j - e.asked]? ≠ some (D, none)
/-- The values of a committed attempt were not read. -/
def Unread (s : Seen F p) (m : Cells F) (a : Name) : Prop := s.commits a ≠ none ∧
  ∀ n e (i : ℕ) x, s.lists n = some e → e.list.positions[i]? = some x → x.attempt = a → Dead e (m n) i
structure Tied (s : Seen F p) (m : Cells F) (pl : Plans F) : Prop where
  sound : Sound s
  shape : ∀ n e, s.lists n = some e → Last (m n) ∧ (e.passed ≠ none → m n = [])
  plans : ∀ κ, (∀ n i e, s.home κ = some (n, i) → s.lists n = some e → e.asked ≤ i) → pl κ = planOf s m κ
def Stands (t : Seen F p × Cells F) (μ : PMF (Early F p)) : Prop :=
  ∃ pl ν, Tied t.1 t.2 pl ∧ μ = PMF.map (fun v => ⟨t.1, v, pl⟩) ν ∧ ∀ a, Unread t.1 t.2 a → Loose ν a

variable {s : Seen F p} {m : Cells F} {pl : Plans F} {k : Public}
theorem Tied.plan (h : Tied s m pl) {a κ e i} (w : s.At a κ e i) (le : e.asked ≤ i) :
    pl κ = e.picks[i]?.join.bind fun c => (m e.list.coin)[i - e.asked]?.map fun d => (a, c, d) := by
  obtain ⟨hm, hl, x, hx, rfl, -⟩ := w
  rw [h.plans κ fun n j e' y z => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hm.symm.trans y)); rwa [← Option.some.inj (hl.symm.trans z)]]
  simp only [planOf, hm, hl, Option.bind_some, show e.list.positions[i]? = some x from hx]
theorem finish_none {a c y} : ∀ z ∈ (s.finish k a c y).support, (z = none ↔ y = none) := by
  intro z hz
  cases y with
  | none => simpa [Seen.finish, pure] using hz
  | some y => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz; simp

variable {N : Counts} {ball : Seed → Out} {test : Test F}
theorem stands_step (x : Use F p) (t : Seen F p × Cells F) (μ) (h : Stands t μ) (hx : t.1.Allows N x) (g : x.Shown → Seen F p × Cells F → ℝ≥0∞)
    (G : x.Shown → Early F p → ℝ≥0∞) (le : ∀ r s' μ', Stands s' μ' → g r s' ≤ mean μ' (G r)) :
    mean (answer test ball k x t) (fun r => r.2.elim 0 (g r.1)) ≤ mean μ fun u => mean (earlyAnswer ball k test False x u) fun r => r.2.elim 0 (G r.1) := by
  obtain ⟨s, m⟩ := t
  obtain ⟨pl, ν, h, rfl, hν⟩ := h
  dsimp only at h hν hx
  rw [mean_map]
  have plain (law : PMF x.Reply) (e : lateAnswer ball k test x s = law.map fun r => ((r, []), some (s.note x r)))
      (e₁ : answer test ball k x (s, m) = (lateAnswer ball k test x s).map fun r => (r.1, r.2.map (·, m)))
      (e₂ : ∀ v, earlyAnswer ball k test False x ⟨s, v, pl⟩ = (lateAnswer ball k test x s).map fun r => (r.1, r.2.map fun t => ⟨t, v, pl⟩))
      (no : ∀ l, x ≠ .complete l) (same : ∀ r, (s.note x r).lists = s.lists ∧ (s.note x r).home = s.home ∧ (s.note x r).commits = s.commits) :
      mean (answer test ball k x (s, m)) (fun r => r.2.elim 0 (g r.1)) ≤
        mean ν fun v => mean (earlyAnswer ball k test False x ⟨s, v, pl⟩) fun r => r.2.elim 0 (G r.1) := by
    simp only [e₁, e₂, e, mean_map, Option.elim_some, Option.map_some]
    rw [mean_comm]
    refine mean_mono _ fun r _ => (le _ _ _ ⟨pl, ν, ⟨h.sound.note hx.1 r [] fun l t => (no l t).elim, ?_, ?_⟩, rfl, ?_⟩).trans_eq (mean_map ..)
    · simpa only [(same r).1] using h.shape
    · simpa only [planOf, (same r).1, (same r).2.1] using h.plans
    · simpa only [Unread, (same r).1, (same r).2.2] using hν
  cases x with
  | key | coin | plus | nonce | kit => exact plain _ rfl rfl (fun _ => rfl) nofun fun _ => ⟨rfl, rfl, rfl⟩
  | commit a v =>
    simp only [answer, earlyAnswer, lateAnswer, mean_map, mean_map', mean_bind', mean_pure', Option.map_some, Option.elim_some]
    have step (r) : g (r, []) (s.note (.commit a v) r, m) ≤
        mean ν fun u => mean (unif (Fin 16 → Out)) fun o => G (r, []) ⟨s.note (.commit a v) r, update u a o, pl⟩ := by
      refine (le _ _ _ ⟨pl, redraw a (unif _) ν, ⟨h.sound.note hx.1 r [] nofun, h.shape, h.plans⟩, rfl, fun b y => ?_⟩).trans_eq
        (by simp only [redraw, mean_map, mean_bind]; congr!)
      by_cases e : b = a
      · rw [e]; exact redraw_redraw ..
      · rw [Loose, redraw_comm e, hν b ⟨by simpa only [Seen.note, Seen.after, update_of_ne e] using y.1, y.2⟩]
    exact (mean_mono _ fun e _ => mean_mono _ fun Ω _ => step _).trans_eq (Eq.symm ((congrArg _ (funext fun u => (mean_comm ..).trans
      (congrArg _ (funext fun e => mean_comm ..)))).trans ((mean_comm ..).trans (congrArg _ (funext fun e => mean_comm ..)))))
  | mask a κ c =>
    obtain ⟨-, mk, e, i, w⟩ := hx.1
    have le' : e.asked ≤ i := not_lt.1 fun l => by
      obtain ⟨-, hl, x, hx', -, e'⟩ := w
      exact ((h.sound.entry _ e hl).2.2.2.2.2.2 i x hx').2 l (e' ▸ mk)
    have same (D) : ((pl κ).elim D fun π => if π.1 = a ∧ π.2.1 = c then π.2.2.1 else D) = (cellOf s m κ c).elim D (·.1) := by
      simp only [h.plan w le', cellOf, w.1, w.2.1, Option.bind_some]
      rcases e.picks[i]? with _ | _ | c' <;> cases (m e.list.coin)[i - e.asked]? <;> simp <;> split_ifs <;> simp
    simp only [answer, earlyAnswer, mean_map, mean_map', Option.elim_some, same]
    rw [mean_comm]
    exact mean_mono _ fun D _ => (le _ _ _ ⟨pl, ν, ⟨h.sound.note hx.1 _ [] nofun, h.shape, h.plans⟩, rfl, hν⟩).trans_eq (mean_map ..)
  | verdict a κ c D =>
    obtain ⟨mk, e, w, np, pk⟩ := hx.1
    have c₀ : cellOf s m κ c = (m e.list.coin)[0]? := by simp only [cellOf, w.1, w.2.1, Option.bind_some, if_pos pk, Nat.sub_self]
    have same : (pl κ).bind (·.2.2.2) = (m e.list.coin)[0]?.bind (·.2) := by
      rw [h.plan w le_rfl, pk, Nat.sub_self]; cases (m e.list.coin)[0]? <;> rfl
    simp only [answer, earlyAnswer, mean_map, mean_map', Option.elim_some, same, c₀, w.1, Option.map_some, Option.some.injEq]
    rw [mean_comm]
    refine mean_mono _ fun z hz => ?_
    have zn := finish_none z hz
    have ls (n) : (s.note (.verdict a κ c D) z).lists n = if e.list.coin = n then
        some { e with asked := e.asked + 1, passed := z.map fun _ => e.asked } else s.lists n := by
      simp only [Seen.note, Seen.after, w.1, Option.map_some, Option.some.injEq]
      split_ifs with y
      · rw [← y, w.2.1]; rfl
      · rfl
    have last := (h.shape _ e w.2.1).1
    have hd (t : z ≠ none) : ∃ y, (m e.list.coin)[0]? = some y ∧ y.2 ≠ none := by
      cases y : (m e.list.coin)[0]? with
      | none => simp [y, t] at zn
      | some d => exact ⟨d, rfl, by simpa [y, t] using zn⟩
    refine (le _ _ _ ⟨pl, ν, ⟨h.sound.note hx.1 _ [] nofun, fun n e' y => ?_, fun κ' y => ?_⟩, rfl, fun b y => hν b ⟨y.1, fun n e' i x a₁ a₂ a₃ => ?_⟩⟩).trans_eq
      (mean_map ..)
    · rw [ls] at y
      dsimp only
      split_ifs at y ⊢ with t
      · subst t
        obtain rfl := Option.some.inj y
        refine ⟨fun j d a b => ?_, fun t => ?_⟩
        · have := last (j + 1) d (by simpa using a) b
          simp [this]
        · obtain ⟨d, a, b⟩ := hd (by simpa using t)
          exact List.eq_nil_of_length_eq_zero (by simp [last 0 d a b])
      · exact h.shape n e' y
    · rw [h.plans κ' fun n i e' a b => ?_]
      · simp only [planOf, show (s.note (.verdict a κ c D) z).home = s.home from rfl]
        cases a₀ : s.home κ' with
        | none => rfl
        | some u =>
          simp only [Option.bind_some, ls]
          split_ifs with t
          · have := y u.1 u.2 _ a₀ ((ls _).trans (if_pos t))
            simp only [← t, w.2.1, Option.bind_some, List.getElem?_tail] at this ⊢
            rw [show u.2 - (e.asked + 1) + 1 = u.2 - e.asked by omega]
          · rfl
      · by_cases t : e.list.coin = n
        · obtain rfl : e = e' := Option.some.inj (w.2.1.symm.trans (t ▸ b))
          exact Nat.le_of_succ_le (y n i _ a ((ls _).trans (if_pos t)))
        · exact y n i e' a ((ls _).trans ((if_neg t).trans b))
    · by_cases t : e.list.coin = n
      · subst t
        obtain rfl : e = e' := Option.some.inj (w.2.1.symm.trans a₁)
        have := y.2 _ _ i x ((ls _).trans (if_pos rfl)) a₂ a₃
        simp only [if_true] at this
        refine .inr ⟨np, ?_⟩
        rcases this with ⟨j, l, t⟩ | ⟨-, j, l, l', t⟩
        · obtain ⟨d, a, b⟩ := hd (by rintro rfl; simp at t)
          obtain rfl : e.asked = j := by cases z <;> simp_all
          exact ⟨_, le_rfl, l, fun D t => b (by rw [Nat.sub_self, a] at t; rw [Option.some.inj t])⟩
        · refine ⟨j, Nat.le_of_succ_le l, l', fun D => ?_⟩
          have := t D
          dsimp only at this l
          rwa [List.getElem?_tail, show j - (e.asked + 1) + 1 = j - e.asked by omega] at this
      · simpa only [if_neg t] using y.2 n e' i x ((ls _).trans ((if_neg t).trans a₁)) a₂ a₃
  | complete l =>
    obtain ⟨-, fresh, -, nd, all⟩ := hx.1
    obtain ⟨nk, na⟩ := items_nodup nd
    simp only [answer, earlyAnswer, lateAnswer, mean_bind, mean_bind']
    rw [mean_comm]
    refine mean_mono _ fun κ _ => ?_
    split_ifs
    · simp
    simp only [mean_map', Option.elim_some, mean_map]
    have ls (o : Drawn) (n) : (s.note (.complete l) κ o).lists n = if n = l.coin then some { list := l, picks := o.map (·.2) } else s.lists n :=
      update_apply ..
    have hm (o : Drawn) (κ') : (s.note (.complete l) κ o).home κ' =
        ((l.positions.map (·.kit)).idxOf? κ').elim (s.home κ') fun i => some (l.coin, i) := rfl
    have ps (o : Drawn) : post (s.note (.complete l) κ o) test l.coin =
        chain (fun _ _ => unif F.M) (testAt s test) (l.positions.zip (o.map (·.2))) := by
      rw [post, ls, if_pos rfl, Option.elim_some, if_pos rfl]
      refine chain_congr fun x c y => ⟨?_, rfl⟩
      rw [maskLaw, show (s.note (.complete l) κ o).masks = s.masks from rfl, (all x (List.of_mem_zip y).1).2.2.1]; rfl
    have none (x) (hx : x ∈ l.positions) : pl x.kit = none := by
      rw [h.plans _ fun n i e a b => not_lt.1 fun t => ?_, planOf]
      · cases a : s.home x.kit with
        | none => rfl
        | some u =>
          obtain ⟨e, y, b, c, d⟩ := h.sound.home _ u.1 u.2 a
          obtain ⟨j, -, t⟩ := (all x hx).2.2.2 _ e _ y b c (.inr d)
          simp [b, (h.shape _ e b).2 (by simp [t])]
      · obtain ⟨e', y, b', c, d⟩ := h.sound.home _ n i a
        obtain rfl := Option.some.inj (b.symm.trans b')
        exact ((h.sound.entry _ _ b).2.2.2.2.2.2 i y c).2 t (d ▸ (all x hx).2.2.1)
    simp only [ps]
    refine (walk_le (test := test) (ball := ball) (k := k) s l pl l.positions nk na true pl ν (Unread s m) hν
      (fun x hx => ⟨(all x hx).1, fun n e i y a b c => .inl ((all x hx).2.2.2 n e i y a b (.inl c))⟩)
      (fun w c => g (κ, w.1) (s.note (.complete l) κ w.2, update m l.coin c))
      (fun w v => G (κ, w.1) ⟨s.note (.complete l) κ w.2.1, v, w.2.2⟩) fun w c pl' ν' len laid loose => ?_).trans_eq
      (congrArg _ (funext fun v => congrArg _ (funext fun r => by cases r <;> rfl)))
    refine (le _ _ _ ⟨pl', ν', ⟨h.sound.note hx.1 κ w.2 fun _ t => by cases t; exact len, fun n e y => ?_, fun κ' y => ?_⟩, rfl,
      fun b y => loose b ⟨y.1, fun n e i x a₁ a₂ a₃ => ?_⟩ fun ⟨_, i, x, a₁, a₂, a₃⟩ => ?_⟩).trans_eq (mean_map ..)
    · rw [ls] at y
      simp only [update_apply]
      split_ifs at y ⊢
      · obtain rfl := Option.some.inj y
        exact ⟨laid.last, fun t => (t rfl).elim⟩
      · exact h.shape n e y
    · simp only [planOf, hm] at y ⊢
      cases t : (l.positions.map (·.kit)).idxOf? κ' with
      | some i =>
        obtain ⟨x, a, rfl⟩ := (index_iff nk).1 t
        simp [laid.at' i x a, none x (List.mem_of_getElem? a), ls, a]
      | none =>
        simp only [t, Option.elim_none] at y ⊢
        have off (n i) (a : s.home κ' = some (n, i)) : n ≠ l.coin := fun z => by
          obtain ⟨e, -, b, -⟩ := h.sound.home _ n i a
          simp [z, fresh] at b
        rw [laid.off _ (index_none.1 t), h.plans _ fun n i e a b => y n i e a ((ls _ _).trans ((if_neg (off n i a)).trans b)), planOf]
        cases a : s.home κ' with
        | none => rfl
        | some u => simp only [Option.bind_some, ls, if_neg (off u.1 u.2 a), update_of_ne (off u.1 u.2 a)]
    · have z : n ≠ l.coin := fun z => by simp [z, fresh] at a₁
      simpa only [update_of_ne z] using y.2 n e i x ((ls _ _).trans ((if_neg z).trans a₁)) a₂ a₃
    · rcases y.2 l.coin _ i x ((ls _ _).trans (if_pos rfl)) a₁ a₂ with ⟨_, -, t⟩ | ⟨-, j, -, l', t⟩
      · cases t
      · obtain ⟨D, u⟩ := a₃ j l'
        exact t D (by simpa using u)

theorem chained_le (D : Prog (Use F p) Use.Shown Prop) :
    value (chained test N ball k) D (some ({}, fun _ => [])) ≤ value (early N ball k test False) D (some {}) := by
  have := couple (no := fun x => (x.refuse, [])) (no' := fun x => (x.refuse, [])) (ok' := fun x (t : Early F p) => t.seen.Allows N x) Stands
    (fun x s μ ⟨_, ν, _, e, _⟩ hx t ht => by
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ ht); exact hx)
    (stands_step (N := N) (ball := ball) (k := k) (test := test)) D ({}, fun _ => []) (.pure {})
    ⟨fun _ => none, .pure 0, ⟨⟨nofun, nofun, nofun⟩, nofun, fun _ _ => rfl⟩, (PMF.pure_map (fun v => (⟨{}, v, fun _ => none⟩ : Early F p)) 0).symm, fun a h => (h.1 rfl).elim⟩
  rwa [mean_pure] at this

end LargeTables.Signer.Chain

theorem LargeTables.Signer.stepEarly : LargeTables.Signer.StepEarly := fun _ _ _ _ _ _ D => by
  simp only [Common.KeyOnly.Run.odds, ← Common.mean_ind]
  exact ENNReal.toReal_mono (Common.mean_ind_ne_top _ _) ((Chain.late_le D).trans (Chain.chained_le D))
