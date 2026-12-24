import LateApproval.Proof.Ahead.Walk
import MoulinTables.Proof.Early

/-! # Values ahead, for flagged attempts alone -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical
open MoulinTables MoulinTables.Chain
open scoped ENNReal
variable {F : Form} {p : Profile} {flag : F.Cover → Bool} {N : Counts} {ball : Seed → Out} {k : Public} {test : Test F}

theorem ahead_step (x : Use F p) (t : Seen F p × Cells F) (μ) (h : Stands t μ) (hx : t.1.Allows N x) (g : x.Shown → Seen F p × Cells F → ℝ≥0∞)
    (G : x.Shown → Early F p → ℝ≥0∞) (le : ∀ r s' μ', Stands s' μ' → g r s' ≤ mean μ' (G r)) :
    mean (Chain.answer test ball k x t) (fun r => r.2.elim 0 (g r.1)) ≤ mean μ fun u => mean (aheadAnswer flag ball k test x u) fun r => r.2.elim 0 (G r.1) := by
  cases x with
  | complete l =>
    obtain ⟨s, m⟩ := t
    obtain ⟨pl, ν, h, rfl, hν⟩ := h
    dsimp only at h hν hx
    rw [mean_map]
    obtain ⟨-, fresh, -, nd, all⟩ := hx.1
    obtain ⟨nk, na⟩ := items_nodup nd
    simp only [Chain.answer, aheadAnswer, lateAnswer, mean_bind, mean_bind']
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
        Chain.chain (fun _ _ => unif F.M) (testAt s test) (l.positions.zip (o.map (·.2))) := by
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
    refine (ahead_walk (flag := flag) (test := test) (ball := ball) (k := k) s l pl l.positions nk na true pl ν (Unread s m) hν
      (fun x hx => ⟨(all x hx).1, fun n e i y a b c => .inl ((all x hx).2.2.2 n e i y a b (.inl c))⟩)
      (fun w c => g (κ, w.1) (s.note (.complete l) κ w.2, update m l.coin c))
      (fun w v => G (κ, w.1) ⟨s.note (.complete l) κ w.2.1, v, w.2.2⟩) fun w c pl' ν' len laid loose => ?_)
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
  | _ => exact stands_step _ t μ h hx g G le

theorem chained_le_ahead (D : Prog (Use F p) Use.Shown Prop) :
    value (chained test N ball k) D (some ({}, fun _ => [])) ≤ value (ahead flag N ball k test) D (some {}) := by
  have := couple (no := fun x => (x.refuse, [])) (no' := fun x => (x.refuse, [])) (ok' := fun x (t : Early F p) => t.seen.Allows N x) Stands
    (fun x s μ ⟨_, ν, _, e, _⟩ hx t ht => by
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ ht); exact hx)
    (ahead_step (flag := flag) (N := N) (ball := ball) (k := k) (test := test)) D ({}, fun _ => []) (.pure {})
    ⟨fun _ => none, .pure 0, ⟨⟨nofun, nofun, nofun⟩, nofun, fun _ _ => rfl⟩, (PMF.pure_map (fun v => (⟨{}, v, fun _ => none⟩ : Early F p)) 0).symm,
      fun a h => (h.1 rfl).elim⟩
  rwa [mean_pure] at this

theorem stepAhead : StepAhead := fun _ _ _ _ _ _ _ D => by
  simp only [Run.odds, ← mean_ind]
  exact ENNReal.toReal_mono (mean_ind_ne_top _ _) ((late_le D).trans (chained_le_ahead D))

end LateApproval
