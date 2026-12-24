import Ogive.Proof.Three.StringsCommit
/-! # Commit sends uniform strings -/
noncomputable section
namespace Ogive.Three.Proof
namespace StringsStep
open Classical Finset Function Common Common.Hop Three.Front BareStep
open scoped ENNReal
variable {Γ : Setting} {α : Type} {g : Table Γ} {T T' : Drawn Γ} {A : Mat} {w : Written Γ}

theorem onL_each {n : ℕ} {f : Fin n → L Γ α} {a : Fin n → α} (h : ∀ i, onL true CmtCell g T (f i) = .pure (a i, T)) : onL true CmtCell g T (each n f) = .pure (a, T) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, T)) (funext fun i => i.elim0)
  | succ n ih => simp only [each, onL_bind, h, PMF.pure_bind, ih fun i => h i.succ, onL_pure]; exact congrArg (fun x => PMF.pure (x, T)) (Fin.cons_self_tail a)
theorem onL_low {p : Three.Code Γ α} (h : NoDraw p) : onL true CmtCell g T (low .late A w p) = .pure (Hop.eval (seen .late A g w) p, T) := by
  rw [onL_only _ (only_low (only_of_noDraw h clear_all)), eval_low]
theorem flatten_filter {β γ : Type} (q : β → Prop) [DecidablePred q] (f : β → γ) (l : List β) : (l.map fun x => if q x then [] else [f x]).flatten = (l.filter (¬ q ·)).map f := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases c : q x <;> simp [c, ih]
variable {β : Books Γ} {σ : Γ.Party × Hash × ℕ → Option (ℕ × Hash × Pads Γ)} {P : Pool Γ} {pid : Hash} {b K : ℕ} {cm sum}
/-- The written values and the sums of a completion are the same in both games. -/
theorem complete_eq (X : Fin 3 → Hash × Pads Γ) (h : ∀ l, P.S l ≠ Γ.u → β.sent (P.S l, pid, b) = some (K, X l) ∧ T (.cmt pid b K (P.S l)) = some (X l) ∧ cm l = (X l).1 ∧
    (padsOf K (X l).2).isSome ∧ σ (P.S l, pid, b) = some (K, moved K (partAt g A w { P with p := l } pid b) (X l))) : ∃ y,
    onT true CmtCell .late A g w T (complete bare A β P pid b K cm sum) = .pure (y, T) ∧
    onT true CmtCell .late A g w T' (complete strung A (setSent β σ) P pid b K cm sum) = .pure (y, T') := by
  let sd (l : Fin 3) : Salt := Hop.eval (seen .late A g w) (sdOf (P.S l) pid b K : Three.Code Γ _)
  let y (t : Fin 64) : Fin 3 → Γ.ρ.Value := if t.val < K then fun c => (valueAt g A w P pid (b + t) c).getD 0 else 0
  have str (l) (t : Fin 64) (k : t.val < K) : (setSent β σ).strings P.S pid b K cm l t - (if P.S l = Γ.u then 0 else Γ.ρ.part .three (y t) l) = β.strings P.S pid b K cm l t := by
    by_cases u : P.S l = Γ.u
    · simp only [Books.strings, if_pos u, sub_zero]; rfl
    · obtain ⟨a, -, -, c, d⟩ := h l u
      obtain ⟨pad, hp⟩ := Option.isSome_iff_exists.1 c
      simp only [Books.strings, if_neg u, setSent, a, d, Option.map_some, Option.bind_some, padsOf_moved, hp, Option.getD_some, below, k, if_true, y]
      exact add_sub_cancel_left ..
  refine ⟨(below K fun t => Γ.ρ.opened (sum t - Form.three.add fun l => β.strings P.S pid b K cm l t),
    put w ((honest P.S).map fun l => ⟨.commit pid b K (P.S l) (sd l), X l⟩)), ?_, ?_⟩
  · have : onL true CmtCell g T (each 3 fun l : Fin 3 => if P.S l = Γ.u then (pure [] : L Γ (Entries Γ)) else do
        pure [⟨.commit pid b K (P.S l) (← low .late A w (sdOf (P.S l) pid b K)), ← cell (.cmt pid b K (P.S l))⟩]) =
        .pure (fun l => if P.S l = Γ.u then [] else [⟨.commit pid b K (P.S l) (sd l), X l⟩], T) := onL_each fun l => by
      split_ifs with u
      · rfl
      · simp only [onL_bind, onL_low (noDraw_sdOf _ _ _ _), PMF.pure_bind, onL_cell_old (sp := CmtCell) true (z := .cmt pid b K (P.S l)) trivial (h l u).2.1, onL_pure, sd]
    simp only [complete, show bare.strings = false from rfl, Bool.false_eq_true, if_false, onT_bind, onT_sec, serveSec, writes, reduceCtorEq, gather, onL_map, this,
      PMF.pure_map, PMF.pure_bind, onT_pure, List.ofFn_eq_map, flatten_filter, honest]
  · have hy : onT true CmtCell .late A g w T' (each 64 fun t => if t.val < K then each 3 (valueOf strung A P.S pid P.toss (b + t)) else pure 0) = .pure ((y, w), T') :=
      onT_each fun t => by
        simp only [y]; split_ifs
        · exact onT_each fun c => by rw [valueOf_eq rfl, onT_map, onT_run' (noDraw_drawn _ _ _ _ _ _), PMF.pure_map]; rfl
        · rfl
    have hs : onT true CmtCell .late A g w T' (each 3 fun l => if P.S l = Γ.u then pure 0 else run (sdOf (P.S l) pid b K)) =
        .pure ((fun l => if P.S l = Γ.u then 0 else sd l, w), T') := onT_each fun l => by
      split_ifs
      · rfl
      · exact onT_run' (noDraw_sdOf _ _ _ _)
    simp only [complete, show strung.strings = true from rfl, if_true, onT_bind, hy, hs, PMF.pure_bind, onT_pure]
    rw [onT_write, PMF.pure_bind]
    refine congrArg PMF.pure (Prod.ext (Prod.ext ?_ ?_) rfl)
    · funext t; by_cases k : t.val < K <;> simp only [below, k, if_true, if_false, str]
    · refine congrArg (put w) (List.map_congr_left fun l hl => ?_)
      have u : P.S l ≠ Γ.u := by simpa [honest] using hl
      obtain ⟨a, -, c, d, k⟩ := h l u
      beta_reduce; rw [if_neg u]; refine congrArg (Sigma.mk _) (Prod.ext c (funext fun t => ?_))
      by_cases lt : t.val < K
      · have := str l t lt
        rw [if_neg u] at this
        simp only [lt, if_true, this]
        simp only [Books.strings, if_neg u, a, Option.map_some, Option.bind_some]
        unfold padsOf at d ⊢; split_ifs at d ⊢ with z
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (z t lt); simp [below, lt, hv]
        · cases d
      · simp only [lt, if_false, setSent, k, Option.elim_some, BareStep.moved]
theorem lifted_head (y) : (lifted g A w β y).map (·.2.1) = (β.sent y).map (·.2.1) := by rw [lifted, Option.map_map]; rfl
theorem seat_place {i} (h : β.seat i pid = some P) (s : Seated .three P.S) (l : Fin 3) : β.seat (P.S l) pid = some { P with p := l } := by
  obtain ⟨P₀, a, rfl⟩ := Option.map_eq_some_iff.1 h
  have e : ∃ p, P₀.S p = P₀.S l := ⟨l, rfl⟩
  simp only [Books.seat, a, Option.map_some, dif_pos e, StrictMono.injective s e.choose_spec]
variable {s : All Γ}
theorem step_open {i} (ty : Tidy bare s.2.2.1 s.2.2.2.1) (fl : Filled s.2.2.1 s.2.2.2.1 T) (f : s.2.2.2.1.Fine)
    (al : Allowed s.2.2.1 s.2.2.2.1 2 (.open i pid b K cm sum)) {F₀ F'} (u : Under g s (.open i pid b K cm sum) F₀ F') :
    avg (mixedHost bare CmtCell g (.open i pid b K cm sum) (s, T)) F₀ ≤ avg (mixedHost strung CmtCell g (.open i pid b K cm sum) (lift g s, T')) F' := by
  obtain ⟨a, x₀, β, e, w⟩ := s
  obtain ⟨⟨x, hx⟩, no, cut⟩ := al.1 (by decide)
  have hx : β.sent (i, pid, b) = some (K, x) := hx
  obtain ⟨P₀, h₀, sit, -⟩ := ty.blocks.sent _ _ _ _ _ hx
  have h₀ : β.pools pid = some P₀ := h₀
  obtain ⟨P, hP⟩ : ∃ P, β.seat i pid = some P := ⟨_, by rw [Books.seat, h₀]; rfl⟩
  obtain ⟨P₁, h₁, eS, -, me⟩ := seat_some hP
  cases h₀.symm.trans h₁
  have st : Seated .three P.S := eS ▸ (ty.blocks.pools _ _ h₀).1
  have al' : Allowed (setSent β (lifted g a.2 w β)) e 2 (.open i pid b K cm sum) :=
    ⟨fun _ => ⟨⟨_, by show lifted g a.2 w β _ = _; rw [lifted, hx]; rfl⟩, no, cut⟩, fun _ => trivial, fun h => absurd h (by decide)⟩
  have same {r β' e' w'} (k : β'.sent = β.sent) : F₀ (r, (a, x₀, β', e', w'), T) ≤ F' (r, (a, x₀, setSent β' (lifted g a.2 w β), e', w'), T') :=
    u _ _ _ _ _ fun _ fo => lift_same ty fl fo k
  have nt (T : Drawn Γ) : onT true CmtCell .late a.2 g w T (discard (each 3 fun l => sec (.note (cm l)))) = .pure ((⟨⟩, w), T) :=
    (onT_map ..).trans (by rw [onT_each (a := fun _ => ()) fun _ => onT_note .., PMF.pure_map])
  have ga (T : Drawn Γ) (ct) : onT true CmtCell .late a.2 g w T (sec (.gated i P pid b K ct)) = .pure ((Hop.eval (seen .late a.2 g w) (gated i P pid b K ct), w), T) := by
    rw [onT_sec, serveSec, onL_map, onL_low (only_gated (U := fun _ => True) trivial (fun _ => trivial) fun _ _ => trivial).noDraw, PMF.pure_map]
  rw [avg_mixedHost, avg_mixedHost, answer_fine _ _ _ _ _ f, answer_fine _ _ _ _ _ (show (lift g (a, x₀, β, e, w)).2.2.2.1.Fine from f)]
  simp only [lift, show bare.level = 2 from rfl, show strung.level = 2 from rfl, if_pos al', if_pos (show Allowed β e 2 _ from al), step, set_seat, hP, Option.elim_some,
    show bare.even = true from rfl, show strung.even = true from rfl, show bare.mode = .late from rfl, show strung.mode = .late from rfl, «open»,
    show (setSent β (lifted g a.2 w β)).sent = lifted g a.2 w β from rfl, lifted_head, set_opens]
  by_cases c₁ : (β.sent (i, pid, b)).map (·.2.1) = some (cm P.p)
  swap
  · simp only [if_neg c₁, onT_pure, avg_pure]; exact same rfl
  simp only [if_pos c₁, onT_bind, nt, PMF.pure_bind, onT_run' (noDraw_H _)]
  generalize Hop.eval (seen .late a.2 g w) (H (.content pid P.S b K cm sum)) = ct
  by_cases c₂ : ∀ y o, β.opens y = some o → o.ct = ct → y.2 = (pid, b) ∧ o = ⟨K, cm, sum, ct⟩
  swap
  · simp only [if_neg c₂, oddly, onT_pure, avg_pure]; exact same rfl
  simp only [if_pos c₂, onT_bind, ga, PMF.pure_bind]
  by_cases c₃ : (noteOpen β i pid b ⟨K, cm, sum, ct⟩).Complete P.S pid b K cm sum
  swap
  · have c₄ : ¬ (setSent (noteOpen β i pid b ⟨K, cm, sum, ct⟩) (lifted g a.2 w β)).Complete P.S pid b K cm sum := c₃
    simp only [setSent, noteOpen] at c₃ c₄ ⊢
    simp only [c₃, c₄, if_false, onT_pure, avg_pure]; exact same rfl
  obtain ⟨y, l, r⟩ := complete_eq (g := g) (A := a.2) (w := w) (T := T) (T' := T') (β := noteOpen β i pid b ⟨K, cm, sum, ct⟩) (σ := lifted g a.2 w β) (P := P) (pid := pid)
    (b := b) (K := K) (cm := cm) (sum := sum) (fun l => (β.sent (P.S l, pid, b)).elim (0, fun _ => none) (·.2)) fun l hl => by
      have : ∃ x, β.sent (P.S l, pid, b) = some (K, x) ∧ cm l = x.1 := by
        by_cases c : P.S l = i
        · cases StrictMono.injective st (c.trans (me sit).symm)
          rw [c]; rw [hx] at c₁; exact ⟨x, hx, (Option.some.inj c₁).symm⟩
        · obtain ⟨o, ho, k₁, k₂, -⟩ := c₃ l hl
          have ho : β.opens (P.S l, pid, b) = some o := by simpa only [Option.mem_def, noteOpen, update_of_ne (show (P.S l, pid, b) ≠ (i, pid, b) by simp [c])] using ho
          obtain ⟨x, P', k₃, k₄, k₅, -⟩ := ty.blocks.opens _ _ _ _ ho
          cases (seat_place hP st l).symm.trans k₄
          exact ⟨x, k₁ ▸ k₃, k₂ ▸ k₅⟩
      obtain ⟨x, k₁, k₂⟩ := this
      refine ⟨by simp [noteOpen, k₁], by simpa [k₁] using fl.sent _ _ _ _ _ k₁, by simp [k₁, k₂], ?_, by simp [lifted, k₁, seat_place hP st l]⟩
      obtain ⟨_, -, -, -, -, -, -, k⟩ := ty.blocks.sent _ _ _ _ _ k₁; simpa [k₁] using k
  have c₄ : (setSent (noteOpen β i pid b ⟨K, cm, sum, ct⟩) (lifted g a.2 w β)).Complete P.S pid b K cm sum := c₃
  simp only [setSent, noteOpen] at l r c₃ c₄ ⊢
  simp only [c₃, c₄, if_true, onT_map, l, r, PMF.pure_map, avg_pure]; exact same rfl
end StringsStep
open BareStep StringsStep Common Common.Hop in
theorem strings (td : Tidies) (st : Settles) : Strings := by
  intro Γ B
  refine hop_mixed (v := bare) (v' := strung) (sp := CmtCell) (fun _ _ => rfl) B StringsStep.Rel
    (fun g a x => ⟨rfl, (td Γ bare).1, ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ h => (h rfl).elim⟩⟩) (fun g o s t rel _ _ => ?_) fun g x s t F F' rel nl _ W => ?_
  · rw [mixedFinal_eq bare CmtCell g (fun _ => id), mixedFinal_eq strung CmtCell g (fun _ => id), rel.1]; exact le_of_eq rfl
  obtain ⟨s, T⟩ := s; obtain ⟨t, T'⟩ := t
  obtain ⟨rfl, ty, fl⟩ : t = lift g s ∧ _ := rel
  have f : s.2.2.2.1.Fine := not_not.1 fun n => nl ((lost_iff (by decide) _).2 n)
  by_cases al : Allowed s.2.2.1 s.2.2.2.1 2 x
  swap
  · rw [refused (v := bare) (by decide) f al W.lost]; exact zero_le
  obtain ⟨F₀, le, u⟩ := cut_left (x := x) (T := T) td st ty W
  refine le.trans ?_
  by_cases h : isBlock x
  · cases x <;> first | exact h.elim | exact step_commit ty fl f al u | exact step_open ty fl f al u
  · exact step_off ty fl f h u
end Ogive.Three.Proof
