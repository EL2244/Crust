import OutsideTables.Proof.Wire.Ties.MovesLate
import OutsideTables.Proof.Wire.Ties.Order

/-! # Keys that show are fresh uniform values -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur Sim coupled_seq coupled_binds coupled_maps coupled_right)
open MoulinTables (Name Item Fp)
open Screens (Done Next)
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {α β : Type}

/-- The two tables agree on all cells of the last board. -/
def Same (F : Cells R) (K : Coarse R) : Prop := ∀ c, F (.inr c) = K c
/-- The keys outside `U` are as in `F`. -/
def Off (U : Secret p → Prop) (F F' : Cells R) : Prop := ∀ c, ¬ U c → F' (.inl c) = F (.inl c)
/-- Code on both sides that ends in equal values, and draws keys in `U` alone. -/
def Along (U : Secret p → Prop) (F₀ : Cells R) (q : Code R α) (F : Cells R) (q' : Work R β) (K : Coarse R) (P : α → β → Prop) : Prop :=
  Coupled (fun r r' => P r.1 r'.1 ∧ Same r.2 r'.2 ∧ Off U F₀ r.2) 1 0 (right q F) (left q' K)
variable {U : Secret p → Prop} {F₀ F : Cells R} {K : Coarse R}
theorem along_up (s : Same F K) (o : Off U F₀ F) {P : α → Prop} {q : Work R α} (h : Leaves P q) :
    Along U F₀ (up q) F q K fun a b => a = b ∧ P b := by
  unfold Along
  rw [right_up, show (fun c => F (.inr c)) = K from funext s]
  have := coupled_maps (Rel := fun (r : α × Cells R) (r' : α × Coarse R) => (r.1 = r'.1 ∧ P r'.1) ∧ Same r.2 r'.2 ∧ Off U F₀ r.2) (left q K)
    (f := fun r => (r.1, merge F r.2)) (g := id) fun r hr => ⟨⟨rfl, lawWith_leaves h K r hr⟩, fun _ => rfl, o⟩
  rwa [PMF.map_id] at this
theorem Off.mono {U' : Secret p → Prop} (o : Off U F₀ F) (m : ∀ c, U c → U' c) : Off U' F₀ F := fun c h => o c fun u => h (m c u)
theorem Along.bind {γ δ : Type} {U' : Secret p → Prop} {q : Code R α} {q' : Work R β} {P} {f : α → Code R γ} {g : β → Work R δ} {Q : γ → δ → Prop}
    (h : Along U' F₀ q F q' K P) (k : ∀ a b F K, P a b → Same F K → Off U' F₀ F → Along U F₀ (f a) F (g b) K Q) :
    Along U F₀ (q >>= f) F (q' >>= g) K Q := by
  unfold Along left right
  rw [lawWith_seq, lawWith_seq]
  exact coupled_seq h fun r r' e => k _ _ _ _ e.1 e.2.1 e.2.2
theorem Along.map {γ : Type} {q : Code R α} {q' : Work R β} {f : α → γ} {Q : γ → β → Prop} (h : Along U F₀ q F q' K fun a b => Q (f a) b) :
    Along U F₀ (f <$> q) F q' K Q := by
  unfold Along right
  rw [lawWith_map, ← PMF.map_id (left q' K)]; exact Coupled.map h
theorem along_draw (μ : PMF α) (s : Same F K) (o : Off U F₀ F) : Along U F₀ (sample μ) F (sample μ) K Eq := by
  have := along_up (P := fun _ => True) (q := sample μ) s o fun _ => trivial
  exact Coupled.mono this (fun _ _ e => ⟨e.1.1, e.2⟩) le_rfl le_rfl
theorem each_ite {G : Type} [Fintype G] [Zero G] (n : ℕ) (S : Fin n → Prop) :
    (each n fun t => if S t then unif G else pure 0) = (unif (Fin n → G)).map fun k t => if S t then k t else 0 := by
  rw [unif_pi]
  induction n with
  | zero => exact ((PMF.pure_map ..).trans (congrArg _ (Subsingleton.elim _ _))).symm
  | succ n ih =>
    have one : (if S 0 then unif G else pure 0) = (unif G).map fun a => if S 0 then a else 0 := by
      split_ifs
      exacts [(PMF.map_id _).symm, (PMF.map_const ..).symm]
    rw [each, each, ih, one]
    refine (PMF.bind_map ..).trans (Eq.trans (congrArg _ (funext fun a => ?_)) (PMF.map_bind ..).symm)
    refine (PMF.bind_map ..).trans (Eq.trans (congrArg _ (funext fun v => ?_)) (PMF.map_bind ..).symm)
    refine Eq.trans (congrArg PMF.pure (funext fun t => ?_)) (PMF.pure_map ..).symm
    cases t using Fin.cases <;> rfl
/-- Fresh keys are uniform draws. -/
theorem along_keys (g : Given C Cs) {G : Type} [Fintype G] [Zero G] (y : Item) (c : p.Helper → Secret p) (inj : Injective c) (f : p.Helper → Code R G)
    (put : (a : p.Helper) → G → Fine.Val R (.inl (c a))) (fill : ∀ a, Fills (Fine.law R) (f a) (.inl (c a)) (unif G) (put a))
    (s : Same F K) (o : Off U F₀ F) (new : ∀ a, F (.inl (c a)) = none) (u : ∀ a, U (c a)) :
    Along U F₀ (keys C y f) F (masked C y <$> sample (unif (p.Place → G))) K Eq := by
  obtain ⟨fin, law, ends⟩ := each_fresh (ν := Fine.law R) (S := (p.keeper y · ∉ C)) (z := fun t => .inl (c (p.keeper y t))) (put := fun t => put _)
    (μ := fun _ => unif G) (f := fun t => if p.keeper y t ∉ C then f (p.keeper y t) else pure 0) (d := 0) (fun t h => by rw [if_pos h]; exact fill _)
    (fun t h => if_neg h) (fun _ _ _ _ e => g.ok.keepers.1 y (inj (Sum.inl.inj e))) (T := F) fun _ _ => new _
  unfold Along left right keys
  rw [law, each_ite, PMF.map_comp, lawWith_map, lawWith_sample, PMF.map_comp]
  refine coupled_maps _ fun v _ => ⟨funext fun t => ?_, fun z => ((ends _).2 _ fun _ _ => Sum.inl_ne_inr).trans (s z), fun x hx => ?_⟩
  · simp only [masked, comp_apply]; congr
  · exact ((ends _).2 _ fun t _ e => hx (by cases e; exact u _)).trans (o x hx)

/-- A key is drawn only at the last message of its item. -/
def Shown (Cs : Finset p.Holder) (B : Board R) : Secret p → Prop | .seed n _ => Listed Cs B n | .tok n _ | .two n .. => Answered Cs B n
theorem Shown.next {B B' : Board R} {c} (h : Shown Cs B c) (n : Next B B') : Shown Cs B' c := by
  cases c
  exacts [Answered.next h n, Answered.next h n, Listed.next h n]
def Level (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (s : (Board R × Side R) × Cells R) (t : Board R × Coarse R) : Prop :=
  s.1.1 = t.1 ∧ Tidy C Cs cap t.1 ∧ Same s.2 t.2 ∧ ∀ c, s.2 (.inl c) ≠ none → Shown Cs t.1 c
/-- The last board, with the draws of a last Answer in the order of the middle board. -/
def lately (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) : Host R
  | .send j (.answer l i π v e), B =>
    if Last C Cs cap B j (.answer l i π v e) then late C Cs j l i π v e B else lock C Cs cap (.send j (.answer l i π v e)) B
  | x, B => lock C Cs cap x B
theorem lock_last {B : Board R} {j l} (h : Last C Cs cap B j l) : lock C Cs cap (.send j l) B =
    sample (unif (Seeds p)) >>= fun e₀ => sample (unif l.Msg) >>= lockBy C Cs j l B e₀ := (if_pos h.1).trans (lock_send h.2.1 False)
theorem blur_lately (x : Post R) (B : Board R) : Blur (Cell.law R) (lately C Cs cap x B) (lock C Cs cap x B) := by
  unfold lately
  split
  · split_ifs with h
    · rw [lock_last h]; exact blur_late h.2.2
    · exact Blur.refl _
  · exact Blur.refl _
theorem lockBy_list {B : Board R} {j} {l : Listing p} (last : (l.signers \ Cs).erase j ⊆ B.who (.list l)) (e₀ u u') :
    lockBy C Cs j (.list l) B (masked C (.coin l.coin) e₀) u = lockBy C Cs j (.list l) B e₀ u' := by
  have this (n) : l.mix C n (masked C (.coin l.coin) e₀) = l.mix C n e₀ := funext fun t => by
    simp only [Listing.mix, masked]; split_ifs <;> rfl
  simp only [lockBy, fakeWith, Label.listing]
  erw [this, if_pos last, if_pos last]

/-- The step of both hosts, from code along which keys of shown items are drawn. -/
theorem level_of {x : Post R} {B : Board R} {S : Side R} {q : Code R (x.Reply × Board R × Side R)} {q' : Work R (x.Reply × Board R)}
    (old : ∀ c, F (.inl c) ≠ none → Shown Cs B c)
    (h : Along U F q F q' K fun a b => (a.1 = b.1 ∧ a.2.1 = b.2) ∧ Tidy C Cs cap b.2 ∧ Next B b.2 ∧ ∀ c, U c → Shown Cs b.2 c) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Level C Cs cap r.2 r'.2) 1 0 ((right q F).map fun r => (r.1.1, r.1.2, r.2))
      ((left q' K).map fun r => (r.1.1, r.1.2, r.2)) :=
  Coupled.map (Coupled.mono h (fun _ _ e => ⟨e.1.1.1, e.1.1.2, e.1.2.1, e.2.1, fun c hc => by
    by_cases u : U c
    exacts [e.1.2.2.2 c u, (old c (e.2.2 c u ▸ hc)).next e.1.2.2.1]⟩) le_rfl le_rfl)
theorem sim_late (g : Given C Cs) : Sim (Level C Cs cap) (under (ro (Fine.law R)) (mid C Cs cap)) (under (ro (Cell.law R)) (lately C Cs cap)) := by
  rintro x ⟨⟨B, S⟩, F⟩ ⟨_, K⟩ ⟨rfl, t, s, old⟩
  have plain (x : Post R) : Coupled (fun r r' => r.1 = r'.1 ∧ Level C Cs cap r.2 r'.2) 1 0
      ((right (plain C Cs cap x (B, S)) F).map fun r => (r.1.1, r.1.2, r.2)) ((left (lock C Cs cap x B) K).map fun r => (r.1.1, r.1.2, r.2)) :=
    level_of (S := S) (U := fun _ => False) old (Along.map (Coupled.mono (along_up s (fun _ _ => rfl) (lock_tidy t x))
      (fun _ _ e => ⟨⟨⟨congrArg Prod.fst e.1.1, congrArg Prod.snd e.1.1⟩, e.1.2.1, e.1.2.2, nofun⟩, e.2⟩) le_rfl le_rfl))
  /- The end of a last message. -/
  have fin {j l} (h : Last C Cs cap B j l) {U : Secret p → Prop} (u : ∀ B', Done Cs B' l → ∀ c, U c → Shown Cs B' c) (e₀ m) (S' : Side R) {F₁ K₁}
      (s : Same F₁ K₁) (o : Off U F F₁) : Along U F ((fun r => (r.1, r.2, S')) <$> up (lockBy C Cs j l B e₀ m)) F₁ (lockBy C Cs j l B e₀ m) K₁
        fun a b => (a.1 = b.1 ∧ a.2.1 = b.2) ∧ Tidy C Cs cap b.2 ∧ Next B b.2 ∧ ∀ c, U c → Shown Cs b.2 c :=
    Along.map (Coupled.mono (along_up s o (lockBy_noted t h.1 h.2.1 e₀ m)) (fun _ _ e => ⟨⟨⟨congrArg Prod.fst e.1.1, congrArg Prod.snd e.1.1⟩, e.1.2.1,
      e.1.2.2.1, e.1.2.2.2.elim fun m n => u _ (n.done (h.done m))⟩, e.2⟩) le_rfl le_rfl)
  have new {c} (h : ¬ Shown Cs B c) : F (.inl c) = none := by_contra fun n => h (old c n)
  rcases x with _ | _ | _ | _ | _ | ⟨j, l | _ | _ | ⟨l, i, π, v, e⟩ | _⟩ | _ | _
  any_goals exact plain _
  · simp only [under, mid, lately]
    split_ifs with h
    swap
    · exact plain _
    refine level_of (x := .send j (.list l)) (S := S) (U := fun c => ∃ a, c = .seed l.coin a) old ?_
    rw [lock_last h]
    have k := (along_keys g (.coin l.coin) (.seed l.coin) (fun _ _ e => by cases e; rfl) (fun a => key (.seed l.coin a)) (fun _ => id)
      (fun _ => fills_call _) (U := fun c => ∃ a, c = .seed l.coin a) s (fun _ _ => rfl) (fun a => new (t.not_listed h)) fun a => ⟨a, rfl⟩)
    have e (e₀) : (sample (unif (Label.list l : Label R).Msg) >>= lockBy C Cs j (.list l) B e₀) =
        sample (unif (Label.list l : Label R).Msg) >>= fun _ => lockBy C Cs j (.list l) B (masked C (.coin l.coin) e₀) 0 :=
      congrArg _ (funext fun u => (lockBy_list h.2.2 ..).symm)
    simp only [e]
    rw [show (sample (unif (Seeds p)) >>= fun e₀ => sample (unif (Label.list l : Label R).Msg) >>= fun _ =>
        lockBy C Cs j (.list l) B (masked C (.coin l.coin) e₀) 0) = (masked C (.coin l.coin) <$> sample (unif (Seeds p))) >>= fun k =>
        sample (unif (Label.list l : Label R).Msg) >>= fun _ => lockBy C Cs j (.list l) B k 0 from rfl]
    refine k.bind ?_
    rintro k _ F₁ K₁ rfl s o
    exact coupled_right _ fun _ _ => fin h (fun B' d c ⟨a, e⟩ => e ▸ ⟨l, rfl, d⟩) _ _ _ s o
  · simp only [under, mid, lately]
    split_ifs with h
    swap
    · exact plain _
    let U (c : Secret p) := ∃ a, c = .tok (l.at i).attempt a ∨ ∃ b, c = .two (l.at i).attempt a b
    have u (B' : Board R) (d : Done Cs B' (.answer l i π v e)) (c) (k : U c) : Shown Cs B' c := by
      obtain ⟨a, rfl | ⟨b, rfl⟩⟩ := k <;> exact ⟨l, i, π, v, e, rfl, d⟩
    have no := (t.answer_last h).2.1
    refine level_of (x := .send j (.answer l i π v e)) (S := S) (U := U) old ?_
    have end' := fin h u 0
    simp only [answers, late, draws, bind_assoc]
    refine (along_up (U := fun _ => False) s (fun _ _ => rfl) (MoulinTables.Wire.Locks.leaves_all _)).bind ?_
    rintro e' _ F₁ K₁ ⟨rfl, -⟩ s o
    split_ifs with fair two
    all_goals simp only [bind_assoc, pure_bind]
    rotate_left 2
    · refine (along_draw _ s o).bind ?_
      rintro m _ F₂ K₂ rfl s o
      exact end' _ _ s (o.mono nofun)
    all_goals
      refine (along_keys g (.attempt (l.at i).attempt) (.tok (l.at i).attempt) (fun _ _ e => by cases e; rfl) (fun a => key (.tok (l.at i).attempt a))
        (fun _ => id) (fun _ => fills_call _) (U := fun c => ∃ a, c = .tok (l.at i).attempt a) s (o.mono nofun)
        (fun a => (o _ id).trans (new no)) fun a => ⟨a, rfl⟩).bind ?_
      rintro k _ F₂ K₂ rfl s o
      refine (along_up s o (MoulinTables.Wire.Locks.leaves_all _)).bind ?_
      rintro w _ F₃ K₃ ⟨rfl, -⟩ s o
      refine (along_draw _ s o).bind ?_
      rintro m _ F₄ K₄ rfl s o
    · refine (along_keys g (.attempt (l.at i).attempt) (.two (l.at i).attempt · _) (fun _ _ e => by cases e; rfl) (fun a => key (.two (l.at i).attempt a _))
        (fun _ => id) (fun _ => fills_call _) (U := U) s (o.mono fun _ ⟨a, e⟩ => ⟨a, .inl e⟩)
        (fun a => (o _ fun ⟨_, e⟩ => by cases e).trans (new no)) fun a => ⟨a, .inr ⟨_, rfl⟩⟩).bind ?_
      rintro k' _ F₅ K₅ rfl s o
      exact end' _ _ s o
    · exact end' _ _ s (o.mono fun _ ⟨a, e⟩ => ⟨a, .inl e⟩)

theorem moves : Moves := fun p R C Cs cap E g => by
  have a := (sim_late (R := R) (cap := cap) g).under (s := (({}, {}), fun _ => none)) (t := ({}, fun _ => none))
    ⟨rfl, tidy_start, fun _ => rfl, fun _ h => (h rfl).elim⟩
  exact (a.trans (Blur.run blur_lately {} fun _ => none)) Prop E ind ind_le_one

end OutsideTables.Wire.Ties
