import Glaze.Finer.Game.Proof.Generated.WireSealsFoldsPads
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFoldsWork` for cells of 11 bits and more signers.
/-! # A move of the adversary, at the desk and under the simulator -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Fold
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
open Gyre.Links (dist)
variable {Γ : Setting} {α β : Type} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {z : Stock π R₀} {test : Pair → Prop} {n : Numbers} {Qr : ℕ}
variable {d : Desk π test} {F : Firsts Γ} {seen : Finset (Party Γ.ρ × Dig)} {i : Party Γ.ρ}

theorem After.of {d' : Desk π test} {a : (α × Desk π test) × Tabs Γ} {r} (h : After C d' F a r) (k : Kept C d d') : After C d F a r :=
  ⟨h.1, h.2.1, h.2.2.1.trans k.2.1, h.2.2.2.1.trans k.2.2.1, h.2.2.2.2.1.trans k.2.2.2.1, h.2.2.2.2.2.trans k.2.2.2.2⟩
variable (C z) in
/-- The pads that the simulator reads. -/
def padRun (test : Pair → Prop) (v : Entries Γ.ρ) (i : Party Γ.ρ) (P : PieceSet Γ.ρ × Party Γ.ρ → Prop) (g : Bench π) :
    On₅ Γ test ((PieceSet Γ.ρ × Party Γ.ρ → B32) × Bench π) :=
  (across (M := Prog (PieceSet Γ.ρ × Party Γ.ρ) fun _ => B32) fun x => if x.2 ∈ C ∧ P x then call x else pure 0).serve (mixedPad C z v i) g
theorem dealing_sim (h : Fits C d.first F seen) (b : Bad C d.game.log) (hi : i ∉ C) (run v t) :
    Sim C z (dealing C n Qr 2 z i run v d) t (lawWith (inner R₀ test n Qr) (do
      let _ ← call (Q := Move (scheme₅ Γ test)) (R := Move.Reply) (.step i run (.inr (.next v)))
      let r ← padRun C z test v i (fun x => Deals i x.1 ∧ x.2 ∉ x.1.1) (bench d t.six F)
      let sealed ← across fun x : PieceSet Γ.ρ × Party Γ.ρ => if ¬ Deals i x.1 ∨ x.2 ∈ x.1.1 ∨ x.2 = i then pure 0 else
        if x.2 ∈ C then (fun s => s.join.getD 0 + r.1 x) <$> askAs x.2 (.read v x.1) else sample (Common.unif B32)
      stepping z i run (.inr (.seal (fun _ => [], sealed))) [] r.2) (d.game, t.five)) (After C d F) := by
  unfold dealing; rw [lawWith_call_seq]
  refine (play_sim b hi run _ t).bind ?_
  rintro ⟨⟨o, d'⟩, t'⟩ ⟨_, _⟩ ⟨rfl, rfl, e₁, k, e₂⟩
  dsimp only at e₁ e₂ k ⊢
  rw [← e₁, ← e₂, lawWith_seq]
  refine (pads_sim (k.2.1 ▸ h) hi v _ t' _).bind ?_
  rintro ⟨p, t₂⟩ _ ⟨rfl, e₃⟩
  dsimp only at e₃ ⊢
  rw [← e₃, lawWith_seq]
  refine (Sim.across (I := fun t s => t = t₂ ∧ s = (d'.game, t₂.five)) ?_ ⟨rfl, rfl⟩).bind ?_
  · rintro x _ _ ⟨rfl, rfl⟩
    split
    · exact .pure ⟨rfl, rfl, rfl⟩
    split
    next c =>
      rw [lawWith_map, askAs, lawWith_call, law_askAs k.1 (by simpa using c)]
      erw [PMF.pure_map, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl⟩
    · rw [if_neg (by simp)]; exact .of_law rfl rfl fun _ => ⟨rfl, rfl, rfl⟩
  · rintro ⟨s, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩
    exact (acting_sim rfl (by exact k.1) hi run _ [] _ F).mono fun _ _ g => g.of k
theorem reading_sim (h : Fits C d.first F seen) (b : Bad C d.game.log) (hi : i ∉ C) (run tr es t) :
    Sim C z (reading C n Qr 2 z i run tr es d) t (lawWith (inner R₀ test n Qr) (do
      let r ← padRun C z test (tr.step 1) i (fun x => Deals x.2 x.1 ∧ i ∉ x.1.1) (bench d t.six F)
      let _ ← across fun x : PieceSet Γ.ρ × Party Γ.ρ => if x.2 ∈ C ∧ Deals x.2 x.1 ∧ i ∉ x.1.1 then
        askAs x.2 (.send (tr.step 1) x.1 i ((es x.2).tag.2 (x.1, i) - r.1 x)) else pure none
      stepping z i run (.inr (.next es)) tr r.2) (d.game, t.five)) (After C d F) := by
  unfold reading; rw [lawWith_seq]
  refine (pads_sim h hi _ _ t _).bind ?_
  rintro ⟨p, t₂⟩ _ ⟨rfl, e₃⟩
  dsimp only at e₃ ⊢
  obtain ⟨r, e⟩ := law_mail (R₀ := R₀) (n := n) (Qr := Qr) (i := i) b (tr.step 1) (fun x => (es x.2).tag.2 (x.1, i) - p x) t.five
  rw [lawWith_seq, e, PMF.pure_bind, ← e₃]
  simp only [lt_self_iff_false, false_and, if_false, across, each_pure, map_pure, pure_bind, exists_false]
  have q (d : Desk π test) (s) : d.mail (tr.step 1) i (fun _ => False) s = d := by simp [Desk.mail, Desk.setBoard, Desk.board]
  rw [q]
  exact (acting_sim rfl (by exact b) hi run _ tr t₂ F).mono fun _ _ g => g.of ⟨b, rfl, rfl, rfl, rfl⟩
theorem checked_sim (b : Bad C d.game.log) (hi : i ∉ C) (run) (c : Prop) [Decidable c] (a) {t : Tabs Γ} {go : Desk π test → _} {go'}
    (h : Sim C z (go (d.enter C a)) t (lawWith (inner R₀ test n Qr) go' ((d.enter C a).game, t.five)) (After C (d.enter C a) F)) :
    Sim C z (if c then go (d.enter C a) else acting C n Qr 2 z i run (.inr (.seal (fun _ => [], 0))) [] d) t (lawWith (inner R₀ test n Qr)
      (if c then (do let _ ← forMembers C none fun l => askAs l (.sign (a l)); go') else stepping z i run (.inr (.seal (fun _ => [], 0))) [] (bench d t.six F))
      (d.game, t.five)) (After C d F) := by
  split
  · obtain ⟨v, e⟩ := law_enter (R₀ := R₀) (n := n) (Qr := Qr) b a t.five
    rw [lawWith_seq, e, PMF.pure_bind]; exact h
  · exact acting_sim rfl b hi _ _ _ _ _

variable (C) in
/-- The relation after a step: a first message clashed, or both sides are in step. -/
def Done (a : (α × Desk π test) × Tabs Γ) (r : (α × Bench π) × Config (scheme₅ Γ test) × Tab (Hashes₅ Γ)) : Prop :=
  a.1.2.clash ∨ ∃ F, r = ((a.1.1, bench a.1.2 a.2.six F), a.1.2.game, a.2.five) ∧ Bad C a.1.2.game.log ∧ Fits C a.1.2.first F a.1.2.seen
theorem After.done {a : (α × Desk π test) × Tabs Γ} {r} (g : After C d F a r) (h : Fits C d.first F d.seen) : Done C a r :=
  .inr ⟨F, g.1, g.2.1, by rw [g.2.2.1, g.2.2.2.1]; exact h⟩
theorem Fits.add {G} (h : Fits C G F seen) {b : Body Γ.ρ} (new : (i, b.digest) ∉ seen) (run) {s s' : Party Γ.ρ → Shared32} (e : ∀ l ∈ C, s' l = s l) :
    Fits C (update G (i, run) (.some (b, s))) (update F (i, run) (.some (b, s'))) (insert (i, b.digest) seen) := by
  refine ⟨fun k y g => ?_, fun k g => ?_, fun j r r' y y' g g' q => ?_, fun j r y g => ?_⟩
  · by_cases c : k = (i, run)
    · subst c; rw [update_self] at g ⊢; cases g; exact ⟨_, rfl, rfl, e⟩
    · rw [update_of_ne c] at g ⊢; exact h.some k y g
  · by_cases c : k = (i, run)
    · subst c; rw [update_self] at g; cases g
    · rw [update_of_ne c] at g ⊢; exact h.none k g
  · by_cases c : (j, r) = (i, run) <;> by_cases c' : (j, r') = (i, run)
    · cases c; cases c'; rfl
    · cases c; rw [update_self] at g; cases g; rw [update_of_ne c'] at g'; exact (new (by simpa [← q] using h.seen _ _ _ g')).elim
    · cases c'; rw [update_self] at g'; cases g'; rw [update_of_ne c] at g; exact (new (by simpa [q] using h.seen _ _ _ g)).elim
    · rw [update_of_ne c] at g; rw [update_of_ne c'] at g'; exact h.once j r r' y y' g g' q
  · by_cases c : (j, r) = (i, run)
    · cases c; rw [update_self] at g; cases g; exact mem_insert_self ..
    · rw [update_of_ne c] at g; exact mem_insert_of_mem (h.seen j r y g)
theorem working_sim (h : Fits C d.first F d.seen) (b : Bad C d.game.log) (hi : i ∉ C) (run x t) :
    Sim C z (working C n Qr 2 z i run x d) t (lawWith (inner R₀ test n Qr) (wiringStep C z i run x (bench d t.six F)) (d.game, t.five)) (Done C) := by
  let d₁ : Desk π test := { d with register.fixed := True }
  have fin {p μ} (s : Sim C z p t μ (After (α := Reply₆ π) C d₁ F)) : Sim C z p t μ (Done C) := s.mono fun _ _ g => g.done h
  have act (x tr) := fin (acting_sim (d := d₁) (n := n) (Qr := Qr) rfl b hi run x tr t F)
  unfold working wiringStep
  rcases x with (⟨c, a⟩ | _ | _ | _ | _) | (⟨es, sigs⟩ | sigs | _)
  · dsimp only
    split
    next inj =>
      rw [if_pos (by exact inj), lawWith_seq]
      refine (Sim.each (I := fun t' s => t' = t ∧ s = (d.game, t.five)) (V := fun l a b => a.1 = b.1 ∧ (l ∈ C → b.2 = a.2)) ?_ ⟨rfl, rfl⟩).bind ?_
      · rintro l _ _ ⟨rfl, rfl⟩
        split
        · exact .pure ⟨⟨rfl, fun _ => rfl⟩, rfl, rfl⟩
        split
        next g => rw [dif_pos (by exact g)]; exact .pure ⟨⟨rfl, fun m => (g.1 m).elim⟩, rfl, rfl⟩
        next g =>
          rw [dif_neg (by exact g)]
          exact .of_law (l := dist (π.kem.encaps (d.register.keys l).2)) (by rw [lawWith_map, law_closed, PMF.map_comp])
            ((lawWith_map ..).trans (by rw [law_closed]; exact PMF.map_comp ..)) fun _ => ⟨⟨rfl, fun _ => rfl⟩, rfl, rfl⟩
      · rintro ⟨e, _⟩ ⟨e', _⟩ ⟨v, rfl, rfl⟩
        dsimp only at v ⊢
        rw [lawWith_seq, ← funext fun l => (v l).1]
        refine (acting_sim (d := { d₁ with count := update d.count i (d.count i + 1) }) rfl b hi run _ [] _ F).bind ?_
        rintro ⟨⟨⟨⟨y, s⟩, notes⟩, d'⟩, t'⟩ _ ⟨rfl, k⟩
        have h' : Fits C d'.first F d'.seen := by rw [k.2.1, k.2.2.1]; exact h
        rcases y with _ | (m | _) | _ | _
        case signed.inl =>
          refine .pure ?_
          by_cases new : (i, m.2.digest) ∈ d'.seen
          · exact .inl (.inr new)
          · exact .inr ⟨_, rfl, k.1, h'.add new run fun l hl => (v l).2 hl⟩
        all_goals exact .pure (.inr ⟨F, rfl, k.1, h'⟩)
    next inj => rw [if_neg (by exact inj)]; exact .pure (.inr ⟨F, rfl, b, h⟩)
  iterate 4 exact act _ _
  · dsimp only [bench]
    rcases d.view (i, run) with _ | ⟨tr, y⟩
    · exact .pure (.inr ⟨F, rfl, b, h⟩)
    refine fin (checked_sim (d := d₁) b hi run _ _ ?_)
    split
    next l => cases List.length_eq_zero_iff.1 l; exact dealing_sim (d := d₁.enter C _) h b hi run es t
    split
    next l =>
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 l
      exact reading_sim (d := d₁.enter C _) h b hi run [v] es t
    · exact acting_sim (d := d₁.enter C _) rfl b hi _ _ _ _ _
  · dsimp only [bench]
    rcases (d.view (i, run)).bind (·.2) with _ | a
    · exact act _ _
    · exact fin (checked_sim (d := d₁) b hi run _ _ (acting_sim (d := d₁.enter C _) rfl b hi _ _ _ _ _))
  · exact act _ _

end Glaze.Game.Generated.Seal.Fold
