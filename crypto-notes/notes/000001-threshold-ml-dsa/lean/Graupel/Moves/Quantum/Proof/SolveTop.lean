import Graupel.Adaptive.Keys.Proof.RowsIdeal
import Graupel.Adaptive.Quantum.Proof.After.Solvers
import Graupel.Adaptive.Quantum.Witness.Claims
import Graupel.Moves.Quantum.Proof.CountAll
import Graupel.Moves.Quantum.Proof.EdgeFront
import Graupel.Moves.Quantum.Proof.SolveHash
import Graupel.Moves.Quantum.Proof.SolveSlots
/-! # Across resharing with calls in superposition: the named solvers, their counts, and standard problems in the bounds -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Solve
open Classical Finset Common Common.Hop Graupel.Falls Graupel.Proof Graupel.Adaptive
open Graupel.Proof.Whole (Pays sided byMark)
open Graupel.Adaptive.After (Drift Signing rate pays_toCore pays_toInner pays_toStatic)
open Graupel.Adaptive.After.Steady (lowest)
open Graupel.Adaptive.After.Steady.Count
set_option exponentiation.threshold 600
variable {S : Source} (D : Drift S) {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (rel : Bool) (A : Adversary F S)

/-! ## The advantages -/
theorem run_central : (Solver.central S F).run A = Steady.central F A := (composes ..).trans (congrArg _ (composes ..))
theorem run_tableless : (Solver.tableless D F).run A = After.tableless D (Steady.central F A) := (composes ..).trans (congrArg _ (run_central F A))
theorem run_fresh : (Solver.freshBlocks D F).run A = After.freshBlocks D (Steady.central F A) :=
  (composes ..).trans (congrArg _ (run_tableless D F A))
theorem run_generator : (Solver.generator D F rel).run A = (After.toBlocks rel D).run (After.tableless D (Steady.central F A)) :=
  (composes ..).trans (congrArg _ (run_tableless D F A))
theorem run_lock (m) : (Solver.lock D F rel m).run A = (Centre.reduction (Sign.setup caps engine) m).run
    ((After.toLock rel D).run (After.freshBlocks D (Steady.central F A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh D F A))))
theorem run_forger : (Solver.forger D F rel).run A =
    (After.toForger rel D).run ((After.toStatic D).run (After.freshBlocks D (Steady.central F A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh D F A))))
theorem run_table {Q : Type} {R : Q → Type} (P : Common.Layer _ (Signing S) _ Unit R Bool) :
    ((Solver.central S F).comp P).run A = P.run (Steady.central F A) := (composes ..).trans (congrArg _ (run_central F A))
theorem cca_map {Q X EK DK CT : Type} {R : Q → Type} (p : PMF X) (g : X → EK × DK) (enc dec) (G : Env Q R) (B) :
    (⟨EK, DK, CT, g <$> sample p, enc, dec⟩ : Common.Kem Q R Key).cca G B = (⟨EK, DK, CT, sample (p.map g), enc, dec⟩ : Common.Kem Q R Key).cca G B := by
  have one (f : EK × DK → Prog Q R Prop) : G.Pr (g <$> sample p >>= f) = G.Pr (sample (p.map g) >>= f) :=
    congrArg (fun h => ((G.start.bind h) True).toReal) (funext fun s => congrArg _ (PMF.bind_map p g fun k => lawWith G.answer (f k) s).symm)
  refine congrArg₂ HSub.hSub ((one _).trans ?_) ((one _).trans ?_) <;>
    exact congrArg G.Pr (bind_congr fun k => bind_congr fun c => bind_congr fun u => congrArg (Prog.via · _) (funext fun x => by cases x <;> rfl))
theorem cca_seeded (σ : Seeded kem) (n) (G B) : ((box L σ n).kem _ _).cca G B = (Solver.problem kem L).cca G B :=
  (cca_map _ σ.gen ..).trans (by rw [← σ.law]; rfl)
theorem names : Solver.Names := fun _ _ _ F rel => by
  refine ⟨fun S D A => ⟨?_, ?_, ?_, ?_⟩, fun S B σ n back => sum_congr rfl fun e _ => cca_seeded σ n _ _, fun A => ?_, fun A => ?_⟩
  · rw [run_collider]; rfl
  · rw [run_generator]; rfl
  · exact sum_congr rfl fun m _ => by rw [run_lock]
  · rw [run_forger, After.advForgery]
  · rw [Solver.Dealt.opening, Solver.Dealt.circular, run_table, run_table]; rfl
  · rw [Solver.Ideal.opening, Solver.Ideal.circular, run_table, run_table]; rfl

/-! ## Profiles and own calls -/
variable (S) in
theorem profile_central : (Solver.central S F).Profile (isOracle F) (lowest S) (max · 2) :=
  profile_mono (Count.profile_below F.base (Edge.profile_front F S) fun _ _ l => max_le_max_right _ l) fun k => by omega
theorem profile_tableless : (Solver.tableless D F).Profile (isOracle F) (onBelow Signer.Call.isOra) (max · 2) :=
  profile_mono (Pass.profile_comp (profile_central S F) (profile_toCore D)) fun k => by omega
theorem profile_fresh : (Solver.freshBlocks D F).Profile (isOracle F) (onBelow Signer.Call.isOra) (max · 2) :=
  profile_mono (Pass.profile_comp (profile_tableless D F) (profile_toInner D)) fun k => by omega
theorem profile_forger : (Solver.forger D F rel).Profile (isOracle F) (fun _ => true) (max · 2) :=
  profile_mono (Pass.profile_comp (Pass.profile_comp (profile_fresh D F) (profile_toStatic D))
    (profile_toForger D rel)) fun k => by simp only [id]; omega
theorem profile_lock (m) : (Solver.lock D F rel m).Profile (isOracle F) (fun _ => false) fun _ => 2 :=
  Pass.profile_comp (Pass.profile_comp (profile_fresh D F) (profile_toLock D rel)) (Signer.profile_centre _ m)
/-- The weight of the own calls above the ideal signer. -/
def above (g e M : ℕ) : ℕ := 12 + (108000 + 2 ^ 21 * (142 + 3 * g + 18050 * e)) * M
variable {A} {M : ℕ} (sends : Sends (isOracle F) A M) (g : ℕ) {e : ℕ} (l : e ≤ 1)
include sends l
attribute [local irreducible] Falls.Owns in
theorem owns_central : ∃ n ≤ above g e M, Owns (Solver.central S F) (isOracle F) (sided (rate (Signer.Call.rate 1 0 g) g) e) A n :=
  have e' (d k : ℕ) : rate (byMark Wide.Steady.looks d k) k = byMark (Wide.Steady.steady (E := E) (L := L) S) d k :=
    funext fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl
  have a := Count.owns_below F.base l (e' 2 _ ▸ Edge.owns_front (e := e) (fun _ => le_rfl) le_rfl sends)
  ⟨_, le_of_eq (by unfold above; ring), a⟩
theorem owns_tableless : ∃ n ≤ above g e M,
    Owns (Solver.tableless D F) (isOracle F) (sided (Sum.elim (Signer.Call.rate 1 0 g) fun _ => g) e) A n :=
  let ⟨_, a, b⟩ := owns_central F sends g l
  ⟨_, by omega, b.comp (pays_toCore D 1 0 g e l).funded⟩
theorem owns_fresh : ∃ n ≤ above g e M,
    Owns (Solver.freshBlocks D F) (isOracle F) (sided (Sum.elim (Signer.Call.rate 1 0 g) fun _ => g) e) A n :=
  let ⟨_, a, b⟩ := owns_tableless D F sends g l
  ⟨_, by omega, b.comp (pays_toInner D 1 0 g e l).funded⟩
theorem owns_forger : ∃ n ≤ above 35 e M + 68, Owns (Solver.forger D F rel) (isOracle F) (sided (byMark (fun _ => true) 1 0) e) A n :=
  let ⟨_, a, b⟩ := owns_fresh D F sends (34 + 1) l
  let ⟨_, _, c⟩ := funded_toForger D rel l (34 + 1)
  ⟨_, by have : _ ≤ above 35 e M := a; omega, (b.comp (pays_toStatic D 1 0 34 e (34 + 1)).funded).comp c⟩
omit l
theorem counted_forger : Graupel.Solver.Counted (Solver.forger D F rel) (isOracle F) (fun _ => true) A 2 (2 ^ 36 * M + 128) :=
  let ⟨_, a, b⟩ := owns_forger D F rel sends le_rfl
  ⟨⟨_, profile_forger D F rel, rfl⟩, b.own (by rintro (_ | _) <;> rfl) (by unfold above at a; omega)⟩
theorem counted_generator : Graupel.Solver.Counted (Solver.generator D F rel) (isOracle F) (fun _ => false) A 2 (2 ^ 36 * M + 128) :=
  let ⟨_, a, b⟩ := owns_tableless D F sends 133 le_rfl
  ⟨⟨_, Pass.profile_comp (profile_tableless D F) (profile_toBlocks D rel), rfl⟩,
    (b.comp (pays_toBlocks D rel).funded).own (by rintro (_ | _) <;> rfl) (by unfold above at a; omega)⟩
theorem counted_table {Q : Type} {R : Q → Type} {P : Common.Layer _ (Signing S) _ Unit R Bool}
    (p : P.Profile (lowest S) (fun _ => false) fun _ => 1) (u : Pays P (fun _ => 0) 1 (rate (Signer.Call.rate 1 0 133) 133) 0 35) :
    Graupel.Solver.Counted ((Solver.central S F).comp P) (isOracle F) (fun _ => false) A 2 (2 ^ 36 * M + 128) :=
  let ⟨_, a, b⟩ := owns_central F sends 133 le_rfl
  ⟨⟨_, Pass.profile_comp (profile_central S F) p, rfl⟩, (b.comp u.funded).own (by rintro (_ | _) <;> rfl) (by unfold above at a; omega)⟩
theorem owns_locked : ∃ n ≤ above 144 1 M + 6, Owns ((Solver.freshBlocks D F).comp (After.toLock rel D)) (isOracle F)
    (sided (byMark Centre.Call.isOracle 1 16) 1) A n :=
  let ⟨_, a, b⟩ := owns_fresh D F sends 144 le_rfl
  ⟨_, by omega, b.comp (pays_toLock D rel).funded⟩
theorem counted_lock (m) : Graupel.Solver.Counted (Solver.lock D F rel m) (isOracle F) (fun _ => false) A 2 (2 ^ 36 * M + 128) := by
  obtain ⟨_, a, b⟩ := owns_locked D F rel sends
  have c := Signer.funded_centre caps engine m
  have p := profile_lock D F rel m
  unfold Solver.lock at p ⊢
  generalize (Solver.freshBlocks D F).comp (After.toLock rel D) = P at b p ⊢
  generalize Centre.reduction (Sign.setup caps engine) m = P' at c p ⊢
  obtain ⟨_, c⟩ := c
  exact ⟨⟨_, p, rfl⟩, (b.comp c).own (by rintro (_ | _) <;> rfl) (by unfold above at a; omega)⟩
theorem hashes_forger : (Solver.forger D F rel).Own (isOracle F) (onBelow fun _ => true) A (2 ^ 29 * (M + 1)) :=
  let ⟨_, a, b⟩ := owns_forger D F rel sends (Nat.zero_le 1)
  b.own (by rintro (_ | _) <;> rfl) (by unfold above at a; omega)
omit sends
/-- The count of moves on all branches holds for the shadow. -/
theorem sends_shadow {B : QuantumAdversary F S} {q d h M n u} (c : Capped F B q d h M n u) : Sends (isOracle F) B.shadow M := fun x => by
  refine Quantum.calls_shadow_skel (c.1.2 x) (fun f u => ?_) (c.2 x).1 _
  generalize 1 = k at u
  induction f generalizing k with
  | ret => trivial
  | draw => exact u.elim
  | ask y _ ih => exact ⟨by simp [u.1], fun r => by simpa using ih r _ (u.2.2 r)⟩
attribute [local irreducible] Law.Calls
theorem lifted : Solver.Lifted := fun E L kem F rel q d h M n u => by
  have room : 2 ^ 36 * M + 128 + 8 ≤ Solver.own M := by unfold Solver.own; omega
  have room' : 2 ^ 36 * M + 128 ≤ Solver.own M := by omega
  refine ⟨fun S D B c => ?_, fun B c => ⟨
      (counted_table F (sends_shadow F c) (profile_later rel _ _) (pays_later rel _ _)).row c.1 room' ?_,
      (counted_table F (sends_shadow F c) (profile_later rel _ _) (pays_later rel _ _)).row c.1 room' ?_⟩, fun B c => ⟨
      (counted_table F (sends_shadow F c) (profile_tabled rel _ _) (pays_tabled rel _ _)).row c.1 room' ?_,
      (counted_table F (sends_shadow F c) (profile_tabled rel _ _) (pays_tabled rel _ _)).row c.1 room' ?_⟩⟩
  · have sends := sends_shadow F c
    have blocks : Asks ((Solver.generator D F rel).run B.shadow ()) (2 ^ 64) := by
      rw [run_generator D F rel B.shadow]; exact After.asks_blocks rel D _
    refine ⟨(counted_collider F S sends).row c.1 (by omega) fun _ => Graupel.Solver.calls_closed _,
      slots F B c.1 (fun x => (c.2 x).1) fun x => (c.2 x).2.1,
      (counted_generator D F rel sends).row c.1 room' fun _ => blocks, fun m => (counted_lock D F rel sends m).row c.1 room' ?_,
      (counted_forger D F rel sends).row c.1 room' fun _ => calls_none _, fun a n m => ?_, hashes_forger D F rel sends,
      Standard.solved c.1 ⟨_, room, counted_forger D F rel sends⟩ (profile_forger D F rel)
        ⟨_, room', counted_generator D F rel sends⟩ blocks⟩
    · rw [run_lock D F rel B.shadow]; exact fun _ => After.asks_lock D rel _ m
    · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forger D F rel) c.1 (by decide)
  · exact (run_table F B.shadow (After.Dealt.toOpening rel)).symm ▸ fun _ => (After.asks_dealt rel _).1
  · exact (run_table F B.shadow (After.Dealt.toCircular rel)).symm ▸ fun _ => (After.asks_dealt rel _).2
  · exact (run_table F B.shadow (After.Ideal.toOpening rel)).symm ▸ fun _ => (After.asks_ideal rel _).1
  · exact (run_table F B.shadow (After.Ideal.toCircular rel)).symm ▸ fun _ => (After.asks_ideal rel _).2

/-! ## Standard problems in the bounds -/
theorem bound_rises {D ε o x e m m' c c' : ℝ} (D0 : 0 ≤ D) (x0 : 0 ≤ x) (c0 : 0 ≤ c) (lm : m ≤ m') (lc : c ≤ c') :
    bound D ε o x e m c ≤ bound D ε o x e m' c' := by
  obtain ⟨r0, r⟩ := Graupel.Sizes.rejection_mono c0 lc
  simp only [bound]; gcongr
theorem boundsWith {x y} (u : x ∈ generatorTerms) (v : y ∈ keyTerms) {D : Drift S} {table Correct} (h : Bounds D table Correct) :
    BoundsWith x y D table Correct := fun E L kem σ F B ε δ γ q d h' M n w z e ok a s b few cap => by
  intro A limit
  have rises (rel : Bool) (ε : ℝ) : Steady.limit F D table σ B rel ε δ γ q d h' M n w ≤ limit rel ε := by
    obtain ⟨-, m, -, k⟩ := (names E L kem F rel).1 S D A
    have asks : Asks ((Solver.generator D F rel).run A ()) (2 ^ 64) := by rw [run_generator]; exact After.asks_blocks rel D _
    have f : (0 : ℝ) ≤ if rel then 2 ^ (1.21 : ℝ) else 1 := by split_ifs <;> positivity
    unfold Steady.limit
    dsimp only
    rw [m, k]
    exact bound_rises (by unfold Adaptive.calls; positivity) (by unfold beside; positivity) (mul_nonneg f ENNReal.toReal_nonneg)
      (add_le_add (add_le_add le_rfl (Top.generator_term u _ asks)) le_rfl) (mul_le_mul_of_nonneg_left (Top.key_term v _) f)
  obtain ⟨a1, a2, a3, a4, a5⟩ := h E L kem σ F B ε δ γ q d h' M n w z e ok a s b few cap
  exact ⟨a1.trans (rises ..), a2.trans (rises ..), a3.trans (rises ..), a4.trans (rises ..), a5.trans (rises ..)⟩
attribute [local irreducible] After.Dealt.table After.Ideal.table in
theorem fromStandard_of (a : Altered) (b : AfterIdeal) : FromStandard := fun _ u _ v => by
  unfold Altered at a; unfold AfterIdeal at b
  have a' := boundsWith u v a
  have b' := boundsWith u v b
  exact ⟨a', b'⟩

/-! ## Codes of the oracles -/
open Graupel.KeySeed Graupel.Adaptive.Steady in
theorem coded : Solver.Coded := fun E L kem F rel => by
  obtain ⟨n, h⟩ := small_input.card
  obtain ⟨m, h'⟩ := (KeySeed.Small.among (V := fun z : Fin 7 => ![Digest, Digest × Rounded, Opener, Up.Pads, Key, Point, Fin 40 → BlindBytes] z)
    [Digest, Digest × Rounded, Opener, Up.Pads, Key, Point, Fin 40 → BlindBytes]
    (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> infer_instance) fun z => by fin_cases z <;> simp).card
  have prf {Z : Type} (f : Z → PrfIn kem.CT) : KeySeed.Small fun z => (f z).Ans := .of_card (max n m) fun z _ => by
    rcases f z with x | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _
    exacts [(h x rfl).imp_right le_max_of_le_left, (h' 4 rfl).imp_right le_max_of_le_right, (h' 4 rfl).imp_right le_max_of_le_right,
      (h' 5 rfl).imp_right le_max_of_le_right, (h' 0 rfl).imp_right le_max_of_le_right, (h' 6 rfl).imp_right le_max_of_le_right,
      (h' 0 rfl).imp_right le_max_of_le_right, (h' 4 rfl).imp_right le_max_of_le_right, (h' 4 rfl).imp_right le_max_of_le_right,
      (h' 4 rfl).imp_right le_max_of_le_right]
  have cell : KeySeed.Small (Wide.Cell.Ans (L := L)) := .of_card m fun
    | .seal (.inl _), _ | .coin _, _ => h' 0 rfl | .seal (.inr _), _ => h' 1 rfl | .gate _, _ => h' 2 rfl | .pad .., _ => h' 3 rfl
  have place : KeySeed.Small (Sums.Place.Ans (L := L)) := .of_card n fun z _ => h (.coins z.j z.string z.u z.x) rfl
  have central (S) : KeySeed.Small (Solver.central S F).V := ((((prf Prod.snd).two (.const Key)).two (.const _)).comp cell).comp
    (place.two ((KeySeed.Small.const Point).two (.const _)))
  have top := (small_inner.two small_label).two small_fixed
  refine ⟨fun S D => ?_, Coded.none.two ((central _).comp top), Coded.none.two ((central _).comp top),
    Coded.none.two ((central _).comp top), Coded.none.two ((central _).comp top)⟩
  have tableless : KeySeed.Small (Solver.tableless D F).V := (central S).comp small_fixed
  have fresh : KeySeed.Small (Solver.freshBlocks D F).V := tableless.comp small_label
  have last : KeySeed.Small (After.toForger rel D).V := by cases rel <;> exact small_inner
  have f : KeySeed.Small (Solver.forger D F rel).V := (fresh.comp small_nothing).comp last
  have g : KeySeed.Small (Solver.generator D F rel).V := tableless.comp (small_inner.two small_label)
  exact ⟨Coded.none.two ((small_oracle.two (.const _)).comp (prf Prod.snd)), Coded.none.two g,
    fun _ => Coded.none.two ((fresh.comp small_nothing).comp small_inner), Coded.two (KeySeed.Small.const Out) f,
    Coded.two (KeySeed.Small.const Out) (f.comp small_nothing), Coded.two (KeySeed.Small.const Out) (f.comp small_nothing),
    fun _ => Coded.none.two (g.comp small_nothing)⟩
end Graupel.Reshare.Moves.Steady.Solve
