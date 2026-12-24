import ExactSeeds.SlotSpecified.Statement.Deployed
import ExactSeeds.Specified.Proof.MovedEngine
import ExactSeeds.SlotBatch.Proof.Joined.MovedKey
import ExactSeeds.SlotBatch.Proof.Joined.MovedReads
/-! # One deployment on the engine as specified serves all corrupt sets -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine (Setting)
open SeedEngine.Specified (Hashing Streaming Sizes)
open ExactSeeds.Joined.Specified.Proof.Shift
open ExactSeeds.Joined.Proof.Moved (perStep_move)
open Joined.Proof.Moved (readCost_move near_of_bijective)
open ExactSeeds.Joined.Move (setting hashing streaming profile)

section Engine
variable {E : Setting} [E.Chosen] (C : Finset E.H) (U : E.Sets) {Y : Hashing E} {X : E.Profile} {z : Sizes}
theorem reads_shift {K : Streaming Y} (h : Reads K X z) : @Reads (setting E C) ⟨U⟩ (hashing C Y) (streaming C K) (profile C X) z :=
  ⟨long_move C h.1, timed_move C h.2.1, suffices_move C h.2.2.1, most_move C h.2.2.2⟩
theorem atSpec_shift (none : E.corrupt = ∅) (pos : 0 ≤ z.δ) {l m c} (h : AtSpec Y X z l m c) :
    @AtSpec (setting E C) ⟨U⟩ (hashing C Y) (profile C X) z l m c := by
  obtain ⟨p, r, cap, few, refused, rest⟩ := h
  have : ((@Setting.perStep (setting E C) ⟨U⟩ : ℕ) : ℝ) ≤ E.perStep := by exact_mod_cast perStep_move C none U
  exact ⟨⟨p.two, p.odd, p.star, p.digest, p.mac⟩, r, cap, few,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this c.cast_nonneg) pos).trans refused, rest⟩
end Engine

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} (C : Finset G.H) (U : SeedEngine.Sets G.H Γ.f) {z : Sizes}
theorem top_shift (h : Reads Z.top S.X z) : Reads (Z.under C U).top (S.under C U).X z := by
  have a := reads_shift (E := S.E) (C.map S.holder.toEmbedding) (S.under C U).E.plus h
  exact ⟨⟨a.1.pos, a.1.near, a.1.one⟩, ⟨a.2.1.near, a.2.1.one⟩, a.2.2.1, fun
    | .inl u => h.2.2.2 (.inl _)
    | .inr _ => Nat.zero_le _⟩

theorem runs_shift (h : ∀ A u, statDist ((unif _).map (Z.read A u)) (unif u.Ans) ≤ z.δ) (A) (u : Use (toward G U)) :
    statDist ((unif _).map ((Z.under C U).read A u)) (unif u.Ans) ≤ z.δ :=
  near_of_bijective (Joined.Proof.Moved.runValue_bijective U u) (h A _)

theorem deploys : Deploys := by
  intro e Γ I z ok fits D U within I'
  obtain ⟨runs, batches, sizes⟩ := (Joined.Proof.deploys Γ ⟨I.G, I.S.J⟩ z.k ⟨fits.runs.1, fun A => (fits.batches A).1⟩).1
    (I.holders D) U within
  have pos : 0 ≤ z.δ := fits.keys.2.1.1.pos
  have none₀ : I.S.E.corrupt = ∅ := fits.keys.1.sets.2.1.trans (map_empty _)
  have none (A) : (I.S.J A).E.corrupt = ∅ := (fits.batches A).1.sets.2.1.trans (map_empty _)
  have steps (A) : (I'.S.J A).stepReads = (I.S.J A).stepReads := steps_move (E := (I.S.J A).E) _
  refine ⟨ok, ⟨⟨Joined.Proof.Moved.fits_move fits.keys.1 within, top_shift _ U fits.keys.2.1, fits.keys.2.2⟩,
      fun A => ⟨(batches A).1, reads_shift (E := (I.S.J A).E) _ _ (fits.batches A).2⟩,
      ⟨runs, runs_shift _ U fits.runs.2⟩, fits.covers, fits.family⟩,
    fun m p c => price_move (E := I.S.E) _ none₀ _ pos m p c, fun A => ⟨steps A, (batches A).2.1, fun n t => ?_⟩,
    fun l l' m n t β brief s => ⟨s.numbers, ⟨atSpec_shift (E := I.S.E) _ _ none₀ pos s.keys.1, fun A => (steps A).trans_le (s.keys.2 A)⟩,
      fun A => atSpec_shift (E := (I.S.J A).E) _ _ (none A) pos (s.batches A), sizes _ _ _ s.runs.1, s.runs.2⟩⟩
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (readCost_move (E := (I.S.J A).E) _ (none A) _ pos ..)) le_rfl) le_rfl) le_rfl

theorem bounded_mono {P : SeedEngine.Setup.Setting} {H C cap strong} {T : SeedEngine.Setup.Setting.Serves S.E Z.top.short P} {F}
    {ok : {B : Type} → {RB : B → Type} → Attacker Z P RB → Prop}
    {rest rest' : {B : Type} → {RB : B → Type} → (B → Option (P.Id × P.H × P.Terms)) → P.Simulator B RB → Attacker Z P RB → ℝ}
    (h : Bounded H C cap strong T F ok rest) (le : ∀ (B : Type) (RB : B → Type) o (V : P.Simulator B RB) A, rest o V A ≤ rest' o V A) :
    Bounded H C cap strong T F ok rest' :=
  ⟨fun W D A q q' a b c => (h.1 W D A q q' a b c).trans (add_le_add le_rfl (le ..)),
    fun D A d q a b c => (h.2 D A d q a b c).trans (add_le_add le_rfl (le ..))⟩

theorem deployed_of (hu : Unforgeable) : Deployed := by
  intro H e Γ I Q L r t β z η ε strong m n ok fits few steps cost terms small D U within I' C
  obtain ⟨ok', f, prices, each, -⟩ := deploys e Γ I z ok fits D U within
  refine ⟨fun A => Prep.Proof.deals _ _ (f.batches A).1.design, ?_⟩
  intro W Y stock
  have u := hu H e Γ _ I'.S (fun A => Prep.Proof.deals _ _ (f.batches A).1.design) I'.Z I'.P I'.T I'.F C Q L r t β z η ε strong m n
    ok' f few (fun A => (each A).1.trans_le (steps A)) (fun A => ((each A).2.2 n t).trans (cost A))
    (fun A => ((each A).2.1 _).trans_le (terms A)) small
  have b : I'.G.bound (more n).runs z.k = I.G.bound (more n).runs z.k := rfl
  have c : allReads I'.G m n t β = allReads I.G m n t β := rfl
  rw [b, c] at u
  refine And.imp (fun v => bounded_mono v fun B RB opens V A => ?_) id u
  exact add_le_add (prices (raw m) m.hashes (allReads I.G m n t β)) le_rfl

theorem deployedAtDesign_of (hd : AtDesign) : DeployedAtDesign := by
  intro X Γ I strong brief Q l l' r t β z m n pre solver ok fits sized few hQ D U within I' C
  obtain ⟨ok', f, -, -, sizes⟩ := deploys _ Γ I z ok fits D U within
  refine ⟨fun A => Prep.Proof.deals _ _ (f.batches A).1.design, ?_⟩
  intro W Y real hard premises
  have u := hd X Γ _ I'.S (fun A => Prep.Proof.deals _ _ (f.batches A).1.design) I'.Z I'.P I'.T I'.F C strong brief Q l l' r t β z m n pre
    solver ok' f (sizes _ _ _ _ _ _ _ sized) few hQ
  exact u
end ExactSeeds.SlotBatch.Joined.Specified.Proof
