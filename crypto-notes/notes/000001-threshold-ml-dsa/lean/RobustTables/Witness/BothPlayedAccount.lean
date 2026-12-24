import RobustTables.Witness.BothPlayed
import RobustTables.Witness.BothAccount
import RobustTables.Witness.BothMet
import RobustTables.Proof.Both.RowsCount

/-! # Accounts beside the run: after a tally that fails on a false `e_u`, the account of the run is given and answered -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTables.Both (Fns Hid statedOf)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
open Joined Falsely
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

/-- The script up to the verdict of `j`, then the account of `j` on its record, and the answer of `l`. -/
def Falsely.script (b : Name) (j l : p.Party) (a : Name) (c : Fin 256) : J.Player C ((J.Record × Option Prop) ×
    Option ((J.accounting C).Talk × Option J.Y.Γ.Sig) × Option ((c : Ring) → J.Y.carrier c)) := do
  let r ← opening b j a c
  (r, ·) <$> account (onRun b j r.1) j l (.inr (b, r.1))

/-- **After a tally that fails on a false `e_u`, the account of the run is given and answered, from the first state.** Take a batch with no fold and no corrupt preparer. The coordinator
decodes `e_u`, adds 1 at one place, serves the tally with the true root and list, asks the preparer `j` for the account of its run, and hands the summary to the honest holder `l`.
Fix all oracles, streams and keys, with a key that passes its test, caps with room, a hidden piece of the blind whose product with the weight of this place is not zero, coins of
accounts that meet no node, and a signer whose signatures pass. At each end the reply was false, `j` has failed, the run is not broken, the record of `j` holds its revealed entry,
`j` has sent a message with a signature, and `l` has sent values. -/
theorem false_tally_accounted {U : Sets p.Party p.f} {ε : ℝ} (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : Rowing.Roomy J) {key : Key} (hk : KeyTest key.2)
    (w : Hid J C) (Q : ℕ) (g : Fns J C) (t : J.Streams C) (k : Keys J.Y) {b a : Name} {c : Fin 256} {j l : p.Party} (flat : J.R.blocks b = none)
    (free : ∀ i ∈ X.crew b, i ∉ C) (hj : j ∈ X.crew b) (hl : l ∉ C) (ha : a ∈ X.attempts b) (heavy : Weighty (fixedOf w g) b a c)
    (far : ∀ r, Far g (onRun b j r)) (signs : Signs k j) : ∀ y ∈ (run U w Q key g t (script b j l a c) (State.first J C) k).support,
      Failed (fixedOf w g) b j a y.1.1.1 y.1.2.1 y.1.2.2.1 ∧ Served y.1.1.2 := by
  show Ends U w Q key g t (fun r u _ => Failed (fixedOf w g) b j a r.1 u.1 u.2.1 ∧ Served r.2) (script b j l a c) (State.first J C) k
  refine ends_then ((opening_ends fine ok.course hk flat free hj ha heavy).and (ends_kept fine _ (first_kept fine))) ?_
  rintro r ⟨s, K, O⟩ _ ⟨⟨h, rfl, rfl⟩, kept⟩
  obtain ⟨-, -, -, G, hG, -⟩ := kept.records j b _ h.record.1
  have known : s.1.2.1.known ≠ none := fun e => by simp [Both.groundOf, e] at hG
  refine ends_map ((kept_ends (c := .inr (b, r.1)) fine ok kept (free j hj) hl (Option.some_ne_none _) known rfl (if_pos h.record.1)
    (Rowing.roomyAdmitted p X J C b j r.1 ok room (by rw [h.record.2]; omega)) (far _) signs).mono ?_)
  rintro v ⟨_, _, _⟩ _ ⟨served, rfl, rfl⟩
  exact ⟨h, served⟩

/-- **The premises are met** among 4 honest holders with a stock key, for each scheme and each length of digests. For all oracles and streams there are others that keep the
oracles of `Parties` and the streams of words, and meet the premises on the weight and on the nodes. The keys of a correct scheme sign. -/
theorem false_tally_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (key : Key), p.N = 4 ∧ p.f = 1 ∧ key.2 ∈ Stock.key.support ∧
    KeyTest key.2 ∧ ∀ (Γ : Scheme) (n : ℕ), ∃ (b a : Name) (U : Sets p.Party p.f) (J : X.Joint) (j l : p.Party), JointFits J ∅ U Γ n ∧ J.R.blocks b = none ∧
      j ∈ X.crew b ∧ j ≠ l ∧ a ∈ X.attempts b ∧
      (∀ (w : Hid J ∅) (g : Fns J ∅), ∃ (w' : Hid J ∅) (g' : Fns J ∅), w'.1 = w.1 ∧ w'.2.1 = w.2.1 ∧ Both.low g' = Both.low g ∧ (∀ c, Weighty (fixedOf w' g') b a c) ∧ ∀ S, Far g' S) ∧
      ((∀ k ∈ J.Y.Γ.keygen.support, ∀ m, ∀ s ∈ (J.Y.Γ.sign k.2 m).support, ∃ σ, s = some σ ∧ J.Y.Γ.checks k.1 m σ) →
        ∀ k : Keys J.Y, k.key j ∈ J.Y.Γ.keygen.support → Signs k j) := by
  obtain ⟨p, X, _, _, key, hN, hf, hs, hk, all⟩ := joint_flat_met
  refine ⟨p, X, ‹_›, ‹_›, key, hN, hf, hs, hk, fun Γ n => ?_⟩
  obtain ⟨b, a, U, J, j, l, fits, whole, flat, ha, ne⟩ := all Γ n
  refine ⟨b, a, U, J, j, l, fits, flat, whole ▸ mem_univ j, ne, ha, fun w g => ?_, fun h k hb => h _ hb⟩
  obtain ⟨g', mid, -, same, -, far⟩ := both_far_met fits.large.2 (fun | .inl (.inr (.inl (.step _ d _))) => (d, 1) | z => g z : Fns J ∅)
  refine ⟨(w.1, w.2.1, 1), g', rfl, rfl, (congrArg Both.Under.low mid).trans rfl, fun c y => ?_, far⟩
  have one (v : J.R.Sight) : ((fixedOf (w.1, w.2.1, 1) g').coins {} v y).2 = 1 := by
    simp only [Run.Fixed.coins, fixedOf, same]; rfl
  simp [Run.Fixed.next, Run.Fixed.opening, Course.Sight.weight, one]
  simp [fixedOf]

end RobustTables.Witness
