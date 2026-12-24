import RobustTables.Witness.Joined.Played
import RobustTables.Witness.Joined.Account
import RobustTables.Witness.Joined.Allowed

/-! # Joined accounts beside the run: after a tally that fails on a false `e_u`, the joined account of the run is given and answered -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (flat Allowed joinedRun)
open RobustTables.Knitting (Fns Hid statedOf)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
open Bench Tally
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

/-- The script up to the verdict of `j`, then the account of `j` on its record, and the answer of `l`. -/
def Tally.script (b : Name) (j l : p.Party) (a : Name) (c : Fin 256) : J.Player C ((J.Record × Option Prop) ×
    Option ((J.accounting C).Talk × Option J.Y.Γ.Sig) × Option ((c : Ring) → J.Y.carrier c)) := do
  let r ← opening b j a c
  (r, ·) <$> account (J.account b j r.1) j l (.inr (b, r.1))

/-- **After a tally that fails on a false `e_u`, the joined account of the run is given and answered, from the first state, under caps of five levels.** Take data with the joined account
of a run as the rule, caps of `2^16` rows, 9 inputs and 5 levels, and a batch with no fold and no corrupt preparer. The coordinator decodes `e_u`, adds 1 at one place, serves the
tally with the true root and list, asks the preparer `j` for the account of its run, and hands the summary to the honest holder `l`. Fix all oracles, streams and keys, with a key
that passes its test, a hidden piece of the blind whose product with the weight of this place is not zero, coins of accounts that meet no node, and a signer whose signatures pass.
At each end the reply was false, `j` has failed, the run is not broken, the record of `j` holds its revealed entry, `j` has sent a message with a signature, and `l` has sent
values. That these values clear `j` is not shown. -/
theorem joined_tally_accounted {θ U Γ n} (fits : KnitFits J θ C U Γ n) {key : Key} (hk : KeyTest key.2)
    (w : Hid J C) (Q : ℕ) (g : Fns J C) (t : J.Streams C) (k : Keys J.Y) {b a : Name} {c : Fin 256} {j l : p.Party} (plain : J.R.blocks b = none)
    (free : ∀ i ∈ X.crew b, i ∉ C) (hj : j ∈ X.crew b) (hl : l ∉ C) (ha : a ∈ X.attempts b) (heavy : Weighty (fixedOf w g) b a c)
    (far : ∀ r, Far g (joinedRun θ b j r)) (signs : Signs k j) : ∀ y ∈ (run U w Q key g t (script b j l a c) (State.first J C) k).support,
      Failed (fixedOf w g) b j a y.1.1.1 y.1.2.1 y.1.2.2.1 ∧ Served y.1.1.2 := by
  have fine := fits.fine; have ok := fits.ok
  show Ends U w Q key g t (fun r u _ => Failed (fixedOf w g) b j a r.1 u.1 u.2.1 ∧ Served r.2) (script b j l a c) (State.first J C) k
  refine ends_then ((opening_ends fine ok.course hk plain free hj ha heavy).and (ends_kept fine _ (first_kept fine))) ?_
  rintro r ⟨s, K, O⟩ _ ⟨⟨h, rfl, rfl⟩, kept⟩
  obtain ⟨-, -, -, G, hG, -⟩ := kept.records j b _ h.record.1
  have known : s.1.2.1.known ≠ none := fun e => by simp [Knitting.groundOf, e] at hG
  refine ends_map ((kept_ends (c := .inr (b, r.1)) fine ok kept (free j hj) hl (Option.some_ne_none _) known rfl (if_pos h.record.1)
    (fits.allowed b j r.1 (by rw [h.record.2]; omega)) (fits.rule ▸ far _) signs).mono ?_)
  rintro v ⟨_, _, _⟩ _ ⟨served, rfl, rfl⟩
  exact ⟨h, served⟩

/-- **The premises are met** among 4 honest holders with a stock key, for each scheme, each length of digests and each list of at most 9,216 bundles a batch. For all oracles and
streams there are others that keep the oracles of `Parties` and the streams of words, and meet the premises on the weight and on the nodes. The keys of a correct scheme sign. -/
theorem joined_tally_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (key : Key), p.N = 4 ∧ p.f = 1 ∧ key.2 ∈ Stock.key.support ∧
    KeyTest key.2 ∧ ∀ (Γ : Scheme) (n : ℕ), ∃ (b a : Name) (U : Sets p.Party p.f) (J₀ : X.Joint) (j l : p.Party), J₀.R.most = 36 ∧ J₀.R.blocks b = none ∧
      j ∈ X.crew b ∧ j ≠ l ∧ a ∈ X.attempts b ∧ ∀ θ : Name → List J₀.Bundle, (∀ b, (θ b).length ≤ 9216) → let J : X.Knit := ⟨J₀, joinedRun θ⟩
        KnitFits J θ ∅ U Γ n ∧ (∀ (w : Hid J ∅) (g : Fns J ∅), ∃ (w' : Hid J ∅) (g' : Fns J ∅), w'.1 = w.1 ∧ w'.2.1 = w.2.1 ∧ Knitting.low g' = Knitting.low g ∧
          (∀ c, Weighty (fixedOf w' g') b a c) ∧ ∀ S, Far g' S) ∧
        ((∀ k ∈ J.Y.Γ.keygen.support, ∀ m, ∀ s ∈ (J.Y.Γ.sign k.2 m).support, ∃ σ, s = some σ ∧ J.Y.Γ.checks k.1 m σ) →
          ∀ k : Keys J.Y, k.key j ∈ J.Y.Γ.keygen.support → Signs k j) := by
  obtain ⟨p, X, _, _, key, hN, hf, hs, hk, all⟩ := knit_flat_met
  refine ⟨p, X, ‹_›, ‹_›, key, hN, hf, hs, hk, fun Γ n => ?_⟩
  obtain ⟨b, a, U, J₀, j, l, fitted, whole, plain, ha, ne⟩ := all Γ n
  refine ⟨b, a, U, J₀, j, l, fitted.1, plain, whole ▸ mem_univ j, ne, ha, fun θ few => ?_⟩
  intro J
  refine ⟨fitted.2 θ few, fun w g => ?_, fun h k hb => h _ hb⟩
  obtain ⟨g', mid, -, same, -, far⟩ := joined_far_met (fitted.2 θ few).large.2 (fun | .inl (.inr (.inl (.step _ d _))) => (d, 1) | z => g z : Fns J ∅)
  refine ⟨(w.1, w.2.1, 1), g', rfl, rfl, (congrArg Knitting.Under.low mid).trans rfl, fun c y => ?_, far⟩
  have one (v : J.R.Sight) : ((fixedOf (J := J) (w.1, w.2.1, 1) g').coins {} v y).2 = 1 := by
    simp only [Run.Fixed.coins, fixedOf, same]; rfl
  simp [Run.Fixed.next, Run.Fixed.opening, Course.Sight.weight, one]
  simp [fixedOf]

end RobustTables.Witness.Knitted
