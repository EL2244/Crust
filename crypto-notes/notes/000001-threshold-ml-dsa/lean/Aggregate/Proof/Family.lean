import Aggregate.Statement.Family
import Aggregate.Proof.Bounds
/-! The bounds for each digest of the family. -/
noncomputable section
namespace Aggregate.Proof
open Classical Common Finset Fips204 Form Digest.Family
variable {p : Digest.Family.Params} {Place : Type} [Fintype Place]

theorem familyBinds (h1 : Decoding p) (h2 : DecodingNarrow p) (h3 : WorldTrapdoor p) : FamilyBinds p Place := fun hr =>
  ⟨fun hs K T α s d X hw _ hα hl ho => h1 hr hs _ s α K d X (h3 K T id s α hw (fun _ _ _ _ h => h) hα hl) ho,
    fun K _ α s d X _ hn hα hl ho => h2 hr _ s α K d X (hn α s hα hl) ho⟩

theorem chance_bind {β : Type} (μ : PMF β) (test : β → Closed Prop) :
    Digest.chance (μ.bind fun T => (fun b => decide b) <$> Env.closed.law (test T)) =
      chance (do test (← sample μ)) := by
  have law : ∀ q : Closed Prop, Env.closed.law q True = wp q ind := fun q => by
    have h := chance_eq q
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (wp_ind_ne_top q)).1 h
  have dec : ∀ ν : PMF Prop, ((fun b => decide b) <$> ν : PMF Bool) true = ν True := fun ν => by
    rw [PMF.monad_map_eq_map, PMF.map_apply, tsum_eq_single True]
    · simp
    · intro a ha
      simp [show ¬ a from fun h => ha (eq_true h)]
  simp only [Digest.chance, PMF.bind_apply, dec, law, chance_eq, bind_eq, sample_bind, wp_draw]

theorem familyHides (h : Hiding p) : FamilyHides p Place := fun (test : (Place → KeyMatrix p) → Closed Prop) => by
  have := h fun T : Place → KeyMatrix p => (fun b => decide b) <$> Env.closed.law (test T)
  rw [chance_bind (world p Place) fun w => test w.2, chance_bind] at this
  exact this

variable {X : Xof} {b : Bound} {U n : ℕ} {ε : ℕ → ℝ} {F : Form (mldsa65 X b) (familyDigest p Place)} {A : F.Adversary U}
theorem familyTwoLayer (h : Hiding p) : FamilyTwoLayer p Place X b U n ε F A := fun addr hp he hA =>
  (twoLayer A.machine addr hp).trans (add_le_add (extraction A n ε he hA) (sum_le_sum fun _ _ =>
    add_le_add_left (add_le_add_left (familyHides h _) _) _))
theorem familyByPosition (h : Hiding p) : FamilyByPosition p Place X b U n ε F A := fun he hA =>
  (byPosition A.machine).trans (add_le_add (extraction A n ε he hA) (sum_le_sum fun _ _ =>
    add_le_add_left (add_le_add_left (familyHides h _) _) _))
end Aggregate.Proof
