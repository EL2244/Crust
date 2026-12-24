import LowerBounds.Generic.Outside.Main
import LowerBounds.Generic.Outside.Witness.Control
/-! # Witnesses: the premises at named schemes, and verdicts that occur -/
noncomputable section
namespace LowerBounds.Generic.Outside.Witness
open Classical Finset Function Common LowerBounds.Exact
open Graupel (Party Key)
open Graupel.Outside (Vouchers Member member G TagInput signed)
attribute [local irreducible] each

/-- The premises of `At87` hold together at 17 of 25, with the counts (2, 0), 16 corrupt holders and one corrupt outsider. -/
theorem at87_met (X : Fips204.Xof) (b b' : Fips204.Bound) (ctx : Bytes) (K : Type) [Fintype K] [Nonempty K] (B' Q : ℕ)
    (enc : Option (standard X b).Γ.Sig → Fin 26473 → Bool) (prf : K → Bytes → (standard X b).Coins)
    (blank : (standard X b).Γ.SK × K) (out : Bytes × (standard X b).Γ.Sig) :
    let ρ := real B' enc prf blank
    ∃ (E : FHE ((standard X b).Γ.SK × K) (standard X b).Γ.PK ρ.m) (encode : Vouched → Bytes),
      Margin ρ E B' ∧ Injective encode ∧ ∀ hash,
      let Λ : Form ρ E := ⟨(show 25 ≤ 128 by decide), signed (deterministic87 X b' ctx) (numbers 128 131 ∪ numbers 0 25) encode id,
        hash, numbers 128 131, numbers 0 25, 2, 0, univ, []⟩
      let A := idle Λ (first 16) (numbers 0 16 ∪ numbers 128 129) out
      (standard X b).Hedged ∧ Λ.Premise A ∧ Λ.Bounded A 0 0 0 ∧ Premises ρ E B' Q (pad ρ E (Λ.lift A) (first 16)) := by
  intro ρ
  obtain ⟨E, B, ⟨h1, h2, h3, -, -⟩, h4, -⟩ := real_witness B' Q enc prf blank out
  refine ⟨E, _, h4, encodings.1, fun hash => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := counts (2, 0, 16, 1) (by decide)
  exact ⟨(Main.at_standard X b).1, c5, fun _ => ⟨trivial, trivial, trivial⟩, h1, h2, h3, c6,
    pad_asks ρ E _ _ Q (Form.lift_asks _ _ Q fun _ => trivial)⟩

/-- In the toy of the control, the tag of the corrupt evaluator on a false hash names it to an honest judge. -/
theorem names_met (tag : Key → TagInput Vouched → Key) (ks : Pairs → Key) (n) (part) :
    let Λ := Control.form tag
    let d : Λ.Fixed := ⟨(), (), (), (), []⟩
    let k : Λ.W.Dealt := ((), fun e i => ks (number e i), fun i e => ks (number e i))
    Λ.replies (Q := Empty) (R := fun _ => Unit) (Control.thief tag) (fun c => pure (Λ.plain k c)) part d
      (.accuse 0 128 [] [] (tag (ks (number 128 0)) (128, 0, Λ.hash (Λ.named d), [], []))) n =
      pure (True, { n with named := 128 :: n.named }) := by
  intro Λ d k
  have m : (128 : Member) ∈ ({128} : Finset Member) ∪ ∅ := by decide
  refine Main.names _ _ _ _ Λ _ k part d n 0 128 [] [] _ ?_ m ⟨⟨m, by decide, by decide⟩, rfl⟩ ?_
  · show (0 : Party) ∉ Finset.image _ ∅
    simp
  · exact fun h => List.cons_ne_nil _ _ h.symm

/-- An accuser with no corrupt party, under a constant function for tags. -/
def liar : (Control.form fun _ _ => 0).Forger := ⟨∅, ∅, fun _ =>
  call (R := Form.Request.Ans) (.accuse 0 128 [] [] (0 : Key)) >>= fun _ => pure ([], false)⟩
/-- A false verdict can occur: under a constant function for tags an honest judge names an honest evaluator surely. -/
theorem misnamed : (Control.form fun _ _ => 0).chance liar ((Control.form fun _ _ => 0).Misnamed liar) = 1 := by
  refine pr_one _ _ fun r hr => ?_
  rw [Form.run_eq, law_bind, law_sample, PMF.mem_support_bind_iff] at hr
  obtain ⟨k, hk, hr⟩ := hr
  rw [law_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, hu, hr⟩ := hr
  have m : (128 : Member) ∈ ({128} : Finset Member) ∪ ∅ := by decide
  have nm (part) (d) (n) := Main.names _ _ _ _ (Control.form fun _ _ => 0) liar k part d n 0 128 [] [] (0 : Key)
    (by show (0 : Party) ∉ Finset.image _ ∅; simp) m ⟨⟨m, by decide, by decide⟩, rfl⟩ (fun h => List.cons_ne_nil _ _ h.symm)
  rw [Form.after] at hr
  erw [Common.serve_seq, Common.serve_call, nm] at hr
  simp only [prog_pure_bind, Common.serve_pure, law_bind, law_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
  obtain ⟨b, -, rfl⟩ := hr
  exact ⟨128, List.mem_cons_self, notMem_empty _⟩

end LowerBounds.Generic.Outside.Witness
