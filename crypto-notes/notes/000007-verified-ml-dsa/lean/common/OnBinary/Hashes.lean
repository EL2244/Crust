import OnBinary.Carried
/-! What the code of the hash functions shows. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang

/-- From the function and the addresses and lengths of a call: the leakage of the compiled sponge on zeros. -/
def binHashes : Bool → Dom → List Nat → List (List Nat)
  | false => BinX64.data.sponge srcBin
  | true => BinA64.data.sponge srcBin
theorem real_laid {ε : Type} {D : Data} {S : Source} {entries : List (String × Nat × Nat)} {code : ε → Proc} (hS : S.Ok) (hD : D.Ok (D.laid S) S)
    (places : S.E.all (fun x => entries.lookup x.2.head.name == (D.gate x.2.head).map fun g => (g.2.1, g.1.w + g.1.w')) = true)
    (he : ∀ e, code e ∈ S.E.map (·.2)) {T : Target} (hT : D.T = T) :
    RealBy (written T D.parts D.stack D.hooks entries code) code (D.sponge S) := by
  subst hT
  have m : ∀ e, (key (code e).head.name, code e) ∈ S.E := fun e => by
    obtain ⟨x, hx, k⟩ := List.mem_map.1 (he e)
    rw [← k, ← hS.keys x (by simp [hx])]; exact hx
  have b : Built D (D.laid S) S code := ⟨wide_lowers (D.cfg fun _ => none) _, walks, hS, hD, m⟩
  have e : written D.T D.parts D.stack D.hooks entries code = D.binary code := by
    unfold written Data.binary
    congr 1; funext e
    rw [beq_iff_eq.1 (List.all_eq_true.1 places _ (m e))]
  exact e ▸ b.realBy
theorem real_of {ε : Type} {code : ε → Proc} (he : ∀ e, code e ∈ binEntries) : ∀ i, RealBy (signer code i) code (binHashes i)
  | false => real_laid BinSrc.ok BinX64.ok BinX64.places (BinSrc.entries ▸ he) X64.fast_eq
  | true => real_laid BinSrc.ok BinA64.ok BinA64.places (BinSrc.entries ▸ he) A64.fast_eq
end Small
