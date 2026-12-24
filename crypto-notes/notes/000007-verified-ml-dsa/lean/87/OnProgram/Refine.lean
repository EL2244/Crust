import OnProgram.Static
import OnProgram.Sign
import OnProgram.Key
import OnProgram.Verify
import OnProgram.Fips
import Signer.Mid
/-! The program refines the specification, and the specification computes the algorithms of FIPS 204. -/
namespace MlDsa.OnProgram
open MlDsa.Signer Lang PPf

theorem bnd {l : Bytes} (h : IsBytes l) : Bnd l.toArray 256 := Bnd.toArray (by decide) h
attribute [local irreducible] keygenO signO Spec.keygen Spec.sign Fips.keyGen Fips.signMu Fips.verify hash stream signMuO
theorem marks_keygen (O : Oracle) {ξ : Bytes} (h : ξ.length = 32) : marks O PCode.keygen [[], [], [], ξ] = keygenO O ξ :=
  Proc.Gives.marks (ins := [[], [], [], ξ]) (by simp only [List.map_cons, List.map_nil, h]; rfl)
    (PCode.keygen.gives O #[] #[] #[] ξ.toArray h)
theorem marks_sign (O : Oracle) (quick ext : Bool) {M sk rnd : Bytes} (hk : sk.length = 4896) (bk : IsBytes sk) (hr : rnd.length = 32) :
    marks O (entry (.sign quick ext)) [[], M, sk, rnd] = signO O quick ext sk M rnd := by
  have f : (entry (.sign quick ext)).head.fits 0 ([[], M, sk, rnd].map (·.length)) = true := by
    simp only [List.map_cons, List.map_nil, hr]; cases quick <;> cases ext <;> rfl
  cases quick <;> cases ext
  · exact Proc.Gives.marks f (PCode.sign.gives O #[] M.toArray sk.toArray rnd.toArray hk (bnd bk) hr)
  · exact Proc.Gives.marks f (PCode.sign_mu.gives O #[] M.toArray sk.toArray rnd.toArray hk (bnd bk) hr)
  · exact Proc.Gives.marks f (PCode.quick.gives O #[] M.toArray sk.toArray rnd.toArray hk (bnd bk) hr)
  · exact Proc.Gives.marks f (PCode.quick_mu.gives O #[] M.toArray sk.toArray rnd.toArray hk (bnd bk) hr)
theorem fit_sign {quick ext : Bool} {M sk rnd : Bytes} (h : Fit (.sign quick ext) [[], M, sk, rnd]) :
    sk.length = 4896 ∧ IsBytes sk ∧ rnd.length = 32 := by
  obtain ⟨_, _, _, e, -, a, b, c, -⟩ := h
  cases e; exact ⟨a, b, c⟩

theorem fine : Fine entry where
  refines O e ins h := by
    cases e with
    | keygen =>
      obtain ⟨ξ, rfl, a, -⟩ := h
      exact (marks_keygen O a).symm ▸ gives_keygen O ξ
    | sign quick ext =>
      obtain ⟨M, sk, rnd, rfl, -, a, b, c, -⟩ := h
      exact (marks_sign O quick ext a b c).symm ▸ gives_sign O quick ext sk M rnd
  checked := checked
  cost := cost
  four := four
/-- The reply of key generation is the output of KeyGen_internal, or empty if a bound on a loop is reached. -/
theorem keygen_is (O : Oracle) (ξ : Bytes) (h : Fit .keygen [[], [], [], ξ]) :
    ∃ r, Gives O (Fips.keyGen ξ) r ∧ ∃ l : List (List Nat),
      marks O PCode.keygen [[], [], [], ξ] = l.map .reveal ++ [.reply (r.getD ([], [])).1 (r.getD ([], [])).2] := by
  obtain ⟨_, e, a, -⟩ := h
  cases e
  rw [marks_keygen O a]; exact fips_keygen O _
/-- The same for Sign_internal, on any 4,896 bytes as the private key; the empty M' gets the empty reply. -/
theorem sign_is (O : Oracle) (quick ext : Bool) (M sk rnd : Bytes) (h : Fit (.sign quick ext) [[], M, sk, rnd]) :
    ∃ r, Gives O (if ext then if M.length = 64 then Fips.signMu sk M rnd else pure none else Fips.sign sk M rnd) r ∧ ∃ l : List (List Nat),
      marks O (entry (.sign quick ext)) [[], M, sk, rnd] = l.map .reveal ++ [.reply (r.getD []) []] := by
  obtain ⟨a, b, c⟩ := fit_sign h
  rw [marks_sign O quick ext a b c]
  unfold signO
  split
  · split
    · exact fips_signMu O ..
    · exact ⟨none, rfl, [], rfl⟩
  · obtain ⟨r, x, y⟩ := fips_signMu O quick sk (stream O .shake256 ((sk.drop 64).take 64 ++ M) 64) rnd
    unfold Fips.sign
    split
    · exact ⟨none, rfl, [], rfl⟩
    · exact ⟨r, gives_bind O (hash_gives O ..) x, y⟩
theorem fit_bytes {e : Signer.Entry} {ins : List Bytes} (h : Fit e ins) : ∀ b ∈ ins, IsBytes b := by
  have z : IsBytes [] := fun _ h => nomatch h
  cases e with
  | keygen => obtain ⟨ξ, rfl, -, a⟩ := h; simp only [List.forall_mem_cons]; exact ⟨z, z, z, a, fun _ h => nomatch h⟩
  | sign => obtain ⟨M, sk, rnd, rfl, a, -, b, -, c⟩ := h; simp only [List.forall_mem_cons]; exact ⟨z, a, b, c, fun _ h => nomatch h⟩
/-- No call of the game faults. -/
theorem no_fault (O : Oracle) {e : Signer.Entry} {ins : List Bytes} (h : Fit e ins) : Ev.fault ∉ marks O (entry e) ins := by
  have k : ∀ (l : List (List Nat)) a b, Ev.fault ∉ (l.map .reveal ++ [.reply a b] : Lang.Events) := fun l a b => by simp
  cases e with
  | keygen =>
    obtain ⟨ξ, rfl, x⟩ := h
    obtain ⟨_, -, l, e⟩ := keygen_is O ξ ⟨ξ, rfl, x⟩
    exact (show marks O (entry .keygen) _ = _ from e) ▸ k l _ _
  | sign quick ext =>
    obtain ⟨M, sk, rnd, rfl, x⟩ := h
    obtain ⟨_, -, l, e⟩ := sign_is O quick ext M sk rnd ⟨M, sk, rnd, rfl, x⟩
    exact e ▸ k l _ _
/-- The verifier replies 1 if Verify_internal accepts, and 0 if it refuses or a bound is reached, or on the empty M'. -/
theorem verify_is (O : Oracle) (pk M σ : Bytes) (h : IsBytes pk ∧ IsBytes M ∧ IsBytes σ) :
    ∃ r, Gives O (Fips.verify pk M σ) r ∧ marks O PCode.verify [pk, M, σ, []] =
      (if pk.length = 2592 ∧ σ.length = 4627 ∧ M ≠ [] then [.reveal σ] else []) ++ [.reply [if r = some true then 1 else 0] []] :=
  Proc.Gives.marks (ins := [pk, M, σ, []]) rfl
    (PCode.verify.gives O pk.toArray M.toArray σ.toArray #[] (bnd h.1) (bnd h.2.2))
attribute [local irreducible] Fips.sign in
/-- A signature under a key of KeyGen_internal verifies. -/
theorem correct (O : Oracle) (ξ pk sk M rnd σ : Bytes) (hk : Gives O (Fips.keyGen ξ) (some (pk, sk)))
    (hs : Gives O (Fips.sign sk M rnd) (some σ)) : Gives O (Fips.verify pk M σ) (some true) := fips_correct O ξ pk sk M rnd σ hk hs
end MlDsa.OnProgram
