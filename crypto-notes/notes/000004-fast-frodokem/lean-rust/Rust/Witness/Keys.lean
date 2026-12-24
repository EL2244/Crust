import Rust.Witness.Client
import Rust.Witness.Contracts

/-! # Draws of both kinds, and keys of each kind for each algorithm -/

open Aeneas Aeneas.Std Result fastfrodo fastfrodo.frodo FrodoRust

namespace FrodoAsm.Verus.Kem.Witness

variable [Unspecified]

/-- A processor on which the random source gives `read` and the byte `b` throughout. -/
@[reducible] noncomputable def steady (read : Bool) (b : U8) : Outside :=
  ideal (.Arm .Mla .Two) 0 (fun _ => 0#usize) (fun _ => read) fun _ _ => b

theorem part (read b) (i : Int) (h : 0 ≤ i ∧ i < 7) :
    Seq.subrange (@draw (steady read b) 0).bytes (16 * i) (16 * i + 16) = Seq.new 16 fun _ => b.bv := by
  have e : (@draw (steady read b) 0).bytes = Seq.new 112 fun _ => b.bv := by
    simp [draw, by8, Seq.new, Outside.drawn, Function.comp_def]
  rw [e]; apply Seq.ext <;> grind

theorem accepted_ones : accepted (@draw (steady true 1#u8) 0) :=
  ⟨rfl, by simp [draw], fun i h => by rw [part _ _ i h]; decide⟩

theorem refused_zeros : ¬accepted (@draw (steady true 0#u8) 0) := fun h => h.2.2 0 (by omega) (part _ _ 0 (by omega))

theorem refused_read : ¬accepted (@draw (steady false 1#u8) 0) := fun h => nomatch h.1

open Client

open Challenge.Standard in
theorem standard_keys (gen : GENERATE) (out : EXPOSE_BYTES) (load : FROM_BYTES) (pub : ENCAPSULATION_KEY) (alg : Algorithm) :
    (∃ key seed, key.alg = alg ∧ Standard.Private key (some seed)) ∧
    (∃ key, key.alg = alg ∧ Standard.Private key none) ∧ ∃ key, key.alg = alg ∧ Standard.Public key := by
  let _ := steady true 1#u8
  have : Contracts := contracts ..
  obtain ⟨key, e, a, -⟩ := ok_once (gen alg 0) accepted_ones
  have made := Standard.Private.generate e
  obtain ⟨bytes, -, -, l⟩ := WP.spec_imp_exists (out _ _ made)
  obtain ⟨copy, e', a', -⟩ := ok_of (load alg bytes) (a ▸ l)
  obtain ⟨pk, e'', a'', -⟩ := WP.spec_imp_exists (pub _ _ made)
  exact ⟨⟨key, _, a, made⟩, ⟨copy, a', .from_bytes e'⟩, pk, a''.trans a, .of_private made e''⟩

open Challenge.Ephemeral in
theorem ephemeral_keys (gen : GENERATE) (out : EXPOSE_BYTES) (load : FROM_BYTES) (pub : ENCAPSULATION_KEY_BYTES)
    (load' : PUBLIC_FROM_BYTES) (alg : ephemeral.Algorithm) :
    (∃ key seed, key.alg = alg ∧ Ephemeral.Private key (some seed)) ∧
    (∃ key, key.alg = alg ∧ Ephemeral.Private key none) ∧ ∃ key, key.alg = alg ∧ Ephemeral.Public key := by
  let _ := steady true 1#u8
  have : Contracts := contracts ..
  obtain ⟨key, e, a, -⟩ := ok_once (gen alg 0) accepted_ones
  have made := Ephemeral.Private.generate e
  obtain ⟨bytes, -, -, l⟩ := WP.spec_imp_exists (out _ _ made)
  obtain ⟨copy, e', a', -⟩ := ok_of (load alg bytes) (a ▸ l)
  obtain ⟨pk, -, p⟩ := WP.spec_imp_exists (pub _ _ made)
  obtain ⟨pub, e'', a'', -⟩ := ok_of (load' alg pk) (a ▸ p.2.1)
  exact ⟨⟨key, _, a, made⟩, ⟨copy, a', .from_bytes e'⟩, pub, a'', .from_bytes e''⟩

end FrodoAsm.Verus.Kem.Witness
