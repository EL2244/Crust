import Witness.Isolated.Sets
/-! # The names of the functions that prepare keys in the claim `prepared`, and the parameter set of each name -/
set_option synthInstance.maxSize 100000
set_option maxRecDepth 100000
namespace PQ.Isolated.Named
open NistP.Edge Controls Api Api.Claims Spec Schemes
open Standards.Fips203 (ML_KEM_512 ML_KEM_768 ML_KEM_1024)
open Standards.Fips204 (ML_DSA_44 ML_DSA_65 ML_DSA_87)

variable {A : Arch} {cpu : Nat} {f : String}

/-! ## A library that lacks the function -/

def nothing : Below := over fun _ _ _ => none

/-- A function on prepared keys that the statement does not list, so that only the call that prepares the key is left. -/
abbrev unlisted : Use := ⟨"", MlDsa.muC, 0, 0⟩

theorem lacking {n size pre key} {φ : Ptr → Bytes → Mem → Prop} (no : A.text.funcs.lookup f = none ∧ f ∉ enters ∧ f ∉ leaves) (len : List.length key = size)
    (ok : pre [key]) : ¬∀ m p q key, (taking [.scratch n, .input size] pre).Admits nothing.P m [.ptr p, .ptr q] [key] →
      ∃ v m' l, Runs A nothing f [.int cpu, .ptr p, .ptr q] m v m' l ∧ φ p key m' := fun s => by
  have r : Ready (taking [.scratch n, .input size] pre).sig.params [blank n, cells key] := blanks (by decide) (strings len (l := []) (c := []) trivial)
  obtain ⟨m, args, a, b, d, t, same⟩ := r.call nothing.P
  match args, t with
  | [.ptr p, .ptr q], t =>
    obtain ⟨_, _, _, r, -⟩ := s m p q key ⟨a, b, d, (t.sees (g := (taking [.scratch n, .input size] pre).sig)).1.trans (by
      rw [same]; exact congrArg ([·]) (view_whole ((length_cells _).trans len))), ok⟩
    cases answered no r

/-- The library has the functions of the list alone, and they return 0. -/
def only (l : List String) : Arch := idle (l.map (·, 3))

section
open Kem Kem.Claims Twin.Kem

theorem prepare_ek : ¬∀ m p q key, MlKem.Prepared (only ["fastpq_mlkem512_prepare_dk", "fastpq_mlkem768_prepare_ek"]) nothing 1 on
    [[("512", ML_KEM_512), left, m, p, q, key, unlisted]] := fun s =>
  lacking (by decide +kernel) ((inputs _ (.head _)).2.1 [] (.head _)).1 (ek_samples (P := ML_KEM_512) (.head _)) fun m p q k => s m p q k (.head _)

theorem prepare_dk : ¬∀ m p q key, MlKem.Prepared (only ["fastpq_mlkem512_prepare_ek"]) nothing 1 on
    [[("512", ML_KEM_512), right, left, m, p, q, key, unlisted]] := fun s =>
  have z : (zeros 32).length = 32 := rfl
  have len := (dk_parts Kem.p512 (Kem.Claims.length_H (ekWith Kem.p512 [])) z).1
  have ends := (ends (P := ML_KEM_512) (length_seedOf (P := ML_KEM_512) (length_ekOf (P := ML_KEM_512) len))).1 (dk_ends (P := Kem.p512) (.head _) (Kem.Claims.length_H (ekWith _ [])) z)
  lacking (by decide +kernel) len ends fun m p q k => s m p q k (.head _)
end

theorem prepare_sk : ¬∀ m p q key, MlDsa.Prepared (only ["fastpq_mldsa44_prepare_pk", "fastpq_mldsa65_prepare_sk"]) nothing 1 on
    [[("44", ML_DSA_44), left, m, p, q, key, unlisted]] := fun s =>
  lacking (key := .replicate (MlDsa.skBytes ML_DSA_44) 0) (by decide +kernel) List.length_replicate trivial fun m p q k => s m p q k (.head _)

theorem prepare_pk : ¬∀ m p q key, MlDsa.Prepared (only ["fastpq_mldsa44_prepare_sk"]) nothing 1 on
    [[("44", ML_DSA_44), right, left, m, p, q, key, unlisted]] := fun s =>
  lacking (key := .replicate (MlDsa.pkBytes ML_DSA_44) 0) (by decide +kernel) List.length_replicate trivial fun m p q k => s m p q k (.head _)

/-! ## A generation that returns 0, where every other name gives the public key -/

/-- As `Schemes.ungenerated`, on the seed `ξ` alone. -/
theorem ungenerated {B : Below} {size n seed pre ξ} {fails : List Bytes → Prop} {φ : Ptr → Ptr → Mem → Prop} (h : Zero A f 4) (len : List.length ξ = seed)
    (ok : pre [ξ]) (no : ¬fails [ξ]) : ¬∀ m o p q, (taking [.output size, .scratch n, .input seed] pre).Admits B.P m [.ptr o, .ptr p, .ptr q] [ξ] →
      ∃ v m' l, Runs A B f [.int cpu, .ptr o, .ptr p, .ptr q] m v m' l ∧ (v = .int 0 ∧ fails [ξ] ∨ v ≠ .int 0 ∧ φ o p m') := fun s => by
  have r : Ready (taking [.output size, .scratch n, .input seed] pre).sig.params [blank size, blank n, cells ξ] :=
    blanks (by decide) (blanks (by decide) (strings len (l := []) (c := []) trivial))
  obtain ⟨m, args, a, b, d, t, same⟩ := r.call B.P
  match args, t with
  | [.ptr o, .ptr p, .ptr q], t =>
    obtain ⟨_, _, _, r, k⟩ := s m o p q ⟨a, b, d, (t.sees (g := (taking [.output size, .scratch n, .input seed] pre).sig)).1.trans (by
      rw [same]; exact congrArg ([·]) (view_whole ((length_cells _).trans len))), ok⟩
    exact k.elim (no ·.2) (·.1 (Zero.value h r).1)

section
open Kem Kem.Claims Twin.Kem

macro_rules | `(tactic| deny) => `(tactic| first | exact fun h => h fun _ _ _ _ _ a =>
  have ⟨len, dk, k⟩ := seeded (ξ := zeros 64) rfl a.2.2.2.2
  have ⟨r, w, _⟩ := written (by decide +kernel) len a
  ⟨_, _, _, r, .inr ⟨nofun, _, dk, k, w, fun h => absurd h (Denied.sound (by decide +kernel))⟩⟩ | fail)

theorem kem_pair : ¬∀ m o p q, MlKem.Prepared (idle [("fastpq_mlkem512_keygen_prepared", 4)]) (over (Schemes.writes ekOfSeed 64)) 1 on
    [[("512", ML_KEM_512), right, right, m, o, p, q, (zeros 64 : Bytes), unlisted]] := fun s =>
  ungenerated (pre := (MlKem.keygen ML_KEM_512).pre) (fails := fun _ => False) (by decide +kernel) rfl
    ((Twin.Kem.seed_ends (P := ML_KEM_512) _).1 (Kem.Claims.seed_ends (.head _))) id fun m o p q => s m o p q (.head _)
end

section
open Dsa Dsa.Run Math.Dsa Twin.Dsa

macro_rules | `(tactic| deny) => `(tactic| first | exact fun h => h fun _ _ _ _ _ a =>
  have ⟨sk, k, len⟩ := (generates (signing (P := Dsa.mldsa44) (.inl rfl)).1).choose_spec
  have ⟨r, w, _⟩ := written (by decide +kernel) len a
  ⟨_, _, _, r, .inr ⟨nofun, _, sk, (keyGen_eq (P := ML_DSA_44) rfl).symm.trans k, w, fun h => absurd h (Denied.sound (by decide +kernel))⟩⟩ | fail)

theorem dsa_pair : ¬∀ m o p q, MlDsa.Prepared (idle [("fastpq_mldsa44_keygen_prepared", 4)]) (over (Schemes.writes (fun _ => fixedKey) 32)) 1 on
    [[("44", ML_DSA_44), right, right, m, o, p, q, (zeros 32 : Bytes), unlisted]] := fun s =>
  ungenerated (fails := fun i => MlDsa.FallsShort ML_DSA_44 i[0]!) (by decide +kernel) rfl trivial
    (fallsShort_eq (P := ML_DSA_44) ▸ (signing (.inl rfl)).1) fun m o p q => s m o p q (.head _)
end

/-! ## Names and parameter sets -/

/-- After an edit, the name is not listed with the rank of its parameter set. -/
macro_rules | `(tactic| deny) => `(tactic| first
  | exact fun h => h fun _ _ _ _ listed => absurd (List.mem_map_of_mem (f := fun e => (e.1, e.2.k)) listed) (by decide +kernel) | fail)

theorem kem512 : ¬PreparesEk "512" ML_KEM_512 := ek512
theorem kem768 : ¬PreparesEk "768" ML_KEM_768 := ek768
theorem kem1024 : ¬PreparesEk "1024" ML_KEM_1024 := ek1024
theorem dsa44 : ¬PreparesSk "44" ML_DSA_44 "sign_prepared_mu" (MlDsa.signMuC ML_DSA_44) := mu44
theorem dsa65 : ¬PreparesSk "65" ML_DSA_65 "sign_prepared_mu" (MlDsa.signMuC ML_DSA_65) := mu65
theorem dsa87 : ¬PreparesSk "87" ML_DSA_87 "sign_prepared_mu" (MlDsa.signMuC ML_DSA_87) := mu87

end PQ.Isolated.Named
