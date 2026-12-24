import Refine.SeedEngineFirm.Witness.Keys.Crews
import Refine.SeedEngineFirm.Witness.Keys.KeyA
import Refine.SeedEngineFirm.Witness.Keys.KeyB
import Refine.SeedEngineFirm.Witness.Keys.KeyC
import Refine.SeedEngineFirm.Witness.Keys.KeyD
import Refine.SeedEngineFirm.Proof.Claims
import Refine.Mldsa.Witness.Listed
import Fips204.Witness.Xofs
/-! # A roster of four keys from seeds, and their signatures -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Keys
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Proof
open Common (Bytes)
open Fips204 (ml87 real integerToBytes)
open Refine.Mldsa (used IsPublic IsSigning)
set_option maxRecDepth 100000

theorem le_used : Fips204.Twin.bnd.Le used := by unfold Fips204.Bound.Le; decide
theorem context_eq : context = firmContext := by decide +kernel
theorem read_eq (f : Tape) (n : ℕ) : Mldsa.read f 0 n = (List.range n).map f := by
  simp only [Mldsa.read, Nat.zero_add, List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl
theorem hedge_eq : short (le 32 0) "seed-engine/firm-hedge" (le 32 2 ++ le 8 1) = hedge := by
  rw [short, read_eq, prf, Fips204.Keccak.kmacXof256, Fips204.Witness.map_cshake _ _ _ (by simp) 32 (by omega)]
  rewrite [Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun, Fips204.Keccak.rightEncode_fun]
  decide +kernel
/-- One bit of the stream of the key of holders 0 and 1. -/
def site : Site := ⟨nil, nil, .Bits, 3, 0, 0, 1, 0⟩
theorem spot_eq : spotDigest nil site = spotHash := by
  rw [spotDigest, digest, read_eq, oracle, Fips204.Keccak.cshake256, Fips204.Witness.map_cshake _ _ _ (fun c => absurd c.2 (by decide +kernel)) 64 (by omega)]
  rewrite [Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]
  decide +kernel

theorem stock : Fips204.Stock ml87 := .inr (.inr rfl)
theorem exists_slice {b : Bytes} (h : b.length ≤ 2 ^ 31) : ∃ s : Slice U8, bytes s.val = b :=
  ⟨.from (unbytes b) (by have := @usize_big; rw [unbytes_length]; omega), by simp⟩
theorem made {seed pk sk : Bytes} (h : Fips204.keyGen ml87 real used seed = some (pk, sk)) :
    (Mldsa.Witness.fills ml87 seed = true → WellFormed pk) ∧ ∃ key, key.set = .MlDsa87 ∧ IsSigning key sk := by
  obtain ⟨lp, ls, A, hA, -, -, -, e, -⟩ := (Fips204.correct _ stock _ _ _ _).1 _ h
  have l : sk.length = 4896 := ls
  have rho (p) (b : Bytes) : (Fips204.skDecode p b).rho = Fips204.part b 0 32 := by rw [Fips204.skDecode_form]
  refine ⟨fun f => ⟨lp, ?_, Mldsa.Witness.fills_spec stock f h⟩, ?_⟩
  · rw [e, Fips204.pkEncode, Fips204.part_append_left _ _ (by simp [Fips204.skDecode, Fips204.part, l])]
    exact Option.isSome_of_mem hA
  · obtain ⟨s, rfl⟩ := exists_slice (b := sk) (by omega)
    obtain ⟨o, -, h1, h2⟩ := spec_imp_exists (Mldsa.refines.2.2.2.1 .MlDsa87 s).2
    rw [rho] at hA
    obtain ⟨key, rfl⟩ := Option.isSome_iff_exists.1 (h1.2 ⟨(bytes_length _).symm.trans ls, Option.isSome_of_mem hA⟩)
    exact ⟨key, h2 _ rfl⟩
theorem each_of_four {p : ℕ → Prop} (h₀ : p 0) (h₁ : p 1) (h₂ : p 2) (h₃ : p 3) (j : Fin 4) : p j.val := by fin_cases j <;> assumption
theorem fill0 : Mldsa.Witness.fills ml87 (integerToBytes 0 32) = true := by decide +kernel
theorem fill1 : Mldsa.Witness.fills ml87 (integerToBytes 1 32) = true := by decide +kernel
theorem fill2 : Mldsa.Witness.fills ml87 (integerToBytes 2 32) = true := by decide +kernel
theorem fill3 : Mldsa.Witness.fills ml87 (integerToBytes 3 32) = true := by decide +kernel
theorem fill : ∀ j : Fin 4, Mldsa.Witness.fills ml87 (integerToBytes j.val 32) = true :=
  each_of_four (p := fun j => Mldsa.Witness.fills ml87 (integerToBytes j 32) = true) fill0 fill1 fill2 fill3
theorem exists_context : ∃ v : alloc.vec.Vec U8, bytes v.val = firmContext :=
  let ⟨s, h⟩ := exists_slice (b := firmContext) (by decide +kernel); ⟨⟨s⟩, h⟩
theorem exists_roster {kid : Bytes} {pks : List Bytes} (hk : kid.length = 64) (hl : pks.length = 4) (h : ∀ pk ∈ pks, WellFormed pk) :
    ∃ r, IsRoster r ⟨kid, pks, firmContext⟩ := by
  have one (pk : {pk // pk ∈ pks}) : ∃ key : mldsa.verify.PublicKey, key.set = .MlDsa87 ∧ IsPublic key pk.1 := by
    obtain ⟨pk, m⟩ := pk
    have l : pk.length = 2592 := (h pk m).1
    obtain ⟨s, rfl⟩ := exists_slice (b := pk) (by omega)
    obtain ⟨o, -, h1, h2⟩ := spec_imp_exists (Mldsa.refines.2.2.2.1 .MlDsa87 s).1
    obtain ⟨key, rfl⟩ := Option.isSome_iff_exists.1 (h1.2 ⟨(bytes_length _).symm.trans (h _ m).1, (h _ m).2.1⟩)
    exact ⟨key, h2 _ rfl⟩
  choose f hf using one
  obtain ⟨a, ha⟩ := exists_array 64#usize hk
  obtain ⟨c, hc⟩ := exists_context
  refine ⟨⟨a, .from (pks.attach.map f) (by have := @usize_big; simp; omega), c⟩, ha, hc, ?_⟩
  rw [alloc.vec.Vec.from_val, List.forall₂_map_left_iff]
  conv => enter [3]; rw [← List.attach_map_subtype_val pks]
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  exact fun pk _ => hf pk
theorem signs_of {b : Board} {j seed pk sk tag on values rnd σ} (g : Fips204.keyGen ml87 real used seed = some (pk, sk)) (e : b.keys[j]? = some pk)
    (s : Fips204.sign ml87 real used sk (claimText b.kid tag j on values) b.context rnd = some (some σ)) : Signs b tag j on values σ ∧ σ.length = 4627 := by
  obtain ⟨k1, k2⟩ := Fips204.correct ml87 stock real used pk sk
  obtain ⟨-, l, pair⟩ := k1 seed g
  have v := (k2 l pair _ _ _ [] σ).2.2.1 s
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
  refine ⟨⟨lt, by rwa [getElem!_pos b.keys _ lt, e]⟩, by_contra fun ne => ?_⟩
  have : σ.length ≠ ml87.sigLen := ne
  simp [Fips204.verify, Fips204.verifyInternal, Fips204.verifyMu, this] at v
  split at v <;> cases v

/-- Holder j of b has signed these values with a signature of the length of the set. -/
def Signed (b : Board) (tag : firm.claims.Tag) (j : ℕ) (on values : Bytes) : Prop := ∃ σ, Signs b tag j on values σ ∧ σ.length = 4627
/-- The roster, the first use of the signer of holder 0, and the signatures of both certificates. -/
theorem board : ∃ b, Enrolled four b ∧ b.kid = nil ∧ (∃ pk sk σ, Fips204.keyGen ml87 real used (integerToBytes 0 32) = some (pk, sk) ∧
      b.keys[0]? = some pk ∧ Fips204.sign ml87 real used sk (claimText nil .Summary 0 nil []) firmContext hedge = some (some σ)) ∧
    Signed b .Summary 0 nil [] ∧ Signed b .Claim 0 (spotDigest nil site) [2] ∧
    ∀ j ∈ [1, 2, 3], Signed b .Value j nil (le 1 1 ++ le 32 1) ∧ Signed b .Point j (spotDigest nil site) (le 32 0) := by
  obtain ⟨p0, s0, σ0, τ0, g0, b0, x0, y0⟩ := keyA _ le_used
  obtain ⟨p1, s1, σ1, τ1, g1, b1, x1, y1⟩ := keyB _ le_used
  obtain ⟨p2, s2, σ2, τ2, g2, b2, x2, y2⟩ := keyC _ le_used
  obtain ⟨p3, s3, σ3, τ3, g3, b3, x3, y3⟩ := keyD _ le_used
  rw [context_eq] at x0 y0 x1 y1 x2 y2 x3 y3
  have ne {x y : Bytes} {m n : ℕ} (hx : (x.getD 0 0).val = m) (hy : (y.getD 0 0).val = n) (h : m ≠ n) : x ≠ y := fun e => h (hx ▸ hy ▸ e ▸ rfl)
  have wf : ∀ pk ∈ [p0, p1, p2, p3], WellFormed pk := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨(made g0).1 (fill 0), (made g1).1 (fill 1), (made g2).1 (fill 2), (made g3).1 (fill 3)⟩
  have t0 : onAccount 0 = claimText nil .Summary 0 nil [] ∧ onKey 0 = claimText nil .Claim 0 spotHash [2] := by decide +kernel
  have t (j : Fin 256) (h : j = 1 ∨ j = 2 ∨ j = 3) : onAccount j = claimText nil .Value j.val nil (le 1 1 ++ le 32 1) ∧
      onKey j = claimText nil .Point j.val spotHash (le 32 0) := by rcases h with rfl | rfl | rfl <;> decide +kernel
  rw [t0.1] at x0
  rw [t0.2] at y0
  rw [(t 1 (by simp)).1] at x1
  rw [(t 1 (by simp)).2] at y1
  rw [(t 2 (by simp)).1] at x2
  rw [(t 2 (by simp)).2] at y2
  rw [(t 3 (by simp)).1] at x3
  rw [(t 3 (by simp)).2] at y3
  rw [spot_eq]
  refine ⟨⟨nil, [p0, p1, p2, p3], firmContext⟩, ⟨four_staffed.1, rfl, rfl, ?_, wf, rfl, exists_roster (by simp [nil]) rfl wf⟩, rfl, ⟨_, _, _, g0, rfl, x0⟩,
    ⟨_, signs_of g0 rfl x0⟩, ⟨_, signs_of g0 rfl y0⟩, ?_⟩
  · simp [ne b0 b1, ne b0 b2, ne b0 b3, ne b1 b2, ne b1 b3, ne b2 b3]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨⟨_, signs_of g1 rfl x1⟩, _, signs_of g1 rfl y1⟩, ⟨⟨_, signs_of g2 rfl x2⟩, _, signs_of g2 rfl y2⟩, ⟨_, signs_of g3 rfl x3⟩, _, signs_of g3 rfl y3⟩

theorem signingMet : SigningMet := by
  obtain ⟨b, h, kid, ⟨pk, sk, σ, g, e, s⟩, -⟩ := board
  obtain ⟨key, hk⟩ := (made g).2
  obtain ⟨c, hc⟩ := exists_context
  obtain ⟨u, hu⟩ := exists_array 32#usize (b := le 32 0) (by simp)
  obtain ⟨v, hv⟩ := exists_array 32#usize (b := le 32 2) (by simp)
  refine ⟨four, b, _, pk, ⟨0#usize, key, c, ⟨u⟩, ⟨v⟩, 0#u64⟩, ⟨0, sk, firmContext, (le 32 0, le 32 2), 0⟩, .Summary, nil, [], 1, σ, h, g, e,
    h.2.2.2.2.2.1.symm, ⟨rfl, hk, hc, by rw [hu, hv], rfl⟩, one_pos, by decide, ?_, fun m a c => by omega⟩
  rw [Pen.attempt, hedge_eq, kid, s]
  rfl

end Refine.SeedEngineFirm.Met.Keys
