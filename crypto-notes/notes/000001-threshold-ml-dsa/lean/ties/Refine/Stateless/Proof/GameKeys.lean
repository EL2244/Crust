import Refine.Stateless.Proof.GamePlay
import Refine.Nunatak.Proof.ValuesHash
import Refine.Mldsa.Proof.Claim
import Refine.Mldsa.Proof.Exact
import Common.Tools.Encoding
import Fips204.Main
/-! # Stored keys exist exactly when ExpandA ends, and what the verifier does not refuse the model accepts -/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open Refine.Nunatak (H IsTag RustTag IsKey Accepts)
open nunatak_stateless

theorem rho_of (a : Rho × Mat) (t : Vec 6 Fq) : (Fips204.pkDecode Fips204.ml65 (PK.of a t).encode).1 = .ofFn a.1 := by
  simp [Fips204.pkDecode, Fips204.part, PK.encode_form, PK.of]
theorem exists_slice (x : Bytes) (h : x.length ≤ 2 ^ 20) : ∃ v : Slice U8, bytes v.val = x :=
  ⟨.from (unbytes x) (by simp; scalar_tac), by simp⟩
/-- What the crate mldsa's verifier does not refuse, the model's verifier accepts. -/
theorem accepted {a : Rho × Mat} {t : Vec 6 Fq} (hA : a.2 = expand a.1) (o : Output)
    (v : ∀ pk : Slice U8, bytes pk.val = (PK.of a t).encode →
      mldsa.verify.verify_internal .MlDsa65 pk o.formatted o.sig ≠ ok false) : Accepts a t o.message o.signature := by
  obtain ⟨pk, e⟩ := exists_slice (PK.of a t).encode (by rw [PK.length_encode]; norm_num)
  obtain ⟨b, eb, -⟩ := spec_imp_exists (Mldsa.verifies .MlDsa65 pk pk o.formatted o.sig default).2.2
  cases b with
  | false => exact absurd eb (v pk e)
  | true =>
    obtain ⟨A, eA, ct, z, hh, d, acc⟩ := Mldsa.meets_games _ _ _ eb
    rw [e] at eA acc
    have k : Fips204.toPK (PK.of a t).encode A = PK.of a t := by
      have x := PK.encode_inj (Fips204.encode_toPK (PK.length_encode (PK.of a t)) A)
      have y : Fips204.toMat A = a.2 := by rw [hA, expand, ← rho_of a t, ← Mldsa.expandA_total eA]
      have ext : ∀ k k' : PK, k.rho = k'.rho → k.A = k'.A → k.t1 = k'.t1 → k = k' := by
        rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩; rfl
      exact ext _ _ x.1 y x.2
    rw [k, Fips204.fixed_accepts, Fips204.pure_eq_true] at acc
    rw [Nunatak.accepts_iff, show o.signature = Fips204.toSig ct z hh by simp [Output.signature, d]]
    exact acc
theorem accepts_eq (a : Rho × Mat) (t : Vec 6 Fq) (msg : Bytes) (σ : Sig) :
    accepts world.hash 55 (.of a t) msg σ = pure (Accepts a t msg σ) := by
  obtain ⟨P, e⟩ : ∃ P : Prop, accepts world.hash 55 (.of a t) msg σ = pure P := ⟨_, rfl⟩
  have e' : accepts (LowerBounds.Exact.fixedHash H) 55 (.of a t) msg σ = pure P := e
  have l : LowerBounds.Exact.law (pure P) = PMF.pure P := by
    simp [LowerBounds.Exact.law, Env.law, Env.closed, Env.fixed, lawWith, pure, PMF.pure_map]
  rw [e, Accepts, e', l]
  congr 1
  refine propext ⟨fun h => by rw [eq_true h], fun h => ?_⟩
  have := congrArg (fun p : PMF Prop => p.support) h
  simpa using this

theorem exists_public {a : Rho × Mat} (hA : a.2 = expand a.1) (h : Expands a.1) (t : Vec 6 Fq) : ∃ k, IsKey k a t := by
  obtain ⟨pk, e⟩ := exists_slice (PK.of a t).encode (by rw [PK.length_encode]; norm_num)
  obtain ⟨r, -, h1, h2⟩ := spec_imp_exists (Mldsa.expands .MlDsa65 pk).1
  have l : pk.val.length = 1952 := by rw [← bytes_length, e, PK.length_encode]
  have : r.isSome := h1.2 ⟨l, by
    have r : Fips204.part (PK.of a t).encode 0 32 = .ofFn a.1 := by
      have ρ (p : Fips204.Params) (b : Bytes) : (Fips204.pkDecode p b).1 = Fips204.part b 0 32 := by rw [Fips204.pkDecode_form]
      rw [← ρ Fips204.ml65, rho_of]
    rw [e, r]; exact h⟩
  obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.1 this
  obtain ⟨s, p⟩ := h2 k rfl
  rw [e] at p
  refine ⟨k, s, p, ?_⟩
  obtain ⟨-, ⟨A, eA, m⟩, -⟩ := p
  revert A; rw [s]; intro A eA m
  exact ⟨A, m, by rw [hA, expand, ← rho_of a t]; exact congrArg _ (Mldsa.expandA_total eA)⟩
theorem expands_of_key {k a t} (h : IsKey k a t) : Expands a.1 := by
  obtain ⟨s, ⟨-, ⟨A, eA, -⟩, -⟩, -⟩ := h
  revert A; rw [s]; intro A eA
  exact Option.isSome_iff_exists.2 ⟨A, rho_of a t ▸ eA⟩
theorem exists_array {α : Type} (n : Usize) {P : Fin n.val → α → Prop} (h : ∀ j, ∃ x, P j x) [Inhabited α] :
    ∃ v : Std.Array α n, ∀ j : Fin n.val, P j v.val[j.val]! := by
  choose f hf using h
  exact ⟨.from (.ofFn f) (by simp), fun j => by simpa using hf j⟩
theorem exists_bytes (n : Usize) (x : Bytes) (h : x.length = n.val) : ∃ v : Std.Array U8 n, bytes v.val = x :=
  ⟨.from (unbytes x) (by simpa), by simp⟩
theorem exists_below {n : ℕ} (x : Fin n → Fq) (h : n ≤ 2 ^ 20) : ∃ l : List U32, Rust.Below q l x := by
  obtain ⟨v, -, hv⟩ := spec_imp_exists (words_spec .U32 (.ofFn fun r => (x r).val) (by simp; scalar_tac)
    (by simp only [List.mem_ofFn]; rintro _ ⟨r, rfl⟩; exact below_fq _))
  exact ⟨v.val, hv⟩
theorem exists_piece (s : KeyPiece) : ∃ v : alloc.vec.Vec U32, IsPiece v.val s := by
  obtain ⟨l₁, h₁⟩ := exists_below s.1 (by norm_num)
  obtain ⟨l₂, h₂⟩ := exists_below s.2 (by norm_num)
  have e₁ : l₁.length = 1280 := h₁.length
  have e₂ : l₂.length = 1536 := h₂.length
  refine ⟨.from (l₁ ++ l₂) (by simp [e₁, e₂]; scalar_tac), ?_⟩
  simp only [IsPiece, alloc.vec.Vec.from_val, List.take_left' e₁, List.drop_left' e₁]
  exact ⟨h₁, h₂⟩
/-- The polynomial at a place. -/
def polyAt (n : ℕ) : Poly := if h : n < 5 then .inl ⟨n, h⟩ else .inr (.ofNat _ (n - 5))
theorem polyAt_place (p : Poly) : polyAt (place p) = p := by revert p; decide
theorem place_lt (p : Poly) : place p < 11 := by revert p; decide
theorem exists_lasting (U : Poly → Fin 256 → Tag) : ∃ v : alloc.vec.Vec RustTag, IsLasting v.val U := by
  obtain ⟨l, h⟩ := exists_tags ((List.range 2816).map fun j => U (polyAt (j / 256)) (.ofNat _ j))
  have e : l.length = 2816 := by rw [h.length_eq, List.length_map, List.length_range]
  refine ⟨.from l (by rw [e]; scalar_tac), by simpa using e, fun p k => ?_⟩
  have := place_lt p
  have lt : 256 * place p + k.val < 2816 := by omega
  have x := (List.forall₂_iff_get.1 h).2 (256 * place p + k.val) (e ▸ lt) (by simpa using lt)
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at x
  rw [show (256 * place p + k.val) / 256 = place p by omega, polyAt_place,
    show (Fin.ofNat 256 (256 * place p + k.val)) = k from Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])] at x
  simpa [getElem!_pos, e ▸ lt] using x
theorem exists_ints {n : ℕ} (x : Fin n → ℤ) (h : ∀ i, (x i).natAbs ≤ 4096) (hn : n ≤ 2 ^ 20) :
    ∃ v : alloc.vec.Vec I32, IntsAre v.val x := by
  have (i : Fin n) : ∃ y : I32, y.val = x i := ⟨.ofIntCore (x i) (by have := h i; simp; omega), by simp⟩
  choose f hf using this
  exact ⟨.from (.ofFn f) (by simp; scalar_tac), by simp [IntsAre, ints, List.map_ofFn, comp_def, hf]⟩
/-- Stored keys exist exactly when ExpandA ends within its bound. -/
theorem stored_iff {K : Keys} (hA : K.a.2 = expand K.a.1) (kd : K.Z.kd.length = 64) (seed : ∀ j, (K.seed j).length = 32)
    (cookie : ∀ e, (K.Z.cookie e).length = 32) (pair : ∀ i l, (K.Z.pair i l).length = 32) (rules : U32)
    (hr : K.rules = rules.val) {named} (hw : K.M = .full named) :
    (∃ stored : Party → keys.Keys, ∀ e, HoldsKeys K e (stored e)) ↔ Expands K.a.1 := by
  refine ⟨fun ⟨s, h⟩ => expands_of_key (h 0).key.1, fun h => ?_⟩
  refine Classical.skolem.1 fun e => ?_
  obtain ⟨pub, hp⟩ := exists_public hA h K.t
  obtain ⟨d, hd⟩ := exists_bytes 64#usize _ kd
  obtain ⟨c, hc⟩ := exists_bytes 32#usize _ (cookie e)
  obtain ⟨t0, ht⟩ := exists_ints (low K.t) (Nunatak.low_small K.t) (by norm_num)
  obtain ⟨s, hs⟩ := exists_array 4#usize fun j => exists_bytes 32#usize _ (seed j)
  obtain ⟨p, hpair⟩ := exists_array 4#usize fun j => exists_bytes 32#usize _ (pair e j)
  obtain ⟨x, hx⟩ := exists_array 4#usize fun j => exists_piece (K.piece j)
  obtain ⟨u, hu⟩ := exists_array 4#usize fun j => exists_array 4#usize fun g => exists_lasting (K.U e j g)
  obtain ⟨n, hn⟩ := exists_array 4#usize fun j => exists_bytes 64#usize (.ofFn (named e j)) List.length_ofFn
  obtain ⟨f, hf⟩ := exists_array 4#usize (P := fun _ x => x = false) fun _ => ⟨false, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Usize, m.val = e.val := ⟨.ofNatCore e.val (by have := e.isLt; scalar_tac), by simp⟩
  exact ⟨{ me := m, kd := d, seeds := s, pair := p, lacks := f, names := n, cookie := c, pieces := x, pk := .new _,
           «public» := pub, t0 := t0, key_tags := u, rules := rules },
    ⟨hm, hd, hr.symm, hc⟩, ⟨hp, ht⟩, fun j _ => ⟨hs j, hpair j, hx j, fun g _ _ => by rw [hw]; exact hu j g⟩,
    fun l => by rw [hw]; exact ⟨hf l, hn l⟩⟩

end Refine.Stateless.Code
