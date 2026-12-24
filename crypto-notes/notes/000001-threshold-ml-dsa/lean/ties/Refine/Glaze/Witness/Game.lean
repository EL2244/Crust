import Refine.Glaze.Witness.Plain
import Refine.Glaze.Proof.Game.Parts
import Refine.Glaze.Proof.Game.Serves
/-! # The premises of the join with the game hold together -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical Witness
open Common (Bytes Fq q)
open _root_.JointTest (Rules)
open _root_.Glaze.Game (rows Rotation State₂ Party Deal)

theorem row8 : ∃ a, params.ROWS = ok a ∧ ∃ r ∈ a.val, r.format = .MlDsa65 ∧ r.cell_bits.val = 10 ∧ r.n.val = 8 ∧ r.signers.val = 8 ∧
    r.t.val = 8 := by
  obtain ⟨a, e, h⟩ := spec_imp_exists tabled.1
  have : (params.Format.MlDsa65, [7200, 1475], 10, [8, 8, 8, 115000, 20500, 10 * 89, 10 * 241, 13, 12]) ∈ a.val.map printed := by
    rw [h]; simp [table1]
  obtain ⟨r, hr, p⟩ := List.mem_map.1 this
  simp only [printed, Prod.mk.injEq, List.cons.injEq] at p
  exact ⟨a, e, r, hr, p.1, p.2.2.1, by omega, by omega, by omega⟩
theorem zero_key (A : Common.Mat) : Fips204.pkEncode Fips204.ml65 zero32 (.ofFn fun _ => .replicate 256 0) =
    (Common.KeyOnly.Public.pk ((0, A), 0)).encode := by
  have h0 (i) : (Common.high 0 i).val = 0 := by
    show ((((0 : Fq).val : ℤ) - Common.modpm (0 : Fq).val 8192) / 8192).toNat % 1024 = 0
    rw [ZMod.val_zero]; decide
  refine Eq.trans (b := List.replicate 1952 0) (by
    rewrite [Fips204.pkEncode_fun, Fips204.simpleBitPack_fun, Fips204.bitsToBytes_fun, Fips204.integerToBits_fun,
      Fips204.bitsToInteger_fun]
    decide +kernel) ?_
  simp only [Common.KeyOnly.Public.pk, Common.PK.of, Common.PK.encode_form, Common.bitPack, h0, zero_mul, Finset.sum_const_zero,
    Nat.zero_div]
  decide +kernel

theorem one8 : ∀ ρ ∈ rows, ρ.T = 8 → ρ.N = 8 → ρ = rowAt 8 := by
  intro ρ h a b
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp at a b

theorem met : Met := fun hw => by
  let _ := picky
  have big := big
  obtain ⟨rs, ers, r, hr, f65, b10, hn, h8, ht⟩ := row8
  obtain ⟨g, A, K, w, scale, share, pairs', pk, kappa, one, rest, v₀⟩ := plain r (.inl ⟨rs, ers, hr⟩) Argument.level192 List.mem_cons_self
  have m := w.made
  have made : Made g A Argument.level192 := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := m
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  have S := joined g A _ K careful hw made w.ok w.inside (careful_proves _)
  have fits : (keyOf K).Fits (own g A Argument.level192 K careful) (setting g) := w.fits
  have same := sameRows rs ers r hr
  have der := made.derived
  rw [w.row.1] at der
  rw [der, spec_ok] at same
  obtain ⟨ρ, hρ, sizes, -, -, -, -, -, level, window, -⟩ := same
  simp only [Prod.mk.injEq, hn, h8] at sizes
  have D : Derives r g.derived := by
    have := rowsHold.1 r (.inl ⟨rs, ers, hr⟩)
    rw [der, spec_ok] at this
    exact this.1
  let ρ' : Glaze.Game.Row := { ρ with K := 1 }
  obtain ⟨ρ₁, h₁, A', eA, n₁, t₁, prog, v₁, v₂⟩ := serves.2 g A _ K careful rs made ers (w.row.1 ▸ hr) fits
  obtain rfl : ρ₁ = ρ := (one8 _ h₁ (by rw [t₁, w.row.1, h8]) (by rw [n₁, w.row.1, hn])).trans (one8 _ hρ sizes.1 sizes.2.1).symm
  let Δ : Glaze.Game.Dealer ρ' := ⟨fun _ _ _ => 0, fun _ => 0, fun _ => True, fun _ => True⟩
  let heavy : Finset (Party ρ') → (Party ρ' → Option Glaze.Game.Entry) → JointTest.Chal → ℕ →
      PMF ((Party ρ' → Glaze.Game.Twist .spec) × ℤ) := fun _ _ _ _ => PMF.pure (fun _ => ⟨fun _ _ => 0, 0, 0, 0⟩, 0)
  let shape : Shape := fun _ _ => ((Nonce.restOf K.tested).inverse, (Nonce.restOf K.tested).phi)
  let _ := kit ρ' Δ (.spec 8 0) heavy shape
  obtain ⟨T, hT⟩ := @tables (own g A Argument.level192 K careful) ρ' Δ (.spec 8 0) heavy (kit _ _ _ _ shape) (fun _ _ a b => ⟨a, b⟩)
    (fun s hs => funext₂ fun _ _ => if_pos hs) fun _ => rfl
  have scale' : (1 : ℤ) = ρ'.D := by
    show (1 : ℤ) = ((Finset.Icc 1 (ρ₁.N - ρ₁.T + 1)).lcm id : ℕ)
    rw [sizes.1, sizes.2.1]; rfl
  let z := glaze_proof.field.Fp.ZERO
  let x : session.Coin := ⟨z, .repeat _ z, .repeat _ z, .repeat _ (.repeat _ z)⟩
  have hx : CoinWords x := fun v hv => by
    have : v = z := by
      simp only [x, Std.Array.repeat_val, List.mem_cons, List.mem_append, List.mem_replicate, List.mem_flatMap] at hv
      rcases hv with ((h | h) | h) | ⟨a, ⟨-, rfl⟩, h⟩
      exacts [h, h.2, h.2, by rw [Std.Array.repeat_val] at h; exact (List.mem_replicate.1 h).2]
    exact this ▸ zero_canon
  obtain ⟨far, ef⟩ : ∃ far : U64, far.val = (setting g).far :=
    ⟨.ofNatCore (setting g).far ((Nat.mod_lt _ (by decide)).trans (by decide)), UScalar.ofNatCore_val_eq _⟩
  let c : session.Coins := ⟨.repeat _ 0#u8, K.set, K.id, K.group, g.row.chain, far, g.«name», .from [x] (by simp; omega)⟩
  have z32 : bytes (Std.Array.repeat 32#usize 0#u8).val = zero32 := by rw [Std.Array.repeat_val]; decide
  have hi : (keyOf K).id = 0 := by show K.id.val = 0; rw [w.party.1]; rfl
  have hs : (keyOf K).set = List.range 8 := h8 ▸ w.party.2
  have hc : (Glaze.Ask.takeCoins c).Ok := fun y hy => by
    rw [alloc.vec.Vec.from_val, List.mem_singleton] at hy; exact hy ▸ hx
  obtain ⟨row, d, pub, st, sm, pp, per, centre, tag⟩ := g
  obtain ⟨rfl, rfl⟩ : row = r ∧ per = 1#usize := w.row
  obtain ⟨fmt, t, n, sg, wd, d1, d2, b, lv, ch, cb, pb, nb, d0, bar⟩ := row
  obtain rfl : fmt = .MlDsa65 := f65
  let k : Common.KeyOnly.Public := ((0, fun r s x => (Fips204.intt (A[r])[s])[x]), 0)
  obtain rfl := eq_of_heq eA
  have zero (p n : ℕ) (h : p < 11) : ((keyOf K).share[p]!)[n % 256]! = 0 := by
    rw [share, getElem!_pos (List.replicate _ _) _ (by rw [List.length_replicate]; exact h), List.getElem_replicate,
      getElem!_pos (Vector.replicate 256 (0 : ℤ)) (n % 256) (Nat.mod_lt _ (by norm_num)), Vector.getElem_replicate]
  refine ⟨picky, _, A, _, K, careful, ρ', Δ, _, heavy, shape, T, ⟨0, by show 0 < ρ₁.N; omega⟩,
    ⟨(k, {}, { key := ⟨0, 0⟩, pair := fun j => pairAt j }), fun _ => none, {}⟩, ⟨ρ₁, hρ, rfl⟩, S, hT, ⟨⟨rfl, rfl, b10, hn.trans sizes.2.1.symm, rfl, h8.ge.trans' (by decide)⟩, ⟨level, window⟩,
      ⟨pk.trans (zero_key _), made.key.1.tr.trans (congrArg List.ofFn (funext fun j => by simp [own]))⟩, ⟨hi, scale.trans scale', fun j => ?_, fun U _ x => ?_⟩,
      fun gg f j y hy => ?_, fun c s x y hy => ?_, fun _ _ => trivial, ?_, congrArg (Option.map _) made.plain⟩, fun _ => rfl, ?_⟩
  · have : j.val < n.val := by have : j.val < ρ₁.N := j.isLt; have : n.val = 8 := hn; omega
    rw [pairs'.1, getElem!_pos _ _ (by simpa using this), List.getElem_map, List.getElem_range]
    exact (pairAt_ofFn _).symm
  · rw [zero _ _ (by have := x.isLt; omega)]
    simp [Deal.share]
  · have cell : d.cell.val.toNat = 8184 := by
      have := D.format.2.2
      rw [show cb.val = 10 from b10] at this
      show d.cell.val.toNat = _
      rw [this]; decide
    simp only [own, cell] at hy
    exact sameCells _ A k gg f j (fun _ _ _ => rfl) y hy
  · simp only [own, careful] at hy
    split at hy
    · assumption
    · cases hy
  · refine lawful ρ' Δ _ heavy shape _ _ A _ _ k _ ⟨ρ₁, hρ, rfl⟩ prog (fun _ _ _ => rfl) fun U _ => ⟨?_, ⟨?_, one.trans scale', v₁, v₂, v₀⟩, rfl⟩
    · rw [kappa]
      refine Vector.ext fun j hj => ?_
      rw [Vector.getElem_replicate, Vector.getElem_ofFn, Glaze.Game.selfAdjoint]
      split_ifs <;> rfl
    · have none (j) : Δ.rest ⟨0, 0⟩ U j = 0 := by simp [Δ, Glaze.Game.Dealer.rest, Deal.share, Deal.heldBy]
      rw [none, rest]
      exact ⟨fun x => (zero _ _ (by have := x.isLt; omega)).symm, fun x => (zero _ _ (by have := x.isLt; omega)).symm⟩
  obtain ⟨s₀, t₀, e₀, r₀⟩ := go S (Reached.new rfl) (.takeCoins c) hc rfl
  obtain ⟨p, ep⟩ := make8 (A := A) (L := Argument.level192) (K := K) (Γ := setting _) (coinOf x) hi
  let m₁ : Slice U8 := .from (unbytes request8) (by simp [request8, zero32]; omega)
  have a := admit8 (coinsOf c) (coinOf x) h8 hn rfl fits ⟨scale.trans (by
      show (1 : ℤ) = ((Finset.Icc 1 (n.val - t.val + 1)).lcm id : ℕ)
      rw [show t.val = 8 from ht, show n.val = 8 from hn]; rfl), pairs'.2⟩ hi hs (by
      simp only [coinsOf, c, z32, ef, alloc.vec.Vec.from_val, List.map_singleton]
      rw [show nats K.set.val = _ from hs, show K.id.val = _ from hi]; rfl)
  have ok1 : (Glaze.Ask.start m₁ (.repeat _ 0#u8)).Ok := by simp [Glaze.Ask.Ok, m₁, request8, zero32]
  obtain ⟨s₁, t₁, -, -⟩ := go S r₀ _ ok1
    (r := .ok (root p.tree ++ p.tossCommit ++ p.checkCommit)) (σ := ⟨none, some p, some zero32⟩) (by
      rw [e₀]
      simp only [Glaze.Ask.call, Signer.step, Signer.start, m₁, Slice.from_val, bytes_unbytes, z32]
      rw [show ({ signerOf _ with coins := some (coinsOf c) } : Signer) = ⟨some (coinsOf c), none, none⟩ from rfl, a]
      dsimp only
      rw [hi, show (List.range 8).idxOf 0 = 0 from rfl, Run.keep, ExceptT.run_bind, show ExceptT.run _ = _ from ep]
      rfl)
  exact ⟨_, s₁, .step (.step (.new rfl) hc t₀ trivial) ok1 t₁ trivial, List.nodup_singleton _, _,
    List.mem_append_right _ (List.mem_singleton_self _), by simp [Started, Glaze.Ask.call]⟩

end Refine.Glaze.Play
