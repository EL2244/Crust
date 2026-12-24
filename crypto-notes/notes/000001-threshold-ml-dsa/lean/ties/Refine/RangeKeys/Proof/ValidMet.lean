import Refine.RangeKeys.Proof.Lives
import Refine.RangeKeys.Proof.Pack
import Refine.RangeKeys.Proof.Valid
import Refine.Nilas.Witness.RunBytes
import Fips204.Main
import Fips204.Witness.Main
import Common.Ladder.Proof.Ring
/-! # The premises of Valid can be met -/
noncomputable section
namespace Refine.RangeKeys.Published
open Common Spec Witness
open Refine.Nilas.Signs (w1Encode_flat take_real)
open Refine.Nilas (padBytes)

def Oh (H : Bytes → Out) : Oracles := { quiet with h := H }
def O₀ : Oracles := Oh fun x i => Fips204.real.H x i.val
theorem real₀ : Refine.Nilas.RealH O₀.toOracles := fun _ _ => rfl
def cells (w : Vec 6 (ZMod 16)) : Vector Fips204.R 6 := Vector.ofFn fun i => Vector.ofFn fun k => ((w (finProdFinEquiv (i, k))).val : ℤ)

theorem published : ∃ (pk ctx M σ : Bytes) (z : Vector Fips204.Rq 5) (w : Vec 6 (ZMod 16)), pk.length = 1952 ∧ ctx.length ≤ 255 ∧
    Fips204.verify Fips204.ml65 Fips204.real Refine.Mldsa.used pk (0 :: M) σ ctx = some (some false) ∧
    Fips204.assemble Fips204.ml65 Fips204.real Refine.Mldsa.used pk
      (take 48 (O₀.h (take 64 (O₀.h (take 64 (O₀.h pk) ++ Nilas.formatted ctx M)) ++ w1Encode w))) z (cells w) = some σ := by
  have yes := (Fips204.Main.monotone _ _ _ _ _ _ []).2.2.1 _ Refine.Mldsa.used (by unfold Fips204.Bound.Le; decide) _
    Fips204.Witness.accepts_published.2.1
  have no := (Fips204.Main.monotone _ _ _ _ _ _ []).2.2.1 _ Refine.Mldsa.used (by unfold Fips204.Bound.Le; decide) _
    Fips204.Witness.refuses.1
  beta_reduce at yes no
  generalize Fips204.Witness.verify65.pk = pk at yes no
  generalize Fips204.Witness.verify65.msg = M at yes no
  generalize Fips204.Witness.verify65.sig = s at yes no
  generalize Fips204.Witness.verify65.ctx = ctx at yes no
  unfold Fips204.verify at yes
  split at yes
  · cases yes
  rename_i hc
  obtain ⟨b, h1, h2⟩ := Option.map_eq_some_iff.1 yes
  obtain rfl : b = true := Option.some.inj h2
  rw [Fips204.verifyInternal, Refine.Nilas.formatted_eq] at h1
  have lp : pk.length = 1952 := by
    by_contra n
    rw [Fips204.verifyMu_eq, if_pos (.inl (by rwa [show Fips204.ml65.pkLen = 1952 by decide]))] at h1
    cases h1
  obtain ⟨ct, z, h, w1, -, hct, ha⟩ := Fips204.Main.assembleComplete _ (.inr (.inl rfl)) _ _ _ _ _ h1
  obtain ⟨w, rfl⟩ : ∃ w, w1 = cells w := by
    have e := ha
    rw [Fips204.assemble_eq] at e
    split at e
    · cases e
    obtain ⟨A, hA, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨c, hc, e⟩ := Option.bind_eq_some_iff.1 e
    dsimp only at e
    split at e
    · cases e
    rename_i hw; push Not at hw
    generalize Fips204.approximation _ A _ c _ = v at hw
    generalize Fips204.hintFor _ w1 v = hh at hw
    refine ⟨fun i => Common.useHint hh[i.divNat][i.modNat] v[i.divNat][i.modNat], hw.symm.trans ?_⟩
    refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
    simp only [cells, Vector.getElem_zipWith, Vector.getElem_ofFn, Fips204.useHint_eq (p := Fips204.ml65) rfl]
    have e1 : (finProdFinEquiv ((⟨i, hi⟩ : Fin 6), (⟨j, hj⟩ : Fin 256))).divNat = ⟨i, hi⟩ :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply ((⟨i, hi⟩ : Fin 6), (⟨j, hj⟩ : Fin 256)))
    have e2 : (finProdFinEquiv ((⟨i, hi⟩ : Fin 6), (⟨j, hj⟩ : Fin 256))).modNat = ⟨j, hj⟩ :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply ((⟨i, hi⟩ : Fin 6), (⟨j, hj⟩ : Fin 256)))
    simp only [e1, e2, Fin.getElem_fin]
  refine ⟨pk, ctx, M, s, Fips204.modq z, w, lp, by omega, no, ?_⟩
  rw [take_real real₀ _ (by norm_num), take_real real₀ _ (by norm_num), take_real real₀ _ (by norm_num),
    ← w1Encode_flat (cells w) w fun i => by
      simp only [cells, Fips204.flat, Fin.getElem_fin, Vector.getElem_ofFn]
      exact congrArg (fun j => ((w j).val : ℤ)) (finProdFinEquiv.apply_symm_apply i)]
  rw [hct] at ha; exact ha

def g₀ : Group := { grp with L := ⟨1, 1, 0, []⟩ }
theorem b₀ : g₀.b = 9 := grp_b
def sum₀ (w : Vec 6 (ZMod 16)) : Pad g₀.b := fun i => ((32 * (w i).val : ℕ) : ZMod (2 ^ g₀.b))
theorem cell16 : ∀ w : ZMod 16, useHint false (((2 * q * (32 * w.val % 2 ^ 9) + 2 ^ 9) / 2 ^ (9 + 1) : ℕ) : Fq) = w := by decide +kernel
theorem steer₀ (R : ℤ) (w : Vec 6 (ZMod 16)) : ShortLived.steered R 0 (ShortLived.dec (sum₀ w)) = w := by
  have c : ShortLived.column 0 = 0 := rfl
  rw [ShortLived.steered, c, rot, Common.Ladder.scale_zero, add_zero]
  funext i
  simp only [highBits_form, ShortLived.dec, sum₀, ZMod.val_natCast, b₀]
  exact cell16 _
def key₀ (pk : Bytes) (w : Vec 6 (ZMod 16)) : Key :=
  ⟨⟨⟨one, ⟨0, 0, []⟩, [], [], [], []⟩, [zeros (bodyAt g₀ one 1) ++ padBytes (sum₀ w)], [1], [], []⟩, [], ⟨[1], [[1]], 1, 0⟩, pk, []⟩
theorem lots₀ (pk w) : (key₀ pk w).layout.lots g₀ 0 = [(1, 1)] := by
  simp [Layout.lots, Layout.place, key₀, show g₀.f = 0 from rfl]
theorem nonce₀ (pk w) : (key₀ pk w).counted.nonceSum g₀ (key₀ pk w).layout 0 = sum₀ w := by
  rw [Counted.nonceSum, lots₀]
  have e : (key₀ pk w).counted.body g₀ 1 1 = padBytes (sum₀ w) ++ [] := by
    have : bodyAt g₀ one (1 + 1) - bodyAt g₀ one 1 = 192 * g₀.b := by
      have k : one.keyLots = 1 := rfl
      simp only [bodyAt, Shape.bodyAt, k, lt_irrefl, if_false, show ¬ (1 + 1 < 1) by decide, Nat.add_sub_cancel, Nat.sub_self, mul_one, mul_zero]
      generalize cmsAt g₀ = A; generalize one.lots g₀ = B; generalize g₀.b = b
      omega
    show cut (zeros (bodyAt g₀ one 1) ++ padBytes (sum₀ w)) (bodyAt g₀ one 1) (bodyAt g₀ one (1 + 1) - bodyAt g₀ one 1) = _
    rw [this, cut, List.drop_left' (zeros_len _), List.take_of_length_le (by rw [Refine.Nilas.Witness.pad_length]), List.append_nil]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e]
  funext i
  rw [padFrom, Refine.Nilas.Witness.pad_field _ _ _ i.isLt, ZMod.natCast_zmod_val]
theorem vec₀ (v : Vals) : vectors g₀ [pack v] v.length = ([1], [v]) := by
  have p : g₀.parties = [1] := rfl
  simp [vectors, p, unpack_pack, Except.toOption]
theorem opens₀ (H pk w) : ∃ ops nm, (key₀ pk w).counted.openings (Oh H) g₀ [(1, 1)] [pack (.replicate 17 0)] [] = (.ok ops, nm) := by
  have v := vec₀ (.replicate 17 0)
  rw [List.length_replicate] at v
  have f : ∀ ops, (key₀ pk w).counted.falseOpening (Oh H) g₀ [(1, 1)] ops = none := fun ops => by
    have c : (key₀ pk w).counted.cm g₀ 1 1 = zeros 64 := by
      show cut (zeros (bodyAt g₀ one 1) ++ padBytes (sum₀ w)) (cmsAt g₀ + 64 * 1) 64 = _
      have : cmsAt g₀ + 64 * 1 + 64 ≤ bodyAt g₀ one 1 := by simp only [bodyAt, Shape.bodyAt, Shape.keyLots, one]; simp; omega
      rw [cut, List.drop_append_of_le_length (by rw [zeros_len]; omega), drop_zeros,
        List.take_append_of_le_length (by rw [zeros_len]; omega), take_zeros (by omega)]
    have d : ∀ a b c e, (commitNonce (Oh H) g₀.b a b c e).1 = zeros 64 := fun _ _ _ _ => first_zero 64
    have k : (key₀ pk w).counted.opened.shape.keyLots = 1 := rfl
    simp [Counted.falseOpening, c, d, k]
  have f0 : g₀.f = 0 := rfl
  unfold Counted.openings Counted.quick
  simp only [f0, f, zero_add, mul_one, v]
  rw [if_pos ⟨by decide, trivial⟩]
  split <;> exact ⟨_, _, rfl⟩

/-- One request, one call of open and one call of combine, for any H. -/
theorem play (H : Bytes → Out) (pk ctx M σ : Bytes) (z : Vector Fips204.Rq 5) (w : Vec 6 (ZMod 16)) (lc : ctx.length ≤ 255)
    (ha : Fips204.assemble Fips204.ml65 Fips204.real Refine.Mldsa.used pk
      (take 48 (H (take 64 (H (take 64 (H pk) ++ Nilas.formatted ctx M)) ++ w1Encode w))) z (cells w) = some σ) :
    ∃ t req t' replies, (key₀ pk w).request (Oh H) g₀ 0 ctx M = .ok (t, req) ∧
    Relation.ReflTransGen (fun a b => ∃ rs s, b = ((key₀ pk w).open (Oh H) g₀ a rs s).2) t t' ∧
    (key₀ pk w).combine (Oh H) g₀ t' replies [] = .ok (.signed σ []) := by
  obtain ⟨ops, nm, ho⟩ := opens₀ H pk w
  generalize hm : take 64 (H (take 64 (H pk) ++ Nilas.formatted ctx M)) = mu at ha
  let t : Attempt g₀.b := ⟨0, mu, sum₀ w, none, [], []⟩
  have e1 : (key₀ pk w).request (Oh H) g₀ 0 ctx M = .ok (t, Rust.le 4 0 ++ padBytes (sum₀ w)) := by
    unfold Key.request
    rw [nonce₀, if_neg (by show ¬ (255 < ctx.length ∨ 1 ≤ 0); omega)]
    simp only [t, ← hm]; rfl
  obtain ⟨κ, c, e2⟩ : ∃ κ c, ((key₀ pk w).open (Oh H) g₀ t [pack (.replicate 17 0)] []).2 =
      { t with named := nm, found := some ⟨κ, w, take 48 (H (mu ++ w1Encode w)), c⟩ } := by
    unfold Key.open
    rw [if_neg (by show ¬ (([] : Bytes) ≠ [] ∨ 1 ≤ 0); simp)]
    have l : (key₀ pk w).layout.lots g₀ t.index = [(1, 1)] := lots₀ pk w
    have a : g₀.a.2 = 0 := rfl
    have o : ∀ s, ((key₀ pk w).layout.opened (Oh H) s t.index ops t.sum).2 = sum₀ w := fun s => by
      show sum₀ w - ∑ j ∈ Finset.range 0, _ = _
      simp
    simp only [l, ho, o, challenge, a, steer₀]
    exact ⟨_, _, rfl⟩
  let zs : Vals := List.ofFn fun n : Fin 1280 =>
    (z[n.val / 256]'(by have := n.isLt; show _ < 5; omega))[n.val % 256]'(by omega) - if n.val / 256 = 0 ∧ n.val % 256 = κ then 1 else 0
  have lz : zs.length = 1280 := List.length_ofFn
  refine ⟨t, _, _, [pack zs], e1, .single ⟨_, _, e2.symm⟩, ?_⟩
  have v := vec₀ zs
  rw [lz] at v
  have f0 : g₀.f = 0 := rfl
  have at0 : atZero (points [1]) [zs] 1 = (List.range 1280).map (zs[·]!) := by
    simp [atZero, blend, lagrange, points, lz]
  have asm : (key₀ pk w).assemble ⟨κ, w, take 48 (H (mu ++ w1Encode w)), c⟩ ((List.range 1280).map (zs[·]!)) = some σ := by
    unfold Key.assemble
    refine Eq.trans (congrArg (fun y : Vector Fips204.Rq 5 => Fips204.assemble Fips204.ml65 Fips204.real Refine.Mldsa.used pk
      (take 48 (H (mu ++ w1Encode w))) y (cells w)) ?_) ha
    refine Vector.ext fun i hi => Vector.ext fun k hk => ?_
    have hi' : i < 5 := hi
    have h1 : 256 * i + k < 1280 := by omega
    have d1 : (256 * i + k) / 256 = i := by omega
    have d2 : (256 * i + k) % 256 = k := by omega
    simp only [Vector.getElem_ofFn]
    rw [getElem!_pos _ _ (by simpa using h1), List.getElem_map, List.getElem_range, getElem!_pos _ _ (by rw [lz]; exact h1)]
    simp only [zs, List.getElem_ofFn, d1, d2]
    ring
  unfold Key.combine
  simp only [v, f0, zero_add, at0, asm]
  rw [if_neg (by show ¬ (([] : Bytes) ≠ []); simp)]
  simp

theorem validMet : ValidMet := by
  obtain ⟨pk, ctx, M, σ, z, w, lp, lc, no, ha⟩ := published
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨t, req, t', rs, e1, e2, e3⟩ := play _ pk ctx M σ z w lc ha
    exact ⟨O₀, g₀, key₀ pk w, 0, ctx, M, t, req, t', rs, [], σ, [], real₀, lp, e1, e2, e3⟩
  · generalize O₀.h (take 64 (O₀.h (take 64 (O₀.h pk) ++ Nilas.formatted ctx M)) ++ w1Encode w) = out at ha
    obtain ⟨t, req, t', rs, e1, e2, e3⟩ := play (fun _ => out) pk ctx (0 :: M) σ z w lc ha
    have := h _ _ (key₀ pk w) _ _ _ _ _ _ _ _ _ _ lp e1 e2 e3
    rw [show (key₀ pk w).pk = pk from rfl, no] at this
    cases this

end Refine.RangeKeys.Published
