import Refine.Nunatak.Statement
import Refine.Nunatak.Proof.Game.State
import Refine.Nunatak.Proof.Out
import Refine.Nunatak.Proof.Steps
import Refine.Nunatak.Proof.Agrees
import Refine.Nunatak.Witness.Outside
import Refine.Mldsa.Witness
import Fips204.Proof.Model
/-!
# The premises of the claims can be met

A public key of ML-DSA-65 that the crate mldsa expands meets IsKey, and a seed exists on which ExpandA ends. In one setting, a
key, a batch and an attempt of each signer meet the premises of Steps, and the crate's answer takes the crate's first message.
-/
noncomputable section
namespace Refine.Nunatak.Witness
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function

theorem high_up : ∀ x : Fin 1024,
    (Fin.ofNat 1024 (((((x.val * 2 ^ 13 : Fq)).val : ℤ) - modpm ((x.val * 2 ^ 13 : Fq)).val 8192) / 8192).toNat) = x := by
  decide +kernel

/-- IsKey can be met. -/
theorem key_met : ∃ k a t, IsKey k a t := by
  obtain ⟨vk, -, pk, -, hs, -, hp, -⟩ := Refine.Mldsa.Witness.keys_exist .MlDsa65
  obtain ⟨set, m, t1, tr⟩ := vk
  obtain rfl : set = .MlDsa65 := hs
  obtain ⟨hl, ⟨A, hA, hm⟩, h3⟩ := hp
  have e : PK.of ((Fips204.toPK pk A).rho, Fips204.toMat A) (scaleUp (Fips204.toPK pk A).t1) = Fips204.toPK pk A := by
    have : high (scaleUp (Fips204.toPK pk A).t1) = (Fips204.toPK pk A).t1 := funext fun i => (high_form _ i).trans (high_up _)
    simp only [PK.of, this]; rfl
  refine ⟨_, ((Fips204.toPK pk A).rho, Fips204.toMat A), scaleUp (Fips204.toPK pk A).t1, rfl, ?_, A, hm, rfl⟩
  have hl' : pk.length = 1952 := by
    have : (Refine.Mldsa.par .MlDsa65).pkLen = 1952 := by decide +kernel
    exact hl.trans this
  have e2 : (Fips204.toPK pk A).encode = pk := Fips204.encode_toPK hl' A
  rw [e, e2]
  exact ⟨hl, ⟨A, hA, hm⟩, h3⟩

/-- A seed of ρ on which ExpandA ends. -/
theorem seed_ends : ∃ rho : Rho, (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (.ofFn rho)).isSome := by
  obtain ⟨vk, -, pk, -, hs, -, hp, -⟩ := Refine.Mldsa.Witness.keys_exist .MlDsa65
  obtain ⟨set, m, t1, tr⟩ := vk
  obtain rfl : set = .MlDsa65 := hs
  obtain ⟨hl, ⟨A, hA, -⟩, -⟩ := hp
  have p65 : (Refine.Mldsa.par .MlDsa65).pkLen = 1952 := by decide +kernel
  have hl' : pk.length = 1952 := hl.trans p65
  have l : (Fips204.pkDecode Fips204.ml65 pk).1.length = 32 := by simp [Fips204.pkDecode, Fips204.part, hl']
  refine ⟨fix 32 (Fips204.pkDecode Fips204.ml65 pk).1, ?_⟩
  rw [ofFn_fix 32 _ l]
  exact Option.isSome_iff_exists.2 ⟨A, hA⟩

/-- The pair key that party J lacks, in a run of the witness: 32 bytes J. -/
def pairOf (J : Party) : Bytes := List.replicate 32 (J.castLE (by norm_num))
theorem pairKeys : Code.PairKeys pairOf := by
  refine ⟨fun a b e => ?_, fun J => by simp [pairOf]⟩
  have := congrArg (·.head?) e
  simp only [pairOf, List.head?_replicate, Nat.add_one_ne_zero, if_false, Option.some.injEq] at this
  exact Fin.ext (by simpa using congrArg Fin.val this)

theorem vec_of (ty : UScalarTy) (m n : ℕ) [NeZero m] (hm : m ≤ 2 ^ ty.numBits) (hn : n ≤ 2000) (x : Fin n → ZMod m) :
    ∃ v : alloc.vec.Vec (UScalar ty), Rust.Below m v.val x := by
  obtain ⟨v, -, h⟩ := WP.spec_imp_exists (words_spec ty (List.ofFn fun i => (x i).val) (by simp; scalar_tac)
    (fun y hy => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy; exact (ZMod.val_lt _).trans_le hm))
  exact ⟨v, h⟩
def t0 : RustTag := Array.repeat _ 0#u32
theorem t0_tag : IsTag t0 0 := by unfold IsTag Rust.Below; decide +kernel
def g0 : nunatak.field.Gf256 := Array.repeat _ 0#u64
def two {α : Type} (a b : α) : Std.Array α 2#usize := Array.make 2#usize [a, b]
theorem two0 {α : Type} [Inhabited α] (a b : α) : (two a b).val[0]! = a := by simp [two, Array.make]
theorem two1 {α : Type} [Inhabited α] (a b : α) : (two a b).val[1]! = b := by simp [two, Array.make]
theorem gf_zero : gf g0 = 0 := by
  have : nats g0.val = [0, 0, 0, 0] := by decide +kernel
  simp only [gf, this, Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero]
  simp [gfOf]
theorem tag_zero : etaMac.tag (gf g0, gf g0) 0 = gf g0 := by
  have z (M : EtaMac) (η : Eta) : M.tag (0, 0) η = 0 := by simp [EtaMac.tag]
  rw [gf_zero]
  exact z etaMac 0
/-- The premises of start hold for E₁ and those of answer for E₂, in one setting, one batch name and one attempt number, where
the tag on E₁'s η is true. -/
def Held : Prop := ∃ S L k₀ b₀ h₀ k₁ b₁ h₁, HoldsKey 0 S k₀ ∧ HoldsBatch 0 S L b₀ ∧ HoldsAttempt 0 S h₀ ∧
    HoldsKey 1 S k₁ ∧ HoldsBatch 1 S L b₁ ∧ HoldsAttempt 1 S h₁ ∧ b₀.sid = b₁.sid ∧ h₀.attempt = h₁.attempt ∧
    (S.r.tag 0).2.2 = etaMac.tag (S.r.key 0).2.2 (S.r.eta 0)
set_option maxRecDepth 20000 in
theorem premises_pair : Held := by
  obtain ⟨pk, a, t, hk⟩ := key_met
  have q32 : q ≤ 2 ^ UScalarTy.U32.numBits := by decide +kernel
  let P : AttemptPiece := (fun _ => 171, 0, 0)
  let S : Setting := ⟨a, t, 0, ⟨Equiv.refl _, 0, 0, fun _ => none, fun _ => false⟩,
    ⟨⟨Equiv.refl _, 0, 0⟩, 0, fun _ => P, 0, 0, fun _ => (0, 0, gf g0, gf g0), fun _ => (0, 0, gf g0), fun _ => none,
      fun _ => none, none, none, none, none, none, false⟩⟩
  obtain ⟨z5, h5⟩ := vec_of .U32 q (5 * 256) q32 (by norm_num) 0
  obtain ⟨z6, h6⟩ := vec_of .U32 q (6 * 256) q32 (by norm_num) 0
  obtain ⟨tt, ht⟩ := vec_of .U32 q (6 * 256) q32 (by norm_num) (modq (low t))
  obtain ⟨x0, hx0⟩ := vec_of .U32 q (5 * 256) q32 (by norm_num) (xi 0)
  obtain ⟨d0, hd0⟩ := vec_of .U8 8 (5 * 256) (by decide) (by norm_num) (dither 0)
  obtain ⟨r0, hr0⟩ := vec_of .U8 8 (5 * 256) (by decide) (by norm_num) 0
  obtain ⟨e0, he0⟩ := vec_of .U8 16 (6 * 256) (by decide) (by norm_num) 0
  obtain ⟨wa, hwa⟩ := vec_of .U32 q (6 * 256) q32 (by norm_num) (xi' a.2 0 (pieceOf 0) 0 P)
  obtain ⟨wb, hwb⟩ := vec_of .U32 q (6 * 256) q32 (by norm_num) (xi' a.2 0 (pieceOf 1) 0 P)
  obtain ⟨wc, hwc⟩ := vec_of .U32 q (6 * 256) q32 (by norm_num) (xi' a.2 0 2 0 P)
  obtain ⟨c, -, hc⟩ := WP.spec_imp_exists (words_spec .U32 (chiWords 0)
    (by simp only [chiWords, List.length_flatten, List.map_ofFn, Function.comp_def, List.length_append, List.length_ofFn,
          List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; scalar_tac)
    (fun y hy => by
      simp only [chiWords, List.mem_flatten, List.mem_ofFn] at hy
      obtain ⟨l, ⟨r, rfl⟩, hy⟩ := hy
      rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy <;>
        exact (ZMod.val_lt _).trans_le q32))
  let m0 : alloc.vec.Vec I32 := .from (List.replicate 1280 0#i32) (by rw [List.length_replicate]; scalar_tac)
  have hm0 : IntsAre m0.val (maskOf P) := by
    have : maskOf P = fun _ => 0 := funext fun _ => by simp only [maskOf, P]; decide +kernel
    rw [this, IntsAre, List.ofFn_const, ints, alloc.vec.Vec.from_val, List.map_replicate]; rfl
  let tg : alloc.vec.Vec RustTag := .from (List.replicate 256 t0) (by rw [List.length_replicate]; scalar_tac)
  have htg : IsTags tg.val 0 := ⟨by rw [alloc.vec.Vec.from_val, List.length_replicate], fun k => by
    rw [alloc.vec.Vec.from_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact k.isLt), List.getElem_replicate]
    exact t0_tag⟩
  let key : Std.Array U8 32#usize := Array.repeat _ 0#u8
  let b : nunatak.online.BatchHeld := ⟨Array.repeat _ 0#u8, tg, ⟨c⟩, tg, key⟩
  let k : nunatak.online.KeyHeld := ⟨z5, z6, z5, z6, tt, pk⟩
  refine ⟨S, ⟨0, bytes key.val⟩, k, b,
    ⟨0#u32, two x0 x0, two d0 d0, two m0 m0, r0, two wa wc, e0, e0, g0, t0, t0, (g0, g0), t0, t0⟩, k, b,
    ⟨0#u32, two x0 x0, two d0 d0, two m0 m0, r0, two wb wc, e0, e0, g0, t0, t0, (g0, g0), t0, t0⟩,
    ⟨⟨h5, h6⟩, ⟨h5, h6⟩, ht, hk⟩, ⟨htg, hc, htg, rfl⟩,
    ⟨⟨by rw [two0]; exact hx0, by rw [two0]; exact hd0, by rw [two0]; exact hm0, by rw [two0]; exact hwa⟩,
      ⟨by rw [two1]; exact hx0, by rw [two1]; exact hd0, by rw [two1]; exact hm0, by rw [two1]; exact hwc⟩, hr0, he0, he0,
      ⟨t0_tag, t0_tag, rfl⟩, t0_tag, t0_tag, rfl⟩,
    ⟨⟨h5, h6⟩, ⟨h5, h6⟩, ht, hk⟩, ⟨htg, hc, htg, rfl⟩,
    ⟨⟨by rw [two0]; exact hx0, by rw [two0]; exact hd0, by rw [two0]; exact hm0, by rw [two0]; exact hwb⟩,
      ⟨by rw [two1]; exact hx0, by rw [two1]; exact hd0, by rw [two1]; exact hm0, by rw [two1]; exact hwc⟩, hr0, he0, he0,
      ⟨t0_tag, t0_tag, rfl⟩, t0_tag, t0_tag, rfl⟩, rfl, rfl, tag_zero.symm⟩

/-- **An honest start.** Under any MAC, E₁'s start gives a message, and E₂'s answer to those bytes is Ok. -/
def Starts : Prop := ∀ mac : Mac, ∃ (X : nunatak.Ext) (k₀ : nunatak.online.KeyHeld) (b₀ h₀ : _) (k₁ b₁ h₁ : _)
    (f x : Slice U8) (y : nunatak.online.Started) (m : alloc.vec.Vec U8), @Macs X mac ∧
    @nunatak.online.start X k₀ b₀ h₀ f = ok (.Ok (y, m)) ∧ x.val = m.val ∧
    ∃ z, @nunatak.online.answer X k₁ b₁ h₁ f x = ok (.Ok z)
theorem starts : Starts := by
  intro mac
  obtain ⟨S, L, k₀, b₀, h₀, k₁, b₁, h₁, a₁, a₂, a₃, c₁, c₂, c₃, sid, num, tag⟩ := premises_pair
  letI X := ext ⟨mac, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have M : @Macs X mac := fun _ _ _ => (WP.spec_ok _).2 (bytes_arr _ _)
  let L' : Link := ⟨mac, L.key⟩
  have T := steps S L' M
  let f : Slice U8 := (alloc.vec.Vec.new U8).deref
  have hf : f.val.length < 2 ^ 30 := by simp [f, alloc.vec.Vec.deref]
  obtain ⟨r, e, y, m, rfl, hm, -⟩ := WP.spec_imp_exists (T.start k₀ b₀ h₀ f a₁ ⟨a₂.tags, a₂.chi, a₂.masks, a₂.link⟩ a₃ hf)
  have hx : m.deref.val = m.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨r', e', G⟩ := WP.spec_imp_exists (T.answer k₁ b₁ h₁ f m.deref c₁ ⟨c₂.tags, c₂.chi, c₂.masks, c₂.link⟩ c₃ hf)
  refine ⟨X, k₀, b₀, h₀, k₁, b₁, h₁, f, m.deref, y, m, M, e, hx, ?_⟩
  rw [hx, hm, ← sid, ← num] at G
  unfold step2 step1 at G
  rw [if_neg (by simp), if_neg (not_not.2 (sealed_seal _ _ _ _)), reads.one, if_neg (not_not.2 tag)] at G
  cases r' with
  | Ok z => exact ⟨z, e'⟩
  | Err => exact G.elim

end Refine.Nunatak.Witness
