import Seed.Witness.EpochRealSession
import Seed.Witness.EpochFrame
import Seed.Witness.PhaseDigestsSmall
/-! # The premises of the epoch over the real layers can be met

Four parties over Z_3329 with f = 1 and T = 3, one keyed view, digests of 48 bytes, a KEM whose ciphertext is its key,
and schemes whose signature is the message. ML-KEM's parts and the digests of posts are any. The world has one key seed
and one verification key, so anyone can sign, and each term of the session is at least 1. It shows that the premises
can be met and the game played, and its bounds say nothing. -/
noncomputable section
namespace Seed.Witness.EpochReal
open Classical Finset Common Seed.Keys Seed.Witness.Session Seed.EpochReal
open Seed.Witness.Epoch (setup Leaf slots core)
local instance (priority := high) : DecidableEq Zp := fun a b => propDecidable (a = b)
set_option exponentiation.threshold 400
variable {C : Type} [Fintype C] (m : Timelock.Kem C) (Lb : Type) [Fintype Lb]

abbrev plain := four (U := Unit) (V := Unit) id fun _ => True
def seedFrame : Seed.Session.Frame setup (pts 4 × Fin 1) (Seed.Session.Real.kinds (Unit × Unit) Unit Key Unit Key) Key
    (Weights setup 36) (Fin (cols setup)) 36 where
  attempt := plain.attempt
  point := plain.point
  seed _ := ()
  lasting _ := 0
  coins _ _ _ _ := 0
  base :=
    { run := Prod.mk, part := id, id := fun r i d => (r, i, d), counted := Prod.mk, fileId := fun c h x => (c, h, x)
      echoed := Prod.mk, slice := id, root := id, longKey := fun _ => (), kem := plain.base.kem
      check := plain.base.check, streamed := plain.base.streamed, low := plain.base.low, decCoin := plain.base.decCoin
      decShown := plain.base.decShown, decCol := plain.base.decCol, flat := plain.base.flat
      unflat := plain.base.unflat }
def keysCore : Phase.KeyCore (Phase.Real.kinds Zp Unit Unit Key 1) Key (Fin 8304 → Zp) (Fin 8224) (Fin 8268) Leaf Unit
    36 1 where
  base :=
    { committee := pts 4, T := 3, timely := true, name := Prod.mk, run := Prod.mk, part := id
      junk := fun r i _ => (r, i, fun _ => none, 0), junky := (· = none), blank := ()
      id := fun r i d => (r, i, d), counted := Prod.mk, slice := id, read := Prod.mk, go := Prod.mk
      root := fun a b c => (a, b, c), kem := ⟨fun a => ((), a), fun _ _ => (0, 0), fun _ c => c⟩
      check := (core m).base.check, streamed := (core m).base.streamed, place := (core m).base.place
      mask := (core m).base.mask, square := (core m).base.square, digit := (core m).base.digit
      lin := (core m).base.lin, const := (core m).base.const, decDigits := (core m).base.decDigits
      decCol := (core m).base.decCol }
  seed _ _ := ()
  kemSeed n i s := (n, i, s)
  coins r i s j := (r, i, s, j)
  limit := 1
  solve := (core m).solve
  cover := (core m).cover
abbrev Posted := Zp × Phase.Ctx (Phase.Real.τ (keysCore m) Digest) × Phase.Body Zp (Phase.Real.τ (keysCore m) Digest)
/-- The signature is the message under the map g. If strict fails, every signature verifies. -/
def copying {M G : Type} (strict : Prop) (g : M → G) : Sig Unit Unit Unit M Unit (Option G) :=
  ⟨fun _ => ((), ()), fun _ x _ => some (g x), fun _ x s => strict → s = some (g x)⟩
/-- The small world. strict says whether signatures under phase keys are checked. -/
def small (H : Seed.Session.Real.Signable seedFrame Digest ⊕ Unit × Zp × Leaf → Digest) (H' : Posted m → Digest)
    (strict : Prop) : Seed.EpochReal.World where
  S := Unit; U := Unit; V := Unit; P := Zp; Pr := pts 4 × Fin 1; K := Key; G := Weights setup 36
  Col := Fin (cols setup); Y := Key; R := Unit; G' := Fin 8304 → Zp; Col' := Fin 8224; I := Fin 8268
  Root := Leaf; C := C; Lb := Lb; Bs := Unit; Sd := Unit; Cn := Key; EK := Unit; DK := Unit; Ct := Key
  VK := Unit; Ss := Unit; SK := Unit; O := Unit; Rn := Unit; Sg := Option ((Digest ⊕ Unit) ⊕ Digest)
  Dp := Digest; Dg := Digest; Gs := Key; Lg := Key; k := 36; k' := 36; f := 1
  p := setup
  seed := seedFrame
  keys := ⟨keysCore m, slots.sq, m⟩
  row := id
  kem := plainKem Key
  sig _ := copying True .inl
  hash := H
  core := copying strict .inr
  digest := H'
  mine _ := True
  blank := ()

theorem seed_ok : seedFrame.Ok 4 4 (1 / 3329 ^ 21) (1 / 3329 ^ 36) :=
  have h := small_ok (U := Unit) (V := Unit) 1 id fun _ => True
  ⟨h.setup, h.quorum, h.point, fun r i j => ⟨fun _ _ _ _ c hc => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hc; rfl, rfl⟩, h.check, h.streamed, h.low, h.sound, h.slots, h.flat⟩
theorem le_inst {A B : Type} {i i' : Fintype A} {j j' : Fintype B} (h : @Fintype.card A i ≤ @Fintype.card B j) :
    @Fintype.card A i' ≤ @Fintype.card B j' := Subsingleton.elim i i' ▸ Subsingleton.elim j j' ▸ h
theorem long_enough (n : ℕ) (h : 33 ≤ n) : Fintype.card Digest ≤ Fintype.card (Fin n → Zp) := by
  rw [Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
omit [Fintype C] in
theorem keys_code : Nonempty (Phase.Real.Code (keysCore m) Digest) :=
  Phase.code_exists (⟨keysCore m, ∅, 0, ∅⟩ : Phase.Game ..) Epoch.zero_off
    (by rw [ZMod.card]; exact lt_of_eq_of_lt (congrArg (2 * ·) (card_pts (n := 4) (by norm_num))) (by norm_num))
    (le_inst ((long_enough 8268 (by norm_num)).trans
      (Fintype.card_le_of_injective (fun y => (y, (0 : Fin 36 → Zp))) fun _ _ e => congrArg Prod.fst e)))
    (le_inst (long_enough 8224 (by norm_num)))
variable (H H' strict)
/-- The small world meets the premises, and the translation has its places and labels. -/
theorem small_fits : (small m Lb H H' strict).Ok 4 4 5 1 (1 / 3329 ^ 21) (1 / 3329 ^ 36) (1 / 3329 ^ 36)
    (1 / Fintype.card Key) ∧ Nonempty (Phase.Real.Code (keysCore m) Digest) := by
  obtain ⟨-, b, c⟩ := digests_fit (U := Unit) (V := Unit) 4 1 3 1 (by norm_num) id fun _ => True
  have k := Epoch.core_maps m
  refine ⟨⟨seed_ok, ⟨fun θ h => ?_, ⟨k.1, k.2, k.3⟩, rfl⟩,
    ⟨le_rfl, fun s i => card_le_one.2 fun a x b y => ?_⟩, (plain_kem Key).1, ⟨by norm_num, le_inst b, le_inst c⟩,
    Function.injective_id, fun _ => by simp [small, sized, text]⟩, keys_code m⟩
  · have g := Epoch.game_ok m θ h
    exact ⟨g.sizes, g.check, g.streamed, g.layout, g.slots, g.sound, g.finds, g.solve, g.cover, h⟩
  · exact Prod.ext (Subtype.ext ((Uq.mem_filter'.1 x).2.2.trans (Uq.mem_filter'.1 y).2.2.symm))
      (Subsingleton.elim (α := Fin 1) _ _)
theorem small_able : Able (w := small m Lb H H' strict) procOf () 4 4 (1 / 3329 ^ 21) (1 / 3329 ^ 36) := by
  have t := team (U := Unit) (V := Unit) id (fun _ => True) (n := 4) (by norm_num) le_rfl
  obtain ⟨a, b, c⟩ := digests_fit (U := Unit) (V := Unit) 4 1 3 1 (by norm_num) id fun _ => True
  exact ⟨seed_ok, finds_all (U := Unit) (V := Unit) id fun _ => True, ⟨t.proc, t.sub, t.many⟩,
    fun π => Prod.ext (Subtype.ext (congrArg (fun y : pts 4 => y.val) (dif_pos π.1.2)))
      (Subsingleton.elim (α := Fin 1) _ _),
    Seed.Session.Real.exists_code (Dg := Digest) seed_ok a (le_inst b) (le_inst c), fun _ _ => rfl,
    fun _ _ _ _ _ => rfl, ⟨rfl, rfl⟩, trivial⟩
end Seed.Witness.EpochReal
