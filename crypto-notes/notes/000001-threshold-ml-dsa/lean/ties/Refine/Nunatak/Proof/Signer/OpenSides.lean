import Refine.Nunatak.Proof.Signer.OpenSmall
/-! # The signers' halves of the adder, and Signer::new -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open _root_.Nunatak.Adder (Bit bit Slot carryAt)
open nunatak.adder (Planes Draw Shares)
open _root_.Nunatak.Engine.Adder (local₁ local₂ dealerRel₁ dealerRel₂)

section Side
variable {side : nunatak.adder.Side} {words : ℕ} {idx : ℕ → ℕ} {planes : Planes} (hw : words < 2 ^ 20)
  (hi : Sliced planes (shape side).n words idx)
include hw hi
theorem first_part {d : Draw} {h : ℕ → Slot (shape side).n → Bit} (hd : DrawOk side words d)
    (a : ∀ c < 64 * words, ∀ l, Used (shape side) l → seedA d c l = h c l) : Shares.first side planes d ⦃ sh =>
      HoldsLocal side words (fun c => local₁ (idx c) (h c)) sh ∧ nunatak.adder.dealer_part side planes d.carry sh false ⦃ pt =>
        IsPart pt words fun c => dealerRel₁ (shape side) (local₁ (idx c) (h c)) ⦄ ⦄ :=
  WP.spec_mono (shares_first_spec side words idx planes d hw hi hd) fun sh e =>
    have l : HoldsLocal side words (fun c => local₁ (idx c) (h c)) sh :=
      holdsLocal_congr e.1 fun c hc => ⟨rfl, fun l hl => (a c hc l hl).symm⟩
    ⟨l, relations.dealer side words planes d.carry sh _ false hw hi.1 hd.1 l fun c hc i lt =>
      ⟨hi.2 i lt c hc, carry_bit hd.2.2.2.2 hd.1.1 hc (fun j hj => a c hc (.carry j) (.inl hj)) lt⟩⟩
theorem second_part {d : nunatak.adder.Dealt} {m : Planes} {h H : ℕ → Slot (shape side).n → Bit} (hd : DealtOk side words d)
    (hm : Shaped m (shape side).b words)
    (a : ∀ c < 64 * words, ∀ l, Nunatak.Adder.Dealt (shape side) l → dealtAt d c l = H c l)
    (b : ∀ c < 64 * words, ∀ i : Fin (shape side).n, 3 ≤ i.val → i.val < (shape side).b → bitAt m i.val c = h c (.mask i)) :
    Shares.second side planes d m ⦃ sh => HoldsLocal side words (fun c => local₂ (idx c) (h c) (H c)) sh ∧
      nunatak.adder.dealer_part side planes d.carry sh true ⦃ pt =>
        IsPart pt words fun c => dealerRel₂ (shape side) (local₂ (idx c) (h c) (H c)) ⦄ ⦄ :=
  WP.spec_mono (shares_second_spec side words idx planes d m hw hi hd hm) fun sh e =>
    have l : HoldsLocal side words (fun c => local₂ (idx c) (h c) (H c)) sh :=
      holdsLocal_congr e.1 fun c hc => ⟨rfl, fun l hl => by
        cases l with
        | mask i => rcases hl with y | ⟨_, y, u, v⟩; exacts [y.elim, by cases y; exact (b c hc i u v).symm]
        | carry i => exact hl.elim (fun y => (a c hc _ y).symm) fun ⟨_, y, _⟩ => by cases y
        | first i => exact hl.elim (fun y => (a c hc _ y).symm) fun ⟨_, y, _⟩ => by cases y
        | prod i => exact hl.elim (fun y => (a c hc _ y).symm) fun ⟨_, y, _⟩ => by cases y⟩
    ⟨l, relations.dealer side words planes d.carry sh _ true hw hi.1 hd.1 l fun c hc i lt =>
      ⟨hi.2 i lt c hc, carry_bit hd.2.2.2.1 hd.1.1 hc (fun j hj => a c hc (.carry j) hj) lt⟩⟩
end Side
/-- The dealt planes that the crate decodes are the halves that the part names. -/
theorem decoded (side : Side) {items a : ℕ} {d} {y : Bytes} (few : items ≤ 64) (h : DealtOk (rs side) (itemWords side * items) d)
    (e : dealtBytes (rs side) d = (y.drop a).take (sideLen side items)) (c : ℕ) (hc : c < 64 * (itemWords side * items))
    (l : Slot side.n) (hl : Nunatak.Adder.Dealt side.shape l) : dealtAt d c l = flat side (sideOf side items y a) c l := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (dealt_plane side l hl).1
  have lt := dealtPlane_lt hj
  have it := item_lt side few hc
  have co := Engine.coords_eq side
  have kv : (split side c).1.val = c / side.coords := by
    have pos := (Engine.itemWords_pos side).1
    exact toCap_val ((Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [co]; nlinarith))
  rw [← dealt_bit h l hj hc, e, bitIn_take (by
    rw [sideLen_eq, co]
    calc 64 * (itemWords side * items) * j + c < 64 * (itemWords side * items) * (j + 1) := by rw [Nat.mul_add_one]; omega
      _ ≤ 64 * (itemWords side * items) * (side.n + side.b) := Nat.mul_le_mul_left _ lt
      _ = _ := by ring), bitIn_drop]
  simp only [flat, sideOf, if_pos it, hj, Option.elim_some]
  congr 1
  rw [kv, show (split side c).2.val = c % side.coords from rfl, Nat.add_mul, Nat.add_assoc, Nat.add_assoc, Nat.div_add_mod', co]
  ring

variable (I P st) in
/-- The signer's halves on both sides, and its parts of the dealer's relations. -/
structure Sided (n : Option Shares) (c : Shares) (u : Option nunatak.adder.Part) (v : nunatak.adder.Part) : Prop where
  both : HoldsBoth I.rq (I.loc P st) n c
  some : u.isSome ↔ 0 < I.rq.plan.fresh
  nonce : ∀ z ∈ u, IsPart z (20 * I.rq.plan.fresh) (flat .nonce fun k c =>
    if I.me = 0 then dealerRel₁ (Side.shape .nonce) (I.loc P st .nonce k c) else dealerRel₂ (Side.shape .nonce) (I.loc P st .nonce k c))
  commit : IsPart v (24 * I.rq.plan.attempts.length) (flat .commit fun k c =>
    if I.me = 0 then dealerRel₁ (Side.shape .commit) (I.loc P st .commit k c)
    else dealerRel₂ (Side.shape .commit) (I.loc P st .commit k c))
theorem loc_first (me : I.me = 0) (s : Side) : I.loc P st s = fun k c =>
    local₁ (I.indices st s k c).1 ((I.seedD I.sid).halves s k c) := by
  funext k c; simp only [Nunatak.Engine.Inputs.loc, localOf, me, if_true]
theorem loc_second (me : I.me ≠ 0) (s : Side) : I.loc P st s = fun k c =>
    local₂ (I.indices st s k c).1 ((I.seedD I.sid).halvesB s k c) (Nunatak.Engine.Inputs.dealtIn P s k c) := by
  funext k c; simp only [Nunatak.Engine.Inputs.loc, localOf, me, if_false]

variable [nunatak.Ext] {k : Arr 32#usize} {sid : Arr 64#usize} {r : nunatak.engine.Plan} (K : Keyed k sid I.sid I.seedD)
  (h : IsPlan r I.rq.plan) (ok : I.rq.plan.Ok)
include K h ok
theorem first_nonce_spec (me : I.me = 0) : nunatak.engine.first_nonce k sid r ⦃ n u => (n.isSome ↔ 0 < I.rq.plan.fresh) ∧
    (∀ z ∈ n, HoldsLocal .Nonce (20 * I.rq.plan.fresh) (flat .nonce (I.loc P st .nonce)) z) ∧
    (u.val.head?.isSome ↔ 0 < I.rq.plan.fresh) ∧ ∀ z ∈ u.val.head?, IsPart z (20 * I.rq.plan.fresh)
      (flat .nonce fun k c => dealerRel₁ (Side.shape .nonce) (I.loc P st .nonce k c)) ⦄ := by
  have fr := h.fresh
  have few : I.rq.plan.fresh ≤ 64 := ok.1
  unfold nunatak.engine.first_nonce
  split
  · have z : I.rq.plan.fresh = 0 := by scalar_tac
    exact (WP.spec_ok _).2 (by simp [z])
  have pos : 0 < r.fresh.val := by scalar_tac
  step with nonce_indices_spec K h ok false as ⟨ia, hia⟩
  have d := first_draws_spec K .nonce r.fresh pos (by omega)
  simp only [rs, fr] at d
  step with d as ⟨d, hd, ed⟩
  step with first_part (side := .Nonce) (words := 20 * I.rq.plan.fresh) (by omega) hia hd
    (fun c hc l hl => ed c hc l (used_plane .nonce l hl)) as ⟨sh, hs, hp⟩
  step with hp as ⟨pt, hpt⟩
  step as ⟨u, hu⟩
  rw [loc_first me, hu]
  exact ⟨by simp; omega, fun _ e => by cases e; exact hs, by simp; omega, fun _ e => by cases e; exact hpt⟩
theorem second_nonce_spec (me : I.me ≠ 0) (y : Slice U8) (long : dealtLen I.rq.plan ≤ y.val.length)
    (part : P = .inr (twoOf I.rq.plan (bytes y.val))) : nunatak.engine.second_nonce k sid r y ⦃ o => ∃ a u n, o = .Ok (a, u, n) ∧
    a.val = sideLen .nonce I.rq.plan.fresh ∧ (n.isSome ↔ 0 < I.rq.plan.fresh) ∧
    (∀ z ∈ n, HoldsLocal .Nonce (20 * I.rq.plan.fresh) (flat .nonce (I.loc P st .nonce)) z) ∧
    (u.val.head?.isSome ↔ 0 < I.rq.plan.fresh) ∧ ∀ z ∈ u.val.head?, IsPart z (20 * I.rq.plan.fresh)
      (flat .nonce fun k c => dealerRel₂ (Side.shape .nonce) (I.loc P st .nonce k c)) ⦄ := by
  have fr := h.fresh
  have few : I.rq.plan.fresh ≤ 64 := ok.1
  have room : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have len : sideLen .nonce I.rq.plan.fresh = 5600 * I.rq.plan.fresh := by simp [sideLen, Side.n, Side.b, Side.coords]; omega
  unfold nunatak.engine.second_nonce
  split
  · have z : I.rq.plan.fresh = 0 := by scalar_tac
    exact (WP.spec_ok _).2 ⟨_, _, _, rfl, by rw [len, z]; rfl, by simp [z]⟩
  have pos : 0 < r.fresh.val := by scalar_tac
  have w := words_spec .nonce
  simp only [decide_true, if_true] at w
  step with w as ⟨a₁, h₁⟩
  replace h₁ : a₁.val = 20 := h₁
  step as ⟨a₂, h₂⟩
  replace h₂ : a₂.val = 20 * I.rq.plan.fresh := by rw [h₂, h₁, fr, Nat.mul_comm]
  have cnt : 8 * dealtCount .Nonce * a₂.val = sideLen .nonce I.rq.plan.fresh := by
    rw [len, h₂]; show 8 * 35 * _ = _; omega
  step with dealt_decode_spec .Nonce a₂ y 0#usize (by omega) (by rw [cnt, len]; scalar_tac) as ⟨o, ho⟩
  simp only [cnt] at ho
  rcases o with _ | ⟨d, a⟩
  · exact absurd ho (by unfold dealtLen at long; scalar_tac)
  obtain ⟨ha, -, hd, hb⟩ := ho
  rw [h₂] at hd
  simp only [core.option.Option.ok_or, res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  step with nonce_indices_spec K h ok false as ⟨ib, hib⟩
  have m := second_masks_spec K .nonce r.fresh pos (by omega)
  simp only [rs, fr] at m
  step with m as ⟨m, hm, em⟩
  step with second_part (side := .Nonce) (words := 20 * I.rq.plan.fresh) (by omega) hib hd hm
    (decoded .nonce few hd hb) (fun c hc i u v => em c hc (.mask i) (by simpa [planeB] using ⟨u, v⟩)) as ⟨sh, hs, hp⟩
  step with hp as ⟨pt, hpt⟩
  step as ⟨u, hu⟩
  refine ⟨a, u, some sh, rfl, by simpa using ha, ?_⟩
  rw [loc_second me, hu, part]
  exact ⟨by simp; omega, fun _ e => by cases e; exact hs, by simp; omega, fun _ e => by cases e; exact hpt⟩

end Refine.Nunatak.Engine.Exchange
