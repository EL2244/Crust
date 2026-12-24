import Refine.Seed.Witness.PlayMet
import Refine.Seed.Witness.PlayPublic
import Refine.Seed.Proof.PairTr

/-! # The premise of the game on the public calls can be met

With the code's ML-KEM and ML-DSA, and with stand-ins under which the deliverer gets through. The game puts its oracles
in place of the hashes, and kem_seed gives the secret itself. -/

noncomputable section
namespace Refine.Seed.Witness

open Aeneas Aeneas.Std Aeneas.Std.WP Rust varve Classical Refine.Seed.Session Refine.Seed.Session.Proof
open Refine.Seed.SessionTop (Given)

theorem fit_met (kem : varve_keys.Ext) (hk : @KemReturns kem.toExt) (hs : Streams) (ha : Apart) (big : 2 ^ 63 ≤ Usize.max)
    (st : setup.Setup) (hst : SetupOk st) (Pr : Type) (pt : Pr → F) (hp : ∀ π, pt π ∈ (model st).committee ()) :
    ∃ H : Setup.Calls, @Setup.CallsAre (running kem).toExt H ∧ ∃ (G : Given Pr) (secret : Wide → Array U8 64#usize),
      G.base = H.toSession ∧ G.point = pt ∧ (∀ s, ∀ y ∈ H.lastingPair s, ∃ v ∈ H.lastingKey y.2, G.lasting s = (y.1, v)) ∧
      SessionRound.Fit st G secret ∧ Play.Sound G ∧ ∀ π, (G.base.phasePair (G.phase π)).isSome := by
  obtain ⟨H, hc, G, e1, e2, e3, ok, hS, hP⟩ := Play.sound_met kem hk hs ha big st hst Pr pt hp
  letI X := (running kem).toExt
  have tr : ∀ s, ∀ y ∈ H.lastingPair s, ∀ v ∈ H.lastingKey y.2, v.tr = y.1.1.parts.tr := fun s y hy v hv => by
    obtain ⟨r, er, tr⟩ := spec_imp_exists (Refine.Seed.Proof.pair_tr .MlDsa65 (keyArr s))
    have pair := post (hc.2.2.2.2.1 (keyArr s)) er
    rw [Refine.Seed.Proof.Games.key_keyArr, show H.lastingPair s = _ from hy] at pair
    obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.1 pair
    obtain ⟨w, ew, hw⟩ := spec_imp_exists (hc.2.2.2.2.2 a.2.slice)
    exact tr a rfl v (lasting_some (ew.trans (congrArg Result.ok (hw.trans hv))))
  obtain ⟨seed, r, e0, hr⟩ := (pair_some .MlDsa65).imp fun _ h => spec_imp_exists h
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 hr
  obtain ⟨y0, hy0⟩ : ∃ y, y ∈ H.lastingPair (key seed) := ⟨(a.1, nats a.2.val), by rw [← post (hc.2.2.2.2.1 seed) e0]; rfl⟩
  obtain ⟨ext, secret, he⟩ := SessionRound.Proof.fit_exists X H.toSession hc.1
  refine ⟨H, hc, { G with ext := ext, lasting := fun s => G.lasting (if (H.lastingPair s).isSome then s else key seed) }, secret,
    e1, e2, fun s y hy => ?_, ⟨⟨ok.1, hst, ok.2.2.1, ok.2.2.2.1, fun K hK => (he K (e1 ▸ hK)).1, fun _ => ok.2.2.2.2.2 _⟩,
    fun K hK => (he K (e1 ▸ hK)).2, fun s => ?_⟩, ⟨fun _ => hS.1 _, hS.2⟩, hP⟩
  · dsimp only
    rw [if_pos (by rw [show H.lastingPair s = _ from hy]; rfl)]
    exact e3 s y hy
  · dsimp only
    split
    · rename_i c
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 c
      obtain ⟨v, hv, e⟩ := e3 s y hy
      rw [e]; exact tr s y hy v hv
    · obtain ⟨v, hv, e⟩ := e3 _ y0 hy0
      rw [e]; exact tr _ y0 hy0 v hv

namespace Play
open Result Refine.Seed.SessionTop Refine.Seed.SessionRound
open Keyed (ct ct_val ctl spread_of)

/-- The stand-ins of stand_in_reaches, with a lasting pair of keys that hold one tr, meet Fit, Spread and Sound, and the
deliverer gets through on the public calls but for a chance below 2^-239. -/
theorem stand_in_public (big : 2 ^ 63 ≤ Usize.max) (st : setup.Setup) (hst : SetupOk st) (u : ViewN) :
    ∃ (G : Given (party st)) (secret : Wide → Array U8 64#usize) (ρ : F → party st), Fit st G secret ∧ (∀ π, G.point π = π) ∧
      (∀ j ∈ party st, G.point (ρ j) = j) ∧ _root_.Seed.Session.Real.Spread (kem G) (1 / 2 ^ 256) ∧ Sound G ∧
      (∀ y : CDraws st G, Lucky ρ y) ∧ ∀ real, 1 - 1 / 2 ^ 239 ≤
        oPlay secret real (deliverer (st := st) (G := G) ρ u) fun a y O => Through ρ a y O.W.ghost := by
  have hn := hst.2.1
  obtain ⟨sk, vk, so, hh, hk, hs, -⟩ := stand_in 4 le_rfl (by omega) st.plan hst.2.2.2.2
  obtain ⟨l65, v, ev, g65⟩ := Witness.post (@SignReturns.lasting (standIn sk vk).toExt hs (.repeat _ 0#u8)) rfl _ rfl
  obtain ⟨-, w, ew, g87⟩ := Witness.post (@SignReturns.phase (standIn sk vk).toExt hs (.repeat _ 0#u8)) rfl _ rfl
  obtain ⟨k1, k2, k3, -, -⟩ := hk
  obtain ⟨s1, -, s3, s4, s5, s6⟩ := hs
  letI X := apart sk vk
  have hh : HashesReturn := { hh with }
  have hk : KemReturns := ⟨k1, k2, k3, fun _ m => (spec_ok _).2 ⟨fun _ => rfl, by
    rintro _ ⟨⟩; show (ct m).val.length = 1568; rw [ct_val, ctl]⟩, fun _ _ => (spec_ok _).2 fun _ _ => rfl⟩
  have len : ∀ s, (seeded s).val.length = 2592 := fun s => by
    rw [seeded_val, List.length_append, List.length_replicate, s.property]; rfl
  have hs : SignReturns := ⟨s1, fun s => (spec_ok _).2 (by
    rintro _ ⟨⟩; exact ⟨so, vk, congrArg ok (if_pos (len s)), fun c m r σ e => ⟨(g87 c m r σ e).1, rfl⟩⟩), s3, s4, s5, s6⟩
  have hH := calls_are hh hk hs
  have hL := laws hk hs
  have hC := correct hs
  obtain ⟨ext, secret, he⟩ := SessionRound.Proof.fit_exists X.toExt Witness.calls.toSession hH.1
  obtain ⟨v0, k0, pv, sk0, tr⟩ := Refine.Seed.Proof.keys_tied .MlDsa65
  have l0 : Log.SigningOk (k0.1, .MlDsa65) := sk0
  have p1 : (1 : F) ∈ party st := (Session.Proof.mem_committee hn).2 (by have := hst.1; exact ⟨le_rfl, by show 1 ≤ _; omega⟩)
  let G : Given (party st) := ⟨Witness.calls.toSession, fun _ => ((k0.1, .MlDsa65), v0), Subtype.val, fun _ _ => 0, fun _ => 0, ext⟩
  let ρ : F → party st := fun j => if h : j ∈ party st then ⟨j, h⟩ else ⟨1, p1⟩
  have hρ : ∀ j ∈ party st, G.point (ρ j) = j := fun j hj => congrArg Subtype.val (dif_pos hj)
  have okG : Ok st G := ⟨big, hst, hL.1, fun π => π.2, fun K hK => (he K hK).1, fun _ => ⟨l0, pv⟩⟩
  have fit : Fit st G secret := ⟨okG, fun K hK => (he K hK).2, fun _ => tr⟩
  have ka' : ∀ m : Key, key (ka m) = m := fun m => Function.invFun_eq ⟨_, Refine.Seed.Proof.Games.key_keyArr m⟩
  have enc : ∀ k m, G.base.encaps k m = (nats (ct (ka m)).val, m) := fun k m => by
    show Witness.calls.encaps k m = _
    simp only [Witness.calls, read_ok (show varve.ext.encapsulate _ _ = ok _ from rfl), Option.map_some, Option.getD_some, ka']
  have pair : ∀ s, G.base.phasePair s = some ((sk, .MlDsa87), nats (seeded (ka s)).val) := fun s =>
    read_ok (show varve.ext.phase_pair _ = ok _ from rfl) _ _
  have sign : ∀ k, Log.SigningOk k → ∀ c m r, (G.base.sign k c m r).isSome := fun k h c m r => by
    show (Witness.calls.sign k c m r).isSome
    simp only [Witness.calls, h, if_true, read_ok (show varve.ext.sign k _ _ _ = ok _ from rfl)]; rfl
  have hS : Sound G := ⟨fun _ c m r x e => by
    have e : Witness.calls.sign (k0.1, .MlDsa65) c m r = some x := e
    simp only [Witness.calls, l0, if_true, read_ok (show varve.ext.sign _ _ _ _ = ok _ from rfl), Option.map_some] at e
    exact ⟨by rw [← Option.some.inj e, nats_length]; exact zeros_length _ _, read_ok (show varve.ext.verify _ _ _ _ = ok _ from rfl) _ _⟩, hC.2⟩
  have lucky : ∀ y : CDraws st G, Lucky ρ y := fun y => ⟨fun i _ j _ _ => ?_, fun j _ => ⟨?_, fun k hk => ?_⟩⟩
  · have m : (sig G false).meets (sig G false) ≤ 1 / 2 ^ 256 := by
      rw [show (2 : ℝ) ^ 256 = Fintype.card Key by rw [SessionTop.Proof.card_key]; norm_num]
      refine meets_le (f := fun s => ((sig G false).keygen s).1) fun a b e => ?_
      have e : ((G.base.phasePair a).map (·.2)).getD [] = ((G.base.phasePair b).map (·.2)).getD [] := Sum.inr.inj e
      rw [pair, pair] at e
      have e := Refine.Seed.Proof.nats_injective e
      rw [seeded_val, seeded_val] at e
      rw [← ka' a, ← ka' b, Aeneas.Std.Array.ext _ _ (List.append_cancel_right e)]
    refine ⟨G, secret, ρ, fit, fun _ => rfl, hρ, spread_of G fun ek m _ => by rw [enc], hS, lucky, fun real => le_trans ?_
      (public_reaches hρ hS fit real u)⟩
    have z : cPlay real (deliverer (st := st) (G := G) ρ u) (fun _ y _ => ¬ Lucky ρ y) = 0 := by
      simp only [lucky, not_true, cPlay, _root_.Seed.chance]
      simp
    have c : (Fintype.card (party st) : ℝ) ≤ 128 := by
      rw [Fintype.card_coe, (sizes hst).1]; exact_mod_cast hn
    have n : (st.n.val : ℝ) ≤ 128 := by exact_mod_cast hn
    have a : (Fintype.card (party st) : ℝ) ^ 2 * (sig G false).meets (sig G false) ≤ 128 ^ 2 * (1 / 2 ^ 256) :=
      mul_le_mul (by gcongr) m (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
    have r : rare st.n.val (8 * st.n.val + 4) (8 * st.n.val) st.n.val ≤
        ((128 + 2) * (8 * 128 + 4) + (9 * (128 + 1) ^ 2 + 2 * 128 + 1) * (8 * 128) + 5) ^ 2 / 2 ^ 384 := by
      unfold rare
      push_cast
      gcongr
    have s : (128 : ℝ) ^ 2 * (1 / 2 ^ 256) +
        ((128 + 2) * (8 * 128 + 4) + (9 * (128 + 1) ^ 2 + 2 * 128 + 1) * (8 * 128) + 5) ^ 2 / 2 ^ 384 ≤ 1 / 2 ^ 240 := by
      rw [show (2 : ℝ) ^ 384 = 2 ^ 192 * 2 ^ 192 by rw [← pow_add]]
      norm_num
    rw [z]
    unfold SessionRound.apart
    have : (1 : ℝ) / 2 ^ 239 = 2 * (1 / 2 ^ 240) := by norm_num
    linarith
  · have v := SessionTop.Proof.Cells.Back.valid_key okG (y.1.1.1 (.inl (ρ j)))
    have e : ∀ m, (kem G).encaps ((kem G).keygen (y.1.1.1 (.inl (ρ j)))).1 m = (some (toBlock _ (nats (ct (ka m)).val)), m) :=
      fun m => (if_pos v).trans (by rw [enc])
    show (kem G).decaps _ ((kem G).encaps ((kem G).keygen (y.1.1.1 (.inl (ρ j)))).1 _).1 =
      ((kem G).encaps ((kem G).keygen (y.1.1.1 (.inl (ρ j)))).1 _).2
    rw [e]
    show Witness.calls.decaps _ (ofBlock _) = _
    have back : ∀ a, ofBlock (toBlock 1568 (nats (ct a).val)) = nats (ct a).val := fun a =>
      SessionTop.Proof.Cells.Back.ofBlock_toBlock (by rw [nats_length, ct_val, ctl]) (SessionTop.Proof.Cells.nats_byte _)
    rw [back]
    simp only [Witness.calls, read_ok (show varve.ext.decapsulate _ _ = ok _ from rfl), Option.map_some, Option.getD_some,
      Refine.Seed.Proof.Games.key_keyArr]
    rw [show nats (ct (ka _)).val = nats (ct (ka _)).slice.val from rfl, sl_eq]
    refine (funext fun i => ?_).trans (ka' _)
    show byte (ct _).val[i.val]! = byte _
    rw [ct_val, getElem!_pos _ _ (by rw [ctl]; omega), List.getElem_append_left (by simp), getElem!_pos]
  · rw [SessionTop.Proof.Machine.joinKey_eq okG, pair, pair]
    show (if _ then _ else _) ≠ _
    split_ifs <;> nofun
  · unfold signature signWith toSign
    dsimp only
    split
    · exact sign _ l0 _ _ _
    · show (((G.base.phasePair _).map (·.1)).bind _).isSome
      rw [pair]
      exact sign _ so _ _ _

end Play

end Refine.Seed.Witness
