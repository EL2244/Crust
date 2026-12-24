import Refine.Seed.Witness.Play
import Refine.Seed.Witness.Joint

/-! # A game that the deliverer wins

Under stand-ins for ML-KEM and ML-DSA, all premises of the session's bounds hold, no call fails, and the deliverer gets
to a final root and a tested seed with a chance near 1. The code's own ML-DSA meets the premise Sound. -/

noncomputable section
namespace Refine.Seed.Witness.Play

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Classical Refine.Seed.Session Refine.Seed.SessionTop
open Keyed (ct ct_val ctl spread_of share_one)

/-- A session's listed key is its seed and zeros. -/
def seeded (s : Array U8 32#usize) : alloc.vec.Vec U8 := .from (s.val ++ List.replicate 2560 0#u8) (by
  rw [List.length_append, List.length_replicate, s.property]; scalar_tac)
theorem seeded_val (s) : (seeded s).val = s.val ++ List.replicate 2560 0#u8 := by unfold seeded; exact alloc.vec.Vec.from_val _ _
/-- The stand-ins of Refine.Seed.Witness, but that a ciphertext is its coins and zeros, the shared key is the coins, and
the listed keys of two seeds differ. All parties share one lasting key, and verification accepts all. -/
abbrev apart (sk : mldsa.sign.SigningKey) (vk : mldsa.verify.PublicKey) : varve_keys.Ext := { standIn sk vk with
  ext_encapsulate := fun _ m => ok (some (ct m, ⟨m⟩))
  ext_decapsulate := fun _ c => ok (some ⟨keyArr fun i => byte c.val[i.val]!⟩)
  ext_phase_pair := fun s => ok (some ((sk, .MlDsa87), seeded s)) }

theorem meets_le {S V : Type} [Fintype S] [Nonempty S] {f : S → V} (h : Function.Injective f) :
    _root_.Seed.share (fun d : S × S => f d.1 = f d.2) ≤ 1 / Fintype.card S := by
  have : ((Finset.univ.filter fun d : S × S => f d.1 = f d.2).card : ℝ) ≤ Fintype.card S :=
    Nat.cast_le.2 (Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) fun a ha b hb e =>
      Prod.ext e (h (((Finset.mem_filter.1 ha).2.symm.trans (congrArg f e)).trans (Finset.mem_filter.1 hb).2)))
  have p : (0 : ℝ) < Fintype.card S := Nat.cast_pos.2 Fintype.card_pos
  unfold _root_.Seed.share
  rw [Fintype.card_prod, Nat.cast_mul, div_le_div_iff₀ (mul_pos p p) p, one_mul]
  exact mul_le_mul_of_nonneg_right (by convert this) p.le

/-- With words of 64 bits, for each setup in range and one process for each party: stand-ins meet Ok, Spread and Sound,
no call fails on any draw, and the deliverer wins but for a chance below 2^-240. -/
theorem stand_in_reaches (big : 2 ^ 63 ≤ Usize.max) (st : setup.Setup) (hst : SetupOk st) (u : ViewN) :
    ∃ (G : Given (party st)) (ρ : F → party st), Ok st G ∧ (∀ π, G.point π = π) ∧ (∀ j ∈ party st, G.point (ρ j) = j) ∧
      _root_.Seed.Session.Real.Spread (kem G) (1 / 2 ^ 256) ∧ Sound G ∧ (∀ y : CDraws st G, Lucky ρ y) ∧
      ∀ real, 1 - 1 / 2 ^ 240 ≤ cPlay real (deliverer (st := st) (G := G) ρ u) (Reached ρ) := by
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
  obtain ⟨ext, he⟩ := SessionTop.Proof.ext_exists X.toExt Witness.calls.toSession hH.1
  have lp : Witness.calls.lastingPair 0 = some ((sk, .MlDsa65), nats (zeros .U8 1952#usize).val) :=
    read_ok (show varve.ext.lasting_pair _ = ok _ from rfl) _ _
  obtain ⟨v0, hv0, sound⟩ := hC.1 _ _ lp
  have p1 : (1 : F) ∈ party st := (Session.Proof.mem_committee hn).2 (by have := hst.1; exact ⟨le_rfl, by show 1 ≤ _; omega⟩)
  let G : Given (party st) := ⟨Witness.calls.toSession, fun _ => ((sk, .MlDsa65), v0), Subtype.val, fun _ _ => 0, fun _ => 0, ext⟩
  let ρ : F → party st := fun j => if h : j ∈ party st then ⟨j, h⟩ else ⟨1, p1⟩
  have hρ : ∀ j ∈ party st, G.point (ρ j) = j := fun j hj => congrArg Subtype.val (dif_pos hj)
  have okG : Ok st G := ⟨big, hst, hL.1, fun π => π.2, he, fun _ => ⟨l65, (hL.2.2.1 _ _ hv0).2⟩⟩
  have ka' : ∀ m : Key, key (ka m) = m := fun m => Function.invFun_eq ⟨_, Refine.Seed.Proof.Games.key_keyArr m⟩
  have enc : ∀ k m, G.base.encaps k m = (nats (ct (ka m)).val, m) := fun k m => by
    show Witness.calls.encaps k m = _
    simp only [Witness.calls, read_ok (show varve.ext.encapsulate _ _ = ok _ from rfl), Option.map_some, Option.getD_some, ka']
  have pair : ∀ s, G.base.phasePair s = some ((sk, .MlDsa87), nats (seeded (ka s)).val) := fun s =>
    read_ok (show varve.ext.phase_pair _ = ok _ from rfl) _ _
  have sign : ∀ k, Log.SigningOk k → ∀ c m r, (G.base.sign k c m r).isSome := fun k h c m r => by
    show (Witness.calls.sign k c m r).isSome
    simp only [Witness.calls, h, if_true, read_ok (show varve.ext.sign k _ _ _ = ok _ from rfl)]; rfl
  have hS : Sound G := ⟨fun _ => sound, hC.2⟩
  have lucky : ∀ y : CDraws st G, Lucky ρ y := fun y => ⟨fun i _ j _ _ => ?_, fun j _ => ⟨?_, fun k hk => ?_⟩⟩
  · have m : (sig G false).meets (sig G false) ≤ 1 / 2 ^ 256 := by
      rw [show (2 : ℝ) ^ 256 = Fintype.card Key by rw [SessionTop.Proof.card_key]; norm_num]
      refine meets_le (f := fun s => ((sig G false).keygen s).1) fun a b e => ?_
      have e : ((G.base.phasePair a).map (·.2)).getD [] = ((G.base.phasePair b).map (·.2)).getD [] := Sum.inr.inj e
      rw [pair, pair] at e
      have e := Refine.Seed.Proof.nats_injective e
      rw [seeded_val, seeded_val] at e
      rw [← ka' a, ← ka' b, Aeneas.Std.Array.ext _ _ (List.append_cancel_right e)]
    refine ⟨G, ρ, okG, fun _ => rfl, hρ, spread_of G fun ek m _ => by rw [enc], hS, lucky, fun real => le_trans ?_
      (session_reaches okG hρ hS real u)⟩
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
    · exact sign _ l65 _ _ _
    · show (((G.base.phasePair _).map (·.1)).bind _).isSome
      rw [pair]
      exact sign _ so _ _ _

/-- With the code's ML-KEM and ML-DSA, and lasting keys from lasting_pair expanded by lasting_key, Ok and Sound hold, and
the fixed seeds of the keys for the next phase give keys. -/
theorem sound_met (kem : varve_keys.Ext) (hk : @KemReturns kem.toExt) (hs : Streams) (ha : Witness.Apart)
    (big : 2 ^ 63 ≤ Usize.max) (st : setup.Setup) (hst : SetupOk st) (Pr : Type) (pt : Pr → F) (hp : ∀ π, pt π ∈ party st) :
    ∃ H : Setup.Calls, @Setup.CallsAre (running kem).toExt H ∧ ∃ G : Given Pr, G.base = H.toSession ∧ G.point = pt ∧
      (∀ s, ∀ y ∈ H.lastingPair s, ∃ v ∈ H.lastingKey y.2, G.lasting s = (y.1, v)) ∧ Ok st G ∧ Sound G ∧
      ∀ π, (G.base.phasePair (G.phase π)).isSome := by
  obtain ⟨⟨H, hc, hl, hC, -⟩, -⟩ := bodies_meet kem hk hs ha
  letI X := (running kem).toExt
  obtain ⟨seed, r, e0, hr⟩ := (pair_some .MlDsa65).imp fun _ h => spec_imp_exists h
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 hr
  obtain ⟨y0, hy0⟩ : ∃ y, y ∈ H.lastingPair (key seed) :=
    ⟨(a.1, nats a.2.val), by rw [← Witness.post (hc.2.2.2.2.1 seed) e0]; rfl⟩
  obtain ⟨s87, r', e1, hr'⟩ := (pair_some .MlDsa87).imp fun _ h => spec_imp_exists h
  have next : (H.phasePair (key s87)).isSome := by
    rw [← Witness.post (Session.Proof.CallsAre.phasePair_is hc.1 s87) e1]; cases r'; cases hr'; rfl
  obtain ⟨ext, he⟩ := SessionTop.Proof.ext_exists (running kem).toExt H.toSession hc.1
  have pick : ∀ s, ∃ y : varve.ext.SigningKey × List ℕ, (∃ s', y ∈ H.lastingPair s') ∧ ∀ z ∈ H.lastingPair s, z = y :=
    fun s => by
      rcases e : H.lastingPair s with _ | y
      · exact ⟨y0, ⟨_, hy0⟩, nofun⟩
      · exact ⟨y, ⟨s, e⟩, fun z hz => (Option.some.inj hz).symm⟩
  choose y hy ey using pick
  choose s' hs' using hy
  choose v hv g using fun s => hC.1 _ _ (hs' s)
  exact ⟨H, hc, ⟨H.toSession, fun s => ((y s).1, v s), pt, fun _ _ => 0, fun _ => key s87, ext⟩, rfl, rfl,
    fun s z hz => ey s z hz ▸ ⟨v s, hv s, rfl⟩,
    ⟨big, hst, hl.1, hp, he, fun s => ⟨hl.2.2.2 _ _ (hs' s), (hl.2.2.1 _ _ (hv s)).2⟩⟩, ⟨g, hC.2⟩, fun _ => next⟩

end Refine.Seed.Witness.Play
