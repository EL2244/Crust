import Refine.Seed.Witness.Game
import Refine.Seed.Witness.BatchTop
import Refine.Seed.Proof.BatchTop

/-! # The premises of the games' bounds hold together

At four parties, under a stand-in KEM whose ciphertext is its coins and zeros and whose shared key is its coins, with the
hashes' bodies and the translated ML-DSA: Ok with Spread for the session's game, and Ok with Spread and Scattered for the
game of the keys. -/

noncomputable section
namespace Refine.Seed.Witness.Keyed

open Aeneas Aeneas.Std Aeneas.Std.WP varve Classical Result
open SessionTop (ofBlock toBlock)

theorem plain_enc (X) {H : Session.Calls} (hc : @Session.CallsAre (running (plain X)).toExt H) (ek : SessionTop.Block 1568)
    (u : Key) (v : H.kemValid (ofBlock ek)) : H.encaps (ofBlock ek) u = (Rust.nats (ct (keyArr u)).val, u) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, k4, -⟩ := hc
  have hl : (Rust.unbytes (List.ofFn ek)).length ≤ Usize.max := by
    rw [Rust.unbytes_length, List.length_ofFn]; scalar_tac
  have ek' : Rust.nats (Slice.from _ hl).val = ofBlock ek := by
    rw [Slice.from_val, SessionTop.Proof.Machine.nats_block]
  have := (spec_ok _).1 (k4 (Slice.from _ hl) (keyArr u) (by rw [ek']; exact v))
  rw [ek', Refine.Seed.Proof.Games.key_keyArr] at this
  have g := (Option.some.inj this).symm
  rw [g]
  exact Prod.ext rfl (Refine.Seed.Proof.Games.key_keyArr u)

theorem spread_of {Pr} (G : SessionTop.Given Pr)
    (h : ∀ (ek : SessionTop.Block 1568) u, G.base.kemValid (ofBlock ek) → (G.base.encaps (ofBlock ek) u).2 = u) (ek κ) :
    _root_.Seed.share (fun m => ((SessionTop.kem G).encaps ek m).2 = κ) ≤ 1 / 2 ^ 256 := by
  have hc : (Fintype.card Key : ℝ) = 2 ^ 256 := by simp [Key, Fintype.card_fin]; norm_num
  rw [← hc]
  have k : ∀ m, ((SessionTop.kem G).encaps ek m).2 = m := fun m => by
    unfold SessionTop.kem; dsimp only; split_ifs with v
    · exact h ek m v
    · rfl
  exact share_one (fun m => ((SessionTop.kem G).encaps ek m).2) (fun a b e => (k a).symm.trans (e.trans (k b))) κ

def st4 : setup.Setup := ⟨.repeat _ 0#u8, 4#usize, 1#usize, 3#usize, ⟨1#usize, 0#usize, 1#usize, 1#usize, 1#usize, false⟩,
  ⟨.new _, .new _⟩, .new _⟩
theorem st4_ok : SetupOk st4 := by simp [SetupOk, PlanOk, st4]

/-- The premises of SessionTop.Bounds hold together, at four parties with one process each and γ = 2^-256. -/
theorem session_joint (X : varve_keys.Ext) (hs : Streams) (ha : Apart) (big : 2 ^ 63 ≤ Usize.max) :
    ∃ H : Setup.Calls, @Setup.CallsAre (running (plain X)).toExt H ∧ ∃ G : SessionTop.Given (Fin 4), G.base = H.toSession ∧
      (∀ s, ∀ y ∈ H.lastingPair s, ∃ v ∈ H.lastingKey y.2, G.lasting s = (y.1, v)) ∧ SessionTop.Ok st4 G ∧ Function.Injective G.point ∧
      _root_.Seed.Session.Real.Spread (SessionTop.kem G) (1 / 2 ^ 256) := by
  obtain ⟨H, hc, G, e, ep, la, ok⟩ := Witness.ok_met (plain X) (plain_returns X) hs ha big st4 st4_ok (Fin 4)
    (fun π => ((π.val + 1 : ℕ) : F)) (fun π => Finset.mem_image.2 ⟨π.val, Finset.mem_range.2 π.isLt, rfl⟩)
  refine ⟨H, hc, G, e, la, ok, ?_, spread_of G fun ek u v => ?_⟩
  · rw [ep]; decide
  · rw [e] at v ⊢; rw [plain_enc X hc.1 ek u v]

def tb : table.Table := ⟨⟨.repeat _ 0#u8, .repeat _ 0#u8, .new _, .new _, .new _, .new _, .repeat _ 0#u8⟩, .new _, .new _,
  .from [.repeat _ 0#u8, .repeat _ 0#u8] (by scalar_tac)⟩

/-- The premises of BatchTop.Bounds hold together at four parties with one keyed view, γ = δ = 2^-256. -/
theorem batch_joint (X : varve_keys.Ext) (hs : Streams) (ha : Apart) (big : 2 ^ 63 ≤ Usize.max) :
    ∃ H : Setup.Calls, @Setup.CallsAre (running (plain X)).toExt H ∧ ∃ G : BatchTop.Given st4, G.base.S = H.toSession ∧
      (∀ s, ∀ y ∈ H.lastingPair s, ∃ v ∈ H.lastingKey y.2, G.lasting s = (y.1, v)) ∧ BatchTop.Ok G ∧ G.limit = 1 ∧ _root_.Seed.Phase.Real.Spread (BatchTop.kem G) (1 / 2 ^ 256) ∧
      BatchTop.Scattered G (1 / 2 ^ 256) ∧ Nonempty (_root_.Seed.Phase.Real.Code (BatchTop.frame G).toCore Dig) := by
  obtain ⟨⟨H0, hc0, -⟩, -⟩ := bodies_meet (plain X) (plain_returns X) hs ha
  letI := (running (plain X)).toExt
  obtain ⟨v, hv, -⟩ := spec_imp_exists (Refine.Seed.Proof.Parse.head_to_bytes tb.head (by simp [tb]) (by simp [tb]) (by simp [tb]) (by simp [tb]))
  obtain ⟨root, hx, -⟩ := spec_imp_exists (Refine.Seed.Proof.Trees.root_spec hc0.1.2.1 tb v (by simp [tb]) hv)
  obtain ⟨H, hc, G, e, -, -, -, -, -, -, -, lim, la, ok⟩ := ok_met (plain X) (plain_returns X) hs ha big st4 st4_ok (by decide)
    (lengths_met st4 rfl rfl rfl) tb root hx rfl (fun _ _ _ => 0) ∅ 0 ∅ (Finset.empty_subset _) (Nat.zero_le _) ⟨0, fun _ => by simp⟩
  have f : ∀ (ek : SessionTop.Block 1568) u, G.base.S.kemValid (ofBlock ek) → G.base.S.encaps (ofBlock ek) u = (Rust.nats (ct (keyArr u)).val, u) :=
    fun ek u v => by rw [e] at v ⊢; exact plain_enc X hc.1 ek u v
  refine ⟨H, hc, G, e, la, ok, lim, spread_of (BatchTop.session G) fun ek u v => by
    show (G.base.S.encaps _ _).2 = _; rw [f ek u v], of_inj G fun ek v u u' h => ?_, (BatchTop.Proof.claim.2.1 _ G ok).2⟩
  have h' : toBlock 1568 (G.base.S.encaps (ofBlock ek) u).1 = toBlock 1568 (G.base.S.encaps (ofBlock ek) u').1 := by
    have a : ∀ u, ((BatchTop.kem G).encaps ek u).1 = some (toBlock 1568 (G.base.S.encaps (ofBlock ek) u).1) := fun u =>
      congrArg Prod.fst (if_pos v)
    exact Option.some.inj ((a u).symm.trans (h.trans (a u')))
  have b : ∀ u, ofBlock (toBlock 1568 (G.base.S.encaps (ofBlock ek) u).1) = (G.base.S.encaps (ofBlock ek) u).1 := fun u =>
    SessionTop.Proof.Machine.ofBlock_toBlock (BatchTop.Proof.Machine.encaps_bytes ok ek u v) (ok.2.2.2.2.1.2.1 _ _ v)
  have h2 := (b u).symm.trans ((congrArg ofBlock h').trans (b u'))
  rw [f ek u v, f ek u' v] at h2
  have h3 := Refine.Seed.Proof.nats_injective h2
  rw [ct_val, ct_val] at h3
  have h4 : keyArr u = keyArr u' := Aeneas.Std.Array.ext _ _ (List.append_cancel_right h3)
  rw [← Refine.Seed.Proof.Games.key_keyArr u, h4, Refine.Seed.Proof.Games.key_keyArr]

end Refine.Seed.Witness.Keyed
