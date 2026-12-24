import Refine.Seed.Witness
import Refine.Seed.Proof.BatchTop.Machine.Calls
import Refine.Seed.Proof.BatchTop.Ext

/-! # The premise of the keys phase's games can be met -/

noncomputable section
namespace Refine.Seed.Witness.Keyed

open Aeneas Aeneas.Std Aeneas.Std.WP varve Classical Refine.Seed.Batch Refine.Seed.BatchTop

/-- On the code as it runs, with lasting keys from ext::lasting_pair and lasting_key, Ok can be met: for each table of this session whose root
returns, as that of an honest session does, each plan with a keyed view that Lengths admits, and any parties left out, tails and
holders within Ok's limits. -/
theorem ok_met (kem : varve_keys.Ext) (hk : @KemReturns kem.toExt) (hs : Streams) (ha : Apart) (big : 2 ^ 63 ≤ Usize.max)
    (st : setup.Setup) (hst : SetupOk st) (hkeys : keys st ≠ 0) (hl : Lengths st) (x : table.Table) (root)
    (hx : @table.Table.root (running kem).toExt x = .ok root) (sx : x.head.sid = st.sid)
    (hedge first tail holds) (h1 : first ⊆ committee st) (h2 : first.card ≤ st.f.val) (h3 : _root_.Seed.Phase.Low st.f.val tail) :
    ∃ H : Setup.Calls, @Setup.CallsAre (running kem).toExt H ∧ ∃ G : Given st, G.base.S = H.toSession ∧ G.table = x ∧
      @Batch.CallsAre (running kem) G.base ∧ G.root = dig root ∧ G.hedge = hedge ∧ G.first = first ∧ G.tail = tail ∧ G.holds = holds ∧ G.limit = st.f.val ∧
      (∀ s, ∀ y ∈ H.lastingPair s, ∃ v ∈ H.lastingKey y.2, G.lasting s = (y.1, v)) ∧ Ok G := by
  obtain ⟨⟨H, hc, hL, hC, B, eB, hB, -⟩, -⟩ := bodies_meet kem hk hs ha
  letI X := (running kem).toExt
  obtain ⟨s0, r, e0, hr⟩ := (pair_some .MlDsa65).imp fun _ h => spec_imp_exists h
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 hr
  have hy0 : (a.1, Rust.nats a.2.val) ∈ H.lastingPair (key s0) := by rw [← post (hc.2.2.2.2.1 s0) e0]; rfl
  obtain ⟨v0, hv0, -⟩ := hC.1 _ _ hy0
  obtain ⟨ext, he⟩ := BatchTop.Proof.ext_exists (running kem) B hB
  refine ⟨H, hc, ⟨B, fun s => ((H.lastingPair s).bind fun y => (H.lastingKey y.2).map (y.1, ·)).getD (a.1, v0),
    hedge, ext, x, dig root, first, tail, holds, st.f.val⟩, eB, rfl, hB, rfl, rfl, rfl, rfl, rfl, rfl, fun s y hy => ?_, big, hst, hkeys, hl, eB ▸ hL.1,
    eB ▸ hL.2.1, fun K hK => ⟨(he K hK).1, ?_, sx⟩, fun s => ?_, h1, h2, le_rfl, h3⟩
  · obtain ⟨v, hv, -⟩ := hC.1 _ _ hy
    refine ⟨v, hv, ?_⟩
    simp only [Option.mem_def] at hy hv
    simp [hy, hv]
  · dsimp only
    rw [(he K hK).2, hx]
    exact (spec_ok _).2 rfl
  · dsimp only
    rcases e : H.lastingPair s with _ | y
    · exact ⟨hL.2.2.2 _ _ hy0, (hL.2.2.1 _ _ hv0).2⟩
    · obtain ⟨v, hv, -⟩ := hC.1 _ _ e
      simp only [Option.mem_def] at hv
      simp only [Option.bind_some, hv, Option.map_some, Option.getD_some]
      exact ⟨hL.2.2.2 _ _ e, (hL.2.2.1 _ _ hv).2⟩

/-- Four parties with one keyed view meet Lengths. -/
theorem lengths_met (st : setup.Setup) (hn : st.n.val = 4) (hf : st.f.val = 1) (hk : keys st = 1) : Lengths st := by
  intro a h1 h2
  have : a = 3 ∨ a = 4 := by omega
  rcases this with rfl | rfl <;> simp [len, yield, width, columnsOf, packedLen, hf, hk]

/-! ## A KEM whose ciphertexts are scattered -/

section
open Result
open SessionTop (ofBlock toBlock)

theorem share_one {T β : Type} [Fintype T] (f : T → β) (h : Function.Injective f) (x : β) :
    _root_.Seed.share (fun u => f u = x) ≤ 1 / Fintype.card T := by
  unfold _root_.Seed.share
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun a ha b hb => h ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  rw [ha, hb]

theorem of_inj {st} (G : Given st)
    (inj : ∀ ek, G.base.S.kemValid (ofBlock ek) → Function.Injective fun u => ((kem G).encaps ek u).1) :
    Scattered G (1 / 2 ^ 256) := by
  intro ek x v
  have hc : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    simp [Key, Fintype.card_fun, Fintype.card_fin]; norm_num
  rw [← hc]
  exact share_one _ (inj ek v) x

theorem ctl (m : Array U8 32#usize) : (m.val ++ List.replicate 1536 0#u8).length = 1568 := by
  rw [List.length_append, List.length_replicate, m.property]; rfl
def ct (m : Array U8 32#usize) : alloc.vec.Vec U8 := .from (m.val ++ List.replicate 1536 0#u8) (by rw [ctl]; scalar_tac)
theorem ct_val (m) : (ct m).val = m.val ++ List.replicate 1536 0#u8 := by unfold ct; exact alloc.vec.Vec.from_val _ _
abbrev plain (X : varve_keys.Ext) : varve_keys.Ext := { X with
  ext_kem_key := fun _ => ok (zeros _ 1568#usize)
  ext_kem_expanded := fun _ => ok ⟨zeros _ 3168#usize⟩
  ext_kem_key_valid := fun k => ok (decide (k.length = 1568))
  ext_encapsulate := fun _ m => ok (some (ct m, ⟨m⟩))
  ext_decapsulate := fun _ _ => ok (some ⟨.repeat _ 0#u8⟩) }
theorem plain_returns (X) : @KemReturns (plain X).toExt :=
  @KemReturns.mk (plain X).toExt (fun _ => (spec_ok _).2 (congrArg ok (decide_eq_true (zeros_length _ 1568#usize)))) (fun _ => (spec_ok _).2 trivial)
    (fun _ => (spec_ok _).2 of_decide_eq_true) (fun _ m => (spec_ok _).2 ⟨fun _ => rfl, by
      rintro _ ⟨⟩; show (ct m).val.length = 1568; rw [ct_val, ctl]⟩)
    (fun _ _ => (spec_ok _).2 fun _ _ => rfl)

/-- Ok and Scattered at 2^-256 hold together, under a KEM whose ciphertext is its coins and zeros. -/
theorem scattered_met (X : varve_keys.Ext) (hs : Streams) (ha : Apart) (big : 2 ^ 63 ≤ Usize.max)
    (st : setup.Setup) (hst : SetupOk st) (hkeys : keys st ≠ 0) (hl : Lengths st) (x : table.Table) (root)
    (hx : @table.Table.root (running (plain X)).toExt x = .ok root) (sx : x.head.sid = st.sid) :
    ∃ G : Given st, Ok G ∧ Scattered G (1 / 2 ^ 256) := by
  obtain ⟨H, hc, G, e, -, -, -, -, -, -, -, -, -, ok⟩ := ok_met (plain X) (plain_returns X) hs ha big st hst hkeys hl x root hx sx
    (fun _ _ _ => 0) ∅ 0 ∅ (Finset.empty_subset _) (Nat.zero_le _) ⟨0, fun _ => by simp⟩
  refine ⟨G, ok, of_inj G fun ek v u u' h => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, k4, -⟩ := hc.1
  have hl : (Rust.unbytes (List.ofFn ek)).length ≤ Usize.max := by
    rw [Rust.unbytes_length, List.length_ofFn]; scalar_tac
  have ek' : Rust.nats (Slice.from _ hl).val = ofBlock ek := by
    rw [Slice.from_val, SessionTop.Proof.Machine.nats_block]
  have f : ∀ u, G.base.S.encaps (ofBlock ek) u = (Rust.nats (ct (keyArr u)).val, u) := fun u => by
    have := (spec_ok _).1 (k4 (Slice.from _ hl) (keyArr u) (by rw [ek', ← e]; exact v))
    rw [ek', Refine.Seed.Proof.Games.key_keyArr, ← e] at this
    have g := (Option.some.inj this).symm
    rw [g]
    exact Prod.ext rfl (Refine.Seed.Proof.Games.key_keyArr u)
  have h' : toBlock 1568 (G.base.S.encaps (ofBlock ek) u).1 = toBlock 1568 (G.base.S.encaps (ofBlock ek) u').1 := by
    have a : ∀ u, ((kem G).encaps ek u).1 = some (toBlock 1568 (G.base.S.encaps (ofBlock ek) u).1) := fun u =>
      congrArg Prod.fst (if_pos v)
    exact Option.some.inj ((a u).symm.trans (h.trans (a u')))
  have b : ∀ u, ofBlock (toBlock 1568 (G.base.S.encaps (ofBlock ek) u).1) = (G.base.S.encaps (ofBlock ek) u).1 := fun u =>
    SessionTop.Proof.Machine.ofBlock_toBlock (BatchTop.Proof.Machine.encaps_bytes ok ek u v) (ok.2.2.2.2.1.2.1 _ _ v)
  have h2 := (b u).symm.trans ((congrArg ofBlock h').trans (b u'))
  rw [f, f] at h2
  have h3 := Refine.Seed.Proof.nats_injective h2
  rw [ct_val, ct_val] at h3
  have h4 : keyArr u = keyArr u' := Aeneas.Std.Array.ext _ _ (List.append_cancel_right h3)
  rw [← Refine.Seed.Proof.Games.key_keyArr u, h4, Refine.Seed.Proof.Games.key_keyArr]
end

end Refine.Seed.Witness.Keyed
