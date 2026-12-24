import Refine.RimeWider.Proof.Named.Tools
import Refine.RimeWider.Proof.Measured
import Refine.RimeWider.Proof.Ends.Sources
/-! # A party's calls under heads -/
noncomputable section
namespace Refine.RimeWider.Heads
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open Session (try_ok try_err passed_on need_pos need_neg refuses)
open Dealer (slice_to slice_from)
open Ends (bind_ok)

variable {φ : Fns} {a : Signer}
theorem commit_short (hρ : a.g.ρ ∈ rows) {fresh z} (h : a.commit φ fresh = .ok z) : z.2.length < 2 ^ 31 := by
  have ⟨_, _, b10, b11, _, _, hK⟩ := (tame hρ).session
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  have : 32 * a.g.ρ.bits * (6 * a.g.ρ.K) ≤ 32 * 11 * (6 * 210) := Nat.mul_le_mul (by omega) (by omega)
  simp only [List.length_append, Session.H_length, packed_eq, AllLive.Tie.packed_length]
  omega
theorem reveal_sends {c b ctx msg z} (h : a.reveal φ c b ctx msg = .ok z) : z.2 = c.sd := by
  iterate 6 obtain ⟨_, -, h⟩ := bind_ok h
  cases h; rfl
theorem flag_sends (hρ : a.g.ρ ∈ rows) {r b z} (h : a.flag φ r b = .ok z) : z.2.length < 2 ^ 31 ∧ z.1.S = r.S := by
  have ⟨_, _, _, _, _, _, hK⟩ := (tame hρ).session
  iterate 4 obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  exact ⟨by rw [bitBytes, AllLive.Tie.bitsBytes_length]; omega, rfl⟩
theorem respond_short {f b m} (h : a.respond φ f b = .ok m) : m.length < 2 ^ 31 := by
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨l, hl, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  have two : l.length ≤ 2 := by
    unfold wanted at hl
    dsimp only at hl
    split at hl
    · rename_i c; cases hl; simp; omega
    · cases hl
  have each (k : ℕ) : ((f.pick k).elim [] fun p => packed 23 5 (entry (a.response φ f k p.c))).length ≤ 3680 := by
    cases f.pick k
    · simp
    · simp [packed_eq, AllLive.Tie.packed_length]
  match l, two with
  | [], _ => simp
  | [k], _ => have := each k; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega
  | [k, j], _ =>
    have := each k; have := each j
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]; omega

variable [rime_wider.Ext] (hX : Computes φ) {R : Links} (e₁ : R.committed = IsCommitted) (e₂ : R.revealed = IsRevealed)
  (e₃ : R.flagged = IsFlagged) {x : party.Signer} (h : IsKeyed φ x a)
include h in
theorem takes_spec {o : party.Owner} {w : Owner} (ho : IsOwner o w) (b : Slice U8) (v : alloc.vec.Vec U8) {z : Bytes} (e : Same v z) :
    named.Signer.takes x o b v.deref ⦃ c => c = true ↔ a.Owns φ w ∧ z <+: bytes b.val ⦄ := by
  unfold named.Signer.takes
  refine spec_bind (Session.owns_spec h ho) fun y hy => ?_
  rw [hy]
  by_cases own : a.Owns φ w
  · simp only [if_pos own, core.result.Result.is_ok, bind_tc_ok, if_true, and_iff_right own]; exact begins_spec b v e
  · simp [core.result.Result.is_ok, own]
include hX e₁ e₂ e₃ h
theorem headClaims {reveal : Committed → Bytes → Bytes → Bytes → Except Why (Revealed × Bytes)}
    {flag : Revealed → Bytes → Except Why (Flagged × Bytes)} {serves : Parties → Prop}
    (hr : ∀ u c (b ctx msg : Slice U8), IsCommitted u c → Fit φ a c.owner → x.reveal u b ctx msg
      ⦃ (Gives (Sends IsRevealed) · (reveal c (bytes b.val) (bytes ctx.val) (bytes msg.val))) ⦄)
    (hr' : ∀ c b ctx msg z, reveal c b ctx msg = .ok z → a.reveal φ c b ctx msg = .ok z)
    (hf : ∀ u r (b : Slice U8), IsRevealed u r → Fit φ a r.c.owner → x.flag u b ⦃ (Gives (Sends IsFlagged) · (flag r (bytes b.val))) ⦄)
    (hf' : ∀ r b z, flag r b = .ok z → a.flag φ r b = .ok z) (hs : ∀ s : U64, x.serves s = ok (decide (serves (setOf s.val)))) :
    HeadClaims φ R x a reveal flag serves where
  onCommit b fresh := by
    unfold named.Signer.on_commit Signer.onCommit
    rw [bytes_length]
    dsimp only
    split <;> rename_i c
    · rw [need_neg (by scalar_tac)]; exact refuses rfl
    have lb : b.val.length = 32 := by scalar_tac
    rw [need_pos lb]
    refine spec_bind (slice_to b _ (by simp [lb])) fun s es => ?_
    simp only [party.Signer.group, group.Group.id, bind_tc_ok]
    refine spec_bind (front_spec _) fun s1 e1 => ?_
    rw [Keys.slice_ne, bind_tc_ok]
    have same : s.val = s1.val ↔ (bytes b.val).take 16 = (a.g.gid φ).take 16 := by
      rw [← h.group.gid, ← bytes_take, ← bytes_take, bytes_inj, es, e1]; rfl
    split <;> rename_i d
    · rw [need_neg fun k => by simp [same.2 k] at d]; exact refuses rfl
    rw [need_pos (same.1 (by simpa using d))]
    simp only [lift, bind_tc_ok, Array.to_slice_mut]
    refine spec_bind (slice_from b _ (by simp [lb])) fun s3 e3 => ?_
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ s3 (by simp [e3, lb])) fun s4 e4 => ?_
    subst e4
    generalize hw : Array.from_slice (Array.repeat 16#usize 0#u8) s4 = w
    have ew : bytes w.val = (bytes b.val).drop 16 := by
      rw [← hw, Array.from_slice_val _ _ (by simp [e3, lb]), e3, bytes_drop]; rfl
    refine spec_bind (Session.commit_spec hX h fresh) fun r k => ?_
    obtain ⟨⟨u, m⟩, z, rfl, e, k1, k2⟩ | ⟨e, rfl, k'⟩ := k.cases
    swap
    · simp only [try_err, passed_on, bind_tc_ok, k']; exact refuses rfl
    simp only [try_ok, bind_tc_ok, lift, party.Signer.party, e, COMMIT_val]
    refine spec_bind (sent_spec _ _ w m k2 (commit_short h.group.row.listed e)) fun v ev => (spec_ok _).2 ⟨⟨e₁ ▸ k1, ew⟩, ?_⟩
    rwa [ew, h.party.1] at ev
  onReveal u c b ctx msg hu fit := by
    obtain ⟨hu, en⟩ := hu
    rw [e₁] at hu
    have aw : u.awaits ⦃ (Same · (head 2 0 c.2)) ⦄ := by
      unfold named.Committed.awaits; rw [REVEAL_val, ← en]; simp only [lift, bind_tc_ok]; exact head_spec ..
    have l : (head 2 0 c.2).length = 19 := en ▸ head_length ..
    refine ⟨aw, ?_⟩
    unfold named.Signer.on_reveal Signer.onReveal taken
    simp only [party.Committed.impl.owner, party.Committed.impl.digest, party.Signer.group, group.Group.impl.row, bind_tc_ok]
    refine spec_bind aw fun o eo => spec_bind (takes_spec h hu.owner b o eo) fun t ht => ?_
    split <;> rename_i k
    swap
    · rw [if_neg fun d => k (ht.2 ⟨d.1.1, d.2⟩)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    have ⟨_, tn, n64, _⟩ := (tame h.group.row.listed).sizes
    have eT := h.group.row.sizes.2.1
    have sg : x.g.row.signers ⦃ (·.val = a.g.ρ.T) ⦄ := by unfold params.Row.signers; rw [← eT]; step*
    refine spec_bind sg fun n en => ?_
    simp only [party.Signer.party, bind_tc_ok]
    refine spec_bind (lists_spec b n _ _ (by omega)) fun t' ht' => ?_
    rw [en, hu.digest, h.party.1] at ht'
    split <;> rename_i k'
    swap
    · rw [if_neg fun d => k' (ht'.2 d.1.2)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    rw [if_pos ⟨⟨(ht.1 k).1, ht'.1 k'⟩, (ht.1 k).2⟩]
    refine spec_bind (rest_spec b l (ht.1 k).2) fun s es => spec_bind (hr _ _ s ctx msg hu fit) fun r k => ?_
    rw [es] at k
    obtain ⟨⟨y, m⟩, z, rfl, e, k1, k2⟩ | ⟨e, rfl, k'⟩ := k.cases
    swap
    · simp only [try_err, passed_on, bind_tc_ok, k']; exact refuses rfl
    simp only [try_ok, bind_tc_ok, lift, party.Signer.party, party.Revealed.impl.session, e, REVEAL_val]
    refine spec_bind (sent_spec _ _ _ m k2 ?_) fun v ev => (spec_ok _).2 ⟨by rw [Links.shown, e₂]; exact k1, ?_⟩
    · rw [reveal_sends (hr' _ _ _ _ _ e), ← hu.seed, bytes_length]; simp
    · rwa [k1.session, h.party.1] at ev
  onFlag u r b hu fit := by
    rw [Links.shown, e₂] at hu
    have aw : u.awaits ⦃ (Same · (head 3 0 r.ssid)) ⦄ := by
      unfold named.Revealed.awaits
      simp only [party.Revealed.impl.session, bind_tc_ok, lift, FLAG_val]
      rw [← hu.session]; exact head_spec ..
    have l : (head 3 0 r.ssid).length = 67 := hu.session ▸ long_length ..
    refine ⟨aw, ?_⟩
    unfold named.Signer.on_flag Signer.onFlag taken
    simp only [party.Revealed.owner, bind_tc_ok]
    refine spec_bind aw fun o eo => spec_bind (takes_spec h hu.c.owner b o eo) fun t ht => ?_
    split <;> rename_i k
    swap
    · rw [if_neg (mt ht.2 k)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    rw [if_pos (ht.1 k)]
    simp only [party.Revealed.impl.session, party.Revealed.impl.set, bind_tc_ok]
    have ew := hu.session
    refine spec_bind (later_spec b l (ht.1 k).2) fun s es => spec_bind (hf _ _ s hu fit) fun y k => ?_
    rw [es] at k
    obtain ⟨⟨y, m⟩, z, rfl, e, k1, k2⟩ | ⟨e, rfl, k'⟩ := k.cases
    swap
    · simp only [try_err, passed_on, bind_tc_ok, k']; exact refuses rfl
    have ⟨l2, eS⟩ := flag_sends h.group.row.listed (hf' _ _ _ e)
    simp only [try_ok, bind_tc_ok, lift, party.Signer.party, e, FLAG_val]
    refine spec_bind (sent_spec _ _ _ m k2 l2) fun v ev => (spec_ok _).2 ⟨⟨e₃ ▸ k1, ew, hu.set.1.trans eS.symm⟩, ?_⟩
    rwa [ew, h.party.1] at ev
  onRespond u f b hu fit := by
    obtain ⟨hu, en, eS⟩ := hu
    rw [e₃] at hu
    have aw : u.awaits ⦃ (Same · (head 4 0 f.2)) ⦄ := by
      unfold named.Flagged.awaits; rw [RESPOND_val, ← en]; simp only [lift, bind_tc_ok]; exact head_spec ..
    have l : (head 4 0 f.2).length = 67 := en ▸ long_length ..
    refine ⟨aw, ?_⟩
    unfold named.Signer.on_respond Signer.onRespond taken
    simp only [party.Flagged.impl.owner, bind_tc_ok]
    refine spec_bind aw fun o eo => spec_bind (takes_spec h hu.owner b o eo) fun t ht => ?_
    split <;> rename_i k
    swap
    · rw [if_neg (mt ht.2 k)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    rw [if_pos (ht.1 k), hs, bind_tc_ok, eS]
    split <;> rename_i d
    swap
    · rw [need_neg (by simpa using d)]; exact refuses rfl
    rw [need_pos (by simpa using d)]
    refine spec_bind (later_spec b l (ht.1 k).2) fun s es => spec_bind (Session.respond_spec hX h _ _ s hu fit) fun y k => ?_
    rw [es] at k
    obtain ⟨m, z, rfl, e, k2⟩ | ⟨e, rfl, k'⟩ := k.cases
    swap
    · simp only [try_err, passed_on, bind_tc_ok, k']; exact refuses rfl
    simp only [try_ok, bind_tc_ok, lift, party.Signer.party, e, RESPOND_val]
    refine spec_bind (sent_spec _ _ _ m k2 (respond_short e)) fun v ev => (spec_ok _).2 ?_
    rwa [en, h.party.1] at ev
end Refine.RimeWider.Heads
