import Refine.RimeWiderBound.Proof.Gates
/-! # A party's calls under heads -/
noncomputable section
namespace Refine.RimeWider.Bound
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open Rime (xorBytes)
open Session (try_ok try_err passed_on need_pos need_neg refuses H_length)
open Dealer (slice_to slice_from)
open Heads
open Ends (bind_ok)

theorem OFFER_val : named.bound.OFFER = 0#u8 := by unfold named.bound.OFFER; rfl
theorem headed_slice (s : U8) (j : U16) (nm : Array U8 16#usize) (body : Slice U8) (h : body.val.length < 2 ^ 31) :
    named.headed s j nm.to_slice body ⦃ (Same · (head s.val j.val (bytes nm.val) ++ bytes body.val)) ⦄ := by
  have big := usize_big
  unfold named.headed
  refine spec_bind (head_spec s j nm) fun o eo => ?_
  have l1 := Dealer.same_length eo
  rw [head_length] at l1
  exact spec_mono (extend_spec _ _ (by omega)) fun v ev => by rw [Same, ev, bytes_append, eo]
theorem stands_spec {a : Signer} (b : Slice U8) (p n : Usize) (s : U64) (i : U16) (v : Slice U8) (hp : p.val ≤ 27) (hn : n.val = a.g.ρ.T)
    (t : a.g.ρ.T ≤ 64) (hi : i.val = a.i) (hv : v.val.length ≤ 64) : named.bound.stands b p n s i v
      ⦃ c => c = true ↔ Stands a (bytes b.val) p.val (setOf s.val) (bytes v.val) ⦄ := by
  have big := usize_big
  have m1 : v.val.length * a.g.ρ.T ≤ 64 * 64 := Nat.mul_le_mul hv t
  unfold named.bound.stands Stands
  simp only [bytes_length]
  refine spec_bind (place_spec s i) fun m em => spec_bind (Usize.mul_spec (by simp [hn]; omega)) fun i1 e1 => ?_
  replace e1 : i1.val = v.val.length * a.g.ρ.T := by simpa [hn] using e1
  step as ⟨i2, e2⟩
  split <;> rename_i c
  · exact (spec_ok _).2 ⟨nofun, fun k => absurd k.1 (by scalar_tac)⟩
  have long : p.val + v.val.length * a.g.ρ.T ≤ b.val.length := by scalar_tac
  rw [and_iff_right long, ← hi]
  refine spec_bind (has_spec s i) fun y ey => ?_
  split <;> rename_i k
  swap
  · exact (spec_ok _).2 ⟨nofun, fun x => absurd (ey.2 x.1) k⟩
  have mem := ey.1 k
  rw [← idxOf_members mem] at em
  rw [← em, and_iff_right mem]
  split <;> rename_i k'
  · exact (spec_ok _).2 ⟨nofun, fun x => absurd x.1 (by scalar_tac)⟩
  have pn : m.val < a.g.ρ.T := by scalar_tac
  have m2 : v.val.length * (m.val + 1) ≤ v.val.length * a.g.ρ.T := Nat.mul_le_mul_left _ pn
  have m3 : v.val.length * (m.val + 1) = v.val.length * m.val + v.val.length := Nat.mul_succ ..
  rw [and_iff_right pn]
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun i3 e3 => ?_
  replace e3 : i3.val = v.val.length * m.val := by simpa using e3
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  refine spec_bind (Usize.mul_spec (by simp [e5]; omega)) fun i6 e6 => ?_
  replace e6 : i6.val = v.val.length * (m.val + 1) := by simpa [e5] using e6
  step as ⟨i7, e7⟩
  refine spec_bind (AllLive.Tie.slice_range b i4 i7 (by omega) (by omega)) fun y ey => ?_
  rw [slice_eq, spec_ok, decide_eq_true_eq, ← bytes_inj, ey, bytes_take, bytes_drop, show i7.val - i4.val = v.val.length by omega, e4, e3]
  rfl
theorem set_of_spec (b : Slice U8) : named.bound.set_of b ⦃ s => 27 ≤ b.val.length → s.val = num (bytes b.val) 19 8 ⦄ := by
  unfold named.bound.set_of
  rw [HEAD_val]
  step as ⟨i1, e1⟩
  refine spec_bind (Pₘ := fun w => 27 ≤ b.val.length → bytes w.val = part (bytes b.val) 19 8) ?_ fun w ew =>
    (spec_ok _).2 fun k => by rw [u64_from_le, ew k]; rfl
  split <;> rename_i c
  swap
  · exact (spec_ok _).2 fun k => absurd (by scalar_tac) c
  have long : 27 ≤ b.val.length := by scalar_tac
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨i4, e4⟩
  refine spec_bind (AllLive.Tie.slice_range b _ i4 (by simp; omega) (by omega)) fun s es => ?_
  have es : s.val = (b.val.drop 19).take 8 := by rw [es, show i4.val - (19#usize).val = 8 by simp; omega]; rfl
  have ls : s.val.length = 8 := by rw [es, List.length_take, List.length_drop]; omega
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ s (by simp [ls])) fun t et => (spec_ok _).2 fun _ => ?_
  subst et
  rw [Array.from_slice_val _ _ (by simp [ls]), es, bytes_take, bytes_drop]; rfl

variable {φ : Fns} {a : Signer}
theorem commit_short (hρ : a.g.ρ ∈ rows) {serves o b fresh z} (h : commit φ a serves o b fresh = .ok z) : z.2.length < 2 ^ 31 := by
  have ⟨_, _, b10, b11, _, _, hK⟩ := (tame hρ).session
  iterate 5 obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, e, h⟩ := bind_ok h
  cases h
  obtain ⟨_, -, e⟩ := bind_ok e
  cases e
  have : 32 * a.g.ρ.bits * (6 * a.g.ρ.K) ≤ 32 * 11 * (6 * 210) := Nat.mul_le_mul (by omega) (by omega)
  simp only [List.length_append, H_length, packed_eq, AllLive.Tie.packed_length]
  omega
theorem covered_length {sd S ssid} (l : sd.length = 48) : (covered φ a sd S ssid).length = 48 + 32 * ((members S).erase a.i).length := by
  have : (xorOver S a.i sd fun j => cover φ ssid j a.i (gate φ (a.key j) ssid j a.i)).length = 48 := fold_length _ l fun _ _ => H_length ..
  rw [covered, List.length_append, this]
  simp [List.length_flatMap, gate, H_length, mul_comm]
theorem flag_inner {inner r b z} (h : flag φ a inner r b = .ok z) : inner (b.take (48 * a.g.ρ.T)) = .ok z := by
  iterate 3 obtain ⟨_, -, h⟩ := bind_ok h
  exact h
def offered (x : named.bound.Offered) (o : Offered × Bytes) : Prop := IsOffered x.inner o.1 ∧ bytes x.«name».val = o.2
def listed (x : named.bound.Committed) (l : Listed × Bytes) : Prop := IsListed x.inner l.1 ∧ bytes x.«name».val = l.2

variable [rime_wider.Bound] (hX : Computes φ) (hB : Hashes φ) {R : Links} {B : States} (e₁ : B.offered = offered) (e₂ : B.listed = listed)
  (e₃ : R.revealed = IsRevealed) (e₄ : R.flagged = IsFlagged) {x : party.Signer} (h : IsKeyed φ x a)
include hX hB e₁ e₂ e₃ e₄ h
theorem partyClaims {inner : Revealed → Bytes → Except Why (Flagged × Bytes)} {serves : Parties → Prop} {reveal'}
    (hf : ∀ u r (b : Slice U8), IsRevealed u r → Fit φ a r.c.owner → x.flag u b ⦃ (Gives (Sends IsFlagged) · (inner r (bytes b.val))) ⦄)
    (hf' : ∀ r b z, inner r b = .ok z → a.flag φ r b = .ok z) (hs : ∀ s : U64, x.serves s = ok (decide (serves (setOf s.val))))
    (H : HeadClaims φ R x a reveal' inner serves) : PartyClaims φ R B x a inner serves where
  shows := by
    simp only [named.bound.Signer.id, party.Signer.group, group.Group.id, bind_tc_ok]
    exact ⟨(spec_ok _).2 h.group.gid, (spec_ok _).2 h.party.1, rfl⟩
  onOffer b fresh := by
    unfold named.bound.Signer.on_offer onOffer
    rw [bytes_length]
    dsimp only
    split <;> rename_i c
    · rw [need_neg (by scalar_tac)]; exact refuses rfl
    have lb : b.val.length = 32 := by scalar_tac
    rw [need_pos lb]
    refine spec_bind (slice_to b _ (by simp [lb])) fun s es => ?_
    simp only [named.bound.Signer.id, party.Signer.group, group.Group.id, bind_tc_ok]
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
    refine spec_bind (offer_spec hB h w fresh) fun o k => ?_
    rw [ew] at k
    simp only [named.bound.Signer.party, party.Signer.party, party.bound.Offered.impl.handle, bind_tc_ok, lift, OFFER_val]
    refine spec_bind (headed_slice _ _ w _ (by simp)) fun v ev => (spec_ok _).2 ⟨e₁ ▸ ⟨k, ew⟩, ?_⟩
    rwa [ew, h.party.1, to_slice_val, k.hd] at ev
  onCommit u o b fresh hu fit := by
    rw [e₁] at hu
    obtain ⟨hu, en⟩ := hu
    have aw : u.awaits ⦃ (Same · (head 1 0 o.2)) ⦄ := by
      unfold named.bound.Offered.awaits; rw [COMMIT_val, ← en]; simp only [lift, bind_tc_ok]; exact head_spec ..
    have l : (head 1 0 o.2).length = 19 := en ▸ head_length ..
    refine ⟨aw, ?_⟩
    unfold named.bound.Signer.on_commit onCommit taken
    simp only [party.bound.Offered.impl.owner, party.bound.Offered.impl.handle, party.Signer.group, group.Group.impl.row,
      named.bound.Signer.party, party.Signer.party, bind_tc_ok]
    have ⟨_, tn, n64, _⟩ := (tame h.group.row.listed).sizes
    have eT := h.group.row.sizes.2.1
    have sg : x.g.row.signers ⦃ (·.val = a.g.ρ.T) ⦄ := by unfold params.Row.signers; rw [← eT]; step*
    refine spec_bind sg fun n en' => spec_bind aw fun y ey => spec_bind (takes_spec h hu.owner b y ey) fun t ht => ?_
    split <;> rename_i k
    swap
    · rw [if_neg fun d => k (ht.2 ⟨d.1.1, d.2⟩)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    refine spec_bind (Pₘ := fun p : Usize => p.val = 27) (by rw [HEAD_val]; step*) fun p ep => spec_bind (set_of_spec b) fun s es =>
      spec_bind (stands_spec b p n s x.i _ ep.le en' (by omega) h.party.1 (by simp)) fun t' ht' => ?_
    replace ht' : t' = true ↔ Stands a (bytes b.val) 27 (setOf (num (bytes b.val) 19 8)) o.1.hd := by
      rw [ht', ep, to_slice_val, hu.hd]
      by_cases c : 27 ≤ b.val.length
      · rw [es c]
      · exact iff_of_false (fun k => c (by have := k.1; rw [bytes_length] at this; omega))
          fun k => c (by have := k.1; rw [bytes_length] at this; omega)
    split <;> rename_i k'
    swap
    · rw [if_neg fun d => k' (ht'.2 d.1.2)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    rw [if_pos ⟨⟨(ht.1 k).1, ht'.1 k'⟩, (ht.1 k).2⟩]
    refine spec_bind (rest_spec b l (ht.1 k).2) fun s es => spec_bind (commit_spec hX hB h hs _ _ s fresh hu fit) fun r k => ?_
    rw [es] at k
    obtain ⟨⟨y, m⟩, z, rfl, e, k1, k2⟩ | ⟨e, rfl, k'⟩ := k.cases
    swap
    · simp only [try_err, passed_on, bind_tc_ok, k']; exact refuses rfl
    simp only [try_ok, bind_tc_ok, lift, e, COMMIT_val]
    refine spec_bind (sent_spec _ _ _ m k2 (commit_short h.group.row.listed e)) fun v ev => (spec_ok _).2 ⟨e₂ ▸ ⟨k1, en⟩, ?_⟩
    rwa [en, h.party.1] at ev
  onReveal u c b ctx msg hu fit := by
    rw [e₂] at hu
    obtain ⟨hu, en⟩ := hu
    have aw : u.awaits ⦃ (Same · (head 2 0 c.2)) ⦄ := by
      unfold named.bound.Committed.awaits; rw [REVEAL_val, ← en]; simp only [lift, bind_tc_ok]; exact head_spec ..
    have l : (head 2 0 c.2).length = 19 := en ▸ head_length ..
    refine ⟨aw, (spec_ok _).2 hu.set.1, ?_⟩
    unfold named.bound.Signer.on_reveal onReveal taken
    simp only [party.bound.Listed.owner, party.bound.Listed.digest, named.bound.Committed.set, party.bound.Listed.impl.set,
      party.Signer.group, group.Group.impl.row, named.bound.Signer.party, party.Signer.party, bind_tc_ok, lift]
    have ⟨_, tn, n64, _⟩ := (tame h.group.row.listed).sizes
    have eT := h.group.row.sizes.2.1
    have sg : x.g.row.signers ⦃ (·.val = a.g.ρ.T) ⦄ := by unfold params.Row.signers; rw [← eT]; step*
    refine spec_bind sg fun n en' => spec_bind aw fun y ey => spec_bind (takes_spec h hu.c.owner b y ey) fun t ht => ?_
    split <;> rename_i k
    swap
    · rw [if_neg fun d => k (ht.2 ⟨d.1.1, d.2⟩)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    refine spec_bind (stands_spec b _ n _ x.i _ (by rw [HEAD_val]; decide) en' (by omega) h.party.1 (by simp)) fun t' ht' => ?_
    rw [HEAD_val, to_slice_val, hu.c.digest, hu.set.1] at ht'
    split <;> rename_i k'
    swap
    · rw [if_neg fun d => k' (ht'.2 d.1.2)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    rw [if_pos ⟨⟨(ht.1 k).1, ht'.1 k'⟩, (ht.1 k).2⟩]
    refine spec_bind (rest_spec b l (ht.1 k).2) fun s es => spec_bind (reveal_spec hX hB h _ _ s ctx msg hu fit) fun r k => ?_
    rw [es] at k
    obtain ⟨⟨y, m⟩, z, rfl, e, k1, k2⟩ | ⟨e, rfl, k'⟩ := k.cases
    swap
    · simp only [try_err, passed_on, bind_tc_ok, k']; exact refuses rfl
    simp only [try_ok, bind_tc_ok, lift, party.Revealed.impl.session, e, REVEAL_val]
    refine spec_bind (sent_spec _ _ _ m k2 ?_) fun v ev => (spec_ok _).2 ⟨e₃ ▸ k1, ?_⟩
    · iterate 4 obtain ⟨_, -, e⟩ := bind_ok e
      cases e
      have := List.length_erase_le (a := a.i) (l := members c.1.S)
      have := Sets.card_setOf_le u.inner.set.val
      rw [hu.set.1, ← members_length] at this
      rw [covered_length (by rw [← hu.c.seed]; simp)]; omega
    · rwa [k1.session, h.party.1] at ev
  onFlag u r b hu fit := by
    rw [e₃] at hu
    have aw : u.awaits ⦃ (Same · (head 3 0 r.ssid)) ⦄ := by
      unfold named.bound.Revealed.awaits
      simp only [party.Revealed.impl.session, bind_tc_ok, lift, FLAG_val]
      rw [← hu.session]; exact head_spec ..
    have l : (head 3 0 r.ssid).length = 67 := hu.session ▸ long_length ..
    refine ⟨aw, ?_⟩
    unfold named.bound.Signer.on_flag Signer.onFlag taken
    simp only [party.Revealed.owner, bind_tc_ok]
    refine spec_bind aw fun o eo => spec_bind (takes_spec h hu.c.owner b o eo) fun t ht => ?_
    split <;> rename_i k
    swap
    · rw [if_neg (mt ht.2 k)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    rw [if_pos (ht.1 k)]
    simp only [party.Revealed.impl.session, party.Revealed.impl.set, bind_tc_ok]
    have ew := hu.session
    refine spec_bind (later_spec b l (ht.1 k).2) fun s es =>
      spec_bind (flag_spec hB h _ _ s hu fit fun s => hf _ _ s hu fit) fun y k => ?_
    rw [es] at k
    obtain ⟨⟨y, m⟩, z, rfl, e, k1, k2⟩ | ⟨e, rfl, k'⟩ := k.cases
    swap
    · simp only [try_err, passed_on, bind_tc_ok, k']; exact refuses rfl
    have ⟨l2, eS⟩ := flag_sends h.group.row.listed (hf' _ _ _ (flag_inner e))
    simp only [try_ok, bind_tc_ok, lift, named.bound.Signer.party, party.Signer.party, e, FLAG_val]
    refine spec_bind (sent_spec _ _ _ m k2 l2) fun v ev => (spec_ok _).2 ⟨⟨e₄ ▸ k1, ew, hu.set.1.trans eS.symm⟩, ?_⟩
    rwa [ew, h.party.1] at ev
  onRespond u f b hu fit := (H.onRespond u f b hu fit).2
end Refine.RimeWider.Bound
