import Refine.RimeWider.Proof.Named.Tools
import Refine.RimeWider.Proof.Desk
import Refine.RimeWider.Proof.Ends.Sources
/-! # The coordinator's calls under heads -/
noncomputable section
namespace Refine.RimeWider.Heads
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open Desks (try_ok try_err passed_on ok_bind err_bind need_pos need_neg moves_err moves_ok gate zero_not_mem owned_length)
open Ends (bind_ok)

variable {φ : Fns} {g : Group} {d : Desk}
theorem Moves.cases {α β σ τ : Type} {P : α → β → Prop} {R : σ → τ → Prop} {d : τ} {s : Except Why (β × τ)} {r : Res α} {x : σ}
    (h : Moves P R d s r x) : (∃ a z, r = .Ok a ∧ s = .ok z ∧ P a z.1 ∧ R x z.2) ∨ ∃ e, r = .Err e ∧ s = .error (why e) ∧ R x d := by
  obtain ⟨a, z, e, k, p⟩ | ⟨e, k, k'⟩ := h.1.cases
  exacts [.inl ⟨a, z, e, k, p⟩, .inr ⟨e, k, k', h.2 e k⟩]

variable [rime_wider.Ext] (hX : Computes φ) {y : group.Group} (hg : IsGroup φ y g)
include hg
omit [rime_wider.Ext] in
theorem fills_spec (s : U64) (n : Usize) : coordinator.fills y s n ⦃ b => b = true ↔ g.ρ.Quorum (setOf s.val) ∧ n.val = g.ρ.T ⦄ := by
  have ⟨t3, tn, n64, _⟩ := (tame hg.row.listed).sizes
  have ⟨_, et, en, _⟩ := hg.row.sizes
  unfold coordinator.fills
  refine spec_bind (members_spec s) fun signers hsig => ?_
  generalize hS : setOf s.val = S at *
  have ls : signers.val.length = S.card := by rw [← nats_length, hsig, members_length]
  have lead : coordinator.leader signers.deref ⦃ i => 0 < S.card → i.val ∈ S ⦄ := by
    unfold coordinator.leader
    step as ⟨b, hb⟩
    split <;> rename_i c
    · exact (spec_ok _).2 fun k => absurd (hb ▸ c : signers.deref.length = 0) (by simp only [Slice.length, deref_val]; omega)
    · have pos : 0 < signers.val.length := Nat.pos_of_ne_zero fun k => c (hb ▸ (by simpa [Slice.length] using k))
      step as ⟨i, hi⟩
      rw [← mem_members, hi, ← hsig]
      simp only [deref_val]
      exact List.mem_map_of_mem (List.getElem_mem _)
  refine spec_bind lead fun i hi => spec_bind (quorum_spec _ _ s i (by omega)) fun b hb => ?_
  rw [hS, et, en] at hb
  split <;> rename_i c
  · have hq : g.ρ.Quorum S := ⟨(hb.1 c).1, (hb.1 c).2.1⟩
    rw [spec_ok, decide_eq_true_eq, and_iff_right hq, ← hq.1, ← ls]
    exact ⟨fun k => by scalar_tac, fun k => by scalar_tac⟩
  · exact (spec_ok _).2 ⟨nofun, fun k => absurd (hb.2 ⟨k.1.1, k.1.2, hi (by rw [k.1.1]; omega)⟩) c⟩
omit [rime_wider.Ext] in
/-- The tests of order, then of heads, before a step on the values. -/
theorem before {x : coordinator.Session} (hs : IsDesk x d) (st : U8) (w : Array U8 64#usize) (v : Values) :
    (∃ e, x.expects y st v.len = ok (.Err e) ∧ d.ready φ g st.val (owned v.val).length = .error (why e)) ∨
    x.expects y st v.len = ok (.Ok ()) ∧ d.ready φ g st.val (owned v.val).length = .ok () ∧ named.bodies st x.signers.deref w.to_slice v
      ⦃ (Gives (owned ·.val = ·) · (bodiesOf st.val d.S (bytes w.val) (owned v.val))) ⦄ := by
  rw [owned_length, show v.val.length = v.len.val by simp]
  unfold coordinator.Session.expects
  rcases gate hs hg st v.len with ⟨e, a, b, -, -, lv⟩ | ⟨e, a | ⟨a, b⟩⟩
  · refine .inr ⟨by simp only [a, b, try_ok, bind_tc_ok], e, bodies_spec _ _ _ _ (by rw [deref_val]; exact hs.set.2.1)
      (zero_not_mem hs.set.2.2) (by rw [members_length, ← lv]; simp)⟩
  · exact .inl ⟨.Refused, by simp only [a, try_err, passed_on, bind_tc_ok], e⟩
  · exact .inl ⟨.Refused, by simp only [a, b, try_ok, bind_tc_ok], e⟩

include hX
theorem frontClaims {R : Links} (e₀ : R.desk = IsDesk) : FrontClaims φ R y g where
  id := (spec_ok _).2 hg.gid
  ask nm := by
    have big := usize_big
    unfold named.Session.ask
    simp only [group.Group.id, bind_tc_ok, lift]
    refine spec_bind (front_spec _) fun s es => spec_bind (to_vec_spec s) fun o eo =>
      spec_mono (extend_spec _ _ (by simp [eo, es]; omega)) fun v ev => ?_
    rw [Same, ev, bytes_append, eo, es, bytes_take, hg.gid, to_slice_val]; rfl
  committed s nm v := by
    unfold named.Session.committed Front.committed
    refine spec_bind (members_spec s) fun signers hsig => spec_bind (fills_spec hg s _) fun b hb => ?_
    rw [owned_length]
    split <;> rename_i c
    swap
    · rw [need_neg fun k => c (hb.2 ⟨k.1, by simpa using k.2⟩), err_bind]; exact (spec_ok _).2 rfl
    have ⟨hq, lv⟩ := hb.1 c
    have lv : v.val.length = g.ρ.T := by simpa using lv
    rw [need_pos ⟨hq, lv⟩, ok_bind, COMMIT_val]
    simp only [lift, bind_tc_ok]
    refine spec_bind (bodies_spec _ _ nm v (by rw [deref_val]; exact hsig) (zero_not_mem hq) (by rw [members_length, lv, hq.1])) fun r k => ?_
    obtain ⟨o, z, rfl, e, k⟩ | ⟨e, rfl, k'⟩ := k.cases
    swap
    · erw [k']; simp only [try_err, passed_on, bind_tc_ok, err_bind]; exact (spec_ok _).2 rfl
    erw [e]
    simp only [try_ok, bind_tc_ok, ok_bind]
    refine spec_bind (Desks.committed_spec hg s o.deref) fun r k' => ?_
    rw [deref_val, k] at k'
    obtain ⟨o, z, rfl, e, k⟩ | ⟨e, rfl, k''⟩ := k'.cases
    · rw [e]
      simp only [try_ok, bind_tc_ok, ok_bind]
      exact (spec_ok _).2 (Desks.gives_ok (P := R.front) ⟨e₀ ▸ k, rfl, by simp [bytes]; rfl⟩)
    · rw [k'']; simp only [try_err, passed_on, bind_tc_ok, err_bind]; exact (spec_ok _).2 rfl
  steps x n hx fit := by
    obtain ⟨hs, en, es⟩ := hx
    rw [e₀] at hs
    have ⟨t3, tn, n64, _⟩ := (tame hs.gid.2).sizes
    have ⟨_, _, b10, b11, _, _, k210⟩ := (tame hs.gid.2).session
    have wr : 192 * n.d.ρ.bits * n.d.ρ.K ≤ 192 * 11 * 210 := Nat.mul_le_mul (by omega) k210
    have kept {x' : coordinator.Session} {d' : Desk} (k : IsDesk x' d') : R.front { x with inner := x' } { n with d := d' } :=
      ⟨e₀ ▸ k, en, es⟩
    refine ⟨fun ctx msg => ?_, fun v => ⟨?_, ?_, ?_⟩⟩
    · unfold named.Session.reveal Front.reveal
      refine spec_bind (Desks.reveal_spec hg hX hs ctx msg) ?_
      rintro ⟨r, x'⟩ k
      obtain ⟨o, z, rfl, e, k1, k2⟩ | ⟨e, rfl, k', k2⟩ := Moves.cases k
      swap
      · rw [k']; simp only [uncurry_apply_pair, try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err (kept k2)
      have lz : z.1.length < 2 ^ 31 := by
        obtain ⟨_, -, e⟩ := bind_ok e
        obtain ⟨_, -, e⟩ := bind_ok e
        cases e
        simp only [List.length_append, le_length, hs.digests.2, hs.sum.2]; omega
      simp only [uncurry_apply_pair, try_ok, bind_tc_ok, e, ok_bind, lift, REVEAL_val, coordinator.Session.session]
      refine spec_bind (hX.session _ _ _ _ _) fun a ea =>
        spec_bind (headed_spec _ _ _ o k1 lz) fun v ev => (spec_ok _).2 (moves_ok (en ▸ ev) ⟨e₀ ▸ k2, en, ?_⟩)
      rw [ea, deref_val, deref_val, k2.gid.1, k2.mu, k2.digests.1, k2.sum.1, ← k2.set.1, bitset_setOf (by scalar_tac)]
      rfl
    · unfold named.Session.revealed Front.revealed
      rw [REVEAL_val]
      rcases before hg hs 2#u8 x.session v with ⟨e, a, b⟩ | ⟨a, b, c⟩
      · erw [b]; simp only [a, try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err (kept hs)
      erw [b]
      simp only [a, try_ok, bind_tc_ok, ok_bind, lift, coordinator.Session.impl.signers]
      refine spec_bind c fun r k => ?_
      rw [es] at k
      obtain ⟨o, z, rfl, e, k⟩ | ⟨e, rfl, k'⟩ := k.cases
      swap
      · erw [k']; simp only [try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err (kept hs)
      erw [e]
      simp only [try_ok, bind_tc_ok, ok_bind]
      refine spec_bind (Desks.revealed_spec hg hX hs fit o.deref) ?_
      rintro ⟨r, x'⟩ k'
      rw [deref_val, k] at k'
      obtain ⟨o, z, rfl, e, k1, k2⟩ | ⟨e, rfl, k', k2⟩ := Moves.cases k'
      swap
      · rw [k']; simp only [uncurry_apply_pair, try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err (kept k2)
      have lz : z.1.length < 2 ^ 31 := by
        have l := k2.seeds.2
        iterate 3 obtain ⟨_, -, e⟩ := bind_ok e
        cases e
        have l : _ = 48 * n.d.ρ.T := l le_rfl
        exact l ▸ (by omega)
      simp only [uncurry_apply_pair, try_ok, bind_tc_ok, e, ok_bind, lift, FLAG_val]
      exact spec_bind (headed_spec _ _ _ o k1 lz) fun v ev => (spec_ok _).2 (moves_ok (es ▸ ev) (kept k2))
    · unfold named.Session.flagged Front.flagged
      rw [FLAG_val]
      rcases before hg hs 3#u8 x.session v with ⟨e, a, b⟩ | ⟨a, b, c⟩
      · erw [b]; simp only [a, try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err (kept hs)
      erw [b]
      simp only [a, try_ok, bind_tc_ok, ok_bind, lift, coordinator.Session.impl.signers]
      refine spec_bind c fun r k => ?_
      rw [es] at k
      obtain ⟨o, z, rfl, e, k⟩ | ⟨e, rfl, k'⟩ := k.cases
      swap
      · erw [k']; simp only [try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err (kept hs)
      erw [e]
      simp only [try_ok, bind_tc_ok, ok_bind]
      refine spec_bind (Desks.flagged_spec hX hg hs fit o.deref) ?_
      rintro ⟨r, x'⟩ k'
      rw [deref_val, k] at k'
      obtain ⟨o, ⟨m, d'⟩, rfl, e, k1, k2⟩ | ⟨e, rfl, k', k2⟩ := Moves.cases k'
      swap
      · rw [k']; simp only [uncurry_apply_pair, try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err (kept k2)
      have lz : ∀ b ∈ m, b.length < 2 ^ 31 := by
        iterate 2 obtain ⟨_, -, e⟩ := bind_ok e
        obtain ⟨e, -⟩ := Prod.mk.inj (Except.ok.inj e)
        intro b hb
        rw [← e] at hb
        split at hb
        · cases hb
        · cases hb
          rw [List.length_flatMap]
          simp only [le_length, List.map_const', List.sum_replicate, List.length_take, smul_eq_mul]
          omega
      simp only [uncurry_apply_pair, try_ok, bind_tc_ok, e, ok_bind, lift, RESPOND_val]
      cases k1 with
      | none => exact (spec_ok _).2 (moves_ok .none (kept k2))
      | some k1 => exact spec_bind (headed_spec _ _ _ _ k1 (lz _ rfl)) fun v ev => (spec_ok _).2 (moves_ok (.some (es ▸ ev)) (kept k2))
    · unfold named.Session.responded Front.responded
      rw [RESPOND_val]
      rcases before hg hs 4#u8 x.session v with ⟨e, a, b⟩ | ⟨a, b, c⟩
      · erw [b]; simp only [a, try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err (kept hs)
      erw [b]
      simp only [a, try_ok, bind_tc_ok, ok_bind, lift, coordinator.Session.impl.signers]
      refine spec_bind c fun r k => ?_
      rw [es] at k
      obtain ⟨o, z, rfl, e, k⟩ | ⟨e, rfl, k'⟩ := k.cases
      swap
      · erw [k']; simp only [try_err, passed_on, bind_tc_ok, err_bind, spec_ok]; exact moves_err (kept hs)
      erw [e]
      simp only [try_ok, bind_tc_ok, ok_bind]
      refine spec_bind (Desks.responded_spec hg hs o.deref) ?_
      rintro ⟨r, x'⟩ k'
      rw [deref_val, k] at k'
      obtain ⟨o, z, rfl, e, k1, k2⟩ | ⟨e, rfl, k', k2⟩ := Moves.cases k'
      · rw [e]; exact (spec_ok _).2 (moves_ok k1 (kept k2))
      · rw [k']; exact (spec_ok _).2 (moves_err (kept k2))
  shows x n hx := by
    have hs := hx.1
    rw [e₀] at hs
    exact ⟨(spec_ok _).2 hs.counts.1, (spec_ok _).2 hs.counts.2, (spec_ok _).2 (by rw [deref_val]; exact hs.set.2.1)⟩
end Refine.RimeWider.Heads
