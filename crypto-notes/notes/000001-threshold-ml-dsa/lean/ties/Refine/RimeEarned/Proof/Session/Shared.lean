import Refine.RimeEarned.Proof.Session.Base
import Refine.RimeEarned.Proof.Process
import Refine.RimeEarned.Proof.Pack
import Refine.RimeEarned.Proof.Wire
import Refine.RimeEarned.Proof.Coordinator.Present
/-! # What the steps of both sides share -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : process.Process} {p : Process}
theorem take_sum_spec (h : IsRow x ρ) (b : Slice U8) (hb : b.length = ρ.lenA) (out : alloc.vec.Vec U16) (ho : out.val.length ≤ 2 ^ 30) :
    session.take_sum x b out ⦃ f o => f = (ρ.decA (bytes b.val)).isSome ∧ nats o.val = nats out.val ++ (ρ.decA (bytes b.val)).getD [] ∧
      o.val.length ≤ out.val.length + 2048 ⦄ := by
  unfold session.take_sum
  have big := @usize_big
  have := h.sizes.nP
  refine spec_bind (take_coarse_spec h b hb) fun r hr => ?_
  cases hd : ρ.decA (bytes b.val) with
  | none =>
    rw [hd] at hr
    match r, hr with
    | .Err e, _ => exact (spec_ok _).2 ⟨rfl, by simp, by simp⟩
  | some v =>
    rw [hd] at hr
    have lv := (of_decode hd).1.1
    match r, hr with
    | .Ok w, hr =>
      have hr : nats w.val = v := hr
      have lw : w.val.length = ρ.nP := by rw [← lv, ← hr, nats_length]
      refine spec_bind (extend_spec' core.clone.CloneU16 (fun _ => rfl) out w.deref (by rw [deref_val]; omega)) fun o eo => ?_
      exact (spec_ok _).2 ⟨rfl, by rw [eo, nats_append, deref_val, hr]; rfl, by rw [eo, List.length_append, deref_val, lw]; omega⟩
theorem take_sums_spec (h : IsRow x g.ρ) (b : Slice U8) (hb : b.length = g.ρ.K * g.ρ.lenA) :
    session.take_sums x b ⦃ r => Gives (nats ·.val = ·) r (must .malformed (g.sums (bytes b.val))) ⦄ := by
  unfold session.take_sums
  have hK := h.sizes.K
  have hA := h.sizes.len.1
  have hP := h.sizes.nP
  have hk := h.k
  have big := @usize_big
  have hb' : b.val.length = g.ρ.K * g.ρ.lenA := hb
  refine spec_bind (coarse_len_spec h) fun len hl => ?_
  refine spec_bind (row_places_spec h) fun i hi => ?_
  have : i.val * x.k.val ≤ 2048 * 129 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i1, h1⟩
  let D (j : ℕ) := g.ρ.decA (part (bytes b.val) (g.ρ.lenA * j) g.ρ.lenA)
  let I (k : ℕ) (y : alloc.vec.Vec U16 × Bool) : Prop := nats y.1.val = (List.range k).flatMap (fun j => (D j).getD []) ∧
    (y.2 = true ↔ ∀ j < k, (D j).isSome) ∧ y.1.val.length ≤ 2048 * k
  refine spec_bind (Pₘ := I g.ρ.K) ?_ ?_
  · unfold session.take_sums_loop
    refine index_loop _ I _ _ _ _ (by simp) ⟨by simp [nats], by simp, by simp⟩ ?_ ?_
    · rintro j it it' ⟨o, f⟩ hj e ⟨e1, e2, e3⟩
      dsimp only at e1 e2 e3
      have hj : j.val + 1 ≤ g.ρ.K := by omega
      have m1 : len.val * (j.val + 1) ≤ g.ρ.K * g.ρ.lenA := by rw [hl, mul_comm]; exact Nat.mul_le_mul_right _ hj
      have m2 : g.ρ.K * g.ρ.lenA ≤ 129 * 2432 := Nat.mul_le_mul hK.2 hA
      have m3 : len.val * (j.val + 1) = len.val * j.val + len.val := by ring
      simp only [session.take_sums_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨j1, hj1⟩
      have m4 : len.val * j1.val = len.val * (j.val + 1) := by rw [hj1]
      step as ⟨c, hc⟩
      step as ⟨s, es, ls⟩
      have es' : bytes s.val = part (bytes b.val) (g.ρ.lenA * j.val) g.ρ.lenA := by
        rw [es, List.slice, bytes_take, bytes_drop, show c.val - a.val = g.ρ.lenA by omega, ha, hl]; rfl
      refine spec_bind (take_sum_spec h s (by omega) o (by omega)) ?_
      rintro ⟨f1, o1⟩ ⟨r1, r2, r3⟩
      rw [es'] at r1 r2
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_⟩
      · show nats o1.val = _
        rw [r2, e1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      · show (f && f1) = true ↔ _
        rw [Bool.and_eq_true, e2, r1, Nat.forall_lt_succ_right]
      · show o1.val.length ≤ _
        omega
    · rintro it it' ⟨o, f⟩ e hI
      simp only [session.take_sums_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, hk ▸ hI⟩
  · rintro ⟨o, f⟩ ⟨e1, e2, -⟩
    dsimp only at e1 e2
    show (if f = true then _ else _) ⦃ _ ⦄
    unfold Group.sums every
    split
    · next c => rw [if_pos (e2.1 c)]; exact (spec_ok _).2 e1
    · next c => rw [if_neg fun d => c (e2.2 d)]; exact (spec_ok _).2 rfl
theorem message_hash_spec (C : Laws φ) (h : IsGroup gx g) (ctx msg : Slice U8) (hc : ctx.length < 256)
    (hm : 66 + ctx.length + msg.length ≤ Usize.max) :
    session.message_hash gx ctx msg ⦃ a => bytes a.val = g.mu φ (bytes ctx.val) (bytes msg.val) ⦄ := by
  have hc : ctx.val.length < 256 := hc
  have hm : 66 + ctx.val.length + msg.val.length ≤ Usize.max := hm
  unfold session.message_hash
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (join_spec _ _ (by simp; omega)) fun v ev => ?_
  refine spec_bind (join_spec _ _ (by simp [ev]; omega)) fun v1 ev1 => ?_
  refine spec_bind (join_spec _ _ (by simp [ev1, ev]; omega)) fun v2 ev2 => ?_
  refine spec_bind (C.shake256 _ _) fun r hr => (spec_ok _).2 ?_
  have lr : r.val.length = 64 := by rw [← Rust.bytes_length, hr]; simp
  have ec : le 1 ctx.val.length = [byte (UScalar.cast .U8 ctx.len)] := by
    rw [← le_one]; congr 1; simp; omega
  rw [Array.from_slice_val _ _ lr, hr, Group.mu, deref_val, ev2, deref_val, ev1, deref_val, ev, Rust.bytes_length, ec, ← h.names.2.2.2]
  simp [le]; rfl
theorem name_fits_spec (hy : IsProcess y p) {u n} (hu : IsName u n) {step : U8} {k : ℕ} (hk : step.val = k) (b : Slice U8) :
    session.Name.fits u y step b ⦃ (Gives IsSigner · (n.fits p k (bytes b.val))) ⦄ := by
  obtain ⟨-, h0, h1, h2, h3⟩ := hu
  have g3 := named_val
  subst hk
  unfold session.Name.fits Name.fits
  refine spec_bind (home_spec hy u.home u.gid u.account) fun r hr => ?_
  rw [h0, h1, h2] at hr
  cases ek : p.key n.gid with
  | none =>
    rw [ek] at hr
    rcases hr.cases with ⟨v, z, rfl, e, -⟩ | ⟨w, rfl, e⟩
    · cases e
    · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (Except.error.inj e).symm
  | some k =>
  rw [ek, must_some, ok_bind] at hr
  rw [must_some, ok_bind]
  by_cases c : n.seat = p.seat k ∧ n.account ∈ p.accounts
  swap
  · rw [need_neg c] at hr ⊢
    rcases hr.cases with ⟨v, z, rfl, e, -⟩ | ⟨w, rfl, e⟩
    · cases e
    · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (Except.error.inj e).symm
  rw [need_pos c] at hr ⊢
  rcases hr.cases with ⟨v, z, rfl, e, hv⟩ | ⟨w, rfl, e⟩
  swap
  · cases e
  obtain rfl : k.a = z := Except.ok.inj e
  simp only [branch_ok, bind_tc_ok, head_val, ok_bind]
  split
  · next h =>
    rw [need_neg (by simp only [bytes_length]; scalar_tac)]
    exact (spec_ok _).2 rfl
  next h =>
  have hl : 73 ≤ b.val.length := by scalar_tac
  have e := head_names_iff b.val (by omega) step u.cm.val
  rw [need_pos (by simpa using hl), ← h3, ok_bind]
  refine spec_bind (Basics.slice_index b 0#usize (by simpa using (by omega : 0 < b.val.length))) fun w hw => ?_
  split
  swap
  · next h => rw [need_neg fun k => h (hw.trans (e.1 k).1)]; exact (spec_ok _).2 rfl
  next h0 =>
  step as ⟨s, s1, s2⟩
  rw [slice_array_eq, bind_tc_ok, s1, g3]
  split
  · next h => rw [need_pos (e.2 ⟨hw.symm.trans h0, by simpa using h⟩)]; exact (spec_ok _).2 hv
  · next h => rw [need_neg fun k => h (by simpa using (e.1 k).2)]; exact (spec_ok _).2 rfl
/-- What a request that fits tells. -/
theorem of_fits (hy : IsProcess y p) {n : Name} (hf : Fit p n) {k b a} (h : n.fits p k b = .ok a) : a.g.ρ = n.ρ ∧ a.g.gid = n.gid ∧
    num n.seat 72 2 = a.i ∧ n.account ∈ p.accounts ∧ (∃ d, p.key n.gid = some ⟨a, d⟩) ∧ 73 ≤ b.length ∧ b.take 65 = le 1 k ++ n.cm := by
  unfold Name.fits at h
  cases ek : p.key n.gid with
  | none => rw [ek] at h; cases h
  | some z =>
  rw [ek, must_some, ok_bind] at h
  by_cases h1 : n.seat = p.seat z ∧ n.account ∈ p.accounts
  · by_cases h2 : 73 ≤ b.length
    · by_cases h3 : b.take 65 = le 1 k ++ n.cm
      · rw [need_pos h1, need_pos h2, need_pos h3] at h
        obtain rfl : z.a = a := Except.ok.inj h
        obtain ⟨k1, -, -, -, k2⟩ := hy.signer ek
        exact ⟨hf z ek h1.1, k1, h1.1 ▸ k2, h1.2, ⟨z.date, rfl⟩, h2, h3⟩
      · rw [need_pos h1, need_pos h2, need_neg h3] at h; cases h
    · rw [need_pos h1, need_neg h2] at h; cases h
  · rw [need_neg h1] at h; cases h
theorem relayed_spec {α β : Type} {P : α → β → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s) :
    session.relayed r ⦃ (Gives P · (s.mapError Why.relayed)) ⦄ := by
  rcases h.cases with ⟨v, z, rfl, rfl, h⟩ | ⟨e, rfl, rfl⟩
  · exact (spec_ok _).2 h
  cases e <;> exact (spec_ok _).2 rfl
theorem present_spec (v : Slice (alloc.vec.Vec U8)) : coordinator.present v ⦃ (Gives (fun _ _ => True) · (need ([] ∉ owned v.val) .nobody)) ⦄ :=
  spec_mono (Co.present_spec v) fun _ h => by rcases h.cases with ⟨_, _, rfl, e, -⟩ | ⟨_, rfl, e⟩ <;> rw [e] <;> trivial
end Refine.RimeEarned
