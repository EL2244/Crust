import Refine.Stateless.Proof.Total.RunEarly
/-! # The rounds from the rounding on return -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open Refine.Nunatak (H IsTag RustTag vec_read vec_write zeros clone64)

theorem kind_of {s : link.Session} : (listing s).attempts = true ↔ s.kind = .Attempts := by
  unfold listing; cases s.kind <;> simp
theorem rest_static {r r' : party.Run} (h : Rest r r') : Static r r' ∧ r'.round = r.round ∧ r'.done = r.done := by
  rw [h]; exact ⟨by constructor <;> rfl, rfl, rfl⟩
theorem gives_ok {α β : Type} {a : α} {x : Except Abort β} {rel : α → β → Prop} (h : Gives (.Ok a) x rel) :
    ∃ b, x = .ok b ∧ rel a b := by
  cases x with
  | ok b => exact ⟨b, rfl, h⟩
  | error _ => exact h.elim

variable [nunatak_stateless.Ext] {O : Oracles} {T : Streams} {K : Keys} {e : Party} {k : keys.Keys} {w : ℕ}
  {g : Index → Vec 5 (ZMod 8)} {r : party.Run} (C : Ctx O T K e k) (S : Steps O K e k) (f : Firm O K e w g r)
  (d : r.done = false) (p : Std.Array Buf 3#usize) (v : Std.Array U8 64#usize)
include S f d
include C in
theorem round_unmask (hr : r.role ≠ .Dealer) (q : Quiet r) (b : r.round.val = r.exchanges.val + 3) (h : Geared w r .last)
    (t : Tagged O K e g r) : party.Run.evaluator_round r k p v ⦃ y r' => Next O K e w g r y r' ⦄ := by
  have := usize_big
  have sz := f.size
  unfold party.Run.evaluator_round
  step with other_ret f as ⟨x0, o, _, eo⟩
  have o3 : o.val < 3 := by rw [eo]; split <;> simp
  rw [role_eq, kind_eq, bind_tc_ok, bind_tc_ok]
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  step as ⟨i1, e1⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨i2, e2⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨i3, e3⟩
  rw [if_pos (by scalar_tac)]
  refine spec_bind (at_ret p o o3) fun u _ => ?_
  step with unmask_ret C f hr h as ⟨y, r1, er, h1⟩
  subst er
  refine tried (fun x ex => ?_) fun b _ => by simp [passes, Next]
  obtain ⟨lx, bx⟩ := h1 x ex
  have wd := f.words
  have l64 := f.items.1
  dsimp only
  split <;> rename_i ck
  · have ha := kind_of.2 (of_decide_eq_true ck)
    rw [if_pos ha] at wd
    simp only [ha, if_true] at bx
    obtain ⟨dealt, hd⟩ := t ha
    obtain ⟨w1, hw⟩ := values_of (m := 16) (c := 6 * 256) _ f.valid.listed_nodup x.val (by omega) bx
    step with S.prepare _ g w1 dealt r1 x.deref [] ha (f.begun hr w1 dealt) hd (q.1 ▸ .nil) (by rw [deref_val]; exact hw)
      as ⟨r2, er, y2⟩
    have st : Static r1 r2 := by rw [er]; constructor <;> rfl
    have P : Phase O K e w g (r1.round.val + 1) r2 := .ready w1 dealt (by rw [er]; exact d)
      (.inl (by rw [st.exchanges]; omega)) (by rw [er]; exact q.2) (by rw [setOf, st.session]; exact y2)
    split
    · exact (spec_ok _).2 (next_of st (by rw [er]) P small_new)
    step with S.six _ g w1 dealt r2 [] [] f.fits y2 as ⟨m, em⟩
    have : m.val.length ≤ 4443 * (listing r1.session).listed.length := length_of em ▸ step6_length _
    refine put_out _ small_new _ (by simp) m (by omega) fun b s => ?_
    step as ⟨due1⟩
    exact next_of st (by rw [er]) P s
  · have ha : (listing r1.session).attempts = false := by simpa [← kind_of] using ck
    simp only [ha, Bool.false_eq_true, if_false] at wd bx
    obtain ⟨γ, hw⟩ := values_of (m := 8) (c := 5 * 256) _ f.valid.listed_nodup x.val (by omega) bx
    step with S.roundings _ _ r1 x.deref γ (f.begun hr 0 0) ha q.1 (by rw [deref_val]; exact hw) as ⟨r2, er, y2⟩
    refine next_of (by rw [er]; constructor <;> rfl) (by rw [er]) (.ended _ rfl (.inr ?_) ?_ y2 (by simp; omega) ?_) small_new
    all_goals rw [er]
    exacts [by dsimp only; omega, by dsimp only; omega, by simp [q.2]]
theorem round_ready {w1 dealt} (b : r.round.val = r.exchanges.val + 4 ∨ r.role = .Second ∧ r.round.val = r.exchanges.val + 5)
    (s : r.signature = none) (y : Ready (listing r.session) (setOf O K e g r w1 dealt) [] [] r) :
    party.Run.evaluator_round r k p v ⦃ y r' => Next O K e w g r y r' ⦄ := by
  have ck := kind_of.1 y.begun.1
  have l64 := f.items.1
  rcases b with b | ⟨role, b⟩
  · have role := y.begun.2.1.role
    have := usize_big
    have sz := f.size
    unfold party.Run.evaluator_round
    step with other_ret f as ⟨x0, o, _, eo⟩
    have o3 : o.val < 3 := by rw [eo]; split <;> simp
    rw [role_eq, kind_eq, bind_tc_ok, bind_tc_ok]
    rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
    step as ⟨i1, e1⟩
    rw [if_neg (by scalar_tac)]
    step as ⟨i2, e2⟩
    rw [if_neg (by scalar_tac)]
    step as ⟨i3, e3⟩
    rw [if_neg (by scalar_tac)]
    rw [if_pos (by simpa using ck)]
    step as ⟨i4, e4⟩
    rw [if_pos (by scalar_tac)]
    split <;> rename_i c
    · refine spec_bind (at_ret p 2#usize (by simp)) fun u _ => ?_
      step with S.seven _ g w1 dealt r u.deref f.fits y as ⟨z, r1, R1, s1, h1⟩
      refine tried (fun m em => ?_) fun b _ => by simp [passes, Next]
      obtain ⟨st, rd, dn⟩ := rest_static R1
      obtain ⟨x, ex, bm, y1⟩ := gives_ok (em ▸ h1)
      have : m.val.length ≤ 8151 * (listing r.session).listed.length := length_of bm ▸ step7_bytes ex
      refine put_out _ small_new _ (by simp) m (by omega) fun b s' => ?_
      step as ⟨due1⟩
      exact next_of st rd (.opened w1 dealt _ x (dn.trans d) (st.role.trans (of_decide_eq_true c))
        (.inl (by rw [st.exchanges]; omega)) (s1.trans s) (by rw [setOf, st.session]; exact ex)
        (by rw [setOf, st.session]; exact y1)) s'
    · exact (spec_ok _).2 (next_of (.refl _) rfl (.ready w1 dealt d
        (.inr ⟨(role.resolve_left fun h => c (by simp [h.1])).1, by omega⟩) s y) small_new)
  have := usize_big
  have sz := f.size
  unfold party.Run.evaluator_round
  step with other_ret f as ⟨x0, o, _, eo⟩
  have o3 : o.val < 3 := by rw [eo]; split <;> simp
  rw [role_eq, kind_eq, bind_tc_ok, bind_tc_ok]
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  step as ⟨i1, e1⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨i2, e2⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨i3, e3⟩
  rw [if_neg (by scalar_tac)]
  rw [if_pos (by simpa using ck)]
  step as ⟨i4, e4⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨i5, e5⟩
  rw [if_pos (by scalar_tac)]
  rw [if_neg (by simp [role])]
  refine spec_bind (at_ret p 1#usize (by simp)) fun u _ => ?_
  step with S.eight _ g w1 dealt r u.deref f.fits y as ⟨z, r1, R1, s1, h1⟩
  refine tried (fun m em => ?_) fun b _ => by simp [passes, Next]
  obtain ⟨st, rd, dn⟩ := rest_static R1
  obtain ⟨x, ex, bm, y1⟩ := gives_ok (em ▸ h1)
  have : m.val.length ≤ 5472 * (listing r.session).listed.length := length_of bm ▸ step8_bytes ex
  have : x.2.length ≤ (4 * (listing r.session).listed.length + 1) * (listing r.session).listed.length :=
    Setting.step8_length _ ex
  have : (4 * (listing r.session).listed.length + 1) * (listing r.session).listed.length ≤ 257 * 64 :=
    Nat.mul_le_mul (by omega) l64
  refine put_out _ small_new _ (by simp) m (by omega) fun b s' => ?_
  step as ⟨due1⟩
  have ex' := st.exchanges
  exact next_of ⟨st.1, st.2, st.3, st.4, st.5, st.6, st.7, st.8, st.9⟩ rd (.ended x.2 rfl (.inr (by dsimp only; rw [ex']; omega))
    (by dsimp only; rw [ex']; omega) y1.report (by omega) (by simp [s1, s])) s'
theorem round_opened {w1 dealt x z} (role : r.role = .First)
    (b : r.round.val = r.exchanges.val + 5 ∨ r.round.val = r.exchanges.val + 6) (s : r.signature = none)
    (ez : (setOf O K e g r w1 dealt).step7 x = .ok z) (y : Ready (listing r.session) (setOf O K e g r w1 dealt) z.2.2 z.2.1 r) :
    party.Run.evaluator_round r k p v ⦃ y r' => Next O K e w g r y r' ⦄ := by
  have ck := kind_of.1 y.begun.1
  have l64 := f.items.1
  rcases b with b | b
  ·
    have := usize_big
    have sz := f.size
    unfold party.Run.evaluator_round
    step with other_ret f as ⟨x0, o, _, eo⟩
    have o3 : o.val < 3 := by rw [eo]; split <;> simp
    rw [role_eq, kind_eq, bind_tc_ok, bind_tc_ok]
    rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
    step as ⟨i1, e1⟩
    rw [if_neg (by scalar_tac)]
    step as ⟨i2, e2⟩
    rw [if_neg (by scalar_tac)]
    step as ⟨i3, e3⟩
    rw [if_neg (by scalar_tac)]
    rw [if_pos (by simpa using ck)]
    step as ⟨i4, e4⟩
    rw [if_neg (by scalar_tac)]
    step as ⟨i5, e5⟩
    rw [if_pos (by scalar_tac)]
    rw [if_pos (by simp [role])]
    exact (spec_ok _).2 (next_of (.refl _) rfl (.opened w1 dealt x z d role (.inr (by omega)) s ez y) small_new)
  have := usize_big
  have sz := f.size
  unfold party.Run.evaluator_round
  step with other_ret f as ⟨x0, o, _, eo⟩
  have o3 : o.val < 3 := by rw [eo]; split <;> simp
  rw [role_eq, kind_eq, bind_tc_ok, bind_tc_ok]
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  step as ⟨i1, e1⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨i2, e2⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨i3, e3⟩
  rw [if_neg (by scalar_tac)]
  rw [if_pos (by simpa using ck)]
  step as ⟨i4, e4⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨i5, e5⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨i6, e6⟩
  rw [if_pos (by scalar_tac)]
  rw [if_pos (by simp [role])]
  refine spec_bind (at_ret p 2#usize (by simp)) fun u _ => ?_
  step with S.nine _ g w1 dealt r x z u.deref f.fits ez y s as ⟨a, r1, R1, h1⟩
  refine tried (fun m em => ?_) fun b _ => by simp [passes, Next]
  obtain ⟨st, rd, dn⟩ := rest_static R1
  obtain ⟨t, et, y1, σ⟩ := gives_ok (em ▸ h1)
  have : z.2.1.length ≤ 2 * (listing r.session).listed.length := Setting.step7_length _ ez
  have : t.1.length ≤ (listing r.session).listed.length := Setting.step9_length _ et
  have ex' := st.exchanges
  refine (spec_ok _).2 (next_of ⟨st.1, st.2, st.3, st.4, st.5, st.6, st.7, st.8, st.9⟩ rd (.ended _ rfl
    (.inr (by dsimp only; rw [ex']; omega)) (by dsimp only; rw [ex']; omega) y1.report (by simp; omega) fun τ hτ => ?_) small_new)
  have := step9_bytes et (bytes τ.val) (by rw [← σ, show r1.signature = some τ from hτ]; rfl)
  rw [bytes_length] at this
  omega
include C in
/-- **A round returns**, and leaves the next phase if it answers. -/
theorem round_ret (h : Phase O K e w g r.round.val r) : (if r.role = .Dealer then party.Run.dealer_round r k p
    else party.Run.evaluator_round r k p v) ⦃ y r' => Next O K e w g r y r' ⦄ := by
  have sz := f.size
  cases h with
  | dealer _ a b q x => rw [if_pos a]; exact dealer_round_ret C f d a b q x p
  | early _ a b q c x t =>
    rw [if_neg a]
    unfold evalAt at x
    split at x
    · exact round_zero C f d a q c p v ‹_› x
    split at x
    · exact round_exchange C f d a q c p v (by omega) ‹_› x
    split at x
    · exact round_hear C f d a q p v ‹_› x
    by_cases e2 : r.round.val = r.exchanges.val + 2
    · exact round_verdicts C f d a q c p v e2 x (t (by omega))
    · exact round_unmask C S f d p v a q (by omega) x (t (by omega))
  | ready w1 dealt _ b s y =>
    rw [if_neg (by rcases y.begun.2.1.role with h | h <;> simp [h.1])]
    exact round_ready S f d p v b s y
  | opened w1 dealt x z _ a b s ez y => rw [if_neg (by simp [a])]; exact round_opened S f d p v a b s ez y
  | ended _ c => simp [d] at c

end Refine.Stateless.Total
