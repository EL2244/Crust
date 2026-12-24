import Refine.GraupelKeygen.Proof.LateUpload
import Refine.GraupelKeygen.Proof.LateAssemble
import Refine.GraupelKeygen.Proof.LateProject
import Refine.GraupelKeygen.Proof.LateCommit
import Refine.GraupelKeygen.Proof.LateStore
/-! # src/late.rs: one call -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}

omit X in theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
omit X in theorem takeSums_round {O} {s s' : Late} {fs n y} (h : s.takeSums O fs n y = .ok s') : s'.round = s.round := by
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; rfl
omit X in theorem assemble_round {O} {s s' : Late} {y} (h : s.assemble O U y = .ok s') : s'.round = s.round := by
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; exact (takeSums_round ha :)
omit X in theorem testLengths_round {O} {s s' : Late} {y} (h : s.testLengths O U y = .ok s') : s'.round = s.round := by
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; exact (takeSums_round ha :)

/-- What one call gives. -/
abbrev Called (U : Outside) : core.result.Result (Option late.Late × late.Step) Stop → Except Stop (Move × Option Late) → Prop :=
  Gives fun x z => MoveIs x.2 z.1 ∧ Option.Rel (LateIs U) x.1 z.2
omit X in theorem passed {r s' z} {k : _ → Result (core.result.Result (Option late.Late × late.Step) Stop)} (h : Stepped U (r, s') z)
    (yes : ∀ v, k (.Continue v) = ok (.Ok (some s', v))) (no : ∀ e, k (.Break (.Err e)) = ok (.Err e)) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= k) ⦃ x => Called U x z ⦄ := by
  rcases r with v | e <;> rcases z with a | ⟨m, o⟩
  · exact h.elim
  · obtain ⟨h1, st, e, h2⟩ := h
    rw [branch_ok, bind_tc_ok, yes]
    exact (spec_ok _).2 ⟨h1, by rw [show o = some st from e]; exact .some h2⟩
  · rw [branch_err, bind_tc_ok, no]; exact (spec_ok _).2 h
  · exact h.elim
/-- After the reply to round 24 or 26, coin share k leaves. -/
theorem coin_leaves (w : Wide) {r s' z} (n m : ℕ) (k : Usize) (hm : k.val = m) (hk : k.val < 4) (hn : n = 24 ∨ n = 26) (h : Took U (r, s') z)
    (same : ∀ st', z = .ok st' → st'.round = n) {f : _ → Result (core.result.Result (Option late.Late × late.Step) Stop)}
    (yes : f (.Continue ()) = do
      let i ← s'.round + 1#usize
      let r1 ← late.Late.coin_share { s' with round := i } k
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | .Continue val => do
        let (r2, self2) ← late.Late.send_values { s' with round := i } val (alloc.vec.Vec.new (alloc.vec.Vec U8))
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | .Continue val1 => ok (.Ok (some self2, val1))
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual _ (core.convert.FromSame Stop) residual
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual _ (core.convert.FromSame Stop) residual)
    (no : ∀ e, f (.Break (.Err e)) = ok (.Err e)) : (core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ x => Called U x
      (z >>= fun a => let s := { a with round := a.round + 1 }; pure (s.sendValues calls (s.coinShare m) [])) ⦄ := by
  have := usize_big
  subst hm
  rcases r with v | e <;> rcases z with a | st'
  · exact h.elim
  · obtain ⟨h1, ⟨y, ey, hy⟩, h2⟩ := h
    have e := same _ rfl
    dsimp only at h1 ey h2
    have b : s'.round.val ≤ 26 := by omega
    rw [branch_ok, bind_tc_ok, yes]
    step as ⟨i, hi⟩
    refine spec_bind (coin_share_spec (s := { s' with round := i }) (st := { st' with round := st'.round + 1 }) ey hy k hk) ?_
    rintro _ ⟨x, rfl, hx⟩
    rw [branch_ok, bind_tc_ok]
    refine spec_bind (send_values_spec w (h2 i (by omega)) x _ _ hx ⟨[], ?_⟩ (by simp [Late.coinShare]) (by dsimp only; omega)
      (.inl ⟨rfl, by dsimp only; omega⟩)) fun ⟨r2, s2⟩ h3 => passed h3 (fun _ => rfl) fun _ => residual_err _
    rw [show (Late.coinShare _ _).length = 12 by simp [Late.coinShare]]
    rcases hn with rfl | rfl <;> rw [show ({ st' with round := st'.round + 1 } : Late).round = _ + 1 from congrArg (· + 1) e] <;> rfl
  · rw [branch_err, bind_tc_ok, no]; exact (spec_ok _).2 h
  · exact h.elim

theorem rounds : Rounds := by
  intro U hU s st y h
  have := usize_big
  have w := hU.1
  obtain ⟨er, lo, hi⟩ := h.round
  have c24 : rounds.UPLOAD.val = 24 := by unfold rounds.UPLOAD; rfl
  have c26 : rounds.PROJECT.val = 26 := by unfold rounds.PROJECT; rfl
  unfold late.Late.impl.round Late.step
  by_cases e24 : st.round = 24
  · have : s.round = rounds.UPLOAD := UScalar.eq_of_val_eq (by omega)
    rw [if_pos this, if_pos this, if_pos e24]
    refine spec_bind (assemble_spec hU h e24 y) fun ⟨r, s'⟩ hr => ?_
    exact coin_leaves w 24 1 1#usize (by simp) (by simp) (.inl rfl) hr (fun _ e => (assemble_round e).trans e24) rfl fun _ => residual_err _
  have n24 : s.round ≠ rounds.UPLOAD := fun e => e24 (by rw [← er, e, c24])
  rw [if_neg n24, if_neg e24]
  by_cases e26 : st.round = 26
  · rw [if_pos (UScalar.eq_of_val_eq (by omega)), if_neg n24, if_pos e26]
    refine spec_bind (test_lengths_spec hU h e26 y) fun ⟨r, s'⟩ hr => ?_
    exact coin_leaves w 26 2 2#usize (by simp) (by simp) (.inr rfl) hr (fun _ e => (testLengths_round e).trans e26) rfl fun _ => residual_err _
  rw [if_neg fun e : s.round = rounds.PROJECT => e26 (by rw [← er, e, c26]), if_neg e26]
  obtain ⟨hc, hp, hN, ht⟩ := h.channel
  obtain ⟨ha, hf⟩ := h.waits e24 e26
  refine spec_bind (receive_spec w answers hc hp ha (fun e => (e ht).elim) y) fun ⟨r, c⟩ hr => ?_
  cases e : st.ch.receive calls st.waiting (bytes y.val) with
  | error a =>
    rw [e] at hr
    obtain rfl : r = .Err a := hr
    simp only [Std.uncurry_apply_pair, branch_err, bind_tc_ok, residual_engine]
    exact (spec_ok _).2 rfl
  | ok p =>
  obtain ⟨l, ch⟩ := p
  rw [e] at hr
  clear e
  obtain ⟨L, rfl, hL, hfl, ech, formed, hc'⟩ := hr
  have ech : ch = { st.ch with dg := ch.dg } := by rw [ech]; simp only [Chan.absorb, ht]
  have heard : Heard ch (ofAll st.round) L l := ⟨hL, by rw [ech]; exact formed, hfl.trans hf⟩
  have moved (n : Usize) (hn : n.val = st.round + 1) : Moved U { s with channel := c, round := n } st ch L l :=
    ⟨s, h, rfl, hn, hc', ech, heard⟩
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, engine, Except.mapError, ok_bind]
  step as ⟨i, hi'⟩
  have ei : i.val = st.round + 1 := by omega
  have cases : st.round = 23 ∨ st.round = 25 ∨ st.round = 27 ∨ st.round = 28 ∨ st.round = 29 ∨ st.round = 30 ∨ st.round = 31 := by omega
  rw [ei]
  rcases cases with e | e | e | e | e | e | e
  · simp only [e, Nat.reduceAdd]
    exact spec_bind (upload_spec hU (moved _ (by rw [e]; rfl)) e) fun ⟨_, _⟩ hs => passed hs (fun _ => rfl) fun _ => residual_err _
  · simp only [e, Nat.reduceAdd]
    exact spec_bind (project_spec hU (moved _ (by rw [e]; rfl)) e) fun ⟨_, _⟩ hs => passed hs (fun _ => rfl) fun _ => residual_err _
  · simp only [e, Nat.reduceAdd]
    exact spec_bind (sum_digits_spec hU (moved _ (by rw [e]; rfl)) e) fun ⟨_, _⟩ hs => passed hs (fun _ => rfl) fun _ => residual_err _
  · simp only [e, Nat.reduceAdd]
    exact spec_bind (list_spec hU (moved _ (by rw [e]; rfl)) e) fun ⟨_, _⟩ hs => passed hs (fun _ => rfl) fun _ => residual_err _
  · simp only [e, Nat.reduceAdd]
    exact spec_bind (commit_spec hU (moved _ (by rw [e]; rfl)) e) fun ⟨_, _⟩ hs => passed hs (fun _ => rfl) fun _ => residual_err _
  · simp only [e, Nat.reduceAdd]
    obtain ⟨dg, rfl⟩ : ∃ dg, ch = { st.ch with dg := dg } := ⟨_, ech⟩
    obtain ⟨h30, title, -⟩ := h.check
    have title := title (by omega)
    rw [e] at heard
    have nil : (Std.Array.empty moulin_mpc.wire.Field).val = [] := List.length_eq_zero_iff.1 (by simp)
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (check_open w (ch := { st.ch with dg := dg }) hc'.fine (h30 e) heard (more := [])
      ⟨by rw [to_slice_val, nil]; rfl, by simp, by simp, by rw [to_slice_val, nil]; simp⟩ (by simp) (by simp)) fun ⟨R, mc⟩ ⟨hm, hR⟩ => ?_
    refine spec_bind (send_spec' w (s := { s with channel := c, round := 31#usize, check := mc })
      (st := { st with ch := { st.ch with dg := dg }, round := 31, commits := some l })
      ⟨hc', hp, hN, h.held.2.2.1, rfl, fun c' r k1 k2 k3 => ?_⟩ hR (by simp only [Checking.open, title]; rfl))
      fun ⟨_, _⟩ hs => passed hs (fun _ => rfl) fun _ => residual_err _
    have own := h.own
    have coins := h.coins
    have forms := h.forms
    have opened := h.opened
    have shown := h.shown
    rw [e] at coins forms opened shown
    refine ⟨⟨k1, hp, hN, ht⟩, h.held, ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩, fun _ _ => ⟨k2, k3⟩, fun k => absurd k (by dsimp only; omega), ?_,
      up_keep h.uploads (show st.round < 26 ↔ 31 < 26 by omega), ⟨coins.1, coins.2.1, coins.2.2.1, by have := coins.2.2.2; dsimp only; omega⟩,
      ⟨forms.1, forms.2⟩, h.points, (if_neg (show ¬ 31 = 23 by omega)).mpr ((if_neg (by omega)).mp opened),
      ⟨fun k => absurd k (by dsimp only; omega), fun _ => h.table.2 (by omega)⟩, fun _ k => absurd k (by dsimp only; omega), (if_neg (show ¬ 31 < 27 by omega)).mpr ((if_neg (by omega)).mp shown), ⟨fun k => absurd k (by dsimp only; omega), fun k => absurd k (by dsimp only; omega)⟩,
      fun k => absurd k (by dsimp only; omega), fun _ => title, fun _ => ⟨Option.some_ne_none _, hm⟩⟩
    dsimp only
    generalize s.own = a at own
    generalize st.masks = b at own
    cases own with
    | none => exact .none
    | some k => exact .some ⟨k.1, fun _ => k.2 (by omega)⟩
  · simp only [e, Nat.reduceAdd]
    refine spec_bind (store_spec hU (moved i ei) e) fun r hs => ?_
    cases z : Late.store calls U { st with ch, round := 32 } l <;> rw [z] at hs <;> rcases r with v | a
    · exact hs.elim
    · simp only [branch_err, bind_tc_ok, residual_err]
      exact (spec_ok _).2 hs
    · simp only [branch_ok, bind_tc_ok]
      exact (spec_ok _).2 ⟨hs, .none⟩
    · exact hs.elim
end Refine.GraupelKeygen
