import Refine.Freshet.Statement.Prepare.Opened
import Refine.Freshet.Proof.Carry.Beside
import Refine.Freshet.Witness.Whole.Figures
import Freshet.Dealing.Witness.Opened
/-! # The bound for opened sessions

At a request in a session, the reduction to the model sends requests in this session alone, and none at Hello or Join. -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Refine.Freshet.Whole
open Common Spec Prepare Classical Finset _root_.Freshet
open _root_.Freshet.Dealing (Point)
open _root_.Freshet.Dealing.Count
variable [Lock] {Y : Setting}
namespace Opened
/-- The session of a request to the model's game. -/
def below : Dealing.Move Y.G ⊕ Party Y × Bytes → Option (Fin Y.U) := Sum.elim Dealing.Move.session fun _ => none
variable {B : Finset (Fin Y.U)} {g : Group} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {t : Kept Y}
theorem move_s {y : Dealing.Move Y.G} (h : y.session = none) : (move y).Calls (stray below B) 0 := Prog.Calls.call_zero (by simp [stray, below, h]) 0
theorem sign_s (i : Party Y) (b) : (askSign i b).Calls (stray below B) 0 := Prog.Calls.call_zero (stray_none rfl) 0
theorem fetch_s (T : Y.Table) (zs : List (Point Y.G)) : (fetch T zs).Calls (stray below B) 0 := by
  unfold fetch
  induction zs generalizing T with
  | nil => trivial
  | cons z zs ih => rw [List.foldlM_cons]; exact calls0_bind (move_s rfl).map ih
theorem signed_s (r : Told) : (signed (askSign l) r).Calls (stray below B) 0 := by
  unfold signed
  split
  · exact (sign_s ..).map
  · trivial
section
variable (hB : κ ∈ B)
include hB
theorem ask_s (l x) : (ask κ l x).Calls (stray below B) 0 := Prog.Calls.call_zero (by simp [stray, below, Dealing.Move.session, hB]) 0
theorem deals_s (x req) : (deals g κ l R t x req).Calls (stray below B) 0 := by
  unfold Whole.deals
  repeat' first
    | exact Prog.Calls.pure _ _ | exact ask_s hB .. | exact fetch_s .. | exact move_s rfl
    | apply calls0_map | apply calls0_each | apply calls0_ite | apply calls0_bind | intro _ | split | dsimp only
theorem takes_s (x c i front pc) : (takes g κ l R t x c i front pc).Calls (stray below B) 0 := by
  unfold Whole.takes
  repeat' first
    | exact Prog.Calls.pure _ _ | exact ask_s hB .. | exact fetch_s .. | exact move_s rfl
    | apply calls0_map | apply calls0_each | apply calls0_ite | apply calls0_bind | intro _ | split | dsimp only
theorem shows_s (x c tags) : (shows g κ l R t x c tags).Calls (stray below B) 0 := by
  unfold Whole.shows
  repeat' first
    | exact Prog.Calls.pure _ _ | exact ask_s hB .. | exact fetch_s .. | exact move_s rfl
    | apply calls0_map | apply calls0_each | apply calls0_ite | apply calls0_bind | intro _ | split | dsimp only
theorem vouches_s (x c req columns) : (vouches g κ l R t x c req columns).Calls (stray below B) 0 := by
  unfold Whole.vouches
  repeat' first
    | exact Prog.Calls.pure _ _ | exact ask_s hB .. | exact fetch_s .. | exact move_s rfl | apply Prog.Calls.map
    | apply calls0_map | apply calls0_each | apply calls0_ite | apply calls0_bind | intro _ | split | dsimp only
theorem notarizes_s (τ h M) : (notarizes g κ l t τ h M).Calls (stray below B) 0 := by
  unfold Whole.notarizes
  repeat' first
    | exact Prog.Calls.pure _ _ | exact ask_s hB .. | exact fetch_s .. | exact move_s rfl | exact Count.Weighs.cast (Count.Weighs.viewAt fun _ => (ask_s hB ..).map)
    | apply calls0_map | apply calls0_each | apply calls0_ite | apply calls0_bind | intro _ | split | dsimp only
theorem finalizes_s (τ h M b) : (finalizes g κ l t τ h M b).Calls (stray below B) 0 := by
  unfold Whole.finalizes
  repeat' first
    | exact Prog.Calls.pure _ _ | exact ask_s hB .. | exact fetch_s .. | exact move_s rfl | exact Count.Weighs.cast (Count.Weighs.viewAt fun _ => (ask_s hB ..).map)
    | apply calls0_map | apply calls0_each | apply calls0_ite | apply calls0_bind | intro _ | split | dsimp only
theorem serves_s (x c) : (serves g κ l R t x c).Calls (stray below B) 0 := by
  unfold Whole.serves
  dsimp only
  split
  · cases forgedJoin ..; exacts [deals_s hB .., trivial]
  · exact takes_s hB ..
  · refine .map ?_
    cases chosen _; exacts [trivial, ask_s hB ..]
  · exact shows_s hB ..
  · trivial
  · refine .map ?_
    cases Option.bind _ _; exacts [trivial, ask_s hB ..]
  · exact calls0_bind (ask_s hB ..) fun _ => calls0_bind (ask_s hB ..) fun _ => trivial
  · exact vouches_s hB ..
  · exact notarizes_s hB ..
  · exact finalizes_s hB ..
  · trivial
  · trivial
end
theorem relay_s (a pub) (y : Move Y) (t : Kept Y) : (relay a pub y t).Calls (stray below y.session.toFinset) 0 := by
  cases y with
  | point z => exact calls0_ite (move_s rfl).map trivial
  | parcel κ i l pc =>
    rw [relay]; split
    · exact calls0_ite (calls0_bind (fetch_s ..) fun _ => calls0_bind (fetch_s ..) fun _ => trivial) trivial
    · trivial
  | enrol keys => trivial
  | sign i b => exact calls0_ite (sign_s ..).map trivial
  | guess x => trivial
  | ask κ l c =>
    rw [relay]; split
    · refine calls0_ite trivial (.sample_bind fun R => calls0_bind ?_ fun r => calls0_ite trivial (signed_s _).map)
      cases c
      case hello => trivial
      case join h lives => generalize Hall.enter .. = x; cases x <;> trivial
      all_goals exact serves_s (by simp [Move.session]) ..
    · trivial
/-- **The reduction to the model opens the sessions that the adversary opens.** -/
theorem toModel_names (E) {A : Adversary Y} {m : ℕ} (h : ∀ i, NamesAtMost Move.session m (A i) ∅) (i) :
    NamesAtMost Dealing.Move.session m (toModel E A i) ∅ := by
  refine .after (calls0_each fun _ => .sample _ _) fun k => .map _ (@NamesAtMost.via_same _ _ _ _ _ _ _ below _ _ _ (fun x => ?_) _ ?_)
  · rcases x with y | ⟨j, b⟩
    · exact Prog.Calls.call_zero (by simp [stray, below]) 0
    · exact .sample _ _
  · obtain ⟨tail, e, ht⟩ := Last.finish_eq i.1 (fun j => (k j).1) E A
    rw [e]
    refine .andThen (fun r => ?_) _ (Nat.zero_le _) (.serve_same (relay_s _ _) (h _) _)
    rcases ht r with ⟨F, t', e, -⟩ | ⟨j, pk, τ, who, M, s, σ, t', -, -, e⟩ <;> rw [e]
    · trivial
    · exact calls0_bind (move_s rfl) fun _ => trivial
end Opened

omit [Lock] in
theorem secureOpened : SecureOpened := by
  intro _ Y E A m q n u ok hc hm W eS μ e δ hfit he near hδ
  obtain ⟨v, win, zero, calls, -⟩ := carried Y E A q n u ok hc
  have b := Dealing.unforgeableOpened Y.G 0 v ⟨trivial, fun _ _ => trivial⟩ W eS μ e δ hfit he near hδ (toModel E A) m _ _
    (Opened.toModel_names E hm) (fun i => (calls i).1) fun i => (calls i).2
  rw [Dealing.boundOpened, zero, zero_add] at b
  refine win.trans ?_
  rw [add_comm]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))

open _root_.Freshet.Dealing.Witness.Figures Sound in
/-- All terms that are paid once, with up to 2^156 names. -/
theorem once_names (ok : Y.Ok) {q n u : ℕ} (hq : q + u ≤ 2 ^ 127) (hn : n ≤ 2 ^ 64) (U1 : 1 ≤ Y.U) (hU : Y.U ≤ 2 ^ 156) :
    let qh := hashes Y q n; let qm := moves Y n
    Y.G.coreCalls 0 qh qm ≤ 2 ^ 129 ∧ (((qh + qm * (Y.G.perMove + 4) : ℕ) : ℝ) + 1) ^ 2 / 2 ^ 512 + guessed Y n u +
      Dealing.lossDeal Y.G (qh + qm * Y.G.perMove) + Views.lockLoss Y.G.views (qh + (2 * Y.s.n + 2 * Y.K + 10) * qm) ≤
        1.1 * (q + u + 2 ^ 44 * (n + 1)) / 2 ^ 205 := by
  have κ₀ : Fin Y.U := ⟨0, U1⟩
  obtain ⟨hK, hs, -⟩ := sizes ok κ₀
  have hL : Y.row.L ≤ 1024 := hs.trans (by unfold Setting.span; split_ifs <;> omega)
  have n128 := ok.size.2
  have hΛ := lots_le ok κ₀ hL
  have hD : Y.K * (Y.s.f + 1) ≤ 16 * 43 := Nat.mul_le_mul hK (by unfold Setting.f; omega)
  have hV : Y.K * Y.row.L ≤ 16 * 1024 := Nat.mul_le_mul hK hL
  have hp : Y.G.perMove ≤ 2 ^ 36 := by
    show (Y.s.n + 8) * (Y.lots + 8) * (Y.K * Y.row.L + Y.K * (Y.s.f + 1) + 8) ≤ _
    calc _ ≤ (128 + 8) * (25600 + 8) * (16 * 1024 + 16 * 43 + 8) := by gcongr
      _ ≤ _ := by norm_num
  have hh : hashes Y q n ≤ 2 * q + 822 * n := Nat.add_le_add_left (Nat.mul_le_mul_right n (by omega)) _
  have hm : moves Y n ≤ 162 * n + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right n (by omega)) _
  dsimp only
  generalize hashes Y q n = qh at *
  generalize moves Y n = qm at *
  have m1 : qm * Y.G.perMove ≤ (162 * n + 1) * 2 ^ 36 := Nat.mul_le_mul hm hp
  have m2 : qm * (Y.G.perMove + 4) ≤ (162 * n + 1) * (2 ^ 36 + 4) := Nat.mul_le_mul hm (by omega)
  have m3 : (2 * Y.s.n + 2 * Y.K + 10) * qm ≤ 298 * (162 * n + 1) := Nat.mul_le_mul (by omega) hm
  have core : Y.G.coreCalls 0 qh qm ≤ 2 ^ 129 := by unfold Dealing.Setting.coreCalls; omega
  have field : (Fintype.card Y.G.views.F : ℝ) = Common.q ^ 9 := by exact_mod_cast (fieldExists.2 : Fintype.card F = Common.q ^ 9)
  have lock := lock_fig field (Q := qh + (2 * Y.s.n + 2 * Y.K + 10) * qm) (by omega)
  have deal := deal_names (G := Y.G) (Q := qh + qm * Y.G.perMove) n128 rfl hU (show Y.lots + 1 ≤ _ by omega) (by omega)
  have cast {a : ℕ} {c : ℕ} (h : a ≤ c * (q + u + 2 ^ 44 * (n + 1))) : (a : ℝ) ≤ c * (q + u + 2 ^ 44 * (n + 1)) := by
    exact_mod_cast h
  have x1 := cast (a := qh + (2 * Y.s.n + 2 * Y.K + 10) * qm) (c := 2) (by omega)
  have x2 := cast (a := qh + qm * Y.G.perMove) (c := 2) (by omega)
  have x3 := cast (a := qh + qm * (Y.G.perMove + 4) + 1) (c := 2) (by omega)
  have x4 : ((qh + qm * (Y.G.perMove + 4) + 1 : ℕ) : ℝ) ≤ 2 ^ 129 := by exact_mod_cast (by omega : qh + qm * (Y.G.perMove + 4) + 1 ≤ 2 ^ 129)
  have g1 : n * Y.s.n * Y.lots ≤ n * 128 * 25600 := by gcongr
  have g2 : Y.U * Y.s.n ≤ 2 ^ 156 * 128 := by gcongr
  have x5 := cast (a := (u + n * Y.s.n * Y.lots) * Y.lots) (c := 2 ^ 21) ((Nat.mul_le_mul (Nat.add_le_add_left g1 u) hΛ).trans (by omega))
  have x6 := cast (a := u * (Y.U * Y.s.n + n)) (c := 2 ^ 164) ((Nat.mul_le_mul_left u (show _ ≤ 2 ^ 164 by omega)).trans (by omega))
  have x0 : (0 : ℝ) ≤ q + u + 2 ^ 44 * (n + 1) := by positivity
  generalize (q : ℝ) + u + 2 ^ 44 * (n + 1) = x at *
  rw [Nat.cast_succ] at x3 x4
  have marks : (((qh + qm * (Y.G.perMove + 4) : ℕ) : ℝ) + 1) ^ 2 / 2 ^ 512 ≤ x * (1 / 2 ^ 382) :=
    calc _ ≤ ((2 : ℕ) * x) * 2 ^ 129 / 2 ^ 512 := by rw [sq]; gcongr
      _ = _ := by push_cast; ring
  have found : guessed Y n u ≤ x * (1 / 2 ^ 234) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at x5
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul] at x6
    calc _ ≤ (2 ^ 21 : ℕ) * x / 2 ^ 256 + (2 ^ 164 : ℕ) * x / 2 ^ 512 := by unfold guessed; gcongr
      _ = x * (2 ^ 21 / 2 ^ 256 + 2 ^ 164 / 2 ^ 512) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) x0
  have dealt : Dealing.lossDeal Y.G (qh + qm * Y.G.perMove) ≤ x * (1 / 2 ^ 209) :=
    calc _ ≤ ((2 : ℕ) * x) / 2 ^ 210 := deal.trans (by gcongr)
      _ = _ := by push_cast; ring
  have locks : Views.lockLoss Y.G.views (qh + (2 * Y.s.n + 2 * Y.K + 10) * qm) ≤ x * (4.002 / 8380417 ^ 9) := by
    refine lock.trans ?_
    rw [q_real]
    calc _ ≤ 2.001 * ((2 : ℕ) * x) / 8380417 ^ 9 := by gcongr
      _ = _ := by push_cast; ring
  have room : x * (1 / 2 ^ 382) + x * (1 / 2 ^ 234) + x * (1 / 2 ^ 209) + x * (4.002 / 8380417 ^ 9) ≤ 1.1 * x / 2 ^ 205 :=
    calc _ = x * (1 / 2 ^ 382 + 1 / 2 ^ 234 + 1 / 2 ^ 209 + 4.002 / 8380417 ^ 9) := by ring
      _ ≤ x * (1.1 / 2 ^ 205) := mul_le_mul_of_nonneg_left (by norm_num) x0
      _ = _ := by ring
  exact ⟨core, by linarith⟩
omit [Lock] in
theorem secureOpenedAtRows : SecureOpenedAtRows := by
  intro _ Y E A m q n u ok hc hm hq hn U1 hU w mem hw εM εS B hM0 hB
  obtain ⟨hL, fit, -, hb, f1, f2⟩ := Sound.at_row ok U1 mem hw
  obtain ⟨core, once⟩ := once_names ok hq hn U1 hU
  refine (secureOpened Y E A m q n u ok hc hm w.widths _ _ _ _ fit Rows.rowsRawNear_core.2.1 (Rows.rowsRawNear_core.1 w mem) (by positivity)).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have keys : ∑ j ∈ range (Y.K * m), Dealing.perKeyLate w.widths (1 / 2 ^ 77) Rows.rawE (1 / 2 ^ 200) (Y.G.coreCalls 0 (hashes Y q n) (moves Y n)) (B j) ≤
      m * Y.K * (1.004 * εM + 1.005 * (Y.row.L + 1) * εS + 1.001 / 2 ^ 160) :=
    (sum_le_sum fun j hj => Rows.late_terms hL f1 f2 hb _ core hM0 (hB j (mem_range.1 hj)).1 (hB j (mem_range.1 hj)).2).trans_eq (by
      rw [sum_const, card_range, nsmul_eq_mul, show Y.G.views.S.cap = Y.row.L from rfl]; push_cast; ring)
  unfold loss
  linarith
omit [Lock] in
theorem besideOpened : BesideOpened := by
  intro _ Y E B O m q n u ok A hc hm hq hn U1 hU w mem hw εM εS C hM0 hB
  obtain ⟨hL, fit, -, hb, f1, f2⟩ := Sound.at_row ok U1 mem hw
  obtain ⟨core, once⟩ := once_names ok hq hn U1 hU
  obtain ⟨v, -, zero, calls, -⟩ := carried Y E A q n u ok hc
  have b := Dealing.unforgeableOpened Y.G 0 v ⟨trivial, fun _ _ => trivial⟩ w.widths _ _ _ _ fit Rows.rowsRawNear_core.2.1
    (Rows.rowsRawNear_core.1 w mem) (by positivity) (toModel E A) m _ _ (Opened.toModel_names E hm) (fun i => (calls i).1) fun i => (calls i).2
  rw [Dealing.boundOpened, zero, zero_add] at b
  refine (beside Y E B O q n u ok hc).mono ?_
  have keys : ∑ j ∈ range (Y.K * m), Dealing.perKeyLate w.widths (1 / 2 ^ 77) Rows.rawE (1 / 2 ^ 200) (Y.G.coreCalls 0 (hashes Y q n) (moves Y n)) (C j) ≤
      m * Y.K * (1.004 * εM + 1.005 * (Y.row.L + 1) * εS + 1.001 / 2 ^ 160) :=
    (sum_le_sum fun j hj => Rows.late_terms hL f1 f2 hb _ core hM0 (hB j (mem_range.1 hj)).1 (hB j (mem_range.1 hj)).2).trans_eq (by
      rw [sum_const, card_range, nsmul_eq_mul, show Y.G.views.S.cap = Y.row.L from rfl]; push_cast; ring)
  unfold loss
  linarith
omit [Lock] in
theorem sessionsMet : SessionsMet := fun Y A i => ⟨by simpa using @NamesAtMost.all _ _ _ _ _ Move.session _ (A i) ∅,
  fun _ _ _ h => NamesAtMost.of_calls (fun x e => by cases x <;> simp_all [Move.isSent, Move.session]) _ _ (h i).2.1 (by simp)⟩

end Refine.Freshet.Whole
