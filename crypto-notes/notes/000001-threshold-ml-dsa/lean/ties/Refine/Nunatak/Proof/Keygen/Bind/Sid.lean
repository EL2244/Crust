import Refine.Nunatak.Proof.Keygen.Bind.Calls
/-! # sid gives none before round 2 has run -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

theorem bind_inv {α β : Type} {m : Result α} {f : α → Result β} {v : β} (e : (m >>= f) = ok v) : ∃ a, m = ok a ∧ f a = ok v := by
  induction m using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using e⟩
  | vis i k => have := congrArg Result.match e; simp at this
  | div => have := congrArg Result.match e; simp at this
theorem of_spec {α : Type} {m : Result α} {P : α → Prop} {a} (h : m ⦃ r => P r ⦄) (e : m = ok a) : P a := (spec_ok _).1 (e ▸ h)
variable {H : Hashes} {own : Bytes} {x : nunatak.keygen.Keygen} {st : State H} [nunatak.Ext]
theorem Unnamed.keep {y : nunatak.keygen.Keygen} (h : Unnamed x) (e : y.sid = x.sid) : Unnamed y := by
  unfold Unnamed nunatak.keygen.Keygen.impl.sid at h ⊢
  rwa [e]
theorem unnamed_zero (e : x.sid = Array.repeat 64#usize 0#u8) : Unnamed x := by
  unfold Unnamed nunatak.keygen.Keygen.impl.sid
  dsimp only
  rw [array_eq, bind_tc_ok, if_pos (decide_eq_true e)]
theorem blank_sid {party job mine clock} (e : nunatak.keygen.Keygen.blank party job mine clock = ok x) :
    x.sid = Array.repeat 64#usize 0#u8 := by
  unfold nunatak.keygen.Keygen.blank at e
  iterate 2 obtain ⟨_, -, e⟩ := bind_inv e
  iterate 2 obtain ⟨⟨_, _⟩, -, e⟩ := bind_inv e
  iterate 8 obtain ⟨_, -, e⟩ := bind_inv e
  rw [← ok_injective e]
theorem whole_t_sid {y} (e : nunatak.keygen.Keygen.whole_t x = ok y) : y.sid = x.sid := by
  unfold nunatak.keygen.Keygen.whole_t at e
  iterate 2 obtain ⟨⟨_, _⟩, -, e⟩ := bind_inv e
  iterate 5 obtain ⟨_, -, e⟩ := bind_inv e
  rw [← ok_injective e]
theorem new_unnamed {party roles mine clock} (e : nunatak.keygen.Keygen.new party roles mine clock = ok (some x)) :
    Unnamed x := by
  unfold nunatak.keygen.Keygen.new at e
  obtain ⟨_, -, e⟩ := bind_inv e
  split at e
  · cases ok_injective e
  dsimp only at e
  split at e
  · cases ok_injective e
  obtain ⟨y, ey, e⟩ := bind_inv e
  cases ok_injective e
  exact unnamed_zero (blank_sid ey)
theorem import_unnamed {party dealt mine clock}
    (e : nunatak.keygen.Keygen.import party dealt mine clock = ok (.Ok x)) : Unnamed x := by
  unfold nunatak.keygen.Keygen.import at e
  split at e
  · cases ok_injective e
  obtain ⟨_, -, e⟩ := bind_inv e
  split at e
  · cases ok_injective e
  obtain ⟨_, -, e⟩ := bind_inv e
  split at e
  swap
  · cases ok_injective e
  iterate 2 obtain ⟨_, -, e⟩ := bind_inv e
  unfold nunatak.keygen.Keygen.read_dealt at e
  obtain ⟨y, ey, e⟩ := bind_inv e
  iterate 5 obtain ⟨_, -, e⟩ := bind_inv e
  obtain ⟨r, -, e⟩ := bind_inv e
  cases r
  swap
  · rw [branch_err, bind_tc_ok] at e
    cases ok_injective ((residual_err _ _).symm.trans e)
  rw [branch_ok, bind_tc_ok] at e
  obtain ⟨_, -, e⟩ := bind_inv e
  obtain ⟨⟨_, b⟩, -, e⟩ := bind_inv e
  change (if b = true then _ else _) = _ at e
  split at e
  swap
  · cases ok_injective e
  iterate 2 obtain ⟨_, -, e⟩ := bind_inv e
  obtain ⟨z, ez, e⟩ := bind_inv e
  obtain ⟨⟨_, _⟩, -, e⟩ := bind_inv e
  iterate 3 obtain ⟨_, -, e⟩ := bind_inv e
  split at e <;> cases ok_injective e
  exact unnamed_zero ((whole_t_sid ez).trans (blank_sid (x := y) ey))
variable (R : Runs H)
include R
theorem advance_sid (h : Holds H own x st ∨ ∃ K, HoldsImport H own K x st) (one : st.stage ≤ 1) {incoming y}
    (e : nunatak.keygen.Keygen.advance x incoming = ok (.Ok y)) : y.1.sid = x.sid := by
  unfold nunatak.keygen.Keygen.advance at e
  obtain ⟨_, -, e⟩ := bind_inv e
  split at e
  · cases ok_injective e
  obtain ⟨⟨r, x'⟩, er, e⟩ := bind_inv e
  cases r
  swap
  · simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok] at e
    cases ok_injective e
  rename_i parts
  obtain ⟨P, E, step, same, hP⟩ : ∃ P : Party → Bytes, Early H own x' st ∧ x'.step.val = st.stage ∧ x'.sid = x.sid ∧
      (st.stage = 1 → ∀ i ≠ st.me, bytes (parts.val[i.val]!).val = P i ∧ (P i).length = 32 + (2 - i.val) * 1568) := by
    rcases h with h | ⟨K, h⟩
    · have g : Gives (.Ok parts) _ _ := of_spec (P := fun r => Gives r.1 _ fun parts P => Parts H st parts P ∧ Took H st P x r.2)
        (receives R own x st incoming h) er
      cases eo : opened H own st (bytes incoming.val) <;> rw [eo] at g
      · exact g.elim
      obtain ⟨hP, T⟩ := g
      refine ⟨_, h.early.took T, by rw [← h.place.2.1, ← T.1], by rw [← T.1], fun z i ne => ⟨(hP i).1, ?_⟩⟩
      rw [(hP i).2, z]; simp [bodyLength, ne]
    · have g : Gives (.Ok parts) _ _ := of_spec (P := fun r => Gives r.1 _ fun parts (P : Party → Bytes) => r.2 = x ∧ ∀ i ≠ st.me,
        bytes (parts.val[i.val]!).val = P i ∧ (1 ≤ st.stage → (P i).length = importBody (st.stage - 1) i st.me))
        (import_receive R h incoming) er
      cases eo : openWith H (fun _ _ _ => []) importLength st (bytes incoming.val) <;> rw [eo] at g
      · exact g.elim
      obtain ⟨rfl, hP⟩ := g
      refine ⟨_, h.early, h.place.2.2.1, rfl, fun z i ne => ⟨(hP i ne).1, ?_⟩⟩
      rw [(hP i ne).2 (by omega), z]; simp [importBody, ne]
  obtain ⟨⟨out, z⟩, ea, ga⟩ := spec_imp_exists (first_rounds R E step one parts P hP)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, ea] at e ga
  obtain ⟨_, -, e⟩ := bind_inv e
  revert ga
  cases run H own (st.step noExt expandA (inbox H own st P)) <;> intro ga
  · obtain rfl : out = _ := ga
    simp only [branch_err, residual_err, bind_tc_ok] at e
    cases ok_injective e
  obtain ⟨o, rfl, ez, -⟩ := ga
  simp only [branch_ok, bind_tc_ok] at e
  obtain ⟨⟨_, _⟩, -, e⟩ := bind_inv e
  obtain ⟨_, -, e⟩ := bind_inv e
  cases ok_injective e
  exact (congrArg (·.sid) ez).trans same
omit R in
theorem listed_unnamed {party roles keys seed identity clock y}
    (e : nunatak.keygen.Listed.new party roles keys seed identity clock = ok (some y)) : Unnamed y.state := by
  unfold nunatak.keygen.Listed.new at e
  obtain ⟨_, -, e⟩ := bind_inv e
  split at e
  swap; · cases ok_injective e
  iterate 2 obtain ⟨_, -, e⟩ := bind_inv e
  obtain ⟨o, eo, e⟩ := bind_inv e
  obtain ⟨_, -, e⟩ := bind_inv e
  rcases o with _ | x
  · cases ok_injective e
  obtain ⟨_, -, e⟩ := bind_inv e
  cases ok_injective e
  exact new_unnamed eo
omit R in
theorem taken_unnamed {party dealt keys seed identity clock y}
    (e : nunatak.keygen.Listed.import party dealt keys seed identity clock = ok (.Ok y)) : Unnamed y.state := by
  unfold nunatak.keygen.Listed.import at e
  obtain ⟨_, -, e⟩ := bind_inv e
  obtain ⟨o, eo, e⟩ := bind_inv e
  obtain ⟨_, -, e⟩ := bind_inv e
  rcases o with x | a
  swap
  · rw [branch_err, bind_tc_ok] at e
    cases ok_injective ((residual_err _ _).symm.trans e)
  rw [branch_ok, bind_tc_ok] at e
  obtain ⟨_, -, e⟩ := bind_inv e
  cases ok_injective e
  exact import_unnamed eo
omit R in
omit [nunatak.Ext] in
theorem late : Late := fun _ _ H R => by
  refine ⟨fun _ _ _ _ _ _ _ => listed_unnamed, fun _ _ _ _ _ _ _ => taken_unnamed, fun own x st h u => ?_⟩
  have step : x.step.val = st.stage := h.elim (·.place.2.1) fun ⟨_, h⟩ => h.place.2.2.1
  refine ⟨fun incoming y zero e => ?_, fun keys incoming y e => ?_⟩
  · unfold nunatak.keygen.Keygen.round at e
    rw [if_neg (by scalar_tac), if_neg (by scalar_tac)] at e
    exact u.keep (advance_sid R h (by omega) e)
  · unfold nunatak.keygen.Keygen.bind at e
    split at e
    · cases ok_injective e
    have one : st.stage = 1 := by scalar_tac
    obtain ⟨_, -, e⟩ := bind_inv e
    split at e
    swap
    · cases ok_injective e
    obtain ⟨r, er, e⟩ := bind_inv e
    cases r
    swap
    · simp only [branch_err, residual_err, bind_tc_ok] at e
      cases ok_injective e
    rename_i z
    obtain ⟨z, cts⟩ := z
    rw [branch_ok, bind_tc_ok] at e
    iterate 4 obtain ⟨_, -, e⟩ := bind_inv e
    cases ok_injective e
    exact u.keep (advance_sid R h (by omega) er)

end Refine.Nunatak.Keygen
