import Refine.Nunatak.Proof.Whole.Sem
import Refine.Nunatak.Proof.Whole.HonestParts
import Nunatak.Engine.Witness.Wire
/-! # The honest exchange against the byte game's parties -/
noncomputable section
namespace Refine.Nunatak.Whole
open Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine.Delivery
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch

theorem val_ev {α : Type} (g : Replies) (p : Nunatak.Engine.Ask gfField etaMac α) : val g p = ev g p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask x k ih => exact ih _
theorem leaves_ev {Q α : Type} {R : Q → Type} (o : (x : Q) → R x) {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : P (ev o p) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact ih _ (h _)
  | ask x k ih => exact ih _ (h _)
namespace Scene
variable (Y : Scene) (rq : Request)
/-- The honest dealer of the request, the exchange on its parts, its digests, and the bytes of body k. -/
def deal : Deal gfField etaMac := ⟨0, Y.K.a.2, rq, Y.name' rq, Y.seed rq.plan.roles 0, Y.seed rq.plan.roles 1,
  keyPieceAt Y.K.piece rq.plan.roles 0, keyPieceAt Y.K.piece rq.plan.roles 1⟩
def ex : Ex gfField etaMac := (Y.deal rq).ex Y.T.1 (Y.seed rq.plan.roles 2) fun _ _ => 0
def gs : Fin 6 → B64 := ((Y.deal rq).fs Y.T.1).2.1
def sender (k : ℕ) : View gfField :=
  ⟨Y.name' rq, who k, rq.plan, Y.gs rq, ((Y.ex rq).tr Y.T.1 k).1, ((Y.ex rq).tr Y.T.1 k).2, true⟩
def receiver (k : ℕ) : View gfField :=
  ⟨Y.name' rq, who (k + 1), rq.plan, Y.gs rq, ((Y.ex rq).tr Y.T.1 k).2, ((Y.ex rq).tr Y.T.1 k).1, true⟩
def wire (k : ℕ) : Bytes := Y.wrap (Y.sender rq k) ((Y.ex rq).body Y.T.1 k)
/-- The runs before body k is taken. -/
def At (k : ℕ) (u : U) : Prop := u.1.1.runs = pair [] ((Y.ex rq).runs Y.T.1 (some (Y.gs rq)) k)
theorem dealing_eq : Y.dealing rq = (Y.deal rq).msg Y.T.1 := by
  rw [dealing, val_ev, ← dealerWith_zero known]; exact Deal.ev_prog _ (Y.deal rq)
theorem ex_seed : (Y.ex rq).seed = Y.seed rq.plan.roles := three_eta (Y.seed rq.plan.roles)
theorem inputs_eq (j st d g) : Y.inputs ((Y.ex rq).run j st d g) rq (Y.name' rq) = (Y.ex rq).I j := by
  rw [Ex.I, ex_seed]; rfl
variable {rq} (ok : rq.plan.Ok)
include ok
theorem honest : (Y.ex rq).Honest Y.T.1 :=
  Deal.honest _ _ _ known (Deal.onPlan_zero _) ok (fun _ _ => rfl) (Deal.passes_zero _ known rfl ok)
omit ok in
theorem tr_length (k : ℕ) : ((Y.ex rq).tr Y.T.1 k).1.length ≤ k ∧ ((Y.ex rq).tr Y.T.1 k).2.length ≤ k := by
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih => rw [Ex.tr_succ, List.length_append]; exact ⟨ih.2.trans (by omega), by simp; omega⟩
theorem sends (k : ℕ) : let m := encAt rq.plan (who k) (Wire.placeAfter ((Y.ex rq).tr Y.T.1 k).1) ((Y.ex rq).body Y.T.1 k)
    decAt rq.plan (who k) (Wire.placeAfter ((Y.ex rq).tr Y.T.1 k).1) m = some ((Y.ex rq).body Y.T.1 k) ∧ m.length + 32 ≤ padLen := by
  have := leaves_ev Y.T.1 (Y.h.2.2.2 ((Y.ex rq).I (who k)) ((Y.ex rq).P (who k))
    ((Y.ex rq).at' (who k) ((Y.ex rq).tr Y.T.1 k).1 ((Y.ex rq).tr Y.T.1 k).2) ok)
  rw [ev_nextBody] at this
  exact ⟨this.1, this.2.2⟩
theorem wire_length (k : ℕ) : 32 ≤ (Y.wire rq k).length ∧ (Y.wire rq k).length ≤ 2 ^ 20 := by
  have := (Y.sends ok k).2
  have e : (Y.wire rq k).length = _ + 32 := (Wire.length_addPad (by rw [List.length_append, List.length_ofFn]; exact this) _).trans
    (by rw [List.length_append, List.length_ofFn])
  exact ⟨by omega, e ▸ this⟩
omit ok in
theorem ends' {k : ℕ} (hk : k < 1024) : Nunatak.Engine.Wire.Witness.Ends (Y.sender rq k) (Y.receiver rq k) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, (Y.tr_length k).1.trans_lt hk⟩
theorem unwrap_wire {k : ℕ} (hk : k < 1024) : Y.unwrap (Y.receiver rq k) (Y.wire rq k) = some ((Y.ex rq).body Y.T.1 k) := by
  have a := Nunatak.Engine.Wire.Witness.round_trip (crateCode Y.h) Y.T.2 (Y.seed rq.plan.roles 2 (Y.name' rq)).exchangeMac (Y.pads rq.plan.roles)
    (Y.ends' hk) _ (Y.sends ok k).1 (Y.sends ok k).2
  rw [wrap_eq, pure_bind, unwrap_eq] at a
  exact Prog.ret.inj a
omit ok in
theorem delivery_runs' (z st i r rq sd) : (Y.delivery z st i r rq sd).1.runs = z.runs.set i r := by
  unfold delivery; dsimp only; split <;> rfl
attribute [local irreducible] Ex.tr Ex.T
/-- Body k is taken. -/
theorem takes_wire {k : ℕ} (hk : k ≤ (Y.ex rq).T + 11) {u : U} (h : Y.At rq k u) :
    ∃ u', Y.host (.inr (.bytes (who (k + 1)).val (Y.wire rq k))) u =
      pure (some (if k ≤ (Y.ex rq).T + 10 then some (Y.wire rq (k + 1)) else none, decide ((Y.ex rq).T + 10 ≤ k)), u') ∧
      (k ≤ (Y.ex rq).T + 10 → Y.At rq (k + 1) u') ∧
      ∃ r ∈ u'.1.1.runs[(who (k + 1)).val]?, r.request = some rq ∧ r.sid = some (Y.name' rq) ∧
        u'.1.1.runs = u.1.1.runs.set (who (k + 1)).val r ∧ r.me = who (k + 1) ∧
        (k = (Y.ex rq).T + 11 → r.st.part = some ((Y.ex rq).P (who (k + 1)))) := by
  have T := (Y.ex rq).T_cases
  have taken : (Y.ex rq).Taken Y.T.1 k := Ex.takes_body known (Y.honest ok) hk
  have hr : u.1.1.runs[(who (k + 1)).val]? = some ((Y.ex rq).runs Y.T.1 (some (Y.gs rq)) k (who (k + 1))) := by
    rw [h, ← Nat.zero_add (who (k + 1)).val]; exact pair_get [] _ _
  have live : decide (who (k + 1) = 0 ∧ k = (Y.ex rq).T + 11) = false := decide_eq_false fun x => by
    have := (Y.ex rq).who_twelve; rw [x.2] at x; exact absurd (x.1.symm.trans this) (by decide)
  have key := host_bytes Y hr (Ex.run_request ..) rfl (Ex.stAt_part ..) rfl ⟨Ex.stAt_failed .., live⟩ (Y.wire rq k)
  have ev' : val Y.T.1 ((Y.inputs ((Y.ex rq).runs Y.T.1 (some (Y.gs rq)) k (who (k + 1))) rq (Y.name' rq)).take
      ((Y.ex rq).P (who (k + 1))) ((Y.ex rq).stAt Y.T.1 k (who (k + 1))) ((Y.ex rq).body Y.T.1 k)) = (Y.ex rq).result Y.T.1 k := by
    rw [val_ev, Ex.runs, inputs_eq, Ex.stAt_receiver]; rfl
  have view : (⟨Y.name' rq, who (k + 1), rq.plan, Y.gs rq, ((Y.ex rq).stAt Y.T.1 k (who (k + 1))).mine,
      ((Y.ex rq).stAt Y.T.1 k (who (k + 1))).theirs, true⟩ : View gfField) = Y.receiver rq k := by
    rw [Ex.stAt_receiver]; rfl
  change match Y.unwrap ⟨Y.name' rq, who (k + 1), rq.plan, Y.gs rq, ((Y.ex rq).stAt Y.T.1 k (who (k + 1))).mine,
      ((Y.ex rq).stAt Y.T.1 k (who (k + 1))).theirs, true⟩ (Y.wire rq k) with | none => _ | some b => _ at key
  rw [view, Y.unwrap_wire ok (by omega)] at key
  change match val Y.T.1 ((Y.inputs ((Y.ex rq).runs Y.T.1 (some (Y.gs rq)) k (who (k + 1))) rq (Y.name' rq)).take
      ((Y.ex rq).P (who (k + 1))) ((Y.ex rq).stAt Y.T.1 k (who (k + 1))) ((Y.ex rq).body Y.T.1 k)) with
    | (none, st) => _ | (some (out, d), st) => _ at key
  rw [ev'] at key
  have lt : (who (k + 1)).val < u.1.1.runs.length := (List.getElem?_eq_some_iff.1 hr).1
  have fin {d : Bool} {st u'} (s : if d then Sees u' (Y.delivery u.1.1 u.1.2.proto (who (k + 1)).val
        { (Y.ex rq).runs Y.T.1 (some (Y.gs rq)) k (who (k + 1)) with st := st, done := d } rq (Y.name' rq)).1
        (Y.delivery u.1.1 u.1.2.proto (who (k + 1)).val
        { (Y.ex rq).runs Y.T.1 (some (Y.gs rq)) k (who (k + 1)) with st := st, done := d } rq (Y.name' rq)).2
      else Sees u' (u.1.1.setRun (who (k + 1)).val
        { (Y.ex rq).runs Y.T.1 (some (Y.gs rq)) k (who (k + 1)) with st := st, done := d }) u.1.2.proto) :
      u'.1.1.runs = u.1.1.runs.set (who (k + 1)).val
        { (Y.ex rq).runs Y.T.1 (some (Y.gs rq)) k (who (k + 1)) with st := st, done := d } := by
    split at s
    · exact s.1.runs.trans (Y.delivery_runs' ..)
    · exact s.1.runs
  by_cases last : k ≤ (Y.ex rq).T + 10
  · rw [Ex.result_answer last taken] at key
    obtain ⟨u', e, -, s, -⟩ := key
    have d : decide ((Y.ex rq).stAt Y.T.1 (k + 1) (who (k + 1))).delivered = decide ((Y.ex rq).T + 10 ≤ k) := by
      refine decide_eq_decide.2 ?_
      rcases last.lt_or_eq with l | rfl
      · exact iff_of_false (Ex.not_delivered l) (by omega)
      · rw [show who ((Y.ex rq).T + 10 + 1) = 0 from (Y.ex rq).who_eleven]; exact iff_of_true Ex.delivered_one le_rfl
    have runs := fin s
    refine ⟨u', e.trans ?_, fun _ => ?_, _, (congrArg (·[_]?) runs).trans (List.getElem?_set_self lt), Ex.run_request .., rfl,
      runs, rfl, fun x => by omega⟩
    · have v : (⟨Y.name' rq, who (k + 1), rq.plan, Y.gs rq, ((Y.ex rq).stAt Y.T.1 k (who (k + 1))).mine,
          ((Y.ex rq).stAt Y.T.1 k (who (k + 1))).theirs ++ [(Y.ex rq).body Y.T.1 k], true⟩ : View gfField) = Y.sender rq (k + 1) := by
        rw [Ex.stAt_receiver, sender, Ex.tr_succ]; rfl
      refine congrArg (fun o : Option (Option Bytes × Bool) => (pure (o, u') : world.Prog _)) (congrArg some (Prod.ext ?_ d))
      exact (congrArg (fun v => some (Y.wrap v ((Y.ex rq).body Y.T.1 (k + 1)))) v).trans (if_pos last).symm
    · have := Ex.runs_step (some (Y.gs rq)) last taken
      rw [Ex.result_answer last taken] at this
      rw [At, runs, h, ← Nat.zero_add (who (k + 1)).val, ← this]
      refine (pair_set [] _ _ _).trans (congrArg _ (congrArg _ ?_))
      simp only [Ctx.ran, Ex.stAt_failed, Bool.false_eq_true, not_false_eq_true, and_true]
  · have hk' : k = (Y.ex rq).T + 11 := by omega
    obtain ⟨st, res, part⟩ : ∃ st, (Y.ex rq).result Y.T.1 k = (some (none, true), st) ∧
        st.part = some ((Y.ex rq).P (who (k + 1))) := by
      subst hk'
      exact ⟨_, (Ex.result_last taken).trans (by rw [decide_eq_true Ex.delivered_two]), by rw [(Y.ex rq).who_twelve]; rfl⟩
    rw [res] at key
    obtain ⟨u', e, -, s, -⟩ := key
    refine ⟨u', e.trans ?_, fun x => absurd x last, _, (congrArg (·[_]?) (fin s)).trans (List.getElem?_set_self lt),
      Ex.run_request .., rfl, fin s, rfl, fun _ => part⟩
    exact congrArg (fun o : Option (Option Bytes × Bool) => (pure (o, u') : world.Prog _)) (congrArg some (Prod.ext
      (if_neg last).symm (decide_eq_true (show (Y.ex rq).T + 10 ≤ k by omega)).symm))
end Scene

end Refine.Nunatak.Whole
