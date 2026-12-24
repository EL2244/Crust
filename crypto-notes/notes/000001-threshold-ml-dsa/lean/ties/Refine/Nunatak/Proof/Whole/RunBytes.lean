import Refine.Nunatak.Proof.Whole.Runs
import Refine.Nunatak.Proof.Signer.Takes
import Refine.Nunatak.Proof.Signer.Local
/-! # Parts and bodies: the byte game's asks against partIn and step -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Request Sid RState Part Body View)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open nunatak (Abort)

variable {Y : Scene} {u : U} {i : ℕ} {r : ERun} {rq : Request} {sd : Sid} {P : Got}
theorem Scene.serves (Y : Scene) (r : ERun) {rq : Request} (ok : rq.plan.Ok) (sd : Sid) (κ) :
    @Serves (Y.C.batch Y.tr Y.T rq.plan κ) (Y.setup rq r.me) (Y.inputs r rq sd) ∧
      Links (Y.setup rq r.me) (Y.inputs r rq sd) Y.T.2 (Y.pads rq.plan.roles) :=
  Y.C.serves Y.tr Y.T κ (Y.inputs r rq sd) (Y.key (rq.plan.roles (lacking (pieceOf r.me)))) (Y.key (rq.plan.roles 0)) ok rfl rfl
theorem prog_ret {α : Type} {a b : α} (h : (pure a : Prog Empty (fun e => e.elim) α) = pure b) : a = b := Prog.ret.inj h
/-- The signer's next body on the wire. -/
theorem wrap_sent (ok : rq.plan.Ok) (st : St) (turn : st.mine.length + r.me.val = st.theirs.length) (n : st.mine.length ≤ 1024) :
    let I := Y.inputs r rq sd
    let b := val Y.T.1 (I.nextBody P st)
    Y.wrap ⟨sd, r.me, rq.plan, val Y.T.1 (I.digests P), st.mine, st.theirs, true⟩ b = (sent (Y.setup rq r.me) I P st b).1 := by
  intro I b
  have l := (Exchange.Form.leaves_val (Y.h.2.2.2 I P st ok) Y.T.1).2.2
  have e : (sent (Y.setup rq r.me) I P st b).1.length = (bodyBytes gfEnc I.rq.plan (atMine I st) b).length + 32 := by
    simp [sent, Exchange.wrap, xorWith, padOf, Mldsa.read, bodyMac]
  have w := (wired Y.h (Y.setup rq r.me) I P st Y.T.2 _ (Y.serves r ok sd []).2).1 b turn n (e ▸ l)
  exact prog_ret ((wrap_eq ..).symm.trans w)
theorem tag_iff {y : Bytes} {n : ℕ} (l : y.length = n + 32) (t) : y.drop n = b32Bytes t ↔ toB32 (y.drop n) = t :=
  ⟨fun e => by rw [e, toB32_b32Bytes], fun e => by rw [← e, b32Bytes_toB32 (by simp [l])]⟩
theorem ite_part {α β : Type} {A A' B B' : Prop} {d : Decidable (A ∧ B)} {d' : Decidable (¬ A')} {d'' : Decidable B'} {P P' : α}
    {w : β} (a : A ↔ A') (b : B' ↔ ¬ B) (e : P = P') : @ite _ (A ∧ B) d (some P) none = (@ite _ (¬ A') d' (.error .Mac)
      (@ite _ B' d'' (.error .Malformed) (.ok (P', w))) : Except Abort (α × β)).toOption.map (·.1) := by
  by_cases x : A <;> by_cases y : B <;> simp [x, y, ← a, b, e, Except.toOption]
/-- A part of the plan's length. -/
theorem opened_first (y : Bytes) (me : r.me = 0) (l : y.length = oneLen rq.plan + 32) :
    Y.opened (Y.inputs r rq sd) (.inl (oneOf rq.plan y)) (toB32 (y.drop (oneLen rq.plan))) =
      (partIn (Y.setup rq r.me) (Y.inputs r rq sd) y).toOption.map (·.1) := by
  have m : (Y.inputs r rq sd).me = 0 := me
  have q : (Y.inputs r rq sd).rq = rq := rfl
  have a : (Y.setup rq r.me).ans = Y.T.1 := rfl
  unfold Scene.opened partIn
  have v : (oneOf rq.plan y).restrict (Y.inputs r rq sd).rq = oneOf rq.plan y := (valued.2 rq y).1
  simp only [m, v, if_true]
  simp only [q, a, ne_eq, tag_iff l]
  rw [if_neg (show ¬ y.length < 32 by omega), if_neg (not_not.2 l)]
  rw [v]
  exact ite_part (by rw [if_pos m]; rfl) (by simp only [Option.isNone_iff_eq_none, Option.not_isSome_iff_eq_none]) rfl
theorem opened_second (y : Bytes) (me : r.me = 1) (l : y.length = twoLen rq.plan + 32) :
    Y.opened (Y.inputs r rq sd) (.inr (twoOf rq.plan y)) (toB32 (y.drop (twoLen rq.plan))) =
      (partIn (Y.setup rq r.me) (Y.inputs r rq sd) y).toOption.map (·.1) := by
  have m : ¬ (Y.inputs r rq sd).me = 0 := by show ¬ r.me = 0; rw [me]; decide
  have q : (Y.inputs r rq sd).rq = rq := rfl
  have a : (Y.setup rq r.me).ans = Y.T.1 := rfl
  unfold Scene.opened partIn
  have v : (twoOf rq.plan y).restrict (Y.inputs r rq sd).rq = twoOf rq.plan y := (valued.2 rq y).2
  simp only [m, v, if_false]
  simp only [q, a, ne_eq, tag_iff l]
  rw [if_neg (show ¬ y.length < 32 by omega), if_neg (not_not.2 l)]
  rw [v]
  exact ite_part (by rw [if_neg m]; rfl) (by simp only [Option.isNone_iff_eq_none, Option.not_isSome_iff_eq_none]) rfl
theorem partIn_long (y : Bytes) (h : y.length ≠ (if r.me = 0 then oneLen rq.plan else twoLen rq.plan) + 32) :
    ∃ e, partIn (Y.setup rq r.me) (Y.inputs r rq sd) y = .error e := by
  unfold partIn
  dsimp only
  split
  · exact ⟨_, rfl⟩
  rw [if_pos (by exact h)]
  split <;> exact ⟨_, rfl⟩
/-- **Bytes on the link** give what step gives. -/
theorem bytes_step (hr : u.1.1.runs[i]? = some r) (hq : r.request = some rq) (hs : r.sid = some sd) (hP : r.st.part = some P)
    (hg : r.gs = some (val Y.T.1 ((Y.inputs r rq sd).digests P))) (live : r.st.failed = false ∧ r.done = false)
    (T : Turn (Y.inputs r rq sd) r.st) (open' : ¬ r.st.delivered) (F : Full r) (y : Bytes) :
    match step (Y.setup rq r.me) (Y.inputs r rq sd) P r.st y with
    | .error _ => Y.Gives (.inr (.bytes i y)) u none fun u' => ∃ st', Steps u.1.1 i r st' r.gs u'.1.1 ∧
        u'.1.2.proto = u.1.2.proto ∧ Full { r with st := st' } ∧ (¬ Off u' → Runs Y u.1.1 → Heard Y u.1.1 r st'.theirs) ∧ st'.mine = r.st.mine ∧
        st'.part = r.st.part ∧ (r.st.mine = [] → u'.1.1.dropped = u.1.1.dropped)
    | .ok (out, st') => Y.Gives (.inr (.bytes i y)) u (some (out, decide st'.delivered)) fun u' =>
        Steps u.1.1 i r st' r.gs (u.1.1.setRun i { r with st := st' }) ∧ (¬ Off u' → Runs Y u.1.1 → Heard Y u.1.1 r st'.theirs) ∧
        st'.part = r.st.part ∧ st'.theirs.length = r.st.theirs.length + 1 ∧
        st'.mine.length ≤ r.st.mine.length + 1 ∧
        if st'.delivered then
          let d := Y.delivery u.1.1 u.1.2.proto i { r with st := st', done := true } rq sd
          Sees u' d.1 d.2
        else Sees u' (u.1.1.setRun i { r with st := st' }) u.1.2.proto := by
  have mem := List.mem_of_getElem? hr
  obtain ⟨o, e, w⟩ := wired_turn (S := Y.setup rq r.me) (I := Y.inputs r rq sd) (P := P) Y.h
    (Y.serves r (rq := rq) T.ok sd []).2 y T open'
  have H := host_bytes Y hr hq hs hP hg live y
  obtain rfl : Y.unwrap ⟨sd, r.me, rq.plan, val Y.T.1 ((Y.inputs r rq sd).digests P), r.st.mine, r.st.theirs, true⟩ y = o :=
    prog_ret ((unwrap_eq ..).symm.trans e)
  dsimp only at H
  split at H
  · rename_i un
    rw [un] at w
    obtain ⟨_, w⟩ := w
    obtain ⟨u', a, b, c⟩ := H
    rw [w]
    refine ⟨u', a, b, _, (steps_fail hr hP live.2).alike c.1, c.2, full_fail F, fun _ R => heard_same R mem, rfl, rfl, fun z => ?_⟩
    rw [c.1.dropped]; unfold RState.failRun; rw [if_pos z]; rfl
  rename_i b un
  rw [un] at w
  dsimp only at w
  have same : (Y.setup rq r.me).ans = Y.T.1 := rfl
  rw [same] at w
  split at H
  · rename_i st' tk
    rw [tk] at w
    obtain ⟨_, w⟩ := w
    obtain ⟨u', a, b', c, d⟩ := H
    rw [w]
    refine ⟨u', a, b', st', (steps_untaken hr hP live.2 tk).alike c.1, c.2, full_untaken F (request_plan hq) tk,
      fun z R => heard_untaken R mem hq hs tk (d z), (take_none tk).2.2.1, (take_none tk).2.1, fun z => ?_⟩
    rw [c.1.dropped, if_pos z]; rfl
  rename_i out dl st' tk
  rw [tk] at w
  obtain ⟨rfl, w⟩ := w
  obtain ⟨u', a, b', c, d⟩ := H
  obtain ⟨es, -⟩ := Whole.take_some tk
  have small : r.st.theirs.length < 1024 := by
    by_contra z
    unfold Scene.unwrap unwrapV at un
    rw [if_neg fun k => z k.1] at un; cases un
  have turn := T.turn open'
  have next : ∀ b' ∈ out, b' = val Y.T.1 ((Y.inputs r rq sd).nextBody P { r.st with theirs := r.st.theirs ++ [b] }) := by
    intro b' hb
    have := (Exchange.take_val (S := Y.setup rq r.me)).symm.trans tk
    dsimp only at this
    obtain rfl : out = some b' := hb
    split_ifs at this <;> have k := (Prod.mk.inj this).1
    · exact nomatch (Prod.mk.inj (Option.some.inj k)).1
    · exact nomatch k
    · exact (Option.some.inj (Prod.mk.inj (Option.some.inj k)).1).symm
    · exact nomatch k
  have key : out.map (Y.wrap ⟨sd, r.me, rq.plan, val Y.T.1 ((Y.inputs r rq sd).digests P), r.st.mine, r.st.theirs ++ [b], true⟩) =
      out.map fun b' => (sent (Y.setup rq r.me) (Y.inputs r rq sd) P { r.st with theirs := r.st.theirs ++ [b] } b').1 := by
    cases out with
    | none => simp only [Option.map_none]
    | some b' =>
      obtain rfl := next b' rfl
      replace turn : r.st.mine.length + r.me.val = r.st.theirs.length + 1 := turn
      exact congrArg some (wrap_sent (P := P) (rq := rq) T.ok { r.st with theirs := r.st.theirs ++ [b] }
        (by simpa using turn) (by simp only; omega))
  rw [w, ← key]
  refine ⟨u', a, b', steps_taken hr hP live.2 tk, fun z R => ?_, by rw [es], by simp [es],
    by rw [es]; cases out <;> simp, ?_⟩
  · rw [es]; exact heard_of_sent R mem hq hs (d z)
  · split_ifs with k
    · simpa [k] using c
    · rw [decide_eq_false k, if_neg Bool.false_ne_true, ← live.2] at c; exact c

end Refine.Nunatak.Whole
