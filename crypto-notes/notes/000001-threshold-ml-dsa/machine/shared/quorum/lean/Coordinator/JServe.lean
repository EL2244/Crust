import Coordinator.JLaid
import Coordinator.JRun
import Honest.BCall
import Honest.LMask
import Moulin.JBudget
import Honest.FRowB
/-! Calls at the holders follow the specification. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {O : Oracle} {o : Ops} {c : Docket}
  {G : Nat → Option SP} {s : Sheet} {k : Key}

open Hon in
theorem shut_bytes (H : Bytes → Y) (a b : Sec) (I : List Nat) (y : Shut) : IsBytes (evalH H (shut a b I y)) := by
  have m : ∀ n x, IsBytes (tab n fun k => x / 256 ^ k % 256) := fun n x z hz => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz; exact Nat.mod_lt _ (by decide)
  cases y with
  | encResp g c =>
    rw [shut, lb_encResp]
    exact Cf.xor (Cf.app (Cf.zeros _) (Cf.flatM fun _ _ => m _ _)) (Cf.flatM fun _ _ => Cf.bytesY _)
  | part G L j =>
    rw [shut, partProg, Skel.Prog.map, lb_bind H (lb_all H _).1]
    exact Cf.xor (Cf.app (Cf.zeros _) (by rw [rb_pack]; exact encP_lt _)) (Cf.flatM fun _ _ => Cf.bytesY _)
def Fine (Q : SP) (r : Res) : Prop := r.2.2 = none ∧ r.2.1.hd = Q.hd ∧ IsBytes (outOf r.1)
section
open Hon
variable {U : Setup} {Q : SP}
theorem fine_still : Fine Q (still Q) := ⟨rfl, rfl, Cf.nil⟩
theorem fine_begin (cs k own ms I M) : Fine Q (begin o U Q cs k own ms I M) := by
  refine ⟨?_, ?_, (Cf.k_begin ..).1⟩ <;> (unfold Spec.begin; split <;> rfl)
theorem fine_online (cs k t φ x sum lk) : Fine Q (Spec.online o U Q cs k t φ x sum lk) := by
  unfold Spec.online
  refine iteInduction (motive := Fine Q) (fun _ => iteInduction (motive := Fine Q) (fun _ => fine_still) fun _ => ?_) fun _ =>
    iteInduction (motive := Fine Q) (fun _ => iteInduction (motive := Fine Q) (fun _ => fine_still) fun _ =>
      ⟨rfl, rfl, Cf.app (Cf.enc _) (Cf.flat fun z hz => ?_)⟩) fun _ => fine_still
  · split <;> exact ⟨rfl, rfl, Cf.app (Cf.enc _) Cf.nil⟩
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
    have b := shut_bytes o.H Q.out Q.share.sec φ.I y
    generalize evalH o.H (shut Q.out Q.share.sec φ.I y) = v at b
    unfold sent
    split
    · split
      · exact b
      · exact fun x m => b x (List.mem_of_mem_take m)
    · exact b
theorem fine_free (t φ g b x) : Fine Q (free o Q t φ g b x) := by
  unfold Spec.free
  refine iteInduction (motive := Fine Q) (fun _ => ⟨rfl, rfl, Cf.nil⟩) fun _ => iteInduction (motive := Fine Q) (fun _ => fine_still) fun _ =>
    iteInduction (motive := Fine Q) (fun _ => ⟨rfl, rfl, Cf.app (Cf.enc _) (Cf.flat fun z hz => ?_)⟩) fun _ => ⟨rfl, rfl, Cf.nil⟩
  split at hz
  · rw [List.mem_singleton.1 hz]; exact shut_bytes _ _ _ _ _
  · cases hz
theorem fine_opening (ok : (U.par Q.hd).Ok) (φ tags) : Fine Q (opening o U Q φ tags) := by
  unfold Spec.opening
  refine iteInduction (motive := Fine Q) (fun _ => fine_still) fun _ => ⟨rfl, rfl, Cf.flat fun z hz => ?_⟩
  rcases List.mem_cons.1 hz with rfl | hz
  · exact mask_bytes (((ra_nodup ok).filter _).filter _)
  · split at hz
    · rw [List.mem_singleton.1 hz]
      exact (octs_sumOf fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact octs_take _ _).2
    · cases hz
theorem fine_steps (ok : (U.par Q.hd).Ok) (rid cs k φ t r b) : Fine Q (steps o U Q rid cs k φ t r b) := by
  unfold Spec.steps
  refine iteInduction (motive := Fine Q) (fun _ => iteInduction (motive := Fine Q) (fun _ => fine_opening ok _ _) fun _ => fine_still) fun _ =>
    iteInduction (motive := Fine Q) (fun _ => ?_) fun _ => iteInduction (motive := Fine Q) (fun _ => fine_still) fun _ => ?_
  · split
    · unfold Spec.check
      refine iteInduction (motive := Fine Q) (fun _ => fine_still) fun _ => ⟨rfl, rfl, Cf.flat fun z hz => ?_⟩
      rw [List.mem_singleton.1 hz]
      refine Cf.flatM fun x _ => ?_
      split
      · exact Cf.zeros _
      · exact Cf.big _ _
    · exact fine_still
  · split
    · exact fine_online ..
    · exact fine_still
end
/-- A call of a phase writes no stored share, keeps the task, answers with bytes, and wakes no dead process. -/
theorem online_call {U : Setup} {Q : SP} (ok : (U.par Q.hd).Ok) {e : Entry} (he : e ∈ online) (inp msg : Bytes) : let r := call o U Q e inp msg
    r.2.2 = none ∧ r.2.1.hd = Q.hd ∧ IsBytes (outOf r.1) ∧ (r.2.1.dead = false → Q.dead = false) := by
  have f : Fine Q (call o U Q e inp msg) := by
    simp only [online, List.mem_cons, List.not_mem_nil, or_false] at he
    unfold Spec.call
    refine iteInduction (motive := Fine Q) (fun _ => fine_still) fun _ => ?_
    rcases he with rfl | rfl | rfl | rfl <;> dsimp only <;> split
    · exact iteInduction (motive := Fine Q) (fun _ => fine_begin ..) fun _ => fine_still
    · exact fine_still
    · exact iteInduction (motive := Fine Q) (fun _ => fine_begin ..) fun _ => fine_still
    · exact fine_still
    · exact fine_steps ok ..
    · exact fine_still
    · exact iteInduction (motive := Fine Q) (fun _ => fine_free ..) fun _ => fine_still
    · exact fine_still
  refine ⟨f.1, f.2.1, f.2.2, fun d => ?_⟩
  cases z : Q.dead with
  | false => rfl
  | true =>
    have : call o U Q e inp msg = still Q := by unfold Spec.call; exact if_pos z
    rw [this] at d
    exact z.symm.trans d
theorem entry_online (i : Place) (a : Bytes) : entryOf i a ∈ online := by
  unfold entryOf online
  repeat' split
  all_goals simp
theorem serve_some {x : PartySlots} {n : Nat} {z : Store} {i : Place} {a r r' : Bytes} (e : x n = some z) (hi : (c.who n).2 = i.val)
    (hp : a.head? = some 7 ∨ a.take 2 ∈ [[8, phNo c.I], [11, phNo c.I]]) :
    let l := marks O (code (entryOf i a)) [z.1, z.2, a.tail, if a.head? = some 7 then c.M.nat else [], [], []]
    Ev.fault ∉ l → orderly l → replies l = [(r, r')] → Gives O (c.serve (fun _ => codeMachine code) x n a) (r, upd x n (some ((stored l).getD z)), false) := by
  intro l h1 h2 h3
  obtain ⟨e1, e2, e3⟩ := events_of h1 h2 h3
  have g := (events_gives O (code (entryOf i a)) [z.1, z.2, a.tail, if a.head? = some 7 then c.M.nat else [], [], []]).map
    fun l => (heard l, upd x n (some ((stored l).getD z)), decide (wrong l ∨ a.head? ≠ some 7 ∧ a.take 2 ∉ [[8, phNo c.I], [11, phNo c.I]]))
  rw [e1, e2, decide_eq_false fun c => c.elim e3 fun c => hp.elim c.1 c.2] at g
  unfold Docket.serve
  rw [e, hi]
  exact g
theorem serve_gives (hR : Refines code room Rep) (hL : Laid code Rep) (hO : Tied O o) {x : PartySlots} {n : Nat} {P : Option SP} {i : Place} {a : Bytes}
    (h : Sat (Rep W (setup W hW) o) o (setup W hW) P (x n)) (hi : (c.who n).2 = i.val) (hM : s.M = c.M.nat) (ha : IsBytes a)
    (hp : a.head? = some 7 ∨ a.take 2 ∈ [[8, phNo c.I], [11, phNo c.I]]) :
    let r := serveS o (setup W hW) s P i a
    ∃ y, Gives O (c.serve (fun _ => codeMachine code) x n a) (r.1, upd x n y, false) ∧ IsBytes r.1 ∧ Sat (Rep W (setup W hW) o) o (setup W hW) r.2 y := by
  have he := entry_online i a
  have bt : IsBytes a.tail := fun y m => ha y (List.mem_of_mem_tail m)
  have bm : IsBytes (if a.head? = some 7 then c.M.nat else []) := by
    split
    · exact st_isBytes_nat _
    · exact Hon.Cf.nil
  have k := fun z => hR.call W hW O o hO (entryOf i a) (by
    simp only [online, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with e | e | e | e <;> rw [e] <;> simp) _ _ z bt bm
  cases P with
  | some Q =>
    obtain ⟨ok, z, e, rp, h4⟩ := h
    have f := online_call (o := o) ok he a.tail (if a.head? = some 7 then c.M.nat else [])
    have A := (k z).2 Q rp
    have rl := A.reply
    rw [f.1] at rl
    simp only [serveS, hM]
    exact ⟨_, serve_some e hi hp A.fault A.order rl, f.2.2.1, by rw [f.2.1]; exact ok, _, rfl, A.next, fun d =>
      hL.stays W _ O o hO _ he _ _ Q z bt bm rp (h4 (f.2.2.2 d)) d⟩
  | none =>
    cases e : x n with
    | none =>
      refine ⟨none, ?_, Hon.Cf.nil, nofun⟩
      have u : upd x n none = x := funext fun j => by
        unfold upd; split
        · next c => rw [c, e]
        · rfl
      unfold Docket.serve
      rw [e, u]
      exact rfl
    | some z =>
      rcases h z e with rp | ⟨Q, rp, mu⟩
      · have A := (k z).1 rp
        exact ⟨_, serve_some e hi hp A.fault A.order A.reply, Hon.Cf.nil, fun _ y => .inl (Option.some.inj y ▸ A.next)⟩
      · have A := (k z).2 Q rp
        rw [mu _ he] at A
        exact ⟨_, serve_some e hi hp A.fault A.order A.reply, Hon.Cf.nil, fun _ y => .inr ⟨Q, Option.some.inj y ▸ A.next, mu⟩⟩
theorem serve_budget (hR : Refines code room Rep) (x : PartySlots) (n : Nat) (a : Bytes) : (c.serve (fun _ => codeMachine code) x n a).Budget (fun _ => 1) (2 ^ 31) := by
  unfold Docket.serve
  split
  · trivial
  · obtain ⟨_, h1, h2⟩ := hR.cost_le (if a.head? = some 8 then .phase else if a.head? ≠ some 7 then .free
      else if (c.who n).2 ∈ asked a.tail then .begin else .assist)
    exact Orc.budget_map ((events_budget _ _ h2).mono h1) _
end Threshold.Moulin.Out
