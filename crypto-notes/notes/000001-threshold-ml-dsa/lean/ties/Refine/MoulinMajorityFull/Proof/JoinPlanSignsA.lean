import Refine.MoulinMajorityFull.Proof.JoinSettleLocal
import Refine.MoulinMajorityFull.Proof.JoinSettleSend
import Refine.MoulinMajorityFull.Proof.RelaySteps
import Refine.MoulinMajorityFull.Proof.StartEval
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} {X : Tables} {K : Kem}

def tested (κ f : ℕ) : Prop := κ = 2 ∧ f = 19 ∨ κ = 5 ∧ (f = 3 ∨ f = 5)
def spanAt (t : MoulinMajority.Task G) (κ f lv tr : ℕ) : ℕ × ℕ :=
  if κ = 2 then (t.groups 2816, 0) else if f = 3 then (0, t.groups (1536 * tr)) else (lv, 0)
def liveAfter (lv : ℕ) : Step → ℕ | .testValue y => (List.range 32).countP (y · ≠ none) | _ => lv
def Fitted (t : MoulinMajority.Task G) (l : Party G → Vals) : Prop := (fit G.point t.parties t.f l).isSome
def Goes (Q : γ → Prop) (t : MoulinMajority.Task G) (i : Party G) (κ tr : ℕ) : ℕ → ℕ → Prop → PostCommit G γ → Prop
  | f, _, ok, .fail => tested κ f → ¬ ok
  | f, _, ok, .done b => tested κ f ∧ ok ∧ Q b
  | f, lv, ok, .ask x k => match x, k with
    | .offsets .., k => ∀ y, (∀ τ, 32 ≤ τ → y τ = none) → Goes Q t i κ tr f lv ok (k y)
    | .store .., _ => False
    | _, k => ∀ y, Goes Q t i κ tr f lv ok (k y)
  | f, lv, ok, .send s k => κ = 5 ∧ f = 5 ∧ ok ∨ f < (if κ = 2 then 19 else 5) ∧ (¬ (κ = 5 ∧ f = 3) → liveAfter lv s.step = lv) ∧
      (κ = 5 → liveAfter lv s.step ≤ 32) ∧
      (tested κ (f + 1) → s.spread = false ∧ ∀ o, cut (spanAt t κ (f + 1) (liveAfter lv s.step) tr) ((s.body o).entry i) = (s.body o).entry i) ∧
      ∀ r l, Goes Q t i κ tr (f + 1) (liveAfter lv s.step) (Fitted t l) (k r l)

theorem send_next (keep : OutputShares) (sv : (x : Ask) → Run G x.Ans) (s : Outgoing G OutputShares)
    (k : Broadcast G → (Party G → Vals) → PostCommit G γ) (rest : Last γ → Run G β) (H : Here G) (L : Line) (msg : Bytes)
    (hm : EndsP X ((H.staged s.step).message (s.body keep)) L (.ok msg) L) :
    let H1 : Here G := H.staged s.step
    let H2 : Here G := { H1 with l := { H1.l with last := s.body keep }, echo := s.echo, lists := s.lists, spread := s.spread }
    next X (Run.prog (late K keep sv (.send s k) >>= rest) H) L =
      if lastOf H1.l = true then next X (Run.prog (rest (.last msg)) H2) L
      else .wait (if H1.Sends then some msg else none) (fun got => Run.prog (Here.answer K (s.step matches .commit) got >>=
        Here.onward (fun r l => late K keep sv (k r l)) >>= rest) H2) L := by
  intro H1 H2
  have hmsg : EndsR X (lift (H1.message (s.body keep)) : Run G Bytes) H L (.ok (msg, H)) L := endsR_lift (X := X) hm
  have hset : next X (Run.prog (set H2 : Run G PUnit) H) L = .done (.ok (⟨⟩, H2)) L := (endsR_set (X := X) H H2 L).2
  rw [late_send_eq, next_run_bind, next_run_bind, Here.send_eq]
  rw [next_run_bind, (endsR_get (X := X) H L).2]
  dsimp only
  rw [next_run_bind]; erw [hmsg.2]
  dsimp only
  rw [next_run_bind]; erw [hset]
  simp only [H1, H2]
  by_cases hc : lastOf (H.staged s.step).l = true
  · rw [if_pos, if_pos]
    · rfl
    all_goals exact hc
  · rw [if_neg]
    · conv_rhs => rw [if_neg hc]
      rw [next_run_bind, next_trade]
      dsimp only
      congr 1
      funext r
      simp only [Run.prog, StateT.run_bind, ExceptT.run_bind]
      rw [pure_bind]
      congr 1
      congr 1
      cases r with
      | none => rfl
      | some x => obtain ⟨c, p, n⟩ := x; rfl
    · exact hc
theorem answer_some (lock : Bool) (go : Broadcast G → (Party G → Vals) → Run G (Last γ)) (rest : Last γ → Run G β) (c p : Bytes) (φ : ℕ) :
    Here.answer K lock (some (c, p, φ)) >>= Here.onward go >>= rest = Here.take K c p >>= fun y => go y.1 y.2 >>= rest := by
  simp only [Here.answer, bind_map_left, LawfulMonad.bind_assoc]; rfl
theorem serve_some (d : Duty G) (keep : OutputShares) (x : Ask) (hx : ∀ key sh, x ≠ .store key sh) (H : Here G) (L : Line) :
    ∃ y, EndsR X (serve d keep x) H L (.ok (y, H)) L ∧ match x, y with | .offsets .., y => ∀ τ, 32 ≤ τ → y τ = none | _, _ => True := by
  refine ⟨_, serve_ends X d keep ⟨[], [], [], [], [], 0⟩ ⟨H.l.party, ⟨H.l.task, []⟩, (0, keep), [], none, none⟩ x hx H L, ?_⟩
  cases x <;> try trivial
  intro τ h
  simp only [State.serve, ev_map]
  exact dif_neg (by omega)
theorem liveOf_eq (t : MoulinMajority.Task G) (j : Party G) {lv : ℕ} (h : lv ≤ 32) {m : Bytes}
    (e : m.length = Form.size [(false, lv)] + 32 * (t.partyList.erase j).length) : liveOf t j m = lv := by
  unfold liveOf
  rw [e, (List.find?_eq_some_iff_getElem (b := lv)).2 ⟨by simp, lv, by simp; omega, by simp, fun n hn => by
    simp [Form.size, width]; omega⟩]
  rfl
theorem others_pos (hG : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (j : Party G) : 0 < (t.partyList.erase j).length := by
  have h3 : 3 ≤ #t.parties := by
    rcases (hG.2 t.committee).2.2 with e | e
    · obtain ⟨a, ha⟩ := ht.2.1; have := ht.1 ha; rw [e] at this; cases this
    · exact e.1.trans ht.2.2.1
  have : t.partyList.length = #t.parties := length_sort _
  have := List.le_length_erase (a := j) (l := t.partyList)
  omega
end Refine.MoulinMajorityFull.Send
