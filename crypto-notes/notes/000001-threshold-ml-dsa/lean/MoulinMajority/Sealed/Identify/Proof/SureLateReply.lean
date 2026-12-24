import MoulinMajority.Sealed.Identify.Proof.SureLateBase
/-! # A reply at a fixed table -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash ev_due ev_seeds ev_close wants_hash wants_due wants_tag wants_check eval_inner eval_send eval_asked)
open MoulinMajority.Sessions (Need Out Memory hear send proceed)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ} {γ : Type}
theorem World.keyed (w : World D) : Sealed.Seen.Keyed w.K w.st := fun _ _ => rfl
/-- What process a of party j says and becomes after its inner step gave y. -/
def replied (w : World D) (j : Party G) (a : Proc G) (y : Out G) : Option (Word G × Proc G) := match y.1 with
  | .sent b => let last := j ∉ a.t.signers ∧ commits a.memory
    some (closed w .view a.th (taggers a.t a.depth) last j (a.bytes j D b (seeds w j a.source a.first) y.2), { a with live := ¬ last })
  | .complaint i => some (.complaint i, { a with live := false })
  | _ => some (.nothing, if ready a.memory then a else { a with live := false })
/-- A reply whose hash and sum pass reaches the inner step. -/
theorem took_reply {armed j} {a : Proc G} {r handed tags sum list} (live : a.live) (waits : a.waits)
    (hl : list j = w.o (.inr (.hash (.part handed tags sum))))
    (hsum : sum = if a.depth = 1 then none else some (dueAt w.o w.K .view a.th (taggers a.t a.depth) j)) (hr : r.request.1 = []) {th' : Dig}
    (eth : w.o (.inr (.hash (.view a.th r (only (taggers a.t a.depth) list)))) = th') {y : Out G × Memory G}
    (ey : eval (needsAt w.o j (w.st j) a.rid a.th th') (Sessions.step (V := V) D.level j (w.st j).1 (eval (wants w.o j (w.st j)) (a.coins j r.sid)) a.memory 0
      (.inr (.reply r handed tags))) = y) :
    took w armed j a (.reply r handed tags sum list) = replied w j { a with th := th', past := r :: a.past, memory := y.2 } y.1 := by
  have e := (eval_inner a (w.st j) (w.st j).1 (eval (wants w.o j (w.st j)) (a.coins j r.sid)) a.th th' 0 (.inr (.reply r handed tags))).trans ey
  have go : eval (wants w.o j (w.st j)) (a.reply j D (w.st j).1 r handed tags sum list) = eval (wants w.o j (w.st j)) (
      let a' := { a with th := th', past := r :: a.past, memory := y.2 }
      match y.1.1 with
      | .sent b => do
        let last := j ∉ a'.t.signers ∧ commits a'.memory
        let z ← want (.close .view th' (taggers a'.t a'.depth) last (a'.bytes j D b (← want (.seeds a'.source a'.first)) y.1.2))
        pure (some (.sealed z, { a' with live := ¬ last }))
      | .complaint j => a'.drop (.complaint j)
      | _ => if ready a'.memory then pure (some (.nothing, a')) else a'.drop .nothing) := by
    unfold Proc.reply
    by_cases hd : a.depth = 1
    · rw [if_pos hd] at hsum
      simp only [eval_bind, ev_hash, wants_hash, hl, ne_eq, not_true, if_false, hd, if_true, hsum, eval_pure, Option.isNone_none, hr, or_self]
      rw [eth, e]; rfl
    · rw [if_neg hd] at hsum
      simp only [eval_bind, ev_hash, wants_hash, hl, ne_eq, not_true, if_false, hd, hsum, Option.elim_some, ev_due, wants_due w.keyed, decide_true, hr, or_self]
      rw [eth, e]; rfl
  rw [took, Proc.take, if_neg (not_not.2 live)]
  rw [if_pos waits, go]
  unfold replied
  rcases y with ⟨⟨_ | _ | _ | _, u⟩, mem⟩
  · dsimp only; split_ifs <;> rfl
  · rfl
  · rfl
  · dsimp only; split_ifs <;> rfl
section
variable {O Q : Type} {R : Q → Type} (n : (x : Need G) → x.Ans) (t : Task G) (late : Bool)
/-- If the own entry and the tags of honest parties pass, the run goes on or complains about a corrupt party. -/
theorem hear_cases (a : Run G O O Q R β) {r handed tags k s b} (hw : a.wait = some k) (hl : a.log.head? = some (s, b)) (l) (e : l = if s.spread then handed false else r.list)
    (own : s.lists → l a.party = b.entry a.party)
    (ok : ∀ j ∈ s.echo.erase a.party, j ∉ G.corrupt → n (.check t j late a.transcript.past (l j) (tags j)) = true) :
    eval n (hear t late a r handed tags) = some (.inr (k r l)) ∨
      ∃ i ∈ s.echo.erase a.party ∩ G.corrupt, eval n (hear t late a r handed tags) = some (.inl (.complaint i)) := by
  unfold hear; rw [hw, hl]; dsimp only
  rw [eval_bind, eval_each, eval_pure, ← e, if_neg (fun u => u.2 (own u.1))]
  rcases hm : ((s.echo.erase a.party).filter fun j => eval n (call (Need.check t j late a.transcript.past (l j) (tags j))) = false).min with _ | i
  · exact .inl rfl
  · obtain ⟨m, u⟩ := mem_filter.1 (mem_of_min hm)
    refine .inr ⟨i, mem_inter.2 ⟨m, by_contra fun c => ?_⟩, rfl⟩
    have := ok i m c
    simp only [Hop.eval_call] at u; rw [this] at u; cases u
theorem served_run (g : Oracles) (p : PostCommit G β) : (Witness.servedW g p).2 = p.run g := by
  induction p with
  | ask x k ih => exact ih _
  | _ => rfl
theorem eval_proceed (a : Phase G) (p) : eval n (proceed t a p) = eval n (send t true a (p.run fun z => n (.ora z))) := by
  rw [proceed, eval_bind, eval_asked, served_run]
end
theorem needs_ora (j rid old new z) : needsAt w.o j (w.st j) rid old new (.ora z) = w.o (.inl z) := rfl
theorem needs_tag (j rid old new t e late past x) : needsAt w.o j (w.st j) rid old new (.tag t e late past x) = echoAt w.o w.K j e new x := wants_tag w.keyed ..
theorem needs_check (j rid old new t e late past x y) : needsAt w.o j (w.st j) rid old new (.check t e late past x y) = decide (y = echoAt w.o w.K e j old x) :=
  wants_check w.keyed ..
/-- The steps p from the run a, with tags on the hash new. -/
theorem proceed_at (j rid old new t) (a : Phase G) (p) : eval (needsAt w.o j (w.st j) rid old new) (proceed t a p) = match p.run (ora w) with
    | .send s k => ((.sent (s.body a.own), if a.party ∈ s.echo then fun e => echoAt w.o w.K j e new ((s.body a.own).entry e) else 0),
        { a with wait := some k, log := (s, s.body a.own) :: a.log })
    | .done y => ((.quiet, 0), { a with result := some y })
    | _ => ((.quiet, 0), a) := by
  rw [eval_proceed]
  change eval _ (send t true a (p.run (ora w))) = _
  cases p.run (ora w) with
  | send s k => rw [eval_send]; simp only [needs_tag]
  | _ => rfl
end MoulinMajority.Sealed.Identify.Sure
