import MoulinMajority.Counted.Proof.Coordinator.EndLow
open MoulinMajority.Approvals MoulinMajority.ByteBlame MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common MoulinMajority.Counted.Programs
open MoulinMajority.OnBytes (Log)
open MoulinMajority.ByteBlame (Holds)
variable {G : Setup} {α β γ : Type} (k : Kit G)

section
variable {m : Type → Type 1} [Monad m] [LawfulMonad m]
theorem fold_succ {n : ℕ} (f : Fin (n + 1) → m α) (a : α) : ∀ (l : List (Fin n)) (t : Fin n → α),
    (l.map Fin.succ).foldlM (fun y j => update y j <$> f j) (Fin.cons a t) =
      (Fin.cons a · : _ → Fin (n + 1) → α) <$> l.foldlM (fun y j => update y j <$> f j.succ) t
  | [], t => by simp
  | j :: l, t => by
    simp only [List.map_cons, List.foldlM_cons, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun b => by rw [← Fin.cons_update]; exact fold_succ f a l _)
theorem each_fold : ∀ (n : ℕ) (f : Fin n → m α) (y : Fin n → α), each n f = (List.finRange n).foldlM (fun y j => update y j <$> f j) y
  | 0, f, y => by simp [each, Subsingleton.elim y Fin.elim0]
  | n + 1, f, y => by
    rw [each, List.finRange_succ, List.foldlM_cons, bind_map_left]
    refine congrArg _ (funext fun a => ?_)
    rw [each_fold n _ (Fin.tail y), bind_pure_comp, ← fold_succ]
    congr; conv_rhs => rw [← Fin.cons_self_tail y, Fin.update_cons_zero]
theorem fold_filter {ι : Type} [DecidableEq ι] (p : ι → Prop) [DecidablePred p] (f : ι → m α) (d : α) : ∀ (l : List ι) (y : ι → α),
    l.Nodup → (∀ j ∈ l, y j = d) → l.foldlM (fun y j => update y j <$> if p j then f j else pure d) y =
      (l.filter (p ·)).foldlM (fun y j => update y j <$> f j) y
  | [], _, _, _ => rfl
  | j :: l, y, h, e => by
    have h := List.nodup_cons.1 h
    by_cases q : p j
    · simp only [List.foldlM_cons, q, if_true, List.filter_cons, decide_true, bind_map_left]
      exact congrArg _ (funext fun b => fold_filter p f d l _ h.2 fun i hi => by
        rw [update_of_ne (by rintro rfl; exact h.1 hi)]; exact e i (by simp [hi]))
    · simp only [List.foldlM_cons, q, if_false, List.filter_cons, decide_false, map_pure, pure_bind, Bool.false_eq_true]
      rw [← e j (by simp), update_eq_self, e j (by simp)]
      exact fold_filter p f d l _ h.2 fun i hi => e i (by simp [hi])
theorem each_on {n : ℕ} (s : Finset (Fin n)) (f : Fin n → m α) (d : α) {L : List (Fin n)} (h : L.Pairwise (· < ·)) (e : ∀ j, j ∈ L ↔ j ∈ s) :
    (each n fun j => if j ∈ s then f j else pure d) = L.foldlM (fun y j => update y j <$> f j) fun _ => d := by
  rw [each_fold n _ fun _ => d, fold_filter (· ∈ s) f d _ _ (List.nodup_finRange n) fun _ _ => rfl]
  congr 1
  exact List.Pairwise.eq_of_mem_iff ((List.pairwise_lt_finRange n).filter _) h fun j => by simp [e]
end

abbrev Lo (G : Setup) := Prog (ByteMove G) ByteMove.Reply
abbrev Down (G : Setup) := Prog (Approvals.Call G) Approvals.Reply
def noted (x : ByteMove G) (y : x.Reply) (s : Log G) : Log G :=
  { s.after k (.inr x) y with
    cut := s.cut ∪ univ.filter fun j => ∃ c ∈ s.dead, Holds [c] x ∧ s.parties[c]? = some j
    odd := s.odd || decide (OnBytes.Rare x y) }
def logged (x : ByteMove G) (s : Log G) : Down G (x.Reply × Log G) := .ask (.inr x) fun y => .ret (y, noted k x y s)
variable (f : CoordinatorProg G β → Log G → Down G α)
theorem upTo_low (q : Lo G γ) (m : ByteBlame.CoordRuns G) (g : γ × ByteBlame.CoordRuns G → CoordinatorProg G β) : ∀ s, upTo k f ((onLow q m).bind g) s =
    (q.serve (logged k) s).bind fun r => upTo k f (g (r.1, m)) r.2 := by
  induction q with
  | ret a => exact fun _ => rfl
  | draw p h ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x h ih => exact fun s => congrArg _ (funext fun y => ih y _)

inductive Hand (G : Setup)
  | start (task : Bytes) | reply (c : Party G → ℕ) (v : ByteBlame.View G) | stop (c : Party G → ℕ) | wave (c : Party G → ℕ) (d : Bytes)
def Hand.move : Hand G → Party G → ByteMove G
  | start d, j => .start j d | reply c v, j => .reply (c j) v.common (v.own j) | stop c, j => .abort (c j) | wave c d, j => .sign (c j) d
def Hand.ask : Hand G → Party G → Lo G (Option Bytes)
  | start d, j => call (ByteMove.start j d) | reply c v, j => call (ByteMove.reply (c j) v.common (v.own j))
  | stop c, j => call (ByteMove.abort (c j)) | wave c d, j => call (ByteMove.sign (c j) d)
def handOne (x : ByteMove G) : ByteBlame.Coordinator G (Option Bytes × ℕ) := do
  let c ← count
  let w : Option Bytes ← match x with
    | .start i d => ByteBlame.move (.start i d) | .reply e a b => ByteBlame.move (.reply e a b) | .abort e => ByteBlame.move (.abort e)
    | .sign e d => ByteBlame.move (.sign e d) | _ => pure none
  let c' ← count
  modify fun s => (s.1 ++ List.Ico c c', s.2)
  pure (w, c)
abbrev Heard (G : Setup) := Party G → Option Bytes × ℕ
def sends (t : Task G) (x : Party G → ByteMove G) : ByteBlame.Coordinator G (Heard G) :=
  each G.n fun j => if j ∈ t.parties \ G.corrupt then handOne (x j) else pure (none, 0)
def wordsOf (a : ByteBlame.CorruptReply G) (y : Heard G) (j : Party G) : Option Bytes := if j ∈ a.mute then none else if j ∈ G.corrupt then a.said j else (y j).1
def missing (t : Task G) (opens : Bool) (y : Heard G) (a : ByteBlame.CorruptReply G) (s : ByteBlame.CoordRuns G) : ByteBlame.CoordRuns G :=
  (s.1, s.2 ∪ a.mute ∪ {j ∈ t.parties | opens ∧ (y j).1 = none})
theorem gather_eq (l : Link G) (v : ByteBlame.View G) (opens : Bool) (x : Party G → ByteMove G) : ByteBlame.gather l v opens x = (do
    let y ← sends l.task x; let a ← ByteBlame.askCorrupt { v with said := fun j => (y j).1 }
    modify (missing l.task opens y a); pure (wordsOf a y, fun j => (y j).2)) := rfl
abbrev Round (G : Setup) := Heard G × ByteBlame.CoordRuns G × Log G
def handLow (x : Hand G) (z : Round G) (j : Party G) : Down G (Round G) := (fun r => (update z.1 j (r.1, z.2.2.parties.length),
  (z.2.1.1 ++ List.Ico z.2.2.parties.length r.2.parties.length, z.2.1.2), r.2)) <$> (x.ask j).serve (logged k) z.2.2
def honest (t : Task G) : List (Party G) := t.partyList.filter (· ∉ G.corrupt)
def sendLow (t : Task G) (x : Hand G) (m : ByteBlame.CoordRuns G) (s : Log G) : Down G (Round G) :=
  (honest t).foldlM (handLow k x) (fun _ => (none, 0), m, s)
theorem upTo_fold (x : Hand G) (g : Heard G × ByteBlame.CoordRuns G → CoordinatorProg G β) : ∀ (L : List (Party G)) (z : Round G),
    upTo k f ((L.foldlM (fun y j => update y j <$> handOne (x.move j)) z.1 z.2.1).bind g) z.2.2 =
      (L.foldlM (handLow k x) z).bind fun r => upTo k f (g (r.1, r.2.1)) r.2.2
  | [], _ => rfl
  | j :: L, z => by
    cases x <;> exact congrArg (Prog.ask _) (funext fun y => upTo_fold _ g L (_, _, _))
theorem upTo_sends (t : Task G) (x : Hand G) (g : Heard G × ByteBlame.CoordRuns G → CoordinatorProg G β) (m s) :
    upTo k f ((sends t x.move m).bind g) s = (sendLow k t x m s).bind fun r => upTo k f (g (r.1, r.2.1)) r.2.2 := by
  rw [sends, each_on (t.parties \ G.corrupt) _ _ (L := honest t) ((sortedLT_sort t.parties).pairwise.filter _) fun j => by simp [honest, Task.partyList]]
  exact upTo_fold k f x g _ (_, m, s)
end MoulinMajority.Counted.Cheaters.Coordinator
