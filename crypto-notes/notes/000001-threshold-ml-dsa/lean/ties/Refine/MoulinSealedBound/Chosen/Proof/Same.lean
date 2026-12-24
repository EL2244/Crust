import MoulinMajority.Sealed.OnBytes.Process
import Common.Hops.Proof.Eval
/-! # After its start a batch reads no nonce or secret of another party -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes
open MoulinMajority.Sessions (Need Shares)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {g g' : (x : Want G) → x.Ans}

def Mild : Want G → Prop | .pub (.nonce ..) | .pub (.secret ..) => False | _ => True
/-- The program has one value under both answers. -/
structure Same (g g' : (x : Want G) → x.Ans) (p : Steps G α) : Prop where out : Hop.eval g p = Hop.eval g' p
theorem Same.ret (a : α) : Same g g' (pure a) := ⟨rfl⟩
theorem Same.bind {p : Steps G α} {f : α → Steps G β} (h : Same g g' p) (h' : ∀ a, Same g g' (f a)) : Same g g' (p >>= f) :=
  ⟨by rw [Hop.eval_bind, Hop.eval_bind, h.1, (h' _).1]⟩
theorem Same.map {p : Steps G α} (f : α → β) (h : Same g g' p) : Same g g' (f <$> p) := h.bind fun _ => .ret _
theorem Same.each {n : ℕ} {f : Fin n → Steps G α} (h : ∀ j, Same g g' (f j)) : Same g g' (each n f) :=
  ⟨by rw [Hop.eval_each, Hop.eval_each]; exact funext fun j => (h j).1⟩
theorem Same.via {Z : Type} {W : Z → Type} (p : Prog Z W α) {r : (z : Z) → Steps G (W z)} (h : ∀ z, Same g g' (r z)) : Same g g' (p.via r) :=
  ⟨by rw [Hop.eval_via, Hop.eval_via]; exact congrArg (Hop.eval · p) (funext fun z => (h z).1)⟩
variable (e : ∀ x, Mild x → g x = g' x)
theorem same_want (e : ∀ x, Mild x → g x = g' x) (x : Want G) (h : Mild x := by trivial) : Same g g' (want x) := ⟨e x h⟩
theorem same_mapM {f : α → Steps G β} (h : ∀ a, Same g g' (f a)) (l : List α) : Same g g' (l.mapM f) := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .ret _
include e
theorem same_needs (i : Party G) (D : Sealed.OnBytes.Form G V) (rid old f) (x : Need G) : Same g g' (needs i D rid old f x) := by
  rcases x with _ | ⟨_, _, _ | _⟩ | _ | _
  exacts [same_want e _, (same_want e _).bind fun _ => same_want e _, (same_want e _).bind fun _ => same_want e _, .ret _, same_want e _]
variable (a : Proc G) (i : Party G) (D : Sealed.OnBytes.Form G V) (l : Shares G)
theorem same_inner (c old new k x) : Same g g' (a.inner i D l c old new k x) := by
  refine (Same.via _ (same_needs e i D _ _ _)).bind fun y => ?_
  dsimp only
  split
  · split
    exacts [Same.bind (Same.each fun _ => by exact same_want e (.tag ..)) fun _ => .ret _, (Same.ret _).bind fun _ => .ret _]
  · exact (Same.ret _).bind fun _ => .ret _
theorem same_coins (salt) : Same g g' (a.coins i salt) := by
  unfold Proc.coins; split
  exacts [(same_want e _).bind fun _ => Same.map _ (Same.each fun _ => by exact Same.map _ (same_want e (.pub _))), .ret _]
theorem same_take (armed x) : Same g g' (a.take i D l armed x) := by
  unfold Proc.take
  split
  · exact .ret _
  cases x with
  | first nonces list =>
    dsimp only; split
    swap; · exact .ret _
    refine (same_want e _).bind fun _ => ?_
    split
    · exact .ret _
    exact (same_want e _).bind fun _ => (same_want e _).bind fun _ => (same_inner e ..).bind fun _ => (same_want e _).bind fun _ =>
      Same.bind (same_mapM (fun _ => by exact same_want e (.pub _)) _) fun _ =>
      Same.bind (same_mapM (fun _ => (same_want e (.runKey ..)).bind fun _ => by exact same_want e (.pub _)) _) fun _ => .ret _
  | reply r handed tags sum list own =>
    dsimp only; split
    swap; · exact .ret _
    refine (same_want e _).bind fun _ => ?_
    split
    · exact .ret _
    have rest (b : Bool) : Same g g' (if ¬ b ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r { list with of := only (taggers a.t a.depth) list }))
        let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
        let a := { a with th := th, past := r :: a.past, memory := y.2 }
        match y.1.1 with
        | .sent b => do
          let last := i ∉ a.t.signers ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing) := by
      split
      · exact .ret _
      refine (same_want e _).bind fun _ => (same_coins e ..).bind fun _ => (same_inner e ..).bind fun y => ?_
      dsimp only
      split
      · exact (same_want e _).bind fun _ => (same_want e _).bind fun _ => .ret _
      · exact .ret _
      · split <;> exact .ret _
    dsimp only
    split
    · exact (Same.ret _).bind rest
    · cases sum
      exacts [(Same.ret false).bind rest, (same_want e _).bind rest]
  | handed marks =>
    dsimp only; split
    exacts [Same.bind (same_mapM (fun _ => by exact same_want e (.expects ..)) _) fun _ => .ret _, .ret _]
  | stop =>
    dsimp only; split
    swap; · exact .ret _
    unfold Proc.stop; split
    exacts [.ret _, (same_want e _).bind fun _ => Same.bind (same_mapM (fun _ => by exact same_want e (.runKey ..)) _) fun _ => (same_want e _).bind fun _ => .ret _]
  | sign k r =>
    dsimp only; split
    swap; · exact .ret _
    unfold Proc.sign; split
    exacts [(same_want e _).bind fun _ => (same_inner e ..).bind fun _ => .ret _, .ret _]
  | online k x tags =>
    dsimp only; unfold Proc.online; split
    swap; · exact .ret _
    split
    exacts [(same_want e _).bind fun _ => (same_inner e ..).bind fun _ => .ret _, .ret _]
  | drop => dsimp only; split <;> exact .ret _
  | spoil k => exact .ret _
  | pass => exact .ret _
theorem same_reads (y) : Same g g' (a.reads i D l y) := by
  cases y with
  | reply y =>
    simp only [Proc.reads]
    split_ifs
    all_goals first | exact .ret _ | exact (same_want e _).bind fun _ => .ret _
  | _ => exact .ret _
end Refine.MoulinSealedBound.Chosen
