import Refine.Nunatak.Statement.Signer
import Common.Tools.Law
/-! # The engine's programs draw nothing, and read the seeds at the batch's name and the old names alone -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange
open _root_.Nunatak.Engine
open nunatak (Abort)

theorem noDraw_bind {Z α β : Type} {V : Z → Type} {p : Prog Z V α} {f : α → Prog Z V β} (h : NoDraw p) (hf : ∀ a, NoDraw (f a)) :
    NoDraw (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw => exact h.elim
  | ask x k ih => exact fun r => ih r (h r)
theorem noDraw_pure {Z α : Type} {V : Z → Type} (a : α) : NoDraw (pure a : Prog Z V α) := trivial
theorem noDraw_map {Z α β : Type} {V : Z → Type} {p : Prog Z V α} (f : α → β) (h : NoDraw p) : NoDraw (f <$> p) := by
  rw [← bind_pure_comp]; exact noDraw_bind h fun _ => trivial
theorem noDraw_ask (x : Call gfField etaMac) : NoDraw (ask' x) := fun _ => trivial
theorem noDraw_weights (x) : NoDraw (weightsOf (F := gfField) (M := etaMac) x) := noDraw_bind (noDraw_ask _) fun _ => trivial
section
variable (I : In) (P : Got) (st : St)
theorem noDraw_digests : NoDraw (I.digests P) := by
  unfold Inputs.digests; split
  · trivial
  · repeat first | exact noDraw_pure _ | refine noDraw_bind (noDraw_ask _) fun _ => ?_
theorem noDraw_coins (gs) : NoDraw (I.dealerCoins gs) := by
  unfold Inputs.dealerCoins
  repeat first | exact noDraw_pure _ | refine noDraw_bind (noDraw_ask _) fun _ => ?_ | refine noDraw_bind (noDraw_bind (noDraw_ask _) fun _ => trivial) fun _ => ?_
theorem noDraw_first : NoDraw (I.firstPart P st) :=
  noDraw_bind (noDraw_digests I P) fun _ => noDraw_bind (noDraw_coins I _) fun _ => trivial
theorem noDraw_level (i) : NoDraw (I.myLevel P st i) := noDraw_bind (noDraw_weights _) fun _ => trivial
theorem noDraw_passes (l) : NoDraw (I.otherPasses P st l) := noDraw_bind (noDraw_weights _) fun _ => trivial
theorem noDraw_accepts (b) : NoDraw (I.accepts P st b) := by
  refine noDraw_bind (noDraw_digests I P) fun _ => noDraw_bind (noDraw_first I P st) fun _ => ?_
  dsimp only
  repeat' first | exact noDraw_pure _ | exact noDraw_ask _ | exact noDraw_passes .. | refine noDraw_bind ?_ fun _ => ?_ | split
theorem noDraw_next : NoDraw (I.nextBody P st) := by
  refine noDraw_bind (noDraw_digests I P) fun _ => ?_
  dsimp only
  repeat' first
    | exact noDraw_pure _ | exact noDraw_ask _ | exact noDraw_map _ (noDraw_first ..) | exact noDraw_map _ (noDraw_level ..)
    | refine noDraw_bind ?_ fun _ => ?_ | split
theorem noDraw_send : NoDraw (I.send P st) := noDraw_bind (noDraw_next I P st) fun _ => trivial
theorem noDraw_take (b) : NoDraw (I.take P st b) := by
  refine noDraw_bind (noDraw_accepts I P st b) fun _ => ?_
  repeat' first | exact noDraw_pure _ | exact noDraw_send .. | refine noDraw_bind ?_ fun _ => ?_ | split | dsimp only
end
theorem noDraw_dealer (A rq s) (a b : Sid → Seed gfField etaMac) (x y) : NoDraw (dealer A rq s a b x y) := by
  unfold dealer proveFS
  repeat' first | exact noDraw_pure _ | exact noDraw_ask _ | exact noDraw_weights _ | refine noDraw_bind ?_ fun _ => ?_ | dsimp only
theorem val_bind {α β : Type} (g : Replies) (p : Ask gfField etaMac α) (f : α → Ask gfField etaMac β) :
    val g (p >>= f) = val g (f (val g p)) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask x k ih => exact ih _

/-- Two seed functions agree at the name s and at the old names of the plan. -/
def Agree (p : Plan) (s : Sid) (a b : Sid → Seed gfField etaMac) : Prop := a s = b s ∧ ∀ o ∈ p.old, a o.1 = b o.1
theorem Agree.piece {p s a b} (h : Agree p s a b) : noncePiece a s p = noncePiece b s p := by
  funext j
  unfold noncePiece
  split
  · rw [h.1]
  · rename_i s' n e
    unfold Plan.oldAt at e
    split at e
    · cases e
    · rw [h.2 _ (List.mem_of_getElem? e)]
theorem local_dealer {A rq s a a' b b'} (h : Agree rq.plan s a a') (h' : Agree rq.plan s b b') (x y) :
    dealer A rq s a b x y = dealer A rq s a' b' x y := by
  have c : dealerCoord A rq s a b = dealerCoord A rq s a' b' := by
    funext side k i; cases side <;> simp only [dealerCoord, h.1, h'.1, h.piece, h'.piece]
  have d : dealtHalves A rq s a b = dealtHalves A rq s a' b' := by unfold dealtHalves; rw [c]
  have l : localAtDealer A rq s a b = localAtDealer A rq s a' b' := by unfold localAtDealer; rw [c]
  have t (K k) : signingTags A rq s a b K k = signingTags A rq s a' b' K k := by
    simp only [signingTags, h.1, h'.1, h.piece]
  have t' (K k) : signingTags A rq s b a K k = signingTags A rq s b' a' K k := by
    simp only [signingTags, h.1, h'.1, h'.piece]
  unfold dealer
  dsimp only
  rw [d, l, t, t', h.1, h'.1]
section
variable {A : Mat} {rq : Request} {s : Sid} {me : Signer} {a a' b b' : Sid → Seed gfField etaMac} {g : ℕ → Vec 5 (ZMod 8)}
  (h : Agree rq.plan s a a') (h' : Agree rq.plan s b b')
include h h'
theorem local_indices (st) : Inputs.indices (⟨A, rq, s, me, a, b, g⟩ : In) st = Inputs.indices ⟨A, rq, s, me, a', b', g⟩ st := by
  funext side k c
  cases side <;> simp only [Inputs.indices, h.1, h'.1, h.piece, h'.piece] <;> rfl
theorem local_loc (P st) : Inputs.loc (⟨A, rq, s, me, a, b, g⟩ : In) P st = Inputs.loc ⟨A, rq, s, me, a', b', g⟩ P st := by
  funext side k c
  simp only [Inputs.loc, local_indices h h', h.1]
theorem local_half (P) : Inputs.myHalf (⟨A, rq, s, me, a, b, g⟩ : In) P = Inputs.myHalf ⟨A, rq, s, me, a', b', g⟩ P := by
  funext st o k c
  simp only [Inputs.myHalf, local_indices h h', local_loc h h']; rfl
theorem local_second (st j) :
    Inputs.secondTables (⟨A, rq, s, me, a, b, g⟩ : In) st j = Inputs.secondTables ⟨A, rq, s, me, a', b', g⟩ st j := by
  simp only [Inputs.secondTables, local_indices h h']; rfl
omit h' in
theorem local_digests (P) : Inputs.digests (⟨A, rq, s, me, a, b, g⟩ : In) P = Inputs.digests ⟨A, rq, s, me, a', b', g⟩ P := by
  unfold Inputs.digests
  dsimp only
  rw [h.1]
theorem local_first (P st) :
    Inputs.firstPart (⟨A, rq, s, me, a, b, g⟩ : In) P st = Inputs.firstPart ⟨A, rq, s, me, a', b', g⟩ P st := by
  simp only [Inputs.firstPart, Inputs.dealerTables, local_digests (b := b) (b' := b') h, local_loc h h', h.1]; rfl
theorem local_level (P) : Inputs.myLevel (⟨A, rq, s, me, a, b, g⟩ : In) P = Inputs.myLevel ⟨A, rq, s, me, a', b', g⟩ P := by
  funext st i
  simp only [Inputs.myLevel, Inputs.firstTables, local_second h h', local_loc h h', h.1, h'.1]
theorem local_passes (P st) :
    Inputs.otherPasses (⟨A, rq, s, me, a, b, g⟩ : In) P st = Inputs.otherPasses ⟨A, rq, s, me, a', b', g⟩ P st := by
  funext l
  simp only [Inputs.otherPasses, Inputs.other, local_second h h', h.1, h'.1]
theorem local_accepts (P st x) :
    Inputs.accepts (⟨A, rq, s, me, a, b, g⟩ : In) P st x = Inputs.accepts ⟨A, rq, s, me, a', b', g⟩ P st x := by
  unfold Inputs.accepts
  dsimp only
  rw [local_digests (b := b) (b' := b') h, local_first h h', local_passes h h', h.1, h'.1]; rfl
theorem local_next (P st) :
    Inputs.nextBody (⟨A, rq, s, me, a, b, g⟩ : In) P st = Inputs.nextBody ⟨A, rq, s, me, a', b', g⟩ P st := by
  unfold Inputs.nextBody
  dsimp only
  rw [local_digests (b := b) (b' := b') h, local_first h h', local_level h h', local_half h h', h.1, h'.1]
  rfl
theorem local_send (P st) : Inputs.send (⟨A, rq, s, me, a, b, g⟩ : In) P st = Inputs.send ⟨A, rq, s, me, a', b', g⟩ P st := by
  simp only [Inputs.send, local_next h h']
theorem local_take (P st x) :
    Inputs.take (⟨A, rq, s, me, a, b, g⟩ : In) P st x = Inputs.take ⟨A, rq, s, me, a', b', g⟩ P st x := by
  simp only [Inputs.take, local_accepts h h', local_send h h']
end

end Refine.Nunatak.Whole
