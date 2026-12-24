import Refine.Nunatak.Proof.Signer.Mid
import Refine.Nunatak.Proof.Dealer.Bits
/-! # The model's programs draw nothing and read two names of seeds, and a signer that refused stays so -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open _root_.Nunatak.Engine.Inputs

section NoDraw
variable {α β : Type}
theorem fixed_val (ans : Replies) {p : Ask gfField etaMac α} (h : NoDraw p) : fixed ans p = .pure (val ans p) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem plain_bind {p : Ask gfField etaMac α} {f : α → Ask gfField etaMac β} (h : NoDraw p) (hf : ∀ a, NoDraw (f a)) :
    NoDraw (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact h.elim
  | ask x k ih => exact fun v => ih v (h v)
theorem plain_pure (a : α) : NoDraw (pure a : Ask gfField etaMac α) := trivial
theorem plain_ask (x : Call gfField etaMac) : NoDraw (ask' x) := fun _ => trivial
theorem plain_map (f : α → β) {p : Ask gfField etaMac α} (h : NoDraw p) : NoDraw (f <$> p) := plain_bind h fun _ => trivial
theorem plain_ite {c : Prop} [Decidable c] {p q : Ask gfField etaMac α} (a : NoDraw p) (b : NoDraw q) :
    NoDraw (if c then p else q) := by split <;> assumption
end NoDraw
theorem plain_weights (sd) : NoDraw (weightsOf (F := gfField) (M := etaMac) sd) := plain_bind (plain_ask _) fun _ => trivial
theorem plain_digests : NoDraw (I.digests P) := by
  cases P
  · trivial
  · exact fun _ _ _ _ _ _ => trivial
theorem plain_coins (gs) : NoDraw (I.dealerCoins gs) := fun _ _ _ _ _ _ => trivial
theorem plain_first : NoDraw (I.firstPart P st) :=
  plain_bind plain_digests fun _ => plain_bind (plain_coins _) fun _ => trivial
theorem plain_level (i) : NoDraw (I.myLevel P st i) := plain_bind (plain_weights _) fun _ => trivial
theorem plain_passes (l) : NoDraw (I.otherPasses P st l) := plain_bind (plain_weights _) fun _ => trivial
theorem plain_accepts (b) : NoDraw (I.accepts P st b) := by
  refine plain_bind plain_digests fun _ => plain_bind plain_first fun _ => ?_
  obtain ⟨_, _, _, _ | _, _ | _⟩ := b
  · trivial
  · exact fun _ => trivial
  · exact plain_bind (plain_ite (plain_passes _) trivial) fun _ => trivial
  · exact plain_bind (plain_ite (plain_passes _) trivial) fun _ _ => trivial
theorem plain_next : NoDraw (I.nextBody P st) :=
  plain_bind plain_digests fun _ => plain_bind (plain_ite (plain_map _ plain_first) trivial) fun _ =>
    plain_bind (plain_ite (plain_map _ (plain_level _)) trivial) fun _ => plain_ite (fun _ => trivial) trivial
theorem plain_take (b) : NoDraw (I.take P st b) :=
  plain_bind (plain_accepts b) fun _ => plain_ite (plain_ite trivial
    (plain_bind (plain_bind plain_next fun _ => trivial) fun _ => plain_ite trivial trivial)) trivial
theorem valued : Valued := ⟨fun ans _ _ _ => ⟨fun b => fixed_val ans (plain_take b), fixed_val ans plain_next,
  fixed_val ans plain_digests⟩, fun _ _ => ⟨oneOf_restrict, twoOf_restrict⟩⟩

theorem local_ : Local := by
  intro I d c h I' P st
  have hd : I'.seedD I'.sid = I.seedD I.sid := (h _ (.inl rfl)).1
  have hc : I'.seedC I'.sid = I.seedC I.sid := (h _ (.inl rfl)).2
  have piece (j) : noncePiece I'.seedD I'.sid I'.rq.plan j = noncePiece I.seedD I.sid I.rq.plan j ∧
      noncePiece I'.seedC I'.sid I'.rq.plan j = noncePiece I.seedC I.sid I.rq.plan j := by
    show noncePiece d I.sid I.rq.plan j = _ ∧ noncePiece c I.sid I.rq.plan j = _
    unfold noncePiece
    split
    · rw [(h _ (.inl rfl)).1, (h _ (.inl rfl)).2]; exact ⟨rfl, rfl⟩
    · rename_i s n e
      have m : (s, n) ∈ I.rq.plan.old := by
        unfold Plan.oldAt at e
        split at e
        · exact absurd e (by simp)
        · exact List.mem_of_getElem? e
      obtain ⟨a, b⟩ := h s (.inr (List.mem_map_of_mem (f := (·.1)) m))
      rw [a, b]; exact ⟨rfl, rfl⟩
  have idx : I'.indices = I.indices := by
    funext st s k x
    cases s <;> simp only [indices, hd, hc, (piece _).1, (piece _).2] <;> rfl
  have lc : I'.loc = I.loc := by funext P st s k x; simp only [loc, idx, hd]; rfl
  have half : I'.myHalf = I.myHalf := by funext P st o k x; simp only [myHalf, idx, lc]; rfl
  have t₀ : I'.dealerTables = I.dealerTables := by funext P st; simp only [dealerTables, lc]; rfl
  have t₁ : I'.firstTables = I.firstTables := by funext P st; simp only [firstTables, lc]; rfl
  have t₂ : I'.secondTables = I.secondTables := by funext st j; simp only [secondTables, idx]; rfl
  have dg : I'.digests = I.digests := by funext P; cases P <;> simp only [digests] <;> first | rfl | (rw [hd])
  have fp : I'.firstPart = I.firstPart := by funext P st; cases P <;> simp only [firstPart, dg, t₀, hd] <;> rfl
  have lv : I'.myLevel = I.myLevel := by funext P st i; simp only [myLevel, t₁, t₂, hd, hc]; rfl
  have op : I'.otherPasses = I.otherPasses := by funext P st l; simp only [otherPasses, t₂, hd, hc]; rfl
  have ac : I'.accepts = I.accepts := by
    funext P st b
    unfold Nunatak.Engine.Inputs.accepts
    rw [dg, fp, op, hd, hc]; rfl
  have nb : I'.nextBody = I.nextBody := by funext P st; unfold nextBody; rw [dg, fp, half, lv, hd, hc]; rfl
  refine ⟨funext fun b => ?_, congrFun₂ nb P st, congrFun dg P, rfl, rfl⟩
  simp only [Nunatak.Engine.Inputs.take, Nunatak.Engine.Inputs.send, ac, nb]

theorem stays : Stays := by
  intro _ x y h
  have f : nunatak.engine.Signer.finished x = ok false := by
    unfold nunatak.engine.Signer.finished
    split_ifs <;> simp [h]
  refine ⟨?_, f, ?_⟩
  · unfold nunatak.engine.Signer.exchange; rw [if_pos h]
  · unfold nunatak.engine.Signer.prepared; rw [f]; simp

end Refine.Nunatak.Engine.Exchange
