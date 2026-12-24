import Nunatak.Engine.Proof.Posterior.Walk
import Nunatak.Engine.Proof.Posterior.Agree
/-! # The signing fields may be drawn afresh

The host in which both proofs toward a corrupt signer are simulated is the engine over the box. On live runs the engine asks the
box in order, so the two forms of the box give the same law. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Engine.Laws
open Nunatak.Protocol hiding leaves_bind leaves_pure leaves_map leaves_mono
open Nunatak.Engine.Hosts
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

section Beside
variable {Q τ : Type} {R : Q → Type} (g : (y : Q) → τ → PMF (R y × τ)) (A : Mat) (keeps : Bool) (T : Sid → Omega M)
/-- A host for the other calls, as a program that passes the questions on to the box. -/
def passOn : (x : Q ⊕ Question F M) → τ → Prog (Question F M) Question.Reply (Two R Question.Reply x × τ)
  | .inl y, t => sample (g y t)
  | .inr x, t => (·, t) <$> call x
theorem passOn_book (x : Q ⊕ Question F M) (u : τ × Book F M) :
    ∀ r ∈ (under (box A keeps T) (passOn g) x u).support, r.2.2 = noteAny A x r.1 u.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rcases x with x | x
  · exact (mem_lawWith_sample.1 hy).2
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    rw [lawWith_call] at hw
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
    rfl
theorem passOn_drop (x : Q ⊕ Question F M) (u : τ × Book F M) :
    (under (box A keeps T) (passOn g) x u).map (fun r => (r.1, r.2.1)) = lawWith g (fromBox A keeps T x) u.1 := by
  have e (x : Question F M) : (under (box A keeps T) (passOn g) (.inr x) u).map (fun r => (r.1, r.2.1)) =
      (answer A keeps T x).map (·, u.1) := by
    simp only [under, passOn, lawWith_map, lawWith_call, box, PMF.map_comp]
    rfl
  rcases x with y | x
  · simp only [under, passOn, lawWith_sample, PMF.map_comp, fromBox, lawWith_call]
    exact PMF.map_id _
  · rw [e]
    cases x <;> first | exact PMF.pure_map _ _ | rfl
/-- A run with the questions answered from the table is a run beside the box, with the book dropped. -/
theorem lawWith_fromBox {α : Type} (p : Prog (Q ⊕ Question F M) (Two R Question.Reply) α) (u : τ × Book F M) :
    lawWith g (p.via (fromBox A keeps T)) u.1 = (lawWith (under (box A keeps T) (passOn g)) p u).map fun r => (r.1, r.2.1) := by
  rw [lawWith_via, ← lawWith_abs (h := under (box A keeps T) (passOn g)) Prod.fst (passOn_drop g A keeps T)]
end Beside

section Hosts
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat)
  (s : Pair) (named : Party → ModPair) (keys : Party → PairKey) (Θ : SeedTable F M) (pc : Party → ModPair)
theorem settles_box : Settles (W := EW H E) (Q := BoxCall (EW H E) F M) (R := BoxReply (EW H E) F M) c
    fun _ => settleBox c Fpr keys (truePiece c s named) a.2 Θ :=
  fun _ _ _ _ _ _ _ _ _ _ => leaves_bind_all _ fun _ => leaves_pure (by simp [ideal])
theorem opsBox_keepsGood : (opsBox H E Fpr c a s named keys Θ pc).KeepsGood c :=
  stage_keepsGood _ _ _ c pc (honest_keepsGood _ _ c pc (settles_box H E Fpr c a s named keys Θ))
    (settles_box H E Fpr c a s named keys Θ)
theorem opsBox_addsSlips : (opsBox H E Fpr c a s named keys Θ pc).AddsSlips :=
  stage_addsSlips _ _ _ c pc (honest_addsSlips _ _ c pc) fun rq sd z s => seedsZ_frame _ c rq sd z s

/-- On a live run of the engine over the box, the book is not spoiled. -/
theorem live_book (hpc : ∀ p, p ≠ c.party → pc p = truePiece c s named p) (keeps : Bool) (T : Sid → Omega M) {α : Type}
    (p : Prog (FCall (EW H E) F M) (FReply (EW H E) F M) α) :
    ∀ r ∈ (lawWith (under (box a.2 keeps T) (passOn (oracles H E))) (p.serve (engineWith c (opsBox H E Fpr c a s named keys Θ pc))
      (startStage (F := F) (M := M)).1) (startStage.2, Book.init)).support, r.1.2.1.Live → ¬ r.2.2.spoiled := by
  intro r hr hl
  refine (lawWith_serve_inv (Inv := fun u t => u.1.Live → u.1.Good c ∧
    Link c Fpr keys (truePiece c s named) a.2 u.1 u.2.1.proto u.2.2 t.2) (fun x u t hu r hr hl => ?_) p
    (fun _ => ⟨RState.good_init c, link_init ..⟩) r hr hl).2.live
  obtain ⟨z, st, G⟩ := u
  have hs := lawWith_leaves (engineWith_slips c _ (opsBox_addsSlips H E Fpr c a s named keys Θ pc) x z (st, G)) t r hr
  obtain ⟨hz, L⟩ := hu (List.prefix_nil.1 (hl ▸ hs))
  have hg := lawWith_leaves (engineWith_good c _ (opsBox_keepsGood H E Fpr c a s named keys Θ pc) x z (st, G) hz) t r hr hl
  exact ⟨hg, mem_lawWith_of_track _ (passOn_book _ a.2 keeps T) t (step_link hz L hpc x) r hr hl hg⟩

/-- A run of the host, as a run of one program that asks the box, read through a test that is zero on a spoiled book. -/
theorem mean_hostSeven (hpc : ∀ p, p ≠ c.party → pc p = truePiece c s named p) (keeps : Bool) (T : Sid → Omega M) {α : Type}
    (p : Prog (FCall (EW H E) F M) (FReply (EW H E) F M) α) (f : α × Log × ℕ → ℝ≥0∞) (hf : ∀ a l n, 0 < n → f (a, l, n) = 0) :
    mean (lawWith (hostSeven H E Fpr c a s named keys (kernelOf c a.2 (truePiece c s named) keeps) pc (withTable c Θ T)) p
      startStage) (fun r => f (r.1, seenStage r.2)) =
    mean (lawWith (box a.2 keeps T) ((p.serve (engineWith c (opsBox H E Fpr c a s named keys Θ pc))
      (startStage (F := F) (M := M)).1).serve (passOn (oracles H E)) startStage.2) Book.init)
      fun r => if r.2.spoiled then 0 else f (r.1.1.1, seenStage (r.1.1.2, r.1.2)) := by
  rw [hostSeven_eq, mean_lawWith_serve]
  refine (mean_lawWith_serve (oracles H E) _ p startStage.1 startStage.2 fun r => f (r.1.1, seenStage (r.1.2, r.2))).symm.trans ?_
  rw [← via_serve, lawWith_fromBox _ _ _ _ _ (startStage.2, Book.init), mean_map]
  refine mean_congr _ fun r hr => ?_
  dsimp only
  split
  · next h =>
    refine hf _ _ _ (List.length_pos_iff.2 fun hl => ?_)
    exact live_book H E Fpr c a s named keys Θ pc hpc keeps T p r hr hl h
  · rfl
end Hosts

/-- **The signing fields may be drawn afresh**, from the agreement of the two forms of the box. -/
theorem redrawHop_of (hB : ∀ F M, BoxAgree F M) : RedrawHop := by
  intro _ H E F M Fpr c a s named keys pc hpc α p f hf
  rw [mean_table_split c getOmega setOmega (fun _ _ => rfl) fun _ _ => rfl,
    mean_table_split c getOmega setOmega (fun _ _ => rfl) (fun _ _ => rfl) fun Θ => mean (lawWith (hostSeven H E Fpr c a s named keys
      (redrawFields c a.2 (truePiece c s named)) pc Θ) p startStage) _]
  refine mean_congr _ fun Θ _ => ?_
  refine Eq.trans (mean_congr _ fun T _ => mean_hostSeven H E Fpr c a s named keys Θ pc hpc true T p f hf)
    (Eq.trans ?_ (mean_congr _ fun T _ => mean_hostSeven H E Fpr c a s named keys Θ pc hpc false T p f hf).symm)
  exact hB F M a.2 _ _ _ fun r h => if_pos h

theorem stage_pieces {W : World} {Q σ : Type} {R : Q → Type} (X : Plug F M Q R σ) (A : Mat) (h : Hook F M W Q R σ) (c : Corruption)
    {pc pc' : Party → ModPair} (e : X.dealFirst A c pc = X.dealFirst A c pc') :
    Ops.stage X A (Ops.honest h A c pc) c pc = Ops.stage X A (Ops.honest h A c pc') c pc' := by
  have key (o o' : Ops F M W Q R σ) (h₁ : o.ora = o'.ora) (h₂ : o.sid = o'.sid) (h₃ : o.seeds = o'.seeds) (h₄ : o.part = o'.part)
      (h₅ : o.take = o'.take) (h₆ : o.sign = o'.sign) : Ops.stage X A o c pc = Ops.stage X A o' c pc' := by
    have e₁ : stageDeal X A o c pc = stageDeal X A o' c pc' := by unfold stageDeal; rw [e, h₂, h₃]
    have e₂ : stagePart X A o c = stagePart X A o' c := by unfold stagePart; rw [h₃]
    have e₃ : stageTake X A o c = stageTake X A o' c := by unfold stageTake; rw [h₃]
    unfold Ops.stage
    rw [e₁, e₂, e₃, h₁, h₂, h₃, h₄, h₅, h₆]
  rw [Ops.honest, Ops.honest, Ops.play, Ops.play, Ops.ofHook, Ops.ofHook]
  exact key _ _ rfl rfl rfl rfl rfl rfl

/-- **The hidden piece of the key is not read.** -/
theorem piecesUnread : PiecesUnread := by
  intro _ H E F M Fpr c a s named keys κ pc pc' h
  funext Θ
  have e (X : Plug F M ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (EagerState F M)) :
      X.dealFirst a.2 c pc = X.dealFirst a.2 c pc' := by
    funext rq sd seed
    have k (i : Signer) (hc : c.At rq.plan.roles (roleOf i)) :
        keyPieceAt pc rq.plan.roles (pieceOf i) = keyPieceAt pc' rq.plan.roles (pieceOf i) :=
      h _ (lacking_ne (by rw [hidden_of_at hc]; exact pieceOf_ne i))
    unfold Plug.dealFirst
    split
    · next hc => exact congrArg _ (k 0 hc)
    · split
      · next hc => exact congrArg _ (k 1 hc)
      · rfl
  unfold hostSeven hostStage baseStay
  rw [stage_pieces _ _ _ c (e _)]
end Nunatak.Engine.Posterior
