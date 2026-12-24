import Shared.Games.Base.Mean
import MoulinHelped.Model.Bytes.Combined
open MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.OnBytes
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
variable {G : Setup} {α β ι : Type}

def Untied : CoordinatorProg G β → Prop
  | .ret _ => True
  | .draw _ g => ∀ b, Untied (g b)
  | .ask x g => (∀ s y, x = .inl (.fn (.g s y)) → s ≠ label "tie") ∧ ∀ r, Untied (g r)
theorem untied_bind {p : CoordinatorProg G α} {f : α → CoordinatorProg G β} (h : Untied p) (u : ∀ a, Untied (f a)) : Untied (p.bind f) := by
  induction p with
  | ret a => exact u a
  | draw q g ih => exact fun b => ih b (h b)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

namespace Untied
def Step (p : ByteBlame.Coordinator G β) : Prop := ∀ s, Untied (p s)
variable {p : ByteBlame.Coordinator G α} {l : Link G}
theorem Step.bind {f : α → ByteBlame.Coordinator G β} (h : Step p) (u : ∀ x, Step (f x)) : Step (p >>= f) := fun s =>
  untied_bind (h s) fun r => u r.1 r.2
theorem done {a : α} : Step (pure a : ByteBlame.Coordinator G α) := fun _ => trivial
theorem Step.map (g : α → β) (h : Step p) : Step (g <$> p) := fun s => untied_bind (h s) fun _ => trivial
theorem Step.seq {q : ByteBlame.Coordinator G (α → β)} (h : Step q) (u : Step p) : Step (q <*> p) := h.bind fun g => u.map g
theorem either {t : Prop} [Decidable t] {q : ByteBlame.Coordinator G α} (h : Step p) (u : Step q) : Step (if t then p else q) := by
  split_ifs <;> assumption
theorem move (x : ByteMove G) (h : ∀ s y, x = .fn (.g s y) → s ≠ label "tie" := by nofun) : Step (ByteBlame.move x) := fun _ =>
  ⟨fun s y e => h s y (Sum.inl.inj e), fun _ => trivial⟩
theorem hear (v : ByteBlame.View G) : Step (ByteBlame.askCorrupt v) := fun _ => ⟨nofun, fun _ => trivial⟩
theorem count : Step (ByteBlame.count (G := G)) := fun _ => ⟨nofun, fun _ => trivial⟩
theorem change (g : ByteBlame.CoordRuns G → ByteBlame.CoordRuns G) : Step (modify g : ByteBlame.Coordinator G PUnit) := fun _ => trivial
theorem gAt (w : String) (y : List Bytes) (h : label w ≠ label "tie" := by decide) : Step (ByteBlame.gAt (G := G) w y) :=
  move _ fun _ _ e => by cases e; exact h
theorem hashAt (w : String) (y : List Bytes) : Step (ByteBlame.hashAt (G := G) w y) := (move _).map _
theorem drawn (n : ℕ) : Step (ByteBlame.drawn (G := G) n) := fun _ _ => trivial
theorem oracles (q : X β) : Step (ByteBlame.oracles (G := G) q) := by
  intro s
  induction q with
  | ret a => trivial
  | draw p g ih => exact ih
  | ask x g ih => exact ⟨nofun, ih⟩

theorem all {n : ℕ} {g : Fin n → ByteBlame.Coordinator G α} (h : ∀ i, Step (g i)) : Step (each n g) := by
  induction n with
  | zero => exact done
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => done
theorem mapM {g : ι → ByteBlame.Coordinator G α} (h : ∀ x, Step (g x)) (l : List ι) : Step (l.mapM g) := by
  induction l with
  | nil => exact done
  | cons x l ih => rw [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => done
theorem filterM {g : ι → ByteBlame.Coordinator G Bool} (h : ∀ x, Step (g x)) (l : List ι) : Step (l.filterM g) := by
  have aux (acc : List ι) : Step (List.filterAuxM g l acc) := by
    induction l generalizing acc with
    | nil => exact done
    | cons x l ih => rw [List.filterAuxM]; exact (h x).bind fun _ => ih _
  unfold List.filterM
  exact (aux _).bind fun _ => done
theorem anyM {g : ι → ByteBlame.Coordinator G Bool} (h : ∀ x, Step (g x)) (l : List ι) : Step (l.anyM g) := by
  induction l with
  | nil => exact done
  | cons x l ih =>
    refine (h x).bind fun b => ?_
    cases b
    exacts [ih, done]

theorem gather (v : ByteBlame.View G) (opens : Bool) (x : Party G → ByteMove G) : Step (ByteBlame.gather l v opens x) := by
  unfold ByteBlame.gather
  refine (all fun j => either (count.bind fun c => ?_) done).bind fun _ => (hear _).bind fun _ => (change _).bind fun _ => done
  extract_lets jp
  have e (y) : Step (jp y) := count.bind fun _ => (change _).bind fun _ => done
  split
  iterate 4 exact (move _).bind e
  exact done.bind e
theorem fails (h : ByteBlame.RoundLog G) (i : Party G) (seeds : List (ℕ × Bytes)) : Step (h.fails l i seeds) := by
  unfold RoundLog.fails
  exact anyM (fun _ => (gAt _ _).bind fun _ => done) _
theorem dithers (i : Party G) (c : ℕ) (x : Bytes) : Step (ByteBlame.dithers l i c x) := by
  unfold ByteBlame.dithers
  exact either done ((all fun _ => gAt _ _).map _)
theorem input_ne (x : StreamId) : ∀ y ∈ x.input, label y.1 ≠ label "tie" := by
  obtain ⟨u, h, i, j⟩ := x
  intro y e
  cases u <;> cases h <;> cases e <;> (dsimp only; decide)
theorem own (h : ByteBlame.RoundLog G) (i : Party G) (seeds : List Bytes) (keys : Party G → Bytes) : Step (h.own l i seeds keys) := by
  have one (o a b : Party G) (u : Use) (q : Bool) :
      Step ((l.streamId a b u q).input.elim (pure 0) fun y => ByteBlame.gAt (G := G) y.1 (keys o :: y.2)) := by
    cases e : (l.streamId a b u q).input
    exacts [done, gAt _ _ (input_ne _ _ e)]
  unfold RoundLog.own
  refine Step.bind (mapM (fun j => Step.seq (Step.map _ ?_) ?_) _) fun _ => (mapM (fun _ => dithers _ _ _) _).bind fun _ => done
  all_goals exact Step.map _ (mapM (fun u => ((one _ _ _ _ _).map _).seq (one _ _ _ _ _)) _)
theorem taking (v : ByteBlame.View G) : Step (ByteBlame.taking l v) := by
  unfold ByteBlame.taking
  extract_lets x jp
  have e (rid) : Step (jp rid) :=
    (hashAt _ _).bind fun _ => either ((gAt _ _).bind fun _ => done) (done.bind fun _ => done)
  exact either ((hashAt _ _).bind e) (done.bind e)
theorem ending (h : ByteBlame.RoundLog G) (c : Party G → ℕ) : Step (h.discloseAndReplay l c) := by
  unfold ByteBlame.RoundLog.discloseAndReplay
  refine (gather _ _ _).bind fun ⟨w, _⟩ => either done ?_
  exact (filterM (fun i => (mapM (fun _ => (gAt _ _).map _) _).bind fun _ => (fails h i _).bind fun _ => done) _).bind fun _ =>
    either done ((all fun i => either (own h i _ _) done).bind fun _ => done)
theorem early (key : KeyInfo) (task : Bytes) (p : PreCommit G (PrepResult G)) (h : ByteBlame.RoundLog G) (v : ByteBlame.View G) (r : Broadcast G)
    (c : Party G → ℕ) : Step (ByteBlame.coordBeforeCommit key task p l h v r c) := by
  induction p generalizing l h v r c with
  | done κ => exact done
  | fail => exact (ending h c).map _
  | ask x => exact x.elim
  | send s k ih =>
    rw [ByteBlame.coordBeforeCommit]
    refine (gather _ _ _).bind fun ⟨w, at'⟩ => either done ?_
    extract_lets -underBinder m typed b jp
    have e (word) : Step (jp word) := by
      refine (taking _).bind fun ⟨l', r', _⟩ => either ((ending _ _).bind fun _ => done) (either ?_ (ih _ _ _ _ _ _))
      refine (filterM (fun i => fails h i _) _).bind fun _ => either done ?_
      exact (mapM (fun i => (mapM (fun _ => (dithers _ _ _).map _) _).map _) _).bind fun _ =>
        either ((ending _ _).bind fun _ => done) (ih _ _ _ _ _ _)
    exact either ((drawn _).bind e) (either (((oracles _).map _).bind e) (done.bind e))
theorem late (S : List (Party G)) (p : PostCommit G β) (v : ByteBlame.View G) (x : Party G → ByteMove G) (new opens : Bool) (c : Party G → ℕ)
    (due : Option MoulinMajority.Vals) : Step (ByteBlame.coordAfterCommit S p l v x new opens c due) := by
  induction p generalizing l v x new opens c due with
  | done b => exact (gather _ _ _).bind fun _ => done
  | fail => exact (gather _ _ _).bind fun _ => done
  | ask z k ih => rw [ByteBlame.coordAfterCommit]; exact (oracles _).bind fun _ => ih _ _ _ _ _ _ _
  | send s k ih =>
    rw [ByteBlame.coordAfterCommit]
    refine (gather _ _ _).bind fun ⟨w, at'⟩ => either done (either done ?_)
    split
    · exact either done ((taking _).bind fun ⟨l', r, _⟩ => ih _ _ _ _ _ _ _ _)
    · exact done
theorem brief (S : List (Party G)) (p : PostCommit G β) (v : ByteBlame.View G) (x : Party G → ByteMove G) (new : Bool) (c : Party G → ℕ) :
    Step (ByteBlame.fastSession S p l v x new c) := by
  induction p generalizing l v x new c with
  | done b => exact (gather _ _ _).bind fun _ => done
  | fail => exact (gather _ _ _).bind fun _ => done
  | ask z k ih => rw [ByteBlame.fastSession]; exact (oracles _).bind fun _ => ih _ _ _ _ _
  | send s k ih =>
    rw [ByteBlame.fastSession]
    refine (gather _ _ _).bind fun ⟨w, at'⟩ => either done (either done ?_)
    exact (hear _).bind fun _ => (taking _).bind fun ⟨l', r, _⟩ => ih _ _ _ _ _ _
theorem waves (S : List (Party G)) (c : Party G → ℕ) (n : ℕ) (p : ReadyBatch) (signed : Bool) : Step (ByteBlame.signingSessions l S c n p signed) := by
  induction n generalizing p signed with
  | zero => exact done
  | succ n ih =>
    rw [ByteBlame.signingSessions]
    refine (hear _).bind fun a => ?_
    extract_lets kind
    split
    · refine (hashAt _ _).bind fun d => ?_
      extract_lets
      refine Step.bind (either ((brief _ _ _ _ _ _).map _) (late _ _ _ _ _ _ _ _)) fun e => ?_
      split
      exacts [done, (hear _).bind fun _ => ih _ _]
    · exact done
theorem batch (a : ByteBlame.CorruptReply G) (S : List (Party G)) (i : Party G) (K : Size) (n : ℕ) : Step (ByteBlame.batch a S i K n) := by
  unfold ByteBlame.batch
  refine (oracles _).bind fun A => (hashAt _ _).bind fun _ => (hashAt _ _).bind fun y => (early _ _ _ _ _ _ _).bind fun e => ?_
  split
  · refine Step.map _ ((late _ _ _ _ _ _ _ _).bind fun e => ?_)
    split
    exacts [waves _ _ _ _ _, done]
  · exact done
theorem life (a : ByteBlame.CorruptReply G) (K n : ℕ) (p : Selector G) : Step (ByteBlame.lifetime a K n p) := by
  induction n generalizing p with
  | zero => exact done
  | succ n ih =>
    rw [ByteBlame.lifetime]
    refine (hear _).bind fun a' => ?_
    split
    · split
      exact (batch a _ _ _ n).bind fun ⟨_, _, _⟩ => (ih _).bind fun ⟨_, _, _⟩ => done
    · exact done
end Untied

theorem hub_untied (n : ℕ) : Untied (coordinator (G := G) n) :=
  untied_bind (((Untied.hear _).bind fun a => (Untied.life a _ n _).bind fun _ => Untied.done) _) fun _ => trivial
end MoulinHelped.OnBytes
