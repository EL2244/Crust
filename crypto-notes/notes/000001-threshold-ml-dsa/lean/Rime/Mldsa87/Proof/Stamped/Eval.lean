import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Mldsa87.Proof.Stamped.Layer
import Shared.Games.Base.MeanRime
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {Z α : Type} {V : Z → Type}
def muIn (f : Bytes → Out) (k : PK) (msg : Bytes) : Bytes := take 64 (f k.encode) ++ msg
def pickAt (f : Bytes → Out) (filt : ℕ) (x : Bytes) : Option Pick :=
  (challenge filt (f (take 64 (f x)))).map (⟨x, take 64 (f x), ·⟩)
def picksAt (f : Bytes → Out) (A : Mat) (total : Wh ρ) (mu : Dig) (d : Fin ρ.K → Digits ρ) (y : Fin ρ.K → Offsets) :
    Fin ρ.K → Option Pick := fun k => pickAt f ρ.filt (pointAt A ρ.hidden mu (aim A (partsOf total) k (y k) (d k)))
section
variable (t : (z : Z) → V z) {hash : Bytes → Prog Z V Out}
theorem noDraw_digest (h : ∀ y, NoDraw (hash y)) (k : PK) (msg : Bytes) : NoDraw (digest hash k msg) :=
  noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
theorem noDraw_muOf (h : ∀ y, NoDraw (hash y)) (k : PK) (msg : Bytes) : NoDraw (muOf hash k msg) :=
  noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
theorem eval_muOf (k : PK) (msg : Bytes) :
    Hop.eval t (muOf hash k msg) = B.take 64 (Hop.eval t (hash (muIn (fun y => Hop.eval t (hash y)) k msg))) := by
  simp [muOf, muIn]
theorem noDraw_pick (h : ∀ y, NoDraw (hash y)) (filt x) : NoDraw (pick hash filt x) :=
  noDraw_bind (noDraw_map _ (h _)) fun _ => noDraw_bind (h _) fun _ => trivial
theorem eval_pick (filt x) : Hop.eval t (pick hash filt x) = pickAt (fun y => Hop.eval t (hash y)) filt x := by
  simp [pick, pickAt]
theorem noDraw_picks (h : ∀ y, NoDraw (hash y)) (A) (total : Wh ρ) (mu d y) : NoDraw (picks hash A total mu d y) :=
  noDraw_each fun _ => noDraw_pick h ..
theorem eval_picks (A) (total : Wh ρ) (mu d y) :
    Hop.eval t (picks hash A total mu d y) = picksAt (fun y => Hop.eval t (hash y)) A total mu d y := by
  simp only [picks, eval_each, eval_pick]; rfl
theorem noDraw_recompute (h : ∀ y, NoDraw (hash y)) (k msg s) : NoDraw (recompute hash k msg s) :=
  noDraw_bind (noDraw_digest h ..) fun _ => noDraw_bind (h _) fun _ => trivial
theorem noDraw_pointOf (h : ∀ y, NoDraw (hash y)) (k msg y) : NoDraw (pointOf hash k msg y) := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => trivial
  | some s => exact noDraw_bind (noDraw_bind (noDraw_recompute h ..) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ =>
      noDraw_bind (noDraw_recompute h ..) fun _ => trivial
theorem noDraw_verdict (h : ∀ y, NoDraw (hash y)) (c k l ctx M a b) : NoDraw (verdict (Sg ρ W) c hash k l ctx M a b) :=
  noDraw_bind (noDraw_pointOf h ..) fun _ => noDraw_bind (noDraw_pointOf h ..) fun _ => trivial
variable {low : (z : Low ρ W) → Prog Z V z.Ans}
theorem noDraw_reads (h : ∀ z, NoDraw (low z)) (split act b) (x : Pt ρ W) : NoDraw (reads low split act b x) := by
  cases x <;> simp only [reads] <;> try exact h _
  · cases b.cells _ with
    | some v => trivial
    | none => exact noDraw_bind (h _) fun v => by cases split; exacts [trivial, noDraw_map _ (h _)]
  · cases b.stamps _; exacts [h _, trivial]
  all_goals (generalize (if act = true then _ else none : Option (Plan ρ W)) = o; cases o <;> exact h _)
theorem noDraw_hashes (h : ∀ z, NoDraw (low z)) (act named b y) : NoDraw (hashes low act named b y) := by
  unfold hashes
  generalize (if act = true then _ else none : Option (Plan ρ W)) = o
  cases o with
  | none => exact h _
  | some P => exact noDraw_bind (h _) fun v => by cases named; exacts [trivial, noDraw_map _ (h _)]
theorem noDraw_slots (h : ∀ z, NoDraw (low z)) (b gid i a cms) : NoDraw (slots low b gid i a cms) :=
  noDraw_each fun j => by
    split_ifs
    · trivial
    · cases b.find j (cms j); exacts [noDraw_map _ (h _), trivial]
    · trivial
end
theorem take_bytes (o : Out) : take 64 o = (B.take 64 o).bytes := by
  apply List.ext_getElem
  · rw [take, List.length_take, List.length_ofFn, B.bytes, List.length_ofFn]; rfl
  · intro i h h'
    have : i < 64 := by simpa only [B.bytes, List.length_ofFn] using h'
    simp only [take, B.bytes, B.take, B.slice, List.getElem_take, List.getElem_ofFn, Nat.zero_add]
    rw [dif_pos (by omega)]
theorem length_take (o : Out) : (take 64 o).length = 64 := by rw [take, List.length_take, List.length_ofFn]; rfl
theorem bytes_injective {n : ℕ} : Injective (B.bytes (n := n)) := fun _ _ h => List.ofFn_injective h
theorem pickAt_spec {f : Bytes → Out} {filt x} {p : Pick} (h : pickAt f filt x = some p) :
    p.point = x ∧ p.ctilde = take 64 (f x) ∧ p.c = sampleInBall (f p.ctilde) ∧ admissible filt p.c = true := by
  simp only [pickAt, challenge, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨c, ⟨a, rfl⟩, rfl⟩ := h
  exact ⟨by simp only, by simp only, by simp only, by simpa only using a⟩
theorem pointOf_spec {f : Bytes → Out} {k msg y x} (h : Hop.eval f (pointOf call k msg y) = some x) :
    x.take 64 = take 64 (f (muIn f k msg)) ∧ muIn f k msg ∈ asked f (pointOf call k msg y) := by
  unfold pointOf at h ⊢
  cases e : Strong.sigDecode y with
  | none => simp [e] at h
  | some s =>
    simp only [e, Option.elim, eval_bind, eval_pure, Option.ite_none_right_eq_some, Option.some.injEq] at h
    refine ⟨?_, by simp [recompute, digest, muIn]⟩
    have r : (Hop.eval f (recompute call k msg s)).1 = take 64 (f (muIn f k msg)) := by simp [recompute, digest, muIn]
    rw [← h.2, r, List.take_left' (length_take _)]
end Rime.Mldsa87.Share
