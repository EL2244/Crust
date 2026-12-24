import Refine.Glaze.Proof.Chunks.Main
import Refine.Glaze.Proof.Untailed.Whole
/-! # Chunks at a greater length -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common (via_bind via_map via_each via_pure via_via via_call via_sample serve_seq serve_map serve_call serve_sample)
variable {Y : Setup} (n : ℕ)

def Asked₈.longer : Asked₈ Y → Asked₈ (Y.longer n)
  | .inl y => .inl ⟨y.1.longer n, fun s e => y.2 s (by
      revert e
      rcases y.1 with (_ | _) | (_ | _) <;> intro e <;> cases e <;> rfl)⟩
  | .inr x => .inr x
def Asked₈.up : (y : Asked₈ Y) → Prog (Asked₈ (Y.longer n)) (Shown₈ (Y.longer n)) (Shown₈ Y y)
  | .inl y => y.1.back n <$> call (R := Shown₈ (Y.longer n)) (Asked₈.longer n (.inl y))
  | .inr x => firstOf n <$> call (R := Shown₈ (Y.longer n)) (.inr x)
def Chunker.longer (A : Chunker Y) : Chunker (Y.longer n) := fun x => (A x).via (Asked₈.up n)
theorem wide_longer (A : Chunker Y) : (A.longer n).wide = A.wide.longer n := funext fun x => by
  unfold Chunker.wide Chunker.longer Reader.longer
  rw [via_via, via_via]
  congr 1
  funext y
  rcases y with y | ⟨s, c⟩
  · rfl
  · refine congrArg (Prog.ask _) (funext fun v => congrArg Prog.ret (funext fun j => ?_))
    show firstOf n (upTo c v) j = upTo c (firstOf n v) j
    unfold firstOf upTo
    by_cases a : j.val < n <;> simp [a]
theorem longer_counts (A : Chunker Y) {q M x} (h : CostsAtMost Asked₈.cost (A x) q ∧ Common.Law.Calls Asked₈.isMove (A x) M) :
    CostsAtMost Asked₈.cost (A.longer n x) q ∧ Common.Law.Calls Asked₈.isMove (A.longer n x) M := by
  unfold Chunker.longer
  generalize A x = p at h
  induction p generalizing q M with
  | ret a => exact ⟨trivial, trivial⟩
  | draw l k ih => exact ⟨fun b hb => (ih b ⟨h.1 b hb, h.2 b hb⟩).1, fun b hb => (ih b ⟨h.1 b hb, h.2 b hb⟩).2⟩
  | ask y k ih =>
    rcases y with ⟨(_ | _) | (_ | _), _⟩ | _ <;>
      exact ⟨⟨h.1.1, fun r => (ih _ ⟨h.1.2 _, h.2.2 _⟩).1⟩, h.2.1, fun r => (ih _ ⟨h.1.2 _, h.2.2 _⟩).2⟩
variable {n}
def trim (L : ℕ) (p : Piece) (b : Bytes) : Bytes := if p.2 = none then b.take L else b
theorem chunks_trim (l : Y.L ≤ n) (s c) : (chunksOf Y.L s c).via (fun p => trim Y.L p <$> call (R := fun _ : Piece => Bytes) p) =
    firstOf n <$> chunksOf n s c := by
  have fin (x : Bytes) (t : Bytes) : upTo c (cut Y.L (x ++ t.take Y.L)) = firstOf n (upTo c (cut n (x ++ t))) := funext fun j => by
    rw [firstOf, dif_pos (j.isLt.trans_le l)]
    unfold upTo cut
    split
    swap; · rfl
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
    split
    · rfl
    · rw [List.getElem?_take_of_lt (by omega)]
  rw [chunksOf, chunksOf, via_bind, via_each, map_bind]
  refine congrArg₂ _ rfl (funext fun x => ?_)
  split
  · exact congrArg (Prog.ask _) (funext fun t => congrArg Prog.ret (fin _ t))
  · exact congrArg Prog.ret (by simpa only [List.take_nil] using fin _ [])
theorem thinned_up (l : Y.L ≤ n) (A : Chunker Y) (x) : (thinned (A.longer n) x).Same ((thinned A x).via (upListener n)) := by
  let π (u : Piece → Option Bytes) (p : Piece) := (u p).map (trim Y.L p)
  refine serve_sim _ _ thinning thinning (fun t => (Memo.shorter t.1, π t.2)) (fun y t => ?_) (A x) ((fun _ => none, fun _ => none), fun _ => none)
  rcases y with y | ⟨s, c⟩
  · have := (filling_up l y.1 t.1).map fun r => (r.1, r.2, π t.2)
    simp only [serve_map, serve_call, Functor.map_map] at this
    simp only [Asked₈.up, Asked₈.longer, thinning, serve_map, serve_call, Functor.map_map, via_map]
    exact this
  have keep {α : Type} (P : Prog Piece (fun _ => Bytes) α) : ∀ u, ((fun r => (r.1, π r.2)) <$> (P.via fun p => trim Y.L p <$> call (R := fun _ : Piece => Bytes) p).serve
      (fun p u => (fun b => (b, update u p (some b))) <$> (u p).elim (p.drawn (Y := Y.longer n)) pure) u).Same
      ((P.serve (fun p u => (fun b => (b, update u p (some b))) <$> (u p).elim (p.drawn (Y := Y)) pure) (π u)).via (upListener n)) := by
    induction P with
    | ret a => exact fun _ => .refl _
    | draw d k ih => exact fun u => .right (sample d) fun b => ih b u
    | ask p k ih =>
      intro u
      have up (b : Bytes) : π (update u p (some b)) = update (π u) p (some (trim Y.L p b)) := funext fun p' => by
        by_cases e : p' = p
        · subst e; simp [π]
        · simp [π, e]
      have one : (trim Y.L p <$> (u p).elim (p.drawn (Y := Y.longer n)) pure).Same (((π u p).elim (p.drawn (Y := Y)) pure).via (upListener n)) := by
        unfold π
        cases u p
        swap; · exact .refl _
        rcases p with ⟨s, _ | m⟩
        swap; · exact .of_eq rfl
        have e : ((Common.unif (Fin n → Fin 256)).map str).map (trim Y.L (s, none)) = (Common.unif (Fin Y.L → Fin 256)).map str := by
          rw [← unif_cut l, PMF.map_comp, PMF.map_comp]
          exact congrArg (PMF.map · _) (funext fun v => List.ext_getElem (by simp [trim, l]) fun j a b => by
            simp [trim, str, firstOf, (show j < n by simp at b; omega)])
        exact (map_sample _ (trim Y.L (s, none)) id).trans (.of_eq (by rw [e]; rfl))
      show ((fun r => (r.1, π r.2)) <$> (((fun b => (b, update u p (some b))) <$> (u p).elim (p.drawn (Y := Y.longer n)) pure) >>= fun r => Prog.serve _ _ r.2)).Same
        (Prog.via _ (((fun b => (b, update (π u) p (some b))) <$> (π u p).elim (p.drawn (Y := Y)) pure) >>= fun r => Prog.serve _ (k r.1) r.2))
      rw [bind_map_left, bind_map_left, map_bind, via_bind]
      refine (Prog.Same.right _ fun b => ih (trim Y.L p b) _).trans (.trans (.of_eq ?_) (one.left _))
      rw [bind_map_left]
      simp only [up]
  have := (keep (chunksOf Y.L s c) t.2).map fun r => (r.1, Memo.shorter (Y := Y) t.1, r.2)
  rw [chunks_trim l] at this
  simp only [serve_map, Functor.map_map] at this
  simp only [Asked₈.up, thinning, serve_map, serve_call, Functor.map_map, via_map]
  exact this

end Refine.Glaze.Play
