import Refine.Flat203.Proof.Model.Primes
import Refine.Flat203.Proof.Model.Boundaries
import Refine.Flat203.Proof.Registered
/-! # The rounds over the two primes in the registered form -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Flat203.Reg
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Flat3 Refine.Flat Refine.Flat.Tape
open Aggregate.Iop.Inner
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Flat (cat Ext after p drawnStep)
open Aggregate.Registered (Pub Mid position)

variable [Fr : Frame] {g : Cell Srt → Val} {E : Type} [Field E] (c : Coder E) {F G Z : Type} [CommRing F] [CommRing G]
  [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] (A : Ext F) (B : Ext G) (P : Pub)

theorem runs_drawn {S C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {a : C → Soft St S} {ss gs} (d : Decode C) (b : ℕ)
    (h : ∀ m, Runs g (k m) ss gs (a m)) :
    Runs g (Aggregate.Flat.drawn (if b = 0 then none else some b) C k) (drawnStep (if b = 0 then none else some b) d :: ss)
      (b :: gs) (grind g b >>= fun _ => via (bare g) d >>= a) := by
  split
  · subst b
    exact (Runs.draw d h).congr (by rw [grind, if_pos rfl, pure_bind])
  · exact Runs.ground d ‹_› h
theorem readsOf_eq (n : ℕ) (k : (ℕ → F) → Soft St Z) :
    (via words (Decode.pi n (Decode.pi A.reads Decode.word)) >>= fun v => k (point (A.read ∘ v))) =
      many ((c.tape g).readOf A) n >>= k := by
  have e : via words (WordReading.map (Decode.pi A.reads Decode.word) A.read) = (c.tape g).readOf A := by
    rw [via_map, readOf_eq c A, bind_pure]
  rw [← e, ← via_pi source_words _ n (k := fun v => k (point v)) fun _ => rfl]
  simp only [via, bind_assoc, pure_bind]
  rfl

/-- The steps after the first draws. -/
def firstRest : List Step := bothSteps A B P.n ++ (bothSteps A B 8 ++ (digitSteps B (4 + P.cut.lc) ++
  .msg ((Decode.pi 7 (Decode.pi A.reads Decode.word)).pair (Decode.pi B.reads Decode.word)) ::
    .draw (Decode.pi 7 (Decode.pi A.draws Decode.word)) :: (digitSteps B 4 ++ bothSteps A B 2)))
theorem runs_first (b : ℕ) : Runs g (P.first A B (if b = 0 then none else some b)) (P.firstSteps A B (if b = 0 then none else some b))
    (b :: List.replicate (rounds (firstRest A B P)) 0)
    ((c.tape g).primes A B true P.n (4 + P.cut.lc) b 0 (shownAt B P) >>= fun x => places (c.tape g) A B >>= fun pl =>
      pure (mid A B P x pl)) := by
  refine (runs_drawn _ b (ss := firstRest A B P) fun d =>
    ((quiet_both c A B _ _ _).steps (by rw [List.length_reverse, List.length_range])).bind fun a =>
    (quiet_both c A B _ (List.range 8).reverse _).bind fun b =>
    ((quiet_digits c B _ _).steps (by rw [List.length_reverse, List.length_range])).bind fun e =>
    .send _ fun m => .draw _ fun f => (quiet_digits c B (List.range' 2 4).reverse _).bind fun o =>
    (quiet_both c A B _ (List.range 2).reverse _).map _).congr ?_
  rw [Tape.primes]
  simp only [places, via_pair (source_bare g), via_pair source_words, bind_assoc, pure_bind, ifDigest, if_true,
    show ∀ x, (c.tape g).grindSub x = pure () from fun _ => rfl]
  refine bind_congr fun _ => ?_
  rw [← drawsOf_eq c A]
  refine bind_congr fun _ => ?_
  rw [← drawsOf_eq c A]
  refine bind_congr fun _ => ?_
  rw [← drawOf_eq c B]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  rw [← readsOf_eq c A]
  refine bind_congr fun _ => ?_
  rw [← readOf_eq c B]
  refine bind_congr fun _ => ?_
  rw [← drawsOf_eq c A]
  rfl

omit Fr in
theorem point_getD {n : ℕ} {w : List Word} (h : w.length = n) (i : ℕ) : point (fun j : Fin n => w.getD j 0) i = w.getD i 0 := by
  unfold point
  split
  · rfl
  · exact (List.getD_eq_default _ _ (by omega)).symm
theorem sums_eq (k : (ℕ → ℕ → ℕ) → Soft St Z) :
    (via words ((Decode.pi (2 ^ P.r) (Decode.pi 14 Decode.word)).pair
      (Decode.pi ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) Decode.word)) >>= fun v => k fun y t => (point (point v.1 y) t).val +
        if 9 ≤ t then 2 ^ 64 * Aggregate.Registered.field (fun i => (point v.2 i).val) ((P.top - 64) * (5 * y + (t - 9)))
          (P.top - 64) else 0) =
      words (14 * 2 ^ P.r) >>= fun low => words ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) >>= fun high => k (sumsOf P low high) := by
  rw [via_pair source_words]
  simp only [bind_assoc, pure_bind]
  refine (rows_eq 14 P.r fun V => via words (Decode.pi ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) Decode.word) >>= fun u =>
    k fun y t => V y t + if 9 ≤ t then 2 ^ 64 * Aggregate.Registered.field (fun i => (point u i).val)
      ((P.top - 64) * (5 * y + (t - 9))) (P.top - 64) else 0).trans (bind_congr fun low => ?_)
  simp only [via, bind_assoc, pure_bind, rd_words]
  rw [show (Decode.pi ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) Decode.word).w = _ from Nat.mul_one _]
  refine source_words.congr _ fun high hl => ?_
  simp only [point_getD hl]
  rfl

theorem quiet_second (o : Mid F G) (q : Queried F G) (d : P.Query A B) (rows : Fin P.tq → ℕ → ℕ) (h1 : A.draw d.2.1 = q.γ)
    (h2 : B.draw d.2.2 = q.γ') (h3 : ∀ i, rows i = q.row i) (h4 : ∀ i : Fin P.tq, position (d.1 i) = q.xs.getD i 0) :
    Quiet g (P.second A B o d rows) (P.secondSteps A B)
      ((c.tape g).bothRounds A B true 0 (fun _ => after) (List.range (P.n + 6)).reverse
        (((start A B P o q).1, 0), (start A B P o q).2, 0) >>= fun t => words (14 * 2 ^ P.r) >>= fun low =>
        words ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) >>= fun high =>
        let f : Folds F G := ⟨q, t.1.2, t.2.2, t.1.1, t.2.1⟩
        Flat.Soft.need (longF A P f (sumsOf P low high) = f.claim ∧ longG B P f (sumsOf P low high) = f.claim') >>= fun _ =>
        pure (out P o f (sumsOf P low high))) := by
  refine (((quiet_both c A B _ _ _).steps (by rw [List.length_reverse, List.length_range]; rfl)).bind fun t =>
    .send _ fun v => .check (.check (.ret _))).congr ?_
  simp only [h1, h2, h3, h4, start, fromRows, fromRows', Finset.sum_range (n := P.tq)]
  refine bind_congr fun t => Eq.trans (bind_congr fun v => ?_) (sums_eq P fun V =>
    Flat.Soft.need (longF A P ⟨q, t.1.2, t.2.2, t.1.1, t.2.1⟩ V = t.1.1 ∧ longG B P ⟨q, t.1.2, t.2.2, t.1.1, t.2.1⟩ V = t.2.1) >>=
      fun _ => pure (out P o ⟨q, t.1.2, t.2.2, t.1.1, t.2.1⟩ V))
  rw [Soft.need_and_bind]
  simp only [out, onEntries, onEntries', Finset.sum_range (n := P.tq)]
  rfl

end Refine.Flat203.Reg
