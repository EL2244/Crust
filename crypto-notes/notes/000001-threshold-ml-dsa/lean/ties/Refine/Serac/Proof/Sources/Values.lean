import Refine.Serac.Statement.Sources
import Refine.Serac.Proof.Sources.Laid
import Refine.SeedEngine.Proof.Prime.Field
/-! # The values of a source in closed form -/
noncomputable section
namespace Refine.Serac.Proof.Sources
open Aeneas Aeneas.Std seed_engine Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Build Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Rust (nats)

def familyOf : Option Usize → Family | none => .All | some v => .Known v 0#u32
theorem overSets_eq {R : Type} [CommRing R] (k : keys.Keys) (id : Bytes) {G : Region} {o : Option Usize} (h1 : G.family = familyOf o)
    (h2 : G.stream = .Release) (x : ℕ → R) (piece : Bytes → R) :
    overSets k id G (fun U κ => x U * piece κ) = total k id (o.map (·.val)) x piece := by
  unfold overSets Serac.total
  rw [h1, h2]
  refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
  cases o <;> simp [familyOf, InFamily]

variable {aes : Cipher} {P : Plan} {k : keys.Keys} {id : Bytes} {w : ℕ} {o : Option Usize} {count slot start : Usize} {copy apart} {m : Mem}
/-- Wire w fills region w, which starts at block start. -/
def Fills (P : Plan) (w : ℕ) (e : Entry) (start : Usize) : Prop := w < 2 ^ 32 ∧ (node P w).ring = e.ring ∧ (node P w).count = e.count ∧
  (node P w).op = .Drawn (word w) 0#usize ∧ region P w = { e.region .Release with start }
theorem Fills.points {e} (h : Fills P w e start) : (Batch.drawn aes P k .Release id m).points w =
    Batch.total aes k id (region P w) (node P w) 0 (heldBits P w) _root_.id (phis P.terms e.slot.val k.me.val) := by
  simp only [Batch.drawn, drawnOn, h.2.2.2.1, word_val h.1, h.2.2.2.2, Entry.region, if_true]; rfl
theorem Fills.values {e} (h : Fills P w e start) (own : Owns e.family k.me.val) : (Batch.drawn aes P k .Release id m).values w =
    Batch.total aes k id (region P w) (node P w) 0 0 _root_.id 1 := by
  simp only [Batch.drawn, drawnOn, h.2.2.2.1, word_val h.1, h.2.2.2.2, Entry.region, own, and_self, if_true]; rfl

theorem total_k (h : Fills P w ⟨familyOf o, .K, count, slot, copy, apart⟩ start) (b) (x : ℕ → Weights) :
    (Batch.total aes k id (region P w) (node P w) 0 b _root_.id x).ks =
      (List.range count.val).map fun i => total k id (o.map (·.val)) (fun U => (x U).k) (pieceK aes k start.val i) := by
  simp only [Batch.total, h.2.1, h.2.2.1, Vec.ks]
  refine List.map_congr_left fun i _ => (overSets_eq k id (o := o) (by rw [h.2.2.2.2]; rfl) (by rw [h.2.2.2.2]; rfl) (fun U => (x U).k)
    fun κ => Batch.pieceK .K (longTape aes k.terms.long κ) (2 * (region P w).start.val + 0) i).trans (congrArg _ (funext fun κ => ?_))
  rw [Batch.pieceK, Serac.pieceK, h.2.2.2.2, if_neg (by simp), show 8 * (2 * start.val + 0 + 4 * i) = 16 * start.val + 32 * i by omega]
theorem total_f (h : Fills P w ⟨familyOf o, .F, count, slot, copy, apart⟩ start) (b) (x : ℕ → Weights) :
    (Batch.total aes k id (region P w) (node P w) 0 b _root_.id x).fs =
      (List.range count.val).map fun i => total k id (o.map (·.val)) (fun U => inF (x U).q) (pieceF aes k start.val i) := by
  simp only [Batch.total, h.2.1, h.2.2.1, Vec.fs]
  refine List.map_congr_left fun i _ => (overSets_eq k id (o := o) (by rw [h.2.2.2.2]; rfl) (by rw [h.2.2.2.2]; rfl) (fun U => inF (x U).q)
    fun κ => Batch.pieceF (fun j => _root_.id (cellAt aes k.terms.long κ (region P w) j)) 0 i).trans (congrArg _ (funext fun κ => ?_))
  simp only [Batch.pieceF, Serac.pieceF, h.2.2.2.2, cellAt, Entry.region, unitOf, reduceCtorEq, or_self, if_false, id_eq, zero_add,
    add_assoc]
theorem total_p (h : Fills P w ⟨familyOf o, .P, count, slot, copy, apart⟩ start) (b) (x : ℕ → Weights) {l : List U64}
    (e : l.map resP = (Batch.total aes k id (region P w) (node P w) 0 b _root_.id x).ps) : l.length = count.val ∧ ∀ i, 6 * i + 6 ≤ count.val →
      sixFrom ((nats l).drop (6 * i)) = total k id (o.map (·.val)) (fun U => inSix (x U).p) (pieceSix aes k start.val i) := by
  simp only [Batch.total, h.2.1, h.2.2.1, Vec.ps] at e
  have len : l.length = count.val := by simpa using congrArg List.length e
  refine ⟨len, fun i hi => ?_⟩
  have at' (c) (hc : c < 6) : ((((nats l).drop (6 * i))[c]! : ℕ) : Six) =
      inSix (total k id (o.map (·.val)) (fun U => (x U).p) fun κ => (primeAt aes k κ (2 * start.val + 6 * i + c) : Fp)) := by
    have := congrArg (·[6 * i + c]?) e
    simp only [List.getElem?_map, List.getElem?_range (show 6 * i + c < count.val by omega), Option.map_some,
      List.getElem?_eq_getElem (show 6 * i + c < l.length by omega), Option.some.injEq] at this
    rw [overSets_eq k id (o := o) (by rw [h.2.2.2.2]; rfl) (by rw [h.2.2.2.2]; rfl)] at this
    rw [getElem!_pos _ c (by simp [nats]; omega), List.getElem_drop]
    simp only [nats, List.getElem_map]
    rw [← inSix_resP, this]
    refine congrArg inSix (congrArg _ (funext fun κ => ?_))
    simp only [h.2.2.2.2, cellAt, Entry.region, unitOf, Batch.primeAt, Serac.primeAt, id_eq, zero_add, add_assoc, ZMod.natCast_mod]
  rw [sixFrom, Finset.sum_congr rfl fun c hc => by rw [at' c (Finset.mem_range.1 hc)]]
  simp only [Serac.total, pieceSix, inSix, map_sum, map_mul, map_natCast, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end Refine.Serac.Proof.Sources
