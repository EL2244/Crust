import Refine.Gyre.Proof.ShadowSet
import Refine.Gyre.Proof.Decode
/-! # The decoder as a function on the values of the specification -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common gyre Rust
open _root_.Gyre _root_.Gyre.Party

def Vectors (n : ℕ) (points : alloc.vec.Vec U32) (vectors : alloc.vec.Vec field.Shares) (l : List (ℕ × List Fq)) : Prop :=
  l.map (·.1) = nats points.val ∧ List.Forall₂ (fun (s : field.Shares) a => Holds s.val a.2 ∧ a.2.length = n) vectors.val l
def Decoded (r : Option (alloc.vec.Vec U32 × alloc.vec.Vec field.Shares)) (d : Option (List (ℕ × List Fq))) : Prop :=
  Option.Rel (fun x g => nats x.1.val = g.map (·.1) ∧ List.Forall₂ (fun (s : field.Shares) a => Holds s.val a.2) x.2.val g) r d
def Computed (f n : ℕ) (l : List (ℕ × List Fq)) (d : Option (List (ℕ × List Fq))) : Prop := Decodes f n l d ∧
  ∃ points vectors, ∃ f' n' : Usize, ∃ r, Vectors n points vectors l ∧ f'.val = f ∧ n'.val = n ∧ poly.decode points vectors f' n' = ok r ∧ Decoded r d
open Classical in
/-- What the decoder of the crate gives. -/
def decoder (f n : ℕ) (l : List (ℕ × List Fq)) : Option (List (ℕ × List Fq)) := if h : ∃ d, Computed f n l d then h.choose else none
theorem Vectors.unique {n p v p' v' l} (h : Vectors n p v l) (h' : Vectors n p' v' l) : p = p' ∧ v = v' := by
  refine ⟨alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (h.1.symm.trans h'.1)),
    alloc.vec.Vec.ext _ _ (List.ext_getElem (h.2.length_eq.trans h'.2.length_eq.symm) fun i h1 h2 => ?_)⟩
  have hl : i < l.length := h.2.length_eq ▸ h1
  exact alloc.vec.Vec.ext _ _ (holds_words (List.Forall₂.get h.2 h1 hl).1 (List.Forall₂.get h'.2 h2 hl).1)
theorem decoder_spec {points : alloc.vec.Vec U32} {vectors : alloc.vec.Vec field.Shares} {f n : Usize} {l} (h : Vectors n.val points vectors l)
    (hd : (nats points.val).Nodup) (hq : ∀ p ∈ nats points.val, p < q) (hf : f.val ≤ 64) (hm : points.val.length ≤ 256) (hn : n.val < 2 ^ 31) :
    poly.decode points vectors f n ⦃ r => Decodes f.val n.val l (decoder f.val n.val l) ∧ Decoded r (decoder f.val n.val l) ⦄ := by
  obtain ⟨r, e, d, h1, h2⟩ := spec_imp_exists (decode_spec points vectors f n l h.1 h.2 hd hq hf hm hn)
  have ex : ∃ d, Computed f.val n.val l d := ⟨d, h1, _, _, _, _, r, h, rfl, rfl, e, h2⟩
  rw [e, spec_ok, decoder, dif_pos ex]
  obtain ⟨c1, p, v, f', n', r', c2, c3, c4, c5, c6⟩ := ex.choose_spec
  obtain ⟨rfl, rfl⟩ := h.unique c2
  obtain rfl := UScalar.eq_of_val_eq c3
  obtain rfl := UScalar.eq_of_val_eq c4
  obtain rfl : r = r' := (Result.ok.injEq ..).mp (e.symm.trans c5)
  exact ⟨c1, c6⟩
theorem decoder_decodes (f n : ℕ) (l : List (ℕ × List Fq)) (hd : (l.map (·.1)).Nodup) (ha : ∀ a ∈ l, a.1 < 256 ∧ a.2.length = n)
    (hf : f ≤ 64) (hn : n < 2 ^ 31) : Decodes f n l (decoder f n l) := by
  have big : 2 ^ 31 ≤ Usize.max := by have := Usize.bounds_eq; scalar_tac
  have hl : l.length ≤ 256 := by
    have := (List.Nodup.subperm hd (l₂ := List.range 256) fun i hi => by
      obtain ⟨a, h, rfl⟩ := List.mem_map.1 hi; exact List.mem_range.2 (ha a h).1).length_le
    simpa using this
  obtain ⟨vs, hv⟩ : ∃ vs : List field.Shares, List.Forall₂ (fun (s : field.Shares) a => Holds s.val a.2 ∧ a.2.length = n) vs l := by
    clear hd hl
    induction l with
    | nil => exact ⟨[], .nil⟩
    | cons a l ih =>
      obtain ⟨vs, h⟩ := ih fun b hb => ha b (List.mem_cons_of_mem _ hb)
      have := (ha a (List.mem_cons_self ..)).2
      obtain ⟨v, hv⟩ := exists_holds a.2 (by omega)
      exact ⟨v :: vs, .cons ⟨hv, this⟩ h⟩
  have usize (k : ℕ) (hk : k < 2 ^ 31) : ∃ u : Usize, u.val = k :=
    ⟨UScalar.ofNatCore k (hk.trans_le (Nat.pow_le_pow_right (by decide) (by cases System.Platform.numBits_eq <;> simp [*]))), by simp⟩
  obtain ⟨f', rfl⟩ := usize f (by omega)
  obtain ⟨n', rfl⟩ := usize n hn
  let ps : alloc.vec.Vec U32 := .from (l.map fun a => UScalar.ofNatCore (a.1 % 256) ((Nat.mod_lt _ (by decide)).trans (by decide)))
    (by simp; omega)
  have hp : l.map (·.1) = nats ps.val := by
    unfold nats
    rw [alloc.vec.Vec.from_val, List.map_map]
    exact List.map_congr_left fun a h => by simp [Nat.mod_eq_of_lt (ha a h).1]
  obtain ⟨r, -, h, -⟩ := spec_imp_exists (decoder_spec (points := ps) (vectors := .from vs (by rw [hv.length_eq]; omega)) (f := f') (n := n')
    ⟨hp, by rwa [alloc.vec.Vec.from_val]⟩ (hp ▸ hd) (fun p h => by
      rw [← hp] at h; obtain ⟨a, h', rfl⟩ := List.mem_map.1 h; exact (ha a h').1.trans (by decide)) hf (by simpa [ps] using hl) hn)
  exact h
end Refine.Gyre
