import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.PackedProgWent
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
open Refine.MoulinMajorityFull.Packed moulin_majority_full.program
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {c c' : program.Program} {m m' : Prog}

def lensOf (c : program.Program) : List ℕ := c.claims.val.map (·.len.val)
theorem lens_sum (h : Prog.Is c m) : (lensOf c).sum = m.count := by
  have := congrArg List.length h.claims
  rwa [flatMap_cw_length, List.length_map] at this
theorem same_records (h : Prog.Is c m) (h' : Prog.Is c' m') (e : Ext c c') (pos : ∀ r ∈ c.claims.val, 0 < r.len.val) (n : m'.count = m.count) :
    c'.claims.val = c.claims.val := by
  obtain ⟨l, hl⟩ := e.2.2.1
  have a := lens_sum h
  have b := lens_sum h'
  rw [lensOf, ← hl, List.map_append, List.sum_append] at b
  cases l with
  | nil => rw [← hl, List.append_nil]
  | cons r l =>
    have := e.2.2.2 pos r (hl ▸ List.mem_append_right _ (.head _))
    simp only [List.map_cons, List.sum_cons] at b
    unfold lensOf at a; omega
theorem ok_inv {α β : Type} {x : Result α} {f : α → Result β} {r : β} (h : (x >>= f) = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h
theorem list_records {w z} (h : program.Program.list c w = ok z) : z.2.claims = c.claims := by
  unfold program.Program.list at h
  obtain ⟨_, -, h⟩ := ok_inv h
  obtain ⟨b, -, h⟩ := ok_inv h
  split at h
  · rw [ok.injEq] at h; subst h; rfl
  · iterate 6 obtain ⟨_, -, h⟩ := ok_inv h
    rw [ok.injEq] at h; subst h; rfl
theorem claim_records {r z} (h : program.Program.claim c r = ok z) : z.2.claims.val.length ≤ c.claims.val.length + 1 := by
  unfold program.Program.claim at h
  iterate 3 obtain ⟨_, -, h⟩ := ok_inv h
  obtain ⟨c1, e, h⟩ := ok_inv h
  iterate 6 obtain ⟨_, -, h⟩ := ok_inv h
  rw [ok.injEq] at h; subst h
  split at e
  · obtain ⟨v, ev, e⟩ := ok_inv e
    rw [ok.injEq] at e; subst e
    unfold alloc.vec.Vec.push at ev
    dsimp only at ev
    split at ev
    · rw [ok.injEq] at ev; subst ev; simp
    · simp at ev
  · rw [ok.injEq] at e; subst e; exact Nat.le_succ _
theorem bounds_records {x z} (e : circuit.Coin.impl.bounds x c = ok z) (h : Prog.Is c m) (h' : Prog.Is z.2 m') (ex : Ext c z.2)
    (n : m'.count = m.count + 2) : lensOf z.2 = lensOf c ++ [2] := by
  have le : z.2.claims.val.length ≤ c.claims.val.length + 1 := by
    unfold circuit.Coin.impl.bounds at e
    obtain ⟨⟨_, _⟩, -, e⟩ := ok_inv e
    obtain ⟨⟨_, c1⟩, e1, e⟩ := ok_inv e
    obtain ⟨⟨_, c2⟩, e2, e⟩ := ok_inv e
    rw [← Eq.mp ok.injEq e]
    unfold Program.reveal at e2
    obtain ⟨_, -, e2⟩ := ok_inv e2
    have a := list_records e1
    have b := claim_records e2
    dsimp only at a b ⊢
    rw [← a]; exact b
  obtain ⟨l, hl⟩ := ex.2.2.1
  have a := lens_sum h
  have b := lens_sum h'
  rw [← hl, List.length_append] at le
  rw [lensOf, ← hl, List.map_append] at b ⊢
  rw [List.sum_append] at b
  unfold lensOf at a ⊢
  match l, le, b with
  | [], _, b => simp at b; omega
  | [r], _, b => simp at b ⊢; omega
  | _ :: _ :: _, le, _ => simp at le
theorem placed_get : ∀ (p : ℕ) (l : List Reveal) {f : ℕ} (hf : f < l.length),
    (p + ((l.take f).map (·.covers.val.length)).sum, l[f]) ∈ Packed.placed p l
  | _, _ :: _, 0, _ => by simp [Packed.placed]
  | p, s :: l, f + 1, hf => by
    have := placed_get (p + s.covers.val.length) l (f := f) (by simpa using hf)
    simp only [Packed.placed, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ, ← add_assoc]
    exact .tail _ this
theorem placed_le : ∀ {p : ℕ} {l : List Reveal} {e}, e ∈ Packed.placed p l → p ≤ e.1
  | _, _ :: _, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_rfl
    · exact (Nat.le_add_right _ _).trans (placed_le h)
theorem placed_one : ∀ {p : ℕ} {l : List Reveal}, (∀ s ∈ l, 0 < s.covers.val.length) → ∀ {e e'}, e ∈ Packed.placed p l →
    e' ∈ Packed.placed p l → e.1 = e'.1 → e = e'
  | p, s :: l, pos, e, e', h, h', q => by
    have := pos s (.head _)
    rcases List.mem_cons.1 h with rfl | h <;> rcases List.mem_cons.1 h' with rfl | h'
    · rfl
    · have := placed_le h'; dsimp only at q; omega
    · have := placed_le h; dsimp only at q; omega
    · exact placed_one (fun x hx => pos x (.tail _ hx)) h h' q
theorem placed_kind : ∀ {p : ℕ} {l : List Reveal} {e}, e ∈ Packed.placed p l → 0 < e.2.covers.val.length →
    ((Packed.flat l)[e.1 - p]?).map (·.1) = some e.2.kind
  | p, s :: l, e, h, pos => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [Packed.flat, List.flatMap_cons, Nat.sub_self]
      rw [List.getElem?_append_left (by simpa using pos), List.getElem?_map, List.getElem?_eq_getElem pos]; rfl
    · have := placed_le h
      rw [← placed_kind h pos, Packed.flat, List.flatMap_cons, List.getElem?_append_right (by simp; omega), List.length_map, Nat.sub_sub]; rfl
end Refine.MoulinMajorityFull.PackedRun
