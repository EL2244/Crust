import Refine.MoulinMajorityFull.Proof.PackedCheckReady
import Refine.MoulinMajorityFull.Proof.PackedProgIs
open Common Moulin
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
  {γ : ℕ → Broadcast G} {mw ms : Prog} {c : packed.program.Packed}

def viewOf (c : packed.program.Packed) (m : Prog) (ys : ℕ → Fp) : View where
  shows := c.reveals.val.length
  kind s := ((c.reveals.val[s]?).map fun sh => kdOf sh.kind).getD .good
  values s := ((c.reveals.val[s]?).map fun sh => sh.covers.val.length).getD 0
  pairs s := ((c.wide.claims.val[s]?).map fun r => r.per.val).getD 0
  pair s p side i := ((c.wide.claims.val[s]?).map fun r =>
    m.val ys ((wv (if side = 0 then r.x else r.y)).get m.lists (r.per.val * i + p))).getD 0
  v s i := ((c.wide.claims.val[s]?).map fun r => if r.v.len.val = 0 then 0
    else if r.less.val = 0 then m.val ys ((wv r.v).get m.lists i) else -m.val ys ((wv r.v).get m.lists i)).getD 0
  out s i := ((c.outputs.val[s]?).map fun o => (wordsP o).getD i 0).getD 0

theorem le_of_take_flatMap {α β : Type} (l : List α) (f : α → List β) (hf : ∀ a ∈ l, 0 < (f a).length) (n : ℕ)
    (h : ((l.take n).flatMap f).length = (l.flatMap f).length) : l.length ≤ n := by
  by_contra hn
  simp only [not_le] at hn
  have e : l.flatMap f = (l.take n).flatMap f ++ (l.drop n).flatMap f := by
    rw [← List.flatMap_append, List.take_append_drop]
  have hd : 0 < ((l.drop n).flatMap f).length := by
    obtain ⟨a, ha⟩ : ∃ a, (l.drop n)[0]? = some a := ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
    have hm : a ∈ l.drop n := List.mem_of_getElem? ha
    rw [List.length_flatMap]
    exact lt_of_lt_of_le (hf a (List.mem_of_mem_drop hm)) (List.le_sum_of_mem (List.mem_map_of_mem hm))
  rw [e, List.length_append] at h
  omega

theorem Is.records_all (h : Is c t seat keeps V vq cov γ 12 mw ms) (hl : mw.count = mw.landed) :
    c.wide.received.val = c.wide.claims.val.length := by
  have hI := h.wide.1
  have h1 := hI.landed
  have h2 : (c.wide.claims.val.flatMap (cw mw.lists)).length = mw.count := by
    rw [hI.claims]; simp [Prog.count]
  have hle := le_of_take_flatMap c.wide.claims.val (cw mw.lists) (fun r hr => by simpa [cw] using h.records.1 r hr)
    c.wide.received.val (by rw [h1.2, h2, hl])
  exact le_antisymm h1.1 hle

theorem Is.view_of (h : Is c t seat keeps V vq cov γ 12 mw ms) (hl : mw.count = mw.landed) (ys : ℕ → Fp) :
    ViewOf c (viewOf c mw ys) mw ys := by
  have hall := h.records_all hl
  have hrec := h.records
  rw [hall, List.take_length] at hrec
  have hcl : c.wide.claims.val.length = c.reveals.val.length := hrec.2.1
  have hlen : ∀ s (hs : s < c.reveals.val.length), (c.wide.claims.val[s]'(hcl ▸ hs)).len.val = (c.reveals.val[s]).covers.val.length := by
    intro s hs
    have := congrArg (fun l => l[s]?) hrec.2.2
    simpa [List.getElem?_map, List.getElem?_eq_getElem hs, List.getElem?_eq_getElem (hcl ▸ hs)] using this
  refine ⟨⟨rfl, hcl, h.outputs.1⟩, fun s hs => ?_⟩
  have hs' : s < c.wide.claims.val.length := hcl ▸ hs
  have ho : s < c.outputs.val.length := h.outputs.1 ▸ hs
  refine ⟨_, _, _, List.getElem?_eq_getElem hs', List.getElem?_eq_getElem hs, List.getElem?_eq_getElem ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [viewOf, List.getElem?_eq_getElem hs]
  · simp [viewOf, List.getElem?_eq_getElem hs]
  · simp [viewOf, List.getElem?_eq_getElem hs, hlen s hs]
  · simp [viewOf, List.getElem?_eq_getElem hs']
  · intro i _ p _; simp [viewOf, List.getElem?_eq_getElem hs']
  · intro i _; simp [viewOf, List.getElem?_eq_getElem hs']
  · exact h.ok.2.2 _ (List.getElem_mem ho)
  · intro i; simp [viewOf, List.getElem?_eq_getElem ho]
end Refine.MoulinMajorityFull.Packed
