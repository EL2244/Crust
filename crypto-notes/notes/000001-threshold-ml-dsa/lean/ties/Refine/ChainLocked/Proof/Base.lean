import Refine.ChainLocked.Statement
import Refine.Maps.All
import Refine.Freshet.Proof.Base
import Refine.Chain.Proof.Bytes
/-! # Shared lemmas: numbers as bytes, maps read as lists and functions, and the walks of maps.rs -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Maps
open alloc.collections.btree.map (BTreeMap)

theorem be_eq (n k : ℕ) : _root_.Consensus.be n k = Refine.Freshet.Spec.be n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [_root_.Consensus.be, ih, Refine.Freshet.Spec.be, Refine.Freshet.Spec.be, le_succ, List.reverse_cons]
@[simp] theorem key_nat (k : ℕ) : key k = k := rfl
instance [Ext] {N} : Cmp (chain_locked.Array.Insts.CoreCmpOrd N core.cmp.OrdU8) := ⟨array_cmp _⟩

section maps
variable {ty : UScalarTy} {V W : Type} (f : V → W)
/-- The entries of a list, read. -/
def entries (l : List (UScalar ty × V)) : List (ℕ × W) := l.map fun x => (x.1.val, f x.2)
theorem listOf_eq (m : BTreeMap (UScalar ty) V Global) : listOf f m = entries f m.items := rfl
@[simp] theorem entries_length (l : List (UScalar ty × V)) : (entries f l).length = l.length := List.length_map _
theorem entries_filter (l : List (UScalar ty × V)) (p : ℕ → Bool) :
    entries f (l.filter fun x => p x.1.val) = (entries f l).filter fun x => p x.1 := by
  simp [entries, List.filter_map, Function.comp_def]
theorem look_entries (l : List (UScalar ty × V)) (k : ℕ) : look (entries f l) k = (look l k).map f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [entries, List.map_cons, look_cons, look_cons, ← entries, ih]
    by_cases e : x.1.val = k <;> simp [e]
theorem entries_put (l : List (UScalar ty × V)) (k : UScalar ty) (v : V) :
    entries f (put l k v) = put (entries f l) k.val (f v) := by
  simp [entries, Maps.put, Maps.below, above, List.filter_map, Function.comp_def]
theorem entries_drop (l : List (UScalar ty × V)) (k : ℕ) : entries f (drop l k) = drop (entries f l) k := by
  simp [entries, drop, List.filter_map, Function.comp_def]
theorem rises_entries {l : List (UScalar ty × V)} : Rises (entries f l) ↔ Rises l := by
  simp [Rises, entries, List.pairwise_map]
/-- A list with rising keys below b has at most b entries. -/
theorem Rises.length_le {l : List (UScalar ty × V)} (h : Rises l) {b : ℕ} (hb : ∀ x ∈ l, x.1.val < b) : l.length ≤ b := by
  have := (List.subperm_of_subset h.nodup (l₂ := List.range b) fun k hk => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk; simpa using hb x hx).length_le
  simpa using this
end maps

variable {V : Type}
@[step] theorem keys_spec (m : BTreeMap U64 V Global) (h : m.items.length ≤ Usize.max) :
    maps.keys m ⦃ r => r.val = m.items.map (·.1) ⦄ := by
  unfold maps.keys maps.keys_loop
  step as ⟨it, hit⟩
  refine yields_loop _ it.items (fun pre (out : alloc.vec.Vec U64) => out.val = pre) _ ?_ ?_ (yields_keys it) [] _ rfl rfl
  · intro s s' st e hI
    simp [maps.keys_loop.body, e, hI, hit]
  · intro pre x rest s s' st hall e hI
    have : pre.length < m.items.length := by have := congrArg List.length hall; simp [hit] at this; omega
    simp only [maps.keys_loop.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    exact .inl ⟨_, rfl, by rw [ho, hI]⟩
/-- The key lies from least up to below the end. -/
def Inside (least : U64) (stop : Option U64) (k : ℕ) : Prop := least.val ≤ k ∧ ∀ e ∈ stop, k < e.val
@[step] theorem outside_spec (k least : U64) (stop : Option U64) :
    maps.outside k least stop ⦃ b => b = true ↔ ¬ Inside least stop k.val ⦄ := by
  unfold maps.outside Inside
  cases stop <;> simp only [] <;> (try split) <;> simp <;> scalar_tac
@[step] theorem keep_spec (m : BTreeMap U64 V Global) (least stop) (hr : Rises m.items) (h : m.items.length ≤ Usize.max) :
    maps.keep m least stop ⦃ r => r.items = m.items.filter fun x => Inside least stop x.1.val ⦄ := by
  unfold maps.keep maps.keep_loop
  step as ⟨ks, hks⟩
  refine index_loop _ (fun i (z : BTreeMap U64 V Global) => z.items = m.items.filter fun x =>
    x.1 ∈ ks.val.take i → Inside least stop x.1.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' z hi e hI
    have hz : Rises z.items := hI ▸ hr.filter _
    have hl : i.val < ks.val.length := by simpa using hi
    simp only [maps.keep_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨b, hb⟩
    have ht : ks.val.take (i.val + 1) = ks.val.take i.val ++ [k] := by
      rw [hk, List.take_succ_eq_append_getElem hl, getElem!_pos ks.val i.val hl]
    split
    · step as ⟨k', hk'⟩
      step as ⟨_, z', _, hz'⟩
      refine ⟨_, rfl, ?_⟩
      have : k' = k := by rw [hk, hk']
      rw [hz', hI, drop, List.filter_filter, ht, this]
      refine List.filter_congr fun x _ => ?_
      have hb' := hb.1 ‹_›
      by_cases ex : x.1 = k
      · simp [ex, hb']
      · have : x.1.val ≠ k.val := fun c => ex (UScalar.eq_of_val_eq c)
        simp [ex, this]
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hI, ht]
      refine List.filter_congr fun x _ => ?_
      have hb' : Inside least stop k.val := by by_contra c; exact ‹¬ b = true› (hb.2 c)
      by_cases ex : x.1 = k <;> simp [ex, hb']
  · intro it it' z e hI
    simp only [maps.keep_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hI]
    refine List.filter_congr fun x hx => ?_
    have : x.1 ∈ ks.val := hks ▸ List.mem_map_of_mem hx
    simp [this]

end Refine.ChainLocked
