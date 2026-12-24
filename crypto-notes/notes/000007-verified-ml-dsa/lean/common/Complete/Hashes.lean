import Complete.Defs
import Signer.MasksB
/-! Calls of the hash functions on points that the table does not hold. -/
namespace MlDsa.Complete
open Skel Skel.Prog Skel.Dist Classical Orc
open Problems (Y)
open FinSum (univ)
open Problems (askAll)

namespace Calls
theorem odds_le_one (T : Orc Bool) (τ : Tab) : odds T τ ≤ 1 := E_test_le_one _ fun _ => ⟨ind_nonneg _, ind_le_one _⟩
theorem odds_ret (b : Bool) (τ : Tab) : odds (.ret b) τ = ind b := by simp [odds, run]
theorem odds_bind {α : Type} (T : Orc α) (f : α → Orc Bool) (τ : Tab) :
    odds (T.bind f) τ = (T.run (lazy (univ Y)) τ).E fun r => odds (f r.1) r.2 := E_run_bind ..

/-- The inputs in a table. -/
def inputs (τ : Tab) : List Bytes := τ.map (·.1.2.1)
theorem look_free {τ : Tab} {x : Bytes} (h : x ∉ inputs τ) (d : Dom) (i : Nat) : look τ (d, x, i) = none :=
  Classical.byContradiction fun c => by
    obtain ⟨e, m, z⟩ := look_ne_none c
    exact h (List.mem_map.2 ⟨e, m, by rw [z]⟩)
/-- τ' has at most k more entries than τ, on inputs in xs. -/
def Grown (τ τ' : Tab) (k : Nat) (xs : List Bytes) : Prop := τ'.length ≤ τ.length + k ∧ ∀ x ∈ inputs τ', x ∈ inputs τ ∨ x ∈ xs

theorem askAll_fresh (l : List XQ) (hn : l.Nodup) (τ : Tab) (h : ∀ x ∈ l, look τ x = none) (g : List Y × Tab → Rat) :
    ((askAll l).run (lazy (univ Y)) τ).E g = (iid (unif (univ Y)) l.length).E fun ys => g (ys, (l.zip ys).reverse ++ τ) := by
  induction l generalizing τ g with
  | nil => simp [askAll, run, iid]
  | cons x l ih =>
    have n := List.nodup_cons.1 hn
    simp only [askAll, run, E_bind, List.length_cons, iid, E_map]
    rw [E_lazy_none (h x List.mem_cons_self)]
    refine E_congr _ fun y => ?_
    rw [E_run_map, ih n.2]
    · simp
    · intro z hz
      simp only [look]
      rw [if_neg fun (e : x = z) => n.1 (e ▸ hz)]
      exact h z (List.mem_cons_of_mem _ hz)

theorem length_join {n : Nat} {ys : List Y} (h : ys.length = (n + 63) / 64) : (join n ys).length = n := by
  have e : ∀ l : List Y, (l.flatMap Problems.bytesOf).length = 64 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons y l ih => rw [List.flatMap_cons, List.length_append, ih, Problems.PF.bytesOf_length, List.length_cons]; omega
  rw [join, List.length_take, e, h]; omega

/-- The output on fresh points is uniform. -/
theorem hash_le (d : Dom) (x : Bytes) (n : Nat) (f : Bytes → Orc Bool) (τ : Tab) (G : Bytes → Rat)
    (h : ∀ i, i < (n + 63) / 64 → look τ (d, x, i) = none)
    (hf : ∀ s τ', s.length = n → Grown τ τ' ((n + 63) / 64) [x] → odds (f s) τ' ≤ G s) :
    odds ((hash d x n).bind f) τ ≤ (octets n).E G := by
  rw [hash_eq, map_bind', odds_bind, askAll_fresh _ (nodup_pts ..) _ fun p hp => by
    obtain ⟨a, b, c⟩ := mem_pts.1 hp
    obtain ⟨_, _, _⟩ := p
    cases a; cases b; exact h _ c, length_pts, ← iid_hash]
  refine E_mono_supp fun ys hy => hf _ _ (length_join (iid_length _ _ hy)) ⟨?_, fun z hz => ?_⟩
  · rw [List.length_append, List.length_reverse, List.length_zip, length_pts]; omega
  · obtain ⟨e, m, rfl⟩ := List.mem_map.1 hz
    rcases List.mem_append.1 m with m | m
    · exact .inr (List.mem_singleton.2 (mem_pts.1 (List.of_mem_zip (List.mem_reverse.1 m)).1).2.1)
    · exact .inl (List.mem_map.2 ⟨e, m, rfl⟩)

theorem hashes_le (d : Dom) (n : Nat) (xs : List Bytes) (hn : xs.Nodup) (f : List Bytes → Orc Bool) (τ : Tab) (G : List Bytes → Rat)
    (h : ∀ x ∈ xs, x ∉ inputs τ) (hf : ∀ s τ', Grown τ τ' ((n + 63) / 64 * xs.length) xs → odds (f s) τ' ≤ G s) :
    odds ((xs.mapM fun x => hash d x n).bind f) τ ≤ (iid (octets n) xs.length).E G := by
  induction xs generalizing f τ G with
  | nil =>
    simp only [iid, List.length_nil, E_pure]
    exact hf [] τ ⟨Nat.le_add_right .., fun _ => .inl⟩
  | cons x xs ih =>
    have m := List.nodup_cons.1 hn
    rw [mapM_cons', bind_bind]
    simp only [List.length_cons, iid, E_bind, E_map]
    refine hash_le _ _ _ _ _ _ (fun i _ => look_free (h x List.mem_cons_self) d i) fun s τ' _ g => ?_
    rw [map_bind']
    refine ih m.2 _ _ _ (fun z hz c => ?_) fun l τ'' g' => hf _ _ ⟨?_, fun z hz => ?_⟩
    · rcases g.2 z c with c | c
      · exact h z (List.mem_cons_of_mem _ hz) c
      · exact m.1 (List.mem_singleton.1 c ▸ hz)
    · have := g.1; have := g'.1
      rw [List.length_cons, Nat.mul_succ]; omega
    · rcases g'.2 z hz with c | c
      · exact (g.2 z c).imp id fun c => by rw [List.mem_singleton.1 c]; exact List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ c)

/-- A value that takes each string with chance at most p meets a list l with chance at most |l| p. -/
theorem hit_le {α : Type} (D : Skel.Dist α) (f : α → Bytes) {p : Rat} (h : ∀ x, D.Pr (fun a => decide (f a = x)) ≤ p) (l : List Bytes) :
    D.E (fun a => ind (decide (f a ∈ l))) ≤ l.length * p := by
  refine Rat.le_trans (E_le_lsum_of_cover D l (h := fun x a => ind (decide (f a = x))) fun a _ => ?_) ?_
  · by_cases c : f a ∈ l
    · refine Rat.le_trans ?_ (le_lsum_of_mem (f := fun x => ind (decide (f a = x))) (fun _ _ => ind_nonneg _) c)
      simp [c]
    · rw [decide_eq_false c]; exact lsum_nonneg fun _ _ => ind_nonneg _
  · exact Rat.le_trans (lsum_le fun x _ => h x) (le_of_eq' (lsum_const ..))
theorem octets_hit (n : Nat) (l : List Bytes) : (octets n).E (fun a => ind (decide (a ∈ l))) ≤ l.length * (1 / 256) ^ n :=
  hit_le _ id (fun x => Rat.le_trans (le_of_eq' (E_congr _ fun b => by
    by_cases c : x = b
    · simp [c]
    · rw [if_neg c]; exact congrArg ind (decide_eq_false fun (e : b = x) => c e.symm))) (Signer.Sd.Mk.octets_point n x)) l
end Calls
end MlDsa.Complete
