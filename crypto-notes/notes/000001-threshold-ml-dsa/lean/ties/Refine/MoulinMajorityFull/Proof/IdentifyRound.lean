import Refine.MoulinMajorityFull.Proof.IdentifyColumn
import MoulinMajority.Proof.Selection.SmallJudge
open MoulinMajority
open moulin_majority_full.identify
noncomputable section
namespace Refine.MoulinMajorityFull.Plan
open Classical Aeneas Aeneas.Std Finset moulin_majority_full
variable {G : Setup} {ρ n t : ℕ} {σ : ℕ → Party G}

theorem partiesOf_nums (l : List U8) : partiesOf σ l = (nums l).map σ := by simp [partiesOf, nums]
theorem mem_nums {l : List U8} {s : U8} : s.val ∈ nums l ↔ s ∈ l :=
  List.mem_map_of_injective fun _ _ => UScalar.eq_of_val_eq
theorem Rising.nodup {l : List U8} (h : Rising l) : (nums l).Nodup := (List.pairwise_cons.1 h).2.imp Nat.ne_of_lt
theorem Indexed.sub {l l' : List U8} (h : Indexed n l) (hs : l' ⊆ l) : Indexed n l' := fun s h' => h s (hs h')
theorem fit_mono {s s' : Finset (Party G)} {f : ℕ} {v : Party G → Twin} (h : s ⊆ s') (h' : (fit G.point s' f v).isSome) :
    (fit G.point s f v).isSome := by
  obtain ⟨c, hc⟩ := fit_isSome.1 h'; exact fit_isSome.2 ⟨c, fun j hj => hc j (h hj)⟩
variable (R : Committee G ρ n t σ)
include R
theorem Committee.mem_parties {l : List U8} (hl : Indexed n l) {s : U8} (h : 1 ≤ s.val ∧ s.val ≤ n) : σ s.val ∈ partiesOf σ l ↔ s ∈ l := by
  rw [partiesOf_nums, R.mem_map hl.icc (mem_Icc.2 h), mem_nums]
theorem Committee.same {a b : U8} (ha : 1 ≤ a.val ∧ a.val ≤ n) (hb : 1 ≤ b.val ∧ b.val ≤ n) : σ a.val = σ b.val ↔ a = b :=
  ⟨fun e => UScalar.eq_of_val_eq (R.injOn (by simpa using ha) (by simpa using hb) e), fun e => by rw [e]⟩
theorem Committee.filter_parties {l names : List U8} (hl : Indexed n l) (hn : Indexed n names) :
    (partiesOf σ l).filter (· ∉ partiesOf σ names) = partiesOf σ (l.filter (· ∉ names)) := by
  refine List.filter_map.trans (congrArg _ (List.filter_congr fun s hs => ?_))
  simp only [Function.comp, R.mem_parties hn (hl s hs)]
theorem Committee.filter_pairs {l : List (U8 × U8)} {names : List U8} (hl : Plain n l) (hn : Indexed n names) :
    (pairsOf σ l).filter (Disjoint · (partiesOf σ names).toFinset) = pairsOf σ (l.filter fun e => e.1 ∉ names ∧ e.2 ∉ names) := by
  rw [pairsOf, List.filter_map, pairsOf]
  refine congrArg _ (List.filter_congr fun e he => ?_)
  have := hl e he
  simp only [Function.comp, disjoint_insert_left, disjoint_singleton_left, List.mem_toFinset,
    R.mem_parties hn (s := e.1) (by omega), R.mem_parties hn (s := e.2) (by omega)]
theorem Committee.filter_unpaired {l : List U8} {X : List (U8 × U8)} (hl : Indexed n l) (hX : Plain n X) :
    (partiesOf σ l).filter (fun i => ∀ e ∈ pairsOf σ X, i ∉ e) = partiesOf σ (l.filter fun s => ¬ ∃ e ∈ X, e.1 = s ∨ e.2 = s) := by
  rw [partiesOf, List.filter_map, partiesOf]
  refine congrArg _ (List.filter_congr fun s hs => ?_)
  simp only [Function.comp, pairsOf, List.forall_mem_map, decide_eq_decide, not_exists, not_and]
  refine forall₂_congr fun e he => not_congr ?_
  have := hX e he
  rw [mem_insert, mem_singleton, R.same (hl s hs) (by omega), R.same (hl s hs) (by omega), eq_comm, @eq_comm _ s]

variable {m : Misfit} (hF : Formed n (G.f ρ) m) {x : Party G → Vals} (hR : Reads ρ σ m x) {U : List U8} (hU : U ⊆ m.parties.val)
include hF hR hU
theorem misfit_none (h : ∀ c ∈ m.values.val, ColFits (G.f ρ) m.parties.val (nums U) c) : misfitValue ρ x (partiesOf σ U) = none := by
  obtain ⟨κ, -, h1, h2⟩ := hR
  refine dif_neg fun ⟨k, hk⟩ => ?_
  suffices (fit G.point (partiesOf σ U).toFinset (G.f ρ) (x · k)).isSome by rw [hk] at this; simp at this
  by_cases hκ : ∃ j < m.values.val.length, κ j = k
  · obtain ⟨j, hj, rfl⟩ := hκ
    obtain ⟨w, hw⟩ := h1 j hj
    rw [partiesOf_nums]
    exact (fit_col R hF.indexed (v := (x · (κ j))) hw (List.map_subset _ hU)).2 (h _ (List.getElem_mem _))
  · exact fit_mono (fun i hi => List.mem_toFinset.2 (List.map_subset _ hU (List.mem_toFinset.1 hi))) (h2 k fun j hj e => hκ ⟨j, hj, e⟩)
theorem misfit_some {k : ℕ} (hk : k < m.values.val.length) (h : ¬ ColFits (G.f ρ) m.parties.val (nums U) m.values.val[k])
    (h' : ∀ j (h : j < m.values.val.length), j < k → ColFits (G.f ρ) m.parties.val (nums U) m.values.val[j]) :
    ∃ v w, misfitValue ρ x (partiesOf σ U) = some v ∧
      ∀ s ∈ nums m.parties.val, v (σ s) = shareAt m.parties.val m.values.val[k] s + curve (G.f ρ) w s := by
  obtain ⟨κ, hm, h1, h2⟩ := hR
  have col j (hj : j < m.values.val.length) : (fit G.point (partiesOf σ U).toFinset (G.f ρ) (x · (κ j))).isSome ↔
      ColFits (G.f ρ) m.parties.val (nums U) m.values.val[j] := by
    obtain ⟨w, hw⟩ := h1 j hj
    rw [partiesOf_nums]
    exact fit_col R hF.indexed (v := (x · (κ j))) hw (List.map_subset _ hU)
  have h0 : fit G.point (partiesOf σ U).toFinset (G.f ρ) (x · (κ k)) = none := by
    rw [← Option.not_isSome_iff_eq_none, col k hk]; exact h
  have he : ∃ k, fit G.point (partiesOf σ U).toFinset (G.f ρ) (x · k) = none := ⟨_, h0⟩
  have hf : Nat.find he = κ k := by
    refine (Nat.find_eq_iff he).2 ⟨h0, fun i hi => ?_⟩
    rw [← ne_eq, ← Option.isSome_iff_ne_none]
    by_cases hκ : ∃ j < m.values.val.length, κ j = i
    · obtain ⟨j, hj, rfl⟩ := hκ
      exact (col j hj).2 (h' j hj (hm.lt_iff_lt.1 hi))
    · exact fit_mono (fun i hi => List.mem_toFinset.2 (List.map_subset _ hU (List.mem_toFinset.1 hi))) (h2 i fun j hj e => hκ ⟨j, hj, e⟩)
  obtain ⟨w, hw⟩ := h1 k hk
  exact ⟨(x · (κ k)), w, by rw [misfitValue, dif_pos he, hf], hw⟩
omit hR hU in
theorem identify_round {p : Selector G} {names o : List U8} {pairs : List (U8 × U8)} (hn : Indexed n names) (hp : Plain n pairs)
    (hm : p.matched = pairsOf σ pairs) {v : Party G → Twin} {w : ℕ → Twin} {c : Column}
    (hv : misfitValue ρ x (partiesOf σ (m.parties.val.filter (· ∉ names))) = some v)
    (hw : ∀ s ∈ nums m.parties.val, v (σ s) = shareAt m.parties.val c s + curve (G.f ρ) w s)
    {X : List (U8 × U8)} (hX : X = pairs.filter fun e => e.1 ∉ names ∧ e.2 ∉ names)
    (ho : nums o = colOff (G.f ρ) (2 * G.f ρ + 1 - (names.length + X.length)) m.parties.val
      (nums ((m.parties.val.filter (· ∉ names)).filter fun s => ¬ ∃ e ∈ X, e.1 = s ∨ e.2 = s)) c) (N : ℕ) :
    blameByDecoding ρ p (partiesOf σ m.parties.val) x (N + 1) (partiesOf σ names) = if o.filter (· ∉ names) = [] then (partiesOf σ names, some v)
      else blameByDecoding ρ p (partiesOf σ m.parties.val) x N (partiesOf σ (names ++ o.filter (· ∉ names))) := by
  have hos : o ⊆ m.parties.val := fun s hs => mem_nums.1 ((colOff_sublist _ _ _ _ _).subset (ho ▸ mem_nums.2 hs))
  have hXp : Plain n X := hp.sub (hX ▸ List.filter_sublist.subset)
  set Y := (m.parties.val.filter (· ∉ names)).filter fun s => ¬ ∃ e ∈ X, e.1 = s ∨ e.2 = s with hY
  have hYs : Y.Sublist m.parties.val := List.filter_sublist.trans List.filter_sublist
  have hoff := off_col R hF.indexed hw (List.map_subset _ hYs.subset) (hF.rising.nodup.sublist (hYs.map _))
    (2 * G.f ρ + 1 - (names.length + X.length))
  rw [← ho, ← partiesOf_nums, ← partiesOf_nums, ← partiesOf_nums] at hoff
  have hnil : o.filter (· ∉ names) = [] ↔ (partiesOf σ o).filter (· ∉ partiesOf σ names) = [] := by
    rw [R.filter_parties (hF.indexed.sub hos) hn, partiesOf, List.map_eq_nil_iff]
  have happ : partiesOf σ (names ++ o.filter (· ∉ names)) = partiesOf σ names ++ (partiesOf σ o).filter (· ∉ partiesOf σ names) := by
    rw [R.filter_parties (hF.indexed.sub hos) hn, partiesOf, List.map_append]; rfl
  rw [blameByDecoding]
  simp only [R.filter_parties hF.indexed hn, hv, Option.elim_some, hm, R.filter_pairs hp hn, ← hX,
    R.filter_unpaired (hF.indexed.sub List.filter_sublist.subset) hXp, ← hY, hnil, happ, hoff]
  cases hd : MoulinMajority.decode ρ v (partiesOf σ Y) with
  | none => simp
  | some a =>
    have hl : (off ρ v a (partiesOf σ Y)).length ≤ Y.length := (List.length_filter_le _ _).trans (by simp [partiesOf])
    have hc : (off ρ v a (partiesOf σ m.parties.val)).filter (· ∉ partiesOf σ names) =
        off ρ v a (partiesOf σ (m.parties.val.filter (· ∉ names))) := by
      rw [← R.filter_parties hF.indexed hn, off, off, List.filter_comm]
    have e1 : (partiesOf σ Y).length = Y.length := by simp [partiesOf]
    have e2 : (partiesOf σ names).length = names.length := by simp [partiesOf]
    have e3 : (pairsOf σ X).length = X.length := by simp [pairsOf]
    have e4 : (nums Y).length = Y.length := by simp [nums]
    simp only [Option.elim_some, e1, e2, e3, e4]
    by_cases hlt : Y.length - (off ρ v a (partiesOf σ Y)).length < 2 * G.f ρ + 1 - (names.length + X.length)
    · rw [if_pos (by omega), if_pos hlt, if_pos List.filter_nil]
    · rw [if_neg (by omega), if_neg hlt, hc, if_neg (off_ne_nil (misfitValue_spec hv) a)]
end Refine.MoulinMajorityFull.Plan
