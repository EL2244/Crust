import Refine.NunatakCores.Proof.Coordinator.Sums.Add
import Refine.SeedEngine.Proof.K
import Refine.SeedEngine.Proof.Fq
import Refine.SeedEngine.Proof.Plan.Codes
/-! # The private sums of the tags -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Proof
open Sums
namespace Sums
abbrev Pair := seed_engine.fq.F × seed_engine.k.K
/-- The terms over F and over K in 64 bytes. -/
def good (b : Bytes) : Prop := (unpackQ 11 (b.take 32)).isSome
def termF (b : Bytes) : F := fOf ((unpackQ 11 (b.take 32)).getD [])
def termK (b : Bytes) : K := kOf (b.drop 32)
def AllRedF (s : List Pair) : Prop := ∀ x ∈ s, Red x.1.val
def el (x : Pair) : F × K := (elF x.1, elK x.2)

theorem add_tags_spec (W : Words64) (sums : Slice Pair) (v : Usize) (part : Slice U8) (hv : v.val < sums.val.length) (hp : 64 ≤ part.val.length)
    (hr : AllRedF sums.val) :
    coordinator.add_tags sums v part ⦃ r s => let b := (bytes part.val).take 64
      AllRedF s.val ∧ s.val.length = sums.val.length ∧ (r = .Ok () ↔ good b) ∧
      (good b → s.val.map el = (sums.val.map el).modify v.val (· + (termF b, termK b))) ⦄ := by
  unfold coordinator.add_tags
  step as ⟨f, k0, e0⟩
  step as ⟨a, ea⟩
  step with take_f_spec W as ⟨r, hr'⟩
  have e32 : bytes a.val = ((bytes part.val).take 64).take 32 := by rw [ea, List.take_take]; simp [List.slice, bytes_take]
  rw [e32] at hr'
  rcases Take.cases hr' with ⟨rfl, e⟩ | ⟨x, l, rfl, e, hx⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, good, e, hr]
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have rf : Red f.val := hr (f, k0) (e0 ▸ List.getElem_mem _)
    have rx : Red x.val := fun y hy => unpackQ_lt e _ (hx ▸ List.mem_map.2 ⟨y, hy, rfl⟩)
    step with plusF_spec f x rf rx as ⟨f1, hf1⟩
    step as ⟨f', k1, e1⟩
    step as ⟨c, ec⟩
    step with decodeK_spec c (by scalar_tac) as ⟨y, ey⟩
    step as ⟨z, ez⟩
    step as ⟨s, es⟩
    have g : good ((bytes part.val).take 64) := by simp only [good, e]; rfl
    refine ⟨fun w hw => ?_, by simp [es], by simp [g], fun _ => ?_⟩
    · rw [es, Slice.set_val_eq] at hw
      rcases List.mem_or_eq_of_mem_set hw with h | rfl
      exacts [hr w h, hf1.1]
    · have k10 : k1 = k0 := (congrArg Prod.snd (e1.trans e0.symm) :)
      rw [es, Slice.set_val_eq, List.map_set, List.modify_eq_set_getElem? , List.getElem?_map, List.getElem?_eq_getElem hv, ← e0]
      simp only [Option.map_some, Option.map_eq_map, Option.getD_some, el, termF, termK, e, hf1.2, ez, k10, ey, ec, Prod.mk_add_mk, ← hx,
        bytes_drop, List.drop_take]
      rfl

/-- Before entry o of signer j, the term of j' toward v has been added. -/
def Before (j o j' v : ℕ) : Prop := v ≠ j' ∧ (j' < j ∨ j' = j ∧ (if v < j then v else v - 1) < o)
def Tagging (t : ℕ) (b : ℕ → ℕ → Bytes) (j o : ℕ) (s : alloc.vec.Vec Pair × Bool) : Prop :=
  AllRedF s.1.val ∧ s.1.val.length = t ∧ (s.2 = true ↔ ∀ j' < t, ∀ v < t, Before j o j' v → good (b j' v)) ∧
    (s.2 = true → ∀ v < t, (s.1.val.map el)[v]? = some (∑ j' ∈ (Finset.range t).filter (Before j o · v), (termF (b j' v), termK (b j' v))))
theorem Tagging.congr {t b j o j1 o1 s} (h : Tagging t b j o s) (e : ∀ j' < t, ∀ v < t, Before j o j' v ↔ Before j1 o1 j' v) :
    Tagging t b j1 o1 s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3.trans (forall₂_congr fun j' a => forall₂_congr fun v c => by rw [e j' a v c]), fun g v hv => ?_⟩
  rw [h4 g v hv, Finset.filter_congr fun j' hj => e j' (Finset.mem_range.1 hj) v hv]
theorem Tagging.next {t b j o s g} (h : Tagging t b j o (s, g)) (hj : j < t) (ho : o + 1 < t) {v : ℕ} (hv : v = if o < j then o else o + 1)
    {s' : alloc.vec.Vec Pair} {c : Bool} (h1 : AllRedF s'.val) (h2 : s'.val.length = t) (h3 : c = true ↔ good (b j v))
    (h4 : good (b j v) → s'.val.map el = (s.val.map el).modify v (· + (termF (b j v), termK (b j v)))) :
    Tagging t b j (o + 1) (s', g && c) := by
  obtain ⟨-, -, k3, k4⟩ := h
  have vt : v < t := by split at hv <;> omega
  have step : ∀ j' w, Before j (o + 1) j' w ↔ Before j o j' w ∨ j' = j ∧ w = v := by
    intro j' w; unfold Before; split at hv <;> split <;> omega
  have fresh : ¬ Before j o j v := by unfold Before; split at hv <;> split <;> omega
  refine ⟨h1, h2, ?_, fun gc w hw => ?_⟩
  · simp only [Bool.and_eq_true, h3, step]
    rw [show g = true ↔ _ from k3]
    refine ⟨fun ⟨x, y⟩ j' a w c d => ?_, fun x => ⟨fun j' a w c d => x j' a w c (.inl d), x j hj v vt (.inr ⟨rfl, rfl⟩)⟩⟩
    rcases d with d | ⟨rfl, rfl⟩
    exacts [x j' a w c d, y]
  · obtain ⟨g1, c1⟩ := Bool.and_eq_true_iff.1 gc
    rw [h4 (h3.1 c1), List.getElem?_modify, k4 g1 w hw]
    by_cases e : v = w
    · subst e
      have : (Finset.range t).filter (Before j (o + 1) · v) = insert j ((Finset.range t).filter (Before j o · v)) := by
        ext j'; simp only [step, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, and_true]
        exact ⟨fun ⟨a, c⟩ => c.elim (fun c => .inr ⟨a, c⟩) .inl, fun c => c.elim (fun c => ⟨c ▸ hj, .inr c⟩) fun ⟨a, c⟩ => ⟨a, .inl c⟩⟩
      rw [this, Finset.sum_insert (by simp [fresh]), add_comm (_, _)]
      exact congrArg some (if_pos rfl)
    · rw [Finset.filter_congr (p := (Before j (o + 1) · w)) (q := (Before j o · w)) fun j' _ => by simp [step, Ne.symm e]]
      exact congrArg some (if_neg e)

theorem row_spec (W : Words64) (answers : Slice (alloc.vec.Vec U8)) (i j n : Usize) (s g) (hj : j.val < answers.val.length)
    (hn : n.val + 1 = answers.val.length) (ha : ∀ a ∈ answers.val, i.val + 64 * n.val ≤ a.val.length)
    (h : Tagging answers.val.length (toward (strings answers.val) i.val) j.val 0 (s, g)) :
    coordinator.tags_loop0_loop0 ⟨0#usize, n⟩ answers i s g j ⦃ s' g' =>
      Tagging answers.val.length (toward (strings answers.val) i.val) (j.val + 1) 0 (s', g') ⦄ := by
  unfold coordinator.tags_loop0_loop0
  refine index_loop _ (Tagging answers.val.length (toward (strings answers.val) i.val) j.val) _ _ _ _ (by simp) h ?_ ?_
  · rintro o it it' ⟨s, g⟩ ho e h
    have hl := ha _ (List.getElem_mem hj)
    have := answers.val[j.val].property
    have := answers.property
    simp only [coordinator.tags_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    have pick : (if o < j then ok o else o + 1#usize : Result Usize) ⦃ v => v.val = if o.val < j.val then o.val else o.val + 1 ⦄ := by
      split
      · simp_all
      · step as ⟨v, hv⟩; rw [if_neg (by scalar_tac), hv]
    step with pick as ⟨v, hv⟩
    step as ⟨a, ea⟩
    subst ea
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    step as ⟨p, ep⟩
    have l1 : s.slice.val.length = answers.val.length := h.2.1
    step with add_tags_spec W s.slice v p (by split at hv <;> omega) (by rw [ep]; simp; omega) h.1 as ⟨r, s2, r1, r2, r3, r4⟩
    step with is_ok_spec as ⟨c, hc⟩
    have eb : (bytes p.val).take 64 = toward (strings answers.val) i.val j.val v.val := by
      rw [ep, toward, bytes_drop, getElem!_pos _ _ (by simpa [strings]), ey, ex]
      simp only [strings, List.getElem_map]
      congr 4; split at hv <;> split <;> omega
    rw [eb] at r3 r4
    exact ⟨_, rfl, h.next hj (by omega) hv r1 (r2.trans l1) (hc.trans r3) r4⟩
  · rintro it it' ⟨s, g⟩ e h
    simp only [coordinator.tags_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.congr fun j' a v c => ?_⟩
    unfold Before; split <;> split <;> omega

theorem write_spec (W : Words64) (sums : alloc.vec.Vec Pair) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (n : Usize) (hs : sums.val.length = n.val)
    (hr : AllRedF sums.val) (ho : out.val = List.replicate n.val (alloc.vec.Vec.new U8)) :
    coordinator.tags_loop1 ⟨0#usize, n⟩ sums out ⦃ r => strings r.val = (sums.val.map el).map fun x => fBytes x.1 ++ kBytes x.2 ⦄ := by
  unfold coordinator.tags_loop1
  have M := Take.usize_max W
  refine spec_mono (map_loop (·.val) _ (fun v (x : alloc.vec.Vec U8) => ∀ y ∈ sums.val[v]?, bytes x.val = fBytes (elF y.1) ++ kBytes (elK y.2))
    _ out (by simp [ho]) ?_ ?_) ?_
  · intro v it it' x hv e h0 h1
    have hx : x.val[v.val]'(by omega) = alloc.vec.Vec.new U8 := by
      rw [← getElem!_pos x.val _ (by omega), h1, getElem!_pos _ _ (by simpa [ho])]; simp [ho]
    simp only [coordinator.tags_loop1.body, e, bind_tc_ok]
    step as ⟨a, back, ea, eb⟩
    step as ⟨f, k0, e0⟩
    rw [hx] at ea
    step with put_f_spec W a f (by simp [ea]) (hr (f, k0) (e0 ▸ List.getElem_mem _)) as ⟨a1, e1⟩
    step as ⟨f', k1, e2⟩
    have hl : (back a1).val.length = n.val := by simp [eb, h0]
    step as ⟨a2, back2, e3, e4⟩
    have e5 : a2 = a1 := by simp [e3, eb]
    have l1 : a1.val.length = 32 := by rw [← bytes_length, e1, ea]; simp [fBytes, pack, (Batch.fCoeffs_spec _).1]
    step with encodeK_spec k1 a2 (by rw [e5]; omega) as ⟨a3, e6⟩
    refine ⟨_, a3, rfl, by simp [e4, eb], fun y hy => ?_⟩
    rw [List.getElem?_eq_getElem (by omega)] at hy
    cases hy
    rw [e6, e5, e1, ea, ← e0, show k1 = k0 from (congrArg Prod.snd (e2.trans e0.symm) :)]; simp
  · intro it it' x e; simp [coordinator.tags_loop1.body, e]
  · rintro r ⟨h1, h2⟩
    refine List.ext_getElem (by simp [strings, h1, hs]) fun v v1 v2 => ?_
    have v1 : v < n.val := by simpa [strings, h1] using v1
    have := h2 v v1 _ (List.getElem?_eq_getElem (by omega))
    rw [getElem!_pos r.val _ (by omega)] at this
    simpa [strings, el] using this
end Sums

theorem tags_spec (W : Words64) (answers : Slice (alloc.vec.Vec U8)) (i : Usize) (ht : 0 < answers.val.length)
    (ha : ∀ a ∈ answers.val, i.val + 64 * (answers.val.length - 1) ≤ a.val.length) :
    coordinator.tags answers i ⦃ r => Matches (fun v l => strings v.val = l) r (orElse .Malformed (tagSums (strings answers.val) i.val)) ⦄ := by
  unfold coordinator.tags coordinator.tags_loop0
  step with alloc.vec.from_elem_spec (BuiltinClone Pair) (seed_engine.fq.F.ZERO, seed_engine.k.K.ZERO) answers.len rfl as ⟨s0, hs0, _⟩
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) answers.len (vec_clone _) as ⟨o0, ho0, _⟩
  have hn : (strings answers.val).length = answers.val.length := by simp [strings]
  refine spec_bind (index_loop _ (fun j => Tagging answers.val.length (toward (strings answers.val) i.val) j 0)
    (Tagging answers.val.length (toward (strings answers.val) i.val) answers.val.length 0) _ _ _ (by simp) ?_ ?_ ?_) ?_
  · refine ⟨fun x hx => ?_, by simp [hs0], by simp [Before], fun _ v hv => ?_⟩
    · rw [hs0] at hx; rw [List.eq_of_mem_replicate hx]; exact isF_zero.1
    · simp [hs0, Before, hv, el, isF_zero.2]
  · rintro j it it' ⟨s, g⟩ hj e h
    simp only [coordinator.tags_loop0.body, e, bind_tc_ok]
    step as ⟨n, en⟩
    have en : n.val + 1 = answers.val.length := by scalar_tac
    step with row_spec W answers i j n s g (by simpa using hj) en (fun a h => by have := ha a h; rwa [← en] at this) h as ⟨s', g', h'⟩
    exact ⟨_, rfl, h'⟩
  · rintro it it' ⟨s, g⟩ e h
    simp only [coordinator.tags_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  · rintro ⟨s, g⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    step with write_spec W s o0 answers.len (by simpa using h2) h1 ho0 as ⟨o, ho⟩
    have all : ∀ j < answers.val.length, ∀ v, Before answers.val.length 0 j v ↔ v ≠ j := fun j hj v => by simp [Before, hj]
    have iff : g = true ↔ ∀ j < answers.val.length, ∀ v < answers.val.length, v ≠ j → good (toward (strings answers.val) i.val j v) :=
      h3.trans (forall₂_congr fun j a => forall₂_congr fun v _ => by rw [all j a])
    unfold tagSums
    simp only [hn]
    split
    · rename_i gt
      refine (spec_ok _).2 (Take.accept (if_pos (iff.1 gt)) ?_)
      rw [ho]
      refine List.ext_getElem? fun v => ?_
      by_cases hv : v < answers.val.length
      · rw [List.getElem?_map, h4 gt v hv, List.getElem?_map, List.getElem?_range hv,
          show (Finset.range answers.val.length).filter (Before answers.val.length 0 · v) = (Finset.range answers.val.length).erase v by
            ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
            exact ⟨fun ⟨a, c⟩ => ⟨((all j a v).1 c).symm, a⟩, fun ⟨c, a⟩ => ⟨a, (all j a v).2 c.symm⟩⟩]
        simp [Prod.fst_sum, Prod.snd_sum, termF, termK]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rename_i gt
      exact (spec_ok _).2 (Take.refuse (if_neg fun c => gt (iff.2 c)))
theorem tagSums_sizes {answers i l} (h : tagSums answers i = some l) : Sizes l answers.length 64 := by
  unfold tagSums at h
  dsimp only at h
  split at h
  · cases h
    refine ⟨by simp, fun m hm => ?_⟩
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hm
    simp [fBytes, kBytes, pack, (Batch.fCoeffs_spec _).1]
  · cases h

end Refine.NunatakCores.Proof.Coord
