import Refine.SeedEngine.Proof.Setup.Base
/-! # The set-up: the keys that are due from each maker -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)
variable {s : setup.Setup} {h : Holder} {u : Entry}
namespace Echo

theorem max64 (W : Words64) : Usize.max = 2 ^ 64 - 1 := by
  unfold Words64 at W
  simp [Usize.max, Usize.numBits, W]
theorem total_congr {n j : ℕ} {a b : ℕ → ℕ} (e : ∀ l < n, l ≠ j → a l = b l) : total n j a = total n j b := by
  unfold total
  rw [List.map_congr_left fun l hl => e l (mem_others.1 hl).1 (mem_others.1 hl).2]
theorem total_bump {n j m c : ℕ} {a b : ℕ → ℕ} (ne : m ≠ j) (e : b m = a m + c) (e' : ∀ l, l ≠ m → b l = a l) :
    total n j b = total n j a + if m < n then c else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [total_succ, total_succ, ih]
    by_cases c1 : n = m
    · subst c1; simp [ne, e]; omega
    · rw [e' n c1]
      have : m < n + 1 ↔ m < n := by omega
      simp only [this]; omega
/-- Those among the first k keys that m sends. -/
def got (h : Holder) (k m : ℕ) : List Entry :=
  ((heldBy h.terms h.me).take k).filter fun u => maker h.n u.set = m ∧ h.me ≠ m ∧ h.me ≠ next h.n u.set
theorem got_all (h : Holder) (m : ℕ) : got h (heldBy h.terms h.me).length m = sends h.terms m h.me := by
  rw [got, List.take_length]; rfl
theorem got_succ {k : ℕ} (hu : (heldBy h.terms h.me)[k]? = some u) (m : ℕ) : got h (k + 1) m =
    got h k m ++ if maker h.n u.set = m ∧ h.me ≠ m ∧ h.me ≠ next h.n u.set then [u] else [] := by
  rw [got, List.take_add_one, hu, List.filter_append, got]
  congr 1
  split <;> simp_all
theorem got_length (h : Holder) (k m : ℕ) : (got h k m).length ≤ k :=
  (List.length_filter_le ..).trans (List.length_take_le ..)
/-- The places of these keys for each maker, and their bytes. -/
def Sorted (h : Holder) (k : ℕ) (fr : alloc.vec.Vec (alloc.vec.Vec Usize)) (tot : Usize) : Prop :=
  fr.val.length = h.n ∧ (∀ m (hm : m < fr.val.length), (nats fr.val[m].val).map ((heldBy h.terms h.me)[·]?) = (got h k m).map some) ∧
  tot.val = total h.n h.me (fun m => 32 * (got h k m).length) ∧ tot.val ≤ 32 * k
theorem Sorted.skip {k fr tot} (S : Sorted h k fr tot) (hu : (heldBy h.terms h.me)[k]? = some u)
    (c : maker h.n u.set = h.me ∨ next h.n u.set = h.me) : Sorted h (k + 1) fr tot := by
  have e : ∀ m, got h (k + 1) m = got h k m := fun m => by
    rw [got_succ hu, if_neg (by omega), List.append_nil]
  obtain ⟨h1, h2, h3, h4⟩ := S
  exact ⟨h1, by simpa only [e] using h2, by simpa only [e] using h3, by omega⟩

theorem sort_spec (W : Words64) (H : Is s h) (e : Usize) (he : e.val = (heldBy h.terms h.me).length)
    (fr : alloc.vec.Vec (alloc.vec.Vec Usize)) (hf : fr.val = List.replicate h.n (alloc.vec.Vec.new Usize)) :
    setup.Setup.echo_loop0 ⟨0#usize, e⟩ s.keys.terms.n s.keys.terms.f s.keys.terms.holders s.keys.terms.long s.keys.terms.slots
      s.keys.me s.keys.«name» s.keys.pairs s.keys.sets s.keys.seeds s.keys.crews s.keys.covers s.keys.tag s.keys.origin s.keys.salt s.keys.«seal» s.round s.kems s.own
      s.fresh s.salt s.held s.without s.sealing fr 0#usize ⦃ fr' tot => Sorted h e.val fr' tot ⦄ := by
  have V := H.keys.good
  have hl := heldBy_length V h.me
  have M := max64 W
  have hn := H.keys.n
  have hm := H.keys.me
  have hb := H.keys.n_le
  unfold setup.Setup.echo_loop0
  refine index_loop _ (fun k x => Sorted h k x.1 x.2) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨by simp [hf], fun m hm => by simp [hf, got, nats], ?_, by simp⟩
    simp [got, total]
  · rintro i it it' ⟨f, tot⟩ hi e S
    dsimp only at S
    obtain ⟨u, hu⟩ : ∃ u, (heldBy h.terms h.me)[i.val]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have mem := (mem_heldBy.1 (List.mem_of_getElem? hu)).1
    obtain ⟨m1, m2, -, -, -⟩ := makers_hold V mem
    simp only [setup.Setup.echo_loop0.body, e, bind_tc_ok]
    step with lacking_spec H i hu as ⟨U, hU⟩
    step with makers_spec s.keys.terms.n U (by omega) (by rw [hn, hU]; exact family_outside V mem) as ⟨a, b, ha, hb⟩
    rw [hn, hU] at ha hb
    split
    · rename_i c1
      have c1 : a.val ≠ h.me := by rw [← hm]; simpa [UScalar.eq_equiv] using c1
      split
      · rename_i c2
        have c2 : b.val ≠ h.me := by rw [← hm]; simpa [UScalar.eq_equiv] using c2
        obtain ⟨h1, h2, h3, h4⟩ := S
        have al : a.val < f.val.length := by rw [h1, ha]; exact m1
        step as ⟨v, back, hv, hback⟩
        have vl : v.val.length ≤ i.val := by
          have := congrArg List.length (h2 a.val al)
          simp only [List.length_map, nats_length] at this
          rw [hv, this]; exact got_length ..
        step as ⟨v', hv'⟩
        step as ⟨t', ht'⟩
        refine ⟨(_, _), rfl, by simp [hback, h1], fun m hm => ?_, ?_, by dsimp only; omega⟩
        · dsimp only at hm ⊢
          rw [got_succ hu]
          subst hback
          by_cases c : m = a.val
          · subst c
            rw [if_pos ⟨ha.symm, c1.symm, hb ▸ c2.symm⟩, List.map_append, ← h2 _ al]
            simp [hv', hv, nats, hu]
          · rw [if_neg (by omega), List.append_nil, ← h2 m (by simpa using hm)]
            simp [List.getElem_set_ne (Ne.symm c)]
        · dsimp only
          rw [ht', h3, total_bump (m := a.val) (c := 32) (a := fun m => 32 * (got h i.val m).length)
            (b := fun m => 32 * (got h (i.val + 1) m).length) c1, if_pos (ha ▸ m1)]
          · rw [got_succ hu, if_pos ⟨ha.symm, c1.symm, hb ▸ c2.symm⟩]; simp; omega
          · intro l hl
            rw [got_succ hu, if_neg (by omega), List.append_nil]
      · rename_i c2
        have c2 : b.val = h.me := by rw [← hm]; simpa [UScalar.eq_equiv] using c2
        exact (spec_ok _).2 ⟨_, rfl, S.skip hu (.inr (hb ▸ c2))⟩
    · rename_i c1
      have c1 : a.val = h.me := by rw [← hm]; simpa [UScalar.eq_equiv] using c1
      exact (spec_ok _).2 ⟨_, rfl, S.skip hu (.inl (ha ▸ c1))⟩
  · rintro it it' ⟨f, tot⟩ e S
    simp only [setup.Setup.echo_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, S⟩
end Echo
end Refine.SeedEngine.Proof.Setup
