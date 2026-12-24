import Refine.FrazilRobust.Proof.Commit.Form
/-! # The coordinator reads and adds Commits -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.sources (Want)
open frazil_robust.commit (At)
open Common (Bytes Vec)
open Refine.Mldsa (Gives)
open Rust.Scalar Refine.SeedEngine.Proof Refine.Frazil.Proof.Commit
open Refine.SeedEngine.Proof.Roots (sget vget vmut set_same set_other)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open seed_engine (Abort)
variable {p : Profile}

theorem read_spec (W : Words64) (hp : Robust p) (a : At) (j : Usize) (b : Slice U8) (hj : j.val < 32) :
    At.read a p j b ⦃ r => Matches (bothIn · = ·) r (orElse .Malformed ((siteIn a).read p j.val (bytes b.val))) ⦄ := by
  have dg := digits_le hp
  have s0 := sent_le (siteIn a) j.val
  unfold At.read Site.read
  refine spec_bind (bytes_spec W hp a j hj) fun n hn => ?_
  split <;> rename_i c
  · exact (spec_ok _).2 (Take.refuse (if_neg (by rw [← hn]; simpa [UScalar.eq_equiv] using c)))
  have len : b.val.length = (siteIn a).size p j.val := by rw [← hn]; simpa [UScalar.eq_equiv] using c
  dsimp only
  rw [if_pos (by simpa using len)]
  refine spec_bind (places_spec a 0#usize j (by simp) hj) fun m hm => ?_
  replace hm : m.val = (siteIn a).sent 0 j.val := hm
  refine spec_bind (SeedEngine.Proof.bytes_spec W m 23#usize (by omega) (by simp)) fun k hk => ?_
  replace hk : k.val = ((siteIn a).sent 0 j.val * 23 + 7) / 8 := by rw [hk, hm]; rfl
  have : k.val ≤ b.val.length := by rw [hk, len, Site.size]; omega
  step as ⟨s, t, ls, lt, hs, ht⟩
  refine spec_bind (places_spec a 0#usize j (by simp) hj) fun m' hm' => ?_
  replace hm' : m'.val = (siteIn a).sent 0 j.val := hm'
  refine spec_bind (take_residues_spec W s m' (by omega)) fun r hr => ?_
  rw [hs, bytes_take, hk, hm'] at hr
  obtain ⟨rfl, e⟩ | ⟨v, u, rfl, e, hv⟩ := Take.cases hr <;> rw [e]
  · simp [Matches, orElse]
  simp only [branch_ok, bind_tc_ok, Option.bind_some]
  refine spec_bind (Frazil.Proof.places_spec 1#usize (by simp)) fun c' hc' => ?_
  replace hc' : c'.val = 1536 := hc'
  refine spec_bind (take_values_spec W t c' p.digits (by omega) (by omega)) fun r' hr' => ?_
  rw [ht, bytes_drop, hk, hc'] at hr'
  obtain ⟨rfl, e'⟩ | ⟨v', u', rfl, e', hv'⟩ := Take.cases hr' <;> rw [e']
  · simp [Matches, orElse]
  · rw [branch_ok, bind_tc_ok, spec_ok]
    exact congrArg₂ Prod.mk hv hv'

theorem add_terms_spec (t : Array (alloc.vec.Vec U32) 2#usize) (e d : Slice U32) {r : ℕ} (hr : r ≤ 12)
    (ht : (Sized 0 q (t.val[0]!).val ∨ Sized 1280 q (t.val[0]!).val) ∧ Sized 1536 (2 ^ r) (t.val[1]!).val)
    (he : e.val.length = 1280 ∧ Low e.val) (hd : d.val.length = 1536 ∧ ∀ i < 1536, (d.val[i]!).val ≤ 2 ^ 20) :
    commit.add_terms t e d ⦃ e' d' => (e'.val.length = 1280 ∧ ∀ i < 1280, (e'.val[i]!).val = ((e.val[i]!).val + (bothIn t).1.getD i 0) % q) ∧
      d'.val.length = 1536 ∧ ∀ i < 1536, (d'.val[i]!).val = (d.val[i]!).val + (bothIn t).2[i]! ∧ (bothIn t).2[i]! ≤ 2 ^ 12 ⦄ := by
  have a0 := aget t 0#usize (by simp)
  have a1 := aget t 1#usize (by simp)
  simp only [show (0#usize : Usize).val = 0 from rfl, show (1#usize : Usize).val = 1 from rfl] at a0 a1
  simp only [bothIn, nats_at, List.getD_eq_getElem?_getD]
  generalize t.val[0]! = u, t.val[1]! = v at *
  have lu : u.val.length ≤ 1280 := by rcases ht.1 with h | h <;> simp [h.1]
  have low : Low u.val := ht.1.elim Sized.low Sized.low
  have small (i : ℕ) (hi : i < 1536) : (v.val[i]!).val ≤ 2 ^ 12 := by
    rw [getElem!_pos v.val i (ht.2.1 ▸ hi)]
    exact (ht.2.2 _ (List.getElem_mem _)).le.trans (Nat.pow_le_pow_right (by omega) hr)
  unfold commit.add_terms commit.add_terms_loop0 commit.add_terms_loop1
  rw [a0, bind_tc_ok]
  refine spec_bind (each_loop _ (fun i (y : U32) => y.val = ((e.val[i]!).val + (u.val[i]!).val) % q) _ _ (by simp; omega) ?_ ?_) fun e' ⟨l1, p1, p2⟩ => ?_
  · intro i it it' y hi nx l ey
    have hi : i.val < u.val.length := by simpa using hi
    simp only [commit.add_terms_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, a0, sget y i (by omega), vget u i hi, ey]
    refine spec_bind (add_val _ _ (he.2 _) (low _)) fun c hc => ?_
    step as ⟨z, hz⟩
    exact ⟨c, hc, by rw [hz]⟩
  · intro it it' y nx
    simp [commit.add_terms_loop0.body, nx]
  refine spec_bind (Frazil.Proof.places_spec 1#usize (by simp)) fun n hn => ?_
  replace hn : n.val = 1536 := hn
  refine spec_bind (each_loop _ (fun i (y : U32) => y.val = (d.val[i]!).val + (v.val[i]!).val) _ _ (by omega) ?_ ?_) fun d' ⟨l2, p3, _⟩ =>
    (spec_ok _).2 ⟨⟨l1.trans he.1, fun i hi => ?_⟩, l2.trans hd.1, fun i hi => ⟨p3 i (by omega), small i hi⟩⟩
  · intro i it it' y hi nx l ey
    have lv := ht.2.1
    have := hd.2 i.val (by omega)
    have := small i.val (by omega)
    simp only [commit.add_terms_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, a1, sget y i (by omega), vget v i (by omega), ey]
    step as ⟨c, hc⟩
    step as ⟨z, hz⟩
    exact ⟨c, hc, by rw [hz]⟩
  · intro it it' y nx
    simp [commit.add_terms_loop1.body, nx]
  · rw [show (nats u.val)[i]?.getD 0 = (nats u.val)[i]! from List.getElem!_eq_getElem?_getD.symm, nats_at]
    by_cases c : i < u.val.length
    · exact p1 i (by simpa using c)
    · rw [p2 i (by simpa using c), getElem!_neg u.val i c]
      exact (Nat.mod_eq_of_lt (he.2 i)).symm

theorem adds [Ext] : Adds := by
  refine fun aes R g hg => ⟨fun a j b => read_spec R.words hg.row a j b, fun v lv hv => ?_⟩
  have hp := hg.row
  have dg := digits_le hp
  unfold commit.add commit.add_loop
  refine spec_bind (Frazil.Proof.places_spec 0#usize (by simp)) fun n0 h0 => spec_bind (Draw.fromElem_spec _ _ rfl _) fun e he => ?_
  refine spec_bind (Frazil.Proof.places_spec 1#usize (by simp)) fun n1 h1 => spec_bind (Draw.fromElem_spec _ _ rfl _) fun d hd => ?_
  have zero (n i : ℕ) : ((List.replicate n 0#u32)[i]!).val = 0 := by rw [← Draw.Add.nth_eq]; exact Draw.nth_zeros rfl ..
  let I (k : ℕ) (s : alloc.vec.Vec U32 × alloc.vec.Vec U32) : Prop :=
    (s.1.val.length = 1280 ∧ ∀ i < 1280, (s.1.val[i]!).val = (((v.val.take k).map bothIn).map (·.1.getD i 0)).sum % q) ∧ s.2.val.length = 1536 ∧
      ∀ i < 1536, (s.2.val[i]!).val = (((v.val.take k).map bothIn).map (·.2[i]!)).sum ∧ (s.2.val[i]!).val ≤ k * 2 ^ 12
  have low {l : List U32} (h : l.length = 1280) {F : ℕ → ℕ} (e : ∀ i < 1280, (l[i]!).val = F i % q) : Low l := fun i => by
    by_cases c : i < 1280
    · exact e i c ▸ Nat.mod_lt _ q_pos
    · rw [getElem!_neg l i (by omega)]; exact q_pos
  refine spec_bind (index_loop _ I (I v.val.length) _ _ _ (by simp) ?_ ?_ ?_) ?_
  · exact ⟨⟨by rw [he, List.length_replicate]; exact h0, fun i _ => by rw [he, zero]; rfl⟩, by rw [hd, List.length_replicate]; exact h1,
      fun i _ => by rw [hd, zero]; exact ⟨rfl, le_rfl⟩⟩
  · rintro j it it' ⟨x, y⟩ hj nx ⟨⟨l1, p1⟩, l2, p2⟩
    have hj : j.val < v.val.length := by simpa using hj
    simp only [commit.add_loop.body, nx, bind_tc_ok, Draw.mut_eq, Std.uncurry_apply_pair]
    step as ⟨t, ht⟩
    refine spec_bind (add_terms_spec t x.slice y.slice dg.2 (hv t (ht ▸ List.getElem_mem _)) ⟨l1, low l1 p1⟩ ⟨l2, fun i hi => (p2 i hi).2.trans (by omega)⟩)
      fun ⟨e', d'⟩ ⟨⟨m1, q1⟩, m2, q2⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [I, List.take_add_one, List.getElem?_eq_getElem hj, ← ht, Option.toList_some, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    refine ⟨⟨m1, fun i hi => (q1 i hi).trans ?_⟩, m2, fun i hi => ?_⟩
    · exact (congrArg (fun z => (z + _) % q) (p1 i hi)).trans (Nat.mod_add_mod ..)
    · obtain ⟨e1, e2⟩ := q2 i hi
      obtain ⟨e3, e4⟩ := p2 i hi
      have e1 : (d'.val[i]!).val = (y.val[i]!).val + (bothIn t).2[i]! := e1
      exact ⟨e1.trans (congrArg (· + _) e3), show (d'.val[i]!).val ≤ _ by dsimp only at e4; omega⟩
  · rintro it it' ⟨x, y⟩ nx hI
    simp only [commit.add_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
  rintro ⟨x, y⟩ ⟨⟨lx, ex⟩, ly, ey⟩
  simp only [List.take_length, Std.uncurry_apply_pair, Draw.mut_eq, bind_tc_ok, middle_eq] at *
  have bx : Below Common.q x.val (added g (v.val.map bothIn)).1 :=
    Frazil.Proof.View.below_get.2 ⟨lx, fun i => by rw [ex _ i.isLt]; exact (ZMod.val_natCast ..).symm⟩
  refine spec_bind (Frazil.Proof.times_spec g hg x.deref _ (by rwa [deref_val])) fun w hw => ?_
  obtain ⟨lw, ew⟩ := Frazil.Proof.View.below_get.1 hw
  have low : Low w.val := fun i => by
    by_cases c : i < 6 * 256
    · exact (ew ⟨i, c⟩).trans_lt (ZMod.val_lt _)
    · rw [getElem!_neg w.val i (by omega)]; exact q_pos
  refine spec_bind (middle_spec g.profile y.deref _ hp.served (by rwa [deref_val]) lw low) fun s ⟨ls, es⟩ => ?_
  refine spec_bind (Frazil.Proof.phases_spec _ _ (Frazil.Proof.View.below_get.2 ⟨by rwa [deref_val], fun i => ?_⟩))
    fun o ho => (spec_ok _).2 ⟨bx, ho⟩
  rw [deref_val] at es ⊢
  refine (es i.val i.isLt).trans ?_
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod, Nat.add_comm, ← (ey i.val i.isLt).1]
  exact congrArg (fun z => (_ + z) % q) (ew i)

open _root_.RobustTables in
theorem commit_joined : CommitJoined := by
  intro π Y g hd
  refine ⟨fun u => by rw [List.map_ofFn, ← hd]; rfl, fun a m l nd hl sub t2 => ?_⟩
  have e : (Y.stocked (matrix g) a m).e = (added g (l.map fun j => (if j ∈ π.wide a 0 then asList (m j).1 else [], List.ofFn (m j).2))).1 := by
    funext i
    simp only [Firm.stocked, added, List.map_map, Function.comp_def, Finset.sum_apply]
    rw [← List.sum_toFinset _ nd, hl, Nat.cast_sum, ← Finset.sum_subset sub fun j _ h => by simp [h]]
    refine Finset.sum_congr rfl fun j h => ?_
    rw [if_pos h, asList, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn, ZMod.natCast_zmod_val]
  refine Prod.ext e (congrArg Moulin.phase (funext fun i => ?_))
  refine congrArg₂ (· + ·) ?_ (congrArg (fun e => (matrix g).app e i) e)
  simp only [List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ nd, hl, Finset.sum_congr rfl fun j _ => (show (List.ofFn (m j).2)[i.val]! = (m j).2 i by
    rw [getElem!_pos _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]), hd, t2]
  generalize ∑ j ∈ π.narrow a 0, (m j).2 i = s, g.profile.digits.val = r
  conv_lhs => rw [← Nat.mod_add_div s (2 ^ r)]
  rw [show Common.q * (2 * (s % 2 ^ r + 2 ^ r * (s / 2 ^ r)) + panelSize g.profile 1) + 2 ^ r =
    Common.q * (2 * (s % 2 ^ r) + panelSize g.profile 1) + 2 ^ r + 2 ^ (r + 1) * (Common.q * (s / 2 ^ r)) by ring,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

end Refine.FrazilRobust.Proof.Values
