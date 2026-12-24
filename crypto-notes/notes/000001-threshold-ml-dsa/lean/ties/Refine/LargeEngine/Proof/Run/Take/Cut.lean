import Refine.LargeEngine.Proof.Run.Take.Keep
/-! Points cut to the digits of their ring. -/
noncomputable section
namespace Refine.LargeEngine.Reply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program (Plan)
open Proof Proof.OnWords

theorem holds_cut {ρ : Ring} (hρ : ρ = .Small ∨ ρ = .Huge) {ty} {Self : Type} {x : Planes Self (UScalar ty)} {g : Grid} (h : Holds ρ x g)
    {v : alloc.vec.Vec (UScalar ty)} (hl : v.val.length = x.data.val.length) (e : ∀ i, num v.val i = num x.data.val i % 2 ^ bitsOf ρ) :
    Holds ρ ({ x with data := v } : Planes Self _) { g with val := fun c i => g.val c i % 2 ^ bitsOf ρ } := by
  have ln (l : List (UScalar ty)) (i) : lane ρ l i = num l i := by rcases hρ with rfl | rfl <;> rfl
  have w : wordsFor ρ g.count = g.count := by rcases hρ with rfl | rfl <;> simp [wordsFor, per]
  have dvd : 2 ^ bitsOf ρ ∣ size ρ := by rcases hρ with rfl | rfl <;> exact pow_dvd_pow 2 (by decide)
  have pos : 0 < size ρ := by rcases hρ with rfl | rfl <;> simp [size]
  refine ⟨h.planes, h.count, h.caps, hl.trans h.length, fun c hc => ?_⟩
  have p := h.plane c hc
  dsimp only at hc ⊢
  rw [w] at p ⊢
  have lv : ((v.val.drop (c * g.count)).take g.count).length = g.count := by
    have := p.length
    rwa [w, List.length_take, List.length_drop, ← hl, ← List.length_drop, ← List.length_take] at this
  refine ⟨by rw [lv, w], fun i => ?_, fun i hi => ?_, fun i hi => by rw [ln, num_past (by omega)]⟩
  · rw [ln]
    by_cases hi : i < g.count
    · rw [num_part _ _ hi, e]; exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.le_of_dvd pos dvd)
    · rwa [num_past (by omega)]
  · have := p.inside i hi
    rw [see, ln, num_part _ _ hi, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff] at this
    rw [see, ln, num_part _ _ hi, e, ← Int.cast_natCast, Int.natCast_mod]
    exact congrArg _ (by simpa [Int.ModEq] using this.of_dvd (Int.natCast_dvd_natCast.2 dvd))
theorem cut_small_spec (x : Slice U32) :
    base.cut_small x ⦃ r => r.val.length = x.val.length ∧ ∀ i, num r.val i = num x.val i % 2 ^ 17 ⦄ := by
  unfold base.cut_small base.cut_small_loop
  refine spec_mono (Turns.slice_loop _ (fun j (y : U32) => y.val = (x.val[j]!).val % 2 ^ 17) 0 x.len x (by simp) ?_ ?_) fun r ⟨l, h, _⟩ => ⟨l, fun i => ?_⟩
  · intro i it it' y hi e ly hy
    have hi : i.val < y.val.length := by simpa [ly] using hi
    simp only [base.cut_small_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    refine ⟨_, _, rfl, by rw [hs, Nat.zero_add, Slice.set_val_eq], ?_⟩
    rw [Nat.zero_add] at hy
    rw [← hy, getElem!_pos y.val i.val hi, ← ha, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 17
  · intro it it' y e
    simp only [base.cut_small_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
  · by_cases hi : i < x.val.length
    · simpa only [num, Turns.nats_getD, Nat.zero_add] using h i (by simpa using hi)
    · rw [num_past (by omega), num_past (by omega), Nat.zero_mod]
theorem cut_huge_spec (x : Slice U128) :
    base.cut_huge x ⦃ r => r.val.length = x.val.length ∧ ∀ i, num r.val i = num x.val i % 2 ^ 104 ⦄ := by
  unfold base.cut_huge base.cut_huge_loop
  refine spec_mono (Turns.slice_loop _ (fun j (y : U128) => y.val = (x.val[j]!).val % 2 ^ 104) 0 x.len x (by simp) ?_ ?_) fun r ⟨l, h, _⟩ => ⟨l, fun i => ?_⟩
  · intro i it it' y hi e ly hy
    have hi : i.val < y.val.length := by simpa [ly] using hi
    simp only [base.cut_huge_loop.body, e, bind_tc_ok, lift]
    step as ⟨m, hm⟩
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    refine ⟨_, _, rfl, by rw [hs, Nat.zero_add, Slice.set_val_eq], ?_⟩
    rw [Nat.zero_add] at hy
    rw [← hy, getElem!_pos y.val i.val hi, ← ha, UScalar.val_and, show m.val = 2 ^ 104 - 1 by rw [hm]; rfl]
    exact Nat.and_two_pow_sub_one_eq_mod _ 104
  · intro it it' y e
    simp only [base.cut_huge_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
  · by_cases hi : i < x.val.length
    · simpa only [num, Turns.nats_getD, Nat.zero_add] using h i (by simpa using hi)
    · rw [num_past (by omega), num_past (by omega), Nat.zero_mod]
theorem cut_spec {d : base.Data} {v : Vector} (h : IsData d v) : base.Data.cut d ⦃ r => IsData r v.cut ⦄ := by
  cases d <;> rcases v with _ | ⟨_ | _ | _ | _ | _, g⟩ <;> first | exact h.elim | simp only [base.Data.cut]
  case Small.some.Small x =>
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (cut_small_spec _) fun s hs => (spec_ok _).2 ?_
    simpa [Vector.cut, IsData] using holds_cut (.inl rfl) h hs.1 hs.2
  case Huge.some.Huge x =>
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (cut_huge_spec _) fun s hs => (spec_ok _).2 ?_
    simpa [Vector.cut, IsData] using holds_cut (.inr rfl) h hs.1 hs.2
  all_goals exact (spec_ok _).2 (by simpa [Vector.cut] using h)
theorem cut_all [Fact Words64] (x : alloc.vec.Vec base.Data) {v : List Vector} (h : AreData x.val v) :
    run.Run.end_loop1 ⟨0#usize, x.len⟩ x ⦃ r => AreData r.val (v.map Vector.cut) ⦄ := by
  have l := h.length_eq
  unfold run.Run.end_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec base.Data) => y.val.length = x.val.length ∧
    ∀ i (a : i < y.val.length) (b : i < v.length), IsData y.val[i] (if i < k then v[i].cut else v[i])) _ _ _ _ (by simp)
    ⟨rfl, fun i a b => by simpa using (List.forall₂_iff_get.1 h).2 i a b⟩ ?_ ?_
  · rintro i it it' y hi e ⟨ly, hy⟩
    have hi : i.val < y.val.length := by simpa [ly] using hi
    have now := hy i.val hi (by omega)
    rw [if_neg (lt_irrefl _)] at now
    simp only [run.Run.end_loop1.body, e, bind_tc_ok, Build.idxMut' (List.getElem?_eq_getElem hi), uncurry_apply_pair]
    refine spec_bind (cut_spec now) fun d hd => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have ev := Build.vec_val (l := y.val.set i.val d) (by have := y.property; rw [Build.umax] at this; simp; omega)
    refine ⟨by rw [ev]; simpa using ly, fun j a b => ?_⟩
    simp only [ev, List.getElem_set]
    split <;> rename_i c
    · subst c; rwa [if_pos (by omega)]
    · have := hy j (by simpa [ev] using a) b
      split at this
      exacts [by rwa [if_pos (by omega)], by rwa [if_neg (by omega)]]
  · rintro it it' y e ⟨ly, hy⟩
    simp only [run.Run.end_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.forall₂_iff_get.2 ⟨by simp [ly, l], fun i a b => ?_⟩⟩
    have := hy i a (by simpa using b)
    rw [if_pos (by simpa [← ly] using a)] at this
    simpa using this
theorem filled_digits {P : Plan} {x : List Vector} {p : ℕ → Prop} (h : Filled P x p) : Filled P (x.map Vector.cut) p := by
  refine ⟨by simpa using h.1, fun i hi => ?_⟩
  have e : (x.map Vector.cut).getD i none = (x.getD i none).cut := List.getD_map x none Vector.cut
  refine (h.2 i (by simpa using hi)).imp (fun c => ⟨by rw [e, c.1]; rfl, c.2⟩) fun ⟨g, a, b⟩ => ⟨_, by rw [e, a]; rfl, ?_⟩
  dsimp only
  split <;> exact b

end Refine.LargeEngine.Reply
