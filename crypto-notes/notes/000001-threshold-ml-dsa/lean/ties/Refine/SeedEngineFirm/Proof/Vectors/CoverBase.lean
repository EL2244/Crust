import Refine.SeedEngineFirm.Proof.Vectors.InSlot
import Refine.SeedEngineFirm.Proof.Vectors.Planes
import Refine.SeedEngineFirm.Proof.Vectors.Factors
import Refine.SeedEngineFirm.Proof.Vectors.Scales
/-! # Points by lanes, rows of streams and the order of keys -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open seed_engine.firm.pads (Label)
open seed_engine.firm.crew (Crew)

/-- The points of a ring as a list over R. -/
structure Lanes (ring : Batch.Ring) {R : Type} [CommRing R] (wrap : List R → Vec) (wt : Weights → R) (get : Vec → List R) : Prop where
  lane : LaneRing ring
  add : ∀ a b, (wrap a).add (wrap b) = wrap (List.zipWith (· + ·) a b)
  scale : ∀ w a, (wrap a).scale w = wrap (a.map (wt w * ·))
  back : ∀ a, get (wrap a) = a
  sum : ∀ n (I : Finset ℕ) w y, combine ring n I w y = wrap ((List.range n).map fun l => ∑ i ∈ I, wt (w i) * (get (y i)).getD l 0)
  shape : ∀ {m n d v}, IsPoints m ring n d v → ∃ f : ℕ → R, v = wrap ((List.range n).map f)
theorem as_range {R : Type} [Zero R] {l : List R} {n : ℕ} (h : l.length = n) : l = (List.range n).map (l.getD · 0) :=
  List.ext_getElem (by simp [h]) fun i h1 _ => by simp [h1]
theorem lanesK : Lanes .Bit Vec.k (·.k) Vec.ks := ⟨.inl rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, by
  rintro m n d v ⟨h, t⟩
  cases d <;> cases v <;> simp only [IsVec, reduceCtorEq, false_and, exists_false] at h
  · exact (t rfl).elim
  · exact ⟨_, congrArg _ h.2.2.2⟩⟩
theorem lanesQ : Lanes .Residue Vec.q (·.q) Vec.qs := ⟨.inr (.inl rfl), fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, by
  rintro m n d v ⟨h, t⟩
  cases d <;> cases v <;> simp only [IsVec, reduceCtorEq, false_and, exists_false] at h
  · exact (t rfl).elim
  · exact ⟨_, congrArg _ (as_range (by rw [← h.2.2.2, List.length_map, h.2.1]))⟩⟩
theorem lanesS : Lanes .Short Vec.ten (·.s) Vec.ss := ⟨.inr (.inr rfl), fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, by
  rintro m n d v ⟨h, t⟩
  cases d <;> cases v <;> simp only [IsVec, reduceCtorEq, false_and, exists_false] at h
  · exact (t rfl).elim
  · exact ⟨_, congrArg _ (as_range (by rw [← h.2.2.2, List.length_map, h.2.1]))⟩⟩
theorem zip_lanes {R : Type} [Add R] (n : ℕ) (f g : ℕ → R) :
    List.zipWith (· + ·) ((List.range n).map f) ((List.range n).map g) = (List.range n).map fun i => f i + g i := by
  rw [List.zipWith_map, List.zipWith_self]
section
variable {ring : Batch.Ring} {R : Type} [CommRing R] {wrap : List R → Vec} {wt : Weights → R} {get : Vec → List R}
/-- add_scaled, lane by lane. -/
theorem Lanes.scaled (L : Lanes ring wrap wt get) (W : Words64) {t : keys.Terms} (ht : Valid t) {n : ℕ} (hn : n < cap) {d x a w} {f g : ℕ → R}
    (hd : IsPoints (degreeOf t) ring n d (wrap ((List.range n).map f))) (hx : IsPoints (degreeOf t) ring n x (wrap ((List.range n).map g)))
    (ha : IsFactor (degreeOf t) (classAt ring) a w) : bundle.firm.add_scaled t (classAt ring) d x a ⦃ r =>
      IsPoints (degreeOf t) ring n r (wrap ((List.range n).map fun i => f i + wt w * g i)) ⦄ :=
  spec_mono (scales W t ring n d x a _ _ w ht L.lane hn hd hx ha) fun r hr => by rwa [L.scale, L.add, List.map_map, zip_lanes] at hr
/-- The terms in any order give the sum. -/
theorem Lanes.total (L : Lanes ring wrap wt get) {n N : ℕ} {order : List ℕ} (hp : order.Perm (List.range N)) (f : ℕ → R) (w : ℕ → Weights)
    (y : ℕ → Vec) (g : ℕ → ℕ → R) (hy : ∀ b, y b = wrap ((List.range n).map (g b))) :
    wrap ((List.range n).map fun i => f i + ∑ u ∈ range N, wt (w order[u]!) * g order[u]! i) =
      (wrap ((List.range n).map f)).add (combine ring n (range N) w y) := by
  rw [L.sum, L.add, zip_lanes]
  refine congrArg _ (List.map_congr_left fun i hi => congrArg _ ?_)
  have e : ∑ u ∈ range order.length, wt (w order[u]!) * g order[u]! i = (order.map fun b => wt (w b) * g b i).sum := by
    rw [Finset.sum_range, ← List.sum_ofFn, ← List.ofFn_getElem_eq_map]
    simp
  rw [show order.length = N by simpa using hp.length_eq, (hp.map _).sum_eq] at e
  refine e.trans (show ∑ b ∈ range N, wt (w b) * g b i = _ from Finset.sum_congr rfl fun b _ => ?_)
  rw [hy, L.back]
  simp [List.getD_eq_getElem?_getD, List.mem_range.1 hi]
end

theorem class_of {a : program.firm.Load} {l : Load} (h : IsLoad a l) : a.ask.class = classAt l.ring := by
  have := h.1
  unfold classAt
  rw [← this]
  cases a.ask.class <;> rfl
theorem lanes4 : lanes.LANES.val = 4 := by simp [lanes.LANES]

/-- The weight of key b at holder j, and value i of its stream. -/
def keyWeight (t : keys.Terms) (c : Crew) (σ : ℕ × ℕ) (j b : ℕ) : Weights :=
  zerosAt t σ none (c.preparers.val.ldiff (nats c.sets.val)[b]!) (holderAt (degreeOf t) j)
def keyValue (c : Crew) (L : Label) (b : ℕ) : ℕ → ℕ :=
  padValue (keyList c.covers)[b]! (padInput (bytes L.setup.val) L.round.val (bytes L.view.val) L.«class» (nats c.sets.val)[b]!) L.«class»
theorem padValue_lt (key x : Bytes) (c : firm.pads.Class) (i : ℕ) :
    (c = .Long → padValue key x c i < q) ∧ (c = .Short → padValue key x c i < 1021) ∧ (c = .Wide → padValue key x c i < 2 ^ 16) := by
  have spare : ∀ s, padSpare key x s i < if s then 1021 else q := fun s => by
    unfold padSpare
    cases e : firstGood s (Refine.Mldsa.read (padTape key x (i + 1)) 0 128) with
    | none => cases s <;> simp [q]
    | some v => simpa using List.find?_some e
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp only [padValue]
  · split
    · assumption
    · simpa using spare false
  · split
    · assumption
    · simpa using spare true
  · simpa using number_lt (Refine.Mldsa.read (padTape key x 0) (2 * i) 2)
/-- The set of the preparers outside set b. -/
theorem outside {t : keys.Terms} {c : Crew} (h : Manned t c) (B : U32) :
    (c.preparers &&& ~~~B).val = c.preparers.val.ldiff B.val ∧ (c.preparers &&& ~~~B).val < 2 ^ t.n.val := by
  refine ⟨Nat.eq_of_testBit_eq fun i => ?_, (UScalar.val_and .. ▸ Nat.and_le_left).trans_lt h.sets.1⟩
  rw [UScalar.val_and, Nat.testBit_and, Nat.testBit_ldiff]
  by_cases hi : i < 32
  · congr 1
    show (~~~B.bv).getLsbD i = !B.bv.getLsbD i
    simp [hi]
  · rw [Nat.testBit_lt_two_pow (c.preparers.hBounds.trans_le (Nat.pow_le_pow_right two_pos (by simp; omega)))]; simp
theorem zeros_none (W : Words64) (t : keys.Terms) {σ : ℕ × ℕ} (h : σ.1 + σ.2 ≤ 16) (U : ℕ) (a : Weights) :
    zerosAt t σ (some core.num.Usize.MAX.val) U a = zerosAt t σ none U a := by
  have := umax W
  unfold zerosAt
  congr 2
  refine Finset.filter_congr fun s hs => ?_
  have := (Finset.mem_Ico.1 hs).2
  simp only [ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true, iff_true]
  have : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
  omega

theorem ordered_spec (W : Words64) {t : keys.Terms} (ht : Valid t) {c : Crew} (hc : Manned t c) (j : Usize) (hj : j.val < t.n.val)
    (ask : firm.words.Ask) (hs : ask.slots.1.val + ask.slots.2.val ≤ t.slots.val) :
    bundle.firm.ordered t c j ask ⦃ order ws => (nats order.val).Perm (List.range c.sets.val.length) ∧ ws.val.length = c.sets.val.length ∧
      ∀ b < c.sets.val.length, IsFactor (degreeOf t) ask.class ws.val[b]! (keyWeight t c (ask.slots.1.val, ask.slots.2.val) j.val b) ⦄ := by
  have M := umax W
  have big := hc.covers.2
  rw [cap_eq] at big
  have m8 := (degree_of ht).1.bounds.2.1
  have s16 : t.slots.val ≤ 16 := by obtain ⟨_, _, _, _, _, _, _⟩ := ht; omega
  unfold bundle.firm.ordered
  simp only [class_eq, bind_tc_ok]
  generalize hb : decide (ask.class = .Bits) = bits
  refine spec_bind (show _ ⦃ (n : Usize) => n.val = if bits then 256 else 1 ⦄ by cases bits <;> simp) fun n hn => ?_
  step with Cover.empties core.clone.CloneUsize n as ⟨v, hv⟩
  let wt (l : List U32) (b : ℕ) : ℕ := if bits then (l[b]!).val else 0
  let I (k : ℕ) (z : alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec Usize)) : Prop := z.1.val.length = k ∧
    (∀ b < k, IsFactor (degreeOf t) ask.class z.1.val[b]! (keyWeight t c (ask.slots.1.val, ask.slots.2.val) j.val b) ∧ wt z.1.val b < n.val) ∧
    z.2.val.length = n.val ∧ ∀ a < n.val, nats (z.2.val[a]!).val = (List.range k).filter fun b => wt z.1.val b = a
  refine spec_bind (show _ ⦃ I c.sets.val.length ⦄ from ?_) ?_
  · unfold bundle.firm.ordered_loop0
    refine index_loop _ I _ _ _ _ (by simp) ⟨rfl, by simp, by simp [hv], fun a ha => by simp [hv, ha, nats]⟩ ?_ ?_
    · rintro i it it' ⟨ws, x⟩ hi e ⟨g1, g2, g3, g4⟩
      have hi : i.val < c.sets.val.length := by simpa using hi
      dsimp only at g1 g2 g3 g4
      simp only [bundle.firm.ordered_loop0.body, e, bind_tc_ok, lift]
      step with cell_spec c.sets i hi as ⟨B, hB⟩
      obtain ⟨o1, o2⟩ := outside hc B
      refine spec_bind ((factors t j ask.slots.1 ask.slots.2 _ ht hj hs o2).1 ask.class core.num.Usize.MAX) fun a ha => ?_
      rw [zeros_none W t (by dsimp only; omega), o1, hB, ← Residue.nats_get] at ha
      step as ⟨ws', hw⟩
      have old : ∀ b < i.val, ws'.val[b]! = ws.val[b]! := fun b hb => by rw [hw, List.getElem!_append_left _ _ _ (by omega)]
      have new : ws'.val[i.val]! = a := by rw [hw, List.getElem!_append_right _ _ _ (by omega), g1, Nat.sub_self]; rfl
      refine spec_bind (show _ ⦃ (z : Usize) => z.val = wt ws'.val i.val ∧ z.val < n.val ⦄ from ?_) ?_
      · cases bits
        · exact (spec_ok _).2 ⟨rfl, by simp [hn]⟩
        · have cb : ask.class = .Bits := of_decide_eq_true hb
          rw [cb] at ha
          have := ha.1.trans_le (Nat.pow_le_pow_right two_pos m8)
          have ev : (UScalar.cast .Usize a).val = a.val := by simp
          exact (spec_ok _).2 ⟨by simp only [wt, new, ev, if_true], by rw [ev, hn]; exact this⟩
      rintro a' ⟨ea, lt⟩
      step as ⟨u, back, hu, hbk⟩
      have eu := g4 _ lt
      rw [getElem!_pos x.val _ (by omega), ← hu] at eu
      have lu : u.val.length ≤ i.val := by
        rw [← nats_length, eu]; exact (List.length_filter_le ..).trans (by simp)
      step as ⟨u', hu'⟩
      have same : ∀ a, (List.range i.val).filter (fun b => wt ws'.val b = a) = (List.range i.val).filter fun b => wt ws.val b = a :=
        fun a => List.filter_congr fun b hb => by simp only [wt, old b (List.mem_range.1 hb)]
      refine ⟨_, rfl, by simp [hw, g1], fun b hb => ?_, by simp [hbk, g3], fun s hs => ?_⟩
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.1 hb with q | rfl
        · simpa only [wt, old b q] using g2 b q
        · exact ⟨new ▸ ha, ea ▸ lt⟩
      · dsimp only
        rw [hbk, alloc.vec.Vec.set_val_eq, List.range_succ, List.filter_append, same]
        by_cases q : s = a'.val
        · subst q
          rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hu', nats_append, eu]
          simp [nats, ea]
        · have : (x.val.set a'.val u')[s]! = x.val[s]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)]
          rw [this, g4 s hs]
          simp [← ea, Ne.symm q]
    · rintro it it' ⟨ws, x⟩ e h
      simp only [bundle.firm.ordered_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  rintro ⟨ws, x⟩ ⟨g1, g2, g3, g4⟩
  dsimp only at g1 g2 g3 g4
  refine spec_bind (show _ ⦃ (o : alloc.vec.Vec Usize) => (nats o.val).Perm (List.range c.sets.val.length) ⦄ from ?_)
    fun o ho => (spec_ok _).2 ⟨ho, g1, fun b hb => (g2 b hb).1⟩
  unfold bundle.firm.ordered_loop1
  refine index_loop _ (fun k (o : alloc.vec.Vec Usize) => (nats o.val).Perm ((List.range c.sets.val.length).filter fun b => wt ws.val b < k))
    _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro a it it' o ha e h1
    have ha : a.val < n.val := by simpa [g3] using ha
    simp only [bundle.firm.ordered_loop1.body, e, bind_tc_ok]
    step with cell_spec x a (by omega) as ⟨u, hu⟩
    have p : (nats o.val ++ nats u.val).Perm ((List.range c.sets.val.length).filter fun b => wt ws.val b < a.val + 1) :=
      hu ▸ g4 _ ha ▸ (h1.append_right _).trans (Cover.perm_succ (wt ws.val) _ _)
    have len : o.val.length + u.val.length ≤ c.sets.val.length := by
      have := p.length_eq
      rw [List.length_append, nats_length, nats_length] at this
      exact this ▸ (List.length_filter_le ..).trans (by simp)
    step with extend_spec' core.clone.CloneUsize (fun _ => rfl) o u.deref (by simp; omega) as ⟨o', ho'⟩
    exact ⟨_, rfl, by simpa [ho'] using p⟩
  · intro it it' o e h1
    simp only [bundle.firm.ordered_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.filter_eq_self.2 fun b hb => decide_eq_true (by simpa [g3] using (g2 b (List.mem_range.1 hb)).2)] at h1

end Refine.SeedEngineFirm.Proof.Vectors
