import Refine.SeedEngine.Proof.Run.Mine
import Refine.SeedEngine.Proof.LargeTerms.Term
/-! # A run: one part before its pads -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof
variable {r : run.Run} {x : Party} {P : Plan} {s : store.Store} {y : Mem}
namespace Gather

/-- What a sender tests at a place that is not packed, and its part. -/
def Own (y : Mem) (t : Step) (handed : Vec) : Prop := match t.kind with
  | .Input _ => ∀ a ∈ t.out.toList ++ t.mask.toList, (y.values a.val).There
  | _ => (∀ a ∈ t.mask, (y.points a.val).There) ∧ (t.form = none → handed.There)
def firstAt (P : Plan) (me : ℕ) (y : Mem) (t : Step) (handed : Vec) : Vec := match t.kind with
  | .Input _ => (t.out.elim .none fun a => y.values a.val).sub (t.mask.elim .none fun a => y.values a.val)
  | .Note _ | .Sum | .Cut _ => handed
  | _ => term P y.points t handed me
def partAt (P : Plan) (me : ℕ) (y : Mem) (t : Step) (handed : Vec) : Vec := match t.kind with
  | .Input _ => (t.out.elim .none fun a => y.values a.val).sub (t.mask.elim .none fun a => y.values a.val)
  | .Note _ | .Sum | .Cut _ => handed
  | _ => t.parts.val.foldl (fun v a => v.add (further P y.points t me a.val)) (term P y.points t handed me)
theorem partAt_eq {me t handed} (h : ∀ a ∈ t.parts.val, t.kind = .Open) :
    partAt P me y t handed = t.parts.val.foldl (fun v a => v.add (further P y.points t me a.val)) (firstAt P me y t handed) := by
  by_cases c : t.parts.val = []
  · unfold partAt firstAt; rw [c]; rfl
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ c
    simp only [partAt, firstAt, h a ha]
/-- A part if the test passes, and else the refusal Order. -/
def Gave (t : Step) (p : Prop) (v : Vec) (o : core.result.Result terms.Part Abort) : Prop :=
  if p then ∃ q, o = .Ok q ∧ IsPart t.ring t.count.val q v else o = .Err .Order

theorem fromRes (T : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem ite_spec {β : Type} {c : Prop} {inst : Decidable c} {a b : Result β} {post : β → Prop} (h1 : c → a ⦃ post ⦄)
    (h2 : ¬ c → b ⦃ post ⦄) : @ite _ c inst a b ⦃ post ⦄ := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

theorem masked_spec (h : Framed P) (S : Stands P s y) {p : ℕ} (hp : p < P.steps.val.length) :
    run.masked s (step P p) ⦃ b => (b = true ↔ ∀ a ∈ (step P p).mask, (y.points a.val).There) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, -⟩ := h.steps p hp
  unfold run.masked
  split <;> rename_i e
  · simp [e]
  · step with point_is S _ (hm _ e).1.1 as ⟨d, hd⟩
    step as ⟨b, hb⟩
    simp [e, hb, hd.there]

theorem values_part {m c : ℕ} {d : store.Data} {v : Vec} (hd : IsVec m 1 .Residue c d v) (t : v.There) {β : Type}
    (f : alloc.vec.Vec U32 → Result β) (post : β → Prop) (hf : ∀ u, IsPart .Residue c (.Values u) v → f u ⦃ post ⦄) :
    (do let a ← store.Data.residues d; let u ← alloc.slice.Slice.to_vec core.clone.CloneU32 a; f u) ⦃ post ⦄ := by
  obtain ⟨a, rfl, e, l, red⟩ := hd.residue t
  step as ⟨b, hb⟩
  step with toVec_spec core.clone.CloneU32 (fun _ => rfl) as ⟨u, hu⟩
  have : u.val = a.val := hu.trans hb
  exact hf u ⟨this ▸ l, this ▸ red, by rw [e, this, residuesOf_nats]⟩

theorem short_part {m c : ℕ} {d : store.Data} {v : Vec} (hd : IsVec m 1 .Short c d v) (t : v.There) :
    (do let a ← store.Data.residues d; let u ← alloc.slice.Slice.to_vec core.clone.CloneU32 a; ok (terms.Part.Short u)) ⦃ q =>
      IsPart .Short c q v ⦄ := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> simp only [IsVec, reduceCtorEq, false_and, exists_false] at hd
  · exact (t rfl).elim
  rename_i a _
  obtain ⟨-, l, red, e⟩ := hd
  step as ⟨b, hb⟩
  step with toVec_spec core.clone.CloneU32 (fun _ => rfl) as ⟨u, hu⟩
  have : u.val = a.val := hu.trans hb
  exact ⟨this ▸ l, this ▸ red, by rw [← e, this]⟩

/-- The place is no note of bits, which firm plans alone have. -/
def Valued (t : Step) : Prop := ∀ i, t.kind = .Note i → t.ring ≠ .Bit
theorem valued (h : Regular P) {p : ℕ} (hp : p < P.steps.val.length) : Valued (step P p) := fun i e c => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk⟩ := h.steps p hp
  simp [e, c, h.kind.1] at hk
theorem plain_part_spec (W : Words64) (h : Framed P) (S : Stands P s y) {p : ℕ} (hp : p < P.steps.val.length) (nb : Valued (step P p)) {d : store.Data} {v : Vec}
    {w : terms.Weight} {j : ℕ} (hd : IsVec (deg P) 1 (step P p).ring (step P p).count.val d v) (hk : ∀ i, (step P p).kind ≠ .Input i)
    (hz : ∀ n, (step P p).ring ≠ .Z n ∧ (step P p).ring ≠ .L n) (hg : (step P p).ring ≠ .Large ∧ (step P p).ring ≠ .Large6)
    (se : Sendable y.points (step P p) v) (hw : IsWeight P.terms (step P p).senders.val j (step P p).slot.val w) :
    run.plain_part s (step P p) d w ⦃ q => IsPart (step P p).ring (step P p).count.val q (firstAt P j y (step P p) v) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk'⟩ := h.steps p hp
  have T := fun hb => (weighed_holds W P s y h S p hp).2 d v w j hb hz hg hd se hw
  have V (hr : (step P p).ring = .Residue) (hf : (step P p).form = none) := values_part (hr ▸ hd) (by simpa [hf] using se.2)
    (fun u => ok (terms.Part.Values u)) (fun q => IsPart .Residue (step P p).count.val q v) fun u hu => (spec_ok _).2 hu
  unfold run.plain_part firstAt
  split <;> rename_i e <;> simp only [e] at hk' ⊢
  · exact (hk _ e).elim
  · obtain ⟨-, -, hf, hr | hr | hr, -⟩ := hk'
    · rw [hr, ringEq_eq, bind_tc_ok, if_neg (by simp)]
      exact V hr hf
    · rw [hr, ringEq_eq, bind_tc_ok, if_pos (by simp)]
      exact short_part (hr ▸ hd) (by simpa [hf] using se.2)
    · exact (nb _ e hr.1).elim
  · exact T hk'.2
  · exact T hk'.2
  · exact T fun _ => by rcases hk'.2.1 with c | c <;> simp [c]
  · rw [hk'.1]; exact V hk'.1 hk'.2.1
  · rw [hk'.1]; exact V hk'.1 hk'.2.1

theorem weight_down {m n k h U j : ℕ} (hm : Degree m) (h1 : 1 ≤ n) (le : n ≤ k) (hh : h < 2 ^ m) (hU : U < 2 ^ h) (hj : j < h) (a) :
    down le (weight (pointZ m k) a U j) = weight (pointZ m n) (down le a) U j := by
  have pt : ∀ l, down le (pointZ m k l) = pointZ m n l := fun l => by rw [pointZ, digits_map, down_zeta hm h1, pointZ]
  rw [weight, weight, map_prod]
  refine Finset.prod_congr rfl fun l hl => ?_
  obtain ⟨ne, hl⟩ := Finset.mem_erase.1 hl
  have := Finset.mem_range.1 (members_subset hU hl)
  have u : IsUnit (pointZ m k j - pointZ m k l) := unit_digitsZ hm (h1.trans le) (by omega) (by omega) (by omega)
  rw [map_mul, map_sub, pt, ← pt j, ← pt l]
  exact congrArg _ (inverse_eq (by rw [← map_sub, ← map_mul, Ring.mul_inverse_cancel _ u, map_one])).symm
theorem slot_down {t : keys.Terms} {n k : ℕ} (hm : Degree (degreeOf t)) (h1 : 1 ≤ n) (le : n ≤ k) (s : ℕ) : down le (slotZ t k s) = slotZ t n s := by
  unfold slotZ
  split
  exacts [map_zero _, by rw [digits_map, down_zeta hm h1]]
theorem senders_lt (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) : (step P p).senders.val < 2 ^ P.terms.n.val := by
  obtain ⟨-, -, -, -, -, -, e, -⟩ := h.steps p hp
  exact e ▸ lt_of_le_of_lt Nat.and_le_right h.preparers_lt
theorem wide_step (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) {n} (hr : (step P p).ring = .Z n ∨ (step P p).ring = .L n) :
    WideStep P (step P p) := ((h.steps p hp).1.resolve_left fun c => hr.elim (c.narrow n).1 (c.narrow n).2).resolve_right fun c => by
  rcases hr with e | e <;> rcases c.1 with d | d <;> rw [e] at d <;> cases d
/-- The part of a place modulo 2^n. -/
theorem termZ (h : Framed P) (S : Stands P s y) {p j : ℕ} (hp : p < P.steps.val.length) {n : Usize} (hr : (step P p).ring = .Z n)
    (hj : j < P.terms.n.val) (se : Sendable y.points (step P p) .none) {w : terms.Weight}
    (hw : IsWeight P.terms (step P p).senders.val j (step P p).slot.val w) {u out : alloc.vec.Vec U64}
    (hu : pointsZ (deg P) n.val (deg P) (step P p).count.val u.val = (masked y.points (step P p) .none).ls n.val)
    (lo : out.val.length = (step P p).count.val) (ho : ∀ i < (step P p).count.val, (nats out.val)[i]! % 2 ^ n.val =
      prG (deg P) n.val (elG (deg P) n.val w.ring * laneG (deg P) n.val (step P p).count.val u.val i)) :
    IsPart (.Z n) (step P p).count.val (.Wide out n) (term P y.points (step P p) .none j) := by
  obtain ⟨n1, n2⟩ := RingOk.bits (.inl (hr ▸ (h.sized hp).ring))
  obtain ⟨k, l, e, le, -⟩ := Bridge.masked_at h S hp hr se
  have fit : P.terms.n.val < 2 ^ deg P := by have := (degree_of h.terms).2; have := h.slots_bounds; unfold deg; omega
  refine ⟨lo, ⟨rfl, n1, n2⟩, ?_⟩
  rw [term, hr, if_neg nofun, Vec.first, Codes.numbersOf_eq, Codes.numbersOf_eq]
  rw [e] at hu ⊢
  have : (Vec.scale (weightsAt P.terms (step P p).senders.val j (step P p).slot.val) (.two k l)).ls n.val =
      ((Vec.two k l).ls n.val).map (elZ (deg P) n.val w.ring * ·) := by
    simp only [Vec.scale, Vec.ls, List.map_map, Function.comp_def, ← down_eq le, map_mul, hw.ring _ n1 (by omega), weightsAt, weightZ,
      weight_down (m := degreeOf P.terms) h.degree n1 le fit (senders_lt h hp) hj, slot_down h.degree n1 le, deg]
  rw [this, ← hu]
  refine congrArg _ (List.ext_getElem (by simp [lo]) fun i h1 h2 => ?_)
  have hi : i < (step P p).count.val := by simpa using h1
  have := ho i hi
  rw [getElem!_pos _ _ (by simpa using h2), prG, ← coordsZ_intoL h.degree n1, ← embedL_eq h.degree n1, map_mul, elG, laneG, embedL_along,
    embedL_along] at this
  simp only [List.getElem_map, pointsZ, List.getElem_range]
  rw [← cast_mod_pow (two_pow_L le_rfl) ((nats out.val)[i]'(by simpa using h2)), this]; rfl
/-- The part of a place in the check ring over 2^n. -/
theorem termL (W : Words64) (h : Framed P) (S : Stands P s y) {p j : ℕ} (hp : p < P.steps.val.length) {n : Usize} (hr : (step P p).ring = .L n)
    {d v} (hd : IsVec (deg P) 1 (step P p).ring (step P p).count.val d v) (se : Sendable y.points (step P p) v)
    {w : terms.Weight} (hw : IsWeight P.terms (step P p).senders.val j (step P p).slot.val w) {e} (he : IsSmall e (deg P))
    (z : alloc.vec.Vec lam.Lam) (hz : Powers P z.val) {β : Type} {f : terms.Part → Result β} {post : β → Prop}
    (hf : ∀ q, IsPart (.L n) (step P p).count.val q (term P y.points (step P p) v j) → f q ⦃ post ⦄) : (do
      let mask ← match (step P p).mask with
        | none => ok (Array.to_slice (Std.Array.empty lam.Lam))
        | some a => do let d ← store.Store.point s a; store.Data.l d
      let a ← store.Data.l d
      let l ← lam.Lam.embed z.deref w.ring n
      let q ← terms.weigh_l a mask l n
      f q) ⦃ post ⦄ := by
  obtain ⟨n1, n2⟩ := RingOk.bits (.inr (hr ▸ (h.sized hp).ring))
  obtain ⟨-, -, form, -, -, bits⟩ := wide_step h hp (.inr hr)
  have e : (step P p).form = none := form.2 (.inl ⟨n, hr⟩)
  obtain ⟨a, rfl, rfl, -, la, -⟩ := (hr ▸ hd).lam (by simpa [e] using se.2)
  rw [Powers, ← bits n hr, if_neg (by omega)] at hz
  refine spec_bind (Pₘ := fun b : Slice lam.Lam => (b.val = [] ∨ b.val.length = a.val.length) ∧
    masked y.points (step P p) (.two n.val (a.val.map (elL n.val))) =
      .two n.val (a.val.mapIdx fun i u => elL n.val u - (b.val.map (elL n.val)).getD i 0)) ?_ fun b ⟨b1, b2⟩ => ?_
  · rw [masked, e]
    cases q : (step P p).mask with
    | none => exact (spec_ok _).2 ⟨.inl rfl, congrArg (Vec.two n.val) (List.ext_getElem (by simp) fun i _ _ => by simp [Std.Array.empty])⟩
    | some c =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, -⟩ := h.steps p hp
      refine spec_bind (Terms.wire_spec S c (hm c q).1) fun d hd => ?_
      obtain ⟨b, rfl, eb, -, lb, -⟩ := (hr ▸ hd).lam (se.1 c q)
      refine (spec_ok _).2 ⟨.inr (by rw [deref_val]; omega), ?_⟩
      simp only [Option.elim, eb, Vec.sub, Vec.neg, Vec.add, map_readAt_self, deref_val]
      exact congrArg _ (List.ext_getElem (by simp; omega) fun i h1 h2 => by
        simp [show i < b.val.length by simp at h1; omega, sub_eq_add_neg])
  refine spec_bind (dataL_spec _) fun a' ea => spec_bind ((((inLam_holds W n n1 (by omega)).2.2.2 _ _ he).2 _ (by rwa [deref_val])).1 _) fun l hl => ?_
  have ea : a'.val = a.val := ea
  refine spec_bind ((weighedWide_holds W).2 n a' b l n1 n2 (ea ▸ la ▸ (h.sized hp).count) (ea ▸ b1)) fun q hq => hf q ?_
  rw [ea, la, hl.2, elG, intoL_along h.degree n1] at hq
  rw [term, hr, if_neg nofun, b2]
  convert hq using 1
  exact congrArg (Vec.two n.val) (List.ext_getElem (by simp) fun i _ _ => by
    simp only [List.getElem_map, List.getElem_mapIdx, weightsAt, ← hw.ring _ n1 (by omega)]; rfl)
theorem keptStar_plain {u : ℕ → Vec} {t : Step} (h : ∀ n, t.ring ≠ .Z n) : keptStar u t = [] := by
  unfold keptStar; split
  · exact (h _ ‹_›).elim
  · rfl
theorem keptStar_le (u : ℕ → Vec) (t : Step) : (keptStar u t).length ≤ 1 := by unfold keptStar; split <;> simp

theorem term_spec (W : Words64) (h : Framed P) (e : r.plan = P) (S : Stands P r.store y) (he : IsSmall r.small (deg P)) (hz : Powers P r.z.val)
    (lt : y.stars.length < 2 ^ 60) (p : Usize) (hp : p.val < P.steps.val.length) (nb : Valued (step P p.val))
    {d : store.Data} {v : Vec} {w : terms.Weight} {j : ℕ} (hd : IsVec (deg P) 1 (step P p.val).ring (step P p.val).count.val d v)
    (hk : ∀ i, (step P p.val).kind ≠ .Input i) (hf : ∀ f ∈ (step P p.val).form, ∀ a ∈ reads f ++ dotWires (step P p.val), (y.points a).There)
    (hj : j < P.terms.n.val) (hm : r.me.val = j)
    (hw : IsWeight P.terms (step P p.val).senders.val j (step P p.val).slot.val w) :
    run.Run.term r p d w ⦃ o r' => r' = { r with store := r'.store } ∧ (∃ l, (Own y (step P p.val) v → l = keptStar y.points (step P p.val)) ∧
      Stands P r'.store { y with stars := y.stars ++ l }) ∧ Gave (step P p.val) (Own y (step P p.val) v) (firstAt P j y (step P p.val) v) o ⦄ := by
  have S0 : Stands P r.store { y with stars := y.stars ++ [] } := by rwa [List.append_nil]
  have own : Own y (step P p.val) v ↔ (∀ a ∈ (step P p.val).mask, (y.points a.val).There) ∧ ((step P p.val).form = none → v.There) := by
    unfold Own
    split
    · exact (hk _ ‹_›).elim
    · rfl
  have ring := (h.sized hp).ring.cases
  have sa : cell r.plan.steps p ⦃ t => t = step P p.val ⦄ := by rw [e]; exact step_at p hp
  unfold run.Run.term
  step with sa as ⟨t, ht⟩
  subst ht
  step with masked_spec h S hp as ⟨b, hb⟩
  step as ⟨c, hc⟩
  rw [hd.there] at hc
  refine ite_spec (fun g => ?_) fun g => ?_
  · have o : Own y (step P p.val) v := by
      rw [own, ← hb, ← hc]
      cases g' : (step P p.val).form <;> simp_all
    have se : Sendable y.points (step P p.val) v := ⟨(own.1 o).1, by
      cases g' : (step P p.val).form
      · exact (own.1 o).2 g'
      · exact hf _ g'⟩
    have fin (hz : ∀ n, (step P p.val).ring ≠ .Z n ∧ (step P p.val).ring ≠ .L n)
        (hg : (step P p.val).ring ≠ .Large ∧ (step P p.val).ring ≠ .Large6) : (do
        let q ← run.plain_part r.store (step P p.val) d w; ok (core.result.Result.Ok q, r) : Result (core.result.Result terms.Part Abort × run.Run))
        ⦃ o r' => r' = { r with store := r'.store } ∧ (∃ l, (Own y (step P p.val) v → l = keptStar y.points (step P p.val)) ∧
          Stands P r'.store { y with stars := y.stars ++ l }) ∧
          Gave (step P p.val) (Own y (step P p.val) v) (firstAt P j y (step P p.val) v) o ⦄ := by
      refine spec_bind (plain_part_spec W h S hp nb hd hk hz hg se hw) fun q hq => (spec_ok _).2
        ⟨rfl, ⟨[], fun _ => (keptStar_plain fun n => (hz n).1).symm, S0⟩, ?_⟩
      rw [Gave, if_pos o]; exact ⟨q, rfl, hq⟩
    have part {n} (c : (step P p.val).ring = .Z n ∨ (step P p.val).ring = .L n) :
        firstAt P j y (step P p.val) v = term P y.points (step P p.val) v j := by
      rcases (wide_step h hp c).2.1 with k | k <;> simp only [firstAt, k]
    rcases ring with c | c | c | c | ⟨n, c, n1, n2⟩ | ⟨n, c, -⟩ | c | c | c | c | c | c <;> simp only [c]
    iterate 4 simpa only [c] using fin (by simp [c]) (by simp [c])
    · obtain ⟨f, ef⟩ := Option.ne_none_iff_exists'.1 (mt (wide_step h hp (.inl c)).2.2.1.1 (by simp [c]))
      have se' : Sendable y.points (step P p.val) .none := ⟨se.1, by simpa [ef] using se.2⟩
      refine spec_bind ((weighedWide_holds W).1 P _ y _ n h S he _ hp c se' (S.stars.length_eq ▸ lt)) ?_
      rintro ⟨u, s'⟩ ⟨u1, -, u3, u4⟩
      refine spec_bind (scaledG_holds _ _ he (step P p.val).count.val u.deref u.deref w.ring (by simpa using u1)).2 fun out ⟨o1, o2⟩ => ?_
      refine spec_bind (Terms.wipe_words _) fun _ _ => (spec_ok _).2 ⟨rfl, ⟨_, fun _ => rfl, u4⟩, ?_⟩
      rw [Gave, if_pos o, part (.inl c), c, show term P y.points (step P p.val) v j = term P y.points (step P p.val) .none j by
        simp only [term, masked, ef, Option.elim]]
      exact ⟨_, rfl, termZ h S hp c hj se' hw u3 o1 (by simpa using o2 _ n1 (by omega))⟩
    · refine termL W h S hp c hd se hw he r.z hz fun q hq => (spec_ok _).2 ⟨rfl, ⟨[], fun _ => (keptStar_plain (by simp [c])).symm, S0⟩, ?_⟩
      rw [Gave, if_pos o, part (.inr c), c]; exact ⟨q, rfl, hq⟩
    iterate 2 simpa only [c] using fin (by simp [c]) (by simp [c])
    rotate_left 2
    iterate 2 simpa only [c] using fin (by simp [c]) (by simp [c])
    all_goals
      have wide : WideStep P (step P p.val) := ((h.steps _ hp).1.resolve_left (by simp [c, PlainRing])).resolve_right
        (by simp [c, ShortRing])
      refine spec_bind (Large.lagrangeP_spec _ r.me (by have := h.n_le; omega)) fun g hg => ?_
      refine spec_bind (weighedLarge_holds W P _ y h S _ hp d v g j (by simp [c]) hd se (hm ▸ hg)) fun q hq => (spec_ok _).2
        ⟨rfl, ⟨[], fun _ => (keptStar_plain (by simp [c])).symm, S0⟩, ?_⟩
      rw [Gave, if_pos o]
      refine ⟨q, rfl, ?_⟩
      rcases wide.2.1 with k | k <;> simpa only [firstAt, k] using hq
  · refine (spec_ok _).2 ⟨rfl, ?_⟩
    suffices no : ¬ Own y (step P p.val) v from ⟨⟨[], fun o => (no o).elim, S0⟩, by rw [Gave, if_neg no]⟩
    rw [own, ← hb, ← hc]
    cases g' : (step P p.val).form <;> simp_all

theorem list_spec (W : Words64) (S : Stands P s y) (a o : Wire) (c : Usize) {ring : Ring} (hr : PlainRing ring) (hc : c.val < cap)
    (ha : IsWire P a.val ring c.val) (ho : IsWire P o.val ring c.val) :
    run.list s a o c ⦃ q => if (y.values o.val).There ∧ (y.values a.val).There then
      ∃ u, q = .Ok u ∧ IsPart ring c.val u ((y.values o.val).sub (y.values a.val)) else q = .Err .Order ⦄ := by
  unfold run.list
  step with value_is S o ho.1 as ⟨d, hd⟩
  step as ⟨b, hb⟩
  rw [hd.there] at hb
  split <;> rename_i g
  · step with value_is S a ha.1 as ⟨d1, hd1⟩
    step as ⟨b1, hb1⟩
    rw [hd1.there] at hb1
    split <;> rename_i g1
    · step with value_is S o ho.1 as ⟨d2, hd2⟩
      step with value_is S a ha.1 as ⟨d3, hd3⟩
      rw [ho.2.1, ho.2.2] at hd2
      rw [ha.2.1, ha.2.2] at hd3
      step with (lists_holds W (deg P) ring c d2 d3 _ _ (.inl hr) hc hd3 (hb1.1 g1)).1 hr hd2 (hb.1 g) as ⟨u, hu⟩
      rw [if_pos ⟨hb.1 g, hb1.1 g1⟩]
      exact ⟨u, rfl, hu⟩
    · simp [← hb1, g1]
  · simp [← hb, g]

theorem first_part_spec (W : Words64) (h : Framed x.plan) (R : Core r x) (hz : Powers x.plan r.z.val) (p : Usize)
    (hp : p.val < x.plan.steps.val.length) (nb : Valued (step x.plan p.val))
    (hf : ∀ f ∈ (step x.plan p.val).form, ∀ a ∈ reads f ++ dotWires (step x.plan p.val), (x.mem.points a).There)
    (lt : x.mem.stars.length < 2 ^ 60) :
    run.Run.first_part r p ⦃ o r' => Frame r r' ∧ (∃ l, (Own x.mem (step x.plan p.val) (x.mem.handed p.val) → l = keptStar x.mem.points (step x.plan p.val)) ∧
      Core r' (more (x.hand p.val .none) l)) ∧ Gave (step x.plan p.val)
      (Own x.mem (step x.plan p.val) (x.mem.handed p.val)) (firstAt x.plan x.me x.mem (step x.plan p.val) (x.mem.handed p.val)) o ⦄ := by
  obtain ⟨ring, -, hc, -, -, -, -, hs, -, -, -, -, hm, ho, -, -, -, -, hk⟩ := h.steps _ hp
  unfold run.Run.first_part
  rw [R.fixed.1]
  step with step_at p hp as ⟨t, ht⟩
  step with step_at p hp as ⟨t1, ht1⟩
  subst ht ht1
  step with core_weight W h R _ _ (senders_lt h hp) hs as ⟨w, r1, hw, R1, f1⟩
  have l : p.val < r1.store.handed.val.length := R1.store.handed.1 ▸ hp
  have hd := R1.store.handed.2 _ l
  step as ⟨d, back, ed, eb⟩
  subst ed eb
  have sa : cell r1.plan.steps p ⦃ t => t = step x.plan p.val ⦄ := by rw [R1.fixed.1]; exact step_at p hp
  step with sa as ⟨t, ht⟩
  subst ht
  have S := R1.store.set_handed (p := p.val) (d := .None) (v := .none) (isVec_none.2 rfl) (a := r1.store.handed.set p .None) (by simp)
  have R2 : Core { r1 with store := { r1.store with handed := r1.store.handed.set p .None } } (x.hand p.val .none) :=
    ⟨R1.fixed, R1.view, S, R1.panels, R1.me⟩
  have f2 : Frame r { r1 with store := { r1.store with handed := r1.store.handed.set p .None } } := by rw [f1]; rfl
  by_cases c : ∃ i, (step x.plan p.val).kind = .Input i
  · obtain ⟨i, c⟩ := c
    simp only [c] at hk
    obtain ⟨-, -, -, a, o, u, ea, eo, -⟩ := hk
    replace ring := ring.resolve_right fun k => by
      rcases k with k | k
      · rcases k.2.1 with k | k <;> simp [c] at k
      · rcases k.2 with k | k | ⟨_, k⟩ <;> simp [c] at k
    simp only [run.input, c, ea, eo, bind_tc_ok]
    step with sa as ⟨t, ht⟩
    subst ht
    step with list_spec W S a o _ ring hc (hm a ea).1 (ho o eo) as ⟨q, hq⟩
    refine ⟨f2, ⟨[], fun _ => (keptStar_plain fun n => (ring.narrow n).1).symm, by rwa [more, List.append_nil]⟩, ?_⟩
    simpa [Gave, Own, firstAt, c, ea, eo] using hq
  · have n : run.input (step x.plan p.val) = ok none := by
      unfold run.input
      split
      · exact (c ⟨_, ‹_›⟩).elim
      all_goals rfl
    simp only [n, bind_tc_ok]
    refine spec_mono (term_spec W h R2.fixed.1 S R2.fixed.2.2.2.2 (by rw [f1]; exact hz) lt p hp nb hd (fun i e => c ⟨i, e⟩) hf (R.me_lt h) R2.fixed.2.1 hw) ?_
    rintro ⟨o, r'⟩ ⟨e, ⟨l, el, S'⟩, g⟩
    refine ⟨f2.trans (by unfold Frame; rw [e]), ⟨l, el, ?_⟩, g⟩
    rw [e]
    exact ⟨R2.fixed, R2.view, S', R2.panels, R2.me⟩

theorem add_further_spec (W : Words64) (h : Framed x.plan) (R : Core r x) (p : Usize) (hp : p.val < x.plan.steps.val.length) (i : Usize)
    (hi : i.val < (step x.plan p.val).parts.val.length) (t : (x.mem.points ((step x.plan p.val).parts.val[i.val]).val).There) {q v}
    (hq : IsPart (step x.plan p.val).ring (step x.plan p.val).count.val q v) :
    run.Run.add_further r p i q ⦃ r' q' => Frame r r' ∧ Core r' x ∧ IsPart (step x.plan p.val).ring (step x.plan p.val).count.val q'
      (v.add (further x.plan x.mem.points (step x.plan p.val) x.me ((step x.plan p.val).parts.val[i.val]).val)) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hn, -⟩ := h.steps _ hp
  obtain ⟨-, -, -, lane, wire, -⟩ := hn.2 _ (List.getElem_mem hi)
  unfold run.Run.add_further
  rw [R.fixed.1]
  step with step_at p hp as ⟨t0, ht⟩
  subst ht
  step as ⟨a, ha⟩
  subst ha
  step with step_at p hp as ⟨t1, ht⟩
  subst ht
  step with node_at _ wire.1 as ⟨n, en⟩
  subst en
  step with core_weight W h R _ _ (senders_lt h hp) (h.nodes _ wire.1).2.2.2.1 as ⟨w, r1, hw, R1, f1⟩
  rw [show r1.plan = x.plan from R1.fixed.1]
  step with step_at p hp as ⟨t2, ht⟩
  subst ht
  step with (weighedParts_holds W).1 _ _ _ h R1.store _ hp _ (List.getElem_mem hi) w _ t hw as ⟨u, hu⟩
  step with (weighedParts_holds W).2 _ _ q u _ _ lane hq hu as ⟨q', hq'⟩
  exact ⟨by rw [f1]; rfl, R1, hq'⟩

theorem part_spec (W : Words64) (h : Framed x.plan) (R : Core r x) (hz : Powers x.plan r.z.val) (p : Usize)
    (hp : p.val < x.plan.steps.val.length) (nb : Valued (step x.plan p.val))
    (hf : ∀ f ∈ (step x.plan p.val).form, ∀ a ∈ reads f ++ dotWires (step x.plan p.val) ++ nats (step x.plan p.val).parts.val,
      (x.mem.points a).There) (lt : x.mem.stars.length < 2 ^ 60) :
    run.Run.part r p ⦃ o r' => Frame r r' ∧
      (∃ l, (Own x.mem (step x.plan p.val) (x.mem.handed p.val) → l = keptStar x.mem.points (step x.plan p.val)) ∧
      Core r' (more (x.hand p.val .none) l)) ∧ Gave (step x.plan p.val)
      (Own x.mem (step x.plan p.val) (x.mem.handed p.val)) (partAt x.plan x.me x.mem (step x.plan p.val) (x.mem.handed p.val)) o ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hn, -⟩ := h.steps _ hp
  unfold run.Run.part
  step with first_part_spec W h R hz p hp nb (fun f e a ha => hf f e a (List.mem_append_left _ ha)) lt as ⟨o, r1, f1, l, el, R1, g⟩
  by_cases own : Own x.mem (step x.plan p.val) (x.mem.handed p.val)
  swap
  · rw [Gave, if_neg own] at g
    subst g
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, fromRes]
    exact (spec_ok _).2 ⟨f1, ⟨l, el, R1⟩, by rw [Gave, if_neg own]⟩
  rw [Gave, if_pos own] at g
  obtain ⟨q, rfl, hq⟩ := g
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  rw [show r1.plan = x.plan from R1.fixed.1]
  step with step_at p hp as ⟨t, ht⟩
  subst ht
  have key : run.Run.part_loop ⟨0#usize, (step x.plan p.val).parts.len⟩ r1 p q ⦃ a b => Frame r1 a ∧ Core a (more (x.hand p.val .none) l) ∧
      IsPart (step x.plan p.val).ring (step x.plan p.val).count.val b
        (partAt x.plan x.me x.mem (step x.plan p.val) (x.mem.handed p.val)) ⦄ := by
    rw [partAt_eq fun a ha => (hn.2 a ha).1]
    unfold run.Run.part_loop
    refine index_loop _ (fun k (a : run.Run × terms.Part) => Frame r1 a.1 ∧ Core a.1 (more (x.hand p.val .none) l) ∧
      IsPart (step x.plan p.val).ring (step x.plan p.val).count.val a.2 (((step x.plan p.val).parts.val.take k).foldl
        (fun v a => v.add (further x.plan x.mem.points (step x.plan p.val) x.me a.val))
        (firstAt x.plan x.me x.mem (step x.plan p.val) (x.mem.handed p.val)))) _ _ _ _ (by simp) ⟨.refl _, R1, hq⟩ ?_ ?_
    · rintro i it it' ⟨a, b⟩ hi e ⟨I1, I2, I3⟩
      have hi : i.val < (step x.plan p.val).parts.val.length := by simpa using hi
      obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 (hn.2 _ (List.getElem_mem hi)).2.2.1
      simp only [run.Run.part_loop.body, e, bind_tc_ok]
      refine spec_bind (add_further_spec (x := more (x.hand p.val .none) l) W h I2 p hp i hi
        (hf f ef _ (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem hi)))) I3) ?_
      rintro ⟨a', b'⟩ ⟨J1, J2, J3⟩
      refine (spec_ok _).2 ⟨_, rfl, I1.trans J1, J2, ?_⟩
      rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
      exact J3
    · rintro it it' ⟨a, b⟩ e I
      simp only [run.Run.part_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp)] at I
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  step with key as ⟨a, b, ea, ca, eb⟩
  exact ⟨f1.trans ea, ⟨l, el, ca⟩, by rw [Gave, if_pos own]; exact ⟨b, rfl, eb⟩⟩

end Gather
end Refine.SeedEngine.Batch.Proof
