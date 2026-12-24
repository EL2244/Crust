import MoulinCores.Proof.Wire.FirstPlan
import MoulinCores.Witness.Wire.Opens

/-! # The first kind: Check, Open and Answer open what they should

Fix a function `g` for all oracles. On true values the reply of Check passes the test of each honest signer. The messages of Open, with the
deposits, sum to `λ Δ₁ - a` and its twin. After a true Open with a pass, the messages of Answer give all keys, and so the response. -/
noncomputable section
namespace MoulinCores.Wire.First.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical
open Wire.Witness (Passes response wires_true wires_pass)
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (J : Job R)

/-- The hidden values of the kit and its pool. -/
def drawn (κ : Name) : Hidden R := ⟨g .tagKeys, g (.blinds κ.1), (g (.screens κ)).1, (g (.screens κ)).2⟩
/-- The places of a pool, a kit and a nonce. -/
abbrev Places (R : Rings p) := (Lot.pool 0).Msg R × (Lot.kit 0).Msg R × (Lot.nonce 0).Msg R
def Places.join (x : Places R) : Products R := joined x.1 x.2.1 x.2.2
/-- The hand pads from the helper `i` toward the signer `j`. -/
def pads (κ ν : Name) (i j : p.Party) : Places R := (g (.hands (.pool κ.1)) i j, g (.hands (.kit κ)) i j, g (.hands (.nonce ν)) i j)
/-- The keys of `j` under a label. -/
def own (j : p.Party) : Label R → Twin R | .answer a v e => g (.keys a v e) j | _ => 0
/-- The message of `j` before wrap and lock. -/
def inner (j : p.Party) (l : Label R) : l.Msg := l.gather J.crew j fun O =>
  term panel C' J.crew J.named (drawn g l.kit) J.base.values (J.noise j)
    (Places.join (∑ i ∈ (panel J.crew \ p.signers J.crew) \ C, pads g l.kit J.nonce i j)) (own g j l) j l O +
  ∑ i ∈ (O \ C).erase j, signed j i (g (.pads l) s(j, i))
/-- The message of `j`. -/
def sent (j : p.Party) : (l : Label R) → l.Msg
  | .answer a v e => let m := inner panel g C C' J j (.answer a v e); let ξ := g (.keys a v e) j
    (m.1, m.2.1 + fun i => if i ∈ p.signers J.crew then g (.hash (.wrap a v e j ξ.1)) i else 0, m.2.2 + g (.hash (.lock a v e j ξ)))
  | l => inner panel g C C' J j l
/-- The deposit of the helper `j`. -/
def given (κ : Name) (j : p.Party) (y : Lot) : y.Msg R :=
  (products C' (panel J.crew) J.named (drawn g κ) J.base.values j).part y + ∑ l ∈ p.signers J.crew \ C, g (.hands y) j l
/-- The sum of the deposits of the honest helpers, and of the products of the corrupt ones, which read named points alone. -/
def kept (κ : Name) : Products R := Places.join
  (∑ i ∈ (panel J.crew \ p.signers J.crew) \ C,
      (given panel g C C' J κ i (.pool κ.1), given panel g C C' J κ i (.kit κ), given panel g C C' J κ i (.nonce J.nonce)) +
    ∑ i ∈ (panel J.crew \ p.signers J.crew) ∩ C, let x := products C' (panel J.crew) J.named ⟨J.named.tagKey, 0, 0, 0⟩ 0 i
      (x.part (.pool 0), x.part (.kit 0), x.part (.nonce 0)))
/-- What the corrupt signers add, with no key of their own. It reads named points alone. -/
def known (l : Label R) : l.Msg := ∑ i ∈ p.signers J.crew ∩ C,
  term panel C' J.crew J.named ⟨J.named.tagKey, 0, 0, 0⟩ 0 0 (Places.join 0) 0 i l (p.signers J.crew)

/-- **These are the messages and deposits of the game,** when the oracles are the functions `H` and `g`. -/
theorem fixed_send (H : Bytes → Out) (j : p.Party) (l : Label R) (κ : Name) (y : Lot) :
    fixed (V := Two (fun _ => Out) Table.Val) (fun | .inl x => H x | .inr z => g z)
      (send panel C C' J.crew J.named J.base.values (J.noise j) J.nonce j l) = .pure (sent panel g C C' J j l) ∧
    fixed (V := Two (fun _ => Out) Table.Val) (fun | .inl x => H x | .inr z => g z)
      (give panel C C' J.crew J.named J.base.values κ j y) = .pure (given panel g C C' J κ j y) := by
  refine ⟨?_, rfl⟩
  have e (κ : Name) : Places.join (∑ i ∈ (panel J.crew \ p.signers J.crew) \ C, pads g κ J.nonce i j) =
      joined (∑ i ∈ (panel J.crew \ p.signers J.crew) \ C, g (.hands (.pool κ.1)) i j) (∑ i ∈ (panel J.crew \ p.signers J.crew) \ C, g (.hands (.kit κ)) i j)
        (∑ i ∈ (panel J.crew \ p.signers J.crew) \ C, g (.hands (.nonce J.nonce)) i j) := by
    simp only [Places.join, pads, Prod.fst_sum, Prod.snd_sum]
  cases l <;> simp only [sent, inner, e] <;> rfl

variable {panel g C C' J} {ε : ℝ}
structure Fits (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (R : Rings p) (ε : ℝ) : Prop where
  (profile : p.Ok) (rings : Ok R panel ε) (within : C ⊆ C') (size : #C' = p.f)

/-! ## Sums of points -/
theorem twin_mem (h : Fits panel C C' R ε) {j : p.Party} (hj : j ∈ C') (a : R.Slot) (y : p.Party → Twin R) (x : Twin R) : twinPoint C' j a y x = y j :=
  Prod.ext (Sums.point_mem h.rings.slots hj ..) (Sums.point_mem h.rings.slots hj ..)
theorem sum_twin (h : Fits panel C C' R ε) {O : Finset p.Party} (hO : p.f < #O) (a : R.Slot) (y : p.Party → Twin R) (x : Twin R) :
    ∑ j ∈ O, twinWeight O j a * twinPoint C' j a y x = x :=
  Prod.ext (Prod.fst_sum.trans (Sums.sum_point h.rings.slots (h.size ▸ hO) .mask (a, fun l => (y l).1) x.1))
    (Prod.snd_sum.trans (Sums.sum_point h.rings.slots (h.size ▸ hO) .pass (a, fun l => (y l).2) x.2))
theorem sum_twins (h : Fits panel C C' R ε) {O : Finset p.Party} (hO : 2 * p.f < #O) (a : R.Slot) (y y' : p.Party → Twin R) (x x' : Twin R) :
    ∑ j ∈ O, twinWeight O j a * twinPoint C' j a y x * twinPoint C' j a y' x' = x * x' :=
  Prod.ext (Prod.fst_sum.trans (Sums.sum_product h.rings.slots (h.size ▸ hO) .mask (a, fun l => (y' l).1) _ x.1 x'.1))
    (Prod.snd_sum.trans (Sums.sum_product h.rings.slots (h.size ▸ hO) .pass (a, fun l => (y' l).2) _ x.2 x'.2))
theorem products_mem (h : Fits panel C C' R ε) {j : p.Party} (hj : j ∈ C') (O : Finset p.Party) (m : Named R) (s s' : Hidden R) (o o' : R.Values) :
    products C' O m s o j = products C' O m s' o' j := by
  simp only [products, twin_mem h hj, Rings.Outputs.zip, Sums.point_mem h.rings.slots hj]
/-- What a view weighs, as an additive map on places. -/
def weighs (v : View) : Places R →+ Twin R := .mk' (fun x => x.join.weigh v) fun x y => by
  simp only [Places.join, joined, Products.weigh, Rings.Outputs.masked, Rings.Outputs.passes, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
    sum_add_distrib, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring
def places (x : Products R) : Places R := (x.part (.pool 0), x.part (.kit 0), x.part (.nonce 0))
theorem weighs_places (v : View) (x : Products R) : weighs v (places x) = x.weigh v := rfl
/-- The deposits less all hand pads are the products of the helpers. -/
theorem kept_eq (h : Fits panel C C' R ε) (κ : Name) : kept panel g C C' J κ = Places.join
    (∑ i ∈ panel J.crew \ p.signers J.crew, places (products C' (panel J.crew) J.named (drawn g κ) J.base.values i) +
      ∑ j ∈ p.signers J.crew \ C, ∑ i ∈ (panel J.crew \ p.signers J.crew) \ C, pads g κ J.nonce i j) := by
  rw [kept, sum_comm, ← sum_inter_add_sum_sdiff (panel J.crew \ p.signers J.crew) C, add_assoc, ← sum_add_distrib, add_comm]
  congr 2
  · exact sum_congr rfl fun i hi => by rw [products_mem h (h.within (mem_inter.1 hi).2) _ _ _ (drawn g κ) _ J.base.values]; rfl
  · refine sum_congr rfl fun i _ => ?_
    simp only [given, places, pads, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum]
    exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩
theorem split_panel {A : Type} [AddCommMonoid A] (h : Fits panel C C' R ε) (c : p.Crew) (f : p.Party → A) :
    ∑ j ∈ p.signers c \ C, f j + ∑ j ∈ p.signers c ∩ C, f j + ∑ j ∈ panel c \ p.signers c, f j = ∑ j ∈ panel c, f j := by
  rw [add_comm (∑ j ∈ _ \ C, f j), sum_inter_add_sum_sdiff, add_comm, sum_sdiff (h.rings.panels c).1]
theorem sum_weigh (h : Fits panel C C' R ε) (s : Hidden R) (v : View) (χ : R.Weights) :
    ∑ j ∈ panel J.crew, (products C' (panel J.crew) J.named s J.base.values j).weigh v =
      s.blind * (R.wires χ J.fixed.lead v J.base.values 1 .mask, R.wires χ J.fixed.lead v J.base.values 1 .pass) := by
  have hO : 2 * #C' < #(panel J.crew) := by have := (h.rings.panels J.crew).2; have := h.size; omega
  have a : Sums.Adds (panel J.crew) (fun j => (products C' (panel J.crew) J.named s J.base.values j).outputs)
      (fun | .mask => s.blind.1 | .pass => s.blind.2 | _ => 0) J.base.values := by
    have z {t : Tested} (x : R.Λ t) : ∑ _j ∈ panel J.crew, (0 : R.Λ t) = 0 * x := by simp
    have m (a : R.Held .mask) (x) := Sums.sum_product h.rings.slots hO .mask a (fun l => (J.named.blind a.1 l).1) s.blind.1 x
    exact ⟨fun _ => z _, fun _ => z _, fun _ => z _, fun _ => z _, fun _ => m .., fun _ => m .., m ..,
      fun _ => Sums.sum_product h.rings.slots hO .pass _ (fun l => (J.named.blind _ l).2) s.blind.2 _⟩
  have one := sum_twin h (O := panel J.crew) (by have := h.size; omega) default (J.named.blind default) s.blind
  refine Prod.ext ?_ ?_
  · have := congrArg Prod.fst one
    rw [Prod.fst_sum] at this
    simp only [Products.weigh, Prod.fst_sum, sum_sub_distrib, ← mul_sum, a.masked]
    rw [show ∑ j ∈ panel J.crew, (products C' (panel J.crew) J.named s J.base.values j).one.1 = s.blind.1 from this]
    change _ = s.blind.1 * (J.base.values.masked v.chal - R.upMask v.mask * 1); ring
  · have := congrArg Prod.snd one
    rw [Prod.snd_sum] at this
    simp only [Products.weigh, Prod.snd_sum, sum_sub_distrib, a.passes]
    rw [show ∑ j ∈ panel J.crew, (products C' (panel J.crew) J.named s J.base.values j).one.2 = s.blind.2 from this]
    change _ = s.blind.2 * (1 - J.base.values.passes v.mask); ring

/-! ## Open -/
variable (panel g C C' J) in
/-- What the coordinator forms in Open. -/
def opened (a : Name) (v : View) : Twin R :=
  ∑ j ∈ p.signers J.crew \ C, sent panel g C C' J j (.open a v) + known panel C C' J (.open a v) + (kept panel g C C' J v.kit).weigh v
/-- **Open shows `λ Δ₁ - a` and `λ' Δ' - a'`.** -/
theorem opens (h : Fits panel C C' R ε) (a : Name) (v : View) : opened panel g C C' J a v =
    g (.blinds v.kit.1) * (R.upMask (J.base.masked v.chal - v.mask), if Passes J.base v.mask then 0 else 1) - (g (.screens v.kit)).1 := by
  have hS : p.f < #(p.signers J.crew) := by have := h.profile.sizes.1; have := h.profile.sizes.2.2 J.crew; omega
  have k : known panel C C' J (.open a v) = ∑ i ∈ p.signers J.crew ∩ C, ((products C' (panel J.crew) J.named (drawn g v.kit) J.base.values i).weigh v -
      twinWeight (p.signers J.crew) i default * twinPoint C' i default J.named.screen (g (.screens v.kit)).1) :=
    sum_congr rfl fun i hi => by
      have m := h.within (mem_inter.1 hi).2
      simp only [term, twin_mem h m, products_mem h m _ _ _ (drawn g v.kit) _ J.base.values]
      exact sub_eq_self.2 (map_zero (weighs v))
  have w := sum_weigh (J := J) h (drawn g v.kit) v (Classical.arbitrary _)
  have s := sum_twin h hS default J.named.screen (g (.screens v.kit)).1
  rw [← split_panel h, wires_pass, show R.wires _ J.fixed.lead v J.base.values 1 .mask = R.upMask (J.base.masked v.chal - v.mask) from by
    change J.base.values.masked v.chal - R.upMask v.mask * 1 = _; rw [Sums.values_masked, mul_one, map_sub]] at w
  rw [← sum_inter_add_sum_sdiff _ C] at s
  have z := SeedEngine.Proof.Pad.sum_signed (p.signers J.crew \ C) (g (.pads (.open a v)))
  rw [opened, k, kept_eq h, show ∀ x : Places R, x.join.weigh v = weighs v x from fun _ => rfl]
  rw [map_add, map_sum, sum_congr rfl fun i _ => weighs_places v _]
  simp only [sent, inner, Label.gather, term, Label.kit, map_sum, sum_add_distrib, sum_sub_distrib,
    show ∀ x : Places R, x.join.weigh v = weighs v x from fun _ => rfl]
  change _ = (drawn g v.kit).blind * _ - _
  rw [← w, z]
  change _ - ∑ j ∈ _, twinWeight _ j default * twinPoint C' j default J.named.screen (g (.screens v.kit)).1 - _ + _ + _ + _ = _
  linear_combination -s

/-! ## Answer -/
/-- Before wraps and locks, the values toward a signer `i` sum to `f_i (e + a)` plus its keys, and the responses to `∑ y_j + c s₁`. -/
theorem sum_inner (h : Fits panel C C' R ε) (a : Name) (v : View) (e : Twin R) :
    let m := ∑ j ∈ p.signers J.crew \ C, inner panel g C C' J j (.answer a v e) + known panel C C' J (.answer a v e)
    (∀ i ∈ p.signers J.crew, (m.1 i, m.2.1 i) + (kept panel g C C' J v.kit).screened i =
      (g (.screens v.kit)).2 i * (e + (g (.screens v.kit)).1) + if i ∈ C then 0 else g (.keys a v e) i) ∧ m.2.2 = response C J.base v.chal := by
  have hS : p.f < #(p.signers J.crew) := by have := h.profile.sizes.1; have := h.profile.sizes.2.2 J.crew; omega
  have z := SeedEngine.Proof.Pad.sum_signed (p.signers J.crew \ C) (g (.pads (.answer a v e)))
  refine ⟨fun i hi => ?_, ?_⟩
  · let t (j : p.Party) : Twin R := e * (twinWeight (p.signers J.crew) j default * twinPoint C' j default (J.named.factor i) ((g (.screens v.kit)).2 i)) +
      (products C' (panel J.crew) J.named (drawn g v.kit) J.base.values j).screened i
    let hand (j : p.Party) : Twin R := (∑ l ∈ (panel J.crew \ p.signers J.crew) \ C, pads g v.kit J.nonce l j).2.1.2.2 i
    let π (x : (Label.answer a v e).Msg) : Twin R := (x.1 i, x.2.1 i)
    have π_add (x y) : π (x + y) = π x + π y := rfl
    have π_sum (s : Finset p.Party) (f : p.Party → (Label.answer a v e).Msg) : π (∑ j ∈ s, f j) = ∑ j ∈ s, π (f j) := map_sum (AddMonoidHom.mk' π π_add) f s
    have honest (j) : π (inner panel g C C' J j (.answer a v e)) = t j - hand j + (if i = j then g (.keys a v e) j else 0) +
        π (∑ l ∈ (p.signers J.crew \ C).erase j, signed j l (g (.pads (.answer a v e)) s(j, l))) := by
      simp only [π, inner, Label.gather, if_pos hi, t, ← mul_assoc]; rfl
    have k : π (known panel C C' J (.answer a v e)) = ∑ j ∈ p.signers J.crew ∩ C, t j := by
      rw [known, π_sum]
      refine sum_congr rfl fun j hj => ?_
      have m := h.within (mem_inter.1 hj).2
      simp only [π, t, term, twin_mem h m, products_mem h m _ _ _ (drawn g v.kit) _ J.base.values, ite_self, add_zero, mul_assoc]
      exact sub_zero _
    have s₁ := sum_twin h hS default (J.named.factor i) ((g (.screens v.kit)).2 i)
    have s₂ := sum_twins h (O := panel J.crew) (h.rings.panels J.crew).2 default (J.named.factor i) J.named.screen ((g (.screens v.kit)).2 i)
      (g (.screens v.kit)).1
    rw [← sum_inter_add_sum_sdiff _ C] at s₁
    rw [← split_panel h] at s₂
    have key : ∑ j ∈ p.signers J.crew \ C, (if i = j then g (.keys a v e) j else 0) = if i ∈ C then 0 else g (.keys a v e) i := by
      rw [sum_ite_eq]; simp [hi]
    change π _ + _ = _
    rw [π_add, π_sum, k, kept_eq h]
    simp only [honest, sum_add_distrib, sum_sub_distrib, ← π_sum, z, key, t, ← mul_sum]
    have scr : (Places.join (∑ l ∈ panel J.crew \ p.signers J.crew, places (products C' (panel J.crew) J.named (drawn g v.kit) J.base.values l) +
        ∑ j ∈ p.signers J.crew \ C, ∑ l ∈ (panel J.crew \ p.signers J.crew) \ C, pads g v.kit J.nonce l j)).screened i =
        ∑ l ∈ panel J.crew \ p.signers J.crew, (products C' (panel J.crew) J.named (drawn g v.kit) J.base.values l).screened i +
          ∑ j ∈ p.signers J.crew \ C, hand j := by
      simp only [Places.join, joined, hand, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]; rfl
    rw [scr, show π 0 = 0 from rfl]
    simp only [products, drawn]
    linear_combination e * s₁ + s₂
  · have a' := (Sums.adds_weighted (C' := C') h.rings.slots (O := p.signers J.crew) (h.size ▸ hS) J.named.holds J.base.values).shift v.chal
    have sh : J.base.values.shift v.chal = scale v.chal (modq J.fixed.key.1) := funext fun i => by
      have := map_scale R.upLow v.chal (modq J.fixed.key.1) i
      simp only [modq] at this
      simp only [Rings.Outputs.shift, Wire.Job.values, Job.base, ← this, h.rings.back.2.1]
    rw [sh, ← sum_inter_add_sum_sdiff _ C] at a'
    have z' := congrArg (·.2.2) z
    simp only [Prod.snd_sum] at z'
    simp only [inner, known, Label.gather, term, Prod.snd_add, Prod.snd_sum, sum_add_distrib, z', zero_add]
    rw [sum_congr (s₁ := p.signers J.crew ∩ C) rfl fun j hj => congrArg (Rings.Outputs.shift · v.chal)
      (Sums.weighted_mem h.rings.slots (h.within (mem_inter.1 hj).2) _ _ 0 J.base.values)]
    change _ = ∑ j ∈ p.signers J.crew \ C, J.noise j + scale v.chal (modq J.fixed.key.1)
    rw [← a']
    change _ + _ + 0 + _ = _
    abel

/-- Wraps and locks add up. -/
theorem sum_sent (a : Name) (v : View) (e : Twin R) :
    let m := ∑ j ∈ p.signers J.crew \ C, sent panel g C C' J j (.answer a v e) + known panel C C' J (.answer a v e)
    let m₀ := ∑ j ∈ p.signers J.crew \ C, inner panel g C C' J j (.answer a v e) + known panel C C' J (.answer a v e)
    m.1 = m₀.1 ∧ (∀ i ∈ p.signers J.crew, m.2.1 i = m₀.2.1 i +
      (∑ j ∈ p.signers J.crew \ C, g (.hash (.wrap a v e j (g (.keys a v e) j).1)) : p.Party → R.Λ .pass) i) ∧
    m.2.2 = m₀.2.2 + ∑ j ∈ p.signers J.crew \ C, (g (.hash (.lock a v e j (g (.keys a v e) j))) : Vec 5 Fq) := by
  have part {A : Type} [AddCommGroup A] (π : (Label.answer a v e).Msg → A) (add : ∀ x y, π (x + y) = π x + π y) (f : p.Party → _) (k) :
      π (∑ j ∈ p.signers J.crew \ C, f j + k) = ∑ j ∈ p.signers J.crew \ C, π (f j) + π k := by
    rw [add]; exact congrArg (· + _) (map_sum (AddMonoidHom.mk' π add) f _)
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · rw [part (·.1) fun _ _ => rfl, part (·.1) fun _ _ => rfl]; rfl
  · rw [part (·.2.1 i) fun _ _ => rfl, part (·.2.1 i) fun _ _ => rfl, add_right_comm, Finset.sum_apply, ← sum_add_distrib]
    simp only [sent, Pi.add_apply, if_pos hi]
  · rw [part (·.2.2) fun _ _ => rfl, part (·.2.2) fun _ _ => rfl, add_right_comm, ← sum_add_distrib]; rfl

/-- What a coordinator computes from the sum `m` of all answers and the deposits `d`, with calls of `Hash` alone: the first keys, then the wraps and the
second keys, then the locks. `H` holds the signers that wrap and lock. -/
def unlocked (hash : (z : Hash R) → z.Val) (H : Finset p.Party) (a : Name) (v : View) (e : Twin R) (m : (Label.answer a v e).Msg)
    (d : p.Party → Twin R) : Vec 5 Fq :=
  let ξ (j : p.Party) := m.1 j + (d j).1
  let wraps : p.Party → R.Λ .pass := ∑ j ∈ H, hash (.wrap a v e j (ξ j))
  m.2.2 - ∑ j ∈ H, hash (.lock a v e j (ξ j, m.2.1 j - wraps j + (d j).2))
/-- If `e + a` is zero in both rings, all keys open. -/
theorem unlocked_eq (h : Fits panel C C' R ε) (a : Name) (v : View) {e : Twin R} (he : e + (g (.screens v.kit)).1 = 0) :
    unlocked (fun z => g (.hash z)) (p.signers J.crew \ C) a v e
      (∑ j ∈ p.signers J.crew \ C, sent panel g C C' J j (.answer a v e) + known panel C C' J (.answer a v e))
      (kept panel g C C' J v.kit).screened = response C J.base v.chal := by
  obtain ⟨h1, h2⟩ := sum_inner (g := g) (J := J) h a v e
  obtain ⟨e1, e2, e3⟩ := sum_sent (panel := panel) (g := g) (C := C) (C' := C') (J := J) a v e
  simp only [he, mul_zero, zero_add] at h1
  generalize ∑ j ∈ p.signers J.crew \ C, sent panel g C C' J j (.answer a v e) + known panel C C' J (.answer a v e) = m at e1 e2 e3
  generalize ∑ j ∈ p.signers J.crew \ C, inner panel g C C' J j (.answer a v e) + known panel C C' J (.answer a v e) = m₀ at e1 e2 e3 h1 h2
  have k (j) (hj : j ∈ p.signers J.crew \ C) := (h1 j (mem_sdiff.1 hj).1).trans (if_neg (mem_sdiff.1 hj).2)
  rw [unlocked, e3, h2, e1]
  refine sub_eq_of_eq_add (congrArg _ (sum_congr rfl fun j hj => congrArg (fun x => (g (.hash (.lock a v e j x)) : Vec 5 Fq)) ?_))
  refine (k j hj).symm.trans (Prod.ext rfl ?_)
  have w : (∑ l ∈ p.signers J.crew \ C, g (.hash (.wrap a v e l (m₀.1 l + ((kept panel g C C' J v.kit).screened l).1))) : p.Party → R.Λ .pass) =
      ∑ l ∈ p.signers J.crew \ C, g (.hash (.wrap a v e l (g (.keys a v e) l).1)) :=
    sum_congr rfl fun l hl => congrArg (fun x => (g (.hash (.wrap a v e l x)) : p.Party → R.Λ .pass)) (congrArg Prod.fst (k l hl))
  change _ + _ = m.2.1 j - _ + _
  rw [w, e2 j (mem_sdiff.1 hj).1, add_sub_cancel_right]
/-- **After a true Open with a pass, the coordinator holds the response.** -/
theorem answers (h : Fits panel C C' R ε) (a : Name) {v : View} (hv : v.mask = J.base.masked v.chal) (hb : Passes J.base v.mask) :
    let e := opened panel g C C' J a v
    some (unlocked (fun z => g (.hash z)) (p.signers J.crew \ C) a v e
      (∑ j ∈ p.signers J.crew \ C, sent panel g C C' J j (.answer a v e) + known panel C C' J (.answer a v e))
      (kept panel g C C' J v.kit).screened) = J.base.verdict C v := by
  intro e
  rw [unlocked_eq h a v (by simp only [e, opens h, if_pos hb, ← hv, sub_self, map_zero, sub_add_cancel]; exact mul_zero _), Wire.Job.verdict,
    if_pos (show (J.base.cell.val - firstCell p.k v.mask) % 64 ≤ 32 from hb)]
  rfl

/-! ## Check -/
theorem scale_basis {S : Type} [CommRing S] {n : ℕ} (c : Chal) (s : Vec n S) (i) : ∑ k, (c k : S) * scale (Pi.single k 1) s i = scale c s i := by
  simp only [scale, ringMul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [← mul_assoc, ← sum_mul]
  congr 1
  split_ifs <;> simp [Pi.single_apply]
theorem tag_shift {S : Type} [CommRing S] {n : ℕ} (w : Vec n S) (c : Chal) (x s : Vec n S) :
    ∑ i, w i * x i + ∑ k, (c k : S) * (-16 * ∑ i, w i * scale (Pi.single k 1) s i) = ∑ i, w i * (x - 16 * scale c s) i := by
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, mul_sub, sum_sub_distrib, ← scale_basis c, mul_sum]
  rw [sum_comm, sub_eq_add_neg, ← sum_neg_distrib, add_right_inj]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by ring
/-- **On the true top and low part, the sum of the other signers' tags passes the test of an honest signer.** The view `v₀` is that of the last
stage, and `v` holds the last reply. -/
theorem checks (h : Fits panel C C' R ε) (a : Name) (v₀ : View) {v : View} (ht : v.top = J.fixed.arc) (hl : v.low = J.base.low v₀.chal)
    {i : p.Party} (hi : i ∈ p.signers J.crew \ C) :
    let l := Label.stage (R := R) a p.last v₀
    (∑ j ∈ p.signers J.crew \ C, l.shown j (sent panel g C C' J j l) + known panel C C' J l).2.2 i + (sent panel g C C' J i l).2.2 i =
      tagOf (tagKey C' J.named.tagKey (g .tagKeys) i) (fun e => R.upTop (R.digitsOf J.fixed.lead v.top e)) fun x => R.upLow (v.low x) := by
  intro l
  have hS : #C' < #(p.signers J.crew) := by have := h.profile.sizes.1; have := h.profile.sizes.2.2 J.crew; have := h.size; omega
  have whole : ∑ j ∈ p.signers J.crew \ C, (l.shown j (sent panel g C C' J j l)).2.2 i + (sent panel g C C' J i l).2.2 i =
      ∑ j ∈ p.signers J.crew \ C, (sent panel g C C' J j l).2.2 i := by
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ (fun j => (sent panel g C C' J j l).2.2 i) hi, add_comm, ← add_assoc,
      show (l.shown i (sent panel g C C' J i l)).2.2 i = 0 from update_self .., add_zero]
    exact congrArg _ (sum_congr rfl fun j hj => update_of_ne (ne_of_mem_erase hj).symm ..)
  let π : l.Msg →+ Tag R := .mk' (·.2.2 i) fun _ _ => rfl
  have z := congrArg π (SeedEngine.Proof.Pad.sum_signed (p.signers J.crew \ C) (g (.pads l)))
  rw [map_sum, map_zero] at z
  let K := tagKey C' J.named.tagKey (g .tagKeys) i
  let t (j : p.Party) (x : R.Λ .low) (σ : Fin 256 → R.Λ .low) (y : R.Λ .top) : Tag R :=
    let L (t : Tested) (h : R.Held t) (x : R.Λ t) := (R.pts t).weight (R.slot t h.1) (p.signers J.crew) j * R.pointOf C' j t h x
    (L .low (J.named.tag i).1 x + ∑ k, v₀.chal k * L .low (J.named.sigma i k) (σ k), L .top (J.named.tag i).2 y)
  let τ := tagOf K J.base.values.top J.base.values.point
  let σ (k : Fin 256) := -16 * (tagOf K 0 (scale (n := 6) (Pi.single k 1) J.base.values.s₂)).1
  have honest (j) : (sent panel g C C' J j l).2.2 i = t j τ.1 σ τ.2 + π (∑ x ∈ (p.signers J.crew \ C).erase j, signed j x (g (.pads l) s(j, x))) := by
    simp only [l, sent, inner, Label.gather, if_true, if_pos (mem_sdiff.1 hi).1]
    change (term panel C' J.crew J.named _ _ _ _ _ j l _).2.2 i + _ = _
    simp only [l, term]
    rfl
  have k : (known panel C C' J l).2.2 i = ∑ j ∈ p.signers J.crew ∩ C, t j τ.1 σ τ.2 := by
    refine (map_sum π _ _).trans (sum_congr rfl fun j hj => ?_)
    simp only [π, AddMonoidHom.mk'_apply, l, t, term, Sums.point_mem h.rings.slots (h.within (mem_inter.1 hj).2)]
  change π (∑ j ∈ p.signers J.crew \ C, l.shown j (sent panel g C C' J j l) + known panel C C' J l) + _ = _
  rw [map_add, map_sum, add_right_comm]
  change ∑ j ∈ _, (l.shown j (sent panel g C C' J j l)).2.2 i + _ + (known panel C C' J l).2.2 i = _
  rw [whole, k]
  simp only [honest, sum_add_distrib]
  rw [z, add_zero, add_comm, sum_inter_add_sum_sdiff]
  refine Prod.ext ?_ ?_
  · simp only [t, Prod.fst_sum, sum_add_distrib]
    rw [Sums.sum_point h.rings.slots hS, sum_comm]
    simp only [← mul_sum, Sums.sum_point h.rings.slots hS, tagOf, hl, ← Sums.values_low]
    simp only [τ, σ, tagOf, Rings.Outputs.low]
    exact tag_shift (n := 6) (R.weighLow K) v₀.chal J.base.values.point J.base.values.s₂
  · simp only [t, Prod.snd_sum]
    rw [Sums.sum_point h.rings.slots hS, ht]; rfl

end MoulinCores.Wire.First.Witness
