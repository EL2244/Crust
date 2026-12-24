import Gyre.Async.Witness.Control.SecondBase

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def callZero (Ds : List (Stmts ℕ Z)) (j : ℕ) (hs : List (List Z × ℕ)) : Z :=
  (((Ds.map fun D => (D.zipIdx.map fun z => (z.2 + 1) * z.1.1 + (z.1.2.count - 1)).sum).sum + 7 * j +
    3 * (hs.map (·.2)).sum : ℕ) : Z)

def callOne (Ds : List (Stmts ℕ Z)) (j : ℕ) (pf : Proof ℕ Z) : Z :=
  5 * callZero Ds j pf.hashes + 2 * pf.ts.getD 0 0 + 9 * pf.ts.getD 1 0 + 4

def callLast (Ds : List (Stmts ℕ Z)) (j : ℕ) (pf : Proof ℕ Z) : Z :=
  let z := 3 * callOne Ds j pf + pf.masked.getD 0 0 + 8 * pf.masked.getD 1 0 + 11
  if z = 1 then 2 else z

def maskOf (j k : ℕ) : Wire := .a 2 (3 + 2 * j + k / 2) (k % 2)

abbrev rd (w : Wire) : (Wire → Z) →ₗ[Z] Z := LinearMap.proj w

def endForms (j : ℕ) (w ω ζ : Z) (pf : Proof ℕ Z) : ℕ → Form Z Z Wire
  | 0 => ⟨(1 - ζ) • rd (maskOf j 0) + (ζ * w) • rd (.a 1 0 0), 0⟩
  | 1 => ⟨(1 - ζ) • rd (maskOf j 1) + ζ • rd (.a 1 0 1), 0⟩
  | _ => let h := 51 * ζ * (ζ - 1)
    ⟨(1 - ζ + h) • rd (maskOf j 2) + h • rd (maskOf j 3) +
        (ζ - 2 * h) • (w • rd (.a 1 1 1) - rd (.a 2 j 0) - ω • rd (.a 2 j 1) - (ω * w * j) • rd (.a 2 0 0)),
      (1 - ζ + h) * pf.masked.getD 0 0 + h * pf.masked.getD 1 0 +
        (ζ - 2 * h) * (pf.ts.getD 0 0 + ω * pf.ts.getD 1 0)⟩

def ctxP : Ctx Z Z ℕ :=
  { ctx with
    weight := fun _ Ds _ j hs _ => callZero Ds j hs
    mulMasked := fun _ _ pub _ j hs _ x => [x (maskOf j 0) * x (maskOf j 1) - x (maskOf j 2),
      (2 * callZero pub.deals j hs * x (.a 1 0 0) - x (maskOf j 0)) * (2 * x (.a 1 0 1) - x (maskOf j 1)) -
        x (maskOf j 3)]
    mulForms := fun _ _ pub _ j pf =>
      endForms j (callZero pub.deals j pf.hashes) (callOne pub.deals j pf) (callLast pub.deals j pf) pf
    circ := { circ with
      rows := fun s prev => match prev with
        | [_] => 13
        | prev => circ.rows s prev
      npre := fun s _ => if s.hd.kind = .keygen then 2 else 0
      mode := fun s η k => if k = 0 then circ.mode s η k else .opn
      forms := fun s η m vals st => match st with
        | .pre _ => [one (.a 1 2 1)]
        | st => circ.forms s η m vals st } }

theorem mul_zeroP {s : Sd} {η : Shape} {k : ℕ} (h : ctxP.circ.mode s η k = .mul) :
    k = 0 ∧ ctx.circ.mode s η k = .mul := by
  by_cases hk : k = 0
  · subst hk
    exact ⟨rfl, h⟩
  · simp [ctxP, hk] at h

theorem useIn_ctxP {s : Sd} {ys : List Shape} {vals : List (Step × List Z)} {u : MulUse} (h : ctxP.UseIn s ys vals u) :
    ctx.UseIn s ys vals u := by
  have on : ∀ {k}, ctxP.MulOn s ys vals k → ctx.MulOn s ys vals k := fun ⟨h1, h2, h3⟩ => by
    obtain ⟨rfl, h2⟩ := mul_zeroP h2
    refine ⟨?_, h2, h3⟩
    by_cases hg : s.hd.kind = .keygen <;> simp_all [ctxP, ctx, circ]
  have rm : ctxP.readsM s ys = true → ctx.readsM s ys = true := fun h => by
    match ys, h with
    | [], h | _ :: _ :: _, h => exact h
    | [_], h => simp [Ctx.readsM, ctxP] at h
  cases u with
  | zero k col g i => exact ⟨on h.1, rm h.2.1, h.2.2⟩
  | mu k j g => exact ⟨on h.1, rm h.2.1, h.2.2⟩
  | nu k i => exact ⟨on h.1, h.2⟩

theorem inRows_ctxP {s : Sd} {ys : List Shape} {b : ℕ} {w : Wire} (h : ctx.InRows s ys b w) : ctxP.InRows s ys b w := by
  obtain ⟨r, g, y, h1, h2, h3, h4, h5⟩ := h
  refine ⟨r, g, y, h1, h2, h3, ?_, h5⟩
  generalize ys.take (b - 1) = prev at h4
  match prev, h4 with
  | [], h4 | _ :: _ :: _, h4 => exact h4
  | [_], h4 => exact h4.trans (by decide : 5 < 13)

theorem endForms_meet (j : ℕ) (w ω ζ : Z) (hs : List (List Z × ℕ)) (x : Wire → Z) :
    let pf : Proof ℕ Z := ⟨none, hs, [x (.a 2 j 0) + w * (x (.a 1 0 0) * x (.a 1 0 1) - x (.a 1 1 1)),
      x (.a 2 j 1) + w * (j * x (.a 2 0 0))], [x (maskOf j 0) * x (maskOf j 1) - x (maskOf j 2),
      (2 * w * x (.a 1 0 0) - x (maskOf j 0)) * (2 * x (.a 1 0 1) - x (maskOf j 1)) - x (maskOf j 3)]⟩
    (endForms j w ω ζ pf 0).ev x * (endForms j w ω ζ pf 1).ev x = (endForms j w ω ζ pf 2).ev x := by
  have h : (102 : Z) = 1 := by decide
  simp [endForms, Form.ev]
  linear_combination (-(ζ * (ζ - 1)) * (w * x (.a 1 0 0) - x (maskOf j 0)) * (x (.a 1 0 1) - x (maskOf j 1))) * h

theorem goodP_mulComplete : ∀ s ys (pub : Pub ℕ Z) k j x salts, ctxP.circ.mode s (.first ys) k = .mul →
    Ctx.endsMeet (ctxP.endVals s ys pub (.pre k) j (ctxP.mkProof s ys pub (.pre k) j
      (ctxP.mulCols s ys (.pre k) j (ctxP.preVals s (.first ys) pub.vals k x) x) (ctxP.mulMasks s ys (.pre k) j x) x
      salts) x) := by
  intro s ys pub k j x salts h
  have hf := f_of_mul (mul_zeroP h).2
  have e1 : ctxP.mulCols s ys (.pre k) j (ctxP.preVals s (.first ys) pub.vals k x) x =
      [[x (.a 1 0 0) * x (.a 1 0 1) - x (.a 1 1 1), j * x (.a 2 0 0)]] := by
    rw [Ctx.preVals, if_pos h]
    simp [Ctx.mulCols, colsOf, onFirst, ctxP, circ, hf, one, Form.ev, List.range_succ]
  have e2 : ctxP.mulMasks s ys (.pre k) j x = [x (.a 2 j 0), x (.a 2 j 1)] := by
    simp [Ctx.mulMasks, ctxP, circ, hf, List.range_succ]
  rw [e1, e2]
  simp only [Ctx.mkProof, hf, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, weighted, List.getD_cons_zero, List.getD_cons_succ, List.zipIdx_cons, List.zipIdx_nil, List.sum_cons,
    List.sum_nil, add_zero]
  exact endForms_meet ..

theorem goodP_oneUse : ∀ s η V, ∃ role, ctxP.OneUse s η V role := by
  intro s η V
  refine ⟨roleOf s, fun hk r _ w hw => ?_, fun k hk hr => ?_, fun hs _ k hk => ⟨fun g hg => ?_, fun hg => ?_,
    fun _ _ _ _ _ _ => rfl⟩, Role.onPacks_of_unread fun _ _ => rfl⟩
  · change w ∈ [Wire.a 1 r 0, .a 1 r 1] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only [roleOf, hk]
  · change k < if s.hd.kind = .keygen then 2 else 0 at hk
    have hg : s.hd.kind = .keygen := by
      by_contra h
      simp [h] at hk
    have hf : s.f = 1 := (of_decide_eq_true hr).2.1
    have one' : ∀ r g, r < 3 → (one (.a 1 r g)).Serves (roleOf s) .secret := fun r g h =>
      serves_one (by simp only [roleOf, hg]; rw [if_neg (by omega), if_neg (by omega)])
    split
    · refine ⟨fun i hi => ?_, fun p hp => ?_⟩
      · next hm =>
        obtain rfl := (mul_zeroP hm).1
        obtain rfl : i = 1 := by rw [hf] at hi; simpa using hi
        show roleOf s (.a 1 3 0) = _
        simp only [roleOf, hg, if_true]
      · obtain rfl := List.mem_singleton.1 hp
        exact ⟨.secret, trivial, one' 0 0 (by omega), one' 0 1 (by omega), one' 1 1 (by omega)⟩
    · intro φ hφ
      obtain rfl := List.mem_singleton.1 hφ
      exact ⟨.secret, trivial, one' 2 1 (by omega)⟩
  · have hg1 := List.mem_range'_1.1 hg
    have e2 : g - 1 + 1 = g := by omega
    show roleOf s (ctx.coefWire s η k g) = _
    cases hkind : s.hd.kind with
    | sign => exact absurd hkind hs
    | keygen =>
      have h3 : 4 + k ≠ 3 := by omega
      simp only [Ctx.coefWire, ctx, circ, hkind, if_true, roleOf, h3, Nat.le_add_right, if_false,
        Nat.add_sub_cancel_left, e2]
    | reshare =>
      have hk0 : k = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk
      simp only [Ctx.coefWire, ctx, circ, hkind, reduceCtorEq, if_false, roleOf, hk0, e2]
  · match k with
    | 0 => exact serves_one (w := .a 1 1 1) (by simp [roleOf, hg])
    | 1 => exact serves_one (w := .a 1 1 0) (by simp [roleOf, hg])
    | k + 2 => exact serves_one (w := .a 1 2 0) (by simp [roleOf, hg])

theorem goodP_reads_lower : ∀ s η st, ∀ r ∈ ctxP.circ.reads s η st, r ∈ ctxP.steps s η ∧
    r.rank (ctxP.circ.npre s η) < st.rank (ctxP.circ.npre s η) ∧ (r.needs = none ∨ r.needs = st.needs) := by
  intro s η st r hr
  change r ∈ circ.reads s η st at hr
  have hn : ctxP.circ.npre s η = if s.hd.kind = .keygen then 2 else 0 := rfl
  have ht : ctxP.circ.nattempts s η = circ.nattempts s η := rfl
  rw [Ctx.steps, hn, ht]
  cases hk : s.hd.kind <;> cases st <;> simp_all [circ, Step.rank, Step.needs]
  all_goals
    obtain ⟨⟨h3, -⟩, rfl | rfl⟩ := hr
    · exact ⟨⟨_, h3, Or.inl rfl⟩, by dsimp only; omega, Or.inr rfl⟩
    · exact ⟨⟨_, h3, Or.inr (Or.inl rfl)⟩, by dsimp only; omega, Or.inr rfl⟩

theorem goodP : ctxP.Good where
  binds := good.binds
  complete := good.complete
  forms_dealt := fun s i prev N roots ms k x y h => good.forms_dealt s i prev N roots ms k x y fun v hv => h v (by
    match prev, hv with
    | [], hv | _ :: _ :: _, hv => exact hv
    | [_], hv =>
      simp only [Ctx.layout, ctxP, ctx, circ, List.mem_append, List.mem_map, List.mem_range] at hv ⊢
      rcases hv with (⟨r, hr, rfl⟩ | hv) | hv
      exacts [.inl (.inl ⟨r, by omega, rfl⟩), .inl (.inr hv), .inr hv])
  chkComplete := fun s η pub k j dg x h hp => by
    have e : ctxP.preVals s η pub.vals k x = ctx.preVals s η pub.vals k x := by
      rw [Ctx.preVals, Ctx.preVals, if_pos h, if_pos (mul_zeroP h).2]
      rfl
    rw [e]
    exact good.chkComplete s η pub k j dg x (mul_zeroP h).2 hp
  mulComplete := goodP_mulComplete
  mulFresh := Ctx.mulFresh_of_wires fun s ys vals vals' u u' hu hu' => by
    obtain ⟨⟨b, h1, h2⟩, h3⟩ := good_mulFresh s ys vals vals' u u' (useIn_ctxP hu) (useIn_ctxP hu')
    have e : ∀ v, ctxP.useWire s ys v = ctx.useWire s ys v := fun v => by cases v <;> rfl
    exact ⟨⟨b, h1, e u ▸ inRows_ctxP h2⟩, fun he => h3 (by rw [← e, ← e, he])⟩
  attemptIn := fun s η r hr w hw => inRows_ctxP (good.attemptIn s η r hr w hw)
  attemptFresh := good.attemptFresh
  attemptOnly := fun s η m vals st r x y hst => by
    cases st with
    | pre k => cases hst
    | _ => exact good.attemptOnly s η m vals _ r x y hst
  coefFresh := Ctx.coefFresh_of_wires fun s η vals hs hg k hk g hg' =>
    ⟨inRows_ctxP (good_coefFresh s η vals hs hg k hk g hg').1, (good_coefFresh s η vals hs hg k hk g hg').2⟩
  oneUse := goodP_oneUse
  reads_lower := goodP_reads_lower
  psi_reads := good.psi_reads
  attempts_max := good.attempts_max
  attemptSet_size := good.attemptSet_size
  pub_reads := good.pub_reads
  coms_reads := good.coms_reads

theorem preFreeP : PreFree ctxP := preFree

def dealTwo (σ : St) : Stmts ℕ Z := stmtsAt σ late 2 [1, 2, 3] ++ [(4, fourSays σ 2)]

def dealsP (σ : St) : List (Stmts ℕ Z) := [dealAt σ 1, dealTwo σ]

def ptP (σ : St) (j : ℕ) : Wire → Z := ctxP.wires Faults.none late (onDeals (dealsP σ)) (ctxP.truePt late j)

def keyP (σ : St) : Z :=
  (ctxP.circ.secret late (ctxP.shapeOn Faults.none late (onDeals (dealsP σ))) [(.pre 0, [prodPt ctxP σ 0])] 0).ev
    (ptP σ 0)

def isKey (σ : St) (guess : Option (Z × Z)) : Bool :=
  guess.any fun g => decide (dealAt σ 1 ≠ [] ∧ g.1 = ptP σ 0 (.a 1 0 0) ∧ g.2 = ptP σ 0 (.a 1 0 1) ∧ g.1 * g.2 = keyP σ)

def endsSeen (σ : St) (a j : ℕ) : Option (List Z) :=
  σ.net.findSome? fun y => match y.x.2 with
    | .frame ⟨s, a', _, _, _, .ends st run j' xs⟩ =>
      if y.x.1 = 3 ∧ s = late ∧ a' = a ∧ st = .pre 0 ∧ run = 2 ∧ j' = j then some xs else none
    | _ => none

def proofsFrom (σ : St) (j : ℕ) : List (Proof ℕ Z) :=
  σ.net.filterMap fun y => match y.x.2 with
    | .frame ⟨s, a, _, _, _, .proof st pf⟩ => if y.x.1 = 3 ∧ s = late ∧ a = j ∧ st = .pre 0 then some pf else none
    | _ => none

structure EndsShown where
  position : ℕ
  ends : List Z
  w : Z
  ζ : Z

def shown (σ : St) (a j : ℕ) (Ds : List (Stmts ℕ Z)) (i : ℕ) (pf : Proof ℕ Z) : Option EndsShown :=
  (endsSeen σ a j).map fun e => ⟨a, e, callZero Ds i pf.hashes, callLast Ds i pf⟩

def valueFrom (own mask : Z) (k : ℕ) (κ : EndsShown → Z) (u v : EndsShown) : Z :=
  let slope := fun z : EndsShown => (z.ends.getD k 0 - (1 - z.ζ) * mask - κ z * own) * ((z.position : Z) - 4) ^ 99
  own - 4 * ((1 - v.ζ) * slope u - (1 - u.ζ) * slope v) * ((1 - v.ζ) * κ u - (1 - u.ζ) * κ v) ^ 99

def fromEnds (σ : St) (m : ℕ) (u v : Option EndsShown) : Option (Z × Z) :=
  u.bind fun u => v.map fun v =>
    (valueFrom (ptP σ 4 (.a 1 0 0)) (ptP σ 4 (maskOf m 0)) 0 (fun z => z.ζ * z.w) u v,
      valueFrom (ptP σ 4 (.a 1 0 1)) (ptP σ 4 (maskOf m 1)) 1 (·.ζ) u v)

end Fallback

end Gyre.Async
