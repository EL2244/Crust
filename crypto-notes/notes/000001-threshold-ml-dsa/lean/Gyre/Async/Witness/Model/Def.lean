import Gyre.Async.Statement.Model.Values
/-! # Small parameters that meet Good

The parameters `ctx` use the field Z_101. Party 3 is corrupt and takes no step, and every other party is honest. The
runs use committees with f = 1:

- Parties 0 to 3 with threshold T = 3, so a = 1 and d = 2.
- Parties 0 to 2 with T = N = 3, so a = 0 and d = 1, as the specification asks.
- The honest parties 0, 1, 2 and 4 with T = 3. Here four members speak in DEAL 1, and rule K6 proves no step.

The king run uses parties 0 to 3, with party 3 at position 1.

Key generation makes a blank output with one Multiply, which box K or box M runs. A resharing from that output opens ω
and t and so gives a key. A signing session has four attempts in two attempt sets. Each proof of box P tests one claim
with no mask and no challenge. It therefore hides nothing and rejects a false value.

The circuit gives a signing session no steps 1 to 5. It draws each opening as the constant 0 and gives dealing 3 no
rows. The parameters `wideCtx` reach these branches. -/

namespace Gyre.Async

namespace Wit

/-- Entry k is the inverse of k modulo 101, for k from 1 to 12. Entry 0 is a placeholder 0. -/
def invTable : List ℕ := [0, 1, 51, 34, 76, 81, 17, 29, 38, 45, 91, 46, 59]

theorem inv_spec : ∀ k : ℕ, k < 13 → 1 ≤ k → (k : ZMod 101) * ((invTable.getD k 0 : ℕ) : ZMod 101) = 1 := by
  decide +kernel

/-- The inverses of the numbers 1 to 12 in Z_101, read from `invTable`. -/
def nodes : Nodes (ZMod 101) where
  N := 12
  inv := fun k => (invTable.getD k 0 : ℕ)
  inv_spec := fun k h1 h2 => inv_spec k (Nat.lt_succ_of_le h2) h1

abbrev Z := ZMod 101

abbrev Sd := Sid ℕ Z

/-- The form that reads one wire and has constant 0. -/
def one (w : Wire) : Form Z Z Wire := ⟨LinearMap.proj w, 0⟩

/-- A number for each dealt value. Row r maps to r, share c to 20 + c, opening c to 24 + c and mask k to 28 + k. -/
def valNum : Val → ℕ
  | .a r => r
  | .share c => 20 + c
  | .opn c => 24 + c
  | .mask k => 28 + k

/-- A number for each use of a stream (rules D2 and K2). A point takes the number of its value, and part v takes 80 + v. -/
def useNum : Use → ℕ
  | .point v => valNum v
  | .part _ v => 80 + v

/-- A small circuit that hides nothing. Key generation runs one Multiply, step `pre 0`, on row 0 of dealing 1. A resharing
has one row. From a blank output it gives the key (ρ, ρ s1 + s2). A signing session has four attempts in attempt sets
of two and rejects attempt 2. Each opening has bits 0. -/
def circ : Circ Z Z ℕ where
  rows := fun s prev => match prev with
    | [] => match s.hd.kind with
      | .keygen => 7
      | .reshare => 1
      | .sign => 4
    | [_] => 5
    | _ => 0
  npre := fun s _ => if s.hd.kind = .keygen then 1 else 0
  nattempts := fun s η => if s.hd.kind = .sign ∧ 2 ≤ η.eta then 4 else 0
  maxAttempts := fun _ => 4
  attemptSet := 2
  mode := fun s _ _ => if s.f = 1 then .mul else .opn
  reads := fun s η st => match s.hd.kind, st with
    | .sign, .psi r => if r < 4 ∧ 2 ≤ η.eta then [.w r] else []
    | .sign, .lam r => if r < 4 ∧ 2 ≤ η.eta then [.w r, .psi r] else []
    | .keygen, .give | .keygen, .coms => [.pre 0]
    | .reshare, .pub => if s.fromBlank then [.rho] else []
    | _, _ => []
  forms := fun _ _ m vals st => match st with
    | .pre _ => [one (.a 1 0 0)]
    | .w r => [one (.a 1 r 0)]
    | .psi r => [⟨LinearMap.proj (Wire.a 1 r 1) +
        ((valsAt vals (.w r)).headD 0 + (m.getD 0 : ℕ)) • LinearMap.proj (Wire.key 0), 0⟩]
    | .lam r => [one (.a 1 r 0)]
    | _ => []
  prods := fun _ _ _ _ => [(one (.a 1 0 0), one (.a 1 0 1), one (.a 1 1 1))]
  zero := fun _ _ _ _ _ _ => .a 2 0 0
  mu := fun _ _ _ j g => .a 2 j g
  nu := fun _ _ _ _ => .a 1 3 0
  runs := fun s η _ st => match st with
    | .pre _ => decide (s.n = 4 ∧ s.f = 1 ∧ 3 ≤ s.t ∧ 2 ≤ η.eta)
    | .give => decide (s.d' ≤ η.eta)
    | _ => true
  live := fun _ _ _ _ => true
  voids := fun _ _ _ _ => false
  accepts := fun _ _ _ r => decide (r ≠ 2)
  result := fun _ _ _ vals r => (valsAt vals (.psi r)).head?
  attemptWires := fun _ _ r => [.a 1 r 0, .a 1 r 1]
  secret := fun _ _ vals k => match k with
    | 0 => ⟨LinearMap.proj (Wire.a 1 1 1), (valsAt vals (.pre 0)).headD 0⟩
    | 1 => one (.a 1 1 0)
    | _ => one (.a 1 2 0)
  coef := fun s _ k g => if s.hd.kind = .keygen then .a 1 (4 + k) (g - 1) else .a 1 0 (g - 1)
  bits := fun _ _ _ _ _ => ⟨0, 0⟩
  omega := [⟨LinearMap.proj 2, 0⟩]
  tee := fun rho => [⟨(rho.headD 0) • LinearMap.proj 0 + LinearMap.proj 1, 0⟩]
  key := fun rho pb => (rho.headD 0, pb.headD 0)

/-- The ends of a dealer's proof (rule D5). A first dealing with an output tests r r = r on the first opening. Any other
dealing has no proof in the specification. It tests 0 v = 0 on row 0, which holds for all values. -/
def dealForms (s : Sd) (prev : List Shape) (k : ℕ) : Form Z Z Val :=
  if prev = [] ∧ 0 < s.chunks then ⟨LinearMap.proj (Val.opn 0), 0⟩
  else if k = 1 ∧ 0 < circ.rows s prev then ⟨LinearMap.proj (Val.a 0), 0⟩ else ⟨0, 0⟩

/-- The ends of a proof on the product x y of the key generation step `pre 0`. F′ is x, G′ is y, and S′ is the form φ. -/
def prodForms (φ : Form Z Z Wire) : ℕ → Form Z Z Wire
  | 0 => one (.a 1 0 0)
  | 1 => one (.a 1 0 1)
  | _ => φ

/-- The parameters of the runs. A line holds a sequencer, a kind, a target and a tag. Every weight is 1, including those
of the columns and coefficients of rule D5. In rule K6, S′ is U_j plus the sum of w_v l, less the sum of j^i ν_i. In
rule M2, S′ is the sum of ω_g U_g less its terms in μ, z and l. -/
def ctx : Ctx Z Z ℕ where
  I := nodes
  cor := fun p => decide (p = 3)
  line := fun s => ⟨⟨s.hd.sequencer, s.hd.kind, s.hd.target, s.hd.tag, 0, []⟩, s.src⟩
  dealTag := fun sts => sts.length
  nmask := fun _ _ => 0
  pad := fun p _ j r k => (((11 * p + j + r + 3 * k + 1 : ℕ) : Z), ((p + 13 * j + 2 * r + 5 * k : ℕ) : Z))
  strm := fun _ b i l k u => k * (useNum u + 2 : ℕ) + (3 * i + 5 * l + 7 * b : ℕ)
  b1 := LinearMap.id
  b2 := LinearMap.id
  masked := fun _ _ _ _ _ _ => []
  forms := fun s _ prev _ _ _ k => dealForms s prev k
  digestW := fun _ _ => 1
  chkMasked := fun _ _ _ _ _ _ _ _ => []
  chkForms := fun _ _ _ _ j pf => prodForms
    ⟨(LinearMap.proj (Wire.a 1 1 1) : (Wire → Z) →ₗ[Z] Z) - (j : Z) • LinearMap.proj (Wire.a 1 3 0), pf.ts.headD 0⟩
  weight := fun _ _ _ _ _ _ => 1
  mulMasked := fun _ _ _ _ _ _ _ _ => []
  mulForms := fun _ _ _ _ j pf => prodForms
    ⟨(LinearMap.proj (Wire.a 1 1 1) : (Wire → Z) →ₗ[Z] Z) - LinearMap.proj (Wire.a 2 j 0) -
      LinearMap.proj (Wire.a 2 j 1) - (j : Z) • LinearMap.proj (Wire.a 2 0 0), pf.ts.getD 0 0 + pf.ts.getD 1 0⟩
  circ := circ

theorem mulOn_ctx {s : Sd} {ys : List Shape} {vals : List (Step × List Z)} {k : ℕ} (h : ctx.MulOn s ys vals k) :
    k = 0 ∧ s.hd.kind = .keygen ∧ s.n = 4 ∧ s.f = 1 ∧ 3 ≤ s.t ∧ ys ≠ [] ∧ ∀ y ∈ ys, 2 ≤ y.eta := by
  obtain ⟨hk, -, hr, hne, hy⟩ := h
  by_cases hg : s.hd.kind = .keygen
  · simp only [ctx, circ, hg, if_true] at hk hr
    simp only [decide_eq_true_eq] at hr
    obtain ⟨hn, hf, ht, -⟩ := hr
    exact ⟨by omega, hg, hn, hf, ht, hne, fun y hy' => by have := hy y hy'; omega⟩
  · simp [ctx, circ, hg] at hk

theorem readsM_ctx {s : Sd} {ys : List Shape} (h : ctx.readsM s ys = true) : ys.length = 2 := by
  unfold Ctx.readsM at h
  simp only [decide_eq_true_eq] at h
  match ys, h with
  | [], h => rcases hk : s.hd.kind <;> simp [ctx, circ, hk] at h
  | [_], h => simp [ctx, circ] at h
  | [_, _], _ => rfl
  | _ :: _ :: _ :: _, h => simp [ctx, circ] at h

theorem mem_members {s : Sd} {j : ℕ} (hn : s.n = 4) (h : j ∈ s.members) : 1 ≤ j ∧ j ≤ 4 := by
  have := List.mem_range'_1.1 (List.mem_filter.1 h).1
  omega

theorem f_of_mul {s : Sd} {η : Shape} {k : ℕ} (h : ctx.circ.mode s η k = .mul) : s.f = 1 := by
  by_contra hne
  simp [ctx, circ, hne] at h

theorem good_chkComplete : ∀ s η (pub : Pub ℕ Z) k j dg x, ctx.circ.mode s η k = .mul → η.proved = true →
    Ctx.endsMeet (ctx.chkEnds s η pub (.pre k) j (ctx.mkCheck s η pub (.pre k) j dg
      (ctx.chkPoint s η (.pre k) j dg (ctx.preVals s η pub.vals k x) x) x) x) := by
  intro s η pub k j dg x h _
  have hf := f_of_mul h
  simp [Ctx.endsMeet, Ctx.chkEnds, Ctx.mkCheck, Ctx.chkPoint, Ctx.preVals, weighted, onFirst, ctx, circ, hf, prodForms,
    one, Form.ev, List.range_succ]

theorem good_mulComplete : ∀ s ys (pub : Pub ℕ Z) k j x salts, ctx.circ.mode s (.first ys) k = .mul →
    Ctx.endsMeet (ctx.endVals s ys pub (.pre k) j (ctx.mkProof s ys pub (.pre k) j
      (ctx.mulCols s ys (.pre k) j (ctx.preVals s (.first ys) pub.vals k x) x) (ctx.mulMasks s ys (.pre k) j x) x salts)
      x) := by
  intro s ys pub k j x salts h
  have hf := f_of_mul h
  simp [Ctx.endsMeet, Ctx.endVals, Ctx.mkProof, Ctx.mulCols, Ctx.mulMasks, Ctx.preVals, colsOf, weighted, onFirst, ctx,
    circ, hf, prodForms, one, Form.ev, List.range_succ]
  ring

theorem good_attemptIn : ∀ s η r, r < ctx.circ.nattempts s η → ∀ w ∈ ctx.circ.attemptWires s η r, ctx.InRows s [η] 1 w := by
  intro s η r hr w hw
  have hk : s.hd.kind = .sign ∧ 2 ≤ η.eta := by
    by_contra h
    simp only [ctx, circ, h, if_false] at hr
    omega
  have h3 : r < 4 := by simpa only [ctx, circ, hk, and_self, if_true] using hr
  have hrows : r < ctx.circ.rows s [] := by simp only [ctx, circ, hk.1]; omega
  simp only [ctx, circ, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨r, 0, η, rfl, le_rfl, rfl, hrows, by omega⟩
  · exact ⟨r, 1, η, rfl, le_rfl, rfl, hrows, by omega⟩

theorem good_coefFresh : ∀ s η vals, s.hd.kind ≠ .sign → ctx.circ.runs s η vals .give = true →
    ∀ k < s.chunks', ∀ g ∈ List.range' 1 s.d', ctx.InRows s [η] 1 (ctx.coefWire s η k g) ∧
      ∀ k' < s.chunks', ∀ g' ∈ List.range' 1 s.d', ctx.coefWire s η k g = ctx.coefWire s η k' g' → k = k' ∧ g = g' := by
  intro s η vals hs hg k hk g hg'
  have hd : s.d' ≤ η.eta := by simpa only [ctx, circ, decide_eq_true_eq] using hg
  have hg1 := List.mem_range'_1.1 hg'
  cases hkind : s.hd.kind with
  | sign => exact absurd hkind hs
  | keygen =>
    have hk3 : k < 3 := by simpa only [Sid.chunks', hkind, if_true] using hk
    refine ⟨⟨4 + k, g - 1, η, by simp only [Ctx.coefWire, ctx, circ, hkind, if_true], le_rfl, rfl, ?_, by omega⟩, ?_⟩
    · simp only [ctx, circ, Nat.sub_self, List.take_zero, hkind]
      omega
    · intro k' _ g' hg2 he
      have := List.mem_range'_1.1 hg2
      simp only [Ctx.coefWire, ctx, circ, hkind, if_true, Wire.a.injEq, true_and] at he
      omega
  | reshare =>
    have hk0 : k = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk
    refine ⟨⟨0, g - 1, η, by simp only [Ctx.coefWire, ctx, circ, hkind, reduceCtorEq, if_false], le_rfl, rfl, ?_,
      by omega⟩, ?_⟩
    · simp only [ctx, circ, Nat.sub_self, List.take_zero, hkind]
      omega
    · intro k' hk' g' hg2 he
      have := List.mem_range'_1.1 hg2
      have hk0' : k' = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk'
      simp only [Ctx.coefWire, ctx, circ, hkind, reduceCtorEq, if_false, Wire.a.injEq, true_and] at he
      omega

def roleOf (s : Sd) : Wire → Role
  | .a _ r g => match s.hd.kind with
    | .sign => .attemptNo r
    | .reshare => .coef 0 (g + 1)
    | .keygen => if r = 3 then .nu 0 1 else if 4 ≤ r then .coef (r - 4) (g + 1) else .secret
  | .key _ => .secret
  | .pk .. => .unread

theorem serves_one {role : Wire → Role} {w : Wire} {ρ : Role} (h : role w = ρ) : (one w).Serves role ρ :=
  fun _ _ _ hw => hw w h

theorem good_oneUse : ∀ s η V, ∃ role, ctx.OneUse s η V role := by
  intro s η V
  refine ⟨roleOf s, fun hk r _ w hw => ?_, fun k hk hr => ?_, fun hs _ k hk => ⟨fun g hg => ?_, fun hg => ?_,
    fun _ _ _ _ _ _ => rfl⟩, Role.onPacks_of_unread fun _ _ => rfl⟩
  · simp only [ctx, circ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only [roleOf, hk]
  · have hg : s.hd.kind = .keygen := by
      by_contra h
      simp only [ctx, circ, h, if_false] at hk
      omega
    have hk0 : k = 0 := by simp only [ctx, circ, hg, if_true] at hk; omega
    have hf : s.f = 1 := by
      simp only [ctx, circ, decide_eq_true_eq] at hr
      exact hr.2.1
    subst hk0
    have hm : ctx.circ.mode s η 0 = .mul := by simp only [ctx, circ, hf, if_true]
    rw [if_pos hm]
    refine ⟨fun i hi => ?_, fun p hp => ?_⟩
    · have hi1 : i = 1 := by rw [hf] at hi; simpa using hi
      subst hi1
      simp only [ctx, circ, roleOf, hg, if_true]
    · simp only [ctx, circ, List.mem_singleton] at hp
      subst hp
      exact ⟨.secret, trivial, serves_one (by simp [roleOf, hg]), serves_one (by simp [roleOf, hg]),
        serves_one (by simp [roleOf, hg])⟩
  · have hg1 := List.mem_range'_1.1 hg
    cases hkind : s.hd.kind with
    | sign => exact absurd hkind hs
    | keygen =>
      have h3 : 4 + k ≠ 3 := by omega
      have h4 : 4 ≤ 4 + k := by omega
      have e1 : 4 + k - 4 = k := by omega
      have e2 : g - 1 + 1 = g := by omega
      simp only [Ctx.coefWire, ctx, circ, hkind, if_true, roleOf, h3, h4, if_false, e1, e2]
    | reshare =>
      have hk0 : k = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk
      have e2 : g - 1 + 1 = g := by omega
      simp only [Ctx.coefWire, ctx, circ, hkind, reduceCtorEq, if_false, roleOf, hk0, e2]
  · match k with
    | 0 => exact serves_one (w := .a 1 1 1) (by simp [roleOf, hg])
    | 1 => exact serves_one (w := .a 1 1 0) (by simp [roleOf, hg])
    | k + 2 => exact serves_one (w := .a 1 2 0) (by simp [roleOf, hg])

theorem good_mulFresh : ∀ s ys vals vals' u u', ctx.UseIn s ys vals u → ctx.UseIn s ys vals' u' →
    (∃ b, Ctx.UseFrom u b ∧ ctx.InRows s ys b (ctx.useWire s ys u)) ∧
      (ctx.useWire s ys u = ctx.useWire s ys u' → u = u') := by
  intro s ys vals vals' u u' hu hu'
  have hw : ∀ {v} (h : ctx.UseIn s ys v u), (∃ b, Ctx.UseFrom u b ∧ ctx.InRows s ys b (ctx.useWire s ys u)) := by
    intro v h
    cases u with
    | zero k col g i =>
      obtain ⟨h0, hm, -⟩ := h
      obtain ⟨-, hg, hn, hf, ht, hne, hy⟩ := mulOn_ctx h0
      have hl := readsM_ctx hm
      obtain ⟨y0, y1, rfl⟩ : ∃ y0 y1, ys = [y0, y1] := by
        match ys, hl with
        | [y0, y1], _ => exact ⟨y0, y1, rfl⟩
      refine ⟨2, by simp [Ctx.UseFrom], 0, 0, y1, rfl, by omega, rfl, by simp [ctx, circ], ?_⟩
      have := hy y1 (by simp)
      omega
    | mu k j g =>
      obtain ⟨h0, hm, hj, hg1⟩ := h
      obtain ⟨-, hg, hn, hf, ht, hne, hy⟩ := mulOn_ctx h0
      have hl := readsM_ctx hm
      have := mem_members hn hj
      obtain ⟨y0, y1, rfl⟩ : ∃ y0 y1, ys = [y0, y1] := by
        match ys, hl with
        | [y0, y1], _ => exact ⟨y0, y1, rfl⟩
      refine ⟨2, by simp [Ctx.UseFrom], j, g, y1, rfl, by omega, rfl, ?_, ?_⟩
      · simp only [ctx, circ, List.take_succ_cons, List.take_zero]
        omega
      · have := hy y1 (by simp)
        omega
    | nu k i =>
      obtain ⟨h0, hi1, hi2⟩ := h
      obtain ⟨-, hg, hn, hf, ht, hne, hy⟩ := mulOn_ctx h0
      obtain ⟨y0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      refine ⟨1, rfl, 3, 0, y0, rfl, le_rfl, rfl, ?_, ?_⟩
      · simp [ctx, circ, hg]
      · have := hy y0 (by simp)
        omega
  refine ⟨hw hu, fun he => ?_⟩
  cases u with
  | zero k col g i =>
    obtain ⟨h0, -, hc, hg1, hg2, hi1, hi2⟩ := hu
    obtain ⟨rfl, -, hn, hf, -⟩ := mulOn_ctx h0
    have hc' : col = 0 := by simp only [ctx, circ, List.length_singleton, hf] at hc; omega
    cases u' with
    | zero k' col' g' i' =>
      obtain ⟨h0', -, hc2, hg1', hg2', hi1', hi2'⟩ := hu'
      obtain ⟨rfl, -, -, -, -⟩ := mulOn_ctx h0'
      have hc'' : col' = 0 := by simp only [ctx, circ, List.length_singleton, hf] at hc2; omega
      obtain rfl : g = 1 := by omega
      obtain rfl : g' = 1 := by omega
      obtain rfl : i = 1 := by omega
      obtain rfl : i' = 1 := by omega
      subst hc' hc''
      rfl
    | mu k' j' g' =>
      have := mem_members hn hu'.2.2.1
      simp only [Ctx.useWire, ctx, circ, Wire.a.injEq] at he
      omega
    | nu k' i' => simp [Ctx.useWire, ctx, circ] at he
  | mu k j g =>
    obtain ⟨h0, -, hj, -⟩ := hu
    obtain ⟨rfl, -, hn, -⟩ := mulOn_ctx h0
    cases u' with
    | zero k' col' g' i' =>
      have := mem_members hn hj
      simp only [Ctx.useWire, ctx, circ, Wire.a.injEq] at he
      omega
    | mu k' j' g' =>
      obtain ⟨rfl, -⟩ := mulOn_ctx hu'.1
      simp only [Ctx.useWire, ctx, circ, Wire.a.injEq, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rfl
    | nu k' i' => simp [Ctx.useWire, ctx, circ] at he
  | nu k i =>
    obtain ⟨h0, hi1, hi2⟩ := hu
    obtain ⟨rfl, -, -, hf, -⟩ := mulOn_ctx h0
    cases u' with
    | zero k' col' g' i' => simp [Ctx.useWire, ctx, circ] at he
    | mu k' j' g' => simp [Ctx.useWire, ctx, circ] at he
    | nu k' i' =>
      obtain ⟨h0', hi1', hi2'⟩ := hu'
      obtain ⟨rfl, -, -, -, -⟩ := mulOn_ctx h0'
      have e1 : i = i' := by omega
      subst e1
      rfl

theorem good_reads_lower : ∀ s η st, ∀ r ∈ ctx.circ.reads s η st, r ∈ ctx.steps s η ∧
    r.rank (ctx.circ.npre s η) < st.rank (ctx.circ.npre s η) ∧ (r.needs = none ∨ r.needs = st.needs) := by
  intro s η st r hr
  cases hk : s.hd.kind <;> cases st <;> simp_all [ctx, circ, Ctx.steps, Step.rank, Step.needs]
  all_goals
    obtain ⟨⟨h3, -⟩, rfl | rfl⟩ := hr
    · exact ⟨⟨_, h3, Or.inl rfl⟩, by dsimp only; omega, Or.inr rfl⟩
    · exact ⟨⟨_, h3, Or.inr (Or.inl rfl)⟩, by dsimp only; omega, Or.inr rfl⟩

theorem good : ctx.Good where
  binds := fun _ _ _ _ h => h
  complete := by
    intro s i prev N roots x h
    by_cases hs : prev = [] ∧ 0 < s.chunks
    · simpa [ctx, dealForms, hs, Form.ev] using (h hs.1 0 hs.2).1
    · simp [ctx, dealForms, hs, Form.ev]
  forms_dealt := by
    intro s i prev N roots ms j x y h
    simp only [ctx, dealForms]
    split
    · next hs => exact h _ (by simp [Ctx.layout, hs.1, hs.2])
    · split
      · next hj => exact h _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.2 ⟨0, List.mem_range.2 hj.2, rfl⟩)))
      · rfl
  chkComplete := good_chkComplete
  mulComplete := good_mulComplete
  mulFresh := Ctx.mulFresh_of_wires good_mulFresh
  attemptIn := good_attemptIn
  coefFresh := Ctx.coefFresh_of_wires good_coefFresh
  oneUse := good_oneUse
  attemptFresh := by
    intro s η r r' hne w hw hw'
    simp only [ctx, circ, List.mem_cons, List.not_mem_nil, or_false] at hw hw'
    rcases hw with rfl | rfl <;> simp_all
  attemptOnly := by
    intro s η m vals st r x y hst hk hw φ hφ
    have h0 : x (.a 1 r 0) = y (.a 1 r 0) := hw _ (by simp [ctx, circ])
    have h1 : x (.a 1 r 1) = y (.a 1 r 1) := hw _ (by simp [ctx, circ])
    cases st <;> simp only [Step.attemptNo, Option.some.injEq, reduceCtorEq] at hst <;> subst hst <;>
      simp only [ctx, circ, List.mem_singleton] at hφ <;> subst hφ <;>
      simp [one, h0, h1, hk 0]
  reads_lower := good_reads_lower
  psi_reads := by
    intro s η r h hr
    have he : 2 ≤ η.eta := by
      by_contra he
      simp only [ctx, circ, h, he, and_false, if_false] at hr
      omega
    have : r < 4 := by simpa only [ctx, circ, h, he, and_true, if_true] using hr
    refine ⟨?_, ?_, ?_⟩ <;> simp only [ctx, circ, h, this, he, and_self, if_true, List.mem_cons, true_or,
      or_true]
  attempts_max := by intro s η; simp only [ctx, circ]; split <;> omega
  attemptSet_size := by simp [ctx, circ]
  pub_reads := by
    intro s η h
    have hk : s.hd.kind = .reshare := by
      simp only [Sid.fromBlank, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    simp [ctx, circ, hk, h]
  coms_reads := by intro s η; cases hk : s.hd.kind <;> simp [ctx, circ, hk]

end Wit

end Gyre.Async
