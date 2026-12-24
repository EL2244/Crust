import Gyre.Async.Witness.Model.Def
/-! # Parameters that reach more branches of the specification

This module defines the parameters `wideCtx`. They keep the field, streams, code, pads and commitment of the base
parameters `ctx`. Under `ctx` a signing session has no steps 1 to 5, each opening is the constant 0 and dealing 3 is
never called. The circuit of `wideCtx` reaches these branches.
- A bit comes from a value a of a row. A Multiply opens a^2, and the bit is (a/r + 1)/2 for a root r of a^2. Key
generation draws the openings of its new shares from one such bit.
- A signing session runs one Multiply before its attempts, on the bits of two attempts. The values its steps open
decide which attempts are live (box C) and which step 7 accepts.
- Dealing 2's rows give box M's values at DEAL 1's yield. Dealing 3 has rows exactly when DEAL 2 yields fewer (rule
X3).

As in `ctx`, each proof of box P has no mask and no challenge, so it hides nothing. Every weight is 1, so a check or
proof on the two products of a signing session tests only their sum. -/

namespace Gyre.Async

namespace Wit

/-- The item at index v is 51/r for the least root r of v in Z_101. It is 0 if v is 0 or not a square. Here 51 is the
inverse of 2. -/
def halfTable : List ℕ :=
  [0, 51, 0, 0, 76, 55, 79, 0, 0, 17, 0, 0, 0, 13, 30, 0, 38, 31, 0, 99, 23, 87, 58, 64, 11, 91, 0, 0, 0, 0, 4, 74,
   0, 54, 0, 0, 59, 89, 0, 0, 0, 0, 0, 80, 0, 52, 0, 95, 0, 65, 0, 0, 44, 0, 60, 0, 86, 0, 8, 0, 0, 0, 0, 0, 19,
   85, 0, 0, 35, 0, 68, 40, 0, 0, 0, 0, 100, 92, 67, 75, 62, 73, 20, 0, 94, 24, 0, 3, 72, 0, 0, 0, 32, 0, 0, 83,
   56, 48, 0, 0, 96]

/-- `half v` is 51/r for a root r of v, read from `halfTable`. It is 0 if v is 0 or not a square. -/
def half (v : Z) : Z := (halfTable.getD v.val 0 : ℕ)

/-- `sgn j` is 1 at a position j of even number and −1 at an odd one. -/
def sgn (j : ℕ) : Z := if j % 2 = 0 then 1 else -1

/-- `squareAt vals g` is value g of the step `pre 0` among the taken values `vals`. It is 0 if that value is absent. -/
def squareAt (vals : List (Step × List Z)) (g : ℕ) : Z := (valsAt vals (.pre 0)).getD g 0

/-- `mulWire ys k` places value k of box M's nine values under DEALs of shapes `ys` (rule X3). The nine are the zero z_1
and the masks μ_0 and μ_1 of four positions. If DEALs 1 and 2 both yield 3 or more, three rows of dealing 2 hold them.
If DEAL 1 yields less, five rows do. Otherwise dealing 2 holds six and dealing 3 the rest. -/
def mulWire (ys : List Shape) (k : ℕ) : Wire :=
  if 3 ≤ (ys.map (·.eta)).getD 0 0 ∧ 3 ≤ (ys.map (·.eta)).getD 1 0 then .a 2 (k / 3) (k % 3)
  else if (ys.map (·.eta)).getD 0 0 < 3 ∨ k < 6 then .a 2 (k / 2) (k % 2)
  else .a 3 ((k - 6) / 2) (k % 2)

/-- A small circuit. Wire `a 1 r g` is uniform value g of row r of DEAL 1 (rule X1). Key generation and signing open
squares in one Multiply step `pre 0`, and resharing has none. Key generation draws every opening from the bit of row
0, place 0. If DEAL 1 yields two values a row, signing runs four attempts in attempt sets of two. -/
def wideCirc : Circ Z Z ℕ where
  rows := fun s prev => match prev with
    | [] => if s.hd.kind = .reshare then 1 else 6
    | [y] => if 3 ≤ y.eta then 3 else 5
    | [y, y'] => if 3 ≤ y.eta ∧ y'.eta < 3 then 2 else 0
    | _ => 0
  npre := fun s _ => if s.hd.kind = .reshare then 0 else 1
  nattempts := fun s η => if s.hd.kind = .sign ∧ 2 ≤ η.eta then 4 else 0
  maxAttempts := fun _ => 4
  attemptSet := 2
  mode := fun s _ _ => if s.f = 1 then .mul else .opn
  reads := fun s η st => match s.hd.kind, st with
    | .sign, .w _ => [.pre 0]
    | .sign, .psi r => if r < 4 ∧ 2 ≤ η.eta then [.w r] else []
    | .sign, .lam r => if r < 4 ∧ 2 ≤ η.eta then [.w r, .psi r] else []
    | .keygen, .give | .keygen, .coms => [.pre 0]
    | .reshare, .pub => if s.fromBlank then [.rho] else []
    | _, _ => []
  forms := fun _ _ m vals st => match st with
    | .w r => [if r = 0 ∨ r = 3 then ⟨LinearMap.proj (Wire.a 1 (r + 2) 0) +
        half (squareAt vals (r / 3)) • LinearMap.proj (Wire.a 1 0 (r / 3)), 51⟩ else one (.a 1 (r + 2) 0)]
    | .psi r => [⟨LinearMap.proj (Wire.a 1 (r + 2) 1) +
        ((valsAt vals (.w r)).headD 0 + (m.getD 0 : ℕ)) • LinearMap.proj (Wire.key 0), 0⟩]
    | .lam r => [one (.a 1 (r + 2) 0)]
    | _ => []
  prods := fun s _ _ _ => (one (.a 1 0 0), one (.a 1 0 0), ⟨0, 0⟩) ::
    if s.hd.kind = .sign then [(one (.a 1 0 1), one (.a 1 0 1), ⟨0, 0⟩)] else []
  zero := fun _ ys _ _ _ _ => mulWire ys 0
  mu := fun _ ys _ j g => mulWire ys (2 * j - 1 + g)
  nu := fun _ _ _ _ => .a 1 1 0
  runs := fun s η vals st => match st with
    | .pre _ => decide (s.n = 4 ∧ s.f = 1 ∧ 3 ≤ s.t ∧ 2 ≤ η.eta)
    | .give => decide (s.d' ≤ η.eta ∧ (s.hd.kind = .keygen → s.f = 1 ∧ squareAt vals 0 ≠ 0))
    | _ => true
  live := fun _ _ vals r => decide (r = 0 ∨ r = 3 → squareAt vals (r / 3) ≠ 0)
  voids := fun _ _ vals r => decide (64 ≤ ((valsAt vals (.w r)).headD 0).val)
  accepts := fun _ _ vals r =>
    decide (16 ≤ ((valsAt vals (.psi r)).headD 0).val ∧ ((valsAt vals (.psi r)).headD 0).val < 85)
  result := fun _ _ _ vals r => (valsAt vals (.psi r)).head?
  attemptWires := fun _ _ r => [.a 1 (r + 2) 0, .a 1 (r + 2) 1] ++ if r = 0 ∨ r = 3 then [.a 1 0 (r / 3)] else []
  secret := fun _ _ _ k => match k with
    | 0 => one (.a 1 1 1)
    | 1 => one (.a 1 2 0)
    | _ => one (.a 1 2 1)
  coef := fun s _ k g => if s.hd.kind = .keygen then .a 1 (3 + k) (g - 1) else .a 1 0 (g - 1)
  bits := fun s _ vals _ j =>
    if s.hd.kind = .keygen then ⟨(sgn j * half (squareAt vals 0)) • LinearMap.proj (Wire.a 1 0 0), 51⟩ else ⟨0, 0⟩
  omega := circ.omega
  tee := circ.tee
  key := circ.key

/-- The ends of a dealer's proof (rule D5) on the rows of `wideCirc`. For the first DEAL of a session with chunks, every
end is the opening `opn 0`. Otherwise, end 1 is the value `a 0` if the DEAL has rows, and every other end is 0. -/
def wideDealForms (s : Sd) (prev : List Shape) (k : ℕ) : Form Z Z Val :=
  if prev = [] ∧ 0 < s.chunks then ⟨LinearMap.proj (Val.opn 0), 0⟩
  else if k = 1 ∧ 0 < wideCirc.rows s prev then ⟨LinearMap.proj (Val.a 0), 0⟩ else ⟨0, 0⟩

/-- The ends of a proof on the step `pre 0`, with S′ given by the form φ. On the one product a^2, F′ and G′ are both a. On
the two products a^2 and b^2 of a signing session, they are a + 10b and a − 10b, whose product is a^2 + b^2 in Z_101. -/
def squareForms (s : Sd) (φ : Form Z Z Wire) : ℕ → Form Z Z Wire
  | 0 => ⟨LinearMap.proj (Wire.a 1 0 0) +
      (if s.hd.kind = .sign then 10 else 0 : Z) • LinearMap.proj (Wire.a 1 0 1), 0⟩
  | 1 => ⟨LinearMap.proj (Wire.a 1 0 0) -
      (if s.hd.kind = .sign then 10 else 0 : Z) • LinearMap.proj (Wire.a 1 0 1), 0⟩
  | _ => φ

/-- The parameters `ctx` with the circuit `wideCirc`, dealer ends from `wideDealForms` and square ends from `squareForms`.
In a check (rule K6), S′ is U_j plus the sum of w_v l, less the sum of j^i ν_i, here with l = 0. In box M (rule M2),
S′ is the sum of ω_g U_g less its terms in μ, z and l. -/
def wideCtx : Ctx Z Z ℕ :=
  { ctx with
    forms := fun s _ prev _ _ _ k => wideDealForms s prev k
    chkForms := fun s _ _ _ j pf => squareForms s ⟨-((j : Z) • LinearMap.proj (Wire.a 1 1 0)), pf.ts.headD 0⟩
    mulForms := fun s ys _ _ j pf => squareForms s
      ⟨-(LinearMap.proj (mulWire ys (2 * j - 1)) : (Wire → Z) →ₗ[Z] Z) - LinearMap.proj (mulWire ys (2 * j - 1 + 1)) -
        (j : Z) • LinearMap.proj (mulWire ys 0), pf.ts.getD 0 0 + pf.ts.getD 1 0⟩
    circ := wideCirc }

theorem wideCtx_circ : wideCtx.circ = wideCirc := rfl

theorem field_char : (101 : Z) = 0 := by decide

theorem wide_mulOn {s : Sd} {ys : List Shape} {vals : List (Step × List Z)} {k : ℕ} (h : wideCtx.MulOn s ys vals k) :
    k = 0 ∧ s.hd.kind ≠ .reshare ∧ s.n = 4 ∧ s.f = 1 ∧ 3 ≤ s.t ∧ ys ≠ [] ∧ ∀ y ∈ ys, 2 ≤ y.eta := by
  obtain ⟨hk, -, hr, hne, hy⟩ := h
  by_cases hg : s.hd.kind = .reshare
  · simp [wideCtx, wideCirc, hg] at hk
  · simp only [wideCtx, wideCirc, hg, if_false] at hk hr
    simp only [decide_eq_true_eq] at hr
    obtain ⟨hn, hf, ht, -⟩ := hr
    exact ⟨by omega, hg, hn, hf, ht, hne, fun y hy' => by have := hy y hy'; omega⟩

theorem wide_readsM {s : Sd} {ys : List Shape} (h : wideCtx.readsM s ys = true) :
    (∃ y y', ys = [y, y'] ∧ ¬ (3 ≤ y.eta ∧ y'.eta < 3)) ∨ ∃ y y' y'', ys = [y, y', y''] ∧ 3 ≤ y.eta ∧ y'.eta < 3 := by
  have h := of_decide_eq_true h
  match ys, h with
  | [], h => simp only [List.length_nil] at h; split at h <;> omega
  | [_], h => simp only [List.length_singleton] at h; split at h <;> omega
  | [y, y'], h => exact .inl ⟨y, y', rfl, fun hs => by simp [wideCtx_circ, wideCirc, hs] at h⟩
  | [y, y', y''], h => exact .inr ⟨y, y', y'', rfl, by by_contra hs; simp [wideCtx_circ, wideCirc, hs] at h⟩
  | _ :: _ :: _ :: _ :: _, h => simp only [List.length_cons] at h; split at h <;> omega

theorem mulWire_in {s : Sd} {ys : List Shape} {k : ℕ} (h : wideCtx.readsM s ys = true) (hy : ∀ y ∈ ys, 2 ≤ y.eta)
    (hk : k ≤ 8) : ∃ b, 2 ≤ b ∧ wideCtx.InRows s ys b (mulWire ys k) := by
  rcases wide_readsM h with ⟨y, y', rfl, hs⟩ | ⟨y, y', y'', rfl, h1, h2⟩
  · have h2 := hy y' (by simp)
    by_cases h3 : 3 ≤ y.eta
    · refine ⟨2, le_rfl, k / 3, k % 3, y', ?_, by omega, rfl, ?_, by omega⟩
      · have : 3 ≤ y'.eta := by omega
        simp [mulWire, h3, this]
      · simp only [wideCtx_circ, wideCirc, List.take_succ_cons, List.take_zero, h3, if_true]
        omega
    · refine ⟨2, le_rfl, k / 2, k % 2, y', ?_, by omega, rfl, ?_, by omega⟩
      · have : y.eta < 3 := by omega
        simp [mulWire, h3, this]
      · simp only [wideCtx_circ, wideCirc, List.take_succ_cons, List.take_zero, h3, if_false]
        omega
  · have h3 := hy y' (by simp)
    have h4 := hy y'' (by simp)
    have h5 : ¬ 3 ≤ y'.eta := by omega
    have h6 : ¬ y.eta < 3 := by omega
    by_cases h7 : k < 6
    · refine ⟨2, le_rfl, k / 2, k % 2, y', by simp [mulWire, h5, h7], by omega, rfl, ?_, by omega⟩
      simp only [wideCtx_circ, wideCirc, List.take_succ_cons, List.take_zero, h1, if_true]
      omega
    · refine ⟨3, by omega, (k - 6) / 2, k % 2, y'', by simp [mulWire, h5, h6, h7], by omega, rfl, ?_, by omega⟩
      simp only [wideCtx_circ, wideCirc, List.take_succ_cons, List.take_zero, h1, h2, and_self, if_true]
      omega

theorem mulWire_inj {ys : List Shape} {k k' : ℕ} (h : mulWire ys k = mulWire ys k') : k = k' := by
  unfold mulWire at h
  split_ifs at h <;> simp only [Wire.a.injEq] at h <;> omega

theorem mulWire_ne {ys : List Shape} {k r g : ℕ} : mulWire ys k ≠ .a 1 r g := by
  unfold mulWire
  split_ifs <;> simp

theorem wide_f_of_mul {s : Sd} {η : Shape} {k : ℕ} (h : wideCtx.circ.mode s η k = .mul) : s.f = 1 := by
  by_contra hne
  simp [wideCtx, wideCirc, hne] at h

theorem wide_chkComplete : ∀ s η (pub : Pub ℕ Z) k j dg x, wideCtx.circ.mode s η k = .mul → η.proved = true →
    Ctx.endsMeet (wideCtx.chkEnds s η pub (.pre k) j (wideCtx.mkCheck s η pub (.pre k) j dg
      (wideCtx.chkPoint s η (.pre k) j dg (wideCtx.preVals s η pub.vals k x) x) x) x) := by
  intro s η pub k j dg x h _
  have hf := wide_f_of_mul h
  by_cases hk : s.hd.kind = .sign <;>
    simp [Ctx.endsMeet, Ctx.chkEnds, Ctx.mkCheck, Ctx.chkPoint, Ctx.preVals, weighted, onFirst, wideCtx, wideCirc, ctx,
      hf, hk, squareForms, one, Form.ev, List.range_succ]
  linear_combination (-(x (.a 1 0 1) * x (.a 1 0 1))) * field_char

theorem wide_mulComplete : ∀ s ys (pub : Pub ℕ Z) k j x salts, wideCtx.circ.mode s (.first ys) k = .mul →
    Ctx.endsMeet (wideCtx.endVals s ys pub (.pre k) j (wideCtx.mkProof s ys pub (.pre k) j
      (wideCtx.mulCols s ys (.pre k) j (wideCtx.preVals s (.first ys) pub.vals k x) x)
      (wideCtx.mulMasks s ys (.pre k) j x) x salts) x) := by
  intro s ys pub k j x salts h
  have hf := wide_f_of_mul h
  by_cases hk : s.hd.kind = .sign <;>
    simp [Ctx.endsMeet, Ctx.endVals, Ctx.mkProof, Ctx.mulCols, Ctx.mulMasks, Ctx.preVals, colsOf, weighted, onFirst,
      wideCtx, wideCirc, ctx, hf, hk, squareForms, one, Form.ev, List.range_succ]
  · linear_combination (-(x (.a 1 0 1) * x (.a 1 0 1))) * field_char
  · ring

theorem wide_attempts {s : Sd} {η : Shape} {r : ℕ} (h : r < wideCtx.circ.nattempts s η) :
    s.hd.kind = .sign ∧ 2 ≤ η.eta ∧ r < 4 := by
  simp only [wideCtx_circ, wideCirc] at h
  split at h
  · next hk => exact ⟨hk.1, hk.2, h⟩
  · omega

theorem mem_attemptWires {s : Sd} {η : Shape} {r : ℕ} {w : Wire} : w ∈ wideCtx.circ.attemptWires s η r ↔
    w = .a 1 (r + 2) 0 ∨ w = .a 1 (r + 2) 1 ∨ (r = 0 ∨ r = 3) ∧ w = .a 1 0 (r / 3) := by
  simp [wideCtx_circ, wideCirc]

theorem wide_attemptIn : ∀ s η r, r < wideCtx.circ.nattempts s η → ∀ w ∈ wideCtx.circ.attemptWires s η r,
    wideCtx.InRows s [η] 1 w := by
  intro s η r hr w hw
  obtain ⟨hk, he, h4⟩ := wide_attempts hr
  have hrows : wideCtx.circ.rows s [] = 6 := by simp [wideCtx_circ, wideCirc, hk]
  rcases mem_attemptWires.1 hw with rfl | rfl | ⟨h, rfl⟩
  · exact ⟨r + 2, 0, η, rfl, le_rfl, rfl, hrows.ge.trans_lt' (by omega), by omega⟩
  · exact ⟨r + 2, 1, η, rfl, le_rfl, rfl, hrows.ge.trans_lt' (by omega), by omega⟩
  · exact ⟨0, r / 3, η, rfl, le_rfl, rfl, hrows.ge.trans_lt' (by omega), by omega⟩

theorem wide_coefFresh : ∀ s η vals, s.hd.kind ≠ .sign → wideCtx.circ.runs s η vals .give = true →
    ∀ k < s.chunks', ∀ g ∈ List.range' 1 s.d', wideCtx.InRows s [η] 1 (wideCtx.coefWire s η k g) ∧
      ∀ k' < s.chunks', ∀ g' ∈ List.range' 1 s.d', wideCtx.coefWire s η k g = wideCtx.coefWire s η k' g' →
        k = k' ∧ g = g' := by
  intro s η vals hs hg k hk g hg'
  have hd : s.d' ≤ η.eta := by
    simp only [wideCtx, wideCirc, decide_eq_true_eq] at hg
    exact hg.1
  have hg1 := List.mem_range'_1.1 hg'
  cases hkind : s.hd.kind with
  | sign => exact absurd hkind hs
  | keygen =>
    have hk3 : k < 3 := by simpa only [Sid.chunks', hkind, if_true] using hk
    refine ⟨⟨3 + k, g - 1, η, by simp only [Ctx.coefWire, wideCtx, wideCirc, hkind, if_true], le_rfl, rfl, ?_,
      by omega⟩, ?_⟩
    · simp only [wideCtx, wideCirc, Nat.sub_self, List.take_zero, hkind, reduceCtorEq, if_false]
      omega
    · intro k' _ g' hg2 he
      have := List.mem_range'_1.1 hg2
      simp only [Ctx.coefWire, wideCtx, wideCirc, hkind, if_true, Wire.a.injEq, true_and] at he
      omega
  | reshare =>
    have hk0 : k = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk
    refine ⟨⟨0, g - 1, η, by simp only [Ctx.coefWire, wideCtx, wideCirc, hkind, reduceCtorEq, if_false], le_rfl,
      rfl, ?_, by omega⟩, ?_⟩
    · simp only [wideCtx, wideCirc, Nat.sub_self, List.take_zero, hkind, if_true]
      omega
    · intro k' hk' g' hg2 he
      have := List.mem_range'_1.1 hg2
      have hk0' : k' = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk'
      simp only [Ctx.coefWire, wideCtx, wideCirc, hkind, reduceCtorEq, if_false, Wire.a.injEq, true_and] at he
      omega

def wideRole (s : Sd) : Wire → Role
  | .a _ r g => match s.hd.kind with
    | .sign => if r = 0 then .attemptNo (3 * g) else if r = 1 then .nu 0 1 else .attemptNo (r - 2)
    | .reshare => .coef 0 (g + 1)
    | .keygen => if r = 0 then .bits else if r = 1 ∧ g = 0 then .nu 0 1 else if r < 3 then .secret else .coef (r - 3) (g + 1)
  | .key _ => .secret
  | .pk .. => .unread

theorem serves_zero {role : Wire → Role} {ρ : Role} : (⟨0, 0⟩ : Form Z Z Wire).Serves role ρ :=
  fun _ _ _ _ => rfl

theorem wide_oneUse : ∀ s η V, ∃ role, wideCtx.OneUse s η V role := by
  intro s η V
  refine ⟨wideRole s, fun hk r hr w hw => ?_, fun k hk hr => ?_, fun hs _ k hk => ⟨fun g hg => ?_, fun hg => ?_,
    fun j _ => ?_⟩, Role.onPacks_of_unread fun _ _ => rfl⟩
  · rcases mem_attemptWires.1 hw with rfl | rfl | ⟨rfl | rfl, rfl⟩ <;> simp [wideRole, hk]
  · have hh : s.hd.kind ≠ .reshare := by
      intro h
      simp only [wideCtx, wideCirc, h, if_true] at hk
      omega
    have hk0 : k = 0 := by simp only [wideCtx, wideCirc, hh, if_false] at hk; omega
    subst hk0
    have hf : s.f = 1 := by
      simp only [wideCtx, wideCirc, decide_eq_true_eq] at hr
      exact hr.2.1
    have hm : wideCtx.circ.mode s η 0 = .mul := by simp only [wideCtx, wideCirc, hf, if_true]
    rw [if_pos hm]
    refine ⟨fun i hi => ?_, fun p hp => ?_⟩
    · have hi1 : i = 1 := by rw [hf] at hi; simpa using hi
      subst hi1
      cases hkind : s.hd.kind with
      | reshare => exact absurd hkind hh
      | keygen => simp [wideCtx_circ, wideCirc, wideRole, hkind]
      | sign => simp [wideCtx_circ, wideCirc, wideRole, hkind]
    · cases hkind : s.hd.kind with
      | reshare => exact absurd hkind hh
      | keygen =>
        simp only [wideCtx_circ, wideCirc, hkind, reduceCtorEq, if_false, List.mem_singleton] at hp
        subst hp
        exact ⟨.bits, trivial, serves_one (by simp [wideRole, hkind]), serves_one (by simp [wideRole, hkind]),
          serves_zero⟩
      | sign =>
        simp only [wideCtx_circ, wideCirc, hkind, if_true, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨.attemptNo 0, trivial, serves_one (by simp [wideRole, hkind]), serves_one (by simp [wideRole, hkind]),
            serves_zero⟩
        · exact ⟨.attemptNo 3, trivial, serves_one (by simp [wideRole, hkind]), serves_one (by simp [wideRole, hkind]),
            serves_zero⟩
  · have hg1 := List.mem_range'_1.1 hg
    have e2 : g - 1 + 1 = g := by omega
    cases hkind : s.hd.kind with
    | sign => exact absurd hkind hs
    | keygen =>
      have h0 : 3 + k ≠ 0 := by omega
      have h1 : 3 + k ≠ 1 := by omega
      have h3 : ¬ 3 + k < 3 := by omega
      have e1 : 3 + k - 3 = k := by omega
      simp only [Ctx.coefWire, wideCtx_circ, wideCirc, hkind, if_true, wideRole, h0, h1, h3, false_and, if_false, e1, e2]
    | reshare =>
      have hk0 : k = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk
      simp only [Ctx.coefWire, wideCtx_circ, wideCirc, hkind, reduceCtorEq, if_false, wideRole, hk0, e2]
  · match k with
    | 0 => exact serves_one (w := .a 1 1 1) (by simp [wideRole, hg])
    | 1 => exact serves_one (w := .a 1 2 0) (by simp [wideRole, hg])
    | k + 2 => exact serves_one (w := .a 1 2 1) (by simp [wideRole, hg])
  · by_cases hg : s.hd.kind = .keygen
    · simp only [wideCtx_circ, wideCirc, hg, if_true]
      intro x y _ hw
      have e := hw (.a 1 0 0) (by simp [wideRole, hg])
      dsimp only
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.proj_apply, e]
    · simp only [wideCtx_circ, wideCirc, hg, if_false]
      exact serves_zero

theorem wide_useIn {s : Sd} {ys : List Shape} {vals : List (Step × List Z)} {u : MulUse}
    (h : wideCtx.UseIn s ys vals u) : (∃ b, Ctx.UseFrom u b ∧ wideCtx.InRows s ys b (wideCtx.useWire s ys u)) ∧
      (u = .zero 0 0 1 1 ∨ (∃ j g, 1 ≤ j ∧ g ≤ 1 ∧ u = .mu 0 j g) ∨ u = .nu 0 1) := by
  cases u with
  | zero k col g i =>
    obtain ⟨h0, hm, hc, hg1, hg2, hi1, hi2⟩ := h
    obtain ⟨rfl, -, -, hf, -, -, hy⟩ := wide_mulOn h0
    obtain rfl : col = 0 := by
      simp only [wideCtx_circ, wideCirc, hf] at hc
      split at hc <;> simp only [List.length_cons, List.length_nil] at hc <;> omega
    obtain rfl : g = 1 := by omega
    obtain rfl : i = 1 := by omega
    exact ⟨mulWire_in hm hy (Nat.zero_le 8), .inl rfl⟩
  | mu k j g =>
    obtain ⟨h0, hm, hj, hg⟩ := h
    obtain ⟨rfl, -, hn, hf, -, -, hy⟩ := wide_mulOn h0
    have := mem_members hn hj
    exact ⟨mulWire_in (k := 2 * j - 1 + g) hm hy (by omega), .inr (.inl ⟨j, g, by omega, by omega, rfl⟩)⟩
  | nu k i =>
    obtain ⟨h0, hi1, hi2⟩ := h
    obtain ⟨rfl, hh, -, hf, -, hne, hy⟩ := wide_mulOn h0
    obtain ⟨y0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have := hy y0 (by simp)
    obtain rfl : i = 1 := by omega
    exact ⟨⟨1, rfl, 1, 0, y0, rfl, le_rfl, rfl, by simp [wideCtx_circ, wideCirc, hh], by omega⟩, .inr (.inr rfl)⟩

theorem wide_mulFresh : ∀ s ys vals vals' u u', wideCtx.UseIn s ys vals u → wideCtx.UseIn s ys vals' u' →
    (∃ b, Ctx.UseFrom u b ∧ wideCtx.InRows s ys b (wideCtx.useWire s ys u)) ∧
      (wideCtx.useWire s ys u = wideCtx.useWire s ys u' → u = u') := by
  intro s ys vals vals' u u' hu hu'
  refine ⟨(wide_useIn hu).1, fun he => ?_⟩
  rcases (wide_useIn hu).2 with rfl | ⟨j, g, h1, h2, rfl⟩ | rfl <;>
    rcases (wide_useIn hu').2 with rfl | ⟨j', g', h1', h2', rfl⟩ | rfl
  · rfl
  · have := mulWire_inj (k := 0) (k' := 2 * j' - 1 + g') he
    omega
  · exact absurd he mulWire_ne
  · have := mulWire_inj (k := 2 * j - 1 + g) (k' := 0) he
    omega
  · have := mulWire_inj (k := 2 * j - 1 + g) (k' := 2 * j' - 1 + g') he
    obtain rfl : j = j' := by omega
    obtain rfl : g = g' := by omega
    rfl
  · exact absurd he mulWire_ne
  · exact absurd he.symm mulWire_ne
  · exact absurd he.symm mulWire_ne
  · rfl

theorem wide_reads_lower : ∀ s η st, ∀ r ∈ wideCtx.circ.reads s η st, r ∈ wideCtx.steps s η ∧
    r.rank (wideCtx.circ.npre s η) < st.rank (wideCtx.circ.npre s η) ∧ (r.needs = none ∨ r.needs = st.needs) := by
  intro s η st r hr
  simp only [Ctx.steps, wideCtx_circ] at hr ⊢
  cases hk : s.hd.kind with
  | keygen =>
    cases st <;> simp only [wideCirc, hk, List.not_mem_nil, List.mem_singleton] at hr <;> subst hr <;>
      simp [wideCirc, hk, Step.rank, Step.needs]
  | reshare =>
    cases st <;> simp only [wideCirc, hk, List.not_mem_nil] at hr
    split at hr
    · next hb =>
      simp only [List.mem_singleton] at hr
      subst hr
      simp [wideCirc, hk, hb, Step.rank, Step.needs]
    · simp at hr
  | sign =>
    cases st <;> simp only [wideCirc, hk, List.not_mem_nil] at hr
    · simp only [List.mem_singleton] at hr
      subst hr
      simp [wideCirc, hk, Step.rank, Step.needs]
    · split at hr
      · next h3 =>
        simp only [List.mem_singleton] at hr
        subst hr
        simp [wideCirc, hk, h3, Step.rank, Step.needs]
      · simp at hr
    · split at hr
      · next h3 =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp [wideCirc, hk, h3, Step.rank, Step.needs]
      · simp at hr

theorem wideGood : wideCtx.Good where
  binds := good.binds
  complete := by
    intro s i prev N roots x h
    by_cases hs : prev = [] ∧ 0 < s.chunks
    · simpa [wideCtx, wideDealForms, hs, Form.ev] using (h hs.1 0 hs.2).1
    · simp [wideCtx, wideDealForms, hs, Form.ev]
  forms_dealt := by
    intro s i prev N roots ms j x y h
    simp only [wideCtx, wideDealForms]
    split
    · next hs => exact h _ (by simp [Ctx.layout, hs.1, hs.2])
    · split
      · next hj => exact h _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.2 ⟨0, List.mem_range.2 hj.2, rfl⟩)))
      · rfl
  chkComplete := wide_chkComplete
  mulComplete := wide_mulComplete
  mulFresh := Ctx.mulFresh_of_wires wide_mulFresh
  attemptIn := wide_attemptIn
  coefFresh := Ctx.coefFresh_of_wires wide_coefFresh
  oneUse := wide_oneUse
  attemptFresh := by
    intro s η r r' hne w hw hw'
    rcases mem_attemptWires.1 hw with rfl | rfl | ⟨h, rfl⟩ <;> rcases mem_attemptWires.1 hw' with e | e | ⟨h', e⟩ <;>
      simp only [Wire.a.injEq] at e <;> omega
  attemptOnly := by
    intro s η m vals st r x y hst hk hw φ hφ
    have h0 : x (.a 1 (r + 2) 0) = y (.a 1 (r + 2) 0) := hw _ (mem_attemptWires.2 (.inl rfl))
    have h1 : x (.a 1 (r + 2) 1) = y (.a 1 (r + 2) 1) := hw _ (mem_attemptWires.2 (.inr (.inl rfl)))
    cases st <;> simp only [Step.attemptNo, Option.some.injEq, reduceCtorEq] at hst <;> subst hst <;>
      simp only [wideCtx_circ, wideCirc, List.mem_singleton] at hφ <;> subst hφ
    · split
      · next h => simp [h0, hw _ (mem_attemptWires.2 (.inr (.inr ⟨h, rfl⟩)))]
      · simp [one, h0]
    · simp [h1, hk 0]
    · simp [one, h0]
  reads_lower := wide_reads_lower
  psi_reads := by
    intro s η r h hr
    obtain ⟨-, he, h4⟩ := wide_attempts hr
    refine ⟨?_, ?_, ?_⟩ <;> simp only [wideCtx_circ, wideCirc, h, h4, he, and_self, if_true, List.mem_cons, true_or,
      or_true]
  attempts_max := by intro s η; simp only [wideCtx, wideCirc]; split <;> omega
  attemptSet_size := by simp [wideCtx, wideCirc]
  pub_reads := by
    intro s η h
    have hk : s.hd.kind = .reshare := by
      simp only [Sid.fromBlank, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    simp [wideCtx, wideCirc, hk, h]
  coms_reads := by intro s η; cases hk : s.hd.kind <;> simp [wideCtx, wideCirc, hk]

end Wit

end Gyre.Async
