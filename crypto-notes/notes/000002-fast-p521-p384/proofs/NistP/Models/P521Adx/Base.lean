import NistP.Models.P521Adx.BaseRules
import NistP.Models.Link.Run
import NistP.Formulas.Common.Column4Start9m2s
import NistP.Formulas.Common.Column4Prepared31m8s
import NistP.Models.Link.Kernel
/-! # P-521 on 64-bit words with two carry chains: [k]G as a list of steps on field elements -/
namespace NistP.Models.P521Adx
open NistP.Link NistP.Arith.Net

/-- A formula whose last two inputs are differences of four further arguments; its first five results are kept. -/
def withDifferences (p : Slp) (n : Nat) : Chain :=
  ⟨n + 4, [(p, (List.range n).map .var ++ [.sub (.var n) (.var (n + 1)), .sub (.var (n + 2)) (.var (n + 3))])],
    (List.range 5).map fun i => .var (n + 4 + i)⟩

/-- The last column: inputs X N F L0 L1, four points, the flag. -/
def lastChain : Chain := ⟨14, [
  (⟨1, [(.sq (.var 0))], [1]⟩, [(.var 2)]),
  (⟨2, [(.mul (.var 0) (.var 1))], [2]⟩, [(.var 14), (.var 2)]),
  (⟨3, [(.mul (.var 0) (.sub (.var 1) (.var 2)))], [3]⟩, [(.var 3), (.var 6), (.var 8)]),
  (⟨3, [(.mul (.var 0) (.add (.var 1) (.var 2)))], [3]⟩, [(.var 14), (.var 5), (.var 7)]),
  (⟨2, [(.sub (.sq (.var 0)) (.var 1))], [2]⟩, [(.var 16), (.var 17)]),
  (⟨6, [(.add (.mul (.var 0) (.sub (.mul (.const 2) (.var 1)) (.var 2))) (.mul (.var 3) (.add (.var 4) (.var 5))))], [6]⟩, [(.var 16), (.var 18), (.var 17), (.var 15), (.var 6), (.var 8)]),
  (⟨3, [(.mul (.var 0) (.sub (.var 1) (.var 2)))], [3]⟩, [(.var 4), (.var 10), (.var 12)]),
  (⟨3, [(.mul (.var 0) (.add (.var 1) (.var 2)))], [3]⟩, [(.var 14), (.var 9), (.var 11)]),
  (⟨2, [(.sub (.sq (.var 0)) (.var 1))], [2]⟩, [(.var 20), (.var 21)]),
  (⟨6, [(.add (.mul (.var 0) (.sub (.mul (.const 2) (.var 1)) (.var 2))) (.mul (.var 3) (.add (.var 4) (.var 5))))], [6]⟩, [(.var 20), (.var 22), (.var 21), (.var 15), (.var 10), (.var 12)]),
  (⟨2, [(.sub (.var 0) (.var 1))], [2]⟩, [(.var 18), (.var 0)]),
  (⟨2, [(.sub (.var 0) (.var 1))], [2]⟩, [(.var 22), (.var 0)]),
  (⟨2, [(.mul (.var 0) (.var 1))], [2]⟩, [(.var 24), (.var 25)]),
  (⟨1, [(.mul (.const 4) (.sq (.var 0)))], [1]⟩, [(.var 26)]),
  (⟨2, [(.mul (.var 0) (.var 1))], [2]⟩, [(.var 27), (.var 26)]),
  (⟨3, [(.mul (.var 0) (.sub (.var 1) (.var 2)))], [3]⟩, [(.var 25), (.var 19), (.var 1)]),
  (⟨3, [(.mul (.var 0) (.add (.var 1) (.var 2)))], [3]⟩, [(.var 27), (.var 18), (.var 0)]),
  (⟨2, [(.sub (.sq (.var 0)) (.var 1))], [2]⟩, [(.var 29), (.var 30)]),
  (⟨6, [(.add (.mul (.var 0) (.sub (.mul (.const 2) (.var 1)) (.var 2))) (.mul (.var 3) (.add (.var 4) (.var 5))))], [6]⟩, [(.var 29), (.var 31), (.var 30), (.var 28), (.var 19), (.var 1)]),
  (⟨3, [(.mul (.var 0) (.sub (.var 1) (.var 2)))], [3]⟩, [(.var 24), (.var 23), (.var 1)]),
  (⟨3, [(.mul (.var 0) (.add (.var 1) (.var 2)))], [3]⟩, [(.var 27), (.var 22), (.var 0)]),
  (⟨2, [(.sub (.sq (.var 0)) (.var 1))], [2]⟩, [(.var 33), (.var 34)]),
  (⟨6, [(.add (.mul (.var 0) (.sub (.mul (.const 2) (.var 1)) (.var 2))) (.mul (.var 3) (.add (.var 4) (.var 5))))], [6]⟩, [(.var 33), (.var 35), (.var 34), (.var 28), (.var 23), (.var 1)]),
  (⟨2, [(.mul (.const 4) (.mul (.var 0) (.var 1)))], [2]⟩, [(.var 2), (.var 26)]),
  (⟨5, [(.sub (.var 0) (.var 2)), (.sub (.var 1) (.var 3)), (.mul (.const 4) (.sq (.var 5))), (.mul (.var 7) (.var 0)), (.mul (.var 7) (.var 2)), (.sub (.sub (.sq (.var 6)) (.var 8)) (.var 9)), (.sub (.mul (.var 6) (.sub (.var 9) (.var 10))) (.mul (.sub (.var 8) (.var 9)) (.var 3))), (.mul (.var 4) (.var 5))], [10, 11, 12]⟩, [(.var 31), (.var 32), (.var 35), (.var 36), (.var 37)]),
  (⟨2, [(.mul (.sub (.const 1) (.mul (.const 2) (.var 0))) (.var 1))], [2]⟩, [(.var 13), (.var 39)])],
  [(.var 38), (.var 41), (.var 40)]⟩

def baseStages (digits : Nat) (sets : List (Nat × Nat × Nat)) (cols : Nat) : BaseStages :=
  ⟨digits, sets, cols, 0, 1, 2, 3, (withDifferences Formulas.column_4_start_9m2s.prog 4).flat,
    (withDifferences Formulas.column_4_prepared_31m8s.prog 13).flat, lastChain.flat⟩

/-- The coordinates of the four points of column `r ≥ 1`, counted from the top.  Element 0 is the scalar, 1 says whether the
result is negated, 2 to 5 are the two points of column 0. -/
def points (r : Nat) : List Lin := (List.range 8).map fun i => .var (8 * r - 2 + i)

def abscissas (r : Nat) : List Lin := (List.range 4).map fun i => .var (8 * r - 2 + 2 * i)

def five (s : Nat) : List Lin := (List.range 5).map fun i => .var (s + i)

/-- All table lookups, the first sum, the columns, the last column. -/
def baseSteps (cols : Nat) : List FStep :=
  let s := 8 * cols - 2
  [⟨0, [.var 0], 1, s - 1⟩, ⟨1, [.var 2, .var 3, .var 4, .var 5] ++ abscissas 1, s, 5⟩] ++
  (List.range (cols - 2)).map (fun r => ⟨2, five (s + 5 * r) ++ points (r + 1) ++ abscissas (r + 2), s + 5 * r + 5, 5⟩) ++
  [⟨3, five (s + 5 * (cols - 2)) ++ points (cols - 1) ++ [.var 1], s + 5 * (cols - 1), 3⟩]

def baseRes (cols : Nat) : List Lin := (List.range 3).map fun i => .var (8 * cols - 2 + 5 * (cols - 1) + i)

def largeSets : List (Nat × Nat × Nat) := [(8, 16, 384), (7, 15, 264), (7, 15, 144), (8, 16, 0)]

/-- Stored tables: the coordinates of entry `i` of a table. -/
abbrev Entries := Sched.Table → Nat → P521.F × P521.F

/-- The stored entries that the table lookups can read are the multiples of `G` that their tables name. -/
def Entries.Ok (t : Entries) (looks : List Look) : Prop :=
  ∀ l ∈ looks, ∀ i < 2 ^ l.low.length, IsAff (l.tbl.entry i • P521.G) (t l.tbl i).1 (t l.tbl i).2

/-- Coordinate `e % 2` of the point of table lookup `e / 2`, if the bits of `x` are the signs. -/
def lookOne (t : Entries) (looks : List Look) (x e : Nat) : P521.F :=
  let l := looks.getD (e / 2) default
  let q := t l.tbl (Sched.index x (l.top.eval x) l.low)
  if e % 2 = 0 then q.1 else if l.top.eval x then q.2 else -q.2

/-- Whether `K = n - k`, then the points of the table lookups. -/
def lookAll (t : Entries) (digits : Nat) (looks : List Look) (k : P521.F) : List P521.F :=
  (if (makeOdd P521.n k.val).2 then 1 else 0) ::
    (List.range (2 * looks.length)).map (lookOne t looks (signBits digits (makeOdd P521.n k.val).1))

theorem lookAll_spec {t : Entries} {digits : Nat} {looks : List Look} (ht : t.Ok looks)
    (hb : ∀ l ∈ looks, l.base = [(1, 0)]) (a : List P521.F) :
    PickComb digits looks a (lookAll t digits looks (a.getD 0 0)) := by
  have g : ∀ (f : Nat → P521.F) n i, i < n → ((List.range n).map f).getD i 0 = f i := fun f n i h => by
    simp [List.getD_eq_getElem?_getD, h]
  unfold PickComb lookAll
  generalize makeOdd P521.n (a.getD 0 0).val = K
  simp only
  generalize signBits digits K.1 = x
  refine ⟨rfl, fun e l hl => ?_⟩
  have he := (List.getElem?_eq_some_iff.1 hl).1
  have hm := List.mem_of_getElem? hl
  have e1 : 2 * e / 2 = e := by omega
  have e2 : (2 * e + 1) / 2 = e := by omega
  have e3 : (2 * e + 1) % 2 = 1 := by omega
  have e4 : looks.getD e default = l := by rw [List.getD_eq_getElem?_getD, hl]; rfl
  have h := ht l hm _ (index_lt x (l.top.eval x) l.low)
  rw [Nat.add_comm 1, show 2 + 2 * e = 2 * e + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
    g _ _ _ (by omega), g _ _ _ (by omega)]
  simp only [lookOne, e1, e2, e3, e4, Nat.mul_mod_right, Nat.one_ne_zero, ite_true, ite_false, Look.val, hb l hm,
    Sched.Lin.eval, List.getD_cons_zero, one_smul, add_zero]
  split
  · exact ⟨_, _, h, rfl, rfl⟩
  · exact ⟨_, _, h.neg, rfl, rfl⟩

/-- What the stages of the model compute. -/
def baseStage (g : BaseStages) (t : Entries) : Nat → List P521.F → List P521.F
  | 0, a => lookAll t g.digits (combLooks g.sets g.cols) (a.getD 0 0)
  | i, a => ([g.pStart, g.pStart, g.pCol, g.pLast].getD i g.pStart).eval a

def baseWidth (g : BaseStages) : Nat → Nat
  | 0 => 2 * (combLooks g.sets g.cols).length + 1
  | i => ([g.pStart, g.pStart, g.pCol, g.pLast].getD i g.pStart).outs.length

theorem baseStage_width (g : BaseStages) (t : Entries) (id : Nat) (a : List P521.F) :
    (baseStage g t id a).length = baseWidth g id := by
  unfold baseStage baseWidth
  split <;> simp [lookAll, Slp.eval]

/-- `X, Y, Z` from `k`. -/
def coreBase (digits : Nat) (sets : List (Nat × Nat × Nat)) (cols : Nat) (t : Entries) (k : P521.F) : List P521.F :=
  evalNet (baseStage (baseStages digits sets cols) t) (baseSteps cols) (baseRes cols) [k]

theorem combLooks_base (sets : List (Nat × Nat × Nat)) (cols : Nat) : ∀ l ∈ combLooks sets cols, l.base = [(1, 0)] := by
  intro l hl
  obtain ⟨j, -, h⟩ := List.mem_flatMap.1 hl
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 h
  rfl

theorem baseStage_runs {digits sets cols} {t : Entries} (ht : t.Ok (combLooks sets cols)) :
    (baseStages digits sets cols).Runs fun id a b => baseStage (baseStages digits sets cols) t id a = b where
  pick a b h := by
    have e : lookAll t digits (combLooks sets cols) (a.getD 0 0) = b := h
    rw [← e]; exact lookAll_spec ht (combLooks_base _ _) a
  start _ _ _ h := h
  col _ _ _ h := h
  last _ _ _ h := h

theorem coreBase_of {digits sets cols} (h1 : (baseStages digits sets cols).progsOk = true)
    (h2 : ∀ τ, (baseStages digits sets cols).stepsOk (baseSteps cols) (baseRes cols) τ = true)
    (h3 : netOk (baseWidth (baseStages digits sets cols)) (baseSteps cols) 1 = true) {t : Entries}
    (ht : t.Ok (combLooks sets cols)) {k : P521.F} (h0 : 0 < k.val) (hk : k.val < P521.n) :
    Rep.jac (k.val • P521.G) ((coreBase digits sets cols t k).getD 0 0) ((coreBase digits sets cols t k).getD 1 0)
      ((coreBase digits sets cols t k).getD 2 0) :=
  BaseStages.sound h1 h2 (baseStage_runs ht) (a := [k]) rfl (rel_evalNet (baseStage_width _ t) h3) h0 hk

for_replay coreBase_of

theorem base_progs : BaseStages.progsOk.replay (baseStages 526 baseSets 20) = true := by link_replay

theorem base_steps : ∀ τ, BaseStages.stepsOk (baseStages 526 baseSets 20) (baseSteps 20) (baseRes 20) τ = true := by
  unfold BaseStages.stepsOk
  link_replay

theorem large_steps : ∀ τ, BaseStages.stepsOk (baseStages 528 largeSets 16) (baseSteps 16) (baseRes 16) τ = true := by
  unfold BaseStages.stepsOk
  link_replay

/-- STATUS: P-521 on 64-bit words with two carry chains, model of `[k]G` on field elements: if the tables hold the multiples of `G` that the comb
names, then for `1 ≤ k < n` the function `coreBase` with 20 columns (the first has two points, the others four) gives Jacobian
coordinates of `k G` with `Z ≠ 0`. -/
theorem coreBase_correct {t : Entries} (ht : t.Ok (combLooks baseSets 20)) {k : P521.F} (h0 : 0 < k.val)
    (hk : k.val < P521.n) : Rep.jac (k.val • P521.G) ((coreBase 526 baseSets 20 t k).getD 0 0)
      ((coreBase 526 baseSets 20 t k).getD 1 0) ((coreBase 526 baseSets 20 t k).getD 2 0) :=
  coreBase_of.replay base_progs base_steps (by decide +kernel) ht h0 hk

/-- STATUS: P-521 on 64-bit words with two carry chains: the same with the large tables and 16 columns. -/
theorem coreBaseLarge_correct {t : Entries} (ht : t.Ok (combLooks largeSets 16)) {k : P521.F} (h0 : 0 < k.val)
    (hk : k.val < P521.n) : Rep.jac (k.val • P521.G) ((coreBase 528 largeSets 16 t k).getD 0 0)
      ((coreBase 528 largeSets 16 t k).getD 1 0) ((coreBase 528 largeSets 16 t k).getD 2 0) :=
  coreBase_of.replay (digits := 528) (sets := largeSets) (cols := 16) base_progs large_steps (by decide +kernel) ht h0 hk

end NistP.Models.P521Adx
