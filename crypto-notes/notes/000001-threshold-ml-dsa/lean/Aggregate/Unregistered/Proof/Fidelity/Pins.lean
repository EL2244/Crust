import Aggregate.Circuit.Proof.Fidelity.OpenPinB
import Aggregate.Circuit.Proof.Fidelity.PinsTie
import Aggregate.Unregistered.Statement.Fidelity.Pins
open Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.InnerGame

open Finset

namespace Aggregate.Iop.Fidelity.PinsTie.Any

open Aggregate.Iop.Fidelity.Pins.Any
open Aggregate.Iop.Inner (np)
open Aggregate.Iop.Inner.Any (Rm pinnedClasses cols₁ any6 any8 any10 nItems)
open Aggregate.Iop.Inner.Any.Pin (Tabs tabs6 tabs8 tabs10)
open Aggregate.Iop.Fields (K E4)

theorem mem_classes {x : Row} (h : x ∈ classes) :
    x = ⟨c6, any6, tabs6⟩ ∨ x = ⟨c8, any8, tabs8⟩ ∨ x = ⟨c10, any10, tabs10⟩ := by
  simpa [classes] using h

theorem has_all : HasStmt :=
  ⟨rfl, fun _ _ => ⟨fun _ l => ⟨rfl, l.s, rfl⟩, fun _ s _ _ _ _ => ⟨rfl, s, rfl⟩⟩⟩

def Numbers (x : Row) : Prop :=
  let c := x.c
  let T := x.tabs
  let P := x.pins
  (c.n = P.n ∧ c.queries = P.t ∧ c.capLog = P.capLog ∧ c.lw0 = (132 + np c.n) / 2 ∧
    c.lw1 = (128 + np c.n) / 2 ∧
    c.steps = List.replicate ((22 - c.capLog) / 2) 2 ++ List.replicate ((22 - c.capLog) % 2) 1) ∧
  (17 = P.gW ∧ 21 = P.gR ∧ 13 = P.gSlot ∧ 16 = P.gPhi ∧ c.gReg = P.gReg ∧ 13 = P.gRound) ∧
  (c.g1 = P.g₁.logMsg ∧ 7 = P.g₁.kappa ∧ (∀ a ∈ c.vk ++ 393219 :: c.par, a < 2 ^ 64) ∧ c.vk.length = 7 ∧ c.pad = 7) ∧
  (c.dl = regLeaf P.n ∧ c.dl + 1 = regNode P.n ∧
    min (Nat.log2 P.queries₀ + 1) (P.g₀.logMsg + P.g₀.rate) = 7 ∧
    min (Nat.log2 P.queries₁ + 1) (P.g₁.logMsg + P.g₁.rate) = 7) ∧
  (c.clearAt = (List.range (T.n + 1 + Any.nItems T.n T.nq)).map T.place ∧ c.clearEnd ≤ T.nclear ∧
    ∀ a ∈ T.kw, c.clearEnd ≤ a.1) ∧
  (c.n = T.n ∧ c.hc = T.hc ∧ c.kb = T.KB ∧ c.lr = T.lr ∧ c.le = T.le ∧ c.lc = T.lc ∧ c.we = T.we ∧
    c.wk = T.wk ∧ c.ck = T.ck ∧ c.mc = T.mc ∧ c.lmc = T.lmc ∧ c.mult = T.mult ∧ c.lm = T.lm ∧
    c.mult = T.one ∧ c.wec = T.wec ∧ c.wkc = T.wkc ∧ c.gR0 = T.grind ∧ c.wa = T.wa ∧ c.wac = T.wac) ∧
  (2 ^ (c.cut - 1) < 2 ^ (T.lr - T.lm + 1) + 8 ∧ 2 ^ (T.lr - T.lm + 1) + 8 ≤ 2 ^ c.cut ∧ 1 ≤ c.cut ∧
    2 ^ (c.lclear - 1) < T.nclear ∧ T.nclear ≤ 2 ^ c.lclear ∧ 4 ≤ c.lclear) ∧
  (c.kw = T.kw ∧ (∀ a ∈ c.kw, a.2.1 < 2 ^ 64 ∧ a.2.2 < 2 ^ 64) ∧ 1 ≤ T.KB) ∧
  c.hc - c.n = P.g₁.logMsg - 1 - P.n ∧ P.lr0 = 10

instance (x : Row) : Decidable (Numbers x) := by unfold Numbers; infer_instance

theorem numbers : ∀ x ∈ classes, Numbers x := by
  intro x h
  rcases mem_classes h with rfl | rfl | rfl <;> decide +kernel

theorem kept_all : ∀ x ∈ classes, ∀ s, let M := x.tabs.rm β s
    (x.c.kept.map ((Rows.Any.shapeOf M [] []).cols.getD · 0) = M.kept ∧
      ∀ j ∈ x.c.kept, j < (Rows.Any.shapeOf M [] []).cols.length) ∧
    M.ids₂ = range x.c.c2 ∧ M.ids₃ = Ico 64 (64 + x.c.kept.length) := by
  intro x h s
  have : let M := x.tabs.rm β 0
      (x.c.kept.map ((Rows.Any.shapeOf M [] []).cols.getD · 0) = M.kept ∧
        ∀ j ∈ x.c.kept, j < (Rows.Any.shapeOf M [] []).cols.length) ∧
      (216 + 2 ^ (M.hc - M.n) - 1) / 2 ^ (M.hc - M.n) = x.c.c2 := by
    rcases mem_classes h with rfl | rfl | rfl <;> decide +kernel
  refine ⟨this.1, this.2 ▸ rfl, ?_⟩
  have e : (x.tabs.rm β s).kept.length = x.c.kept.length := by
    rw [← List.length_map (as := x.c.kept), this.1.1]; rfl
  rw [Any.Rm.ids₃, e]; rfl

theorem agree_all : AgreeStmt := by
  rintro x hx S ⟨P, M, ids, l⟩ hS ⟨hP, s, hM⟩
  dsimp only at hP hM
  subst hP hM
  obtain ⟨f, g, o, t, cl, m, lg, kw, pr, l0⟩ := numbers x hx
  have cut : (x.tabs.rm β s).cut = x.c.cut := clog_eq lg.2.2.1 lg.1 lg.2.1
  have lcl : (x.tabs.rm β s).lclear = x.c.lclear := by
    have : Nat.clog 2 x.tabs.nclear = x.c.lclear := clog_eq (by omega) lg.2.2.2.1 lg.2.2.2.2.1
    change max 3 (Nat.clog 2 x.tabs.nclear) = _
    rw [this]; omega
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19⟩ := m
  refine ⟨⟨⟨f.1, f.2.1, f.2.2.1, rfl, f.2.2.2⟩, g, ⟨rfl, o.1, o.2.1, rfl, o.2.2.1, ?_⟩,
    ⟨rfl, t.1, t.2.1, by norm_num [Cls.top], ?_⟩, ⟨cl.1, cl.2.1, ?_⟩, m6, m11, m13, ?_, ?_, rfl, hS⟩,
    ⟨⟨m17, m4, rfl, pr⟩, (kept_all x hx s).1⟩, ?_, ⟨m1, f.1, l0⟩,
    fun R _ _ X hw => ⟨fun b => ?_, ?_, ?_, kw.2.2, ?_⟩⟩
  · simp only [Cls.top, o.2.2.2.1, o.2.2.2.2, Pins.Cls.par, List.length_cons, List.length_nil]; omega
  · have a := t.2.2.1
    have b := t.2.2.2
    rw [Nat.log2_eq_log_two] at a b
    simp [Ran.Any.sizes, Any.trees, proofTree, Pins.c₀, Pins.c₁, Cls.top, a, b, f.2.2.1]
  · intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    exact cl.2.2 y hy
  · change x.c.lm + x.c.cut = x.tabs.lm + _
    rw [cut, m13]
  · change 3 + x.c.le + 2 = 3 + x.tabs.le + 2
    rw [m5]
  · simp only [Rows.Any.shapeOf, cut, lcl]
    simp only [Cls.rows, Tabs.rm, ← m1, ← m2, ← m3, ← m4, ← m5, ← m6, ← m7, ← m8, ← m9, ← m10, ← m11,
      ← m12, ← m13, ← m14, ← m15, ← m16, ← m18, ← m19]
  · rw [hw _ (Nat.pow_lt_pow_right (by norm_num) b.2), word_pow b.2]; exact β_apply b
  · simp only [Cls.rows, Tabs.rm, ← kw.1, List.map_map]
    exact List.map_congr_left fun a ha => by simp [hw _ (kw.2.1 a ha).1, wordOf_word]
  · simp only [Cls.rows, Tabs.rm, ← kw.1, List.map_map]
    exact List.map_congr_left fun a ha => by simp [hw _ (kw.2.1 a ha).2, wordOf_word]
  · rw [lcl]; exact lg.2.2.2.2.2

theorem sizes_tail (Z : Any.Digested) :
    (Ran.Any.sizes Z).tail = shapesOf Z.pins Z.ids₁.card Z.M.ids₂.card Z.M.ids₃.card := by
  simp only [Ran.Any.sizes, Any.trees, proofTree, shapesOf, shapeOf, capBits,
    Nat.log2_eq_log_two, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.tail_cons, List.map_map, List.cons.injEq, true_and]
  conv_rhs => rw [← List.zipIdx_map_fst 0 (Z.pins.levels.zip _), List.map_map]
  rfl

def Scheduled (x : Row) : Prop :=
  let S := x.c.sched
  Opening.Numbers S x.pins x.c.c2 ∧ x.c.kept.length ≤ 64 ∧
  ∀ j < 5, (shapesOf x.pins 119 x.c.c2 x.c.kept.length)[j]? =
    some (capBits (S.tree (j + 1)).2.1 (S.tree (j + 1)).1,
      List.replicate ((S.tree (j + 1)).1 - capBits (S.tree (j + 1)).2.1 (S.tree (j + 1)).1) 1, (S.tree (j + 1)).2.2)

theorem scheduled : ∀ x ∈ classes, Scheduled x := by
  intro x h
  rcases mem_classes h with rfl | rfl | rfl <;>
    exact ⟨by unfold Opening.Numbers SetFits; decide, by decide +kernel, by decide +kernel⟩

theorem schedule_all : ScheduleStmt := by
  rintro x hx ⟨P, M, i, l⟩ ⟨hP, s, hM⟩ hi
  dsimp only at hP hM hi
  subst hP hM hi
  obtain ⟨-, e2, e3⟩ := kept_all x hx s
  obtain ⟨⟨ok, num, lv, pw, le, sets⟩, hk, hs⟩ := scheduled x hx
  refine ⟨⟨rfl, rfl, rfl, fun i h1 h5 => ?_⟩, fun R _ _ X h => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have e := sizes_tail ⟨x.pins, x.tabs.rm β s, cols₁, l⟩
    dsimp only at e
    rw [e2, e3, card_range, Nat.card_Ico, Nat.add_sub_cancel_left, show cols₁.card = 119 by decide +kernel] at e
    rw [← List.getElem?_tail, e]
    exact hs j (by omega)
  · dsimp only
    rw [e2, e3]
    simp only [List.cons.injEq, and_true] at num
    obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, p0, p1, p2⟩ := num
    have lv' : ∀ a b, (x.pins.toOpen a b).levels.map (fun l => (l.fold, l.rate, l.queries)) =
        (x.pins.toOpen ∅ ∅).levels.map fun l => (l.fold, l.rate, l.queries) := fun _ _ => rfl
    refine ⟨ok, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, (lv' _ _).trans lv, ⟨p0, p1, p2, pw⟩,
      ⟨show 0 < 7 by omega, show 0 < 7 by omega⟩,
      ⟨cols1, List.range x.c.c2, List.range' 64 x.c.kept.length, rfl, rfl, ?_,
        ⟨List.pairwise_lt_range, List.toFinset_range _, fun y hy => ?_⟩,
        ⟨List.pairwise_lt_range', ?_, fun y hy => ?_⟩, ?_, rfl⟩,
      sets, fun y _ => basis_ok h y, unfrob_ok h⟩
    · exact (by unfold Opening.Lists; decide +kernel : Opening.Lists cols1 cols₁ 7)
    · have := List.mem_range.1 hy
      change y < 2 ^ 7
      omega
    · ext y; simp [List.mem_range'_1]
    · have := List.mem_range'_1.1 hy
      change y < 2 ^ 7
      omega
    · exact disjoint_left.2 fun y hy hy' => by
        have := mem_range.1 hy
        have := (mem_Ico.1 hy').1
        omega

theorem class_all : ClassStmt := by
  intro x h S
  rcases mem_classes h with rfl | rfl | rfl <;>
    exact ⟨⟨by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, by decide, rfl, rfl⟩

theorem apart_all : ApartStmt := by
  refine ⟨?_, fun x hx x' hx' w h h' => ?_⟩
  · rintro a (rfl | rfl | rfl | ⟨n, rfl | rfl⟩) <;> (try simp only [regLeaf, regNode]) <;> omega
  · have head : ∀ y ∈ classes, y.cls.before.map word <+: w →
        w.head? = some (word (y.c.vk.headD 0)) := by
      rintro y hy ⟨t, rfl⟩
      rcases mem_classes hy with rfl | rfl | rfl <;> rfl
    have e := Option.some.inj ((head x hx h).symm.trans (head x' hx' h'))
    rcases mem_classes hx with rfl | rfl | rfl <;> rcases mem_classes hx' with rfl | rfl | rfl <;>
      first | rfl | exact absurd (word_injOn (by decide) (by decide) e) (by decide)

end Aggregate.Iop.Fidelity.PinsTie.Any
