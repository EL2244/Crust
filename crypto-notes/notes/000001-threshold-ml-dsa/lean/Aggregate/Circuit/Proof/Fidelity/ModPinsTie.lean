import Aggregate.Circuit.Proof.Fidelity.ModJoint
import Aggregate.Circuit.Proof.Fidelity.OpenPinB
import Aggregate.Circuit.Proof.Fidelity.PinsTie
import Aggregate.Circuit.Statement.Fidelity.Instance
open Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Inner.Tables Aggregate.Iop.InnerGame Aggregate.Iop.Mod.Tables

open Finset
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Pins Aggregate.Iop.Fidelity.PinsTie
open Aggregate.Iop.Inner (np)

namespace Aggregate.Iop.Mod.Fidelity.End

open Aggregate.Iop.Fields (K E4)

theorem mem_classes {x : Row} (h : x ∈ classes) : x = ⟨All.moved c8, pins8, Tables.tabs8⟩ ∨
    x = ⟨All.moved c10, pins10, Tables.tabs10⟩ ∨ x = ⟨All.moved c12, pins12, Tables.tabs12⟩ := by
  simpa [classes] using h

def Has (x : Row) (Z : Statement) : Prop :=
  Z.pins = x.pins ∧ ∃ bm s, Z.M = { x.tabs.rm β bm s with len := itemLen pinned x.tabs.n x.tabs.nq }

theorem has_head {x : Row} (bm : List K) (s : ℕ) (cl : List K) (ρ : MessageClaim.MsgList) (R) :
    Has x ((head (cls x) bm s cl).on ρ R) := ⟨rfl, _, s, rfl⟩

theorem classes_pinned : classes.map (fun x => (x.pins, x.tabs)) = pinnedClasses := rfl

theorem mem_pinned {x : Row} (hx : x ∈ classes) : (x.pins, x.tabs) ∈ pinnedClasses :=
  classes_pinned ▸ List.mem_map_of_mem hx

def Numbers (x : Row) : Prop :=
  let c := x.c
  let T := x.tabs
  let P := x.pins
  (c.n = P.n ∧ c.queries = P.t ∧ c.capLog = P.capLog ∧ c.lw0 = (292 + np c.n) / 2 ∧
    c.lw1 = (144 + np c.n) / 2 ∧
    c.steps = List.replicate ((22 - c.capLog) / 2) 2 ++ List.replicate ((22 - c.capLog) % 2) 1) ∧
  (21 = P.gR ∧ 13 = P.gSlot ∧ 16 = P.gPhi ∧ c.gReg = P.gReg ∧ 13 = P.gRound) ∧
  (c.g1 = P.g₁.logMsg ∧ 7 = P.g₁.kappa ∧ (∀ a ∈ c.vk ++ 131075 :: c.par, a < 2 ^ 64) ∧ c.vk.length = 7) ∧
  (c.dl = doms.regLeaf P.n ∧ c.dl + 1 = doms.regNode P.n ∧
    min (Nat.log2 P.queries₀ + 1) (P.g₀.logMsg + P.g₀.rate) = 7 ∧
    min (Nat.log2 P.queries₁ + 1) (P.g₁.logMsg + P.g₁.rate) = 7) ∧
  (c.clearAt = (List.range (T.n + 1 + nItems T.n T.nq)).map T.place ∧ c.clearEnd ≤ T.nclear ∧
    ∀ a ∈ T.kw, c.clearEnd ≤ a.1) ∧
  (c.n = T.n ∧ c.hc = T.hc ∧ c.kb = T.KB ∧ c.lr = T.lr ∧ c.le = T.le ∧ c.lc = T.lc ∧ c.we = T.we ∧
    c.wk = T.wk ∧ c.ck = T.ck ∧ c.mc = T.mc ∧ c.lmc = T.lmc ∧ c.mult = T.mult ∧ c.lm = T.lm ∧
    c.mult = T.one ∧ 0 = T.wec ∧ c.wkc = T.wkc ∧ c.gR0 = T.grind) ∧
  (2 ^ (c.cut - 1) < 2 ^ (T.lr - T.lm + 1) + 8 ∧ 2 ^ (T.lr - T.lm + 1) + 8 ≤ 2 ^ c.cut ∧ 1 ≤ c.cut ∧
    2 ^ 13 < T.nclear ∧ T.nclear ≤ 2 ^ 14) ∧
  (c.kw = T.kw ∧ (∀ a ∈ c.kw, a.2.1 < 2 ^ 64 ∧ a.2.2 < 2 ^ 64) ∧ 1 ≤ T.KB) ∧
  c.hc - c.n = P.g₁.logMsg - 1 - P.n ∧ P.lr0 = 7

instance (x : Row) : Decidable (Numbers x) := by unfold Numbers; infer_instance

theorem numbers_all : ∀ x ∈ classes, Numbers x := by
  intro x h
  rcases mem_classes h with rfl | rfl | rfl <;> decide +kernel

theorem kept_all : ∀ x ∈ classes, ∀ bm s, let M := x.tabs.rm β bm s
    Pins.kept.map ((Rows.shapeOf M [] []).cols.getD · 0) = M.kept ∧
      ∀ j ∈ Pins.kept, j < (Rows.shapeOf M [] []).cols.length := by
  intro x h bm s
  have : let M := x.tabs.rm β ∅ 0
      Pins.kept.map ((Rows.shapeOf M [] []).cols.getD · 0) = M.kept ∧
        ∀ j ∈ Pins.kept, j < (Rows.shapeOf M [] []).cols.length := by
    rcases mem_classes h with rfl | rfl | rfl <;> decide +kernel
  exact this

theorem agree_all {x : Row} (hx : x ∈ classes) (S : Stack) (Z : Statement) (hS : S.lty = 4) (hH : Has x Z) :
    Joint.Agree (All.top x.c S) (cls x) Z ∧ Rows.Agree (All.top x.c S) Z.old ∧
    x.c.rows = Rows.shapeOf Z.M x.c.rows.kw0 x.c.rows.kw1 ∧
    (x.c.n = Z.M.n ∧ x.c.n = Z.pins.n ∧ Z.pins.lr0 = 7) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R), (∀ n < 2 ^ 64, X.wd n = word n) →
      Rows.Words X Z.M x.c.rows.kw0 x.c.rows.kw1 := by
  obtain ⟨P, M, ids, l, msg⟩ := Z
  obtain ⟨hP, bm, s, hM⟩ := hH
  dsimp only at hP hM
  subst hP hM
  obtain ⟨f, g, o, t, cl, m, lg, kw, pr, l0⟩ := numbers_all x hx
  have cut : ({ x.tabs.rm β bm s with len := itemLen pinned x.tabs.n x.tabs.nq } : Rm K).cut =
      x.c.cut := clog_eq lg.2.2.1 lg.1 lg.2.1
  have lcl : ({ x.tabs.rm β bm s with len := itemLen pinned x.tabs.n x.tabs.nq } : Rm K).lclear =
      14 := by
    have : Nat.clog 2 x.tabs.nclear = 14 := clog_eq (by norm_num) lg.2.2.2.1 lg.2.2.2.2
    change max 3 (Nat.clog 2 x.tabs.nclear) = 14
    rw [this]; rfl
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩ := m
  refine ⟨⟨⟨f.1, f.2.1, f.2.2.1, rfl, f.2.2.2⟩, ⟨rfl, g⟩, ⟨rfl, o.1, o.2.1, rfl, o.2.2.1, ?_⟩,
    ⟨rfl, t.1, t.2.1, by norm_num [All.top, Cls.top], ?_⟩, ⟨cl.1, cl.2.1, ?_⟩, m6, m11, m13, ?_, ?_,
    rfl, hS⟩, ⟨⟨m17, m4, rfl, pr⟩, kept_all x hx bm s⟩, ?_, ⟨m1, f.1, l0⟩,
    fun R _ _ X hw => ⟨fun b => ?_, ?_, ?_, kw.2.2, ?_⟩⟩
  · have := pad_lt x.c true
    simp only [All.top, Cls.top, o.2.2.2, Cls.par, List.length_cons, List.length_nil]; omega
  · have a := t.2.2.1
    have b := t.2.2.2
    rw [Nat.log2_eq_log_two] at a b
    simp [sizes, InnerGame.trees, trees, proofTree, Pins.c₀, Pins.c₁,
      All.top, Cls.top, a, b, f.2.2.1, Statement.old]
  · intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    exact cl.2.2 y hy
  · change x.c.lm + x.c.cut = x.tabs.lm +
      ({ x.tabs.rm β bm s with len := itemLen pinned x.tabs.n x.tabs.nq } : Rm K).cut
    rw [cut, m13]
  · change 3 + x.c.le + 2 = 3 + x.tabs.le + 2
    rw [m5]
  · simp only [Rows.shapeOf, cut, lcl]
    simp only [Cls.rows, Tabs.rm, ← m1, ← m2, ← m3, ← m4, ← m5, ← m6, ← m7, ← m8, ← m9, ← m10,
      ← m11, ← m12, ← m13, ← m14, ← m15, ← m16]
  · rw [hw _ (Nat.pow_lt_pow_right (by norm_num) b.2), word_pow b.2]; exact β_apply b
  · simp only [Cls.rows, Tabs.rm, ← kw.1, List.map_map]
    exact List.map_congr_left fun a ha => by simp [hw _ (kw.2.1 a ha).1, wordOf_word]
  · simp only [Cls.rows, Tabs.rm, ← kw.1, List.map_map]
    exact List.map_congr_left fun a ha => by simp [hw _ (kw.2.1 a ha).2, wordOf_word]
  · change 4 ≤ ({ x.tabs.rm β bm s with len := itemLen pinned x.tabs.n x.tabs.nq } : Rm K).lclear
    rw [lcl]; norm_num

theorem columns_of (T : Tabs) (bm : Finset ℕ) (s n₂ : ℕ) (L : ℕ → ℕ)
    (h : 14 * 2 ^ (T.n + 4 - T.hc) = n₂ ∧ keptCount T.le T.hc T.lr T.n T.nclear = 39) :
    ({ T.rm β bm s with len := L } : Rm K).ids₂ = range n₂ ∧
      ({ T.rm β bm s with len := L } : Rm K).ids₃ = Ico 64 103 :=
  Opening.columns_of T bm s n₂ h

theorem schedule_all {x : Row} (hx : x ∈ classes) (Z : Statement) (hH : Has x Z) (hi : Z.ids₁ = ids₁) :
    Sized x.c.sched (cls x) Z.old ∧
    ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R), (∀ n < 2 ^ 64, X.wd n = word n) →
      Fits X x.c.sched (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ := by
  obtain ⟨P, M, i, l, msg⟩ := Z
  obtain ⟨hP, bm, s, hM⟩ := hH
  dsimp only at hP hM hi
  subst hP hM hi
  rcases mem_classes hx with rfl | rfl | rfl
  · have e := columns_of Tables.tabs8 bm s 28 (itemLen pinned Tables.tabs8.n Tables.tabs8.nq)
      (by decide +kernel)
    exact ⟨sized_of ⟨rfl, rfl, rfl⟩ rfl e
      (show ∀ j < 5, (shapesOf pins8 63 28 39)[j]? = _ by decide +kernel),
      fun R _ _ X h => by
        rw [e.1, e.2]
        exact fits_of h c8 pins8 (by unfold Opening.Numbers SetFits; decide)⟩
  · have e := columns_of Tables.tabs10 bm s 56 (itemLen pinned Tables.tabs10.n Tables.tabs10.nq)
      (by decide +kernel)
    exact ⟨sized_of ⟨rfl, rfl, rfl⟩ rfl e
      (show ∀ j < 5, (shapesOf pins10 63 56 39)[j]? = _ by decide +kernel),
      fun R _ _ X h => by
        rw [e.1, e.2]
        exact fits_of h c10 pins10 (by unfold Opening.Numbers SetFits; decide)⟩
  · have e := columns_of Tables.tabs12 bm s 56 (itemLen pinned Tables.tabs12.n Tables.tabs12.nq)
      (by decide +kernel)
    exact ⟨sized_of ⟨rfl, rfl, rfl⟩ rfl e
      (show ∀ j < 5, (shapesOf pins12 63 56 39)[j]? = _ by decide +kernel),
      fun R _ _ X h => by
        rw [e.1, e.2]
        exact fits_of h c12 pins12 (by unfold Opening.Numbers SetFits; decide)⟩

theorem class_all {x : Row} (hx : x ∈ classes) (S : Stack) :
    let p := All.top x.c S
    let c := cls x
    (c.ids₁ ⊆ range (2 ^ c.pins.g₀.kappa) ∧ c.tag = p.tag ∧ c.pad = p.pad ∧ c.clear = 10272 ∧
      c.spare = p.saltWords ∧ p.vk.length = 7 ∧ p.pre = (3 + 2 ^ 17) :: par x.pins) ∧
    c.before = p.vk ++
      [p.pre.length + (1 + 7 * 2 ^ p.capLog) + 2 ^ p.n / 64 + 8 + p.pad + 10272] ++ p.pre ∧
    (c.tag < 2 ^ 16 ∧ c.tag ≠ 65534) ∧
    x.c.coms = 1 + 7 * 2 ^ x.pins.capLog ∧ x.c.descPre = x.pins.n :: 3 :: par x.pins := by
  rcases mem_classes hx with rfl | rfl | rfl <;>
    exact ⟨⟨by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, by decide, rfl, rfl⟩

theorem apart_all {x x' : Row} (hx : x ∈ classes) (hx' : x' ∈ classes) {w : List K}
    (h : (cls x).before.map word <+: w) (h' : (cls x').before.map word <+: w) : x = x' := by
  have head : ∀ y ∈ classes, (cls y).before.map word <+: w →
      w.head? = some (word (y.c.vk.headD 0)) := by
    rintro y hy ⟨t, rfl⟩
    rcases mem_classes hy with rfl | rfl | rfl <;> rfl
  have e := Option.some.inj ((head x hx h).symm.trans (head x' hx' h'))
  rcases mem_classes hx with rfl | rfl | rfl <;> rcases mem_classes hx' with rfl | rfl | rfl <;>
    first | rfl | exact absurd (word_injOn (by decide) (by decide) e) (by decide)

theorem doms_apart : doms.msgList < 2 ^ 24 ∧ ∀ a, (a = doms.leaf ∨ a = doms.node ∨
    ∃ n, a = doms.regLeaf n ∨ a = doms.regNode n) → a < 2 ^ 24 ∧ a ≠ doms.msgList := by
  refine ⟨by decide, ?_⟩
  rintro a (rfl | rfl | ⟨n, rfl | rfl⟩) <;> simp only [doms, PinsTie.doms] <;> omega

end Aggregate.Iop.Mod.Fidelity.End
