import NistP.GoSmall.Asm.Offset
import NistP.GoSmall.Asm.Units
import NistP.GoSmall.Check.Woven
import NistP.GoSmall.Check.VectorPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD
/-! # The checks of Check/Woven.lean give `Looks` -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Trace

set_option maxRecDepth 10000
variable {env : Env} {p : Program}

def negated (w : W) : W := .ofNat 64 ((2 ^ 32 - w.toNat % 2 ^ 32) % 2 ^ 32 + 2 ^ 32 * ((2 ^ 32 - w.toNat / 2 ^ 32) % 2 ^ 32))
/-- Half number h of a below that of b. -/
def joined (h : ℕ) (a b : W) : W := .ofNat 64 (a.toNat / 2 ^ (32 * h) % 2 ^ 32 + 2 ^ 32 * (b.toNat / 2 ^ (32 * h) % 2 ^ 32))
def signed (y d : ℕ) (w : W) : W := if y = 1 ∧ d % 2 = 1 then negated w else w

theorem wovenWord_eval {F : Calls} {g y d : ℕ} (hd : d < 8 * g) (x : List W) : (wovenWord g y d).eval F x =
    [signed y d (joined (d / 2 % 2) (x.getD (4 * (d / 2 / 4) + d / 2 % 4 / 2) 0) (x.getD (4 * (d / 2 / 4) + d / 2 % 4 / 2 + 2) 0))] := by
  have wf : wfBody (4 * g + 1) (wovenWord g y d).body := by
    unfold wovenWord; dsimp only; split <;> simp [wfBody, Stmt.atoms, Stmt.width, Atom.lt] <;> omega
  have nn : (wovenWord g y d).nIn = 4 * g + 1 := by unfold wovenWord; dsimp only; split <;> rfl
  have t := (wovenWord g y d).nodes_sat F x (nn.symm ▸ wf)
  have i := (wovenWord g y d).nodes_in F x
  rw [← i _ (by omega), ← i (_ + 2) (by omega), Fn.eval]
  generalize Fn.nodes _ _ _ = σ at t
  rw [nn] at t
  unfold wovenWord signed at *
  dsimp only at t ⊢
  split <;> rename_i c <;> simp only [c, if_true, if_false, and_self, Sat, Stmt.Sat, Stmt.width, Nat.add_assoc, Nat.reduceAdd, List.map, Isa.Atom.eval] at t ⊢
  · obtain ⟨t0, t1, t2, t3, t4, t5, t6, -⟩ := t
    rw [show joined _ _ _ = σ (4 * g + 1) by rw [t0]; simp [joined, catEval, catNat, Isa.Atom.eval, Nat.shiftRight_eq_div_pow], t6]
    simp only [catEval, catNat, Isa.Atom.eval, t5, t4, t3, t2, t1, Op.eval, negated, show (-1 : W) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes, BitVec.toNat_sub, BitVec.toNat_not,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have := (σ (4 * g + 1)).isLt
    refine congrArg (fun k => [BitVec.ofNat 64 k]) ?_
    rw [show (4294967295 : W).toNat = 4294967295 from rfl]
    omega
  · rw [t.1]; simp [joined, catEval, catNat, Isa.Atom.eval, Nat.shiftRight_eq_div_pow]

theorem wovenOk_sound {g y j h} (ok : wovenOk g y j h = true) (F : Calls) (x : List W) {d} (e : (x.getD (4 * g) 0).toNat / 2 ^ (16 * j) % 2 ^ 15 = d) (hd : d < 8 * g) :
    h.eval F x = (wovenWord g y d).eval F x := by
  simp only [wovenOk, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨h, fl, ok⟩ := ok
  rw [← flattenBytes_sound fl]
  have s := sameAt_sound (F := F) (Inlines.nil F) (allBelow_spec ok.2 d hd) x
  have fx := fixBits_val x [⟨4 * g, 16 * j, 15⟩] (idArgs h.nIn) rfl fun i l e => by
    simp only [idArgs, List.getElem?_map, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, rfl⟩ := e
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    simp [Word.Arg.val, Sym.catEval_whole, Isa.Atom.eval]
  rw [show catNat (x.getD · 0) ([(⟨4 * g, 16 * j, 15⟩ : Word.Bits)].map (·.slice)) = d by
    simpa [catNat, Word.Bits.slice, Isa.Atom.eval, Nat.shiftRight_eq_div_pow] using e] at fx
  have e2 := eval_idArgs F (wovenWord g y d) x
  rw [show (wovenWord g y d).nIn = h.nIn by rw [ok.1]; unfold wovenWord; dsimp only; split <;> rfl] at e2
  rwa [fx, eval_idArgs, e2] at s

theorem fan_node (F : Calls) (x : List W) {nIn calls outs} (h : ∀ c ∈ calls, ∀ a ∈ c.2, a < nIn) {i c} (hi : calls[i]? = some c) :
    (fan nIn calls outs).nodes F.fn x (nIn + i) = (F.fn c.1 (c.2.map (x.getD · 0))).getD 0 0 := by
  have wf : ∀ (l : List (ℕ × List ℕ)) k, nIn ≤ k → (∀ c ∈ l, ∀ a ∈ c.2, a < nIn) → wfBody k (l.map fun c => .app c.1 (c.2.map .n) 1) = true := fun l => by
    induction l with
    | nil => intros; rfl
    | cons c l ih =>
      intro k hk h
      simp only [List.map_cons, wfBody, Bool.and_eq_true, Stmt.atoms, List.all_map, List.all_eq_true, Function.comp, Atom.lt, decide_eq_true_eq]
      exact ⟨fun a m => (h c (.head _) a m).trans_le hk, ih _ (by omega) fun c m => h c (.tail _ m)⟩
  have sat := (fan nIn calls outs).nodes_sat F x (wf _ _ le_rfl h)
  have inp := (fan nIn calls outs).nodes_in F x
  generalize Fn.nodes _ _ _ = σ at sat inp
  have : ∀ (l : List (ℕ × List ℕ)) k i, Sat F σ k (l.map fun c => .app c.1 (c.2.map .n) 1) → l[i]? = some c → σ (k + i) = (F.fn c.1 ((c.2.map Atom.n).map (·.eval σ))).getD 0 0 := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      rintro k (_ | i) s e
      · cases e; exact s.1 0 one_pos
      · rw [show k + (i + 1) = k + 1 + i by omega]; exact ih _ _ s.2 e
  rw [this _ nIn _ sat hi, List.map_map]
  exact congrArg (fun l => (F.fn c.1 l).getD 0 0) (List.map_congr_left fun a m => inp a (h c (List.mem_of_getElem? hi) a m))

def lanesOf (hs : List Fn) : Calls := ⟨fun i => (hs.getD i default).eval (total default), fun _ _ => True⟩
theorem lanesOf_inlines {hs : List Fn} (na : hs.all noAsserts = true) : Inlines (lanesOf hs) (tableOf hs) := fun i g e x => by
  have : ∀ l : List (Fn × ℕ), (l.foldr (fun e t => t.set e.2 e.1) Trie.nil).get i = some g → (g, i) ∈ l := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.foldr_cons, Trie.get_set]
      split
      · rintro ⟨⟩; subst_vars; exact .head _
      · exact fun h => .tail _ (ih h)
  have m := List.mem_zipIdx_iff_getElem?.1 (this _ e)
  simp only [lanesOf, List.getD_eq_getElem?_getD, show hs[i]? = some g from m, Option.getD_some]
  exact noAsserts_eval (List.all_eq_true.1 na _ (List.mem_of_getElem? m)) _ _ x

/-- What the unit does with the words of its contract. -/
def Weaves (planes g y n : ℕ) (x r : List W) : Prop := ∀ k < planes, ∀ j < 4, (n ≤ j → r.getD (4 * k + j) 0 = x.getD (4 * k + j) 0) ∧
  (j < n → ∀ d, (x.getD (4 * planes * (g + 1)) 0).toNat / 2 ^ (16 * j) % 2 ^ 15 = d → d < 8 * g → let a := 4 * planes + 4 * (d / 2 / 4 * planes + k) + d / 2 % 4 / 2
    r.getD (4 * k + j) 0 = signed y d (joined (d / 2 % 2) (x.getD a 0) (x.getD (a + 2) 0)))

theorem woven_moved (nD e d n planes g y) : Moved nD d 1 [(2, 0)] (wovenCall nD e 0 n planes g y) (wovenCall nD e d n planes g y) := by
  have := leaf_moved nD e d ((List.range planes).map fun k => (k * 1032 + 0, 4)) [.word n, .buf [(0, 4 * planes * g)] false, .word (4 * planes * g), .unused,
    .buf [(0, 2)] false, .unused, .unused, .word y] [0] (.inl rfl)
  simp only [List.map_map, Function.comp_def, Nat.add_zero, List.map_cons, List.map_nil, Nat.zero_add] at this
  exact this

theorem wovenRun_sound (hl : Loaded env p) {e planes g y hs n S} (h : wovenRun p e planes g y hs n S = true) (na : hs.all noAsserts = true)
    (ok : ∀ j < 4, wovenOk g y j (hs.getD j default) = true) (d) : Meets env p (wovenCall p.data.length e d n planes g y) (Weaves planes g y n) := by
  simp only [wovenRun, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at h
  obtain ⟨⟨a, b⟩, f, e, s⟩ := h
  refine ⟨_, split_sound hl e (by rw [a, b]; exact woven_moved ..) (lanesOf hs), fun x k hk j hj => ?_⟩
  have out : (f.eval (lanesOf hs) x).getD (4 * k + j) 0 = (wovenAll planes g n).nodes (lanesOf hs).fn x (if j < n then 4 * planes * (g + 1) + 2 + (4 * k + j) else 4 * k + j) := by
    rw [sameFn_sound (lanesOf_inlines na) s, Fn.eval]
    generalize Fn.nodes _ _ _ = σ
    simp only [wovenAll, fan, List.map_map]
    rw [getD_range_map _ _ _ _ (by omega)]
    simp only [Function.comp, Atom.eval, show (4 * k + j) % 4 = j by omega]
  have big : 4 * planes * (g + 1) = 4 * planes + 4 * (g * planes) := by ring
  have row {i k} (hi : i < g) (hk : k < planes) : i * planes + k < g * planes := by nlinarith
  refine ⟨fun c => by rw [out, if_neg (by omega)]; exact Fn.nodes_in _ _ _ _ (by simp only [wovenAll, fan]; omega), fun c d' hd lt => ?_⟩
  rw [out, if_pos c, wovenAll, fan_node _ _ (c := (j, plane planes g k)) (fun c m a ha => ?_) (by
    rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, show (4 * k + j) % 4 = j by omega, show (4 * k + j) / 4 = k by omega])]
  · have at' (i) (hi : i < 4 * g) : ((plane planes g k).map (x.getD · 0)).getD i 0 = x.getD (4 * planes + 4 * (i / 4 * planes + k) + i % 4) 0 := by
      simp [plane, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]
    simp only [lanesOf]
    rw [wovenOk_sound (ok j hj) _ _ (d := d') (by simpa [plane, List.getD_eq_getElem?_getD, List.getElem?_append_right] using hd) lt, wovenWord_eval lt, at' _ (by omega), at' _ (by omega)]
    simp only [List.getD_cons_zero]
    generalize d' / 2 = i
    rw [show (4 * (i / 4) + i % 4 / 2) / 4 = i / 4 by omega, show (4 * (i / 4) + i % 4 / 2 + 2) / 4 = i / 4 by omega, show (4 * (i / 4) + i % 4 / 2) % 4 = i % 4 / 2 by omega,
      show (4 * (i / 4) + i % 4 / 2 + 2) % 4 = i % 4 / 2 + 2 by omega]
    rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
    simp only [plane, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ha hi
    rcases ha with ⟨q, hq, rfl⟩ | rfl
    · have := row (i := q / 4) (k := i / 4) (by omega) (by omega); omega
    · omega

def windowCells (nD d planes : ℕ) : List Place := (List.range (4 * planes)).map fun i => .cell (nD + 1) (i / 4 * 1032 + d + i % 4)
def wovenIns (nD d planes g : ℕ) : List Place := windowCells nD d planes ++ (List.range (4 * planes * g)).map (.cell (nD + 4)) ++ [.cell (nD + 7) 0, .cell (nD + 7) 1]

theorem window_flat (nD d) : ∀ planes, ((List.range planes).map fun k => (k * 1032 + d, 4)).flatMap (fun r => (List.range' r.1 r.2).map (Place.cell (nD + 1))) = windowCells nD d planes
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.flatMap_append, window_flat nD d n, windowCells, windowCells, Nat.mul_succ, List.range_add, List.map_append]
    simp [List.range_succ, List.range', Nat.mul_add_div, Nat.mul_add_mod, Nat.add_assoc]

theorem wovenCall_eq (nD e d n planes g y) : wovenCall nD e d n planes g y =
    ⟨e, ⟨nD, 0, 88, false⟩ :: ((List.range planes).map (fun k => ⟨nD + 1, 8 * (k * 1032 + d), 8 * (k * 1032 + d + 4), true⟩) ++ [⟨nD + 4, 0, 8 * (4 * planes * g), false⟩, ⟨nD + 7, 0, 16, false⟩]), [],
      (.reg 4, .ptr nD 0) :: [(.cell nD 1, .ptr (nD + 1) 0), (.cell nD 2, .c (.ofNat 64 d)), (.cell nD 3, .c (.ofNat 64 n)), (.cell nD 4, .ptr (nD + 4) 0), (.cell nD 5, .c (.ofNat 64 (4 * planes * g))),
        (.cell nD 7, .ptr (nD + 7) 0), (.cell nD 10, .c (.ofNat 64 y))] ++ (wovenIns nD d planes g ++ [Place.cell nD 0]).zipIdx.map fun e => (e.1, .inp e.2),
      (windowCells nD d planes).zipIdx.map (fun e => (e.1, .out e.2)) ++ (.reg 4, .ptr nD 8) :: regs uppers ++
        ((List.range Loc.count).filter (![4, 5, Loc.mxcsr].contains ·)).map fun l => (.reg l, .any),
      .inp (wovenIns nD d planes g).length, []⟩ := by
  have wf := window_flat nD d planes
  rw [List.range_eq_range'] at wf
  rw [wovenCall, leaf_eq]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, regionsOf, argsOf, cellsOf, Bool.or_true, Bool.true_or, if_true, wf, wovenIns, List.map_map,
    Function.comp_def, List.range_eq_range', Nat.add_zero, Nat.zero_add, List.nil_append, List.append_nil, List.map_cons, List.map_nil, Bool.or_false, Bool.false_eq_true, if_false, List.append_assoc]
  simp [List.range']

/-- The call on the machine. -/
def Called (env : Env) (p : Program) (e d n planes g y : ℕ) (T : W → W → W → W → List Event) : Prop :=
  ∀ w τ δ cap l k' s u, Abi.Entry { a64 := false } env p e (12 * 1032) w [.ofNat 64 d, .ofNat 64 n, τ, .ofNat 64 (4 * planes * g), cap, δ, l, k', .ofNat 64 y] s →
      τ.toNat + 8 * (4 * planes * g) ≤ 2 ^ 64 → δ.toNat + 16 ≤ 2 ^ 64 → (∀ x ∈ [(τ, 8 * (4 * planes * g)), (δ, 16)], ∀ k < planes, ∀ j < 4, Apart x.1 x.2 (w + .ofNat 64 (8 * (k * 1032 + d + j))) 8) → 0 < planes * g →
      ∃ k s', run env k u s = some (s', T (s.reg 4) w τ δ) ∧ Returned s s' false ∧
        (∀ k < planes, ∀ j < n, j < 4 → ∀ z, (word s.mem δ 0).toNat / 2 ^ (16 * j) % 2 ^ 15 = z → z < 8 * g → let a := 4 * (z / 2 / 4 * planes + k) + z / 2 % 4 / 2
          word s'.mem w (k * 1032 + d + j) = signed y z (joined (z / 2 % 2) (word s.mem τ a) (word s.mem τ (a + 2)))) ∧
        (∀ x, s'.mem x = s.mem x ∨ ∃ k < planes, ∃ j < n, j < 4 ∧ Among (w + .ofNat 64 (8 * (k * 1032 + d + j))) 8 x) ∧
        ∀ e ∈ T (s.reg 4) w τ δ, e.size = 0 ∨ ReadsConstants env p e ∨ (∃ k < planes, Within (w + .ofNat 64 (8 * (k * 1032 + d))) 32 e) ∨
          e.isStore = false ∧ (Within (s.reg 4) 88 e ∨ Within τ (8 * (4 * planes * g)) e ∨ Within δ 16 e)

theorem woven_call {e d n planes g y} (M : Meets env p (wovenCall p.data.length e d n planes g y) (Weaves planes g y n)) (hd : d + 4 ≤ 1032) (hp : planes ≤ 10) :
    ∃ T, Called env p e d n planes g y T := by
  obtain ⟨f, ⟨T, V⟩, R⟩ := M
  rw [wovenCall_eq] at V
  generalize hn : p.data.length = nD at V
  let B (sp w τ δ : W) (b : ℕ) : W := if b < nD then env.sym (.data b) else if b = nD then sp else if b = nD + 1 then w else if b = nD + 4 then τ else δ
  refine ⟨fun sp w τ δ => T (B sp w τ δ) [], fun w τ δ cap l k' s u E n1 n2 ap pos => ?_⟩
  generalize hβ : B (s.reg 4) w τ δ = β
  have b0 (j) (h : j < p.data.length) : β j = env.sym (.data j) := hβ ▸ if_pos (hn ▸ h)
  have b1 : β nD = s.reg 4 := by simp [← hβ, B]
  have b2 : β (nD + 1) = w := by simp [← hβ, B, Nat.not_lt.2]
  have b3 : β (nD + 4) = τ := by simp [← hβ, B, Nat.not_lt.2]
  have b4 : β (nD + 7) = δ := by simp [← hβ, B, Nat.not_lt.2]
  have nw := E.nowrap; have away := E.apart; have ar := E.given
  simp only [Abi.sp, Bool.false_eq_true, if_false, List.length_cons, List.length_nil, Apart, BitVec.sub_zero, BitVec.ofNat_eq_ofNat] at nw away ar
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.cons.injEq, and_true, Nat.zero_add, Nat.reduceAdd] at ar
  obtain ⟨r1, r2, r3, r4, r5, -, r7, -, -, r8⟩ := ar
  generalize hc : (⟨e, _, _, _, _, _, _⟩ : Contract) = c at V
  have regions : ∀ r ∈ c.regions, r = ⟨nD, 0, 88, false⟩ ∨ (∃ k < planes, r = ⟨nD + 1, 8 * (k * 1032 + d), 8 * (k * 1032 + d + 4), true⟩) ∨
      r = ⟨nD + 4, 0, 8 * (4 * planes * g), false⟩ ∨ r = ⟨nD + 7, 0, 16, false⟩ := by
    subst hc; intro r hr
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hr
    exact hr.imp id (Or.imp (fun ⟨k, a, b⟩ => ⟨k, a, b.symm⟩) id)
  have pg : 0 < 4 * planes * g := by rw [Nat.mul_assoc]; omega
  have sep (a : W) (m) (h : (a, m) ∈ [(τ, 8 * (4 * planes * g)), (δ, 16)]) (m0 : 8 ≤ m) (k) (hk : k < planes) :
      w.toNat + 8 * (k * 1032 + d + 4) ≤ a.toNat + 0 ∨ a.toNat + m ≤ w.toNat + 8 * (k * 1032 + d) := by
    have q (j) (hj : j < 4) := ap _ h k hk j hj
    have q0 := q 0 (by omega); have q1 := q 1 (by omega); have q2 := q 2 (by omega); have q3 := q 3 (by omega)
    simp only [Apart] at q0 q1 q2 q3
    rw [toNat_plus (by omega)] at q0 q1 q2 q3
    omega
  obtain ⟨L, D⟩ := layout (β := β) (c := c) (by rw [← hc]) E.data b0 (fun r hr => by
      rcases regions r hr with rfl | ⟨k, hk, rfl⟩ | rfl | rfl <;> simp only [b1, b2, b3, b4] <;> omega) (fun r hr wr => by
      rcases regions r hr with rfl | ⟨k, hk, rfl⟩ | rfl | rfl <;> try cases wr
      refine ⟨fun r' hr' b => ?_, (w, 8 * (12 * 1032)), by simp, by simp only [b2]; omega⟩
      rcases regions r' hr' with rfl | ⟨_, _, rfl⟩ | rfl | rfl <;> simp only [b1, b2, b3, b4]
      · omega
      · exact absurd rfl b
      · exact sep _ _ (by simp) (by omega) k hk
      · exact sep _ _ (by simp) (by omega) k hk)
  let get : Place → W := fun | .reg l => s.reg l | .cell b k => word s.mem (β b) k
  let x := (wovenIns nD d planes g ++ [Place.cell nD 0]).map get
  have len : (wovenIns nD d planes g).length = 4 * planes * (g + 1) + 2 := by simp [wovenIns, windowCells]; ring
  have big : 4 * planes * (g + 1) = 4 * planes + 4 * planes * g := by ring
  have xw (k j) (hk : k < planes) (hj : j < 4) : x.getD (4 * k + j) 0 = word s.mem w (k * 1032 + d + j) := by
    simp only [x, wovenIns, windowCells, List.append_assoc, List.map_append, List.map_map]
    rw [List.getD_append _ _ _ _ (by simp; omega), getD_range_map _ _ _ _ (by omega)]
    simp only [Function.comp, get, b2, show (4 * k + j) / 4 = k by omega, show (4 * k + j) % 4 = j by omega]
  have xt (i) (hi : i < 4 * planes * g) : x.getD (4 * planes + i) 0 = word s.mem τ i := by
    simp only [x, wovenIns, windowCells, List.append_assoc, List.map_append, List.map_map]
    rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simp; omega), getD_range_map _ _ _ _ (by simp; omega)]
    simp [get, b3]
  have xd : x.getD (4 * planes * (g + 1)) 0 = word s.mem δ 0 := by
    simp only [x, wovenIns, windowCells, List.append_assoc, List.map_append, List.map_map]
    rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp; omega)]
    simp [get, b4, big]
  have xr : x.getD (wovenIns nD d planes g).length 0 = word s.mem (s.reg 4) 0 := by
    simp only [x, List.map_append]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp [get, b1]
  have stack (k) : CellIs β (c.all p) s.mem nD k (word s.mem (s.reg 4) k) := b1 ▸ cellIs_word _ _ _ _
  obtain ⟨k, s', r, P, S⟩ := V β x s u L ⟨by rw [← hc]; exact E.rip, D, by
    rw [← hc]; intro q hq
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hq
    rw [hc]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟨pl, i⟩, m, rfl⟩
    · show s.reg 4 = _; simp [b1]
    · exact ⟨_, r1.trans (by simp [b2]), stack _⟩
    · exact ⟨_, r2, stack _⟩
    · exact ⟨_, r3, stack _⟩
    · exact ⟨_, r4.trans (by simp [b3]), stack _⟩
    · exact ⟨_, r5, stack _⟩
    · exact ⟨_, r7.trans (by simp [b4]), stack _⟩
    · exact ⟨_, r8, stack _⟩
    · have : x.getD i 0 = get pl := by
        simp only [x, List.getD_eq_getElem?_getD, List.getElem?_map, show _[i]? = some pl from List.mem_zipIdx_iff_getElem?.1 m, Option.map_some, Option.getD_some]
      cases pl
      · exact this.symm
      · exact ⟨_, this.symm, cellIs_word _ _ _ _⟩⟩ trivial
  rw [show c.pub = [] by rw [← hc], List.map_nil] at r S
  simp only [hβ]
  have post {q} (h : q ∈ (windowCells nD d planes).zipIdx.map (fun e => (e.1, Val.out e.2)) ++ (.reg 4, .ptr nD 8) :: regs uppers) : q ∈ c.post := by
    rw [← hc]; exact List.mem_append_left _ h
  have out (k j) (hk : k < planes) (hj : j < 4) : word s'.mem w (k * 1032 + d + j) = (f x).getD (4 * k + j) 0 := by
    obtain ⟨v, hv, C⟩ := P.places _ (post (q := (.cell (nD + 1) (k * 1032 + d + j), .out (4 * k + j))) (List.mem_append_left _ (List.mem_map.2 ⟨(_, 4 * k + j), List.mem_zipIdx_iff_getElem?.2 (by
      simp only [windowCells, List.getElem?_map, List.getElem?_range (show 4 * k + j < 4 * planes by omega), Option.map_some, show (4 * k + j) / 4 = k by omega, show (4 * k + j) % 4 = j by omega]), rfl⟩)))
    have := cellIs_wd C ⟨⟨nD + 1, 8 * (k * 1032 + d), 8 * (k * 1032 + d + 4), true⟩, List.mem_append_right _ (by
      rw [← hc]; exact .tail _ (List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))), rfl, by dsimp only; omega, by dsimp only; omega⟩
    rw [wd, addr, b2] at this
    exact this.trans hv
  have kept (l) (h : l = 5 ∨ l = Loc.mxcsr) : s'.reg l = s.reg l := P.regs l fun v hv => by
    rw [← hc] at hv
    simp only [List.mem_append, List.mem_map, List.mem_cons, regs, uppers, windowCells, List.mem_filter, Prod.mk.injEq, Place.reg.injEq] at hv
    rcases hv with (⟨⟨_, _⟩, m, e, -⟩ | e | ⟨_, ⟨i, hi, rfl⟩, e, -⟩) | ⟨_, m, rfl, -⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx m); cases e
    · rcases h with rfl | rfl <;> cases e.1
    · revert e; revert i; rcases h with rfl | rfl <;> decide
    · rcases h with rfl | rfl <;> simp at m
  refine ⟨k, s', r, ⟨?_, ?_, kept _ (.inl rfl), kept _ (.inr rfl), fun r l hr l1 l2 => ?_⟩, fun k hk j hj j4 z hz lt => ?_, fun a => ?_, fun q hq => ?_⟩
  · have := P.rip; rw [← hc] at this; exact this.trans xr
  · exact (P.places _ (post (List.mem_append_right _ (.head _)))).trans (by rw [b1])
  · have := P.places _ (post (q := (.reg (Loc.v ((6 * r + (l - 2)) / 6) (2 + (6 * r + (l - 2)) % 6)), .c 0)) (List.mem_append_right _ (.tail _
      (List.mem_map.2 ⟨_, List.mem_map.2 ⟨6 * r + (l - 2), List.mem_range.2 (by omega), rfl⟩, rfl⟩))))
    rwa [show (6 * r + (l - 2)) / 6 = r by omega, show 2 + (6 * r + (l - 2)) % 6 = l by omega] at this
  · have row : z / 2 / 4 * planes + k < g * planes := by have : z / 2 / 4 < g := by omega
                                                         nlinarith
    have e4 : 4 * planes * g = 4 * (g * planes) := by ring
    have := (R x k hk j j4).2 hj z (xd ▸ hz) lt
    dsimp only at this ⊢
    rw [out k j hk j4, this, ← xt _ (by omega), ← xt _ (by omega)]
    simp only [Nat.add_assoc]
  · rcases P.mem a with e | ⟨r, hr, wr, o, ⟨-, l1, l2⟩, e, -⟩
    · exact .inl e
    · rcases regions r hr with rfl | ⟨k, hk, rfl⟩ | rfl | rfl <;> try cases wr
      dsimp only at l1 l2 e
      obtain ⟨j, hj⟩ : ∃ j, o / 8 = k * 1032 + d + j := ⟨o / 8 - (k * 1032 + d), by omega⟩
      have e : a = w + .ofNat 64 (8 * (k * 1032 + d + j) + o % 8) := by rw [e, addr, b2]; congr 2; omega
      by_cases c : j < n
      · exact .inr ⟨k, hk, j, c, by omega, o % 8, by omega, by rw [e, plus]⟩
      · refine .inl ?_
        rw [e, ← byte_word s'.mem _ _ (o % 8) (by omega), ← byte_word s.mem _ _ (o % 8) (by omega), out k j hk (by omega), (R x k hk j (by omega)).1 (by omega), xw k j hk (by omega)]
  · rcases safe_cases b0 (S q hq) with h | h | ⟨r, m, o, l1, l2, a, wr⟩
    · exact .inl h
    · exact .inr (.inl h)
    · have load (h : r.w = false) : q.isStore = false := by simpa [h] using wr
      rcases regions r m with rfl | ⟨k, hk, rfl⟩ | rfl | rfl <;> dsimp only at l1 l2 a
      · exact .inr (.inr (.inr ⟨load rfl, .inl ⟨o, l2, b1 ▸ a⟩⟩))
      · exact .inr (.inr (.inl ⟨k, hk, o - 8 * (k * 1032 + d), by omega, by rw [a, b2, plus]; congr 2; omega⟩))
      · exact .inr (.inr (.inr ⟨load rfl, .inr (.inl ⟨o, l2, b3 ▸ a⟩)⟩))
      · exact .inr (.inr (.inr ⟨load rfl, .inr (.inr ⟨o, l2, b4 ▸ a⟩)⟩))

theorem joined_eq (h : ℕ) (a b : W) : (a >>> (32 * h)) &&& (0xffffffff : W) ||| ((b >>> (32 * h)) &&& (0xffffffff : W)) <<< 32 = joined h a b := by
  have m (x : W) : ((x >>> (32 * h)) &&& (0xffffffff : W)).toNat = x.toNat / 2 ^ (32 * h) % 2 ^ 32 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  refine BitVec.eq_of_toNat_eq ?_
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, m, joined, BitVec.toNat_ofNat]
  generalize hu : a.toNat / 2 ^ (32 * h) % 2 ^ 32 = u; generalize hv : b.toNat / 2 ^ (32 * h) % 2 ^ 32 = v
  have : u < 2 ^ 32 := hu ▸ Nat.mod_lt _ (by decide); have : v < 2 ^ 32 := hv ▸ Nat.mod_lt _ (by decide)
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt ‹u < _›, Nat.add_comm]

theorem entry_eq (big) (t : List W) (i y) : (pairs big).entry t 1 i y = (List.range (pairs big).planes).map fun k =>
    let a := y * ((t.length + 1) / 2) + (4 * (i / 4 * (pairs big).planes + k) + i % 4 / 2); joined (i % 2) (t.getD a 0) (t.getD (a + 2) 0) := by
  simp only [Vector.entry, show (pairs big).woven = true from rfl, and_self, if_true, joined_eq, show (pairs big).place = Pairs.place (pairs big).planes from rfl, Pairs.place,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.map_map]
  rw [List.take_left' (by simp), List.drop_left' (by simp), List.zipWith_map, List.zipWith_self]
  exact List.map_congr_left fun k _ => by simp only [Function.comp, Nat.add_zero, Nat.add_assoc, Nat.add_comm 2]

theorem holds_negated {big m l} {v : ZMod m} (h : (pairs big).Holds m 16 l v) : (pairs big).Holds m 16 (l.map negated) (-v) := by
  obtain ⟨a, b, c⟩ := h
  have rg : ∀ r ∈ (pairs big).range 16, r.1 = -r.2 ∧ r.2 < 2 ^ 31 := by cases big <;> decide
  have lo : ∀ z ∈ (pairs big).read l, -2 ^ 31 < z := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have := (List.forall₂_iff_get.1 b).2 i hi (b.length_eq ▸ hi)
    have := rg _ (List.get_mem _ ⟨i, b.length_eq ▸ hi⟩)
    simp only [List.get_eq_getElem] at *; omega
  have e : (pairs big).read (l.map negated) = ((pairs big).read l).map (- ·) := by
    simp only [Vector.read, show (pairs big).limbs = .halves from rfl, List.map_append, List.map_map, List.mem_append, List.mem_map] at lo ⊢
    congr 1 <;> refine List.map_congr_left fun w hw => ?_
    · have := lo _ (.inl ⟨w, hw, rfl⟩); have := w.isLt
      simp only [Function.comp, negated, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at *; omega
    · have := lo _ (.inr ⟨w, hw, rfl⟩); have := w.isLt
      simp only [Function.comp, negated, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at *; omega
  refine ⟨by simpa using a, ?_, ?_⟩ <;> rw [e]
  · rw [List.forall₂_map_left_iff]
    exact List.forall₂_iff_zip.2 ⟨b.length_eq, fun hm => by have := (List.forall₂_iff_zip.1 b).2 hm; have := rg _ (List.of_mem_zip hm).2; omega⟩
  · rw [← c, ← mul_neg, List.zip_map_right, List.map_map]
    congr 1
    generalize List.zip _ _ = z
    induction z <;> simp_all [add_comm]

theorem digit_word' (m : Mem) (δ : W) {j} (hj : j < 4) : (word m δ 0).toNat / 2 ^ (16 * j) % 2 ^ 15 = digitAt m δ j % 2 ^ 15 := by
  have b (a : W) := (m a).isLt
  simp only [word, digitAt, Abi.word_toNat]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.min_self, show min 8 2 = 2 from rfl, Mem.readNat, show (1 : W) = .ofNat 64 1 from rfl, plus, Nat.reduceAdd] <;>
    have := b (δ + .ofNat 64 0) <;> have := b (δ + .ofNat 64 1) <;> have := b (δ + .ofNat 64 2) <;> have := b (δ + .ofNat 64 3) <;> have := b (δ + .ofNat 64 4) <;>
    have := b (δ + .ofNat 64 5) <;> have := b (δ + .ofNat 64 6) <;> have := b (δ + .ofNat 64 7) <;> omega

theorem looks_of (hl : Loaded env p) {label big m} {hs : ℕ → ℕ → List Fn} (ok : ∀ g ∈ [8, 16], ∀ y ≤ 1, (∀ j < 4, wovenOk g y j ((hs g y).getD j default) = true) ∧
    ∀ n < 4, ∃ S, wovenRuns p label (pairs big).planes g y (hs g y) n S = true) : Looks env p label { a64 := false } (pairs big) m := by
  obtain ⟨_, r0⟩ := (ok 8 (by simp) 0 (by simp)).2 0 (by decide)
  obtain ⟨e, he, -⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true _ _ ▸ r0 : _ ∧ _).2
  generalize hP : (pairs big).planes = P at ok
  have P0 : P = 8 ∨ P = 10 := by cases big <;> simp [← hP, pairs]
  have all (d n g y : ℕ) : ∃ T : W → W → W → W → List Event, d + 4 ≤ 1032 → 1 ≤ n → n ≤ 4 → g ∈ [8, 16] → y ≤ 1 → Called env p e d n P g y T := by
    by_cases c : d + 4 ≤ 1032 ∧ 1 ≤ n ∧ n ≤ 4 ∧ g ∈ [8, 16] ∧ y ≤ 1
    · obtain ⟨k, r⟩ := ok g c.2.2.2.1 y c.2.2.2.2
      obtain ⟨S, r⟩ := r (n - 1) (by omega)
      rw [wovenRuns, he, Option.any_some, Bool.and_eq_true, show n - 1 + 1 = n by omega] at r
      obtain ⟨T, h⟩ := woven_call (wovenRun_sound hl r.2 r.1 k d) c.1 (by omega)
      exact ⟨T, fun _ _ _ _ _ => h⟩
    · exact ⟨fun _ _ _ _ => [], fun a b c' d e => absurd ⟨a, b, c', d, e⟩ c⟩
  choose T all using all
  refine ⟨e, he, fun r w a => T (a.getD 0 0).toNat (a.getD 1 0).toNat ((a.getD 3 0).toNat / (4 * P)) (a.getD 8 0).toNat (r.getD 0 0) w (a.getD 2 0) (a.getD 5 0),
    fun len off count nums c w τ δ args s u hc => ?_⟩
  replace hc : Pairs.scan P len off count nums = some c := hP ▸ hc
  unfold Pairs.scan at hc
  split at hc; swap; · cases hc
  rename_i d n y
  obtain ⟨⟨rfl, n1, n4, room, y1, rfl, hl⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 hc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hl
  simp only [Pairs.room, Nat.add_zero, decide_eq_true_eq] at room
  have g0 : g = 8 ∨ g = 16 := by simpa using hg
  have half : 8 * P * g / 2 = 4 * P * g := by rcases P0 with rfl | rfl <;> omega
  have small : 0 < P * g ∧ 4 * P * g ≤ 640 ∧ 8 * P * g = 2 * (4 * P * g) ∧ 4 * P * g / (4 * P) = g ∧ 8 * P * g / (2 * P) = 4 * g ∧ y * (4 * P * g) ≤ 4 * P * g := by
    rcases P0 with rfl | rfl <;> rcases g0 with rfl | rfl <;> omega
  rintro t low (_ | ⟨rfl, _ | ⟨rfl, _ | ⟨rfl, _ | ⟨rfl, _ | ⟨-, _ | ⟨rfl, _ | ⟨-, _ | ⟨-, _ | ⟨rfl, ⟨⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) E n1' n2 - ap
  rw [half] at E ⊢
  have tn : (τ + BitVec.ofNat 64 (8 * (y * (4 * P * g)))).toNat = τ.toNat + 8 * (y * (4 * P * g)) := toNat_plus (by omega)
  have near (k) (hk : k < P) (j) (hj : j < 4) : t.Near (k * 1032 + d + j) := .inr (.inr ⟨_, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, by dsimp only; omega⟩)
  obtain ⟨k, s', r, back, val, rest, ev⟩ := all d n g y room n1 n4 hg y1 w _ _ _ _ _ s u E (by omega) (by omega) (fun x hx k hk j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have := (ap _ (.head _)).2 _ (near k hk j hj)
      simp only [Apart, tn] at this ⊢; omega
    · exact (ap _ (.tail _ (.head _))).2 _ (near k hk j hj)) small.1
  have wr (k) (hk : k < P) (j) (hj : j < n) : k * 1032 + d + j ∈ t.written := by
    simp only [t, Task.written, List.nil_append, List.flatMap_nil, List.append_nil, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨_, ⟨j, hj, rfl⟩, List.mem_map.2 ⟨k, List.mem_range.2 hk, by omega⟩⟩
  have num (a : ℕ) (h : a ≤ 2000) : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
  simp -zeta only [List.getD_cons_zero, List.getD_cons_succ, num d (by omega), num n (by omega), num y (by omega), num _ (show 4 * P * g ≤ 2000 by omega), small.2.2.2.1, Abi.shown,
    Bool.false_eq_true, if_false, List.map_cons]
  refine ⟨k, s', r, back, nofun, fun x hx => ?_, fun a => (rest a).imp id fun ⟨k, hk, j, hj, _, h⟩ => .inr ⟨_, wr k hk j hj, h⟩, fun q hq => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj := List.mem_range.1 hj
    intro z lt v hv
    rw [hP, small.2.2.2.2.1] at lt
    have e : (Pairs.el P (d + j) 16).cells.map (word s'.mem w) = ((pairs big).entry ((List.range (8 * P * g)).map (word s.mem τ)) 1 (z / 2) y).map (signed y z) := by
      rw [entry_eq, hP]
      simp only [Pairs.el, inPlanes, List.map_map, List.length_map, List.length_range, show (8 * P * g + 1) / 2 = 4 * P * g by omega]
      refine List.map_congr_left fun k hk => ?_
      have hk := List.mem_range.1 hk
      have row : z / 2 / 4 * P + k < g * P := by have : z / 2 / 4 < g := by omega
                                                 nlinarith
      have e4 : 4 * P * g = 4 * (g * P) := by ring
      have := val k hk j hj (by omega) z (digit_word' _ _ (by omega)) (by omega)
      simp only [Function.comp, show 0 + 1032 * k + (d + j) = k * 1032 + d + j by omega] at this ⊢
      rw [this, getD_range_map _ _ _ _ (by omega), getD_range_map _ _ _ _ (by omega)]
      simp only [word, plus, ← Nat.mul_add, Nat.add_assoc]
    show (pairs big).Holds m 16 _ _
    rw [e]
    unfold signed
    split
    · exact holds_negated hv
    · have hv' : (pairs big).Holds m 16 _ v := (show (pairs big).stored = 16 by cases big <;> rfl) ▸ hv
      simpa using hv'
  · rcases ev q hq with h | h | ⟨k, hk, h⟩ | ⟨l, h | ⟨o, h1, h2⟩ | h⟩
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inr (.inr ⟨_, 4, h, fun j hj => .inl (near k hk j hj)⟩))))
    · exact .inl (.inr (.inr (.inr (.inl ⟨l, h⟩))))
    · exact .inr ⟨l, .inl ⟨8 * (y * (4 * P * g)) + o, by omega, by rw [h2, plus]⟩⟩
    · exact .inr ⟨l, .inr h⟩

end NistP.GoSmall.Asm
