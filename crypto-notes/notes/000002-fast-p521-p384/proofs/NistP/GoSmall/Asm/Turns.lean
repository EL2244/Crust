import NistP.GoSmall.Asm.Linear
import NistP.GoSmall.Asm.Units
import NistP.GoSmall.Check.Turns
/-! # The checks of Check/Turns.lean give runs -/
namespace NistP.GoSmall.Asm.Turns
set_option maxHeartbeats 1000000
set_option linter.deprecated false
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Trace

theorem someLin_good {F x σ} : ∀ (l : List Stmt) (i t), Good x σ t → Sat F σ i l → Good x σ (someLin l i t)
  | [], _, _, h, _ => h
  | s :: r, i, t, h, S => someLin_good r _ _ (by
    split
    · split
      · rename_i a b
        exact h.set (by rw [Lin.add_val, ← atomLin_val h a, ← atomLin_val h b, show σ _ = _ from S.1]; simp only [Op.eval]; ring)
      · exact h
    · split
      · rename_i k _ _ _ a
        split
        · refine h.set ?_
          rw [Lin.add_val, ← atomLin_val h a, show σ _ = _ from S.1]
          simp only [Op.eval, show (Atom.c k).eval σ = k from rfl, if_pos (show k.toNat < 64 from ‹k < 64›), BitVec.shiftLeft_eq', BitVec.shiftLeft_eq_mul_twoPow, show Lin.val x (0, []) = 0 from add_zero _]
          ring
        · exact h
      · exact h
    · split
      · rename_i a
        refine h.set ?_
        rw [Lin.add_val, ← atomLin_val h a, show σ _ = _ from S.1, show Lin.val x (0, []) = 0 from add_zero _, zero_add]
        refine BitVec.eq_of_toNat_eq ?_
        simp only [catEval, catNat, BitVec.toNat_ofNat, BitVec.toNat_mul]
        simp [show (Atom.c 0#64).eval σ = 0#64 from rfl]; omega
      · exact h
    · exact h) S.2

theorem sums_sound {f want} (h : sums f want = true) (F : Calls) (x : List W) : f.eval F x = want.map (·.val (x.getD · 0)) := by
  simp only [sums, Bool.and_eq_true, beq_iff_eq] at h
  have G := someLin_good _ _ _ (inputs_good _ (f.nodes_in F x)) (f.nodes_sat F x h.1)
  have l : f.outs.length = want.length := by simpa using congrArg List.length h.2
  refine List.ext_getElem (by simp [Fn.eval, l]) fun i a b => ?_
  have := congrArg (·[i]?) h.2
  simp only [List.length_map] at b
  simp only [List.getElem?_map, List.getElem?_eq_getElem b, List.getElem?_eq_getElem (l ▸ b), Option.map_some, Option.some.injEq] at this
  simpa [Fn.eval] using (atomLin_val G this).trans ((Lin.add_val ..).trans (by rw [show Lin.val _ (0, []) = 0 from add_zero _, zero_add, one_mul]; rfl))

variable {env : Env} {p : Program} (L : Loop)

def _root_.NistP.GoSmall.Asm.Loop.abi : Abi := { a64 := false, guard := true, below := 8 * L.slots }
def _root_.NistP.GoSmall.Asm.Loop.pane (nD b : ℕ) : Pane := L.windows.getD (b - nD - 1) default
/-- The word of the space that a place names. -/
def _root_.NistP.GoSmall.Asm.Loop.cell (nD : ℕ) (args : List ℕ) (r : ℕ) : Place → ℕ
  | .cell b k => (L.pane nD b).at args r + k
  | _ => 0

/-- What is asked of the arguments. -/
structure _root_.NistP.GoSmall.Asm.Loop.Fits (nD size : ℕ) (args : List ℕ) (t : Task) : Prop where
  len : args.length = L.nArgs
  pos : 1 ≤ args.getD L.count 0
  back : ∀ x ∈ L.windows, x.back ≤ (x.arg.map (args.getD · 0)).getD 0 + x.plus + x.step
  room : ∀ r, 1 ≤ r → r ≤ args.getD L.count 0 → ∀ x ∈ L.windows, ∀ q ∈ x.runs, (0 < q.2 ∧ x.at args r + q.1 + q.2 ≤ size) ∧
    ∀ k < q.2, t.Near (x.at args r + q.1 + k) ∧ (x.written → x.at args r + q.1 + k ∈ t.written)
  sep : ∀ r, 1 ≤ r → r ≤ args.getD L.count 0 → ∀ x ∈ L.windows.zipIdx, ∀ y ∈ L.windows.zipIdx, x.1.written → x.2 ≠ y.2 → ∀ q ∈ x.1.runs, ∀ q' ∈ y.1.runs,
    x.1.at args r + q.1 + q.2 ≤ y.1.at args r + q'.1 ∨ y.1.at args r + q'.1 + q'.2 ≤ x.1.at args r + q.1
  cols : ∀ r, 1 ≤ r → r ≤ args.getD L.count 0 → ∀ x ∈ L.cols, L.cell nD args r x ∉ t.written

def _root_.NistP.GoSmall.Asm.Loop.bases (env : Env) (nD : ℕ) (low w : W) (args : List ℕ) (r b : ℕ) : W :=
  if b < nD then env.sym (.data b) else if b = nD then low else w + .ofNat 64 (8 * (L.pane nD b).at args r)

def get (β : ℕ → W) (s : State) : Place → W
  | .reg l => s.reg l
  | .cell b k => word s.mem (β b) k

variable {L} {size : ℕ} {low w : W} {args : List ℕ} {t : Task} {s0 : State}
local notation "nD" => List.length (Program.data p)
local notation "β" => Loop.bases L env nD low w args

structure Start (env : Env) (p : Program) (L : Loop) (size : ℕ) (low w : W) (s0 : State) : Prop where
  data : Constants env p s0.mem [(w, 8 * size), (low, 8 * L.slots)]
  nowrap : low.toNat + 8 * (L.slots + L.nArgs + 2) ≤ 2 ^ 64 ∧ w.toNat + 8 * size ≤ 2 ^ 64
  apart : Apart w (8 * size) low (8 * (L.slots + L.nArgs + 2))

def Keeps (L : Loop) (size : ℕ) (low w : W) (t : Task) (s0 s : State) : Prop :=
  ∀ a, s.mem a = s0.mem a ∨ Among low (8 * L.slots) a ∨ ∃ i ∈ t.written, i < size ∧ Among (w + .ofNat 64 (8 * i)) 8 a

theorem Keeps.cell (E : Start env p L size low w s0) {s} (h : Keeps L size low w t s0 s) {i} (hi : i < size) (n : i ∉ t.written) : word s.mem w i = word s0.mem w i :=
  word_congr fun j hj => by
    have := E.nowrap; have := E.apart
    unfold Apart at this
    rcases h (w + .ofNat 64 (8 * i + j)) with e | ⟨o, ho, e⟩ | ⟨k, hk, lt, o, ho, e⟩
    · exact e
    · have := plus_inj (by omega) (by omega) e; omega
    · rw [plus] at e
      have := plus_inj (by omega) (by omega) e
      exact absurd hk (by rwa [show k = i by omega])
theorem Keeps.stack (E : Start env p L size low w s0) {s} (h : Keeps L size low w t s0 s) {i} (hi : i < L.nArgs + 2) : word s.mem low (L.slots + i) = word s0.mem low (L.slots + i) :=
  word_congr fun j hj => by
    have := E.nowrap; have := E.apart
    unfold Apart at this
    rcases h (low + .ofNat 64 (8 * (L.slots + i) + j)) with e | ⟨o, ho, e⟩ | ⟨k, hk, lt, o, ho, e⟩
    · exact e
    · have := plus_inj (by omega) (by omega) e; omega
    · rw [plus] at e
      have := plus_inj (by omega) (by omega) e; omega

theorem b_low (r) : β r nD = low := by simp [Loop.bases]
theorem b_pane (r) {x j} (h : (x, j) ∈ L.windows.zipIdx) : β r (nD + 1 + j) = w + .ofNat 64 (8 * Pane.at x args r) := by
  rw [List.mem_zipIdx_iff_getElem?] at h
  rw [Loop.bases, if_neg (by omega), if_neg (by omega), Loop.pane, show nD + 1 + j - nD - 1 = j by omega, List.getD_eq_getElem?_getD, h]; rfl

theorem mem_all {b r} (h : r ∈ L.all nD b) : r = ⟨nD, 0, 8 * L.slots, true⟩ ∨ r = ⟨nD, 8 * L.slots, 8 * (L.slots + L.nArgs + 2), false⟩ ∨
    b ∧ ∃ x ∈ L.windows.zipIdx, ∃ q ∈ x.1.runs, r = ⟨nD + 1 + x.2, 8 * q.1, 8 * (q.1 + q.2), x.1.written⟩ := by
  simp only [Loop.all, List.mem_cons] at h
  refine h.imp id (Or.imp id fun h => ?_)
  cases b; · cases h
  simp only [if_true, Loop.regions, List.mem_flatMap, List.mem_map] at h
  obtain ⟨x, a, q, b, rfl⟩ := h
  exact ⟨rfl, x, a, q, b, rfl⟩

theorem numberOuts_mem : ∀ (l : List Place) (a j : ℕ) {x}, l[j]? = some x → (x, Val.out (a + j)) ∈ numberOuts a l
  | _ :: _, _, 0, _, rfl => .head _
  | _ :: l, a, j + 1, _, h => .tail _ (by rw [show a + (j + 1) = a + 1 + j by omega]; exact numberOuts_mem l _ j h)

def Over (rs : List Region) : Place → Prop
  | .reg _ => True
  | .cell b k => Covered rs b (8 * k) (8 * k + 8)

abbrev Touch (env : Env) (p : Program) (L : Loop) (low w : W) (t : Task) := L.abi.Touches env p t w (low + .ofNat 64 (8 * L.slots)) L.nArgs

theorem seg (hl : Loaded env p) {S steps q} (ok : L.runs p S steps q = true) (cl : ∀ e ∈ S.before, closed e.2) {F : Calls} (hu : ∀ u ∈ L.uses, u.Valid env p F) :
    ∃ f, q f ∧ ∃ T : (ℕ → W) → List W → List Event, ∀ {size low w args t s0} r s u, L.Fits nD size args t → 1 ≤ r → r ≤ args.getD L.count 0 → Start env p L size low w s0 →
      Keeps L size low w t s0 s → s.rip = env.sym (.code S.entry) → let γ := L.bases env nD low w args r; let x := S.ins.map (get γ s)
      Hold env γ S.before s → f.Pre F x → ∃ k s', run env k u s = some (s', T γ (S.pub.map (x.getD · 0))) ∧ S.exit.Is env γ x (f.eval F x) s'.rip ∧
        (∀ j pl, S.outs[j]? = some pl → Over (L.all nD S.windows) pl → get γ s' pl = (f.eval F x).getD j 0) ∧ Hold env γ S.after s' ∧ (∀ l ∈ S.kept, s'.reg l = s.reg l) ∧
        (S.windows → L.saved < L.slots → word s'.mem low L.saved = word s.mem low L.saved) ∧ Keeps L size low w t s0 s' ∧
        (S.windows = false → ∀ i < size, word s'.mem w i = word s.mem w i) ∧ ∀ e ∈ T γ (S.pub.map (x.getD · 0)), Touch env p L low w t e := by
  unfold Loop.runs runs at ok
  split at ok; swap; · cases ok
  rename_i c f e
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, k⟩ := ok
  obtain ⟨T, V⟩ := check_sound hl e hu
  simp only [Loop.job] at a1 a2 a3 a4 a5
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at k
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := k
  refine ⟨f, k5, T, fun {size low w args t s0} r s u G r1 r2 E K rip => ?_⟩
  intro β' x H P
  have nw := E.nowrap; have ap := E.apart
  unfold Apart at ap
  have pane {y q} (hy : y ∈ L.windows.zipIdx) (hq : q ∈ y.1.runs) : β' (nD + 1 + y.2) = w + .ofNat 64 (8 * y.1.at args r) ∧ y.1.at args r + q.1 + q.2 ≤ size ∧
      (β' (nD + 1 + y.2)).toNat = w.toNat + 8 * y.1.at args r := by
    have := (G.room r r1 r2 _ (List.fst_mem_of_mem_zipIdx hy) q hq).1
    exact ⟨b_pane r hy, this.2, by rw [show β' _ = _ from b_pane r hy, toNat_plus (by omega)]⟩
  have lo : β' nD = low := b_low r
  have dat (j) (h : j < nD) : β' j = env.sym (.data j) := if_pos h
  have D : Constants env p s.mem [(w, 8 * size), (low, 8 * L.slots)] := E.data.keep (by simp; omega) fun a => (K a).imp id fun
    | .inl h => ⟨(low, 8 * L.slots), by simp, h⟩
    | .inr ⟨i, _, lt, o, ho, e⟩ => ⟨(w, 8 * size), by simp, 8 * i + o, by dsimp only; omega, by rw [e, plus]⟩
  obtain ⟨Y, DI⟩ := layout (c := c) a3 D dat (fun y hy => by
      rcases mem_all (a2 ▸ hy) with rfl | rfl | ⟨-, y, m, q, hq, rfl⟩
      · simp only [lo]; omega
      · simp only [lo]; omega
      · have := pane m hq; dsimp only; omega) fun y hy wr => by
      rcases mem_all (a2 ▸ hy) with rfl | rfl | ⟨-, y, m, q, hq, rfl⟩
      · refine ⟨fun z hz b => ?_, (low, 8 * L.slots), by simp, by simp [lo]⟩
        rcases mem_all (a2 ▸ hz) with rfl | rfl | ⟨-, z, m, q, hq, rfl⟩
        · exact absurd rfl b
        · exact absurd rfl b
        · have := pane m hq; simp only [lo]; omega
      · cases wr
      · have a := pane m hq
        refine ⟨fun z hz b => ?_, (w, 8 * size), by simp, by dsimp only; omega⟩
        rcases mem_all (a2 ▸ hz) with rfl | rfl | ⟨-, z, m', q', hq', rfl⟩
        · simp only [lo]; omega
        · simp only [lo]; omega
        · have := pane m' hq'
          have := G.sep r r1 r2 y m z m' wr (fun e => b (by simp [e])) q hq q' hq'
          dsimp only; omega
  obtain ⟨n, s', run', Q, Z⟩ := V β' x s u Y ⟨a1 ▸ rip, DI, by
    rw [a4]; intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨e, m, rfl⟩ := List.mem_map.1 he
      exact closed_is (cl e m) (H e m)
    · obtain ⟨⟨pl, i⟩, m, rfl⟩ := List.mem_map.1 he
      rw [List.mem_zipIdx_iff_getElem?] at m
      have : x.getD i 0 = get β' s pl := by simp [x, List.getD_eq_getElem?_getD, show S.ins[i]? = some pl from m]
      cases pl
      · exact this.symm
      · exact ⟨_, this.symm, cellIs_word _ _ _ _⟩⟩ P
  rw [a5] at run' Z
  have mem (a) : s'.mem a = s.mem a ∨ (∃ o < 8 * L.slots, a = low + .ofNat 64 o ∧ ∃ v, (Place.cell nD (o / 8), v) ∈ c.post) ∨
      S.windows ∧ ∃ i ∈ t.written, i < size ∧ Among (w + .ofNat 64 (8 * i)) 8 a := by
    refine (Q.mem a).imp id fun ⟨y, hy, wr, o, ho, e, v⟩ => ?_
    rcases mem_all (a2 ▸ hy) with rfl | rfl | ⟨b, y, m, q, hq, rfl⟩
    · exact .inl ⟨o, ho.2.2, by rw [e, addr, lo], v⟩
    · cases wr
    · obtain ⟨-, l1, l2⟩ := ho
      dsimp only at l1 l2 wr e
      have := pane m hq
      refine .inr ⟨b, _, ((G.room r r1 r2 _ (List.fst_mem_of_mem_zipIdx m) q hq).2 (o / 8 - q.1) (by omega)).2 wr, by omega, o % 8, by omega, ?_⟩
      rw [e, addr, this.1, plus, plus]; congr 2; omega
  refine ⟨n, s', run', a6 ▸ Q.rip, fun j pl hj ov => ?_, gives_sound Q k2 H, fun l hl => (k3 l hl).elim (free_reg Q) fun h => ?_, fun b lt => word_congr fun j hj => ?_, fun a => ?_,
    fun b i hi => word_congr fun j hj => ?_, fun e he => ?_⟩
  · have := Q.places _ (List.mem_of_mem_take (k1 ▸ numberOuts_mem _ 0 j hj))
    rw [Nat.zero_add] at this
    cases pl
    · exact this
    · obtain ⟨v, hv, C⟩ := this
      obtain ⟨y, hy, ov⟩ := ov
      exact (cellIs_wd C ⟨y, List.mem_append_right _ (a2 ▸ hy), ov⟩).trans hv
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    obtain ⟨⟨_, i⟩, m, rfl, e⟩ := h
    exact (Q.places _ e).trans (by simp [x, List.getD_eq_getElem?_getD, show S.ins[i]? = _ from List.mem_zipIdx_iff_getElem?.1 m, get])
  · rcases mem (low + .ofNat 64 (8 * L.saved + j)) with e | ⟨o, ho, e, v, hv⟩ | ⟨-, i, -, lt', o, ho, e⟩
    · exact e
    · have := plus_inj (by omega) (by omega) e
      exact absurd (by rw [show o / 8 = L.saved by omega]) ((k4.resolve_left (by simp [b])) _ hv)
    · rw [plus] at e
      have := plus_inj (by omega) (by omega) e; omega
  · rcases mem a with e | ⟨o, ho, e, -⟩ | ⟨-, e⟩
    exacts [e ▸ K a, .inr (.inl ⟨o, ho, e⟩), .inr (.inr e)]
  · rcases mem (w + .ofNat 64 (8 * i + j)) with e | ⟨o, ho, e, -⟩ | ⟨c, -⟩
    · exact e
    · have := plus_inj (by omega) (by omega) e; omega
    · simp [b] at c
  · rcases safe_cases dat (Z e he) with h | h | ⟨y, hy, o, l1, l2, a, wr⟩
    · exact .inl h
    · exact .inr (.inl h)
    · rcases mem_all (a2 ▸ hy) with rfl | rfl | ⟨-, y, m, q, hq, rfl⟩ <;> dsimp only at l1 l2 a wr
      · exact .inr (.inr (.inl ⟨o, l2, by rw [a, lo]; simp [Loop.abi]⟩))
      · exact .inr (.inr (.inr (.inl ⟨by simpa using wr, o - 8 * L.slots, by omega, by rw [a, lo, plus]; congr 2; omega⟩)))
      · exact .inr (.inr (.inr (.inr ⟨y.1.at args r + q.1, q.2, ⟨o - 8 * q.1, by omega, by rw [a, (pane m hq).1, plus, plus]; congr 2; omega⟩,
          fun j hj => .inl ((G.room r r1 r2 _ (List.fst_mem_of_mem_zipIdx m) q hq).2 j hj).1⟩)))

/-- The inputs and the results of the piece are related by R. -/
def _root_.NistP.GoSmall.Asm.Loop.Relates (L : Loop) (p : Program) (F : Calls) (S : Seg) (R : List W → List W → Prop) : Prop :=
  ∃ steps q, L.runs p S steps q = true ∧ ∀ f, q f = true → ∀ x, f.Pre F x ∧ R x (f.eval F x)
theorem _root_.NistP.GoSmall.Asm.Loop.Relates.of {S steps T g F} (h : L.same p S steps T g = true) (I : Inlines F T) : L.Relates p F S fun x y => y = g.eval F x :=
  ⟨_, _, h, fun _ k x => by rw [Bool.and_eq_true] at k; exact ⟨noAsserts_pre k.1 F x, sameFn_sound I k.2 x⟩⟩

def fit (n : ℕ) (y : List W) : List W := (List.range n).map (y.getD · 0)
/-- The parts of a turn, one after the other; each is given k counters first. -/
def Through (k n : ℕ) (cols : List W) : List (List W → List W → Prop) → List W → List W → Prop
  | [], a, b => b = a
  | R :: Rs, a, b => ∃ c y, c.length = k ∧ R (c ++ a ++ cols) y ∧ Through k n cols Rs (fit n y) b
def Down (f : ℕ → List W → List W → Prop) : ℕ → List W → List W → Prop
  | 0, a, b => b = a
  | r + 1, a, b => ∃ c, f (r + 1) a c ∧ Down f r c b

theorem get_cell {r s pl} (h : L.within nD pl = true) (c : Loop.isCell pl) : get (β r) s pl = word s.mem w (L.cell nD args r pl) := by
  cases pl; · cases c
  simp only [Loop.within, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [get, Loop.cell, Loop.bases, if_neg (Nat.not_lt.2 h.1.le), if_neg h.1.ne']
  exact word_congr fun j _ => by rw [plus]; congr 3; omega
theorem within_pane {b k} (h : L.within nD (.cell b k) = true) : ∃ j, b = nD + 1 + j ∧ (L.pane nD b, j) ∈ L.windows.zipIdx ∧ ∃ q ∈ (L.pane nD b).runs, q.1 ≤ k ∧ k < q.1 + q.2 := by
  simp only [Loop.within, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨lt, q, hq, h⟩ := h
  refine ⟨b - nD - 1, by omega, ?_, q, hq, h⟩
  rw [List.mem_zipIdx_iff_getElem?, Loop.pane, List.getD_eq_getElem?_getD] at *
  cases e : L.windows[b - nD - 1]? with
  | none => rw [e] at hq; cases hq
  | some x => rfl
theorem over_within {pl} (h : L.within nD pl = true) : Over (L.all nD true) pl := by
  cases pl; · trivial
  obtain ⟨j, rfl, m, q, hq, h⟩ := within_pane h
  exact ⟨⟨_, 8 * q.1, 8 * (q.1 + q.2), _⟩, .tail _ (.tail _ (List.mem_flatMap.2 ⟨_, m, List.mem_map.2 ⟨q, hq, rfl⟩⟩)), rfl, by dsimp only; omega, by dsimp only; omega⟩
theorem get_still {r r' s pl} (h : L.still nD pl = true) : get (β r) s pl = get (β r') s pl := by
  cases pl; · rfl
  simp only [Loop.still, beq_iff_eq] at h
  simp only [get, Loop.bases, Loop.pane, Pane.at, h, Nat.mul_zero]
theorem outs_fit {l : List Place} {g : Place → W} {y : List W} (h : ∀ j pl, l[j]? = some pl → g pl = y.getD j 0) : l.map g = fit l.length y :=
  List.ext_getElem (by simp [fit]) fun i a _ => by simpa [fit] using h i _ (List.getElem?_eq_getElem (by simpa using a))

structure At (env : Env) (p : Program) (L : Loop) (size : ℕ) (low w bp : W) (args : List ℕ) (t : Task) (s0 : State) (regs : List (Loc × Val)) (r i : ℕ) (s : State) : Prop where
  rip : s.rip = env.sym (.code i)
  regs : Hold env (L.bases env p.data.length low w args r) (Loop.mx :: regs) s
  cnt : s.reg L.cnt = .ofNat 64 r
  free : ∀ e ∈ L.free, s.reg e.1 = .ofNat 64 (args.getD e.2 0)
  saved : word s.mem low L.saved = bp
  keeps : Keeps L size low w t s0 s

abbrev Leads (env : Env) (p : Program) (L : Loop) (low w : W) (t : Task) (u : ℕ → Loc → W) (s : State) (T : List Event) (Q : State → Prop) : Prop :=
  ∃ k s', run env k u s = some (s', T) ∧ Q s' ∧ ∀ e ∈ T, Touch env p L low w t e
theorem Leads.then {u s T T' Q Q'} (h : Leads env p L low w t u s T Q) (k : ∀ s' u, Q s' → Leads env p L low w t u s' T' Q') : Leads env p L low w t u s (T ++ T') Q' := by
  obtain ⟨n, s1, r1, q, c1⟩ := h
  obtain ⟨m, s2, r2, q', c2⟩ := k s1 (fun i => u (i + n)) q
  exact ⟨_, s2, Abi.run_append env _ _ u _ _ _ _ _ r1 r2, q', fun e he => (List.mem_append.1 he).elim (c1 e) (c2 e)⟩

variable (hl : Loaded env p) (fine : L.fine p.data.length = true) {bp : W} {F : Calls} (hu : ∀ u ∈ L.uses, u.Valid env p F)
include fine

theorem fine_inv : ∀ e ∈ Loop.mx :: L.inv, closed e.2 := by
  simp only [Loop.fine, Bool.and_eq_true, List.all_eq_true] at fine
  exact List.forall_mem_cons.2 ⟨rfl, fine.1.1.1.1.1.2.2⟩
theorem fine_saved : L.saved < L.slots := by simp only [Loop.fine, Bool.and_eq_true, decide_eq_true_eq] at fine; exact fine.1.1.1.1.1.1.1.1
theorem fine_cells {x} (h : x ∈ L.cols ++ L.final) : L.within nD x ∧ Loop.isCell x := by
  simp only [Loop.fine, Bool.and_eq_true, List.all_eq_true] at fine; exact fine.1.1.1.1.2 x h
theorem fine_state {x} (h : x ∈ L.start ++ L.state ++ L.final) : L.within nD x ∧ L.still nD x := by
  simp only [Loop.fine, Bool.and_eq_true, List.all_eq_true] at fine; exact fine.1.1.1.2 x h

theorem cols_kept (G : L.Fits nD size args t) (E : Start env p L size low w s0) {r s} (r1 : 1 ≤ r) (r2 : r ≤ args.getD L.count 0) (K : Keeps L size low w t s0 s) :
    L.cols.map (get (β r) s) = L.cols.map (word s0.mem w ∘ L.cell nD args r) := List.map_congr_left fun x hx => by
  have c := fine_cells fine (x := x) (by simp [hx])
  rw [get_cell c.1 c.2]
  refine K.cell E ?_ (G.cols r r1 r2 x hx)
  cases x; · cases c.2
  obtain ⟨j, -, m, q, hq, h⟩ := within_pane c.1
  have := (G.room r r1 r2 _ (List.fst_mem_of_mem_zipIdx m) q hq).1
  simp only [Loop.cell]; dsimp only at this; omega

omit fine in
theorem At.kept {regs regs' r i j s s'} (A : At env p L size low w bp args t s0 regs r i s) (h : ∀ l ∈ L.counters, s'.reg l = s.reg l) (a : s'.rip = env.sym (.code j)) (b : Hold env (β r) (Loop.mx :: regs') s')
    (c : word s'.mem low L.saved = word s.mem low L.saved) (d : Keeps L size low w t s0 s') : At env p L size low w bp args t s0 regs' r j s' :=
  ⟨a, b, (h _ (.head _)).trans A.cnt, fun e he => (h _ (.tail _ (List.mem_map_of_mem he))).trans (A.free e he), c.trans A.saved, d⟩

include hl hu
theorem parts_sound {r} : ∀ (gs : List (List W → List W → Prop)) (i : ℕ), i + gs.length = L.parts.length → (∀ j g, gs[j]? = some g → L.Relates p F (L.part (i + j)) g) →
    ∃ T, ∀ {size t s0} s u, L.Fits nD size args t → 1 ≤ r → r ≤ args.getD L.count 0 → Start env p L size low w s0 → At env p L size low w bp args t s0 L.inv r (L.parts.getD i L.tail) s →
      Leads env p L low w t u s T fun s' => At env p L size low w bp args t s0 L.inv r L.tail s' ∧
        Through L.counters.length L.state.length (L.cols.map (word s0.mem w ∘ L.cell nD args r)) gs (L.state.map (get (β r) s)) (L.state.map (get (β r) s'))
  | [], i, e, _ => ⟨[], fun s u _ _ _ _ A => ⟨0, s, rfl, ⟨by rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp at e; omega)] at A, rfl⟩, nofun⟩⟩
  | g :: gs, i, e, h => by
    obtain ⟨T2, B⟩ := parts_sound (r := r) gs (i + 1) (by simp at e; omega) fun j g hj => by rw [Nat.add_right_comm]; exact h (j + 1) g hj
    obtain ⟨k, q, ok, c⟩ := h 0 g rfl
    obtain ⟨f, hq, T, V⟩ := seg hl ok (fine_inv fine) hu
    refine ⟨T (β r) (.ofNat 64 r :: L.free.map fun e => .ofNat 64 (args.getD e.2 0)) ++ T2, fun {size t s0} s u G r1 r2 E A => ?_⟩
    have cs : (L.counters.map Place.reg).map (get (β r) s) = .ofNat 64 r :: L.free.map fun e => .ofNat 64 (args.getD e.2 0) := by
      simp only [Loop.counters, List.map_cons, List.map_map, get, A.cnt]; exact congrArg _ (List.map_congr_left A.free)
    have x : (L.part (i + 0)).ins.map (get (β r) s) = (L.counters.map Place.reg).map (get (β r) s) ++ L.state.map (get (β r) s) ++ L.cols.map (word s0.mem w ∘ L.cell nD args r) := by
      rw [← cols_kept fine G E r1 r2 A.keeps, ← List.map_append, ← List.map_append]; rfl
    have := V r s u G r1 r2 E A.keeps (by
      rw [A.rip]; simp only [Loop.part, Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < L.parts.length by simp at e; omega)]; rfl)
    simp only [x] at this
    rw [show (L.part (i + 0)).pub.map _ = _ from (List.ext_getElem (by simp [Loop.part]) fun j a b => by
      simp only [Loop.part, List.getElem_map, List.getElem_range, List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left b, List.getElem?_eq_getElem b]; simp :
        (L.part (i + 0)).pub.map ((_ ++ _ ++ _ : List W).getD · 0) = (L.counters.map Place.reg).map (get (β r) s)).trans cs] at this
    obtain ⟨n, s', a, b1, b2, b3, b4, b5, b6, -, b7⟩ := this A.regs (c f hq _).1
    refine Leads.then ⟨n, s', a, rfl, b7⟩ fun s'' u (e' : s' = s'') => ?_
    subst e'
    obtain ⟨n, z, c1, c2, c3⟩ := B s' u G r1 r2 E (A.kept b4 b1 b3 (b5 rfl (fine_saved fine)) b6)
    refine ⟨n, z, c1, ⟨c2.1, (L.counters.map Place.reg).map (get (β r) s), _, by simp, (c f hq _).2, ?_⟩, c3⟩
    rw [← outs_fit (l := L.state) fun j pl hj => b2 j pl hj (over_within (fine_state fine (by simp [List.mem_of_getElem? hj])).1)]; exact c2.2

/-- What the call leaves, for the last state st. -/
def Ends (p : Program) (L : Loop) (size : ℕ) (low w bp : W) (args : List ℕ) (t : Task) (s0 : State) (g : List W → List W → Prop) (st : List W) (s : State) : Prop :=
  (s.rip = word s0.mem low L.slots ∧ s.reg 4 = low + .ofNat 64 (8 * L.slots + 8) ∧ s.reg 5 = bp ∧ s.reg Loc.mxcsr = 0x1fbf ∧ ∀ r l, r < 16 → 2 ≤ l → l < 8 → s.reg (Loc.v r l) = 0) ∧
    (∃ a b c, g (a :: b :: st ++ [c]) (L.final.map (word s.mem w ∘ L.cell p.data.length args 1))) ∧ Keeps L size low w t s0 s

theorem last_sound' {k q} {g : List W → List W → Prop} (ok : L.lastOk p k q = true) (hg : ∀ f, q f = true → ∀ x, g x (f.eval F x)) : ∃ T, ∀ {size t s0} s u, L.Fits nD size args t → Start env p L size low w s0 →
    At env p L size low w bp args t s0 L.inv 1 L.tail s → Leads env p L low w t u s T (Ends p L size low w bp args t s0 g (L.state.map (get (β 1) s))) := by
  simp only [Loop.lastOk, Bool.and_eq_true] at ok
  let v : W := (L.settle.map fun e => .ofNat 64 (args.getD e.1.2 0)).getD 1
  obtain ⟨k, ok, fr⟩ : ∃ k, L.lastWith p k q (L.settle.isSome && topOf v) = true ∧ ∀ e, L.settle = some e → e.1 ∈ L.free := by
    cases e : L.settle with
    | none => exact ⟨_, ok.1, nofun⟩
    | some e =>
      simp only [e, Option.all_some, Bool.and_eq_true, List.contains_iff_mem] at ok
      cases topOf v; exacts [⟨_, ok.1, fun _ h => Option.some.inj h ▸ ok.2.1⟩, ⟨_, ok.2.2, fun _ h => Option.some.inj h ▸ ok.2.1⟩]
  obtain ⟨f, hq, T, V⟩ := seg hl ok (List.forall_mem_append.2 ⟨fine_inv fine, by split <;> simp [closed]⟩) hu
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
  obtain ⟨⟨⟨⟨wf, n1⟩, h1⟩, h2⟩, h3⟩ := hq
  refine ⟨T (β 1) [v, bp], fun {size t s0} s u G E A => ?_⟩
  have x : (L.last nD (L.settle.isSome && topOf v)).ins.map (get (β 1) s) = v :: bp :: L.state.map (get (β 1) s) ++ [word s0.mem low L.slots] := by
    have : s.reg ((L.settle.map (·.1.1)).getD L.cnt) = v := by
      cases e : L.settle <;> simp only [v, e, Option.map, Option.getD]
      exacts [A.cnt, A.free _ (fr _ e)]
    simp only [Loop.last, List.map_cons, List.cons_append, List.map_append, List.map_nil, get, b_low, this, A.saved]
    rw [show word s.mem low L.slots = word s0.mem low L.slots from A.keeps.stack E (i := 0) (by omega)]
  have := V 1 s u G le_rfl G.pos E A.keeps A.rip
  simp only [x] at this
  obtain ⟨n, s', a, b1, b2, b3, -, -, b6, -, b7⟩ := this (List.forall_mem_append.2 ⟨A.regs, by split; exacts [List.forall_mem_singleton.2 A.cnt, nofun]⟩) (by
    split at h1
    · exact byTop_pre h1 _ _ (by simp [*])
    · exact (holdsAt_sound h1 wf (by omega) F (by cases e : L.settle <;> simp_all [v])).1)
  refine ⟨n, s', a, ⟨⟨b1.trans (by simp [List.getD_eq_getElem?_getD]), ?_, ?_, b3 _ (.head _), fun r l hr l1 l2 => ?_⟩, ⟨v, bp, word s0.mem low L.slots, ?_⟩, b6⟩, b7⟩
  · exact (b3 _ (.tail _ (.head _))).trans (by rw [b_low])
  · refine (b2 0 _ rfl trivial).trans ?_
    obtain ⟨l, e⟩ := List.head?_eq_some_iff.1 h2
    simp only [Fn.eval, e, List.map_cons, List.getD_cons_zero, Atom.eval]
    exact f.nodes_in F _ 1 n1
  · have := b3 _ (.tail _ (.tail _ (List.mem_map.2 ⟨6 * r + (l - 2), List.mem_range.2 (by omega), rfl⟩)))
    rwa [show (6 * r + (l - 2)) / 6 = r by omega, show 2 + (6 * r + (l - 2)) % 6 = l by omega] at this
  · have := hg _ h3 (v :: bp :: L.state.map (get (β 1) s) ++ [word s0.mem low L.slots])
    rw [pick_eval] at this
    convert this using 1
    refine List.ext_getElem (by simp) fun j lt _ => ?_
    obtain ⟨pl, hj⟩ : ∃ pl, L.final[j]? = some pl := ⟨_, List.getElem?_eq_getElem (by simpa using lt)⟩
    have c := fine_cells fine (x := pl) (List.mem_append_right _ (List.mem_of_getElem? hj))
    rw [List.getElem_map, (List.getElem?_eq_some_iff.1 hj).2, Function.comp, ← get_cell c.1 c.2, b2 (j + 1) pl hj (over_within c.1)]
    simp [Nat.add_comm]

omit hl fine hu in
theorem stepped_hold (G : L.Fits nD size args t) {r s} (r1 : 1 ≤ r) (h : Hold env (β (r + 1)) (Loop.mx :: L.inv.map (L.stepped nD)) s) : Hold env (β r) (Loop.mx :: L.inv) s := by
  refine List.forall_mem_cons.2 ⟨h _ (.head _), fun e he => ?_⟩
  have := h _ (.tail _ (List.mem_map_of_mem he))
  obtain ⟨l, v⟩ := e
  cases v <;> try exact this
  rename_i b o
  refine this.trans ?_
  simp only [Loop.bases]
  split
  · rw [if_neg (by omega)]
  split
  · rw [if_neg (by omega)]
  rw [if_pos (by omega)]
  have bk : (L.pane nD b).back ≤ (((L.pane nD b).arg.map (args.getD · 0)).getD 0) + (L.pane nD b).plus + (L.pane nD b).step := by
    rw [Loop.pane, List.getD_eq_getElem?_getD]
    cases e : L.windows[b - nD - 1]? with
    | none => exact Nat.zero_le _
    | some x => exact G.back x (List.mem_of_getElem? e)
  have := Nat.le_mul_of_pos_left (L.pane nD b).step r1
  rw [show (L.pane nD b).at args (r + 1) = (L.pane nD b).at args r + (L.pane nD b).step by simp only [Pane.at, Nat.add_mul]; omega, Nat.mul_add, BitVec.ofNat_add, Loop.pane]
  ring

theorem again_sound {most k r} (ok : L.againOk p most k = true) (r1 : 1 ≤ r) (rm : r + 1 ≤ most) : ∃ T, ∀ {size t s0} s u, L.Fits nD size args t → r + 1 ≤ args.getD L.count 0 →
    Start env p L size low w s0 → At env p L size low w bp args t s0 L.inv (r + 1) L.tail s → Leads env p L low w t u s T fun s' =>
      At env p L size low w bp args t s0 L.inv r L.turn s' ∧ L.state.map (get (β r) s') = L.state.map (get (β (r + 1)) s) := by
  obtain ⟨f, hq, T, V⟩ := seg hl ok (fine_inv fine) hu
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hq
  obtain ⟨⟨⟨wf, n1⟩, h1⟩, h2⟩ := hq
  refine ⟨T (β (r + 1)) [.ofNat 64 (r + 1)], fun {size t s0} s u G r2 E A => ?_⟩
  have x : (L.again nD).ins.map (get (β (r + 1)) s) = .ofNat 64 (r + 1) :: L.state.map (get (β (r + 1)) s) := by simp only [Loop.again, List.map_cons, get, A.cnt]
  have := V (r + 1) s u G (by omega) r2 E A.keeps A.rip
  simp only [x] at this
  have c := holdsAt_sound (h2 (r + 1) (List.mem_range'_1.2 (by omega))) wf (by omega) F (x := .ofNat 64 (r + 1) :: L.state.map (get (β (r + 1)) s)) rfl
  obtain ⟨n, s', a, b1, b2, b3, b4, b5, b6, -, b7⟩ := this A.regs c.1
  refine ⟨n, s', a, ⟨⟨b1, stepped_hold G r1 b3, (b2 0 _ rfl trivial).trans (c.2 0 (by simp)), fun e he => (b4 _ (List.mem_map_of_mem he)).trans (A.free e he), (b5 rfl (fine_saved fine)).trans A.saved, b6⟩, ?_⟩, b7⟩
  refine List.ext_getElem (by simp) fun j j1 _ => ?_
  have lt : j < L.state.length := by simpa using j1
  have st := fine_state fine (x := L.state[j]) (by simp)
  rw [List.getElem_map, get_still (r' := r + 1) st.2, b2 (j + 1) _ (List.getElem?_eq_getElem lt) (over_within st.1)]
  have := congrArg (·[j]?) h1
  simp only [List.getElem?_drop, List.getElem?_map, List.getElem?_range' lt, Option.map_some, Nat.one_mul] at this
  simp only [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map, Nat.add_comm j, this, Option.map_some, Option.getD_some, Atom.eval]
  rw [f.nodes_in _ _ _ (by omega)]
  simp [Nat.add_comm 1, lt]

theorem loop_sound' {most k k' gs q} {g : List W → List W → Prop} (len : gs.length = L.parts.length) (parts : ∀ j g, gs[j]? = some g → L.Relates p F (L.part j) g)
    (again : L.againOk p most k = true) (last : L.lastOk p k' q = true) (hg : ∀ f, q f = true → ∀ x, g x (f.eval F x)) : ∀ r, r + 1 ≤ most →
    ∃ T, ∀ {size t s0} s u, L.Fits nD size args t → r + 1 ≤ args.getD L.count 0 → Start env p L size low w s0 → At env p L size low w bp args t s0 L.inv (r + 1) L.turn s →
      Leads env p L low w t u s T fun s' => ∃ st, Ends p L size low w bp args t s0 g st s' ∧
        Down (fun r => Through L.counters.length L.state.length (L.cols.map (word s0.mem w ∘ L.cell nD args r)) gs) (r + 1) (L.state.map (get (β (r + 1)) s)) st := by
  have turn : L.turn = L.parts.getD 0 L.tail := by
    simp only [Loop.fine, Bool.and_eq_true] at fine
    have := fine.1.1.1.1.1.1.2
    unfold Loop.turn; revert this; cases L.parts <;> simp
  intro r
  induction r with
  | zero =>
    intro _
    obtain ⟨T1, A⟩ := parts_sound (low := low) (w := w) (args := args) (bp := bp) (r := 1) hl fine hu gs 0 (by omega) (by simpa using parts)
    obtain ⟨T2, B⟩ := last_sound' (low := low) (w := w) (args := args) (bp := bp) hl fine hu last hg
    exact ⟨T1 ++ T2, fun s u G r2 E I => (A s u G le_rfl r2 E (turn ▸ I)).then fun s' u q => let ⟨n, z, a, b, c⟩ := B s' u G E q.1; ⟨n, z, a, ⟨_, b, _, q.2, rfl⟩, c⟩⟩
  | succ r ih =>
    intro rm
    obtain ⟨T1, A⟩ := parts_sound (low := low) (w := w) (args := args) (bp := bp) (r := r + 1 + 1) hl fine hu gs 0 (by omega) (by simpa using parts)
    obtain ⟨T2, B⟩ := again_sound (low := low) (w := w) (args := args) (bp := bp) (r := r + 1) hl fine hu again (by omega) rm
    obtain ⟨T3, C⟩ := ih (by omega)
    exact ⟨T1 ++ (T2 ++ T3), fun s u G r2 E I => (A s u G (by omega) r2 E (turn ▸ I)).then fun s' u q => (B s' u G r2 E q.1).then fun s'' u q' =>
      let ⟨n, z, a, ⟨st, b, d⟩, c⟩ := C s'' u G (by omega) E q'.1; ⟨n, z, a, ⟨st, b, _, q.2, q'.2 ▸ d⟩, c⟩⟩

omit hl fine hu in
theorem flags {w : W} (h : w ||| 0x3f = 0x1fbf) : w.toNat / 64 = 126 := by
  have := congrArg (fun x : W => (x >>> 6).toNat) h
  simpa [BitVec.ushiftRight_or_distrib, Nat.shiftRight_eq_div_pow] using this

theorem head_sound {mx k} (ok : L.headOk p mx k = true) : ∃ T, ∀ {size t s0} u, L.Fits nD size args t → Start env p L size low w s0 → s0.rip = env.sym (.code L.entry) →
    s0.reg 4 = low + .ofNat 64 (8 * L.slots) → s0.reg 5 = bp → s0.reg Loc.mxcsr = .ofNat 64 mx →
    (List.range (L.nArgs + 1)).map (fun i => word s0.mem low (L.slots + 1 + i)) = w :: args.map (.ofNat 64) → Leads env p L low w t u s0 T fun s =>
      At env p L size low w bp args t s0 (L.held nD) (args.getD L.count 0) L.ready s ∧ ∀ i < size, word s.mem w i = word s0.mem w i := by
  obtain ⟨f, hq, T, V⟩ := seg hl ok (by simp [Loop.head, closed]) hu
  rw [Bool.and_eq_true] at hq
  have sv := fine_saved fine
  simp only [Loop.fine, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at fine
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, f2⟩, -⟩, f3, -⟩, -⟩, -⟩, f4⟩, f5⟩, f6⟩ := fine
  refine ⟨T (β (args.getD L.count 0)) (w :: args.map (.ofNat 64) ++ [bp]), fun {size t s0} u G E rip sp b mx' ar => ?_⟩
  generalize hn : args.getD L.count 0 = n at *
  have x : (L.head nD mx).ins.map (get (β n) s0) = w :: args.map (.ofNat 64) ++ [bp] := by
    rw [← ar, List.range_succ_eq_map]
    simp only [Loop.head, List.map_cons, List.cons_append, List.map_append, List.map_map, List.map_nil, get, b_low, Function.comp_def, Loop.arg, rbp, b]
    congr 2; exact List.map_congr_left fun i _ => by congr 1; omega
  have := V n s0 u G (hn ▸ G.pos) (hn ▸ le_rfl) E (fun _ => .inl rfl) rip
  simp only [x] at this
  have pb (y : List W) (l : y.length = L.nArgs + 2) : (L.head nD mx).pub.map (fun i => y.getD i 0) = y := List.ext_getElem (by simp [Loop.head, l]) fun i _ h => by
    simp only [Loop.head, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  simp only [pb (w :: args.map (.ofNat 64) ++ [bp]) (by simp [G.len])] at this
  obtain ⟨m, s', a, b1, b2, b3, -, -, b6, b8, b7⟩ := this (by
    intro e he; simp only [Loop.head, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    exacts [sp.trans (by rw [b_low]), mx']) (noAsserts_pre hq.1 F _)
  rw [sums_sound hq.2] at b2
  have arg (i) (h : i < L.nArgs) : (w :: (args.map (.ofNat 64) ++ [bp])).getD (1 + i) 0 = .ofNat 64 (args.getD i 0) := by
    rw [← G.len] at h
    simp [Nat.add_comm 1, List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
  refine ⟨m, s', a, ⟨⟨b1, List.forall_mem_cons.2 ⟨b3 _ (.head _), fun e he => ?_⟩, ?_, fun e he => ?_, ?_, b6⟩, b8 rfl⟩, b7⟩
  · rcases List.mem_append.1 he with he | he; swap; · exact b3 e (.tail _ he)
    obtain ⟨e, m, rfl⟩ := List.mem_map.1 he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    have := b2 (j + 2) (.reg L.ptrs[j].1) (by simp [Loop.head, List.getElem?_append_left, hj]) trivial
    simp only [Loop.wanted, List.cons_append, List.map_cons, List.getD_cons_succ, List.map_append, List.map_map] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj), List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some] at this
    refine this.trans ?_
    have lt := f4 _ m
    have mm : (L.windows[L.ptrs[j].2.1], L.ptrs[j].2.1) ∈ L.windows.zipIdx := List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt)
    have bk := G.back _ (List.getElem_mem lt)
    have a5 := f5 _ (List.getElem_mem lt)
    simp only [Function.comp, Val.Is, b_pane n mm, show L.windows.getD _ default = _ by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some], List.cons_append, List.getD_cons_zero, Lin.val, sumOf, arg _ f2, hn, Pane.at]
    generalize L.windows[L.ptrs[j].2.1] = y at *
    have := Nat.le_mul_of_pos_left y.step (hn ▸ G.pos : 0 < n)
    have c (k : ℕ) : BitVec.ofNat 64 k = (k : W) := rfl
    obtain ⟨_ | i, pl, st, bc, _, _⟩ := y <;> simp only [Option.map, Option.getD, Option.isSome, Option.all, decide_eq_true_eq] at bk a5 this ⊢
    · simp only [c]; rw [Nat.mul_sub, Nat.cast_sub (by omega)]; push_cast; simp; ring
    · rw [arg _ a5]; simp only [c]; rw [Nat.mul_sub, Nat.cast_sub (by omega)]; push_cast; simp; ring
  · exact (b2 0 _ rfl trivial).trans (by simp only [Loop.wanted, List.cons_append, List.map_cons, List.getD_cons_zero, Lin.val, sumOf, arg _ f2, hn]; ring)
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have := b2 (L.ptrs.length + j + 2) (.reg L.free[j].1) (by simp [Loop.head, List.getElem?_append_right, hj]) trivial
    simp only [Loop.wanted, List.cons_append, List.map_cons, List.getD_cons_succ, List.map_append, List.map_map] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some] at this
    refine this.trans ?_
    simp only [Function.comp, Lin.val, sumOf, arg _ (f6 _ he)]; ring
  · have := b2 1 (.cell nD L.saved) rfl ⟨_, .head _, rfl, Nat.zero_le _, by dsimp only; omega⟩
    simp only [get, b_low] at this
    refine this.trans ?_
    simp [Loop.wanted, Lin.val, sumOf, ← G.len, List.getD_eq_getElem?_getD]

/-- From the cells m to m'. -/
def _root_.NistP.GoSmall.Asm.Loop.Rel (L : Loop) (n : ℕ) (args : List ℕ) (first : List W → List W → Prop) (gs : List (List W → List W → Prop)) (last : List W → List W → Prop) (m m' : ℕ → W) : Prop :=
  ∃ x y st a b c, x.length = L.start.length ∧ (∀ j pl, L.start[j]? = some pl → Loop.isCell pl → x.getD j 0 = m (L.cell n args 1 pl)) ∧ first x y ∧
    Down (fun r => Through L.counters.length L.state.length (L.cols.map (m ∘ L.cell n args r)) gs) (args.getD L.count 0) (fit L.state.length y) st ∧
    last (a :: b :: st ++ [c]) (L.final.map (m' ∘ L.cell n args 1))

/-- STATUS: a unit that passes the checks of Check/Turns.lean runs its turns. -/
theorem turns_sound {most ks k k' gs q} {g0 g : List W → List W → Prop} (heads : L.headsOk p ks = true) (first : L.Relates p F (L.first nD) g0)
    (len : gs.length = L.parts.length) (parts : ∀ j g, gs[j]? = some g → L.Relates p F (L.part j) g)
    (again : L.againOk p most k = true) (last : L.lastOk p k' q = true) (hg : ∀ f, q f = true → ∀ x, g x (f.eval F x)) :
    ∃ T : List W → W → List ℕ → List Event, ∀ size args t w s u, L.Fits nD size args t → args.getD L.count 0 ≤ most → L.abi.Entry env p L.entry size w (args.map (.ofNat 64)) s →
      ∃ k s', run env k u s = some (s', T (L.abi.shown s) w args) ∧ L.abi.Back s s' ∧ L.Rel nD args g0 gs g (word s.mem w) (word s'.mem w) ∧
        (∀ x, s'.mem x = s.mem x ∨ Among (s.reg L.abi.sp - .ofNat 64 L.abi.below) L.abi.below x ∨ ∃ i ∈ t.written, Among (w + .ofNat 64 (8 * i)) 8 x) ∧
        ∀ e ∈ T (L.abi.shown s) w args, L.abi.Touches env p t w (s.reg L.abi.sp) args.length e := by
  have (shown : List W) (w : W) (args : List ℕ) : ∃ T, ∀ size t s u, L.abi.shown s = shown → L.Fits nD size args t → args.getD L.count 0 ≤ most → L.abi.Entry env p L.entry size w (args.map (.ofNat 64)) s →
      ∃ k s', run env k u s = some (s', T) ∧ L.abi.Back s s' ∧ L.Rel nD args g0 gs g (word s.mem w) (word s'.mem w) ∧
        (∀ x, s'.mem x = s.mem x ∨ Among (s.reg L.abi.sp - .ofNat 64 L.abi.below) L.abi.below x ∨ ∃ i ∈ t.written, Among (w + .ofNat 64 (8 * i)) 8 x) ∧
        ∀ e ∈ T, L.abi.Touches env p t w (s.reg L.abi.sp) args.length e := by
    by_cases c : 1 ≤ args.getD L.count 0 ∧ args.getD L.count 0 ≤ most; swap
    · exact ⟨[], fun _ _ _ _ _ G m => absurd ⟨G.pos, m⟩ c⟩
    obtain ⟨n, hn⟩ : ∃ n, args.getD L.count 0 = n + 1 := ⟨_, (Nat.sub_add_cancel c.1).symm⟩
    let low := shown.getD 0 0 - .ofNat 64 (8 * L.slots)
    obtain ⟨_, hd⟩ := allWith_spec heads ((shown.getD 2 0).toNat % 64) (List.mem_range.2 (by omega))
    obtain ⟨T1, A⟩ := head_sound (low := low) (w := w) (args := args) (bp := shown.getD 1 0) hl fine hu hd
    obtain ⟨k0, q0, ok, c0⟩ := first
    obtain ⟨f, hq, T2, B⟩ := seg hl ok (by
      simp only [Loop.fine, Bool.and_eq_true, List.all_eq_true] at fine
      refine List.forall_mem_cons.2 ⟨rfl, fun e he => (List.mem_append.1 he).elim (fun h => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; rfl) fun h => ?_⟩
      have := fine.1.1.1.1.1.2.1 e h
      obtain ⟨l, v⟩ := e
      cases v <;> first | rfl | cases this) hu
    obtain ⟨T3, C⟩ := loop_sound' (low := low) (w := w) (args := args) (bp := shown.getD 1 0) hl fine hu len parts again last hg n (hn ▸ c.2)
    refine ⟨T1 ++ (T2 (L.bases env nD low w args (n + 1)) [] ++ T3), fun size t s u sh G _ E => ?_⟩
    subst sh
    have nw := E.nowrap; have gv := E.given; have ap := E.apart
    simp only [Loop.abi, Abi.sp, Bool.false_eq_true, if_false, List.length_map, G.len] at nw gv ap
    have sp : s.reg 4 = low + .ofNat 64 (8 * L.slots) := (BitVec.sub_add_cancel ..).symm
    have lw : low.toNat + 8 * L.slots = (s.reg 4).toNat := by
      show (s.reg 4 - _).toNat + _ = _
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (s.reg 4).isLt; omega
    have S : Start env p L size low w s := ⟨E.data, ⟨by omega, nw.2.2⟩, by rwa [show 8 * (L.slots + L.nArgs + 2) = 8 * L.slots + 8 * (L.nArgs + 2) by omega]⟩
    have wd (i) : word s.mem low (L.slots + i) = word s.mem (s.reg 4) i := word_congr fun j _ => by rw [sp, plus]; congr 3; omega
    obtain ⟨m, z, r, ⟨x, y, st, l, cells, f0, X, D⟩, tc⟩ := (A u G S E.rip sp rfl (BitVec.eq_of_toNat_eq (by
        have := flags (E.mxcsr rfl)
        show (s.reg Loc.mxcsr).toNat = (BitVec.ofNat 64 (0x1f80 + (s.reg Loc.mxcsr).toNat % 64)).toNat
        rw [BitVec.toNat_ofNat]; omega)) (by rw [← gv]; exact List.map_congr_left fun i _ => by rw [← wd]; congr 1; omega)).then
      (T' := T2 (L.bases env nD low w args (n + 1)) [] ++ T3) (Q' := fun z => ∃ x y st, x.length = L.start.length ∧ (∀ j pl, L.start[j]? = some pl → Loop.isCell pl → x.getD j 0 = word s.mem w (L.cell nD args 1 pl)) ∧ g0 x y ∧
        Ends p L size low w (s.reg 5) args t s g st z ∧
        Down (fun r => Through L.counters.length L.state.length (L.cols.map (word s.mem w ∘ L.cell nD args r)) gs) (n + 1) (fit L.state.length y) st) fun s1 u ⟨I, same⟩ => by
      rw [hn] at I
      obtain ⟨m, s2, a, b1, b2, b3, b4, b5, b6, -, b7⟩ := B (n + 1) s1 u G (by omega) hn.ge S I.keeps I.rip I.regs (c0 f hq _).1
      refine Leads.then (T := T2 _ []) (Q := (s2 = ·)) ⟨m, s2, a, rfl, b7⟩ fun s3 u (e' : s2 = s3) => ?_
      subst e'
      obtain ⟨m, z, a, ⟨st, b, d⟩, c⟩ := C s2 u G hn.ge S (I.kept b4 b1 b3 (b5 rfl (fine_saved fine)) b6)
      refine ⟨m, z, a, ⟨(L.first nD).ins.map (get (L.bases env nD low w args (n + 1)) s1), _, st, by simp [Loop.first], fun j pl hj cl => ?_, (c0 f hq _).2, b, ?_⟩, c⟩
      · have st := fine_state fine (x := pl) (by simp [List.mem_of_getElem? hj])
        simp only [Loop.first, List.getD_eq_getElem?_getD, List.getElem?_map, hj, Option.map_some, Option.getD_some]
        rw [get_still (r' := 1) st.2, get_cell st.1 cl]
        refine same _ ?_
        cases pl; · cases cl
        obtain ⟨j, -, m, q, hq, h⟩ := within_pane st.1
        have := (G.room 1 le_rfl G.pos _ (List.fst_mem_of_mem_zipIdx m) q hq).1
        simp only [Loop.cell]; dsimp only at this; omega
      · rwa [← outs_fit (l := L.state) fun j pl hj => b2 j pl hj (over_within (fine_state fine (by simp [List.mem_of_getElem? hj])).1)]
    obtain ⟨⟨e1, e2, e3, e4, e5⟩, ⟨a, b, c, e6⟩, e7⟩ := X
    refine ⟨m, z, r, ⟨e1.trans (wd 0), by rw [e2, sp, BitVec.add_assoc, BitVec.ofNat_add]; rfl, e3, e4.trans (E.mxcsr rfl).symm, e5⟩, ⟨x, y, st, a, b, c, l, cells, f0, hn ▸ D, e6⟩,
      fun x => (e7 x).imp id (Or.imp id fun ⟨i, a, _, b⟩ => ⟨i, a, b⟩), fun e he => ?_⟩
    have := tc e he
    rwa [Touch, ← sp, ← G.len] at this
  obtain ⟨T, h⟩ := Classical.axiomOfChoice fun a => Classical.axiomOfChoice fun w => Classical.axiomOfChoice (this a w)
  exact ⟨T, fun size args t w s u => h _ w args size t s u rfl⟩

end NistP.GoSmall.Asm.Turns
