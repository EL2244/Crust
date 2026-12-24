import Compose.Core
import Isa.A64.Sem
import Mathlib.Data.Finset.Card
/-! # Two runs in two placements of the code, whose states differ in some registers -/
namespace Compose.Arm
open Isa Isa.Core
open Isa.A64 (xLoc spLoc)

def srcOk (d : List Loc) : Src → Bool | .loc x => !d.contains x | _ => true
/-- The expression reads no register of d and names only places of K. -/
def clean (K : Nat → Bool) (nx : Bool) (d : List Loc) : E → Bool
  | .src s => srcOk d s
  | .sym (.code j) => K j
  | .sym _ => true
  | .next => nx
  | .op _ a b c => clean K nx d a && clean K nx d b && clean K nx d c
  | .sel x l => clean K nx d x && l.all (srcOk d)
def Off (d : List Loc) (r r' : Loc → W) : Prop := ∀ x, x ∉ d → r x = r' x
theorem src_ok (h : Off d r r') {s : Src} (b : srcOk d s = true) : s.eval r ld = s.eval r' ld := by
  cases s <;> first | exact h _ (by simpa [srcOk] using b) | rfl
theorem eval_clean (A : Agree K a b) (N : nx = true → n = n') (h : Off d r r') (e : E) (ld) (c : clean K nx d e = true) : e.eval a n r ld = e.eval b n' r' ld := by
  induction e with
  | src s => exact src_ok h c
  | sym s => cases s <;> first | exact A.1 _ c | exact A.2 _
  | next => exact N c
  | op o x y z ix iy iz => simp only [clean, Bool.and_eq_true] at c; simp only [E.eval, ix c.1.1, iy c.1.2, iz c.2]
  | sel x alts ix =>
    simp only [clean, Bool.and_eq_true, List.all_eq_true] at c
    simp only [E.eval, ix c.1, List.getD_eq_getElem?_getD]
    cases q : alts[(x.eval b n' r' ld).toNat]? with
    | none => rfl
    | some s => exact src_ok h (c.2 s (List.mem_of_getElem? q))

def firm (c : E → Bool) (μ : Micro) : Bool := μ.acc.all (fun x => c x.addr && x.store.all c) && μ.require.all c && match μ.next with | .branch x _ => c x | _ => true
def touches (μ : Micro) (l : Loc) : Bool := μ.sets.any (·.1 == l) || μ.undef.contains l
def direct (μ : Micro) (i : Nat) : Option (List Nat) :=
  match μ.next with | .fall => some [i + 1] | .jump (.sym (.code j)) => some [j] | .branch _ (.sym (.code j)) => some [i + 1, j] | _ => none
def returns (μ : Micro) : Bool := μ.next == .jump (.reg (xLoc 30))

theorem setAll_both {α} (k : α → Loc) (f g : α → W) (z : List α) (r r' : Loc → W) (h : ∀ e ∈ z, k e = x → f e = g e) (o : r x = r' x ∨ ∃ e ∈ z, k e = x) :
    setAll r (z.map fun e => (k e, f e)) x = setAll r' (z.map fun e => (k e, g e)) x := by
  induction z generalizing r r' with
  | nil => exact o.resolve_right (by simp)
  | cons a z ih =>
    refine ih _ _ (fun e m => h e (.tail _ m)) ?_
    by_cases c : x = k a
    · exact .inl (by simp [c, h a (.head _) c.symm])
    · exact o.imp (fun q => by simp [c, q]) fun ⟨e, m, q⟩ => ⟨e, (List.mem_cons.1 m).resolve_left fun w => c (w ▸ q.symm), q⟩
theorem setAll_append : ∀ (y z : List (Loc × W)) r, setAll r (y ++ z) = setAll (setAll r y) z
  | [], _, _ => rfl
  | _ :: y, z, _ => setAll_append y z _
theorem setAll_other : ∀ (z : List (Loc × W)) r, (∀ e ∈ z, e.1 ≠ x) → setAll r z x = r x
  | [], _, _ => rfl
  | a :: z, r, h => (setAll_other z _ fun e m => h e (.tail _ m)).trans (if_neg (h a (.head _)).symm)
theorem step_regs (h : Micro.step μ a n u s = some (s1, e)) : ∃ ld, s1.reg = setAll (setAll s.reg (μ.sets.map fun p => (p.1, p.2.eval a n s.reg ld))) (μ.undef.map fun l => (l, u l)) := by
  unfold Micro.step at h; obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h; cases h; exact ⟨_, setAll_append ..⟩
theorem step_kept (h : Micro.step μ a n u s = some (s1, e)) (k : touches μ l = false) : s1.reg l = s.reg l := by
  obtain ⟨ld, q⟩ := step_regs h
  simp only [touches, Bool.or_eq_false_iff, List.any_eq_false, beq_iff_eq, List.contains_eq_mem, decide_eq_false_iff_not] at k
  rw [q, setAll_other _ _ (List.forall_mem_map.2 fun x m (z : x = l) => k.2 (z ▸ m)), setAll_other _ _ (List.forall_mem_map.2 k.1)]
theorem step_one (h : Micro.step μ a n u s = some (s1, e)) (k : μ.sets = [(l, x)]) (k' : μ.undef = []) : ∃ ld, s1.reg l = x.eval a n s.reg ld := by
  obtain ⟨ld, q⟩ := step_regs h; exact ⟨ld, by simp [q, k, k', setAll]⟩

theorem step_tag {c : E → Bool} {μ : Micro} {s t : State} (C : ∀ e ld, c e = true → e.eval a (a (.code (i + 1))) s.reg ld = e.eval b (b (.code (i + 1))) t.reg ld) (m : t.mem = s.mem) (f : firm c μ = true)
    (h : μ.step a (a (.code (i + 1))) u s = some (s1, e)) : ∃ t1 e', μ.step b (b (.code (i + 1))) u t = some (t1, e') ∧ t1.mem = s1.mem ∧ (e'.addr = e.addr ∧ e'.size = e.size ∧ e'.isStore = e.isStore) ∧
      (∀ x, s.reg x = t.reg x ∨ touches μ x = true → (∀ y ∈ μ.sets, y.1 = x → c y.2 = true) → s1.reg x = t1.reg x) ∧
      (∀ l, direct μ i = some l → ∃ j ∈ l, s1.rip = a (.code j) ∧ t1.rip = b (.code j)) ∧ (returns μ = true → s1.rip = s.reg (xLoc 30) ∧ t1.rip = t.reg (xLoc 30)) := by
  obtain ⟨acc, st, undef, leaks, req, next⟩ := μ
  obtain ⟨tr, tm, tp⟩ := t
  cases m
  simp only [firm, Bool.and_eq_true, List.all_eq_true] at f
  obtain ⟨⟨h1, h4⟩, h0⟩ := f
  have m (z : List E) (h : ∀ x ∈ z, c x = true) ld : z.map (E.eval b (b (.code (i + 1))) tr ld) = z.map (E.eval a (a (.code (i + 1))) s.reg ld) := List.map_congr_left fun x hx => (C x ld (h x hx)).symm
  unfold Micro.step at *
  obtain ⟨q, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  cases acc
  case' none => simp only [m _ h4] at q ⊢
  case' some x =>
    simp only [Option.all_some, Bool.and_eq_true, List.all_eq_true] at h1
    simp only [m _ h4, m _ h1.2, ← C _ _ h1.1] at q ⊢
  all_goals
    refine ⟨_, _, if_pos q, rfl, ⟨rfl, rfl, rfl⟩, fun x o k => ?_, fun l hl => ?_, fun r => ?_⟩
    · simp only [setAll_append]
      simp only [touches, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at o
      refine setAll_both id u u undef _ _ (fun _ _ _ => rfl) ?_
      by_cases z : x ∈ undef
      · exact .inr ⟨x, z, rfl⟩
      · exact .inl (setAll_both (·.1) _ _ st _ _ (fun e m w => C _ _ (k e m w)) (o.imp id (·.resolve_right z)))
    · unfold direct at hl; dsimp only at hl h0 ⊢
      split at hl <;> cases hl
      · exact ⟨_, .head _, rfl, rfl⟩
      · exact ⟨_, .head _, rfl, rfl⟩
      · simp only [← C _ _ h0]
        generalize E.eval a _ s.reg _ ‹E› = v
        by_cases z : v = 0
        exacts [⟨_, .head _, if_pos z, if_pos z⟩, ⟨_, .tail _ (.head _), if_neg z, if_neg z⟩]
    · cases eq_of_beq r; exact ⟨rfl, rfl⟩

theorem run_length : ∀ {n u s}, run env n u s = some (t, es) → es.length = n
  | 0, _, _, h => by cases h; rfl
  | _ + 1, _, _, h => by obtain ⟨_, _, _, _, b, rfl⟩ := run_succ h; exact congrArg (· + 1) (run_length b)
theorem run_take : ∀ {n m u s e1 es}, run env n u s = some (x, e1) → run env m u s = some (t, es) → n ≤ m → e1 = es.take n
  | 0, _, _, _, _, _, h, _, _ => by cases h; rfl
  | _ + 1, m + 1, _, _, _, _, h, h', l => by
    obtain ⟨_, _, _, a, b, rfl⟩ := run_succ h; obtain ⟨_, _, _, a', b', rfl⟩ := run_succ h'
    cases a.symm.trans a'; rw [List.take_succ_cons, ← run_take b b' (by omega)]
theorem run_cons (a : step env u s = some (s1, e)) (b : run env n v s1 = some (t, es)) : run env (n + 1) (fun | 0 => u | k + 1 => v k) s = some (t, e :: es) := by simp only [run, a, b]
theorem run_snoc : ∀ {n u s es}, run env n u s = some (x, es) → step env v x = some (t, e) → ∃ u', run env (n + 1) u' s = some (t, es ++ [e])
  | 0, _, _, _, h, k => by cases h; exact ⟨_, run_cons (v := fun _ => v) k rfl⟩
  | _ + 1, _, _, _, h, k => by obtain ⟨_, _, _, a, b, rfl⟩ := run_succ h; obtain ⟨_, c⟩ := run_snoc b k; exact ⟨_, run_cons a c⟩
/-- From a choice of the unspecified values for each step to one for the run -/
theorem adapt {α : Type} {a : α} {F : State → Prop} {Inv : State → α → Prop} (G : Gets env s fun t _ => F t) (i : Inv s a) (H : ∀ s a, Inv s a → ∃ u, ∀ s1 e, step env u s = some (s1, e) → ∃ b, Inv s1 b) : ∃ t b, F t ∧ Inv t b := by
  have H (z : State × α) : ∃ (u : Loc → W) (z' : State × α), Inv z.1 z.2 → ∀ s1 e, step env u z.1 = some (s1, e) → z'.1 = s1 ∧ Inv s1 z'.2 := by
    by_cases c : Inv z.1 z.2
    case neg => exact ⟨fun _ => 0, z, fun a => absurd a c⟩
    obtain ⟨u, q⟩ := H _ _ c
    cases d : step env u z.1 with
    | none => exact ⟨u, z, fun _ _ _ a => by rw [d] at a; cases a⟩
    | some r => obtain ⟨b, k⟩ := q _ _ d; exact ⟨u, (r.1, b), fun _ _ _ a => by rw [d] at a; cases a; exact ⟨rfl, k⟩⟩
  choose U N H using H
  suffices ∀ n (z : State × α) t es, Inv z.1 z.2 → run env n (fun k => U (N^[k] z)) z.1 = some (t, es) → ∃ b, Inv t b from
    let ⟨n, t, es, r, f⟩ := G _; let ⟨b, k⟩ := this n (s, a) t es i r; ⟨t, b, f, k⟩
  intro n
  induction n with
  | zero => intro z t es i r; cases r; exact ⟨_, i⟩
  | succ n ih => intro z t es i r; obtain ⟨_, _, _, x, y, -⟩ := run_succ r; obtain ⟨rfl, k⟩ := H z i _ _ x; exact ih (N z) _ _ k y
/-- Room for a second copy of the code -/
theorem elsewhere (sym : Sym → W) (small : p.code.length < 2 ^ 32) : ∃ sym', Inj p sym' ∧ (∀ j, sym' (.data j) = sym (.data j)) ∧ ∀ i < p.code.length, ∀ j < p.code.length, sym' (.code i) ≠ sym (.code j) := by
  obtain ⟨k, lt, free⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := (Finset.range p.code.length).image fun j => (sym (.code j)).toNat / 2 ^ 32) (t := Finset.range (2 ^ 32))
    (Nat.lt_of_le_of_lt Finset.card_image_le (by simpa only [Finset.card_range] using small))
  simp only [Finset.mem_range, Finset.mem_image, not_exists, not_and] at lt free
  refine ⟨fun | .code i => .ofNat 64 (k * 2 ^ 32 + i) | s => sym s, fun i a j b e => ?_, fun _ => rfl, fun i a j b e => free j b ?_⟩
  · have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
  · rw [← e]; simp only [BitVec.toNat_ofNat]; omega

/-! In a routine: the registers that may differ, and those that hold the address behind a call of the group g -/
structure Tag where
  stop : Nat
  dirty : List Loc
  pairs : List (Loc × Nat)
  deriving DecidableEq
structure Tags where
  ids : List Nat      -- 16 bits for each instruction, 512 in a number: the place in the table
  table : List (List Tag)      -- a tag for each way in which the instruction is called
  sites : List (Nat × List Nat)
def Tags.at (τ : Tags) (i : Nat) : List Tag := τ.table.getD (τ.ids.getD (i / 512) 0 >>> (16 * (i % 512)) % 65536) []
def Tags.behind (τ : Tags) (g : Nat) : List Nat := (τ.sites.lookup g).getD []
def Tags.starts (τ : Tags) (a b : Nat) : Bool := (τ.at (a + 1)).contains ⟨b, [], []⟩
/-- mov, which is orr with zero -/
def move (l : Loc) : E := .op .or (.c 0) (.reg l) (.c 0)
def Tags.flows (τ : Tags) (len : Nat) (μ : Micro) (i : Nat) (T : Tag) (j : Nat) : Bool := j < len && (τ.at j).any fun T' => T'.stop == T.stop &&
  T.dirty.all (fun l => T'.dirty.contains l || touches μ l) && μ.sets.all (fun y => T'.dirty.contains y.1 || clean (fun _ => false) false T.dirty y.2) &&
  T'.pairs.all fun y => !touches μ y.1 && T.pairs.contains y || μ.undef == [] && (μ.sets == [(y.1, .next)] && (τ.behind y.2).contains (i + 1) || T.pairs.any fun w => w.2 == y.2 && μ.sets == [(y.1, move w.1)])
def Tags.row (τ : Tags) (len : Nat) (μ : Micro) (i : Nat) (T : Tag) : Bool := firm (clean (fun _ => false) false T.dirty) μ &&
  match direct μ i with
  | some l => l.all (τ.flows len μ i T)
  | none => returns μ && (T.pairs.lookup (xLoc 30)).any fun g => (τ.behind g).all (τ.flows len μ i T)
structure Twin (τ : Tags) (a b : Sym → W) (i : Nat) (T : Tag) (s t : State) : Prop where
  tag : T ∈ τ.at i
  rip : s.rip = a (.code i) ∧ t.rip = b (.code i)
  mem : t.mem = s.mem
  off : Off T.dirty s.reg t.reg
  pairs : ∀ y ∈ T.pairs, ∃ m ∈ τ.behind y.2, s.reg y.1 = a (.code m) ∧ t.reg y.1 = b (.code m)

theorem Twin.step {τ : Tags} (D : ∀ j, a (.data j) = b (.data j)) (w : Twin τ a b i T s t) (k : τ.row len μ i T = true) (h : μ.step a (a (.code (i + 1))) u s = some (s1, e)) :
    ∃ t1 e' j T', μ.step b (b (.code (i + 1))) u t = some (t1, e') ∧ j < len ∧ T'.stop = T.stop ∧ Twin τ a b j T' s1 t1 := by
  simp only [Tags.row, Bool.and_eq_true] at k
  obtain ⟨t1, e', h', m, -, regs, dir, ret⟩ := step_tag (fun e ld => eval_clean (K := fun _ => false) (nx := false) ⟨nofun, D⟩ nofun w.off e ld) w.mem k.1 h
  obtain ⟨j, f, r⟩ : ∃ j, τ.flows len μ i T j = true ∧ s1.rip = a (.code j) ∧ t1.rip = b (.code j) := by
    have k := k.2
    split at k
    · obtain ⟨j, x, y⟩ := dir _ ‹_›; exact ⟨j, List.all_eq_true.1 k j x, y⟩
    · simp only [Bool.and_eq_true, Option.any_eq_true] at k
      obtain ⟨r, g, x, y⟩ := k
      obtain ⟨l1, l2, z, -⟩ := List.lookup_eq_some_iff.1 x
      obtain ⟨j, o, q⟩ := w.pairs (xLoc 30, g) (by simp [z])
      exact ⟨j, List.all_eq_true.1 y j o, (ret r).1.trans q.1, (ret r).2.trans q.2⟩
  simp only [Tags.flows, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem, Bool.not_eq_true', List.any_eq_true] at f
  obtain ⟨lt, T', x, ⟨⟨f1, f2⟩, f3⟩, f4⟩ := f
  refine ⟨t1, e', j, T', h', lt, f1, x, r, m, fun l n => regs l ?_ fun y o z => (f3 y o).resolve_left (z ▸ n), fun y o => ?_⟩
  · by_cases c : l ∈ T.dirty
    exacts [.inr ((f2 l c).resolve_left n), .inl (w.off l c)]
  rcases f4 y o with ⟨z, c⟩ | ⟨z, ⟨c, d⟩ | ⟨v, d, c, c'⟩⟩
  · rw [step_kept h z, step_kept h' z]; exact w.pairs y c
  · obtain ⟨_, p⟩ := step_one h c z; obtain ⟨_, q⟩ := step_one h' c z; exact ⟨_, d, p, q⟩
  · obtain ⟨_, p⟩ := step_one h c' z; obtain ⟨_, q⟩ := step_one h' c' z
    obtain ⟨m, o, x⟩ := w.pairs v d
    exact ⟨m, c ▸ o, by simpa [move, E.eval, E.c, E.reg, Src.eval, Op.eval, x.1] using p, by simpa [move, E.eval, E.c, E.reg, Src.eval, Op.eval, x.2] using q⟩

end Compose.Arm
