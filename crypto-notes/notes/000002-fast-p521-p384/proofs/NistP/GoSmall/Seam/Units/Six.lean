import NistP.GoSmall.Seam.Units.Core
import NistP.GoSmall.Seam.Met
import NistP.GoSmall.Asm.SixesMain
import NistP.GoSmall.Trace.Link.Sizes
/-! # The units of words384 run as their plans say -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link
variable {F : Forms} {C : Curve} {h : Pair C F} {lanes : Bool}

def spanned (low high a : ℕ) : Given := { content := .cells [(0, low, high - low)], size := some (8 * (high - low)), off := 8 * (a - low) }
def counts (ns : List ℕ) : List Given := ns.map fun (n : ℕ) => { content := .word 64 (.int n) }

theorem give_counts {k} : ∀ ns : List ℕ, giveAll k (ns.map fun _ => .int 64 true) (ns.map fun (n : ℕ) => .int n) = some (counts ns)
  | [] => rfl
  | _ :: ns => (congrArg (Option.map _) (give_counts ns) : _)
theorem give_six {k low high} {ns : List ℕ} (sp : span k = some (low, high)) : ∀ cs : List ℕ,
    giveAll k (cs.map (fun _ => .ptr (.array 6 (.int 64 false))) ++ ns.map fun _ => .int 64 true) (cs.map .cell ++ ns.map fun (n : ℕ) => .int n) = some (cs.map (spanned low high) ++ counts ns)
  | [] => give_counts ns
  | c :: cs => by
    have g (r) : give true k (.ptr (.array 6 (.int 64 false))) (.ptr (.array 6 (.int 64 false))) (.cell c :: r) = some (spanned low high c, r) := by
      show (match span k with | some (low, high) => _ | none => _) = _
      rw [sp]; rfl
    simp only [List.map_cons, List.cons_append, giveAll, g, Option.bind_some, give_six sp cs, Option.map_some]

def isCell : Trace.Arg → Bool | .cell _ => true | _ => false
def cellOf : Trace.Arg → ℕ | .cell a => a | _ => 0
theorem cells_of : ∀ l : List Trace.Arg, l.takeWhile isCell = ((l.takeWhile isCell).map cellOf).map .cell
  | [] => rfl
  | x :: l => by cases x <;> simp only [List.takeWhile, isCell, cellOf, List.map_cons, List.map_nil, ← cells_of l]
theorem word_call {l x} (e : wordCall l = some x) : ∃ cs rest ns, l = cs.map .cell ++ rest ∧ cs ≠ [] ∧ (∀ y r, rest = y :: r → isCell y = false) ∧ Trace.numbers rest = some ns ∧
    x = (cs.foldl min (cs.headD 0), cs.map (· - cs.foldl min (cs.headD 0)), ns) := by
  have i : (fun x : Trace.Arg => x matches .cell _) = isCell := funext fun x => by cases x <;> rfl
  replace e : (let ptrs := (l.takeWhile isCell).map cellOf; let low := ptrs.foldl min (ptrs.headD 0)
      if ptrs = [] then none else (Trace.numbers (l.dropWhile isCell)).map (low, ptrs.map (· - low), ·)) = some x := by rw [← i]; exact e
  simp only [Option.ite_none_left_eq_some, Option.map_eq_some_iff] at e
  obtain ⟨ne, ns, nm, rfl⟩ := e
  refine ⟨_, _, ns, by rw [← cells_of, List.takeWhile_append_dropWhile], ne, fun y r z => ?_, nm, rfl⟩
  simpa only [z, List.head_cons] using List.head_dropWhile_not isCell (l := l) (z ▸ nofun)
theorem ints_of : ∀ {l : List Trace.Arg} {ns}, Trace.numbers l = some ns → (∀ x ∈ l, ¬ x matches .const _) → l = ns.map fun (n : ℕ) => .int n
  | [], ns, e, _ => by cases e; rfl
  | x :: l, ns, e, c => by
    simp only [Trace.numbers, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨n, e, r, e', rfl⟩ := e
    rw [ints_of (l := l) e' fun y hy => c y (.tail _ hy)]
    have := c x (.head _)
    split at e <;> simp_all

theorem reach_le {t : Task} {n} (b : ∀ i ∈ t.written ++ t.sources, i < n) : t.reach ≤ n := by
  unfold Task.reach
  generalize t.written ++ t.sources = l at b
  induction l with
  | nil => simp
  | cons a l ih => exact max_le (b a (.head _)) (ih fun i hi => b i (.tail _ hi))

theorem six_lt {a i n} (m : i ∈ (sixAt a).cells) (b : a + 6 ≤ n) : i < n := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m; have := List.mem_range.1 hj; omega
theorem each_lt {d n N} {f : ℕ → Elem} (b : d + 6 * n ≤ N) (s : ∀ j < n, ∀ x ∈ (f j).srcs, ∃ a, x = sixAt a ∧ a + 6 ≤ N) :
    ∀ i ∈ Task.written { lanes := (List.range n).map fun i => (sixAt (d + 6 * i), f i) } ++ Task.sources { lanes := (List.range n).map fun i => (sixAt (d + 6 * i), f i) }, i < N := by
  simp only [Task.written, Task.sources, List.nil_append, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  rintro i (⟨_, ⟨j, hj, rfl⟩, m⟩ | ⟨x, ⟨_, ⟨j, hj, rfl⟩, hx⟩, m⟩)
  · exact six_lt m (by omega)
  · obtain ⟨a, rfl, l⟩ := s j hj x hx; exact six_lt m l
theorem chain_lt {c N junk} {ins outs : List Src} (j : ∀ i ∈ junk, i < N) (s : ∀ x ∈ ins ++ outs, ∃ a, x = sixAt a ∧ a + 6 ≤ N) :
    ∀ i ∈ Task.written { lanes := outs.zipIdx.map fun x => (x.1, Elem.chain c ins x.2), junk } ++ Task.sources { lanes := outs.zipIdx.map fun x => (x.1, Elem.chain c ins x.2), junk }, i < N := by
  simp only [Task.written, Task.sources, List.mem_append, List.mem_flatMap, List.mem_map]
  rintro i ((m | ⟨_, ⟨x, hx, rfl⟩, m⟩) | ⟨x, ⟨_, ⟨y, -, rfl⟩, hx⟩, m⟩)
  · exact j i m
  · obtain ⟨a, e, l⟩ := s x.1 (List.mem_append_right _ (List.fst_mem_of_mem_zipIdx hx)); exact six_lt (e ▸ m) l
  · obtain ⟨a, rfl, l⟩ := s x (List.mem_append_left _ hx); exact six_lt m l
theorem run_lt {a n N} (b : a + 6 * n ≤ N) : ∀ x ∈ (List.range n).map fun i => sixAt (a + 6 * i), ∃ a, x = sixAt a ∧ a + 6 ≤ N := fun x hx => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx; have := List.mem_range.1 hj; exact ⟨_, rfl, by omega⟩

theorem word_beside {u p n t} (e : wordTask u p n = some t) : t.beside = [] := by
  unfold wordTask at e
  dsimp only at e
  split at e <;> (try split_ifs at e) <;> cases e <;> rfl

/-- The declaration and the span of a call. -/
theorem six_call {name} {cs ns : List ℕ} {f t} (e : wordTask name (cs.map (· - cs.foldl min (cs.headD 0))) ns = some t) (small : ∀ x ∈ cs ++ ns, x < 2 ^ 32) :
    ∃ d ∈ A64.package.funcs, ∃ high, d.name = name ∧ d.body = .none ∧ d.receiver = [] ∧ d.results = [] ∧
      d.params.map (·.2) = cs.map (fun _ => .ptr (.array 6 (.int 64 false))) ++ ns.map (fun _ => .int 64 true) ∧
      span ⟨name, cs.map .cell ++ ns.map fun (n : ℕ) => .int n, f, 0⟩ = some (cs.foldl min (cs.headD 0), high) ∧ (high < 2 ^ 36 ∧ cs.foldl min (cs.headD 0) < high ∧ cs ≠ [] ∧
      (∀ c ∈ cs, cs.foldl min (cs.headD 0) ≤ c) ∧ cs.length + ns.length ≤ 5) ∧ ∀ i ∈ t.written ++ t.sources, i < high - cs.foldl min (cs.headD 0) := by
  have fin {d : Decl} (i) (m : A64.package.funcs[i]? = some d) : d ∈ A64.package.funcs := List.mem_of_getElem? m
  match cs, ns with
  | [d, a, b], [n, k] =>
    simp only [wordTask, List.map] at e
    obtain ⟨⟨rfl, x⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    refine ⟨_, fin 13 rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, by simp at small ⊢; omega, each_lt (by simp; omega) fun j hj y hy => ?_⟩
    have := Nat.mod_lt j x.2.1
    simp only [Elem.srcs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> exact ⟨_, rfl, by simp; omega⟩
  | [d, a], [n] =>
    simp only [wordTask, List.map] at e
    obtain ⟨⟨rfl, x⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    refine ⟨_, fin 14 rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, by simp at small ⊢; omega, each_lt (by simp; omega) fun j hj y hy => ?_⟩
    simp only [Elem.srcs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> exact ⟨_, rfl, by simp; omega⟩
  | [d], [n] =>
    simp only [wordTask, List.map] at e
    obtain ⟨⟨rfl, x⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    refine ⟨_, fin 17 rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, by simp at small ⊢; omega, chain_lt (fun i hi => ?_) fun y hy => ?_⟩
    · simp at hi ⊢; omega
    · rcases List.mem_append.1 hy with hy | hy <;> exact run_lt (by simp) y hy
  | [d, a, b], [n] =>
    simp only [wordTask, List.map] at e
    split at e
    · subst_vars
      obtain ⟨x, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
      refine ⟨_, fin 18 rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, by simp at small ⊢; omega, chain_lt (fun i hi => ?_) fun y hy => ?_⟩
      · simp at hi ⊢; omega
      · simp only [List.mem_append] at hy
        rcases hy with ((hy | hy) | hy) | hy <;> exact run_lt (by simp; omega) y hy
    · obtain ⟨⟨rfl | rfl, x⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
      all_goals
        first | refine ⟨_, fin 15 rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, by simp at small ⊢; omega, each_lt (by simp; omega) fun j hj y hy => ?_⟩
              | refine ⟨_, fin 16 rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, by simp at small ⊢; omega, each_lt (by simp; omega) fun j hj y hy => ?_⟩
        simp [Elem.srcs] at hy
        rcases hy with rfl | rfl <;> exact ⟨_, rfl, by simp; omega⟩
  | [], _ | [_], [] | [_], _ :: _ :: _ | [_, _], [] | [_, _], _ :: _ :: _ | [_, _, _], [] | [_, _, _], _ :: _ :: _ :: _ | _ :: _ :: _ :: _ :: _, _ => simp [wordTask] at e

theorem stacked_six {env} {L : Lay} {low high w} {ns : List ℕ} : ∀ {cs : List ℕ} {i}, (∀ j < cs.length, (L.object (i + j)).2 = w) →
    ((cs.map (spanned low high) ++ counts ns).zipIdx i).flatMap (fun (g, i) => if g.pointer then BitVec.ofNat 64 ((L.object i).2 + g.off) :: ((g.length env).map fun n => [BitVec.ofNat 64 n, .ofNat 64 (L.high i)]).getD [] else [.ofNat 64 (g.word env)]) =
      (cs.map (· - low)).map (fun i => BitVec.ofNat 64 w + .ofNat 64 (8 * i)) ++ ns.map (.ofNat 64)
  | [], i, _ => by
    induction ns generalizing i with
    | nil => rfl
    | cons n ns ih =>
      simp only [counts, List.map_nil, List.nil_append, List.map_cons, List.zipIdx_cons, List.flatMap_cons] at ih ⊢
      rw [ih (i := i + 1) nofun]
      refine congrArg (· :: _) (BitVec.eq_of_toNat_eq ?_)
      simp only [Given.word, BitVec.toNat_ofNat]; omega
  | c :: cs, i, o => by
    simp only [List.map_cons, List.cons_append, List.zipIdx_cons, List.flatMap_cons]
    rw [stacked_six (i := i + 1) fun j hj => by rw [Nat.add_assoc, Nat.add_comm 1]; exact o (j + 1) (by simpa using hj), ← BitVec.ofNat_add, ← o 0 (by simp)]; rfl

/-- On arm64, a call of a unit on words runs as its plan says. -/
theorem crosses_six {arm b k P u ptrs nums} (e : plan C.toParams F lanes sizes k = some P) (td : tidy arm k) (r : P.rel = .six u ptrs nums) : Crosses h lanes (target arm b) k P := by
  obtain ⟨rfl, mem, hv, -⟩ : u = k.name ∧ u ∈ wordUnits ∧ F.heaviest = 1 ∧ (wordTask u ptrs nums).isSome := by have := Tie.own_theorems e; rwa [r] at this
  have nv : k.name ∉ F.vec.names := fun n => by
    unfold plan at e; simp only [n, if_true, vector] at e
    repeat' split at e
    all_goals first | (cases e; done) | (cases e; cases r) | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e; casesm* ∃ _, _, _ ∧ _; subst_vars; cases r)
  unfold plan at e
  simp only [nv, mem, if_true, if_false, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨⟨k0, -⟩, x, wc, t, wt, rfl⟩ := e
  cases r
  obtain ⟨name, args, f, n⟩ := k
  dsimp only at k0 mem wt wc nv; subst k0
  obtain ⟨cs, rest, ns, rfl, ne, y0, nm, rfl⟩ := word_call wc
  have ar : armed ⟨name, cs.map .cell ++ rest, f, 0⟩ := by
    have c : ["scanThree", "mulWords", "sqrWords", "addWords", "subWords", "doubleWords", "stepsWords"].contains name := List.contains_iff_mem.2 (.tail _ mem)
    match rest, cs with
    | _, [] => exact absurd rfl ne
    | _, _ :: _ :: _ :: _ :: _ => exact c
    | [], [_] | [], [_, _] | [], [_, _, _] => cases nm; simp [wordTask] at wt
    | y :: _, [_] | y :: _, [_, _] | y :: _, [_, _, _] => cases y <;> first | exact c | cases y0 _ _ rfl
  cases arm
  · exact absurd ar (by simp [tidy_armed td])
  show Crosses h lanes (arm64 b) _ _
  have noc : ∀ x ∈ rest, ¬ x matches .const _ := fun x hx => by
    have := List.all_eq_true.1 (tidy_counted td ar) x (List.mem_append_right _ hx)
    cases x <;> simp_all
  obtain rfl := ints_of nm noc
  have small : ∀ x ∈ cs ++ ns, x < 2 ^ 32 := fun x hx => by
    have := tidy_small td
    simp only [vast, List.any_eq_true, not_exists, not_and] at this
    rcases List.mem_append.1 hx with m | m
    · simpa [Nat.ble_eq] using this (.cell x) (List.mem_append_left _ (List.mem_map_of_mem m))
    · have := this (.int (.ofNat x)) (List.mem_append_right _ (List.mem_map.2 ⟨x, m, rfl⟩)); simpa [Nat.ble_eq] using this
  dsimp only at wt ⊢
  obtain ⟨d, dm, high, rfl, body, rc, rs, ps, sp, ⟨hi, lt, -, low', few⟩, inside⟩ := six_call (f := f) wt small
  generalize cs.foldl min (cs.headD 0) = low at *
  obtain ⟨rfl, V, -, rfl⟩ : C = P384 ∧ ∃ V, Link.Fine V ∧ F = forms384 V := by rcases h with c | ⟨-, _, _, rfl⟩; exacts [c, nomatch hv]
  let gs := cs.map (spanned low high) ++ counts ns
  obtain ⟨p, prim, p1, p2, p3⟩ : ∃ p, (forms384 V).prims.lookup d.name = some p ∧ p.written = [] ∧ p.result = "" ∧ p.over = none := by
    have : ∀ u ∈ wordUnits, (((forms384 {}).prims.take 40).lookup u).any fun p => p.written = [] ∧ p.result = "" ∧ p.over = none := by decide +kernel
    obtain ⟨p, e, x⟩ := (Option.any_eq_true _ _).1 (this _ mem)
    exact ⟨p, by rw [show (forms384 V).prims = (forms384 {}).prims.take 40 ++ (forms384 V).prims.drop 40 from rfl, List.lookup_append, e]; rfl, of_decide_eq_true x⟩
  have bd := bind_unit (c := (forms384 V).name) (P := A64.package) (p := p) (k := ⟨d.name, cs.map .cell ++ ns.map fun (n : ℕ) => .int n, f, 0⟩) body rc rs rfl p1 p2 p3 rfl (ps ▸ give_six sp cs)
  have kinds : ∀ g ∈ gs, g.unit = 8 ∧ g.back = none ∧ g.data = false ∧ (g.pointer → g.runs = [(0, low, high - low)] ∧ g.size = some (8 * (high - low))) := fun g hg => by
    rcases List.mem_append.1 hg with m | m <;> obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    exacts [⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, ⟨rfl, rfl, rfl, nofun⟩]
  have label : (Asm.armv8.labels.lookup ("Lgo_" ++ d.name.toLower)).isSome := by revert mem; generalize d.name = u; revert u; decide +kernel
  refine ⟨fun _ => ⟨A64.package, d, none, [], [], Asm.armv8⟩, fun s => executes_met fun _ _ p' gs' r hp hb z => ?_, fun R Q sh known a ι ν s Φ _ _ X _ => ?_⟩
  · cases prim.symm.trans hp; cases bd.symm.trans hb
    obtain ⟨base, pl⟩ := placed_flat (gs := gs) (N := high) (fun g hg => by simp [(kinds g hg).1]) fun g hg p _ => ⟨low, Given.flat_one ((kinds g hg).2.2.2 p).1 ((kinds g hg).2.2.2 p).2 (by omega)⟩
    obtain ⟨o, ho⟩ := code_met (h := h) (T := arm64 b) (k := ⟨d.name, cs.map .cell ++ ns.map fun (n : ℕ) => .int n, f, 0⟩) (s := s) (e := ⟨A64.package, d, none, [], [], Asm.armv8⟩) pl ⟨by omega, by simp [gs, counts]; omega⟩
      (texts_sane true b _ (.head _)) label z (fun g hg p => by simp [Given.bytes, ((kinds g hg).2.2.2 p).2]; omega) fun t l e => by
        rw [← List.head?_map, ps] at e
        match cs with
        | [] => exact absurd rfl ne
        | _ :: _ => cases e
    exact ⟨o, fun Φ q => by rw [if_pos body]; exact fun _ _ => ho Φ q⟩
  have X := X (by simp [arm64]) dm _ _ _ prim bd fun g hg p => by simp [(kinds g hg).2.2.1] at p
  rw [if_pos body] at X
  obtain ⟨env, u, σ, L, pace, A, E, -, -, fin⟩ := X (.head _) fun g hg p => by simp [Given.bytes, ((kinds g hg).2.2.2 p).2]; omega
  have at' (j) (hj : j < cs.length) : gs[j]? = some (spanned low high cs[j]) := by simp [gs, List.getElem?_append_left, hj]
  have c0 : 0 < cs.length := List.length_pos_iff.2 ne
  have run (j) (hj : j < cs.length) := A.runs j _ (at' j hj) (0, low, high - low) (.head _)
  simp only [At.plus, Nat.zero_add] at run
  set w := (L.object 0).2
  have cnt : high ≤ L.count := by have := (run 0 c0).1; omega
  have cell (i) (hi : i < high - low) : (L.cell (low + i)).2 = w + 8 * i := congrArg (·.2) ((run 0 c0).2 i hi)
  have same (j) (hj : j < cs.length) : (L.object (0 + j)).2 = w := by
    have := congrArg (·.2) (((run j hj).2 0 (by omega)).symm.trans ((run 0 c0).2 0 (by omega))); simpa using this
  obtain ⟨entry, le, T, S⟩ := Asm.Arm.wordUnits_ok E.loaded _ mem
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := E.stack
  have ch : ∃ i g, gs[i]? = some g ∧ g.runs ≠ [] ∧ L.object 0 = L.object i ∧ 8 * (high - low) = g.bytes s.env := ⟨0, _, at' 0 c0, nofun, rfl, rfl⟩
  have o := r4 _ _ (.inr ch)
  have rl := reach_le inside
  have st : stacked (Function.update s.env 999 (.num pace)) (cs.map (spanned low high) ++ counts ns) L = _ := stacked_six same
  have gv := E.given
  have o1 := o.1
  rw [st] at r2 o gv
  simp only [arm64, if_true, room, Apart, o1, ne_eq, not_true, false_or] at r1 r2 r3 o r5 gv
  have wn : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have s32 : σ.reg A64.spLoc - 32 = .ofNat 64 ((σ.reg A64.spLoc).toNat - 32) := sub_nat _ (b := 32) (by omega)
  obtain ⟨n, σ', rn, back, made, fr, tc⟩ := S _ _ t (.ofNat 64 w) σ u wt ⟨by obtain ⟨n, h1, h2⟩ := E.rip; cases le.symm.trans h1; exact h2, gv,
    constants_two (constants_mono (r6 _ _ ch) le_rfl (by omega) (by omega)) (s32 ▸ constants_mono r5 (by omega) (by omega) (by omega)), ⟨by omega, r2, by omega⟩,
    by rw [s32]; simp only [Asm.Apart, wn, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (a := _ - _) (by omega)]; omega, r3⟩
  have wr (i) (hi : i ∈ t.written) : i < high - low := inside i (List.mem_append_left _ hi)
  have sum (i) : BitVec.ofNat 64 w + .ofNat 64 (8 * i) = .ofNat 64 (w + 8 * i) := (BitVec.ofNat_add ..).symm
  have out := fin σ' (E.returns (A := Asm.framedArm) rfl (by decide) rn (fun x hx => E.touch (A := Asm.framedArm) rfl (by decide) (by rw [st]; simp; omega) (size := high - low) (fun i hi => by
    rcases hi with (hi | hi | ⟨z, hz, -⟩) | hi
    exacts [wr i hi, inside i (List.mem_append_right _ hi), (nomatch word_beside wt ▸ hz), nomatch hi]) ⟨0, _, at' 0 c0, nofun, Prod.ext o1.symm rfl, rfl⟩ (tc x hx)) back fun x => (fr x).imp_right (Or.imp id fun ⟨i, hi, y⟩ => by
    have := wr i hi
    have := among_nat (by omega) (sum i ▸ y)
    exact ⟨0, _, at' 0 c0, .inl ⟨_, .head _, x.toNat - w, by dsimp only; omega, Prod.ext o1.symm (by simp only [At.plus]; omega)⟩⟩))
  have both (i) (hi : i < high - low) := A.both (m' := σ'.mem) (c := low + i) (by omega) (cell i hi) []
  refine ⟨_, [], out, fun t' e' _ => ?_, fun a j1 j2 => ?_, rfl, nofun, fun i _ => congrFun (after_env (fun g hg => (kinds g hg).2.1) _) i⟩
  · cases wt.symm.trans e'
    refine ⟨_, _, ?_, ?_, made⟩
    · simp only [List.map_cons, List.map_nil, In.read, List.map_map, List.cons.injEq, and_true]
      exact List.map_congr_left fun i hi => (both i (inside i (List.mem_append_right _ hi))).1.symm
    · simp only [List.append_nil, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      simp only [Function.comp, List.map_map]
      exact List.map_congr_left fun i hi => (both i (wr i (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, hi⟩)))).2.symm
  · refine A.stays (low := (σ.reg A64.spLoc).toNat - 32) (n := 24) (S := fun c => ∃ i ∈ t.written, c = low + i) (by omega) (fun c hc => ?_) (fun x => ?_) [] a ?_
    · have := (r4 _ _ (.inl (.inl ⟨c, hc, rfl, rfl⟩))).2.2
      simp only [arm64, if_true, room, Apart] at this ⊢; omega
    · refine (fr x).imp_right (Or.imp (s32 ▸ id) fun ⟨i, hi, y⟩ => ⟨low + i, by have := wr i hi; omega, ⟨i, hi, rfl⟩, ?_⟩)
      rw [cell i (wr i hi), ← sum]; exact y
    · rintro ⟨i, hi, rfl⟩
      rcases List.mem_append.1 hi with m | m
      · exact j1 (List.mem_map_of_mem m)
      · obtain ⟨x, hx, m⟩ := List.mem_flatMap.1 m
        exact j2 (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hx, List.mem_map_of_mem m⟩)

end NistP.GoSmall.Seam
