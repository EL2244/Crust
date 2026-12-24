import NistP.GoSmall.Seam.Units.Space
/-! # The units on a space of elements -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link
variable {F : Forms} {C : Curve} {h : Pair C F} {T : Target}

/-- What is used of a field and its target. -/
structure Ready (T : Target) (F : Forms) (p : ℕ) (ty : Words.T) (text : Isa.Core.Program) (abi : String → Asm.Abi) (P : Package) : Prop where
  served : Served F.vec p text abi
  code : text ∈ T.texts ∧ sane text
  package : P ∈ T.packages
  beside : F.vec.aside ≤ F.vec.size ∧ (∀ u, ∀ x ∈ (abi u).fixed, x.1 < F.vec.size) ∧ ∀ u l t, F.vec.task u (fun _ => 0) l = some t → ∀ r ∈ t.beside, r.1 + r.2 ≤ F.vec.size
  abi : ∀ u, (abi u).a64 = T.arm ∧ (abi u).below ≤ room ∧ ((abi u).guard → !T.arm) ∧ ∀ x ∈ (abi u).fixed, x ∈ T.fixed ∧ ∃ t l, ty = .ptr (.struct t l)
  fixed : ∀ t l, ty = .ptr (.struct t l) → F.vec.aside = 186 ∧ ∃ x, T.fixed = [(186, x)]
  size : F.vec.size ≤ 2 ^ 16
  space : ∀ k σ r, ¬ vast k → grouped k → F.vec.space k.args = some (σ, r) → ∃ g, give true k ty ty k.args = some (g, r) ∧ Spaced F.vec σ g
  prims : ∀ u ∈ F.vec.units ++ ["scan"], (F.prims.lookup (u ++ F.vec.suffix)).any (fun p => p.written = [] ∧ p.result = "" ∧ p.over = none) ∧ (text.labels.lookup ("Lgo_" ++ (u ++ F.vec.suffix).toLower)).isSome
  decls : ∀ u ∈ F.vec.units, ∃ d ∈ P.funcs, d.name = u ++ F.vec.suffix ∧ d.body = .none ∧ d.receiver = [] ∧ d.results = [] ∧ ∃ ts : List Bool, d.params.map (·.2) = ty :: ts.map (.int 64) ∧ ts.length ≤ 16 ∧
    ∀ l t, F.vec.task u (fun _ => 0) l = some t → l.length = ts.length

def wordGiven (x : Trace.Arg) : Given := { content := .word 64 x }

theorem giveAll_words {k} : ∀ {ts : List Bool} {r : List Trace.Arg}, r.length = ts.length → (∀ x ∈ r, x matches .int _ | .const _ | .dat _) → giveAll k (ts.map (.int 64)) r = some (r.map wordGiven)
  | [], [], _, _ => rfl
  | t :: ts, x :: r, l, a => by
    have := giveAll_words (k := k) (ts := ts) (r := r) (by simpa using l) fun y hy => a y (.tail _ hy)
    have ax := a x (.head _)
    have e : give true k (.int 64 t) (.int 64 t) (x :: r) = some (wordGiven x, r) := by cases x <;> first | rfl | cases ax
    simp only [List.map_cons, giveAll, e, Option.bind_some, this, Option.map_some]

theorem numbers_words (env) : ∀ {r : List Trace.Arg} {l : List ℕ}, Trace.numbers r = some l → r.length = l.length ∧ (∀ x ∈ r, x matches .int _ | .const _ | .dat _) ∧ r.map (fun x => BitVec.ofNat 64 ((wordGiven x).word env)) = l.map (.ofNat 64)
  | [], l, e => by cases e; simp
  | x :: r, l, e => by
    simp only [Trace.numbers, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨n, a, l', b, rfl⟩ := e
    obtain ⟨c, d, f⟩ := numbers_words env (r := r) b
    refine ⟨by simp [c], List.forall_mem_cons.2 ⟨by split at a <;> first | rfl | (cases a), d⟩, ?_⟩
    rw [List.map_cons, List.map_cons, f]; congr 1
    refine BitVec.eq_of_toNat_eq ?_
    split at a <;> cases a <;> simp [wordGiven, Given.word, value, Data.number]; omega

theorem given_words {V : Vector} (f : Link.Fine V) (env) {u r l} (e : V.given u r = some l) : r.length = l.length ∧ (∀ x ∈ r, x matches .int _ | .const _ | .dat _) ∧
    ∃ l', r.map (fun x => BitVec.ofNat 64 ((wordGiven x).word env)) = l'.map (.ofNat 64) ∧ ∀ known, V.task u known l' = V.task u known l := by
  unfold Vector.given at e
  split at e
  · split at e; swap; · cases e
    rename_i m x
    obtain ⟨q, rfl⟩ : ∃ q, r = q ++ [.dat 999] := ⟨r.dropLast, (List.dropLast_append_getLast? _ x).symm⟩
    rw [List.dropLast_concat, Trace.numbers, List.mapM_append] at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.some.injEq, Option.bind_some, exists_eq_left'] at e
    obtain ⟨l0, a, rfl⟩ := e
    obtain ⟨c, d, g⟩ := numbers_words env (r := q) a
    refine ⟨by simp [c], by simpa [or_imp, forall_and] using d, l0 ++ [(wordGiven (.dat 999)).word env], by simp [g], fun known => f.paced u m known l0 _ (Nat.mod_lt _ (by omega))⟩
  · obtain ⟨c, d, g⟩ := numbers_words env e
    exact ⟨c, d, l, g, fun _ => rfl⟩

theorem stacked_words (env L) : ∀ (r : List Trace.Arg) (i), ((r.map wordGiven).zipIdx i).flatMap (fun (g, i) =>
      if g.pointer then BitVec.ofNat 64 ((Lay.object L i).2 + g.off) :: ((g.length env).map fun n => [.ofNat 64 n, .ofNat 64 (L.high i)]).getD [] else [.ofNat 64 (g.word env)]) = r.map fun x => BitVec.ofNat 64 ((wordGiven x).word env)
  | [], _ => rfl
  | x :: r, i => by rw [List.map_cons, List.zipIdx_cons, List.flatMap_cons, stacked_words env L r]; rfl

variable {s : St (impl h true)} {L : Lay} {m : Isa.Core.Mem} {σ g gs}

/-- The words of the space are the cells. -/
theorem Spaced.word (S : Spaced F.vec σ g) (A : Laid s.mem s.env (g :: gs) (seen m) L) {i} (hi : inSpace F.vec i) :
    σ i < L.count ∧ (L.cell (σ i)).2 = (L.object 0).2 + 8 * i ∧ (L.object 0).1 = 0 ∧ ∀ x, Asm.Among (.ofNat 64 (L.object 0).2 + .ofNat 64 (8 * i)) 8 x → Own s.env (g :: gs) L (0, x.toNat) := by
  obtain ⟨q, hq, t, ht, a, b⟩ := S.at' i hi
  obtain ⟨c, d⟩ := A.runs 0 g rfl q hq
  have lt : σ i < L.count := by omega
  have e : L.cell (σ i) = (L.object 0).plus (8 * i) := by rw [a, d t ht, b]
  have ⟨z, w, _⟩ := A.spot lt
  rw [e] at z w
  refine ⟨lt, by rw [e]; rfl, z, fun x hx => ⟨0, g, rfl, .inl ⟨q, hq, 8 * t + (x.toNat - ((L.object 0).2 + 8 * i)), ?_, ?_⟩⟩⟩ <;>
    have := among_nat w (BitVec.ofNat_add .. ▸ hx) <;> simp only [At.plus] at *
  · omega
  · exact Prod.ext z.symm (by dsimp only; omega)

/-- After a run that writes words of the space only. -/
theorem Spaced.ends (S : Spaced F.vec σ g) {Φ k e} {env u} {a a' : Isa.Core.State} {args n ev kept changed may} {A : Asm.Abi} {wr : List ℕ} (R : Laid s.mem s.env (g :: gs) (seen a.mem) L)
    (E : Enter T.arm env e k args kept changed a) (kp : ∀ i < L.count, kept (L.cell i) 8) (ar : A.a64 = T.arm) (lo : A.below ≤ room) (r : Isa.Core.run env n u a = some (a', ev)) (tc : ∀ x ∈ ev, may x) (b : A.Back a a') (w : ∀ i ∈ wr, inSpace F.vec i)
    (M : ∀ x, a'.mem x = a.mem x ∨ Asm.Among (a.reg A.sp - .ofNat 64 A.below) A.own x ∨ ∃ i ∈ wr, Asm.Among (.ofNat 64 (L.object 0).2 + .ofNat 64 (8 * i)) 8 x)
    (fin : Returns T.arm env u (Own s.env (g :: gs) L) may a a' → Φ = some (after s (g :: gs) (seen a'.mem) L [])) :
    Φ = some (after s (g :: gs) (seen a'.mem) L []) ∧ ∀ c, c ∉ wr.map σ → (after s (g :: gs) (seen a'.mem) L []).mem c = s.mem c := by
  have ret := E.returns ar lo r tc b fun x => (M x).imp_right (Or.imp_right fun ⟨i, hi, y⟩ => (S.word R (w i hi)).2.2.2 x y)
  obtain ⟨r1, r2, -, r4, -⟩ := E.stack
  have sp : A.sp = if T.arm then A64.spLoc else 4 := by rw [Asm.Abi.sp, ar]
  rw [← sp] at r1 r2 r4
  refine ⟨fin ret, R.stays (low := (a.reg A.sp).toNat - A.below) (n := A.own) (by unfold Asm.Abi.own; omega) (fun c hc => ?_) (fun x => (M x).imp_right (Or.imp (fun y => by rwa [sub_nat _ (by omega)] at y) fun ⟨i, hi, y⟩ => ?_)) _⟩
  · have := (r4 _ _ (.inl (kp c hc))).2.2
    unfold Apart Asm.Abi.own at *; dsimp only at *; omega
  · have ⟨x1, x2, _⟩ := S.word R (w i hi)
    exact ⟨σ i, x1, List.mem_map_of_mem hi, by rw [x2, BitVec.ofNat_add]; exact y⟩

theorem Ready.met {p ty text abi P} (R : Ready T F p ty text abi P) (S : Spaced F.vec σ g) {d : Decl} {k ts} (pa : d.params.map (·.2) = ty :: ts) (nb : d.body = .none) (lb : (text.labels.lookup ("Lgo_" ++ d.name.toLower)).isSome)
    (d' : ∀ g' ∈ gs, (g'.unit = 8 ∨ g'.unit = 2) ∧ (g'.pointer → g'.data)) (n : gs.length < 2 ^ 8) (b : ∀ q, F.prims.lookup k.name = some q → bind F.name P d none q k = some (g :: gs, none)) (s : St (impl h true)) :
    ∃ o, ∀ Φ : Call → St (impl h true) → Option (St (impl h true)), Φ k s = o → Executes T Φ k s { package := P, decl := d, code := text } := by
  refine executes_met fun _ _ q gs' r hq hb z => ?_
  cases (b q hq).symm.trans hb
  by_cases rm : ∀ g' ∈ g :: gs, g'.pointer → g'.bytes s.env ≤ 2 ^ 40; swap
  · exact ⟨none, fun _ _ => by rw [if_pos nb]; exact fun _ c => absurd c rm⟩
  obtain ⟨N, M, pos, base, pl, sm, fx⟩ := S.placed gs d'
  obtain ⟨o, ho⟩ := code_met (T := T) (k := k) (s := s) (e := { package := P, decl := d, code := text }) pl ⟨sm, by simp; omega⟩ R.code.2 lb z rm fun t l c => by
    have c : ty = .ptr (.struct t l) := by rw [← List.head?_map, pa] at c; exact Option.some.inj c
    obtain ⟨a, x, f⟩ := R.fixed t l c
    obtain ⟨_, -, rfl⟩ := S.cells
    exact ⟨⟨_, rfl, by simp [Given.data]⟩, by simpa [f] using fx a⟩
  exact ⟨o, fun Φ c => by rw [if_pos nb]; exact fun _ _ => ho Φ c⟩

theorem Ready.entry {p ty text abi P} (R : Ready T F p ty text abi P) (S : Spaced F.vec σ g) {d : Decl} {ts u entry env args kept} {a : Isa.Core.State} (pa : d.params.map (·.2) = ty :: ts)
    (E : Enter T.arm env text d.name (.ofNat 64 (L.object 0).2 :: args) kept (fun a n => ∃ i g', (g :: gs)[i]? = some g' ∧ g'.runs ≠ [] ∧ a = L.object i ∧ n = g'.bytes s.env) a)
    (al : ∀ i g', (g :: gs)[i]? = some g' → g'.pointer → (L.object i).2 % g'.unit = 0)
    (fx : ∀ t l, d.params.head?.map (·.2) = some (.ptr (.struct t l)) → ∀ x ∈ T.fixed, Lies (seen a.mem) ((L.object 0).plus (8 * x.1)) 8 [x.2.toNat] ∧
      ∀ i g', (g :: gs)[i]? = some g' → g'.data → Apart (L.object i) (g'.bytes s.env) ((L.object 0).plus (8 * x.1)) 8)
    (at' : text.labels.lookup ("Lgo_" ++ d.name.toLower) = some entry) : (abi u).Entry env text entry F.vec.size (.ofNat 64 (L.object 0).2) args a := by
  obtain ⟨l, ln, rfl⟩ := S.cells
  have c := E.stack.2.2.2.1 _ _ (.inr ⟨0, _, rfl, ln, rfl, rfl⟩)
  obtain ⟨a1, a2, a3, a4⟩ := R.abi u
  refine E.abi a1 a2 a3 rfl at' ⟨0, _, rfl, ln, Prod.ext c.1.symm rfl, rfl⟩ (al 0 _ rfl rfl) fun x hx => ?_
  obtain ⟨y, t, l, e⟩ := a4 x hx
  have := ((fx t l (by rw [← List.head?_map, pa, e]; rfl) x y).1.word (i := 0) rfl)
  rw [word_nat] at this ⊢
  simpa [At.plus] using this

theorem Spaced.stored (S : Spaced F.vec σ g) {arm env p name args kept} {a : Isa.Core.State}
    (E : Enter arm env p name args kept (fun a n => ∃ i g', (g :: gs)[i]? = some g' ∧ g'.runs ≠ [] ∧ a = L.object i ∧ n = g'.bytes s.env) a) :
    ∃ i g', (g :: gs)[i]? = some g' ∧ g'.runs ≠ [] ∧ (0, (L.object 0).2) = L.object i ∧ 8 * F.vec.size = g'.bytes s.env := by
  obtain ⟨l, ln, rfl⟩ := S.cells
  exact ⟨0, _, rfl, ln, Prod.ext (E.stack.2.2.2.1 _ _ (.inr ⟨0, _, rfl, ln, rfl, rfl⟩)).1.symm rfl, rfl⟩

theorem crosses_unit {ty text abi P} (R : Ready T F C.p ty text abi P) {k : Call} {r u l t} (td : tidy T.arm k) (k0 : k.count = 0) (e1 : F.vec.space k.args = some (σ, r)) (hu : u ∈ F.vec.units) (n : k.name = u ++ F.vec.suffix)
    (e3 : F.vec.given u r = some l) (e4 : F.vec.task u (fun _ => 0) l = some t) :
    Crosses h true T k ⟨.unit u l, [.cells (t.sources.map σ)], t.lanes.map (·.1.cells.map σ), 0, t.junk.map σ⟩ := by
  obtain ⟨g, hg, S⟩ := R.space k σ r (tidy_small td) (tidy_grouped td) e1
  obtain ⟨d, hd, dn, nb, dr, dz, ts, pa, t16, ar⟩ := R.decls u hu
  obtain ⟨pr, lb⟩ := R.prims u (List.mem_append_left _ hu)
  obtain ⟨w1, w2, -⟩ := given_words h.fine (fun _ => .num 0) e3
  have b (q) (hq : F.prims.lookup k.name = some q) : bind F.name P d none q k = some (g :: r.map wordGiven, none) := by
    simp only [← n, hq, Option.any_some, decide_eq_true_eq] at pr
    exact bind_unit nb dr dz (dn.trans n.symm) pr.1 pr.2.1 pr.2.2 k0 (by rw [pa, giveAll, hg, Option.bind_some, giveAll_words (w1.trans (ar l t e4)) w2]; rfl)
  refine ⟨fun _ => { package := P, decl := d, code := text }, R.met S pa nb (dn ▸ lb) (by simp [wordGiven, Given.pointer]) (by have := ar l t e4; simp; omega) b, fun _ _ _ _ _ _ _ s Φ _ _ X _ => ?_⟩
  obtain ⟨q, hq, -⟩ := (Option.any_eq_true ..).1 pr
  have X := X R.package hd q _ _ (n ▸ hq) (b q (n ▸ hq)) (by obtain ⟨_, -, rfl⟩ := S.cells; simp [wordGiven, Given.data, Given.pointer])
  rw [if_pos nb] at X
  obtain ⟨env, u', a, L, pace, A, E, al, fx, fin⟩ := X R.code.1 (by obtain ⟨_, -, rfl⟩ := S.cells; have := R.size; simp [wordGiven, Given.pointer, Given.bytes]; omega)
  obtain ⟨-, -, l', w3, same⟩ := given_words h.fine (Function.update s.env 999 (.num pace)) e3
  have st : stacked (Function.update s.env 999 (.num pace)) (g :: r.map wordGiven) L = .ofNat 64 (L.object 0).2 :: l'.map (.ofNat 64) := by
    obtain ⟨_, -, rfl⟩ := S.cells
    rw [stacked, List.zipIdx_cons, List.flatMap_cons, stacked_words, w3]; rfl
  rw [st] at E fin
  obtain ⟨entry, at', Tr, perf⟩ := (R.served env E.loaded).1 u hu
  obtain ⟨n', a', run, back, does, M, tc⟩ := perf l' t _ a u' ((same _).trans e4) (R.entry S pa E al fx (dn ▸ at'))
  have ins := h.fine.inside.1 u l t e4
  obtain ⟨a1, a2, -⟩ := R.abi u
  obtain ⟨φ, rest⟩ := S.ends A E (fun i hi => .inl ⟨i, hi, rfl, rfl⟩) a1 a2 run (fun x hx => E.touch a1 a2 (by simp) (size := F.vec.size) (fun i hi => by
    have := R.beside.1
    rcases hi with (hi | hi | ⟨z, hz, y⟩) | hi
    · have := ins i (List.mem_append_left _ hi); omega
    · have := ins i (List.mem_append_right _ hi); omega
    · have := R.beside.2.2 u l t e4 z hz; omega
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hi; exact R.beside.2.1 _ z hz) (S.stored E) (tc x hx)) back (fun i hi => ins i (List.mem_append_left _ hi)) M (fin a')
  have both {i} (hi : inSpace F.vec i) := A.both (m' := a'.mem) (S.word A hi).1 (S.word A hi).2.1 []
  refine ⟨_, [], φ, fun t' e' _ => ?_, fun c c1 c2 => rest c fun x => ?_, k0.symm, nofun, fun i _ => congrFun (after_env (by obtain ⟨_, -, rfl⟩ := S.cells; simp [wordGiven]) _) i⟩
  · cases e4.symm.trans e'
    refine ⟨Asm.word a.mem _, Asm.word a'.mem _, ?_, ?_, fun known t' c => does known t' ((same _).trans c)⟩
    · simp only [List.map_cons, List.map_nil, In.read, List.map_map]
      exact congrArg (fun x => [x]) (List.map_congr_left fun i hi => (both (ins i (List.mem_append_right _ hi))).1.symm)
    · simp only [List.append_nil, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      simp only [Function.comp, List.map_map]
      exact List.map_congr_left fun i hi => (both (ins i (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, hi⟩))))).2.symm
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 x
    rcases List.mem_append.1 hi with j | j
    · exact c1 (List.mem_map_of_mem j)
    · obtain ⟨y, hy, j⟩ := List.mem_flatMap.1 j
      exact c2 (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hy, List.mem_map_of_mem j⟩)

end NistP.GoSmall.Seam
