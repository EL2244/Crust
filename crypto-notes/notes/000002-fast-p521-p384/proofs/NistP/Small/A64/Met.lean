import NistP.Small.Served.A64
import Isa.RealizableSound
/-! # The premises of the statements on whole calls hold together -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym Isa.A64 Isa.Witness
set_option Elab.async false
set_option maxRecDepth 100000

theorem distinct_of : ∀ {l : List ℕ} {t : Trie Unit}, l.Nodup → (∀ k ∈ l, t.get k = none) → distinct l t = true
  | [], _, _, _ => rfl
  | k :: r, t, n, h => by
    simp only [distinct, Bool.and_eq_true, Option.isNone_iff_eq_none]
    refine ⟨h k (.head _), distinct_of (List.nodup_cons.1 n).2 fun j hj => ?_⟩
    rw [Trie.get_set, ite_eq_right fun (e : j = k) => (List.nodup_cons.1 n).1 (e ▸ hj)]; exact h j (.tail _ hj)

def row (b n : ℕ) : List ℕ := (List.range n).map fun k => 2 * (b + 1024 * k) + 1
def Below (b : ℕ) (l : List ℕ) : Prop := l.Nodup ∧ ∀ a ∈ l, a % 2 = 0 ∨ a % 2048 < 2 * b + 1

theorem Below.row {b n l} (h : Below b l) (hb : b < 1000) : Below (b + 1) (l ++ row b n) := by
  refine ⟨List.nodup_append.2 ⟨h.1, List.nodup_range.map fun x y e => by omega, fun a ha c hc e => ?_⟩, fun a ha => ?_⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
    have := h.2 a ha; omega
  · rcases List.mem_append.1 ha with ha | ha
    · have := h.2 a ha; omega
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha; omega

def regKeys : List ℕ := ([spLoc] ++ (aapcs 0).args ++ [ditLoc, xLoc 30] ++ (aapcs 0).saved).map (2 * ·)

theorem keys (g : Call) (dit : W) : ((g.pre (aapcs dit) 4).map (·.1)).map (·.key) =
    regKeys ++ row 5 g.prog.length ++ row 6 memoryWords ++ row 7 g.tables ++ row 8 (cellsOf g.in0) ++ row 9 (cellsOf g.in1) ++ row 10 (cellsOf g.out) := by
  have z (l : List ℕ) : (l.zipIdx.map fun e => 2 * (5 + 1024 * e.2) + 1) = row 5 l.length := by
    rw [row, List.range_eq_range', ← List.zipIdx_map_snd 0 l, List.map_map]; rfl
  simp only [Call.pre, Call.cells, List.map_append, List.map_map, Function.comp_def, Place.key, Nat.reduceAdd, z]
  rfl

theorem pre_base {g : Call} {dit e} (h : e ∈ g.pre (aapcs dit) 4) {b k} (c : e.1 = .cell b k) : 4 ≤ b := by
  simp only [Call.pre, Call.cells, List.mem_append, List.mem_cons, List.mem_map] at h
  rcases h with (((((((((rfl | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | rfl | ⟨x, hx, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩ <;>
    cases c <;> decide

/-- The text, with its four blocks of data, and the sizes of a call are moderate. -/
def loads (p : Program) : Bool := p.code.length < 2 ^ 32 && p.data.length == 4 && p.data.all fun d => 2 ^ 33 % d.align == 0 && d.size ≤ 2 ^ 32
def sized (g : Call) : Bool := (g.stack % 16 == 0 && g.stack ≤ 2 ^ 21) && g.prog.length ≤ 2 ^ 20 && g.tables ≤ 2 ^ 20 && g.in0 ≤ 2 ^ 20 && g.in1 ≤ 2 ^ 20 && g.out ≤ 2 ^ 20

theorem deep_sized (r : Run) : (deep r + 16 + 624) % 16 = 0 ∧ deep r + 16 + 624 ≤ 2097152 := by unfold deep; dsimp only; split_ifs <;> omega

/-- The text can be loaded, and addresses be found, so that for all inputs a state meets the premises of the call, also in the form with overlap. -/
def Met (p : Program) (dit : W) (g : Call) : Prop := ∀ c, g.opens (aapcs dit) p.data.length c → ∃ env β, Loaded env p ∧ Layout env p c β ∧
  (∀ l, Layout env p { c with regions := apartFrom l c.regions } β) ∧ ∀ x, ∃ s, c.Pre env p β x s

theorem met {p : Program} (n : loads p) {g : Call} (h : sized g) (dit : W) : Met p dit g := fun c o => by
  simp only [loads, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at n
  obtain ⟨⟨n, d⟩, t⟩ := n
  simp only [Call.opens, d, Bool.and_eq_true, beq_iff_eq] at o
  obtain ⟨⟨⟨⟨-, r⟩, a⟩, e⟩, -⟩ := o
  simp only [sized, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have al : g.aligns (aapcs dit) 4 = [(4, 16, 0), (6, 64, 0)] := by simp [Call.aligns, Call.above, aapcs, h.1.1.1.1.1.1]
  have k : realizable p c = true := by
    have b : Below 11 _ := ((((((show Below 5 regKeys from by constructor <;> decide).row (n := g.prog.length) (by decide)).row (n := memoryWords) (by decide)).row (n := g.tables) (by decide)).row
      (n := cellsOf g.in0) (by decide)).row (n := cellsOf g.in1) (by decide)).row (n := cellsOf g.out) (by decide)
    simp only [realizable, realizableParts, d, r, a, al, e, keys, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨n, by decide⟩, by simpa using t⟩, fun x hx => ?_⟩, fun x hx => ?_⟩, fun x hx => ?_⟩, distinct_of b.1 fun _ _ => by simp [Trie.empty, Trie.get, Trie.getR]⟩
    · have hx := (List.mem_filter.1 hx).1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Call.above, aapcs, memoryWords, Option.isNone_some, Bool.false_eq_true, ite_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    · revert x; decide +kernel
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      cases q : y.1
      exacts [rfl, decide_eq_true (pre_base hy q)]
  obtain ⟨env, β, l, L, s⟩ := realizable_met k
  have sub {l r} (m : r ∈ Contract.all { c with regions := apartFrom l c.regions } p) : r ∈ c.all p := List.mem_append.2 ((all_without.1 m).imp id (·.1))
  exact ⟨env, β, l, L, fun _ => ⟨L.1, fun r m => L.2 r (sub m), L.3, fun r m r' m' => L.4 r (sub m) r' (sub m')⟩, s⟩

def five : List (Field × Dump) := [(field384, Dumps.neon384), (field521, Dumps.neon521), (field384w, Dumps.words384), (field384s, Dumps.sve384), (field521s, Dumps.sve521)]

/-- STATUS: witness: `Loaded`, `Layout` and the precondition hold together for each call of `runsN`, `writtenN` and `wipesN`. -/
theorem calls_met : ∀ p ∈ [machine, base], ∀ x ∈ five, ∀ m dit cpu pace, let E := inMode x.2 m cpu pace
    (∀ i < 19, Met p dit (call p x.1 (E.run i))) ∧ (∀ i < 4, ∀ l ∈ E.pieces i, Met p dit (call p x.1 (writerRun E l.1))) ∧
      (∀ n ≤ x.2.form.size, Met p dit (call p x.1 (digestRun E n))) ∧ Met p dit (call p x.1 (wipeRun E)) := fun p hp x hx m dit cpu pace => by
  have a : [machine, base].all (fun p => loads p && frame p == 624) = true := by kernel_decide
  have b : five.all (fun x => (List.range 19).all (fun i => sized { x.2.run i with entry := 0, stack := 0 }) &&
    (List.range 4).all (fun i => (x.2.pieces i).all (·.1.length ≤ 2 ^ 20)) && x.2.form.size ≤ 66) = true := by kernel_decide
  have a := List.all_eq_true.1 a p hp
  have b := List.all_eq_true.1 b x hx
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at a b
  refine ⟨fun i hi => met a.1 ?_ _, fun i hi l hl => met a.1 ?_ _, fun n hn => met a.1 ?_ _, met a.1 ?_ _⟩
  · rw [show (inMode x.2 m cpu pace).run i = _ from run_with x.2 _ i]
    have := b.1.1 i hi
    simpa [sized, call, a.2, deep_sized] using this
  · have := b.1.2 i hi l hl
    simpa [sized, call, a.2, writerRun, deep_sized] using this
  · simp [sized, call, a.2, digestRun, deep_sized]; omega
  · simp [sized, call, a.2, wipeRun, deep_sized]

theorem known_flat (g : Call) {k v} (h : g.known.get k = some v) : ∀ b o, v ≠ .ptr b o := by
  have fold {α : Type} (f : α → ℕ) (w : α → Val) (hw : ∀ a b o, w a ≠ .ptr b o) : ∀ (l : List α) (t : Trie Val), (∀ k v, t.get k = some v → ∀ b o, v ≠ .ptr b o) →
      ∀ k v, (l.foldl (fun t e => t.set (f e) (w e)) t).get k = some v → ∀ b o, v ≠ .ptr b o := fun l => by
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun t h => ih _ fun k v e => by rw [Trie.get_set] at e; split at e; exacts [Option.some.inj e ▸ hw a, h k v e]
  exact fold (α := ℕ × ℕ) (·.1) (fun e => .inp e.2) (fun _ _ _ => nofun) _ _ (fold (α := ℕ × ℕ) (·.1) (fun e => .c (.ofNat 64 e.2)) (fun _ _ _ => nofun) _ _ fun k v e => by simp [Trie.empty, Trie.get, Trie.getR] at e) k v h

theorem pre_cases {g : Call} {dit e} (h : e ∈ g.pre (aapcs dit) 4) : e = (.reg (xLoc 3), .ptr 8 0) ∨ (∃ l v, e = (.reg l, v) ∧ l ≠ xLoc 3 ∧ ∀ o, v ≠ .ptr 8 o) ∨
    (∃ b k v, e = (.cell b k, v) ∧ b ≠ 8 ∧ ∀ b o, v ≠ .ptr b o) ∨ ∃ k i, e = (.cell 8 k, .inp i) := by
  have a : ∀ e ∈ (aapcs dit).args.zipIdx, e = (xLoc 3, 3) ∨ e.1 ≠ xLoc 3 ∧ e.2 ≠ 3 := show ∀ e ∈ (aapcs 0).args.zipIdx, e = (xLoc 3, 3) ∨ e.1 ≠ xLoc 3 ∧ e.2 ≠ 3 by decide
  have b : ∀ e ∈ (aapcs dit).saved.zipIdx, e.1 ≠ xLoc 3 := show ∀ e ∈ (aapcs 0).saved.zipIdx, e.1 ≠ xLoc 3 by decide
  simp only [Call.pre, Call.cells, List.mem_append, List.mem_cons, List.mem_map] at h
  rcases h with (((((((((rfl | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | rfl | ⟨x, hx, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩
  · exact .inr (.inl ⟨spLoc, _, rfl, by decide, fun _ e => by injection e; omega⟩)
  · rcases a x hx with rfl | ⟨u, v⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨_, _, rfl, u, fun _ e => by injection e; omega⟩)
  · cases List.mem_singleton.1 hx; exact .inr (.inl ⟨ditLoc, _, rfl, by decide, nofun⟩)
  · cases hx
  · exact .inr (.inl ⟨xLoc 30, _, rfl, by decide, nofun⟩)
  · exact .inr (.inl ⟨_, _, rfl, b x hx, nofun⟩)
  · exact .inr (.inr (.inl ⟨_, _, _, rfl, by decide, nofun⟩))
  · refine .inr (.inr (.inl ⟨_, _, _, rfl, by decide, ?_⟩))
    cases e : g.known.get x
    exacts [nofun, known_flat g e]
  · exact .inr (.inr (.inl ⟨_, _, _, rfl, by decide, nofun⟩))
  · exact .inr (.inr (.inr ⟨_, _, rfl⟩))
  · exact .inr (.inr (.inl ⟨_, _, _, rfl, by decide, nofun⟩))
  · exact .inr (.inr (.inl ⟨_, _, _, rfl, by decide, nofun⟩))

/-- The premises of `ValidOver` hold with in0 at the address of out. -/
def MetOver (p : Program) (dit : W) (g : Call) : Prop := ∀ c, g.opens (aapcs dit) p.data.length c → ∃ env β x s, Loaded env p ∧ β (p.data.length + 4) = β (p.data.length + 6) ∧
  Layout env p { c with regions := apartFrom [p.data.length + 6] c.regions } β ∧ Layout env p { c with regions := apartFrom [p.data.length + 4, p.data.length + 5] c.regions } β ∧ c.Pre env p β x s

theorem Met.over {p : Program} (d : p.data.length = 4) {g : Call} {dit} (h : Met p dit g) (pos : 0 < g.in0) (le : g.in0 ≤ g.out) : MetOver p dit g := fun c o => by
  obtain ⟨env, β, l, L, -, s⟩ := h c o
  obtain ⟨s, P⟩ := s []
  simp only [Call.opens, d, Bool.and_eq_true, beq_iff_eq] at o
  obtain ⟨⟨⟨⟨-, r⟩, a⟩, e⟩, -⟩ := o
  let γ (b : ℕ) : W := if b = 8 then β 10 else β b
  have low {j x} (e : p.data[j]? = some x) : j < 4 := d ▸ (List.getElem?_eq_some_iff.1 e).1
  have data {x} (m : x ∈ dataRegions 0 p.data) : x.base < 4 := by obtain ⟨i, _, e, rfl⟩ := Sym.dataRegions_mem m; simpa using low e
  have out : (⟨10, 0, g.out, true⟩ : Region) ∈ c.all p := List.mem_append_right _ (r ▸ List.mem_filter.2 ⟨by simp, by simp; omega⟩)
  have four {x} (m : x ∈ c.all p) (b : x.base = 8) : x = ⟨8, 0, g.in0, false⟩ := by
    have m := (List.mem_filter.1 (r ▸ (List.mem_append.1 m).resolve_left fun m => by have := data m; omega)).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases b
  have lay (k : List ℕ) (hk : 8 ∈ k ∨ 10 ∈ k) (hl : ∀ j ∈ k, 4 ≤ j) : Layout env p { c with regions := apartFrom k c.regions } γ := by
    have sub {x} (m : x ∈ Contract.all { c with regions := apartFrom k c.regions } p) : x ∈ c.all p ∧ x.base ∉ k := by
      rcases List.mem_append.1 m with m | m
      · exact ⟨List.mem_append_left _ m, fun q => by have := data m; have := hl _ q; omega⟩
      · exact (show x ∈ c.regions ∧ x.base ∉ k by simpa [apartFrom] using m).imp_left (List.mem_append_right _)
    refine ⟨fun j x e => by simpa only [γ, show j ≠ 8 by have := low e; omega, ite_false] using L.1 j x e, fun x m => ?_, fun x m => ?_, fun x m y n w ne => ?_⟩
    · by_cases b : x.base = 8
      · cases four (sub m).1 b; have := L.2 _ out; simp only [γ, ite_true] at *; omega
      · simp only [γ, b, ite_false]; exact L.2 _ (sub m).1
    · have b : x.1 ≠ 8 := by
        have m : x ∈ g.aligns (aapcs dit) 4 := a ▸ m
        simp only [Call.aligns, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl <;> simp
      simp only [γ, b, ite_false]; exact L.3 _ m
    · have b : x.base ≠ 8 := fun b => by cases four (sub m).1 b; cases w
      by_cases b' : y.base = 8
      · have six : x.base ≠ 10 := fun z => hk.elim (fun q => (sub n).2 (b' ▸ q)) fun q => (sub m).2 (z ▸ q)
        cases four (sub n).1 b'
        have := L.4 x (sub m).1 _ out w six
        simp only [γ, b, ite_true, ite_false] at *; omega
      · simp only [γ, b, b', ite_false]; exact L.4 x (sub m).1 y (sub n).1 w ne
  refine ⟨env, γ, [], { s with reg := fun q => if q = xLoc 3 then β 10 else s.reg q }, l, by simp [γ, d], by rw [d]; exact lay [10] (by simp) (by simp), by rw [d]; exact lay [8, 9] (by simp) (by simp),
    P.1, fun j x e o ho => by simpa only [addr, γ, show j ≠ 8 by have := low e; omega, ite_false] using P.2 j x e o ho, fun x hx => ?_⟩
  have old := P.3 x hx
  rcases pre_cases (e ▸ hx) with rfl | ⟨q, v, rfl, ne, np⟩ | ⟨b, k, v, rfl, ne, np⟩ | ⟨k, i, rfl⟩
  · simp [Place.Is, Val.Is, γ]
  · simp only [Place.Is, ne, ite_false] at old ⊢
    cases v with
    | ptr b o => simpa only [Val.Is, γ, show b ≠ 8 from fun z => np o (z ▸ rfl), ite_false] using old
    | _ => exact old
  · obtain ⟨w, i, z⟩ := old
    refine ⟨w, ?_, by simpa only [CellIs, addr, γ, ne, ite_false] using z⟩
    cases v with
    | ptr b o => exact absurd rfl (np b o)
    | _ => exact i
  · refine ⟨0, rfl, fun y m j hj has => ?_⟩
    cases four m has.1
    have lt : 8 * k + j < g.in0 := has.2.2
    obtain ⟨w, i, z⟩ := P.3 (.cell 10 k, .inp (g.atControl + 1 + memoryWords + k)) (by
      rw [e]; exact List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 (by unfold cellsOf; omega), rfl⟩))
    cases (i : w = 0)
    exact z _ out j hj ⟨rfl, Nat.zero_le _, by show 8 * k + j < g.out; omega⟩

/-- STATUS: witness: the premises of the calls on secrets also hold with the key at the address of the output. -/
theorem over_met : ∀ p ∈ [machine, base], ∀ x ∈ five, ∀ m dit cpu pace, ∀ i ∈ [0, 1, 2, 12], MetOver p dit (call p x.1 ((inMode x.2 m cpu pace).run i)) := fun p hp x hx m dit cpu pace i hi => by
  have a : [machine, base].all (·.data.length == 4) = true := by kernel_decide
  have b : five.all (fun x => [0, 1, 2, 12].all fun i => 0 < (x.2.run i).in0 && (x.2.run i).in0 ≤ (x.2.run i).out) = true := by kernel_decide
  have b := List.all_eq_true.1 (List.all_eq_true.1 b x hx) i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at b
  refine ((calls_met p hp x hx m dit cpu pace).1 i (by simp at hi; omega)).over (beq_iff_eq.1 (List.all_eq_true.1 a p hp)) ?_ ?_ <;>
    rw [show (inMode x.2 m cpu pace).run i = _ from run_with x.2 _ i]
  exacts [b.1, b.2]

/-- STATUS: the programs on keys and nonces are the four marked secret, the words CPU, PACE and MODE lie among the constants, and no program is empty. -/
theorem secret_four : ∀ x ∈ five, (List.range 19).filter (fun i => (x.2.run i).secret) = [0, 1, 2, 12] ∧ 129 < x.2.constants.length ∧ ∀ i < 19, (x.2.run i).prog ≠ [] := by
  have : five.all (fun x => (List.range 19).filter (fun i => (x.2.run i).secret) == [0, 1, 2, 12] && 129 < x.2.constants.length && (List.range 19).all fun i => (x.2.run i).prog != []) = true := by kernel_decide
  simpa only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, List.mem_range, and_assoc] using this

end NistP.Small.A64
