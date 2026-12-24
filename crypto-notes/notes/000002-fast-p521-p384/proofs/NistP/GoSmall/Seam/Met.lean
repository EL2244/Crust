import NistP.GoSmall.Seam.Glue
import NistP.GoSmall.Seam.Placed
import NistP.GoSmall.Seam.Sane
/-! # Calls can be laid out -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Classical

variable {F : Forms} {C : Curve} {h : Pair C F} {lanes : Bool} {T : Target} {k : Call} {s : St (impl h lanes)} {e : Entry} {gs : List Given} {N M : ℕ} {pos base : ℕ → ℕ}

theorem text_met (P : Placed gs N M pos base) (X : ∃ X, Serving T e.package X) (z : Sized s.env gs) (slices : ∀ g ∈ gs, g.pointer → ∀ n ∈ g.length s.env, g.off + g.unit * n = g.bytes s.env) (r) :
    ∃ o, ∀ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), Φ k s = o → RunsText T Φ k s e gs r := by
  obtain ⟨X, hX⟩ := X
  obtain ⟨w, hw, -⟩ := words_of P s.mem fun _ => 0
  let D := e.program.data
  let block (n : ℕ) (f : ℕ → UInt8) : Edge.Block := ⟨Array.ofFn (n := n) fun o => .byte (f o), true, 8, none⟩
  let m : Edge.Mem := (D.map fun d => (⟨(d.2.flatMap Edge.Init.cells).toArray, false, d.1, none⟩ : Edge.Block)).toArray ++
    (block (8 * M) (fun o => .ofNat (w (o / 8) >>> (8 * (o % 8)))) :: gs.map fun g => block (g.bytes s.env) (byteAt (g.elements s.env) g.unit)).toArray
  have m0 : m[D.length]? = some (block (8 * M) fun o => .ofNat (w (o / 8) >>> (8 * (o % 8)))) := by
    simp only [m]; rw [Array.getElem?_append_right (by simp)]; simp
  have m1 {i : ℕ} {g : Given} (x : gs[i]? = some g) : m[D.length + 1 + i]? = some (block (g.bytes s.env) (byteAt (g.elements s.env) g.unit)) := by
    simp only [m]; rw [Array.getElem?_append_right (by simp; omega)]
    simp [show D.length + 1 + i - D.length = i + 1 by omega, x]
  have at' {b n : ℕ} {f : ℕ → UInt8} {o : ℕ} (x : m[b]? = some (block n f)) (l : o < n) : held m (b, o) = some (f o) := by simp [held, Edge.Mem.cell, x, block, l]
  have lay := laid_of (μ := held m) P z (D.length, 0) (fun i => (D.length + 1 + i, 0)) w (fun _ => 0)
    (fun i => if gs[i]?.any (·.data) then (gs[i]?.map (·.bytes s.env)).getD 0 else 8 * base i + (gs[i]?.map (·.bytes s.env)).getD 0) hw
    (fun o ho => by have := at' (f := fun o => .ofNat (w (o / 8) >>> (8 * (o % 8)))) m0 ho; simpa only [At.plus, Nat.zero_add] using this) fun i g x _ => ⟨fun o ho => by simpa [At.plus] using at' (m1 x) ho, .inl (by dsimp only; omega), fun j _ _ _ ne => .inl (by dsimp only; omega)⟩
  generalize hL : (⟨N, _, _, _, _⟩ : Lay) = L at lay
  refine ⟨if x : ∃ y : Edge.Val × Edge.Mem, Edge.Ran e.program X (key e.decl.name e.static []) (passed s.env gs L) m y.1 y.2 then
    some (after s gs (held x.choose.2) L (r.map (·, .num (x.choose.1.nat.getD 0))).toList) else none, fun Φ o => ⟨X, m, L, hX, fun g d x => ?_, lay, fun i g x p => ?_, fun v m' y _ => ?_⟩⟩
  · have : g < D.length := (List.getElem?_eq_some_iff.1 x).1
    simp only [m]; rw [Array.getElem?_append_left (by simpa using this)]; simp [D, x]
  · have u := P.unit g (List.mem_of_getElem? x)
    have sl := slices g (List.mem_of_getElem? x) p
    subst hL
    by_cases q : g.data <;> simp only [x, Option.any_some, q, Bool.false_eq_true, if_true, if_false, Option.map_some, Option.getD_some, At.plus]
    · refine ⟨?_, fun _ => by simp [Edge.Mem.opened, m1 x, block], fun n hn => by have := sl n hn; omega⟩
      rcases u with u | u | u | u <;> simp [Edge.Mem.ok, m1 x, block, Edge.Block.aligned, u]
    · have := P.ends i g x p q
      have size : g.bytes s.env = g.size.getD 0 := by
        have : g.elements s.env = [] := by unfold Given.data Given.pointer Given.elements at *; split <;> simp_all
        simp [Given.bytes, this]
      refine ⟨?_, fun _ => by simp [Edge.Mem.opened, m0, block], fun n hn => by have := sl n hn; omega⟩
      rcases u with u | u | u | u <;> simp [Edge.Mem.ok, m0, block, Edge.Block.aligned, u] <;> omega
  · have x : ∃ y : Edge.Val × Edge.Mem, Edge.Ran e.program X (key e.decl.name e.static []) (passed s.env gs L) m y.1 y.2 := ⟨(v, m'), y⟩
    obtain ⟨_, a⟩ := x.choose_spec
    obtain ⟨_, b⟩ := y
    have := a.symm.trans b
    simp only [Option.some.injEq, Prod.mk.injEq, Except.ok.injEq, Edge.State.mk.injEq] at this
    rw [o, dif_pos x, this.1, this.2.2.1]

theorem code_met (P : Placed gs N M pos base) (small : M ≤ 2 ^ 45 ∧ gs.length ≤ 2 ^ 8) (ok : sane e.code) (label : (e.code.labels.lookup ("Lgo_" ++ e.decl.name.toLower)).isSome)
    (z : Sized s.env gs) (room : ∀ g ∈ gs, g.pointer → g.bytes s.env ≤ 2 ^ 40)
    (fixed : ∀ t l, e.decl.params.head?.map (·.2) = some (.ptr (.struct t l)) → (∃ g, gs[0]? = some g ∧ ¬ g.data) ∧
      ∀ x ∈ T.fixed, T.fixed.lookup x.1 = some x.2 ∧ base 0 + x.1 < M ∧ ∀ i < N, pos i ≠ base 0 + x.1) :
    ∃ o, ∀ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), Φ k s = o → RunsCode T Φ k s e gs := by
  obtain ⟨w, hw, hf⟩ := words_of P s.mem fun x => ((T.fixed.lookup (x - base 0)).getD 0).toNat
  obtain ⟨env, H⟩ := enter_met ok
  obtain ⟨entry, label⟩ := Option.isSome_iff_exists.1 label
  let L : Lay := ⟨N, fun i => At.plus (0, 2 ^ 50) (8 * pos i), fun i => if gs[i]?.any (·.data) then (0, 2 ^ 51 + 2 ^ 41 * i) else At.plus (0, 2 ^ 50) (8 * base i), fun _ => 0, fun _ => 2 ^ 40⟩
  let f (a : ℕ) : UInt8 := if a < 2 ^ 51 then .ofNat (w ((a - 2 ^ 50) / 8) >>> (8 * ((a - 2 ^ 50) % 8)))
    else (gs[(a - 2 ^ 51) / 2 ^ 41]?.map fun g => byteAt (g.elements s.env) g.unit ((a - 2 ^ 51) % 2 ^ 41)).getD 0
  have few : (stacked (Function.update s.env 999 (.num 0)) gs L).length ≤ 3 * gs.length := by
    have (l : List (Given × ℕ)) : (l.flatMap fun (g, i) => if g.pointer then BitVec.ofNat 64 ((L.object i).2 + g.off) :: ((g.length (Function.update s.env 999 (.num 0))).map fun n => [.ofNat 64 n, .ofNat 64 (L.high i)]).getD [] else [.ofNat 64 (g.word (Function.update s.env 999 (.num 0)))]).length ≤ 3 * l.length := by
      induction l with
      | nil => simp
      | cons x l ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
        split
        · cases x.1.length (Function.update s.env 999 (.num 0)) <;> simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, List.length_cons, List.length_nil] <;> omega
        · simp only [List.length_cons, List.length_nil]; omega
    simpa [stacked] using this gs.zipIdx
  obtain ⟨σ, hσ, enter⟩ := H T.arm _ entry label (stacked (Function.update s.env 999 (.num 0)) gs L) (fun a => (f a).toBitVec) (by omega)
  have see (a) (x : 2 ^ 50 ≤ a) (y : a < 2 ^ 64) : seen σ.mem (0, a) = some (f a) := by simp only [seen, y, and_self, if_true, hσ a x y]
  have cells (o) (ho : o < 8 * M) : seen σ.mem (At.plus (0, 2 ^ 50) o) = some (.ofNat (w (o / 8) >>> (8 * (o % 8)))) := by
    rw [At.plus, see _ (by omega) (by omega)]; simp only [f]; rw [if_pos (by omega), Nat.add_sub_cancel_left]
  have ptr {g : Given} (q : g.data) : g.pointer := by simp only [Given.data, Bool.and_eq_true] at q; exact q.1
  have idx {i : ℕ} {g : Given} (x : gs[i]? = some g) : i < 2 ^ 8 := by have := (List.getElem?_eq_some_iff.1 x).1; omega
  have lay : Laid s.mem s.env gs (seen σ.mem) L := laid_of P z (0, 2 ^ 50) (fun i => (0, 2 ^ 51 + 2 ^ 41 * i)) w _ _ hw cells fun i g x q => by
    have := room g (List.mem_of_getElem? x) (ptr q); have := idx x
    refine ⟨fun o ho => ?_, by unfold Apart; dsimp only; omega, fun j g' y q' ne => ?_⟩
    · rw [At.plus, see _ (by dsimp only; omega) (by dsimp only; omega)]; simp only [f]
      rw [if_neg (by omega), show (2 ^ 51 + 2 ^ 41 * i + o - 2 ^ 51) / 2 ^ 41 = i by omega, show (2 ^ 51 + 2 ^ 41 * i + o - 2 ^ 51) % 2 ^ 41 = o by omega, x]; rfl
    · have := room g' (List.mem_of_getElem? y) (ptr q'); unfold Apart; dsimp only; omega
  have place {i : ℕ} {g : Given} (x : gs[i]? = some g) (p : g.pointer) : (L.object i).1 = 0 ∧ 2 ^ 50 ≤ (L.object i).2 ∧ (L.object i).2 + g.bytes s.env ≤ 2 ^ 63 ∧ (L.object i).2 % 8 = 0 ∧ (g.data → 2 ^ 51 ≤ (L.object i).2) := by
    have := room g (List.mem_of_getElem? x) p; have := idx x
    by_cases q : g.data <;> simp only [L, x, Option.any_some, q, Bool.false_eq_true, if_true, if_false, At.plus, true_and, forall_const, false_imp_iff, and_true]
    · omega
    · have := P.ends i g x p q; omega
  have E := enter (fun a n => (∃ i < L.count, a = L.cell i ∧ n = 8) ∨ ∃ i g, gs[i]? = some g ∧ g.data ∧ a = L.object i ∧ n = g.bytes s.env)
    (fun a n => ∃ i g, gs[i]? = some g ∧ g.runs ≠ [] ∧ a = L.object i ∧ n = g.bytes s.env) (by
      rintro a n ((⟨i, hi, rfl, rfl⟩ | ⟨i, g, x, q, rfl, rfl⟩) | ⟨i, g, x, q, rfl, rfl⟩)
      · have := P.top i hi; simp only [L, At.plus, true_and]; omega
      · have := place x (ptr q); omega
      · have := place x (by_contra fun c => q (data_runs fun y => c y.1)); omega)
  refine ⟨if x : ∃ σ', Returns T.arm env (fun _ _ => 0) (Own s.env gs L) (fun _ => True) σ σ' then some (after s gs (seen x.choose.mem) L []) else none,
    fun Φ o => ⟨env, fun _ _ => 0, σ, L, 0, lay, E, fun i g x p => ?_, fun t l y x hx => ?_, fun σ' y => ?_⟩⟩
  · have := place x p; rcases P.unit g (List.mem_of_getElem? x) with u | u | u | u <;> rw [u] <;> omega
  · obtain ⟨⟨g, a, b⟩, c⟩ := fixed t l y
    obtain ⟨c1, c2, c3⟩ := c x hx
    have o0 : (L.object 0).plus (8 * x.1) = At.plus (0, 2 ^ 50) (8 * (base 0 + x.1)) := by simp only [L, a, Option.any_some, b, Bool.false_eq_true, if_false, At.plus]; congr 1; omega
    rw [o0]
    refine ⟨fun j v q k hk => ?_, fun i g' q d => ?_⟩
    · match j, q with
      | 0, q =>
        cases q
        rw [show (At.plus (0, 2 ^ 50) (8 * (base 0 + x.1))).plus (8 * 0 + k) = At.plus (0, 2 ^ 50) (8 * (base 0 + x.1) + k) by simp only [At.plus]; congr 1; omega, cells _ (by omega),
          show (8 * (base 0 + x.1) + k) / 8 = base 0 + x.1 by omega, show (8 * (base 0 + x.1) + k) % 8 = k by omega, hf _ c3, Nat.add_sub_cancel_left, c1]; rfl
    · have := (place q (ptr d)).2.2.2.2 d; unfold Apart At.plus; dsimp only; omega
  · have x : ∃ σ', Returns T.arm env (fun _ _ => 0) (Own s.env gs L) (fun _ => True) σ σ' := ⟨σ', y.any⟩
    rw [o, dif_pos x, Returns.unique E x.choose_spec y]

/-- The first half of Crosses, from what holds whenever the arguments can be handed over. -/
theorem executes_met (H : e.package ∈ T.packages → e.decl ∈ e.package.funcs → ∀ p gs r, F.prims.lookup k.name = some p → bind F.name e.package e.decl e.static p k = some (gs, r) → Sized s.env gs →
      ∃ o, ∀ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), Φ k s = o →
        if e.decl.body = .none then e.code ∈ T.texts → (∀ g ∈ gs, g.pointer → g.bytes s.env ≤ 2 ^ 40) → RunsCode T Φ k s e gs else RunsText T Φ k s e gs r) :
    ∃ o, ∀ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), Φ k s = o → Executes T Φ k s e := by
  by_cases x : e.package ∈ T.packages ∧ e.decl ∈ e.package.funcs ∧ ∃ p gs r, F.prims.lookup k.name = some p ∧ bind F.name e.package e.decl e.static p k = some (gs, r) ∧ Sized s.env gs
  · obtain ⟨a, b, p, gs, r, c, d, z⟩ := x
    obtain ⟨o, ho⟩ := H a b p gs r c d z
    refine ⟨o, fun Φ q _ _ p' gs' r' c' d' _ => ?_⟩
    cases c.symm.trans c'; cases d.symm.trans d'; exact ho Φ q
  · exact ⟨none, fun _ _ a b p gs r c d z => absurd ⟨a, b, p, gs, r, c, d, z⟩ x⟩

end NistP.GoSmall.Seam
