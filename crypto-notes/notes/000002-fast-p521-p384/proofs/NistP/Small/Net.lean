import NistP.Small.Meaning
import NistP.SmallBase.Trace.Tie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! # The checker of Check/Net.lean is sound -/
namespace NistP.Small
open Isa (W Calls Fn Stmt)
open NistP.SmallBase NistP.SmallBase.Trace
variable {p : ℕ} (X : Format p) (D : Ideal) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod p) (σ : ℕ → W)

def evalFields (l : List (ℕ × DT)) : List (ℕ × List ℕ) := l.map fun f => (f.1, f.2.eval D ι ρ)

def Fact.Holds : Fact → Prop
  | .elem c l q => X.rep c (l.map (·.eval σ)) (q.eval ρ)
  | .data k l d => X.has k (l.map (·.eval σ)) (d.eval D ι ρ)
  | .fields a l => Fields (a.eval σ).toNat (evalFields D ι ρ l)

def Net.Ok (s : Net) : Prop := ∀ i, ∀ f ∈ (s.facts.get i).getD [], f.Holds X D ι ρ σ
def Met (l : List (String × List DT)) : Prop := ∀ x ∈ l, D.pre x.1 (x.2.map (·.eval D ι ρ))
def valueOf : Poly ⊕ DT → ZMod p × List ℕ
  | .inl q => (q.eval ρ, [(q.eval ρ).val])
  | .inr d => (0, d.eval D ι ρ)

variable {X D ι ρ σ}

theorem Net.Ok.add {s : Net} (h : s.Ok X D ι ρ σ) {f : Fact} (hf : f.Holds X D ι ρ σ) : (s.add f).Ok X D ι ρ σ := by
  intro i g hg
  simp only [Net.add, Isa.Sym.Trie.get_set] at hg
  split at hg
  · exact (List.mem_cons.1 hg).elim (· ▸ hf) (h _ g)
  · exact h i g hg

theorem Net.Ok.adds : ∀ {l : List Fact} {s : Net}, s.Ok X D ι ρ σ → (∀ f ∈ l, f.Holds X D ι ρ σ) → (l.foldl Net.add s).Ok X D ι ρ σ
  | [], _, h, _ => h
  | a :: l, s, h, k => Net.Ok.adds (l := l) (s := s.add a) (h.add (k _ List.mem_cons_self)) fun f hf => k f (List.mem_cons_of_mem _ hf)

theorem needs_adds : ∀ (l : List Fact) (s : Net), (l.foldl Net.add s).needs = s.needs
  | [], _ => rfl
  | _ :: l, _ => needs_adds l _

theorem Net.Ok.near {s : Net} (h : s.Ok X D ι ρ σ) {l f} (hf : f ∈ s.near l) : f.Holds X D ι ρ σ := by
  unfold Net.near at hf
  split at hf
  · exact h _ _ hf
  · cases hf

theorem number_trim : ∀ l : List Node, number ((trim l).map (·.eval σ)) = number (l.map (·.eval σ))
  | [] => rfl
  | a :: r => by
    have := number_trim r
    rw [trim]
    split
    · rename_i e
      rw [e] at this
      split
      · rename_i z; subst z; simp only [List.map_cons, number, ← this]; rfl
      · simp [number, ← this]
    · simp only [List.map_cons, number, this]

theorem constant_number : ∀ {l : List Node} {n}, constant l = some n → n = number (l.map (·.eval σ))
  | [], _, e => by cases e; rfl
  | .c v :: r, _, e => by
    simp only [constant, Option.map_eq_some_iff] at e
    obtain ⟨k, h, rfl⟩ := e
    simp [number, constant_number h, Isa.Atom.eval]
  | .n _ :: _, _, e => by cases e

theorem Fields.skip : ∀ {l : List (ℕ × DT)} {lo w r}, Fields w (evalFields D ι ρ l) → skip l lo = some r → Fields (w / 2 ^ lo) (evalFields D ι ρ r)
  | _, 0, _, _, h, e => by simp only [Small.skip, Option.some.injEq] at e; simpa [← e] using h
  | [], _ + 1, _, _, _, e => by cases e
  | f :: l, lo + 1, w, r, h, e => by
    simp only [Small.skip] at e
    split at e
    · rename_i le
      have := Fields.skip h.2 e
      rwa [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' le] at this
    · cases e

theorem Fields.upTo : ∀ {l : List (ℕ × DT)} {len w r}, Fields w (evalFields D ι ρ l) → upTo l len = some r →
    Fields w (evalFields D ι ρ r) ∧ (r.map (·.1)).sum = len
  | _, 0, _, _, _, e => by simp only [Small.upTo, Option.some.injEq] at e; subst e; exact ⟨trivial, rfl⟩
  | [], _ + 1, _, _, _, e => by cases e
  | f :: l, len + 1, w, r, h, e => by
    simp only [Small.upTo] at e
    split at e
    · obtain ⟨t, e', rfl⟩ := Option.map_eq_some_iff.1 e
      have := Fields.upTo h.2 e'
      exact ⟨⟨h.1, this.1⟩, by simp only [List.map_cons, List.sum_cons]; omega⟩
    · cases e

theorem Fields.append : ∀ {r t : List (ℕ × List ℕ)} {w v}, Fields w r → Fields v t →
    Fields (w % 2 ^ (r.map (·.1)).sum + 2 ^ (r.map (·.1)).sum * v) (r ++ t)
  | [], _, _, _, _, k => by simpa [Nat.mod_one] using k
  | f :: r, t, w, v, h, k => by
    have := Fields.append h.2 k
    simp only [List.map_cons, List.sum_cons, pow_add, List.cons_append, Fields]
    generalize 2 ^ (r.map (·.1)).sum = b at *
    have pos : 0 < 2 ^ f.1 := by positivity
    rw [Nat.mod_mul, mul_assoc, add_assoc, ← mul_add, Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt (Nat.mod_lt _ pos), zero_add]
    exact ⟨h.1, this⟩

variable {base : ℕ → ℕ} (B : Basic D) (R : ∀ i, ι (base i) = [(σ i).toNat])

section
include R
theorem raw_eval : ∀ a : Node, (raw base a).eval D ι ρ = [(a.eval σ).toNat]
  | .c _ => rfl
  | .n i => R i

include B
theorem ext_eval (a : Node) (lo len : ℕ) :
    (DT.call "ext" 0 (DT.list [raw base a, .num lo, .num len])).eval D ι ρ = [(a.eval σ).toNat / 2 ^ lo % 2 ^ len] := by
  simp [DT.eval, DT.evals_list, raw_eval R, B.ext]

theorem Net.Ok.cover {s : Net} (h : s.Ok X D ι ρ σ) (a : Node) (lo len : ℕ) :
    Fields ((a.eval σ).toNat / 2 ^ lo) (evalFields D ι ρ (s.cover base a lo len)) ∧ ((s.cover base a lo len).map (·.1)).sum = len := by
  unfold Net.cover
  split
  · exact ⟨⟨rfl, trivial⟩, by simp⟩
  · generalize e : List.findSome? _ _ = o
    cases o with
    | none => exact ⟨⟨ext_eval B R .., trivial⟩, by simp⟩
    | some r =>
      obtain ⟨f, hf, e'⟩ := List.exists_of_findSome?_eq_some e
      clear e; have e := e'; clear e'
      split at e
      · split at e
        · rename_i z; subst z
          obtain ⟨t, e1, e2⟩ := Option.bind_eq_some_iff.1 e
          exact (Fields.skip (h.near hf) e1).upTo e2
        · cases e
      · cases e

omit R B in
theorem number_inside : ∀ (l : List W) (j n : ℕ), number ((l.drop j).take n) = number l / 2 ^ (64 * j) % 2 ^ (64 * n)
  | [], _, _ => by simp [number]
  | _, 0, 0 => by simp [number, Nat.mod_one]
  | a :: l, 0, n + 1 => by
    have := number_inside l 0 n
    simp only [List.drop_zero, mul_zero, pow_zero, Nat.div_one] at this ⊢
    rw [List.take_succ_cons, number, this, number, mul_add, pow_add, mul_one, mul_comm (2 ^ _) (2 ^ 64), Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt a.isLt, zero_add]
  | a :: l, j + 1, n => by
    rw [List.drop_succ_cons, number_inside l j n, number, mul_add, pow_add, mul_one, mul_comm (2 ^ _) (2 ^ 64), ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt a.isLt, zero_add]

omit R in
theorem Net.Ok.inside {s : Net} (h : s.Ok X D ι ρ σ) {l d} (e : s.inside l = some d) : d.eval D ι ρ = [number (l.map (·.eval σ))] := by
  unfold Net.inside at e
  split at e; swap; · cases e
  split at e; swap; · cases e
  obtain ⟨j, -, e⟩ := List.exists_of_findSome?_eq_some e
  obtain ⟨f, hf, e⟩ := List.exists_of_findSome?_eq_some e
  split at e; swap; · cases e
  split at e; swap; · cases e
  rename_i z; cases e
  have := h.near hf
  simp only [Fact.Holds, Format.has, if_true] at this
  simp only [DT.eval, DT.evals_list, List.map_cons, List.map_nil, this, B.ext, List.getD_cons_zero]
  rw [← number_inside, ← List.map_drop, ← List.map_take, z]; rfl

theorem Net.Ok.cat {s : Net} (h : s.Ok X D ι ρ σ) : ∀ l : List Isa.Slice,
    Fields (Isa.catNat σ l) (evalFields D ι ρ (l.flatMap fun x => s.cover base x.src x.lo x.len))
  | [] => trivial
  | x :: l => by
    have := h.cover B R x.src x.lo x.len
    have k := this.1.append (h.cat l)
    simp only [evalFields, List.map_map, Function.comp_def] at k this
    rw [this.2] at k
    simpa [evalFields, Isa.catNat, Nat.shiftRight_eq_div_pow] using k
end

theorem catNat_lt : ∀ l : List Isa.Slice, Isa.catNat σ l < 2 ^ (l.map (·.len)).sum
  | [] => by simp [Isa.catNat]
  | x :: l => by
    have := catNat_lt l
    have : ((x.src.eval σ).toNat >>> x.lo) % 2 ^ x.len < 2 ^ x.len := Nat.mod_lt _ (by positivity)
    simp only [Isa.catNat, List.map_cons, List.sum_cons, pow_add]
    have := Nat.mul_le_mul_left (2 ^ x.len) (Nat.succ_le_of_lt (catNat_lt l))
    rw [Nat.mul_succ] at this; omega

/-- The words y are the values of the nodes x. -/
def Sees (σ : ℕ → W) (x : Nodes) (y : List W) : Prop := ∀ i, y.getD i 0 = (x i).eval σ

theorem sees_nodesOf (l : List Node) : Sees σ (nodesOf l) (l.map (·.eval σ)) := fun i => by
  simp only [nodesOf, List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl

theorem sees_from {i k : ℕ} {y : List W} (h : ∀ j < k, σ (i + j) = y.getD j 0) : Sees σ (from' i k) ((List.range k).map (y.getD · 0)) := fun j => by
  unfold from'; split <;> rename_i c
  · simpa [c, Isa.Atom.eval] using (h j c).symm
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (l := List.range k) (by simpa using c), Isa.Atom.eval]

theorem words_pick {x : Nodes} {y : List W} (v : Sees σ x y) (pos : List ℕ) : words y pos = (pick x pos).map (·.eval σ) := by
  simp only [words, pick, List.map_map]
  exact List.map_congr_left fun i _ => v i

theorem Net.Ok.known {s : Net} (h : s.Ok X D ι ρ σ) {k l d} (e : s.known k l = some d) : X.has k (l.map (·.eval σ)) (d.eval D ι ρ) := by
  obtain ⟨f, hf, e'⟩ := List.exists_of_findSome?_eq_some e
  clear e; have e := e'; clear e'
  split at e
  · split at e
    · rename_i z; cases e; obtain ⟨rfl, rfl⟩ := z; exact h.near hf
    · cases e
  · cases e

section
include B R
theorem Net.Ok.arg {s : Net} (h : s.Ok X D ι ρ σ) {x : Nodes} {y} (V : Sees σ x y) {a : Arg} {v} (e : s.arg X.le base x a = some v) :
    a.Holds X y (valueOf D ι ρ v) := by
  cases a with
  | elem c pos =>
    obtain ⟨q, e', rfl⟩ := Option.map_eq_some_iff.1 e
    clear e
    obtain ⟨f, hf, e⟩ := List.exists_of_findSome?_eq_some e'
    split at e
    · split at e
      · rename_i z; cases e
        exact ⟨by rw [words_pick V, ← z.1]; exact X.rep_mono z.2 (h.near hf), rfl⟩
      · cases e
    · cases e
  | data k pos =>
    obtain ⟨d, e', rfl⟩ := Option.map_eq_some_iff.1 e
    clear e; have e := e'; clear e'
    simp only [Arg.Holds, valueOf, words_pick V]
    unfold Net.data at e
    split at e
    · rename_i z; subst z; cases e
      simp only [Format.has, if_true]
      cases c : constant (pick x pos) with
      | some n => simp [DT.eval, constant_number (σ := σ) c]
      | none =>
        cases k : s.known 0 (trim (pick x pos)) with
        | some d => simpa [Format.has, number_trim] using h.known k
        | none =>
          cases j : s.inside (pick x pos) with
          | some d => simpa using h.inside B j
          | none =>
          have := B.join ((pick x pos).map (·.eval σ))
          simp only [List.map_map, Function.comp_def] at this
          simp [DT.eval, DT.evals_list, raw_eval R, Function.comp_def, this]
    · exact h.known e
  | bits pos lo len =>
    have := h.cover B R (x pos) lo len
    simp only [Net.arg] at e
    simp only [Arg.Holds, V pos]
    split at e
    · rename_i f z
      cases e
      rw [z] at this
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
      exact this.2 ▸ this.1.1
    · cases e; exact ext_eval B R ..
  | const n => cases e; rfl

theorem Net.Ok.args {s : Net} (h : s.Ok X D ι ρ σ) {x : Nodes} {y} (V : Sees σ x y) {l : List Arg} {vs} (e : each (s.arg X.le base x) l = some vs) :
    List.Forall₂ (Arg.Holds X y) l (vs.map (valueOf D ι ρ)) :=
  List.forall₂_map_right_iff.2 ((each_some e).imp fun _ _ => h.arg B R V)
end

variable [NeZero p] {A : Atoms} (H : Agrees D ι ρ A)

section
include H
theorem asData_eval : ∀ {vs ds}, each (asData A.look) vs = some ds → ds.map (·.eval D ι ρ) = (vs.map (valueOf D ι ρ)).map (·.2) := by
  intro vs ds e
  have := each_some e
  clear e
  induction this with
  | nil => rfl
  | @cons a b _ _ h _ ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    cases a with
    | inl q => exact getOf_eval H h
    | inr d => cases h; rfl

include B
theorem Expr.sym_eval {vs r} : ∀ {e : Expr} {q}, e.sym A.look A.back vs r = some q →
    q.eval ρ = e.value (vs.map (valueOf D ι ρ)) fun j => (r j).eval D ι ρ := by
  intro e
  induction e with
  | var i =>
    intro q h
    simp only [Expr.sym] at h
    split at h
    · rename_i z; cases h; simp [Expr.value, z, valueOf]
    · cases h
  | cast j => exact fun h => castOf_eval H B.toBasic h
  | num n => intro q h; cases h; split <;> simp_all [Poly.eval, Mono.eval, Expr.value]
  | add a b iha ihb | sub a b iha ihb =>
    intro q h
    simp only [Expr.sym, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp only [Poly.eval_add, Poly.eval_sub, iha hx, ihb hy, Expr.value]
  | mul a b iha ihb =>
    intro q h
    simp only [Expr.sym, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    rw [mul_eval H h, iha hx, ihb hy, Expr.value]

omit H [NeZero p] in
theorem result_eval (name ds j) : (result name ds j).eval D ι ρ = (D.fn name (ds.map (·.eval D ι ρ))).getD j [] := by
  unfold result
  split
  · rename_i z; simp [z.1, B.id, z.2]
  · simp [DT.eval, DT.evals_list]

theorem Out.fact_holds {y : Nodes} {z} (V : Sees σ y z) {vs r o f} (e : Out.fact A.look A.back y vs r o = some f)
    (h : o.Holds X z (vs.map (valueOf D ι ρ)) fun j => (r j).eval D ι ρ) : f.Holds X D ι ρ σ := by
  cases o with
  | elem c pos x =>
    simp only [Out.fact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨q, e, rfl⟩ := e
    simpa only [Fact.Holds, Expr.sym_eval B H e, Out.Holds, words_pick V] using h
  | data k pos j =>
    cases e
    simp only [Fact.Holds, Out.Holds, words_pick V] at h ⊢
    split
    · rename_i z; subst z; simpa [Format.has, number_trim] using h
    · exact h
  | fields pos l => cases e; simpa only [Fact.Holds, Out.Holds, V pos, evalFields, List.map_map, Function.comp_def] using h

include R
theorem lane_sound {x y : Nodes} {x' y'} (U : Sees σ x x') (V : Sees σ y y') {s t : Net} {L : Lane} (e : s.lane A.look A.back X.le base x y L = some t)
    (hL : L.Holds X D x' y') (N : Met D ι ρ t.needs) :
    Met D ι ρ s.needs ∧ (s.Ok X D ι ρ σ → t.Ok X D ι ρ σ) := by
  unfold Net.lane at e
  split at e
  · cases e; exact ⟨N, id⟩
  rename_i vs ev
  obtain ⟨fx, ev⟩ := Option.ite_none_right_eq_some.1 ev
  simp only [Option.bind_eq_bind, Option.pure_def] at e
  obtain ⟨ds, ed, fs, ef, rfl⟩ : ∃ ds, ds.map (·.eval D ι ρ) = (if L.name = "" then [] else (vs.map (valueOf D ι ρ)).map (·.2)) ∧
      ∃ fs, each (Out.fact A.look A.back y vs (result L.name ds)) L.outs = some fs ∧
        t = fs.foldl Net.add { s with needs := if L.name = "" then s.needs else (L.name, ds) :: s.needs } := by
    split at e <;> rename_i z <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
    · obtain ⟨_, rfl, fs, h, rfl⟩ := e; exact ⟨[], by simp [z], fs, h, by simp [z]⟩
    · obtain ⟨ds, h, fs, h', rfl⟩ := e; exact ⟨ds, by rw [asData_eval H h, if_neg z], fs, h', by simp [z]⟩
  rw [needs_adds] at N
  refine ⟨fun a ha => N a (by dsimp only; split; exacts [ha, List.mem_cons_of_mem _ ha]), fun h => Net.Ok.adds h fun f hf => ?_⟩
  have k := hL (fun e he => by rw [U e.1, @of_decide_eq_true _ (nodeEq ..) (List.all_eq_true.1 fx e he)]; rfl) _ (h.args B R U ev)
  simp only [← ed] at k
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have all := each_some ef
  refine Out.fact_holds B H V (all.get (i := i) (all.length_eq ▸ hi) hi) ?_
  simp only [result_eval B]
  exact k (fun z => N (L.name, ds) (by simp [z])) _ (List.get_mem ..)

theorem lanes_sound {x y : Nodes} {x' y'} (U : Sees σ x x') (V : Sees σ y y') : ∀ {l : List Lane} {s t : Net}, l.foldlM (Net.lane A.look A.back X.le base x y) s = some t →
    (∀ L ∈ l, L.Holds X D x' y') → Met D ι ρ t.needs →
    Met D ι ρ s.needs ∧ (s.Ok X D ι ρ σ → t.Ok X D ι ρ σ)
  | [], _, _, e, _, N => by cases e; exact ⟨N, id⟩
  | L :: l, s, t, e, h, N => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨u, e1, e2⟩ := e
    have a := lanes_sound U V e2 (fun L hL => h L (List.mem_cons_of_mem _ hL)) N
    have b := lane_sound B R H U V e1 (h L List.mem_cons_self) a.1
    exact ⟨b.1, a.2 ∘ b.2⟩

theorem body_sound {F : Calls} {means : ℕ → List Lane} : ∀ {l : List Stmt} {i} {s t : Net},
    Net.body A.look A.back X.le means base l i s = some t → Isa.Sat F σ i l →
    (∀ f args k, .app f args k ∈ l → Means X D (F.fn f) k (means f)) → Met D ι ρ t.needs →
    Met D ι ρ s.needs ∧ (s.Ok X D ι ρ σ → t.Ok X D ι ρ σ)
  | [], _, _, _, e, _, _, N => by cases e; exact ⟨N, id⟩
  | a :: l, i, s, t, e, S, M, N => by
    simp only [Net.body, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨u, e1, e2⟩ := e
    have k := body_sound e2 S.2 (fun f x k h => M f x k (List.mem_cons_of_mem _ h)) N
    suffices b : Met D ι ρ s.needs ∧ (s.Ok X D ι ρ σ → u.Ok X D ι ρ σ) from ⟨b.1, k.2 ∘ b.2⟩
    cases a with
    | app f args n =>
      exact lanes_sound B R H (sees_nodesOf args) (sees_from S.1) e1 (M f args n List.mem_cons_self _) k.1
    | cat c =>
      cases e1
      split at k <;> rename_i z
      · refine ⟨by have := k.1; dsimp only at this; split at this <;> exact this, fun h => ?_⟩
        rw [if_pos z]
        have v : (σ i).toNat = Isa.catNat σ c := by
          rw [show σ i = Isa.catEval σ c from S.1, Isa.catEval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((catNat_lt c).trans_le (Nat.pow_le_pow_right (by decide) z))]
        have a : (Fact.fields (.n i) (c.flatMap fun x => s.cover base x.src x.lo x.len)).Holds X D ι ρ σ := by
          simp only [Fact.Holds, Isa.Atom.eval, v]; exact h.cat B R c
        dsimp only
        split
        · rename_i w
          suffices ∀ n, (Fact.fields (.n i) (wider n (c.flatMap fun x => s.cover base x.src x.lo x.len))).Holds X D ι ρ σ from ((h.add a).add (this 1)).add (this 18)
          intro n
          have lt := catNat_lt (σ := σ) c
          rw [w, ← v] at lt
          simp only [Fact.Holds, Isa.Atom.eval] at a ⊢
          generalize (c.flatMap fun x => s.cover base x.src x.lo x.len) = f at a ⊢
          unfold wider
          split
          · exact ⟨a.1.trans (by dsimp only; rw [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]), trivial⟩
          · trivial
        · exact h.add a
      · exact ⟨k.1, by rw [if_neg z]; exact id⟩
    | _ => cases e1; exact ⟨k.1, id⟩
end

theorem Given.fact_holds (B : Basic D) (H : Agrees D ι ρ A) {x : List W} {n : ℕ} (hx : ∀ i < n, σ i = x.getD i 0) {g : Given} {f}
    (lt : g.below n) (e : g.fact A.look A.back = some f) (h : g.Holds X ι x) : f.Holds X D ι ρ σ := by
  have w {pos : List ℕ} (k : pos.all (· < n)) : (pos.map Isa.Atom.n).map (·.eval σ) = words x pos := by
    simp only [List.map_map, words]
    exact List.map_congr_left fun i hi => hx i (by simpa using List.all_eq_true.1 k i hi)
  cases g with
  | elem c pos k =>
    simp only [Given.fact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨q, e, rfl⟩ := e
    simp only [Fact.Holds, w lt, castOf_eval H B.toBasic e]; exact h
  | data k pos j => cases e; simp only [Fact.Holds, w lt]; exact h
  | num c pos k =>
    cases e; simp only [Fact.Holds, w lt]
    convert (show X.rep c (words x pos) k from h) using 1
    split <;> simp [Poly.eval, Mono.eval, *]
  | bytes pos k first count =>
    cases e
    have : σ pos = x.getD pos 0 := hx pos (by simpa [Given.below] using lt)
    simpa [Fact.Holds, Isa.Atom.eval, this, evalFields, Function.comp_def, DT.eval, DT.list, DT.evals, B.items, Given.Holds] using h

/-- The results y hold r in the wanted groups. -/
def Shows (X : Format p) (y : List W) (want : List Arg) (r : List (List ℕ)) : Prop :=
  ∃ vs, List.Forall₂ (Arg.Holds X y) want vs ∧ vs.map (·.2) = r

theorem net_sound (B : Basic D) (H : Agrees D ι ρ A) {F : Calls} {means given f want x T}
    (R : ∀ i, ι (base i) = [(f.nodes F.fn x i).toNat]) (wf : Isa.wfBody f.nIn f.body) (lt : given.all (·.below f.nIn))
    (e : net A.look A.back X.le means base given f want = some T)
    (M : ∀ g args k, .app g args k ∈ f.body → Means X D (F.fn g) k (means g)) (G : ∀ g ∈ given, g.Holds X ι x) :
    ∃ n v, T = .ret n v ∧ (Met D ι ρ n → Shows X (f.eval F x) want (v.map (·.eval D ι ρ))) := by
  simp only [net, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨gs, eg, s, es, e⟩ := e
  split at e
  · cases e
  rename_i vs ev
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨ds, ed, rfl⟩ := e
  refine ⟨_, _, rfl, fun N => ⟨_, ?_, (asData_eval H ed).symm⟩⟩
  refine ((body_sound B R H es (f.nodes_sat F x wf) M N).2 (Net.Ok.adds (fun i g hg => ?_) fun g hg => ?_)).args B R (sees_nodesOf _) ev
  · cases hg
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have all := each_some eg
    have m : given[i]'(all.length_eq ▸ hi) ∈ given := List.getElem_mem _
    exact Given.fact_holds B H (f.nodes_in F x) (List.all_eq_true.1 lt _ m) (all.get (i := i) (all.length_eq ▸ hi) hi) (G _ m)

/-- An expected tree gives the check's tree its meaning. -/
theorem fits_real (B : D.Basic) (H : Agrees D ι ρ A) {free} {E : Expected} (N : E.Natural) (F : ∀ f, free f → ∀ a, D.pre f a)
    {T r} (f : fits free [] (E A.sig) T) (h : (E (real p D ι)).Holds D r) : (T.map (·.eval D ι ρ)).Holds D r := by
  have a := N (S := pairs H B) (T := A.sig) (f := (·.1.1)) (g := (·.1.1)) (by constructor <;> intros <;> first | rfl | constructor <;> intros <;> rfl)
  have b := N (S := pairs H B) (T := real p D ι) (f := (·.1.2)) (g := (·.1.2)) (by constructor <;> intros <;> first | rfl | constructor <;> intros <;> rfl)
  exact fits_sound F (E (pairs H B)) T [] (by simp) (by rw [a]; exact f) (by rw [b]; exact h)

/-- The inputs below base, and the nodes of a run above. -/
def extend (base : ℕ) (ι : ℕ → List ℕ) (σ : ℕ → W) (h : ℕ) : List ℕ := if h < base then ι h else [(σ (h - base)).toNat]

omit [NeZero p] in
theorem extend_node {base : ℕ} (ι : ℕ → List ℕ) (σ : ℕ → W) (i : ℕ) : extend base ι σ (base + i) = [(σ i).toNat] := by simp [extend]

/-- STATUS: if the check passes, the units mean their lanes and the inputs are as given, the results hold what the expected tree gives.
The tree is read with any inputs that agree with ι below base. -/
theorem netCheck_sound {base : ℕ} (B : Basic D) {F : Calls} {means given f want x free} {E : Expected} (N : E.Natural)
    (fr : ∀ f, free f → ∀ a, D.pre f a) (c : netCheck X.le means base given f want free E = true)
    (M : ∀ g args k, .app g args k ∈ f.body → Means X D (F.fn g) k (means g)) (G : ∀ g ∈ given, g.Holds X ι x)
    {r} (h : ∀ ι', (∀ i < base, ι' i = ι i) → (E (real p D ι')).Holds D r) : Shows X (f.eval F x) want r := by
  obtain ⟨A, c⟩ := Isa.foundOk_elim c
  simp only [Bool.and_eq_true, Option.any_eq_true] at c
  obtain ⟨⟨⟨c0, c1⟩, c2⟩, T, e, ft⟩ := c
  let ι' := extend base ι (f.nodes F.fn x)
  have same : ∀ i < base, ι' i = ι i := fun i hi => if_pos hi
  obtain ⟨ρ, H⟩ := exists_agrees (p := p) D ι' _ c2
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c1
  obtain ⟨n, v, rfl, k⟩ := net_sound B H (extend_node ι _) c0 (List.all_eq_true.2 fun g hg => (c1 g hg).1) e M fun g hg => by
    have := G g hg
    have s := same _ (c1 g hg).2
    cases g <;> first | exact this | simpa only [Given.Holds, Given.input] using (show ι' _ = ι _ from s) ▸ this
  have := fits_real B.toBasic H N fr ft (h ι' same)
  exact this.2 ▸ k fun a ha => this.1 _ (List.mem_map_of_mem (f := fun x => (x.1, x.2.map (·.eval D ι' ρ))) ha)

end NistP.Small
