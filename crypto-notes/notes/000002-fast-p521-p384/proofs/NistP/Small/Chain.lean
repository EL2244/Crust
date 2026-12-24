import NistP.Small.Check.Chain
import NistP.Small.Macro
import NistP.Small.Judge
import NistP.Small.Way
/-! # The checks of Check/Chain.lean are sound -/
namespace NistP.Small
variable [rt : Routines]
open Isa (W Calls Fn Stmt)
open Isa.Sym (Trie)
open NistP.SmallBase NistP.SmallBase.Trace Expect
variable {C : Curve} {D : Dump} {R : C.S} {X : Format C.p} {ι : ℕ → List ℕ} {ρ : ℕ → ZMod C.p} {σ : ℕ → W} {A : Atoms} {F : Calls}
local notation "I" => ideal C R

omit rt in
theorem keyed_mem {α} {l : List (ℕ × α)} {k x} (h : (keyed l).get k = some x) : (k, x) ∈ l := by
  suffices ∀ (l : List (ℕ × α)) (t : Trie α), (l.foldl (fun t e => t.set e.1 e.2) t).get k = some x → t.get k = some x ∨ (k, x) ∈ l from (this l .nil h).resolve_left (by simp)
  intro l
  induction l with
  | nil => exact fun _ => .inl
  | cons e l ih =>
    intro t h
    rcases ih _ h with h | h
    · rw [Trie.get_set] at h
      split at h
      · cases h; subst_vars; exact .inr (.head _)
      · exact .inl h
    · exact .inr (.tail _ h)
omit rt in
theorem numbered_mem {α} {l : List α} {k x} (h : (numbered l).get k = some x) : x ∈ l := by
  obtain ⟨y, hy, e⟩ := List.mem_map.1 (keyed_mem h)
  cases e; exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hy)

/-- The conditions with numbers in the set hold. -/
def MetSet (R : C.S) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod C.p) (A : Atoms) (b : ℕ) : Prop :=
  ∀ i, b.testBit i = true → ∀ f a, A.back i = some (.cast (.call f 0 a)) → (ideal C R).pre f (a.evals (ideal C R) ι ρ)

theorem MetSet.zero : MetSet R ι ρ A 0 := by simp [MetSet]
theorem metSet_lor {a b} : MetSet R ι ρ A (Nat.lor a b) ↔ MetSet R ι ρ A a ∧ MetSet R ι ρ A b := by
  have e (i) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
  simp only [MetSet, e, Bool.or_eq_true]
  exact ⟨fun h => ⟨fun i c => h i (.inl c), fun i c => h i (.inr c)⟩, fun h i c => c.elim (h.1 i) (h.2 i)⟩
omit rt in
theorem look_back {a i} (e : A.look a = some i) : A.back i = some a := by simpa using List.find?_some e
theorem metSet_one {x : String × List DT} {i} (e : A.look (needAtom x) = some i) : MetSet R ι ρ A (Nat.shiftLeft 1 i) ↔ (ideal C R).pre x.1 (x.2.map (·.eval I ι ρ)) := by
  have t (j) : (Nat.shiftLeft 1 i).testBit j = true ↔ i = j := by rw [show Nat.shiftLeft 1 i = 2 ^ i from Nat.one_shiftLeft i, Nat.testBit_two_pow]; simp
  refine ⟨fun h => DT.evals_list .. ▸ h i ((t i).2 rfl) _ _ (look_back e), fun h j c f a q => ?_⟩
  cases (t j).1 c
  rw [look_back e] at q
  cases q
  rwa [DT.evals_list]

theorem bitsOf_met : ∀ {n b b'}, bitsOf A.look n b = some b' → MetSet R ι ρ A b' → Met I ι ρ n ∧ MetSet R ι ρ A b
  | [], _, _, e, h => by cases e; exact ⟨nofun, h⟩
  | x :: r, b, _, e, h => by
    simp only [bitsOf] at e
    cases c : noNeed x.1 <;> simp only [c, cond_true, cond_false] at e
    · split at e <;> [skip; cases e]
      rename_i i q
      obtain ⟨a, k⟩ := bitsOf_met e h
      exact ⟨List.forall_mem_cons.2 ⟨(metSet_one q).1 (metSet_lor.1 k).2, a⟩, (metSet_lor.1 k).1⟩
    · exact ⟨List.forall_mem_cons.2 ⟨free_asks _ c _, (bitsOf_met e h).1⟩, (bitsOf_met e h).2⟩

theorem bitsAny_met : ∀ (n : Needs (BothD I ι ρ)) {b}, (∀ x ∈ n, (ideal C R).pre x.1 (x.2.map (·.1.2))) → MetSet R ι ρ A b →
    MetSet R ι ρ A (bitsAny A.look (n.map fun x => (x.1, x.2.map (·.1.1))) b)
  | [], _, _, h => h
  | x :: r, b, N, h => by
    simp only [List.map_cons, bitsAny]
    split
    · rename_i i q
      obtain ⟨l, e1, e2⟩ := Option.bind_eq_some_iff.1 q
      exact bitsAny_met r (fun y hy => N y (.tail _ hy)) (metSet_lor.2 ⟨h, (metSet_one e2).2 (by rw [each_both _ e1]; exact N x (.head _))⟩)
    · exact bitsAny_met r (fun y hy => N y (.tail _ hy)) h

/-! ## Places -/

omit rt in
theorem Rope.nodes_eq {t : Rope} {n l r} (e : t.eats 0 n l = some r) : t.nodes n l = nodesOf l := funext fun p => by
  unfold Rope.nodes
  cases z : Nat.blt p n
  · rfl
  · exact (Rope.eats_some e).2 p (Nat.zero_le _) (Nat.blt_eq.mp z)

omit rt in
theorem sees_turned {i k} {y : List W} (l : y.length = k) (hk : 0 < k) (h : ∀ j < k, σ (i + j) = (y.tail ++ [y.headD 0]).getD j 0) : Sees σ (turnedFrom i k) y := fun j => by
  obtain _ | ⟨a, y⟩ := y
  · simp at l; omega
  simp only [List.length_cons] at l
  subst l
  unfold turnedFrom
  cases j with
  | zero => simpa [Isa.Atom.eval] using (h y.length (by omega)).symm
  | succ j =>
    cases z : Nat.blt (j + 1) (y.length + 1)
    · have : y.length ≤ j := by have := mt Nat.blt_eq.mpr (z ▸ Bool.false_ne_true); omega
      simp [Isa.Atom.eval, this]
    · have := Nat.blt_eq.mp z
      simpa [Isa.Atom.eval, List.getElem?_append_left (show j < y.length by omega)] using (h j (by omega)).symm

omit rt in
theorem sees_inputs {β : Back} {n} : Sees σ (Ctx.inputs β n) ((List.range n).map (β.val σ)) := fun j => by
  unfold Ctx.inputs
  cases z : Nat.blt j n
  · have : n ≤ j := by have := mt Nat.blt_eq.mpr (z ▸ Bool.false_ne_true); omega
    simp [this, Isa.Atom.eval]
  · simp [Nat.blt_eq.mp z, Back.val]
omit rt in
theorem sees_moved {β : Back} {l} : Sees σ (Ctx.moved β l) (l.map (·.eval (β.val σ))) := fun j => (sees_nodesOf l j).trans (Back.atom_eval _)

/-! ## Laws -/

def Law.Good (X : Format C.p) (R : C.S) (F : Calls) (means : Trie (ℕ × List Lane)) (L : Law) : Prop :=
  L.top = L.n + (L.body.map (·.width)).sum ∧ ∀ τ, Isa.Sat F τ L.n L.body.reverse → match L.kind with
    | .call f args => ∀ e, means.get f = some e → ∀ x ∈ e.2, x.Holds X (ideal C R) ((args.getD ((List.range L.n).map .n)).map (·.eval τ)) (L.outs.map (·.eval τ))
    | .load b => (Ctx.loadLane b).Holds X (ideal C R) ((List.range L.n).map τ) (L.outs.map (·.eval τ))
    | .const w => (Ctx.constLane w).Holds X (ideal C R) [] (L.outs.map (·.eval τ))

theorem Law.good {L : Law} {T d means} (h : L.ok T d means = true) (J : Word.Inlines F T) (M : ∀ f e, means.get f = some e → Means X I (F.fn f) e.1 e.2) : L.Good X R F means := by
  simp only [Law.ok, Bool.and_eq_true] at h
  obtain ⟨f, h⟩ := h
  refine ⟨by simp only [Law.formed, Bool.and_eq_true, beq_iff_eq] at f; exact f.1.1, fun τ S => ?_⟩
  split <;> rename_i q <;> simp only [q, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  · intro e he x hx
    rw [Law.calls_eq J f h.1 S, ← show e.1 = L.outs.length by simpa [he] using h.2]
    exact M _ e he _ x hx
  · have := load_lane (C := C) (R := R) (X := X) (F := F) (f := L.fn) h.1.1.1 h.1.1.2 h.1.2 h.2 ((List.range L.n).map τ)
    rw [L.eval f S] at this
    rwa [show (List.range L.fn.outs.length).map ((L.outs.map (·.eval τ)).getD · 0) = L.outs.map (·.eval τ) from
      List.ext_getElem (by simp [Law.fn]) fun i a b => by simp at b; simp [b]] at this
  · rename_i w
    have := Word.sameFn_sound J h ((List.range L.n).map τ)
    rw [L.eval f S] at this
    rw [this, show Fn.eval F ⟨L.n, [], w.map .c⟩ ((List.range L.n).map τ) = w by simp [Fn.eval, Function.comp_def, Isa.Atom.eval]]
    rintro - vs hv ds - _ (_ | ⟨_, ⟨⟩⟩)
    obtain ⟨v, _, a, b, rfl⟩ := List.forall₂_cons_left_iff.1 hv
    cases b
    have n : ∀ w : List W, Ctx.wordsNumber w = number w := fun w => by induction w <;> simp_all [Ctx.wordsNumber, number]
    have ww : words w (List.range w.length) = w := List.ext_getElem (by simp [words]) fun i a b => by simp [words, b]
    simp only [Out.Holds, Format.has, if_true, ww, ds, Ctx.constLane, (basic (C := C) (R := R)).id]
    simpa [n, Arg.Holds] using a

structure Ctx.Valid (c : Ctx) (A : Atoms) (D : Dump) (X : Format C.p) (R : C.S) (F : Calls) : Prop where
  look : c.look = A.look
  back : c.back = A.back
  ordered : A.ordered = true
  le : c.le = X.le
  means : ∀ f e, c.means.get f = some e → Means X (ideal C R) (F.fn f) e.1 e.2
  laws : ∀ k L, c.laws.get k = some L → L.Good X R F c.means
  runs : ∀ f r, c.runs.get f = some r → r.given = D.givenOf r.i ∧ r.want = D.wantOf r.i ∧ 0 < r.results ∧
    ∀ x, ∃ y, Computes C D R X r.i x y ∧ y.length = r.results ∧ F.fn f x = y.tail ++ [y.headD 0]
  known : ∀ k e, c.known.get k = some e → Known.found A D.consts e.i e.l = some (e.bits, e.v)

theorem Ctx.Valid.but {c : Ctx} (h : c.Valid A D X R F) (v) : (c.but v).Valid A D X R F := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩

def St.Met (D : Dump) (R : C.S) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod C.p) (A : Atoms) (s : St) : Prop :=
  Small.Met (ideal C R) ι ρ s.net.needs ∧ MetSet R ι ρ A s.bits ∧ ∀ a ∈ s.sides, a.Holds D R ι ρ
/-- If the conditions of t hold, so do those of s, and the facts of t if those of s do. -/
def St.To (D : Dump) (X : Format C.p) (R : C.S) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod C.p) (σ : ℕ → W) (A : Atoms) (s t : St) : Prop :=
  t.Met D R ι ρ A → s.Met D R ι ρ A ∧ (s.net.Ok X (ideal C R) ι ρ σ → t.net.Ok X (ideal C R) ι ρ σ)
theorem St.To.refl {s : St} : s.To D X R ι ρ σ A s := fun h => ⟨h, id⟩
theorem St.To.trans {s t u : St} (a : s.To D X R ι ρ σ A t) (b : t.To D X R ι ρ σ A u) : s.To D X R ι ρ σ A u :=
  fun h => ⟨(a (b h).1).1, (b h).2 ∘ (a (b h).1).2⟩

theorem called_at {s : Net} {x y r e mode u} (g : r.given = D.givenOf e.i) (w : r.want = D.wantOf e.i) (i : r.i = e.i) (k : Known.found A D.consts e.i e.l = some (e.bits, e.v))
    (h : r.given.all (·.has s X.le raws x e.l) = true) (c : called s X.le x y r e mode = some u) :
    ∃ n, s.callAt A D X.le raws x y e.i mode e.l = some (n, u.2) ∧ (MetSet R ι ρ A u.1 → Met I ι ρ n) := by
  simp only [Known.found] at k
  cases lo : e.l.all (·.1 < rawBase) <;> simp only [lo, cond_true, cond_false, reduceCtorEq] at k
  split at k <;> [skip; cases k]
  rename_i n v et
  obtain ⟨b, k, q⟩ := Option.map_eq_some_iff.1 k
  obtain ⟨ns, k1, k2⟩ := Option.bind_eq_some_iff.1 k
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
  simp only [Net.callAt, ← g, h, lo, Bool.and_self, _root_.guard, if_true, et, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  cases mode <;> simp only [called, w, i] at c
  · cases l : Nat.beq e.v.length (D.wantOf e.i).length <;> simp only [l, cond_true, cond_false, reduceCtorEq] at c
    obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 c
    exact ⟨ns, by simp [Nat.eq_of_beq_eq_true l, k1, ez], fun m => (bitsOf_met k2 m).1⟩
  · cases c
  · split at c <;> [skip; cases c]
    rename_i d lk
    split at c <;> cases c
    rename_i z
    have : e.i < 100 := by have := z.1; unfold refusable inRows at this; split_ifs at this <;> first | omega | cases this
    exact ⟨[], by simp [lk, z, Dump.wantOf, this], fun _ => nofun⟩
  · split at c <;> [skip; cases c]
    rename_i st _ _ a b ev la lb
    cases l : Nat.beq e.i 3 <;> simp only [l, cond_true, cond_false, reduceCtorEq] at c
    cases c
    exact ⟨[], by simp [ev, la, lb, Nat.eq_of_beq_eq_true l], fun _ => nofun⟩

namespace Ctx
variable {c : Ctx} (V : c.Valid A D X R F) (H : Agrees (ideal C R) ι ρ A) (Rw : ∀ i, ι (raws i) = [(σ i).toNat])
include V H Rw

theorem lanes_to {x y x' y' l s t} (U : Sees σ x x') (U' : Sees σ y y') (h : ∀ L ∈ l, L.Holds X I x' y') (e : c.lanes x y l s = some t) : s.To D X R ι ρ σ A t := by
  simp only [lanes, V.look, V.back, V.le] at e
  obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  have k := lanes_sound basic Rw H U U' e1 fun L hL => h L (List.mem_filter.1 hL).1
  simp only [settle, V.look] at e2
  cases f : c.flush <;> simp only [f, cond_true, cond_false] at e2
  · cases e2; exact fun m => ⟨⟨(k m.1).1, m.2⟩, (k m.1).2⟩
  · obtain ⟨b, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
    exact fun m => let z := bitsOf_met e3 m.2.1; ⟨⟨(k z.1).1, z.2, m.2.2⟩, (k z.1).2⟩

theorem stmt_to {i a s t} (S : a.Sat F σ i) (e : c.stmt i a s = some t) : s.To D X R ι ρ σ A t := by
  unfold stmt at e
  split at e
  · split at e
    · rename_i f args k _ m q
      cases l : Nat.beq k m.1 <;> simp only [l, cond_true, cond_false, reduceCtorEq] at e
      cases Nat.eq_of_beq_eq_true l
      exact lanes_to V H Rw (sees_nodesOf args) (sees_from S) (V.means _ _ q _) e
    · cases e; exact .refl
  · rename_i l
    replace e := Option.map_eq_some_iff.1 e
    obtain ⟨u, e, rfl⟩ := e
    rw [V.look, V.back, V.le] at e
    intro m
    have := body_sound (X := X) basic Rw H (F := F) (means := fun _ => []) (l := [_]) (i := i) (s := s.net) (t := u) (by simp [Net.body, e]) ⟨S, trivial⟩ (fun _ _ _ _ _ _ => nofun)
      (by have := m.1; dsimp only at this; revert this; cases Nat.beq _ 15 <;> exact id)
    refine ⟨⟨this.1, m.2⟩, fun h => ?_⟩
    dsimp only
    cases w : Nat.beq (l.map (·.len)).sum 15 <;> [exact this.2 h; refine (this.2 h).add ?_]
    have lt := catNat_lt (σ := σ) l
    rw [Nat.eq_of_beq_eq_true w] at lt
    have v : (σ i).toNat = Isa.catNat σ l := by
      rw [show σ i = Isa.catEval σ l from S, Isa.catEval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))]
    have a := Net.Ok.cat basic Rw h l
    rw [← v] at a lt
    simp only [Fact.Holds, Isa.Atom.eval]
    generalize (l.flatMap fun x => s.net.cover raws x.src x.lo x.len) = f at a ⊢
    unfold wider
    split
    · exact ⟨a.1.trans (by dsimp only; rw [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]), trivial⟩
    · trivial
  · cases e; exact .refl

theorem act_to {r s a t} (S : Sats F σ r) (e : c.act r s a = some t) : s.To D X R ι ρ σ A t := by
  cases a <;> simp only [act] at e
  · split at e <;> [skip; cases e]
    rename_i i f args w _ k ek
    split at e <;> [skip; cases e]
    rename_i J _ eJ er
    rw [Rope.nodes_eq er, V.le] at e
    obtain ⟨g, wa, pos, run⟩ := V.runs _ _ eJ
    cases z : Nat.beq J.i k.i && Nat.beq w J.results && J.given.all (·.has s.net X.le raws (nodesOf args) k.l) <;> simp only [z, cond_true, cond_false, reduceCtorEq] at e
    simp only [Bool.and_eq_true, Nat.beq_eq] at z
    replace e := Option.map_eq_some_iff.1 e
    obtain ⟨u, e, rfl⟩ := e
    obtain ⟨n, e1, e2⟩ := called_at (R := R) (ι := ι) (ρ := ρ) (z.1.1 ▸ g) (z.1.1 ▸ wa) z.1.1 (V.known _ _ ek) z.2 e
    obtain ⟨y, cy, ly, ey⟩ := run (args.map (·.eval σ))
    intro m
    obtain ⟨m1, m2, m3⟩ := m
    rw [needs_adds] at m1
    refine ⟨⟨m1, (metSet_lor.1 m2).1, fun a ha => m3 a (List.mem_append_right _ ha)⟩, fun ok => ok.adds ?_⟩
    exact call_sound H Rw ok (sees_nodesOf args) (sees_turned (ly.trans z.1.2.symm) (z.1.2 ▸ pos) (fun j hj => ey ▸ S _ (.head _) j hj)) e1 (z.1.1 ▸ cy) (e2 (metSet_lor.1 m2).2) fun a ha => m3 a (List.mem_append_left _ ha)
  · split at e <;> [skip; cases e]
    rename_i β ds _ L eL
    cases z : β.body L.body L.top ds r <;> simp only [z, cond_true, cond_false, reduceCtorEq] at e
    obtain ⟨top, G⟩ := V.laws _ _ eL
    replace G := G _ (Back.body_sat z S _ top)
    split at e <;> rename_i q <;> simp only [q] at G
    · replace e := Option.bind_eq_some_iff.1 e
      obtain ⟨m, em, e⟩ := e
      rename_i args
      refine lanes_to V H Rw ?_ sees_moved (G m em) e
      cases args
      · simpa [Function.comp_def, Isa.Atom.eval] using sees_inputs
      · exact sees_moved
    · exact lanes_to V H Rw sees_inputs sees_moved (List.forall_mem_singleton.2 G) e
    · exact lanes_to V H Rw (fun _ => rfl) sees_moved (List.forall_mem_singleton.2 G) e
  · split at e <;> [skip; cases e]
    rename_i i f args k _
    split at e <;> [skip; cases e]
    rename_i m _ q er
    rw [Rope.nodes_eq er] at e
    cases l : Nat.beq k m.1 <;> simp only [l, cond_true, cond_false, reduceCtorEq] at e
    cases Nat.eq_of_beq_eq_true l
    exact lanes_to V H Rw (sees_nodesOf args) (sees_from (S _ (.head _))) (V.means _ _ q _) e
  · cases e; exact .refl

theorem acts_to {r i} (S : Sats F σ r) : ∀ {l s x}, c.acts r i l s = some x → s.To D X R ι ρ σ A x.2
  | [], _, _, e => by cases e; exact .refl
  | (j, a) :: l, s, x, e => by
    simp only [acts] at e
    cases z : Nat.beq i j <;> simp only [z, cond_true, cond_false] at e
    · cases e; exact .refl
    · obtain ⟨t, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      exact (act_to V H Rw S e1).trans (acts_to S e2)

theorem through_to : ∀ {t : List Rev} {l s u}, (∀ r ∈ t, Sats F σ r) → c.through t l s = some u → s.To D X R ι ρ σ A u
  | [], _, _, _, _, e => by cases e; exact .refl
  | [] :: t, _, _, _, S, e => through_to (t := t) (fun r h => S r (.tail _ h)) e
  | ((i, a) :: r) :: t, l, s, u, S, e => by
    simp only [through, Option.bind_eq_some_iff] at e
    obtain ⟨x, ⟨s', e1, e2⟩, e3⟩ := e
    refine .trans (.trans ?_ (acts_to V H Rw (S _ (.head _)) e2)) (through_to (fun r h => S r (.tail _ h)) e3)
    cases z : skips i l <;> simp only [z, cond_true, cond_false] at e1
    · exact stmt_to V H Rw (S _ (.head _) _ (.head _)) e1
    · cases e1; exact .refl

omit rt in
omit V H Rw in
theorem tails_sats : ∀ {r : Rev} {m acc}, Sats F σ r → (∀ x ∈ acc, Sats F σ x) → ∀ x ∈ tails r m acc, Sats F σ x
  | [], _, _, _, h | _ :: _, 0, _, _, h => by simpa [tails] using h
  | _ :: r, m + 1, _, S, h => tails_sats (r := r) (m := m) (S.drop 1) (List.forall_mem_cons.2 ⟨S, h⟩)

theorem steps_ok {given n w} (hw : ∀ i < n, σ i = w.getD i 0) (G : ∀ g ∈ given, g.input < rawBase → g.Holds X ι w) {r s} (h : Steps c given n r s) :
    Sats F σ r → s.Met D R ι ρ A → s.net.Ok X I ι ρ σ := by
  induction h with
  | start e =>
    intro _ _
    simp only [start, V.look, V.back] at e
    cases z : given.all fun g => g.below n && g.input < rawBase <;> simp only [z, cond_true, cond_false, reduceCtorEq] at e
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at z
    obtain ⟨gs, eg, rfl⟩ := Option.map_eq_some_iff.1 e
    refine Net.Ok.adds (fun i g hg => by cases hg) fun g hg => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have all := each_some eg
    have m : given[i]'(all.length_eq ▸ hi) ∈ given := List.getElem_mem _
    exact Given.fact_holds basic H hw (z _ m).1 (all.get (i := i) (all.length_eq ▸ hi) hi) (G _ m (z _ m).2)
  | more _ d e ih =>
    intro S m
    have := through_to V H Rw (tails_sats S fun _ h => absurd h List.not_mem_nil) e m
    exact this.2 (ih (d ▸ S.drop _) this.1)
  | wider _ d ih => exact fun S => ih (d ▸ S.drop _)

omit Rw in
theorem values_show (Rw : ∀ i, ι (raws i) = [(σ i).toNat]) {s : St} {outs want ds} (ok : s.net.Ok X I ι ρ σ) (e : c.values s outs want = some ds) :
    Shows X (outs.map (·.eval σ)) want (ds.map (·.eval I ι ρ)) := by
  simp only [values, V.look, V.le] at e
  obtain ⟨vs, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  exact ⟨_, ok.args basic Rw (sees_nodesOf _) e1, (asData_eval H e2).symm⟩
end Ctx

omit rt in
theorem given_extend {given : List Given} {w} (G : ∀ g ∈ given, g.Holds X ι w) : ∀ g ∈ given, g.input < rawBase → g.Holds X (extend rawBase ι σ) w := fun g hg lt => by
  have := G g hg
  have s : extend rawBase ι σ g.input = ι g.input := if_pos lt
  cases g <;> first | exact this | simpa only [Given.Holds, Given.input] using (show extend rawBase ι σ _ = ι _ from s) ▸ this

/-- The tree E has these conditions and values. -/
def Expects (A : Atoms) (E : Expected) (e : Option (ℕ × List (Option DT))) : Prop :=
  ∀ x, e = some x → ∃ n, E A.sig = .ret n x.2 ∧ ∀ i, x.1.testBit i = true → (bitsAny A.look n 0).testBit i = true

omit rt in
theorem expects_plainly {E : Expected} : Expects A E (plainly A (E A.sig)) := fun x e => by
  unfold plainly at e
  split at e <;> cases e
  exact ⟨_, ‹_›, fun _ => id⟩

theorem alike_eval (ι ρ) : ∀ {l ds}, Ctx.alike l ds = true → ∃ vs : List DT, l = vs.map some ∧ ds.map (·.eval (p := C.p) I ι ρ) = vs.map (·.eval I ι ρ)
  | [], [], _ => ⟨[], rfl, rfl⟩
  | some v :: _, d :: _, h => by
    simp only [Ctx.alike, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨vs, rfl, e⟩ := alike_eval ι ρ h.2
    refine ⟨v :: vs, rfl, ?_⟩
    rw [List.map_cons, List.map_cons, e]
    rcases h.1 with rfl | rfl
    · rfl
    · unfold Ctx.passed; split <;> [subst v; skip] <;> rfl

section
variable {c : Ctx} (V : c.Valid A D X R F) {given : List Given} {n} {w : List W} {r outs want} (S : Sats F σ r) (hw : ∀ i < n, σ i = w.getD i 0) (G : ∀ g ∈ given, g.Holds X ι w)
include V S hw G

/-- STATUS: if the check passes, the nodes outs hold what the expected tree gives. -/
theorem gives_some {sides e ok} (h : Ends c given n r ok) (k : ∀ s, ok s = true → c.gives outs want sides e s = true) {E : Expected} (N : E.Natural) (x : Expects A E e)
    {Q : List (List ℕ) → Prop} (he : ∀ ι', (∀ i < rawBase, ι' i = ι i) → ∃ out, (E (real C.p I ι')).Holds I out ∧ Q out)
    (hs : ∀ ι' ρ vs a, (∀ i < rawBase, ι' i = ι i) → Q (vs.map (·.eval I ι' ρ)) → sides vs a → a.Holds D R ι' ρ) : ∃ out, Shows X (outs.map (·.eval σ)) want out ∧ Q out := by
  obtain ⟨s, st, h⟩ := h
  replace h := k s h
  simp only [Ctx.gives, Ctx.ends, Option.any_eq_true, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, Nat.beq_eq, beq_iff_eq] at h
  obtain ⟨y, rfl, ds, ev, ⟨⟨sd, ne⟩, sub⟩, vals⟩ := h
  obtain ⟨ns, et, bits⟩ := x y rfl
  let ι' := extend rawBase ι σ
  have same : ∀ i < rawBase, ι' i = ι i := fun i hi => if_pos hi
  obtain ⟨ρ, H⟩ := exists_agrees (p := C.p) I ι' _ V.ordered
  have a := N (S := Trace.pairs H basic.toBasic) (T := A.sig) (f := (·.1.1)) (g := (·.1.1)) (by constructor <;> intros <;> first | rfl | constructor <;> intros <;> rfl)
  have b := N (S := Trace.pairs H basic.toBasic) (T := real C.p I ι') (f := (·.1.2)) (g := (·.1.2)) (by constructor <;> intros <;> first | rfl | constructor <;> intros <;> rfl)
  obtain ⟨out, hold, q⟩ := he ι' same
  rw [← b] at hold
  replace a := a.trans et
  generalize E (Trace.pairs H basic.toBasic) = T at a hold
  rcases T with ⟨n', v'⟩ | _ | _ <;> simp only [RTree.map, RTree.ret.injEq, reduceCtorEq] at a
  obtain ⟨vs, e1, e2⟩ := alike_eval (R := R) ι' ρ vals
  have out' : ds.map (·.eval I ι' ρ) = out := e2.trans ((both_list (a.2.trans e1)).trans hold.2)
  have m : MetSet R ι' ρ A y.1 := fun i c => bitsAny_met n' (fun x hx => hold.1 _ (List.mem_map_of_mem hx)) .zero i (a.1 ▸ bits i c)
  exact ⟨out, out' ▸ Ctx.values_show V H (extend_node ι σ) (Ctx.steps_ok V H (extend_node ι σ) hw (given_extend G) st S
    ⟨ne ▸ nofun, (metSet_lor.1 (sub ▸ m)).2, fun a ha => hs ι' ρ ds a same (out' ▸ q) (sd a ha)⟩) ev, q⟩

theorem gives_sound {sides e ok} (h : Ends c given n r ok) (k : ∀ s, ok s = true → c.gives outs want sides e s = true) {E : Expected} (N : E.Natural) (x : Expects A E e)
    {out} (he : ∀ ι', (∀ i < rawBase, ι' i = ι i) → (E (real C.p I ι')).Holds I out)
    (hs : ∀ ι' ρ vs a, (∀ i < rawBase, ι' i = ι i) → vs.map (·.eval I ι' ρ) = out → sides vs a → a.Holds D R ι' ρ) : Shows X (outs.map (·.eval σ)) want out :=
  let ⟨_, s, e⟩ := gives_some V S hw G h k N x (Q := (· = out)) (fun ι' e => ⟨_, he ι' e, rfl⟩) hs; e ▸ s

omit G in
theorem gives_takes {e ok} (h : Ends c given n r ok) (k : ∀ s, ok s = true → c.gives outs want (fun _ _ => false) e s = true) {E : Expected} (N : E.Natural) (x : Expects A E e) :
    Takes C R X given w (outs.map (·.eval σ)) want E := fun _ G _ he => gives_some V S hw G h k N x he (by simp)

/-- STATUS: with the string h out of range, the status is 1 and the bytes are 0. -/
theorem refuses_sound {h k m} (e : Ends c given n r fun s => c.refuses s outs want (loaded h k, .num m)) (hb : h < rawBase) (l : (ι h).length = k) (bad : ¬ (0 < bigEndian (ι h) ∧ bigEndian (ι h) < m)) :
    Shows X (outs.map (·.eval σ)) want ([1] :: .replicate (want.length - 1) [0]) := by
  obtain ⟨s, st, e⟩ := e
  simp only [Ctx.refuses, Option.any_eq_true, Bool.and_eq_true, List.isEmpty_iff, Nat.beq_eq] at e
  obtain ⟨ds, ev, ⟨sd, z⟩, ft⟩ := e
  obtain ⟨ρ, H⟩ := exists_agrees (p := C.p) I (extend rawBase ι σ) _ V.ordered
  have same : extend rawBase ι σ h = ι h := if_pos hb
  exact refused_shows (ρ := ρ) ft (fun N => Ctx.values_show V H (extend_node ι σ) (Ctx.steps_ok V H (extend_node ι σ) hw (given_extend G) st S ⟨N, by rw [z]; exact .zero, by simp [sd]⟩) ev) (same ▸ l) (same ▸ bad)

/-- STATUS: the same for string j of those in a row. -/
theorem refusesAll_sound {xs h k j m} (e : Ends c given n r fun s => c.refusesAll s outs want xs) (hx : (loadedAt h k j, .num m) ∈ xs) (hb : h < rawBase) (l : k * j + k ≤ (ι h).length)
    (bad : ¬ (0 < bigEndian (((ι h).drop (k * j)).take k) ∧ bigEndian (((ι h).drop (k * j)).take k) < m)) :
    Shows X (outs.map (·.eval σ)) want ([1] :: .replicate (want.length - 1) [0]) := by
  obtain ⟨s, st, e⟩ := e
  simp only [Ctx.refusesAll, Option.any_eq_true, Bool.and_eq_true, List.isEmpty_iff, Nat.beq_eq] at e
  obtain ⟨ds, ev, ⟨sd, z⟩, ft⟩ := e
  obtain ⟨ρ, H⟩ := exists_agrees (p := C.p) I (extend rawBase ι σ) _ V.ordered
  have same : extend rawBase ι σ h = ι h := if_pos hb
  exact refused_at (ρ := ρ) (refusedAll_each ft hx) (fun N => Ctx.values_show V H (extend_node ι σ) (Ctx.steps_ok V H (extend_node ι σ) hw (given_extend G) st S ⟨N, by rw [z]; exact .zero, by simp [sd]⟩) ev) (loadedAt_eval (same ▸ l)) (same ▸ bad)
end

omit rt in
theorem revOf_sats : ∀ {l : List Stmt} {i acc}, Isa.Sat F σ i l → Sats F σ acc → Sats F σ (revOf l i acc)
  | [], _, _, _, h => h
  | _ :: l, _, _, S, h => revOf_sats (l := l) S.2 (List.forall_mem_cons.2 ⟨S.1, h⟩)

theorem onFn_ends {le means} {f : Fn} {keep flush given ok} (o : A.ordered = true) (hl : le = X.le) (c : onFn A le means keep flush given f ok = true)
    (M : ∀ g args k, .app g args k ∈ f.body → Means X I (F.fn g) k (means g)) (x : List W) :
    (fnCtx A le means keep flush f).Valid A D X R F ∧ Sats F (f.nodes F.fn x) (revOf f.body f.nIn []) ∧ Ends (fnCtx A le means keep flush f) given f.nIn (revOf f.body f.nIn []) (ok (fnCtx A le means keep flush f)) := by
  simp only [onFn, Bool.and_eq_true, Option.any_eq_true, Option.bind_eq_some_iff] at c
  obtain ⟨wf, t, ⟨s, e1, e2⟩, e3⟩ := c
  refine ⟨⟨rfl, rfl, o, hl, fun g e he => ?_, by simp [fnCtx], by simp [fnCtx], by simp [fnCtx]⟩, revOf_sats (f.nodes_sat F x wf) nofun, t, .more (j := 0) (.start e1) rfl e2, e3⟩
  obtain ⟨a, ha, q⟩ := List.mem_filterMap.1 (keyed_mem he)
  split at q <;> cases q
  exact M _ _ _ ha

/-- STATUS: a function on words that passes the check gives what the expected tree gives, over units that mean their lanes. -/
theorem fn_takes {le means} {f : Fn} {keep given want e} {E : Expected} (o : A.ordered = true) (hl : le = X.le) (N : E.Natural) (x : Expects A E e)
    (c : onFn A le means keep true given f (fun c => c.gives f.outs want (fun _ _ => false) e) = true) (M : ∀ g args k, .app g args k ∈ f.body → Means X I (F.fn g) k (means g)) (w : List W) :
    Takes C R X given w (f.eval F w) want E :=
  let ⟨V, S, h⟩ := onFn_ends (D := default) o hl c M w; gives_takes V S (f.nodes_in F w) h (fun _ => id) N x
theorem fn_spurns {le means} {f : Fn} {keep given want h n m} (o : A.ordered = true) (hl : le = X.le)
    (c : onFn A le means keep false given f (fun c s => c.refuses s f.outs want (loaded h n, .num m)) = true) (M : ∀ g args k, .app g args k ∈ f.body → Means X I (F.fn g) k (means g)) (w : List W) :
    Spurns X given w (f.eval F w) want h n m :=
  let ⟨V, S, e⟩ := onFn_ends (D := default) (R := R) o hl c M w; fun _ G => refuses_sound V S (f.nodes_in F w) G e

end NistP.Small
