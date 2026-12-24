import NistP.Small.Check.Way
import NistP.Small.Text.Veil
import NistP.Edge.Sym.PathSound
/-! # Paths as functions on words, from the statements of the executor -/
namespace NistP.Small
open Isa Isa.Sym NistP.Word NistP.Edge NistP.Edge.Sym
variable {F : Calls} {σ : Nat → W}

def Sats (F : Calls) (σ : Nat → W) (r : Rev) : Prop := ∀ e ∈ r, e.2.Sat F σ e.1
theorem Sats.drop {r : Rev} (h : Sats F σ r) (m : Nat) : Sats F σ (r.drop m) := fun e he => h e (List.mem_of_mem_drop he)

theorem below_all {k} : ∀ {l : List Atom}, below k l = true → l.all (·.lt k) = true
  | [], _ => rfl
  | .c _ :: r, h => by simpa [Atom.lt] using below_all (l := r) h
  | .n i :: r, h => by
    simp only [below] at h
    cases c : Nat.blt i k <;> simp only [c, cond_true, cond_false, reduceCtorEq] at h
    simpa [Atom.lt, Nat.blt_eq.mp c] using below_all h

def Fine (r : Rev) : Prop := ∀ e ∈ r, fineAt e = true
theorem Fine.nil : Fine [] := nofun
theorem Fine.more : ∀ {r : Rev} {m}, Fine (r.drop m) → fineN r m = true → Fine r
  | _, 0, h, _ => h
  | [], _ + 1, _, _ => nofun
  | e :: r, m + 1, h, c => by
    simp only [fineN] at c
    cases q : fineAt e <;> simp only [q, cond_true, cond_false, reduceCtorEq] at c
    exact List.forall_mem_cons.2 ⟨q, Fine.more h c⟩

theorem wf_snoc : ∀ (l : List Stmt) (s : Stmt) (i : Nat), wfBody i (l ++ [s]) = (wfBody i l && s.atoms.all (·.lt (i + (l.map (·.width)).sum)))
  | [], _, _ => by simp [wfBody]
  | t :: l, s, i => by simp [wfBody, wf_snoc l, Nat.add_assoc, Bool.and_assoc]

theorem chain_wf {base} : ∀ {r : Rev} {next}, Chain base r next → Fine r →
    next = base + ((r.map (·.2)).reverse.map (·.width)).sum ∧ wfBody base (r.map (·.2)).reverse = true ∧ noAssertBody (r.map (·.2)).reverse = true
  | [], _, c, _ => ⟨by simpa [Chain] using c, rfl, rfl⟩
  | (i, s) :: r, _, c, f => by
    obtain ⟨e, w, a⟩ := chain_wf c.2 fun e he => f e (.tail _ he)
    have := f _ (.head _)
    refine ⟨by rw [c.1]; simp at e ⊢; omega, ?_, ?_⟩
    · simp only [List.map_cons, List.reverse_cons, wf_snoc, w, Bool.true_and, ← e]
      cases s <;> first | exact below_all this | cases this
    · simp only [noAssertBody, List.map_cons, List.reverse_cons, List.all_append, Bool.and_eq_true] at a ⊢
      exact ⟨a, by cases s <;> first | rfl | cases this⟩

instance : Nonempty Bld := ⟨Bld.init 0⟩
def Bld.fn (b : Bld) (outs : List Atom) : Fn := ⟨b.base, b.body, outs⟩

theorem fine_finish {b : Bld} (h : Fine b.rev) : finish b = true := by
  have := chain_wf b.inv.chain h
  simp only [finish, Bld.body, this.2.1, this.2.2, Bool.and_self]

theorem fine_sats {b : Bld} (h : Fine b.rev) (outs x) : Sats F ((Bld.fn b outs).nodes F.fn x) b.rev :=
  fun e he => by have := (finish_holds (F := F) (fine_finish h) outs x e he).1; revert this; cases e.2 <;> exact id

/-- If the tested words, which are the first results of g, are as the path says, the call ends with the other results. -/
def Follows (P : Program) (Y : Outside) (F : Calls) (u : Sum) (π : List Bool) (g : Fn) : Prop :=
  ∀ m args x, P.Loaded m → Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) →
    (∀ z ∈ (g.eval F x).zip π, (z.1 ≠ 0 ↔ z.2 = true)) → Call P Y u.name args m (u.Gives m args ((g.eval F x).drop π.length))

theorem follows_pathFn {P Y rules sums u π fuel h} (t : ∀ i x, F.pre i x) (hr : ∀ r ∈ rules, r.Ok F) (hs : ∀ v ∈ sums, v.Holds P Y F)
    (e : pathFn (pathEnv P rules sums u π) u fuel = some h) : Follows P Y F u π h := fun _ _ _ ld I pw on => pathFn_sound t hr hs e ld I pw on

/-- The executor gets through the path, and these are its statements and results. -/
def Walked (P : Program) (rules : List Rule) (sums : List Sum) (u : Sum) (π : List Bool) (outs : List Atom) (b : Bld) : Prop :=
  ∃ n o s, whole (pathEnv P rules sums u π) u n = some (nodesFrom 0 b.base, o, s) ∧ closeOut π o s = some (outs, b) ∧ Fine b.rev

theorem Walked.fine {P rules sums u π outs b} (h : Walked P rules sums u π outs b) : Fine b.rev := let ⟨_, _, _, _, _, f⟩ := h; f

theorem sat_snoc : ∀ (l : List Stmt) (s : Stmt) (i : Nat), Sat F σ i l → s.Sat F σ (i + (l.map (·.width)).sum) → Sat F σ i (l ++ [s])
  | [], _, _, _, h => ⟨h, trivial⟩
  | t :: l, s, i, a, h => ⟨a.1, sat_snoc l s _ a.2 (by simpa [Nat.add_assoc] using h)⟩

theorem sat_of_sats {base} : ∀ {r : Rev} {next}, Chain base r next → Fine r → Sats F σ r → Sat F σ base (r.map (·.2)).reverse
  | [], _, _, _, _ => trivial
  | (i, s) :: r, _, c, f, h => by
    have f' : Fine r := fun e he => f e (.tail _ he)
    simp only [List.map_cons, List.reverse_cons]
    exact sat_snoc _ _ _ (sat_of_sats c.2 f' fun e he => h e (.tail _ he)) ((chain_wf c.2 f').1 ▸ h _ (.head _))

theorem nodesFrom_den : ∀ (k i j : Nat), j < k → ((nodesFrom i k).map (den σ)).getD j 0 = σ (i + j)
  | _ + 1, _, 0, _ => rfl
  | k + 1, i, j + 1, h => by simpa [nodesFrom, Nat.add_assoc, Nat.add_comm 1] using nodesFrom_den k (i + 1) j (by omega)

theorem closeOut_some {π o s outs b} (e : closeOut π o s = some (outs, b)) (fine : Fine b.rev) : s.tests.reverse.length = π.length ∧ s.b.le b ∧ below b.next outs = true ∧
    ∀ F σ, b.Holds F σ → outs.map (·.eval σ) = (s.tests.reverse ++ o).map (den σ) ∧ ((∀ z ∈ s.tests.reverse.zip π, (den σ z.1 ≠ 0 ↔ z.2 = true)) → den σ s.fault = 0) := by
  simp only [closeOut, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, guard] at e
  obtain ⟨_, c, ⟨_, b3⟩, e2, ⟨outs', b4⟩, e6, _, lt, q⟩ := e
  obtain ⟨h1, h2⟩ : outs' = outs ∧ b4 = b := Prod.mk.inj q
  subst outs' b4
  split at c
  case isFalse => cases c
  clear c; rename_i c
  split at lt
  case isFalse => cases lt
  clear lt; rename_i lt
  replace c : s.tests.reverse.length = π.length := Nat.eq_of_beq_eq_true c
  replace e2 := bind_some e2; obtain ⟨f, b1, e3, e2⟩ := e2
  replace e2 := bind_some e2; obtain ⟨q, b2, e4, e2⟩ := e2
  obtain ⟨rfl, rfl⟩ := check_some e2
  have g3 := fun F σ => strays_good (F := F) (σ := σ) _ _ _ _ _ e3
  have g4 := fun F σ => same_good (F := F) (σ := σ) _ _ _ _ _ e4
  have l4 := (toAtoms_sound e6).1
  let F0 : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
  exact ⟨c, Bld.le_trans (g3 F0 fun _ => 0).1 (Bld.le_trans (g4 F0 fun _ => 0).1 l4), lt, fun F σ hb => ⟨toAtoms_vals e6 hb (by simp) (vals_den _),
    fun on => ((g4 F σ).2 (hb.mono l4) rfl).trans ((g3 F σ).2 (hb.mono (Bld.le_trans (g4 F σ).1 l4)) rfl on)⟩⟩

theorem agree_below {base r next} {τ : Nat → W} (c : Chain base r next) (f : Fine r) (a : Sats F σ r) (b : Sats F τ r) (h : ∀ j < base, τ j = σ j) : ∀ j < next, τ j = σ j := by
  have cw := chain_wf c f
  rw [cw.1]
  exact Text.sat_unique (F := F) _ _ cw.2.1 (sat_of_sats c f a) (sat_of_sats c f b) h

theorem Walked.follows {P Y rules sums u π outs b} (h : Walked P rules sums u π outs b) (t : ∀ i x, F.pre i x) (hr : ∀ r ∈ rules, r.Ok F) (hs : ∀ v ∈ sums, v.Holds P Y F) :
    Follows P Y F u π (Bld.fn b outs) := by
  obtain ⟨n, o, s, e1, e, fine⟩ := h
  intro m args x ld I pw on
  obtain ⟨c, le, lt, k⟩ := closeOut_some e fine
  obtain ⟨σ, hb, ex, call⟩ := whole_sound (pathEnv_ok t hr hs) rfl rfl e1 le (fine_finish fine) ld I pw
  have same := agree_below b.inv.chain fine (fun e he => (hb e he).1) (fine_sats fine outs x) fun j hj => by
    rw [Fn.nodes_in F (Bld.fn b outs) x j hj, ← ex]
    simpa using nodesFrom_den (σ := σ) _ 0 j hj
  have ev : (Bld.fn b outs).eval F x = (s.tests.reverse ++ o).map (den σ) :=
    (List.map_congr_left fun a ha => Atom.eval_congr same (List.all_eq_true.1 (below_all lt) a ha)).trans (k F σ hb).1
  rw [ev, List.map_append] at on ⊢
  rw [List.drop_left' (by simpa using c)]
  refine call ((k F σ hb).2 fun z hz => on (den σ z.1, z.2) ?_)
  rw [← List.append_nil π, List.zip_append (by simpa using c), List.zip_map_left]
  exact List.mem_append_left _ (List.mem_map.2 ⟨z, hz, rfl⟩)

/-! ## Small functions among the statements -/

theorem same_eq {a b : Atom} (h : a.same b = true) : a = b := by
  cases a <;> cases b <;> simp only [Atom.same, Nat.beq_eq, reduceCtorEq] at h
  · rw [BitVec.eq_of_toNat_eq h]
  · rw [h]

theorem eat_some {a} : ∀ {k d l r}, eat a k d l = some r → r = l.drop k ∧ ∀ j < k, l.getD j (.c 0) = shifted (d + j) a
  | 0, _, _, _, e => by cases e; simp
  | k + 1, d, b :: l, r, e => by
    simp only [eat] at e
    cases c : (shifted d a).same b <;> simp only [c, cond_true, cond_false, reduceCtorEq] at e
    refine ⟨(eat_some e).1, fun j hj => ?_⟩
    cases j with
    | zero => exact (same_eq c).symm
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using (eat_some e).2 j (by omega)

theorem Rope.eats_some : ∀ {t : Rope} {lo hi l r}, t.eats lo hi l = some r → r = l.drop (hi - lo) ∧ ∀ p, lo ≤ p → p < hi → t.get p = l.getD (p - lo) (.c 0)
  | .leaf lo a, lo', hi, l, r, e => by
    simp only [Rope.eats] at e
    cases c : Nat.beq lo lo' && Nat.ble lo hi <;> simp only [c, cond_true, cond_false, reduceCtorEq] at e
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at c
    obtain ⟨rfl, -⟩ := c
    exact ⟨(eat_some e).1, fun p a b => by rw [(eat_some e).2 _ (by omega), Nat.zero_add]; rfl⟩
  | .split q a b, lo, hi, l, r, e => by
    simp only [Rope.eats] at e
    cases c : Nat.ble lo q && Nat.ble q hi <;> simp only [c, cond_true, cond_false, reduceCtorEq] at e
    simp only [Bool.and_eq_true, Nat.ble_eq] at c
    obtain ⟨m, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨rfl, a1⟩ := Rope.eats_some e1
    obtain ⟨rfl, a2⟩ := Rope.eats_some e2
    refine ⟨by rw [List.drop_drop]; congr 1; omega, fun p h1 h2 => ?_⟩
    simp only [Rope.get]
    cases z : Nat.blt p q
    · have : q ≤ p := by rw [← Nat.not_lt, ← Nat.blt_eq, z]; simp
      rw [cond_false, a2 p this h2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]; congr 2; omega
    · exact a1 p h1 (Nat.blt_eq.mp z)

theorem Rope.over_eq {t : Rope} {n l} (e : (t.eats 0 n l).isSome = true) (p) : t.over n l p = l.getD p (.c 0) := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 e
  unfold Rope.over
  cases z : Nat.blt p n
  · rfl
  · exact (Rope.eats_some e).2 p (Nat.zero_le _) (Nat.blt_eq.mp z)

namespace Back
variable {β : Back}
def val (β : Back) (σ : Nat → W) (j : Nat) : W := (β.at j).eval σ
theorem atom_eval (a : Atom) : a.eval (β.val σ) = (β.atom a).eval σ := by cases a <;> rfl

theorem atoms_eq : ∀ {l r}, β.atoms l r = true → r = l.map β.atom
  | [], [], _ => rfl
  | a :: l, b :: r, h => by
    simp only [atoms] at h
    cases c : (β.atom a).same b <;> simp only [c, cond_true, cond_false, reduceCtorEq] at h
    rw [atoms_eq h, ← same_eq c]; rfl

theorem slices_eq : ∀ {l r}, β.slices l r = true → catNat (β.val σ) l = catNat σ r
  | [], [], _ => rfl
  | a :: l, b :: r, h => by
    simp only [slices] at h
    cases c : (β.atom a.src).same b.src && Nat.beq a.lo b.lo && Nat.beq a.len b.len <;> simp only [c, cond_true, cond_false, reduceCtorEq] at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at c
    simp only [catNat, slices_eq h, atom_eval, same_eq c.1.1, c.1.2, c.2]

theorem run_eq {j i} : ∀ {w}, β.run j i w = true → ∀ q < w, β.val σ (j + q) = σ (i + q)
  | w + 1, h, q, hq => by
    simp only [run] at h
    cases c : (β.at (j + w)).same (.n (i + w)) <;> simp only [c, cond_true, cond_false, reduceCtorEq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with l | rfl
    · exact run_eq h q l
    · rw [val, same_eq c]; rfl

theorem stmt_sat {t s j i} (h : β.stmt t s = true) (r : β.run j i t.width = true) (e : s.Sat F σ i) : t.Sat F (β.val σ) j := by
  have one (w : t.width = 1) : β.val σ j = σ i := run_eq r 0 (by omega)
  cases t <;> cases s <;> simp only [stmt, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, reduceCtorEq] at h
  · have := atoms_eq h.2
    simp only [List.map_cons, List.cons.injEq] at this
    simp only [Stmt.Sat, one rfl, atom_eval, h.1] at e ⊢
    rw [e, this.1, this.2.1, this.2.2.1]
  · simp only [Stmt.Sat, one rfl, catEval, slices_eq h] at e ⊢; exact e
  · have := atoms_eq h
    simp only [List.map_cons, List.cons.injEq] at this
    simp only [Stmt.Sat, one rfl, atom_eval] at e ⊢
    rw [e, this.1, this.2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    rename_i x l _ _
    cases l[((β.atom x).eval σ).toNat]? <;> rfl
  · intro q hq
    rw [run_eq r q hq, e q (h.1.2 ▸ hq), atoms_eq h.2, h.1.1, List.map_map]
    exact congrArg (fun l => (F.fn _ l).getD q 0) (List.map_congr_left fun a _ => (atom_eval a).symm)

theorem body_sat : ∀ {l j ds} {r : Rev}, β.body l j ds r = true → Sats F σ r → ∀ n, j = n + (l.map (·.width)).sum → Sat F (β.val σ) n l.reverse
  | [], _, _, _, _, _, _, _ => trivial
  | t :: l, j, d :: ds, r, h, S, n, e => by
    simp only [body] at h
    split at h
    case h_2 => cases h
    rename_i i s r' q
    have S' : Sats F σ ((i, s) :: r') := q ▸ S.drop d
    cases c : β.stmt t s && Nat.ble t.width j && β.run (j - t.width) i t.width <;> simp only [c, cond_true, cond_false, reduceCtorEq] at h
    simp only [Bool.and_eq_true] at c
    simp only [List.map_cons, List.sum_cons] at e
    rw [List.reverse_cons]
    refine sat_snoc _ _ _ (body_sat h (fun x hx => S' x (.tail _ hx)) n (by omega)) ?_
    rw [List.map_reverse, List.sum_reverse, show n + (l.map (·.width)).sum = j - t.width by omega]
    exact stmt_sat c.1.1 c.2 (S' _ (.head _))
end Back

theorem sat_congr {τ : Nat → W} : ∀ {l : List Stmt} {n}, wfBody n l = true → Sat F σ n l → (∀ j < n + (l.map (·.width)).sum, τ j = σ j) → Sat F τ n l
  | [], _, _, _, _ => trivial
  | s :: l, n, w, S, h => by
    simp only [wfBody, Bool.and_eq_true, List.all_eq_true, List.map_cons, List.sum_cons] at w h
    exact ⟨Text.atoms_congr (fun a ha => Atom.eval_congr (fun j hj => h j (by omega)) (w.1 a ha)) (fun j hj => h _ (by omega)) S.1, sat_congr w.2 S.2 fun j hj => h j (by omega)⟩

theorem nodes_of_sat {g : Fn} {τ : Nat → W} (w : wfBody g.nIn g.body = true) (S : Sat F τ g.nIn g.body) :
    ∀ j < g.nIn + (g.body.map (·.width)).sum, g.nodes F.fn ((List.range g.nIn).map τ) j = τ j :=
  Text.sat_unique (F := F) _ _ w S (g.nodes_sat F _ w) fun j hj => by rw [g.nodes_in F _ j hj]; simp [hj]

theorem app_eval {n f args k} {body : List Stmt} {τ : Nat → W} {top} (w : wfBody n body = true) (S : Sat F τ n body) (t : top = n + (body.map (·.width)).sum) (a : below top args = true) :
    Fn.eval F ⟨n, body ++ [.app f args k], (List.range k).map fun j => .n (top + j)⟩ ((List.range n).map τ) = (List.range k).map ((F.fn f (args.map (·.eval τ))).getD · 0) := by
  let τ' (j : Nat) : W := if j < top then τ j else (F.fn f (args.map (·.eval τ))).getD (j - top) 0
  have ag : ∀ j < top, τ' j = τ j := fun j hj => if_pos hj
  have w' : wfBody n (body ++ [.app f args k]) = true := by rw [wf_snoc, w, ← t, Bool.true_and]; exact below_all a
  have S' : Sat F τ' n (body ++ [.app f args k]) := by
    refine sat_snoc _ _ _ (sat_congr w S (t ▸ ag)) fun j hj => ?_
    rw [← t, show args.map (·.eval τ') = args.map (·.eval τ) from List.map_congr_left fun x hx => Atom.eval_congr ag (List.all_eq_true.1 (below_all a) x hx)]
    simp only [τ', show ¬ top + j < top by omega, if_false, Nat.add_sub_cancel_left]
  have := nodes_of_sat (g := ⟨n, body ++ [.app f args k], (List.range k).map fun j => .n (top + j)⟩) w' S'
  rw [show (List.range n).map τ = (List.range n).map τ' from List.map_congr_left fun j hj => (ag j (by have := List.mem_range.1 hj; omega)).symm]
  simp only [Fn.eval, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  refine (this (top + j) (by have := List.mem_range.1 hj; simp only [List.map_append, List.sum_append, ← Nat.add_assoc, ← t]; simp [Stmt.width]; omega)).trans ?_
  simp only [τ', show ¬ top + j < top by omega, if_false, Nat.add_sub_cancel_left]

theorem Law.eval {L : Law} (h : L.formed = true) {τ : Nat → W} (S : Sat F τ L.n L.body.reverse) : L.fn.eval F ((List.range L.n).map τ) = L.outs.map (·.eval τ) := by
  simp only [Law.formed, Bool.and_eq_true, beq_iff_eq] at h
  exact List.map_congr_left fun x hx => Atom.eval_congr (fun j hj => nodes_of_sat (g := L.fn) h.1.2 S j (by simpa [Law.fn, List.sum_reverse, ← h.1.1] using hj)) (List.all_eq_true.1 (below_all h.2) x hx)

theorem Law.calls_eq {T d f args} {L : Law} (I : Inlines F T) (h : L.formed = true) (c : L.calls T d f args = true) {τ : Nat → W} (S : Sat F τ L.n L.body.reverse) :
    L.outs.map (·.eval τ) = (List.range L.outs.length).map ((F.fn f (args.map (·.eval τ))).getD · 0) := by
  simp only [Law.calls, Bool.and_eq_true] at c
  have := sameFn_sound I c.2 ((List.range L.n).map τ)
  rwa [L.eval h S, app_eval (body := []) (top := L.n) rfl trivial rfl c.1] at this

def Pair.Holds (F : Calls) (L : Pair) : Prop := L.top = L.n + (L.body.map (·.width)).sum ∧ ∀ τ : Nat → W, Sat F τ L.n L.body.reverse →
  (List.range L.k).map ((F.fn L.f (L.a.map (·.eval τ))).getD · 0) = (List.range L.k).map ((F.fn L.g (L.b.map (·.eval τ))).getD · 0)

theorem Pair.holds {T d} {L : Pair} (h : L.ok T d = true) (I : Inlines F T) : L.Holds F := by
  simp only [Pair.ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨t, w⟩, a⟩, b⟩, s⟩ := h
  refine ⟨t, fun τ S => ?_⟩
  have t' : L.top = L.n + (L.body.reverse.map (·.width)).sum := by simpa [List.sum_reverse] using t
  have := sameFn_sound I s ((List.range L.n).map τ)
  rwa [Pair.side, Pair.side, app_eval w S t' a, app_eval w S t' b] at this

theorem adding_get {α} : ∀ {l : List α} {t k i x}, (adding t k l).get i = some x → t.get i = some x ∨ x ∈ l
  | [], _, _, _, _, h => .inl h
  | a :: l, t, k, i, x, h => (adding_get (l := l) h).elim (fun h => by
      rw [Trie.get_set] at h
      split at h
      · cases h; exact .inr (.head _)
      · exact .inl h) fun h => .inr (.tail _ h)

def Ask.value (F : Calls) (σ : Nat → W) (a : Ask) : List W := (List.range a.width).map ((F.fn a.f (a.args.map (·.eval σ))).getD · 0)

theorem every_sats {k} : ∀ {r : Rev} {c j t}, Sats F σ r → (∀ i x, t.get i = some x → Sats F σ x) → ∀ i x, (every k r c j t).get i = some x → Sats F σ x
  | [], _, _, _, _, h => h
  | _ :: r, 0, _, _, S, h => every_sats (r := r) (S.drop 1) fun i x e => by
    rw [Trie.get_set] at e
    split at e
    · cases e; exact S
    · exact h i x e
  | _ :: r, _ + 1, _, _, S, h => every_sats (r := r) (S.drop 1) h

theorem uses_sound {laws : Trie Pair} {parts : Trie Rev} (L : ∀ k x, laws.get k = some x → x.Holds F) (S : ∀ i x, parts.get i = some x → Sats F σ x) :
    ∀ {l h}, usesOk laws parts l h = true → ∀ x ∈ l, x.1.value F σ = x.2.value F σ
  | [], _, _ => nofun
  | x :: l, h :: r, c => by
    simp only [usesOk, Bool.and_eq_true] at c
    refine List.forall_mem_cons.2 ⟨?_, uses_sound L S c.2⟩
    replace c := c.1
    unfold Use.ok at c
    split at c
    case h_2 => cases c
    rename_i p e
    simp only [Bool.and_eq_true, Nat.beq_eq] at c
    obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := c
    have := (L _ _ e).2 _ (Back.body_sat c7 (by cases q : parts.get h.part; exact nofun; exact S _ _ q) _ (L _ _ e).1)
    simpa only [Ask.value, ← c1, ← c2, ← c3, ← c4, Back.atoms_eq c5, Back.atoms_eq c6, List.map_map, Function.comp_def, ← Back.atom_eval] using this

/-! ## Ways -/

def Way.Walked (P : Program) (rules : List Rule) (sums : List Sum) (u : Sum) (w : Way) : Prop :=
  ∃ n o s b, whole (pathEnv P rules sums u w.π) u n = some (nodesFrom 0 b.base, o, s) ∧ closeOut w.π o s = some (w.outs, b) ∧ Fine b.rev ∧ s.tests.reverse = w.tests ∧ b.base = w.base ∧ b.rev = w.rev

/-- The executor gets through some paths, which pass the check. -/
def Walks (P : Program) (rules : List Rule) (sums : List Sum) (u : Sum) {H : Type} (check : List Way → H → Bool) : Prop :=
  ∃ ws h, (∀ w ∈ ws, w.Walked P rules sums u) ∧ check ws h = true

theorem Walks.of {P rules sums u H l search} {check : List Way → H → Bool} (h : runWays P rules sums u l search check = true) : Walks P rules sums u check := by
  simp only [runWays, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨πs, -, -, c⟩ := h
  refine ⟨_, _, fun w hw => ?_, c⟩
  obtain ⟨π, -, e⟩ := List.mem_filterMap.1 hw
  simp only [runWay, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, guard] at e
  obtain ⟨⟨ins, o, s⟩, e1, ⟨l, b⟩, e2, _, c, rfl⟩ := e
  split at c <;> cases c
  rename_i c
  simp only [Bool.and_eq_true, beq_iff_eq] at c
  exact ⟨_, o, s, b, c.1 ▸ e1, e2, Fine.more (by simp [Fine]) c.2, rfl, rfl, rfl⟩

theorem Walks.same {P rules sums u rules' sums' u' H} {check : List Way → H → Bool} (a : rules = rules') (b : sums = sums') (c : u = u') (h : Walks P rules' sums' u' check) : Walks P rules sums u check :=
  a ▸ b ▸ c ▸ h

def Way.at (w : Way) (F : Calls) (x : List W) : Nat → W := w.fn.nodes F.fn x

structure Way.Good (P : Program) (Y : Outside) (F : Calls) (u : Sum) (w : Way) : Prop where
  chain : ∃ next, Chain w.base w.rev next ∧ below next w.outs = true
  fine : Fine w.rev
  sats : ∀ x, Sats F (w.at F x) w.rev
  follows : Follows P Y F u w.π w.fn
  tests : w.tests.length = w.π.length ∧ ∀ x, (w.fn.eval F x).take w.π.length = w.tests.map (den (w.at F x))

theorem Way.Walked.good {P Y rules sums u} {w : Way} (h : w.Walked P rules sums u) (t : ∀ i x, F.pre i x) (hr : ∀ r ∈ rules, r.Ok F) (hs : ∀ v ∈ sums, v.Holds P Y F) : w.Good P Y F u := by
  obtain ⟨π, tests, outs, base, rev⟩ := w
  obtain ⟨n, o, s, b, e1, e2, f, rfl, rfl, rfl⟩ := h
  obtain ⟨c, -, lt, k⟩ := closeOut_some e2 f
  refine ⟨⟨_, b.inv.chain, lt⟩, f, fine_sats f outs, Walked.follows ⟨n, o, s, e1, e2, f⟩ t hr hs, c, fun x => ?_⟩
  have := (k (total F) _ (finish_holds (F := F) (fine_finish f) outs x)).1
  rw [List.map_append] at this
  exact (congrArg (List.take _) this).trans (List.take_left' (by simpa using c))

theorem anyDirty_false {k base t} : ∀ {l}, anyDirty k base t l = false → ∀ a ∈ l, dirty k base t a = false
  | [], _ => nofun
  | a :: l, h => by
    simp only [anyDirty] at h
    cases c : dirty k base t a <;> simp only [c, cond_true, cond_false, reduceCtorEq] at h
    exact List.forall_mem_cons.2 ⟨c, anyDirty_false h⟩

theorem dirty_node {k base t i} : dirty k base t (.n i) = if i < base then decide (i < k) else t.testBit (i - base) := by
  simp only [dirty, Nat.testBit]
  by_cases c : i < base
  · simp only [Nat.blt_eq.mpr c, cond_true, c, if_true]; cases q : Nat.blt i k <;> simp [← Nat.blt_eq, q]
  · rw [show Nat.blt i base = false from Bool.eq_false_iff.2 (mt Nat.blt_eq.mp c), cond_false, if_neg c]
    show Nat.beq ((t >>> (i - base)) &&& 1) 1 = _
    rw [Nat.and_comm 1, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (t >>> (i - base)) with h | h <;> rw [h] <;> rfl

theorem taint_same {k base} {τ : Nat → W} (h : ∀ i < base, k ≤ i → σ i = τ i) : ∀ {r : Rev} {next}, Chain base r next → Fine r → Sats F σ r → Sats F τ r →
    base ≤ next ∧ ∀ i < next, dirty k base (taint k base r) (.n i) = false → σ i = τ i
  | [], _, c, _, _, _ => by cases (c : _ = _); exact ⟨Nat.le_refl _, fun i hi d => h i hi (by simpa [dirty_node, hi] using d)⟩
  | (j, s) :: r, _, c, f, a, b => by
    obtain ⟨le, ih⟩ := taint_same h c.2 (fun e he => f e (.tail _ he)) (a.drop 1) (b.drop 1)
    rw [c.1, show taint k base ((j, s) :: r) = spread k base (taint k base r) (j, s) by simp [taint]]
    refine ⟨by omega, fun i hi d => ?_⟩
    have bit (q) : (Nat.lor (taint k base r) (Nat.shiftLeft (2 ^ s.width - 1) (j - base))).testBit q = ((taint k base r).testBit q || (decide (j - base ≤ q) && decide (q - (j - base) < s.width))) := by
      show (_ ||| (_ <<< _) : Nat).testBit q = _
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    unfold spread at d
    cases z : anyDirty k base (taint k base r) s.atoms <;> simp only [z, cond_true, cond_false] at d
    · by_cases lt : i < j
      · exact ih i lt d
      have e (x) (hx : x ∈ s.atoms) : x.eval σ = x.eval τ := by
        have := List.all_eq_true.1 (below_all (k := j) (l := s.atoms) (by have := f _ (.head _); cases s <;> first | exact this | cases this)) x hx
        cases x with
        | c => rfl
        | n q => exact ih q (by simpa [Atom.lt] using this) (anyDirty_false z _ hx)
      rw [show i = j + (i - j) by omega, Text.sat_value.1 (a _ (.head _)) _ (show _ < s.width by omega), Text.sat_value.1 (b _ (.head _)) _ (show _ < s.width by omega), Text.value_congr e]
    · rw [dirty_node] at d
      by_cases lt : i < j
      · refine ih i lt ?_
        rw [dirty_node]; split <;> simp_all
      · rw [if_neg (by omega), bit] at d
        simp at d; omega

theorem den_congr {τ : Nat → W} {v : SV} (h : ∀ a ∈ sources v, a.eval σ = a.eval τ) : den σ v = den τ v := by
  have c (l : List Slice) (k : ∀ a ∈ l.map (·.src), a.eval σ = a.eval τ) : catEval σ l = catEval τ l := by
    rw [catEval, catEval, catNat_eq l fun s hs => k _ (List.mem_map_of_mem hs)]
  cases v <;> try rfl
  · exact h _ (.head _)
  · exact c _ h
  · simp only [sources, List.map_append, List.mem_append] at h
    simp only [den, c _ fun a m => h a (.inl (.inl m)), c _ fun a m => h a (.inl (.inr m)), c _ fun a m => h a (.inr m)]

theorem sameRev_eq : ∀ {a b}, sameRev a b = true → a = b
  | [], [], _ => rfl
  | a :: l, b :: r, h => by
    simp only [sameRev] at h
    cases c : Nat.beq a.1 b.1 && a.2.same b.2 <;> simp only [c, cond_true, cond_false, reduceCtorEq] at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at c
    rw [sameRev_eq h, Prod.ext c.1 (Stmt.eq_of_same c.2)]

theorem chain_drop {base} : ∀ {r : Rev} {next} (i), Chain base r next → Chain base (r.drop i) (nextOf base (r.drop i)) ∧ nextOf base (r.drop i) ≤ next
  | [], _, _, c => by cases (c : _ = _); simp [Chain, nextOf]
  | _ :: _, _, 0, c => ⟨⟨rfl, c.2⟩, Nat.le_of_eq c.1.symm⟩
  | _ :: r, _, i + 1, c => ⟨(chain_drop i c.2).1, Nat.le_trans (chain_drop i c.2).2 (c.1 ▸ Nat.le_add_right ..)⟩

end NistP.Small
