import Gyre.Async.Quantum.Proof.Hashed.Local
import Gyre.Async.Quantum.Proof.Hashed.SignAct
import Gyre.Async.Quantum.Proof.Hashed.WitDeal
import Gyre.Async.Witness.Keygen.Upto
/-! # The trees of the dealings of a counted run, and heads that are all different -/
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Sign
open Gyre.Async Gyre.Async.Ctx Gyre.Async.Basic Gyre.Async.JoinRun Gyre.Async.Dealing Gyre.Async.Hashed.Loc Classical
section
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] {c : Ctx K A ℕ} {σ σ' : State ℕ A}
/-- The dealing that an action makes, if any. -/
def newDeal (c : Ctx K A ℕ) (σ : State ℕ A) : Act ℕ A → Option (Sid ℕ A × ℕ × Header ℕ A)
  | .loc pid (.deal (.deal s b ks N)) => (σ.running pid).bind fun x => (c.live x s).bind fun y =>
      (c.prevFor .none x s b).map fun prev => (s, y.1, c.mkHeader s y.1 prev N ks y.2)
  | _ => none
theorem dealt_step (J : Dealing.Inv c σ) (J' : Dealing.Inv c σ') {a} (h : c.step .none a σ = some σ') {s i H}
    (d : Dealing.Dealt σ' s i H) : Dealing.Dealt σ s i H ∨ newDeal c σ a = some (s, i, H) := by
  obtain ⟨x', hx', ks, sh, hj, hd⟩ := d
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hx'
  have same {x} (hx : σ.procs[m]? = some x) {j sh'} (k : Fact.joined s j sh' ∈ x.mem) : j = i := by
    obtain ⟨x'', e, l⟩ := step_later h hx
    obtain rfl := Option.some.inj (hm.symm.trans e)
    exact ((J'.once _ hx').2 _ _ _ _ _ (l.mem _ k) hj).1
  rcases mem_origin h hm hd with ⟨x, hx, k⟩ | ⟨x, fs, hx, hA, k⟩
  · obtain ⟨-, j, sh', k', -⟩ := J.facts x (List.mem_of_getElem? hx) _ k
    exact .inl ⟨x, List.mem_of_getElem? hx, ks, sh', same hx k' ▸ k', k⟩
  right
  cases a with
  | approve => obtain ⟨-, -, rfl⟩ := hA; simp at k
  | arrive => obtain ⟨-, _, -, -, rfl⟩ := hA; simpa [factKind] using Basic.take_kinds _ k
  | inject => obtain ⟨-, -, rfl⟩ := hA; simpa [factKind] using Basic.take_kinds _ k
  | loc pid b =>
    obtain ⟨rfl, r, hr, rfl⟩ := hA
    have hk := act_kinds hr _ k
    cases b with
    | deal b =>
      cases b with
      | deal s' b ks' N =>
        have e : ∀ d : Ctx K A ℕ, d.asDealer .none = d := fun d => rfl
        simp only [Ctx.act, Ctx.actDealing, Ctx.actDeal, e, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
          Option.some.injEq] at hr
        obtain ⟨y, hy, prev, hp, -, rfl⟩ := hr
        simp only [List.mem_append, List.mem_cons, List.mem_map, reduceCtorEq, Fact.dealt.injEq, List.not_mem_nil,
          or_false, and_false, exists_false] at k
        obtain ⟨rfl, rfl, rfl⟩ := k
        simp only [newDeal, hx, hy, hp, Option.bind_some, Option.map_some, same (running_some.1 hx).1 (live_joined hy)]
      | _ => simp [actKinds, dealKinds, factKind] at hk
    | out b => cases b <;> simp [actKinds, outKinds, factKind] at hk
    | _ => simp [actKinds, calcKinds, factKind] at hk
  | _ => exact hA.elim
theorem dealings (hG : c.Good) {n} (h : Kg.Upto c .none n .init σ) : ∃ l : List (Sid ℕ A × ℕ × Header ℕ A), l.length ≤ n ∧
    ∀ s i H, Dealing.Dealt σ s i H ↔ (s, i, H) ∈ l := by
  suffices ∃ l : List (Sid ℕ A × ℕ × Header ℕ A), l.length ≤ n ∧ ∀ s i H, Dealing.Dealt σ s i H → (s, i, H) ∈ l by
    obtain ⟨l, k, e⟩ := this
    exact ⟨l.filter fun y => Dealing.Dealt σ y.1 y.2.1 y.2.2, (List.length_filter_le ..).trans k, fun s i H => by
      simpa using e s i H⟩
  generalize e : (State.init : State ℕ A) = υ at h
  induction h with
  | refl => subst e; exact ⟨[], Nat.zero_le _, fun _ _ _ ⟨_, k, _⟩ => nomatch k⟩
  | @tail n υ σ σ' a h0 hn _ h ih =>
    subst e
    obtain ⟨l, k, e⟩ := ih rfl
    refine ⟨(newDeal c σ a).toList ++ l, ?_, fun s i H d => List.mem_append.2 ?_⟩
    · have := toList_le (newDeal c σ a)
      rw [List.length_append]
      omega
    · exact ((dealt_step (inv_reach hG h0.steps.reach) (inv_reach hG (h0.steps.trans (Kg.Steps.act h hn)).reach) h d).imp
        (e s i H) Option.mem_toList.2).symm
end

section
variable {X B Q S : Type} {R : Q → Type} [Zero B] {N : ℕ} {o part w v}
/-- A table of heads, with zero values. -/
def heads (t : X → Fin N × Unit) (x : X) : Fin N × B := ((t x).1, 0)
/-- The handler on tables of heads. -/
def onHeads (D : Link.Look X (Fin N × B) Q R S) : Link.Look X (Fin N × Unit) Q R S :=
  ⟨fun t => D.h (heads t), fun t => D.reads (heads t), D.point, fun t => D.Ok (heads t)⟩
theorem heads_eq {t t' : X → Fin N × Unit} {y} (e : t' y = t y) : heads (B := B) t' y = heads t y := by simp only [heads, e]
theorem good_heads {D : Link.Look X (Fin N × B) Q R S} (G : D.Good o part w v) : (onHeads D).Good o part w v where
  still _ := G.still _
  ask _ _ x s k e := G.ask _ _ x s k fun y hy => heads_eq (e y hy)
  loc U _ _ x s k ok e e' := G.loc U _ _ x s k ok (fun y hy => heads_eq (e y hy)) fun y hy => heads_eq (e' y hy)
  ord U _ _ x s j k ok e e' := G.ord U _ _ x s j k ok (fun y hy => heads_eq (e y hy)) fun y hy => heads_eq (e' y hy)
  len U _ := G.len U _
  stay U _ _ s ok e := G.stay U _ _ s ok fun y hy => heads_eq (e y hy)
  mono U U' _ := G.mono U U' _
  keep U _ := G.keep U _
theorem fresh_list [NeZero N] (f : (X → Fin N × B) → List X) (a : ∀ h, Adapt f h fun _ => True) (hw : ∀ h, (f h).length ≤ w)
    (hN : w ≤ N) : ∃ t, Fresh.New t (f (heads t)) w := by
  let D : Link.Look X (Fin N × B) Unit (fun _ => Unit) Unit := ⟨fun _ _ _ => ((), ()), fun h _ _ => f h, fun _ => none, fun _ _ _ => True⟩
  have G : D.Good (fun _ => false) (fun _ => false) w 0 := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl,
    fun _ h h' _ _ j _ _ _ e => a h h' j trivial e, fun _ h _ _ _ _ => ⟨hw h, by simp⟩, fun _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩
  obtain ⟨t, -, k⟩ := Fresh.one (good_heads G) (x := ()) (s := ()) (l := []) (n := 0) (τ := 0) Bool.false_ne_true (by omega) trivial
    ⟨fun _ h => (nomatch h), fun _ h => nomatch h⟩ w le_rfl
  rw [List.append_nil, Nat.zero_add, List.take_of_length_le (l := (onHeads D).reads t () ()) (hw _)] at k
  exact ⟨t, k⟩
end

open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Game
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {h h' : In (V L) → Ans L} {c : Ctx Fq (V L) ℕ} {τ : State ℕ (V L)}
  {l : List (Sd L × ℕ × Header ℕ (V L))}
variable (p) in
/-- The inputs that the trees of the listed dealings hash. -/
def treePts (l : List (Sd L × ℕ × Header ℕ (V L))) (h : In (V L) → Ans L) : List (In (V L)) := l.flatMap fun y =>
  (y.1.members.filter (· ≠ y.2.1)).flatMap (fun j => rootPts p h y.1 (rootOf y.2.2 j)) ++ sumPts p h y.1 (sumsOf y.1 y.2.2)
theorem tree_adapt : Adapt (treePts p l) h fun _ => True := adapt_flatMap l fun _ _ =>
  (adapt_flatMap _ fun _ _ => root_adapt _ _).append ((sum_adapt _ _).mono fun _ _ => trivial)
theorem tree_length (J : Dealing.Inv c τ) (hl : ∀ s i H, (s, i, H) ∈ l → Dealing.Dealt τ s i H) :
    (treePts p l h).length ≤ l.length * 2 ^ 16 := by
  refine flat_le (fun ⟨s, i, H⟩ hy => ?_) le_rfl
  have d := hl _ _ _ hy
  obtain ⟨⟨ks, sh, hw⟩, -⟩ := dealt_honest J d
  have m : s.m ≤ 128 := (List.length_filter_le _ _).trans (positions_length.le.trans (Basic.committeeOk_spec hw.ros).2.1.2)
  have nodes (ds) : (nodePts p h (Plan.lg s.m) ds).length ≤ 127 := by
    have h1 := node_length (p := p) (h := h) (Plan.lg s.m) ds
    have h2 : 2 ^ Plan.lg s.m ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (Base.lg_le (m.trans (by norm_num)))
    omega
  have a : ((s.members.filter (· ≠ i)).flatMap fun j => rootPts p h s (rootOf H j)).length ≤ 128 * 385 := by
    refine flat_le (fun j hj => ?_) ((List.length_filter_le ..).trans m)
    obtain ⟨hj, hi⟩ := List.mem_filter.1 hj
    have e := (root_last J d hj (of_decide_eq_true hi)).2
    have h3 := flat_le (l := (rootOf H j).dropLast) (f := leafPts p h) (n := 2) (m := 128) (fun _ _ => le_rfl)
      (by rw [List.length_dropLast]; omega)
    simp only [rootPts, List.length_append]
    exact Nat.add_le_add (Nat.add_le_add h3 (nodes _)) (flat_le (n := 2) (m := 1) (fun _ _ => le_rfl) (toList_le _))
  have b : (sumPts p h s (sumsOf s H)).length ≤ 255 := by
    rw [sumPts, List.length_append, List.length_map]
    exact Nat.add_le_add ((List.length_filter_le ..).trans ((sums_last J d).2.trans_le m)) (nodes _)
  rw [List.length_append]
  exact (Nat.add_le_add a b).trans (by norm_num)
theorem path_on : ∀ d ds n, On h (nodePts p h d ds) h' → Play.path (digs p h' h') d ds n = Play.path (digs p h h) d ds n
  | 0, _, _, _ => rfl
  | d + 1, ds, n, e => by
    simp only [nodePts, On, List.forall_mem_append, List.forall_mem_singleton] at e
    rw [Play.path, Play.path, path_on d _ _ e.1.1, path_on d _ _ e.1.2, tree_on _ _ e.1.1, tree_on _ _ e.1.2]
theorem Closes.on {e W} (C : Closes (digs p h h) c τ e W) (J : Dealing.Inv c τ)
    (hl : ∀ s i H, Dealing.Dealt τ s i H → (s, i, H) ∈ l) (k : On h (treePts p l h) h') : Closes (digs p h' h') c τ e W := by
  have roots {s i H j} (d : Dealing.Dealt τ s i H) (hj : j ∈ s.members) (hi : j ≠ i) : On h (rootPts p h s (rootOf H j)) h' :=
    fun y hy => k y (List.mem_flatMap.2 ⟨_, hl _ _ _ d, List.mem_append_left _ (List.mem_flatMap.2
      ⟨j, List.mem_filter.2 ⟨hj, decide_eq_true hi⟩, hy⟩)⟩)
  have sums {s i H} (d : Dealing.Dealt τ s i H) : On h (sumPts p h s (sumsOf s H)) h' :=
    fun y hy => k y (List.mem_flatMap.2 ⟨_, hl _ _ _ d, List.mem_append_right _ hy⟩)
  refine ⟨C.nil, fun s i H j d hj hi => (C.tree s i H j d hj hi).trans (root_on (fun e => ?_) (roots d hj hi)).symm,
    fun s i H d => by rw [C.sum s i H d, sumOn, sumOn, sum_on (sums d)], fun s i H d => ?_⟩
  · simpa [e] using (root_last J d hj hi).2
  rw [C.way s i H d, wayOf, wayOf, totalDigs_on fun y hy => sums d y (List.mem_append_left _ hy)]
  congr 1
  · funext j g
    split_ifs with t
    swap; · rfl
    obtain ⟨e1, e2, e3⟩ := root_parts (roots d t.1 t.2)
    obtain ⟨⟨_, e4⟩, -⟩ := root_last J d t.1 t.2
    rw [e1, path_on _ _ _ e2, e4, Option.elim_some, Option.elim_some, (e3 _ e4).1]
  · funext j
    exact (path_on _ _ _ fun y hy => sums d y (List.mem_append_right _ hy)).symm
end Gyre.Async.Hashed.Sign
