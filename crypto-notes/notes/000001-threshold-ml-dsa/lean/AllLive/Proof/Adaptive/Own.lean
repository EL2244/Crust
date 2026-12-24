import AllLive.Proof.Adaptive.Pass
/-! # A move that the layer runs itself, and the invariant -/
noncomputable section
namespace AllLive.Proof.Guess
open Classical Common Common.Hop Function Adaptive
open Finset hiding image
variable {G : Setting} {C : Finset G.Party} {a b : G.Party → Dig} {t : Adaptive.State G}
attribute [local irreducible] load commit reveal flag respond deal

/-- The layer's run, beside a game below that does not move. -/
abbrev Alone (C : Finset G.Party) (a b : G.Party → Dig) (t : Adaptive.State G) (x : Req (G.under ∅)) : Prop :=
  (·, ((b, t.bytes, theirs C t) : Low C)) <$> run x (mine C a t) = joint C a b <$> run x t
theorem own_load (I : Inv C a b t) {i} (c : i ∈ C) (p) : Alone C a b t (.load i p) := by
  have o := I.own i c
  obtain ⟨sd, bs, fr, tk, asked, dealt, sg, st, bd⟩ := t
  cases dealt with
  | none => rfl
  | some d =>
    simp only [Alone, run, answer, mine, c, if_true, Option.map_some, strip, notMem_empty, not_false_eq_true, true_and, ← o]
    split_ifs with h
    · simp only [Functor.map_map]
      refine congrArg (· <$> _) (funext fun x => ?_)
      simp only [joint, mine, theirs, Prod.mk.injEq, true_and, State.mk.injEq, Adaptive.State.mk.injEq, and_true, Option.map_some, strip]
      refine ⟨funext fun j => ?_, funext fun j => ?_⟩ <;> by_cases e : j = i
      · subst e; simp [c]
      · simp [update_of_ne e]
      · subst e; simp [c]
      · simp [update_of_ne e]
    · rfl
theorem own_commit (I : Inv C a b t) {i} (c : i ∈ C) : Alone C a b t (.commit i) := by
  have s : (mine C a t).s.signers i = t.s.signers i := by simp [mine, c]
  have l : (mine C a t).s.states.length = t.s.states.length := by simp [mine]
  rw [Alone, run, run, s, l]
  cases e : t.s.signers i with
  | none => rfl
  | some x =>
    have n := I.named i x e
    simp only
    split_ifs with h
    · refine congrArg (Prog.draw _) (funext fun u => maps_eq (commit x u) fun y => ?_)
      simp only [joint, mine, theirs, List.map_append, List.filter_append, List.map_cons, List.map_nil, hide, n, c, if_true,
        List.filter_cons, List.filter_nil, not_true, decide_false, Bool.false_eq_true, if_false, List.append_nil, Prod.mk.injEq,
        true_and, Adaptive.State.mk.injEq, and_true]
      funext j; by_cases q : j = i
      · subst q; simp [c]
      · simp [update_of_ne q]
    · rfl
theorem joint_own {ρ : Type} {n : ℕ} {x : Signer G.r} {st st' : Stage G.r} (h : t.s.states[n]? = some (x, st)) (c : x.i ∈ C) (y : ρ)
    (l : List (Binding (G.under ∅))) (hl : ∀ e ∈ l, e.1 ∈ C) :
    ((y, { mine C a t with s := { (mine C a t).s with
        states := (mine C a t).s.states.set n (x, st'), bound := l ++ (mine C a t).s.bound } }), b, t.bytes, theirs C t) =
      joint C a b (y, { t with s := { t.s with states := t.s.states.set n (x, st'), bound := l ++ t.s.bound } }) := by
  have f : l.filter (·.1 ∉ C) = [] := List.filter_eq_nil_iff.2 fun e he => by simpa using hl e he
  have f' : l.filter (·.1 ∈ C) = l := List.filter_eq_self.2 fun e he => by simpa using hl e he
  have m : (t.s.states.set n (x, st')).map (hide C) = (t.s.states.map (hide C)).set n (x, st') := by
    rw [List.map_set, hide, if_pos c]
  have k : (t.s.states.set n (x, st')).filter (·.1.i ∉ C) = t.s.states.filter (·.1.i ∉ C) :=
    filter_skip _ h (by simpa using c) (by simpa using c)
  simp only [joint, mine, theirs, List.filter_append, f, f', List.nil_append]
  erw [m, k]; rfl
theorem mine_get {n : ℕ} {x : Signer G.r} {st} (h : t.s.states[n]? = some (x, st)) (c : x.i ∈ C) :
    (mine C a t).s.states[n]? = some (x, st) := by simp [mine, h, hide, c]
theorem own_state {n : ℕ} (o : ∃ i ∈ t.s.states[n]?.map (·.1.i), i ∈ C) : ∃ x st, t.s.states[n]? = some (x, st) ∧ x.i ∈ C := by
  obtain ⟨i, hi, c⟩ := o
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hi
  exact ⟨e.1, e.2, he, c⟩
theorem own_eq (I : Inv C a b t) (x) (o : ∃ i ∈ owner t.s x, i ∈ C) : Alone C a b t x := by
  cases x with
  | deal ek => simp [owner] at o
  | load i p => exact own_load I (by simpa [owner] using o) p
  | commit i => exact own_commit I (by simpa [owner] using o)
  | reveal n ctx msg cms sum =>
    obtain ⟨x, st, h, c⟩ := own_state o
    simp only [Alone, run, answer, h, mine_get h c]
    cases st with
    | committed k =>
      have r : Room (G := G.under ∅) (mine C a t).s.bound x.i ↔ Room (G := G.under ∅) t.s.bound x.i := by
        simp only [Room, mine]; rw [count_filter _ _ _ fun e he => by simp only [decide_eq_true_eq] at he ⊢; rwa [he]]
      simp only [r]
      split_ifs
      · simp only [Functor.map_map]
        refine congrArg (· <$> _) (funext fun y => ?_)
        cases y with
        | none => exact joint_own h c _ [] nofun
        | some y => exact joint_own h c _ [_] (by simpa using c)
      · rfl
    | _ => rfl
  | flag n sds =>
    obtain ⟨x, st, h, c⟩ := own_state o
    simp only [Alone, run, answer, h, mine_get h c]
    cases st with
    | revealed k e => simp only [Functor.map_map]; exact congrArg (· <$> _) (funext fun y => joint_own h c _ [] nofun)
    | _ => rfl
  | respond n want =>
    obtain ⟨x, st, h, c⟩ := own_state o
    simp only [Alone, run, answer, h, mine_get h c]
    cases st with
    | flagged f => simp only [Functor.map_map]; exact congrArg (· <$> _) (funext fun y => joint_own h c _ [] nofun)
    | _ => rfl
/-- A move that corrupts no party outside `C` is answered alike. -/
theorem relay_eq (I : Inv C a b t) (x : Act G) (hx : ∀ i, x = .corrupt i → i ∈ C) :
    (relay C x (mine C a t)).serve (low C) (b, t.bytes, theirs C t) = joint C a b <$> step x t := by
  cases x with
  | corrupt i =>
    have c := hx i rfl
    refine (serve_own ..).trans (congrArg Prog.ret ?_)
    simp only [joint, mine, c, if_true, I.own i c]; rfl
  | ask x =>
    rw [relay, owner_mine]
    split_ifs with o
    · refine (serve_own ..).trans ?_
      rw [step, step, owner_mine]
      by_cases k : ∃ i ∈ owner t.s x, i ∈ t.taken
      · rw [if_pos k, if_pos (show ∃ i ∈ owner t.s x, i ∈ (mine C a t).taken from k)]; rfl
      · rw [if_neg k, if_neg (show ¬ ∃ i ∈ owner t.s x, i ∈ (mine C a t).taken from k)]; exact own_eq I x o
    · rw [step, if_neg fun ⟨i, hi, k⟩ => o ⟨i, hi, I.taken k⟩]; exact pass_eq I x o

/-! ## What a move keeps -/
theorem load_named (rec i dk p) : Leaves (fun y : Option (Signer G.r) => ∀ x, y = some x → x.i = i) (load (κ := G.κ) rec i dk p) := by
  unfold load
  refine leaves_bind (leaves_true _) fun _ _ => ?_
  split_ifs
  · refine leaves_bind (leaves_true _) fun _ _ => ?_
    split_ifs
    · refine leaves_bind (leaves_true _) fun _ _ => ?_
      dsimp only
      split_ifs
      · exact leaves_map _ fun _ _ e => by cases e; rfl
      · exact nofun
    · exact nofun
  · exact nofun
def Keeps (t u : Adaptive.State G) : Prop := u.seeds = t.seeds ∧ u.taken = t.taken ∧
  ((∀ i x, t.s.signers i = some x → x.i = i) → ∀ i x, u.s.signers i = some x → x.i = i)
theorem run_keeps (x) : Leaves (fun y => Keeps t y.2) (run x t) := by
  have same : Keeps t t := ⟨rfl, rfl, id⟩
  cases x with
  | load i p =>
    simp only [run, answer]
    split
    · split_ifs
      · rw [Functor.map_map]
        refine leaves_bind (load_named ..) fun y hy => ⟨rfl, rfl, fun h j x e => ?_⟩
        by_cases q : j = i
        · subst q; exact hy x ((update_self j y t.s.signers).symm.trans e)
        · exact h j x ((update_of_ne q y t.s.signers).symm.trans e)
      · exact same
    · exact same
  | commit i =>
    rw [run]; split
    · split_ifs
      · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => same
      · exact same
    · exact same
  | deal ek =>
    simp only [run, answer]; split_ifs
    · exact same
    · rw [Functor.map_map]; exact leaves_map _ fun _ => same
  | reveal n ctx msg cms sum =>
    simp only [run, answer]; split
    · split_ifs
      · rw [Functor.map_map]; exact leaves_map _ fun y => by cases y <;> exact same
      · exact same
    · exact same
  | flag n sds =>
    simp only [run, answer]; split
    · rw [Functor.map_map]; exact leaves_map _ fun _ => same
    · exact same
  | respond n want =>
    simp only [run, answer]; split
    · rw [Functor.map_map]; exact leaves_map _ fun _ => same
    · exact same
theorem ask_keeps (x) : Leaves (fun y => Keeps t y.2) (step (.ask x) t) := by
  rw [step]; split_ifs
  · exact ⟨rfl, rfl, id⟩
  · exact run_keeps x
end AllLive.Proof.Guess
