import AllLive.Proof.Adaptive.View
/-! # A request that goes to the game below -/
noncomputable section
namespace AllLive.Proof.Guess
open Classical Common Common.Hop Function Adaptive
open Finset hiding image
variable {G : Setting} {C : Finset G.Party} {a b : G.Party → Dig} {t : Adaptive.State G}
attribute [local irreducible] load commit reveal flag respond deal

theorem pass_deal (I : Inv C a b t) (ek) :
    (forward C (.deal ek) (mine C a t)).serve (low C) (b, t.bytes, theirs C t) = joint C a b <$> run (.deal ek) t := by
  have e : merged (G := G.under C) (fun i => (G.κ.gen (b i)).1) ((mine C a t).keys (.deal ek)) =
      merged (G := G.under ∅) (t.keys (.deal ek)) ek := by
    funext i
    simp only [merged, State.keys, mine, notMem_empty, if_false]
    by_cases c : i ∈ C
    · rw [if_pos c, I.own i c]
    · rw [if_neg c, if_neg fun h => c (I.taken h), I.other i c]
  by_cases h : t.s.asked
  · simp only [forward, run, answer, mine, h, if_true]; simp only [map_pure, joint, mine, theirs, h]; rfl
  · rw [forward, if_neg (show ¬ (mine C a t).s.asked = true from h)]
    refine (serve_send ..).trans ?_
    simp only [run, low, answer, theirs, h, e, Bool.false_eq_true, if_false, Functor.map_map]
    refine congrArg (· <$> _) (funext fun d => ?_)
    cases d <;> rfl
theorem pass_load (I : Inv C a b t) {i} (c : i ∉ C) (p) :
    (forward C (.load i p) (mine C a t)).serve (low C) (b, t.bytes, theirs C t) = joint C a b <$> run (.load i p) t := by
  refine (serve_send ..).trans ?_
  have o := I.other i c
  obtain ⟨sd, bs, fr, tk, asked, dealt, sg, st, bd⟩ := t
  cases dealt with
  | none => rfl
  | some d =>
    simp only [run, low, answer, theirs, c, if_false, notMem_empty, not_false_eq_true, true_and, ← o]
    split_ifs with h
    · simp only [Functor.map_map]
      refine congrArg (· <$> _) (funext fun x => ?_)
      simp only [joint, mine, theirs, Prod.mk.injEq, true_and, State.mk.injEq, Adaptive.State.mk.injEq, and_true]
      refine ⟨?_, funext fun j => ?_⟩
      · cases x
        · have : update sg i none = sg := h ▸ update_eq_self i sg
          simp only [this]; rfl
        · simp only [Option.isSome_some, if_true, Adaptive.State.mk.injEq, State.mk.injEq, true_and, and_true]
          funext j; by_cases e : j = i
          · subst e; simp [c]
          · simp [update_of_ne e]
      · by_cases e : j = i
        · subst e; simp [c]
        · simp [update_of_ne e]
    · rfl
theorem pass_commit (I : Inv C a b t) {i} (c : i ∉ C) :
    (forward C (.commit i) (mine C a t)).serve (low C) (b, t.bytes, theirs C t) = joint C a b <$> run (.commit i) t := by
  rw [forward, run]
  have s : ((mine C a t).s.signers i).isSome = (t.s.signers i).isSome := by simp [mine, c]
  have l : (mine C a t).s.states.length = t.s.states.length := by simp [mine]
  rw [s, l]
  cases e : t.s.signers i with
  | none => rfl
  | some x =>
    have n := I.named i x e
    simp only [Option.isSome_some, true_and]
    split_ifs with h
    · refine (serve_send ..).trans ?_
      have h' : (theirs C t).states.length < G.qc := (List.length_filter_le ..).trans_lt h
      have e' : (theirs C t).signers i = some x := by simp [theirs, c, e]
      simp only [low, answer, e', h', if_true, Functor.map_map]
      refine congrArg (Prog.draw _) (funext fun u => maps_eq (commit x u) fun y => ?_)
      simp only [joint, mine, theirs, List.map_append, List.filter_append, List.map_cons, List.map_nil, hide, n, c, if_false,
        List.filter_cons, List.filter_nil, not_false_eq_true, decide_true, if_true, Prod.mk.injEq, true_and, Adaptive.State.mk.injEq,
        and_true]
      funext j; by_cases q : j = i
      · subst q; simp [c]
      · simp [update_of_ne q]
    · rfl
/-- The state that a request names, in the game below. -/
theorem at_place {n : ℕ} (o : ¬ ∃ i ∈ t.s.states[n]?.map (·.1.i), i ∈ C) :
    (theirs C t).states[place C (mine C a t) n]? = t.s.states[n]? := by
  rw [place_mine]
  cases h : t.s.states[n]? with
  | none => exact filter_none _ h
  | some e => exact filter_get _ h (by simpa [h] using o)
theorem joint_set {ρ : Type} {n : ℕ} {x : Signer G.r} {st st' : Stage G.r} (h : t.s.states[n]? = some (x, st)) (c : x.i ∉ C) (y : ρ)
    (l : List (Binding (G.under ∅))) (hl : ∀ e ∈ l, e.1 ∉ C) :
    joint C a b (y, { t with s := { t.s with states := t.s.states.set n (x, st'), bound := l ++ t.s.bound } }) =
      ((y, mine C a t), b, t.bytes, { theirs C t with
        states := (theirs C t).states.set (place C (mine C a t) n) (x, st'), bound := l ++ (theirs C t).bound }) := by
  have f : l.filter (·.1 ∈ C) = [] := List.filter_eq_nil_iff.2 fun e he => by simpa using hl e he
  have f' : l.filter (·.1 ∉ C) = l := List.filter_eq_self.2 fun e he => by simpa using hl e he
  have m : (t.s.states.set n (x, st')).map (hide C) = t.s.states.map (hide C) := map_skip (hide C) h (by simp [hide, c])
  have k : (t.s.states.set n (x, st')).filter (·.1.i ∉ C) =
      (t.s.states.filter (·.1.i ∉ C)).set (place C (mine C a t) n) (x, st') := by
    rw [place_mine]; exact filter_set _ h (decide_eq_true c) (decide_eq_true c)
  generalize place C (mine C a t) n = j at k
  simp only [joint, mine, theirs, List.filter_append, f, f', List.nil_append]
  erw [m, k]; rfl
theorem pass_reveal {n ctx msg cms sum} (o : ¬ ∃ i ∈ t.s.states[n]?.map (·.1.i), i ∈ C) :
    (forward C (.reveal n ctx msg cms sum) (mine C a t)).serve (low C) (b, t.bytes, theirs C t) =
      joint C a b <$> run (.reveal n ctx msg cms sum) t := by
  refine (serve_send ..).trans ?_
  simp only [run, low, answer, at_place o]
  cases h : t.s.states[n]? with
  | none => rfl
  | some e =>
    obtain ⟨x, st⟩ := e
    have c : x.i ∉ C := by simpa [h] using o
    cases st with
    | committed k =>
      have r : Room (G := G.under C) (theirs C t).bound x.i ↔ Room (G := G.under ∅) t.s.bound x.i := by
        simp only [Room, theirs]; rw [count_filter _ _ _ fun e he => by simp only [decide_eq_true_eq] at he ⊢; rwa [he]]
      simp only [r]
      split_ifs
      · simp only [Functor.map_map]
        refine congrArg (· <$> _) (funext fun y => ?_)
        cases y with
        | none => exact (joint_set h c _ [] nofun).symm
        | some y => exact (joint_set h c _ [_] (by simpa using c)).symm
      · rfl
    | _ => rfl
theorem pass_flag {n sds} (o : ¬ ∃ i ∈ t.s.states[n]?.map (·.1.i), i ∈ C) :
    (forward C (.flag n sds) (mine C a t)).serve (low C) (b, t.bytes, theirs C t) = joint C a b <$> run (.flag n sds) t := by
  refine (serve_send ..).trans ?_
  simp only [run, low, answer, at_place o]
  cases h : t.s.states[n]? with
  | none => rfl
  | some e =>
    obtain ⟨x, st⟩ := e
    have c : x.i ∉ C := by simpa [h] using o
    cases st with
    | revealed k e =>
      simp only [Functor.map_map]
      exact congrArg (· <$> _) (funext fun y => (joint_set h c _ [] nofun).symm)
    | _ => rfl
theorem pass_respond {n want} (o : ¬ ∃ i ∈ t.s.states[n]?.map (·.1.i), i ∈ C) :
    (forward C (.respond n want) (mine C a t)).serve (low C) (b, t.bytes, theirs C t) = joint C a b <$> run (.respond n want) t := by
  refine (serve_send ..).trans ?_
  simp only [run, low, answer, at_place o]
  cases h : t.s.states[n]? with
  | none => rfl
  | some e =>
    obtain ⟨x, st⟩ := e
    have c : x.i ∉ C := by simpa [h] using o
    cases st with
    | flagged f =>
      simp only [Functor.map_map]
      exact congrArg (· <$> _) (funext fun y => (joint_set h c _ [] nofun).symm)
    | _ => rfl
theorem pass_eq (I : Inv C a b t) (x) (o : ¬ ∃ i ∈ owner t.s x, i ∈ C) :
    (forward C x (mine C a t)).serve (low C) (b, t.bytes, theirs C t) = joint C a b <$> run x t := by
  cases x with
  | deal ek => exact pass_deal I ek
  | load i p => exact pass_load I (by simpa [owner] using o) p
  | commit i => exact pass_commit I (by simpa [owner] using o)
  | reveal => exact pass_reveal o
  | flag => exact pass_flag o
  | respond => exact pass_respond o
end AllLive.Proof.Guess
