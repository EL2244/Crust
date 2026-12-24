import Common.Hops.Proof.Eval
import Rime.Estimates.Repair.Proof.KeyGeneration.LateLevel
import Rime.Estimates.Repair.Proof.KeyGeneration.LateSeed
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type} (C' : PieceSet G)

section
variable {gg : (z : Ora T ⊕ Cell G) → Below T z}
theorem eval_run_bind {γ : Type} (p : Act T α) (f : α → Act T γ) :
    Hop.eval gg (p >>= f).run = Option.elim (Hop.eval gg p.run) none fun a => Hop.eval gg (f a).run := by
  show Hop.eval gg (p.run >>= _) = _; rw [eval_bind]; cases Hop.eval gg p.run <;> rfl
theorem noDraw_run_bind {γ : Type} {p : Act T α} {f : α → Act T γ} (h : NoDraw p.run) (h' : ∀ a, NoDraw (f a).run) :
    NoDraw (p >>= f).run := noDraw_bind h fun o => by cases o; exacts [trivial, h' _]
theorem noDraw_must (c : Prop) : NoDraw (must c : Act T Unit).run := by unfold must; split <;> trivial
theorem noDraw_up {p : Low T α} (h : NoDraw p) : NoDraw (up p).run := noDraw_bind h fun _ => trivial
theorem eval_mapM {γ δ : Type} (f : γ → Act T δ) (l : List γ) : Hop.eval gg (l.mapM f).run = l.mapM fun c => Hop.eval gg (f c).run := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.mapM_cons, List.mapM_cons, eval_run_bind]
    cases Hop.eval gg (f c).run with
    | none => rfl
    | some a => simp only [Option.elim, eval_run_bind, ih]; cases l.mapM (fun c => Hop.eval gg (f c).run) <;> rfl
theorem noDraw_mapM {γ δ : Type} {f : γ → Act T δ} (h : ∀ c, NoDraw (f c).run) (l : List γ) : NoDraw (l.mapM f).run := by
  induction l with
  | nil => trivial
  | cons c l ih => rw [List.mapM_cons]; exact noDraw_run_bind (h c) fun _ => noDraw_run_bind ih fun _ => trivial
theorem mapM_if {γ δ : Type} (l : List γ) (P : γ → Prop) (v : γ → δ) (F : γ → Option δ)
    (h : ∀ c, F c = if P c then some (v c) else none) : l.mapM F = if ∀ c ∈ l, P c then some (l.map v) else none := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.mapM_cons, h, ih]
    by_cases a : P c
    · by_cases b : ∀ c ∈ l, P c
      · rw [if_pos a, if_pos b, if_pos (List.forall_mem_cons.2 ⟨a, b⟩)]; rfl
      · rw [if_pos a, if_neg b, if_neg fun u => b (List.forall_mem_cons.1 u).2]; rfl
    · rw [if_neg a, if_neg fun u => a (List.forall_mem_cons.1 u).1]; rfl
theorem eval_seeds (s : Box' T) (l : List (PieceSet G)) (m : PieceSet G → ℕ) (rest : PieceSet G → Key) :
    Hop.eval gg (seedsOf C' 7 s l m rest).run = if ∀ C ∈ l, C ∈ cover C' → (s.made (m C)).isSome then
      some (l.map fun C => if C ∈ cover C' then (gg (.inr (.deal (m C) (.seed C))) : Key) else rest C) else none := by
  unfold seedsOf; rw [eval_mapM]
  refine (mapM_if _ (fun C => C ∈ cover C' → (s.made (m C)).isSome = true)
    (fun C => if C ∈ cover C' then (gg (.inr (.deal (m C) (.seed C))) : Key) else rest C) _ fun C => ?_).trans ?_
  swap
  · by_cases hh : ∀ C ∈ l, C ∈ cover C' → (s.made (m C)).isSome = true
    · rw [if_pos hh, if_pos hh]
    · rw [if_neg hh, if_neg hh]
  by_cases hc : C ∈ cover C'
  · simp only [if_pos hc, dealOf, Nat.reduceLeDiff, ↓reduceIte]
    cases e : s.made (m C)
    · rw [if_neg (by simp [hc])]; rfl
    · rw [if_pos (by simp)]; rfl
  · simp only [if_neg hc]; rw [if_pos fun h => (hc h).elim]; rfl
theorem noDraw_seeds (s : Box' T) (lv : ℕ) (hl : 3 ≤ lv) (l : List (PieceSet G)) (m : PieceSet G → ℕ) (rest : PieceSet G → Key) :
    NoDraw (seedsOf C' lv s l m rest).run := by
  unfold seedsOf
  refine noDraw_mapM (fun C => ?_) l
  split
  · simp only [dealOf, if_pos hl]
    exact noDraw_run_bind (by cases s.made (m C) <;> trivial) fun _ => noDraw_up (noDraw_call _)
  · trivial
end

abbrev hidList (st : Stem G) (m : PieceSet G → ℕ) (rest : PieceSet G → Key) : List (Key ⊕ ℕ) :=
  st.places.map fun C => if C ∈ cover C' then .inr (m C) else .inl (rest C)
variable {C'} in
theorem any_right {x : List (Key ⊕ Hd C')} (h : x.all Sum.isLeft = false) : x.any Sum.isRight = true := by
  by_contra hn
  have : x.all Sum.isLeft = true := List.all_eq_true.2 fun y hy => by
    cases y with
    | inl => rfl
    | inr => exact absurd (List.any_eq_true.2 ⟨_, hy, rfl⟩) hn
  rw [this] at h; cases h
theorem valid_hid {st : Stem G} {m : PieceSet G → ℕ} {rest : PieceSet G → Key} (hm : ∀ C ∈ st.places, C ∈ cover C' → m C < G.W.qRun) :
    Valid C' st (hidList C' st m rest) := by
  intro k y hy
  rw [List.getElem?_map] at hy
  cases e : st.places[k]? with
  | none => rw [e] at hy; cases hy
  | some C =>
    rw [e] at hy; simp only [Option.map_some, Option.some.injEq] at hy; subst hy
    have mem : C ∈ st.places := List.mem_of_getElem? e
    by_cases hC : C ∈ cover C'
    · rw [if_pos hC]; simp [lift1, hAt, e, hm C mem hC, hC]
    · rw [if_neg hC]; rfl
theorem any_hid {st : Stem G} {m : PieceSet G → ℕ} {rest : PieceSet G → Key} (hc : ∃ C ∈ st.places, C ∈ cover C') :
    (hidList C' st m rest).any Sum.isRight = true := by
  obtain ⟨C, h1, h2⟩ := hc
  exact List.any_eq_true.2 ⟨.inr (m C), List.mem_map.2 ⟨C, h1, by simp [h2]⟩, rfl⟩
theorem evals_hid {st : Stem G} {m : PieceSet G → ℕ} {rest : PieceSet G → Key} (hm : ∀ C ∈ st.places, C ∈ cover C' → m C < G.W.qRun)
    (hc : ∃ C ∈ st.places, C ∈ cover C') : M.Evals Stem.places (hpos C') st (conv C' st (hidList C' st m rest)) := by
  refine ⟨fun k => ⟨fun h e => ?_, fun n h e e' => ?_⟩, any_right ?_⟩
  · simp only [conv, List.getElem?_mapIdx, List.getElem?_map] at e
    cases e' : st.places[k]? with
    | none => rw [e'] at e; cases e
    | some C =>
      rw [e'] at e
      have mem := List.mem_of_getElem? e'
      by_cases hC : C ∈ cover C'
      · simp [hC, lift1, hAt, e', hm C mem hC] at e; subst e; rfl
      · simp [hC, lift1] at e
  · simp only [conv, List.getElem?_mapIdx, List.getElem?_map, e'] at e
    have mem := List.mem_of_getElem? e'
    have hC : hpos C' h ∈ cover C' := h.2.2
    simp [hC, lift1, hAt, e', hm _ mem hC] at e
  · rw [conv_all C' (valid_hid C' hm)]; exact all_left_false (any_hid C' hc)
variable (g : M.Table (Below T) Key (Hd C') (Stem.Ans (G := G)))
abbrev p7 : (z : Ora T ⊕ Cell G) → Below T z := M.pull (locSeed C') g
abbrev e8 : (z : Ora T ⊕ Cell G) → Below T z := M.early Stem.places (hpos C') (locSeed C') g
theorem names_hid {st : Stem G} {m : PieceSet G → ℕ} {rest : PieceSet G → Key} (hm : ∀ C ∈ st.places, C ∈ cover C' → m C < G.W.qRun) :
    M.names g (conv C' st (hidList C' st m rest)) =
      st.places.map fun C => if C ∈ cover C' then (p7 C' g (.inr (.deal (m C) (.seed C))) : Key) else rest C := by
  refine List.ext_getElem (by simp [M.names, conv]) fun k h1 h2 => ?_
  have hk : k < st.places.length := by simpa using h2
  have e : st.places[k]? = some st.places[k] := List.getElem?_eq_getElem hk
  have mem := List.getElem_mem hk
  simp only [M.names, conv, List.getElem_map, List.getElem_mapIdx]
  by_cases hC : st.places[k] ∈ cover C'
  · have hd : m st.places[k] < G.W.qRun ∧ st.places[k] ∈ cover C' := ⟨hm _ mem hC, hC⟩
    simp only [if_pos hC, lift1, hAt, e, dif_pos hd, Option.map_some, Option.getD_some, Sum.elim_inr]
    unfold p7 M.pull; rw [show locSeed (T := T) C' (.inr (.deal (m st.places[k]) (.seed st.places[k]))) = _ from dif_pos hd]; rfl
  · simp only [if_neg hC, lift1, Option.getD_some, Sum.elim_inl, id]
theorem side_eq {z : Ora T ⊕ Cell G} (h : seedy z = false) : p7 C' g z = e8 C' g z :=
  (M.early_pull Stem.places (hpos C') (locSeed C') g (.inl (side_calm C' h))).symm
theorem eval_run_pure {gg : (z : Ora T ⊕ Cell G) → Below T z} (a : α) : Hop.eval gg (pure a : Act T α).run = some a := rfl
theorem eval_up_call {gg : (z : Ora T ⊕ Cell G) → Below T z} (z : Ora T ⊕ Cell G) :
    Hop.eval gg (up (call z) : Act T (Below T z)).run = some (gg z) := rfl
theorem eval_plain (f : PieceSet G → Key) (st : Stem G) :
    Hop.eval (p7 C' g) (up (st.plain (T := T) (st.places.map f))).run = some (g (.inr (.point st ((st.places.map f).map .inl)))) := by
  cases st <;> rfl
theorem eval_plain_eq (st : Stem G) (v : List Key) :
    Hop.eval (p7 C' g) (up (st.plain (T := T) v)).run = Hop.eval (e8 C' g) (up (st.plain (T := T) v)).run := by
  cases st <;> exact congrArg some (M.early_pull Stem.places (hpos C') (locSeed C') g (.inr (.inl ⟨_, _, rfl, by simp⟩))).symm
theorem e8_hid {st : Stem G} {m : PieceSet G → ℕ} {rest : PieceSet G → Key} (hmn : ∀ C ∈ st.places, C ∈ cover C' → m C < G.W.qRun)
    (hc : ∃ C ∈ st.places, C ∈ cover C') : e8 C' g (.inr (.hid st (hidList C' st m rest))) =
      g (.inr (.point st ((st.places.map fun C => if C ∈ cover C' then (p7 C' g (.inr (.deal (m C) (.seed C))) : Key) else rest C).map .inl))) := by
  unfold e8 M.early
  rw [show locSeed (T := T) C' (.inr (.hid st (hidList C' st m rest))) = _ from if_pos ⟨valid_hid C' hmn, any_hid C' hc⟩]
  simp only [M.earlyAt, if_pos (evals_hid C' hmn hc)]
  rw [names_hid C' g hmn]; rfl
theorem twin_hidAt (s : Box' T) (hs : Made s) (st : Stem G) (m : PieceSet G → ℕ) (rest : PieceSet G → Key) :
    Twin (p7 C' g) (e8 C' g) (hidAt C' 7 s st m rest) (hidAt C' 8 s st m rest) := by
  have n7 : NoDraw (hidAt C' 7 s st m rest).run := by
    simp only [hidAt, Nat.reduceLeDiff, false_and, ↓reduceIte]
    exact noDraw_run_bind (noDraw_seeds C' s 7 (by norm_num) _ _ _) fun _ => noDraw_up (by cases st <;> exact noDraw_call _)
  have n8 : NoDraw (hidAt C' 8 s st m rest).run := by
    simp only [hidAt, Nat.reduceLeDiff, true_and, ↓reduceIte]; split
    · exact noDraw_run_bind (noDraw_must _) fun _ => noDraw_up (noDraw_call _)
    · exact noDraw_run_bind (noDraw_seeds C' s 8 (by norm_num) _ _ _) fun _ => noDraw_up (by cases st <;> exact noDraw_call _)
  unfold Twin; rw [fixed_eval _ n7, fixed_eval _ n8]; congr 1
  have s78 : seedsOf C' 8 s st.places m rest = seedsOf C' 7 s st.places m rest := by
    simp only [seedsOf, dealOf, Nat.reduceLeDiff, ↓reduceIte]
  simp only [hidAt, Nat.reduceLeDiff, false_and, true_and, ↓reduceIte]
  rw [eval_run_bind, eval_seeds]
  by_cases hc : ∃ C ∈ st.places, C ∈ cover C'
  · rw [if_pos hc]
    by_cases hm : ∀ C ∈ st.places, C ∈ cover C' → (s.made (m C)).isSome = true
    · have hmn : ∀ C ∈ st.places, C ∈ cover C' → m C < G.W.qRun := fun C h1 h2 => hs _ (hm C h1 h2)
      rw [if_pos hm]
      simp only [must, if_pos hm, Option.elim, eval_run_bind, eval_run_pure, cell, eval_up_call]
      rw [eval_plain]
      show _ = some (e8 C' g (.inr (.hid st (hidList C' st m rest))))
      rw [e8_hid C' g hmn hc]
    · rw [if_neg hm]; simp only [must, if_neg hm]; rfl
  · rw [if_neg hc, s78, eval_run_bind, eval_seeds]
    have hn : ∀ C ∈ st.places, C ∈ cover C' → (s.made (m C)).isSome = true := fun C h1 h2 => (hc ⟨C, h1, h2⟩).elim
    have ev : ∀ gg : (z : Ora T ⊕ Cell G) → Below T z,
        (st.places.map fun C => if C ∈ cover C' then (gg (.inr (.deal (m C) (.seed C))) : Key) else rest C) = st.places.map rest :=
      fun gg => List.map_congr_left fun C hC => if_neg fun h => hc ⟨C, hC, h⟩
    rw [if_pos hn, if_pos hn, ev, ev]
    simp only [Option.elim]
    exact eval_plain_eq C' g _ _
end Rime.Estimates.Repair.Still.Keygen.Shown
