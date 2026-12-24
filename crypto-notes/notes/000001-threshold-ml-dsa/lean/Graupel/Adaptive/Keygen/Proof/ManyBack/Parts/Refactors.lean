import Graupel.Adaptive.Keygen.Proof.ManyBack.Parts.Inside
/-! # Pads above the layer of sessions, or split by it -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack.Part
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Padded)
open Graupel.Keygen.Whole.Mirror (map_same bind_same)
open Many (Falls fell)
open Pads (Cover Edge)
open Plays (Real)
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {τ : Type}
  {g : (x : Bare T N F) → τ → PMF (x.Ans T N D F × τ)}

abbrev Sessions (T N : ℕ) (D : Tape) {E : Evaluator} (F : Primitives E) := List (Net.Digest N × Option (Real T N D F))
/-- The sessions with their covers. -/
def merged (S : Sessions T N D F) (K : List Cover) : List (Net.Digest N × Option (Real T N D F × Cover)) :=
  List.zipWith (fun u k => (u.1, u.2.map (·, k))) S K
/-- The number o is that of the chosen session, k is its cover, and b is its table. -/
structure Fit (o : Option ℕ) (C : Finset Party) (K : List Cover) (S : Sessions T N D F) (a a' : Looks) (k : Cover) (b : Edges) : Prop where
  len : K.length = S.length
  pick : ∀ (j : ℕ) u, S[j]? = some u → (u.2 = none ↔ o = some j)
  before : o = none → k = cover C ∧ b = fun _ => none
  after : ∀ j, o = some j → K[j]? = some k
  tabs : Tabs o a a' b
  fresh : ∀ i z, S.length ≤ i → a' (i, z) = none
abbrev Left (T N : ℕ) (D : Tape) {E : Evaluator} (F : Primitives E) (τ : Type) := (Finset Party × List Cover) × Looks × Sheet T N D F × τ
abbrev Right (T N : ℕ) (D : Tape) {E : Evaluator} (F : Primitives E) (τ : Type) :=
  (List Party × List (Net.Digest N × Option (Real T N D F × Cover)) × List (Many.Shown D (E := E))) × Looks × Cover × Edges × τ
def Alike (u : Left T N D F τ) (v : Right T N D F τ) : Prop := let s := u.2.2.1
  u.1.1 = s.2.1.toFinset ∧ v.1 = (s.2.1, merged s.2.2.1 u.1.2, s.2.2.2) ∧ v.2.2.2.2 = u.2.2.2 ∧
    ∃ o, Fit o u.1.1 u.1.2 s.2.2.1 u.2.1 v.2.1 v.2.2.1 v.2.2.2.1
variable {S : Sessions T N D F} {K : List Cover}
theorem merged_get (j : ℕ) : (merged S K)[j]? = S[j]?.bind fun u => K[j]?.map fun k => (u.1, u.2.map (·, k)) := by
  rw [merged, List.getElem?_zipWith]; cases S[j]? <;> cases K[j]? <;> rfl
theorem merged_keys (len : K.length = S.length) : (merged S K).map (·.1) = S.map (·.1) := by
  induction S generalizing K with
  | nil => rfl
  | cons u S ih => cases K with
    | nil => cases len
    | cons k K => exact congrArg _ (ih (Nat.succ.inj len))
theorem merged_length (len : K.length = S.length) : (merged S K).length = S.length := by simp [merged, len]
theorem merged_own {j d} (run : S[j]? = some (d, none)) (k) : merged S (K.set j k) = merged S K := List.ext_getElem? fun i => by
  rw [merged_get, merged_get, List.getElem?_set]
  split_ifs with q l
  · subst q; rw [run, List.getElem?_eq_getElem l]; rfl
  · subst q; rw [List.getElem?_eq_none_iff.2 (not_lt.1 l)]
  · rfl
theorem merged_set (j d s k) : merged (S.set j (d, some s)) (K.set j k) = (merged S K).set j (d, some (s, k)) := by
  induction S generalizing K j with
  | nil => rfl
  | cons u S ih => cases K with
    | nil => cases j <;> rfl
    | cons k' K => cases j with
      | zero => rfl
      | succ j => exact congrArg _ (ih j)
theorem merged_append (len : K.length = S.length) (u k) : merged (S ++ [u]) (K ++ [k]) = merged S K ++ [(u.1, u.2.map (·, k))] :=
  List.zipWith_append len.symm
theorem merged_fall (len : K.length = S.length) (i) (z : Many.Shown D (E := E)) :
    ((merged S K).map fun u => u.2.elim z fun a => (fell i a.1).1) = S.map (fun u => u.2.elim z fun a => (fell i a).1) ∧
    ((merged S K).map fun u => (u.1, u.2.map fun a => ((fell i a.1).2, a.2.fell i))) =
      merged (S.map fun u => (u.1, u.2.map fun a => (fell i a).2)) (K.map (.fell i)) := by
  induction S generalizing K with
  | nil => exact ⟨rfl, rfl⟩
  | cons u S ih => cases K with
    | nil => cases len
    | cons k K =>
      obtain ⟨d, _ | s⟩ := u <;> exact ⟨congrArg _ (ih (Nat.succ.inj len)).1, congrArg _ (ih (Nat.succ.inj len)).2⟩
variable (loads c) in
def sorts (x : Move T N F) (v : List Party × List (Net.Digest N × Option (Real T N D F × Cover)) × List (Many.Shown D (E := E))) :
    Outer T N D F (x.Ans T N D F × List Party × List (Net.Digest N × Option (Real T N D F × Cover)) × List (Many.Shown D (E := E))) :=
  sorting T N loads D F c x v
section
variable (L : List Party) (S : List (Net.Digest N × Option (Real T N D F × Cover))) (l : List (Many.Shown D (E := E)))
theorem sorts_fall (i) : sorts loads c (.inl (.fall i)) (L, S, l) = if Falls T N L i then
    (fun z => (some (S.map fun u => u.2.elim z fun a => (fell i a.1).1), L ++ [i],
      S.map fun u => (u.1, u.2.map fun a => ((fell i a.1).2, a.2.fell i)), l ++ [z])) <$> move T N D F (.base (.fall i)) else pure (none, L, S, l) := by
  have e : sorts loads c (.inl (.fall i)) (L, S, l) = if Falls T N L i then move T N D F (.base (.fall i)) >>= fun z =>
      (fun y => (some (y.map (·.1)), L ++ [i], y.map (·.2), l ++ [z])) <$> S.mapM fun u => u.2.elim (pure (z, u)) fun a =>
        (fun r => (r.1, u.1, some (r.2, a.2.fell i))) <$> down T N D F (Plays.real loads c (.fall i) a.1) else pure (none, L, S, l) := rfl
  have f (z : Many.Shown D (E := E)) (u : Net.Digest N × Option (Real T N D F × Cover)) : (u.2.elim (pure (z, u)) fun a =>
      (fun r => (r.1, u.1, some (r.2, a.2.fell i))) <$> down T N D F (Plays.real loads c (.fall i) a.1)) =
      pure (u.2.elim z fun a => (fell i a.1).1, u.1, u.2.map fun a => ((fell i a.1).2, a.2.fell i)) := by
    obtain ⟨d, _ | a⟩ := u
    · rfl
    · rw [Option.elim_some, Many.real_fall]; rfl
  rw [e]
  refine ite_congr rfl (fun _ => congrArg (_ >>= ·) (funext fun z => ?_)) fun _ => rfl
  rw [funext (f z), Many.map_pure', map_pure, List.map_map, List.map_map]; rfl
theorem sorts_within (j y) : sorts loads c (.inl (.within j y)) (L, S, l) = (S[j]?.filter fun _ => ∀ i, y ≠ .fall i).elim (pure (none, L, S, l)) fun u =>
    u.2.elim ((fun r => (some r, L, S, l)) <$> move T N D F (.base y)) fun a => (fun r => (some r.1.1, L, S.set j (u.1, some (r.2, r.1.2)), l)) <$>
      (Pads.answer T N D F Cover.fell (.inl (.inl y)) a.2).serve (native loads c j) a.1 := by
  simp only [sorts, sorting]
  congr 1; funext u; congr 1; funext a; congr 2; funext x s
  rcases x with (y | σ) | z <;> rfl
theorem sorts_look (j z) : sorts loads c (.inr (j, z)) (L, S, l) = S[j]?.elim (pure (none, L, S, l)) fun u =>
    u.2.elim ((·, L, S, l) <$> call (Sum.inl (Sum.inl (Sum.inr z)))) fun a =>
      (fun r => (r.1.1, L, S, l)) <$> (Pads.answer T N D F Cover.fell (.inr z) a.2).serve (native loads c j) a.1 := by
  simp only [sorts, sorting]
  congr 1; funext u; congr 1; funext a; congr 2; funext x s
  rcases x with (y | σ) | z <;> rfl
theorem sorts_pass (d) {n} (len : S.length = n) : sorts loads c (.inl (.pass d)) (L, S, l) = if d ∈ S.map (·.1) then pure (none, L, S, l) else
    call (Sum.inl (Sum.inr (n, d))) >>= (·.elim (pure (none, L, S, l)) (·.elim
      ((fun _ => (some l, L, S ++ [(d, none)], l)) <$> move T N D F (.pass d)) fun x => (fun r : _ × Real T N D F =>
        (some r.1, L, S ++ [(d, some (r.2, cover L.toFinset))], l)) <$> down T N D F (Many.opening T N loads D F c L x))) := by subst len; rfl
variable (C : Finset Party) (K : List Cover)
theorem padded_within (j y) : padded T N D F (.inl (.within j y)) (C, K) = (K[j]?.filter fun _ => ∀ i, y ≠ .fall i).elim (pure (none, C, K)) fun k =>
    (fun r => (some r.1, C, K.set j r.2)) <$> (Pads.answer T N D F Cover.fell (.inl (.inl y)) k).via (inward j) := rfl
theorem padded_look (j z) : padded T N D F (.inr (j, z)) (C, K) = K[j]?.elim (pure (none, C, K)) fun k =>
    (fun r => (r.1, C, K)) <$> (Pads.answer T N D F Cover.fell (.inr z) k).via (inward j) := rfl
end
theorem look_keeps {σ : Type} {H : (x : Pads.Call T N F) → σ → PMF _} (z k t) :
    ∀ r ∈ (lawWith H (Pads.answer T N D F Cover.fell (.inr z) k) t).support, r.1.2 = k := fun r m => by
  simp only [Pads.answer] at m
  split_ifs at m
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; rfl
  · rw [mem_lawWith_pure.1 m]
theorem look_native {σ : Type} {H : (x : Focus T N F ⊕ Look) → σ → PMF _} (j z k s t) :
    ∀ r ∈ (lawWith H ((Pads.answer T N D F Cover.fell (.inr z) k).serve (native loads c j) s) t).support, r.1.2 = s := fun r m => by
  simp only [Pads.answer, Pads.pad] at m
  split_ifs at m
  all_goals first | (rw [show r = _ from mem_lawWith_pure.1 m]) | skip
  all_goals
    simp only [serve_map, serve_call, native, Functor.map_map] at m
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; rfl
theorem Fit.get {o C a a' k b} (e : Fit o C K S a a' k b) {j : ℕ} {u} (run : S[j]? = some u) : ∃ k', K[j]? = some k' :=
  ⟨_, List.getElem?_eq_getElem (e.len ▸ (List.getElem?_eq_some_iff.1 run).1)⟩
variable (loads c g) in
abbrev left := under (above loads c g) (padded T N D F)
variable (loads c g) in
abbrev right := under (below g) (sorts loads c)
theorem one_step (x : Move T N F) (u : Left T N D F τ) (v : Right T N D F τ) (e : Alike u v) :
    Coupled (fun r r' => r.2.2.2.1.1 ∨ r.1 = r'.1 ∧ Alike r.2 r'.2) 1 0 (left loads c g x u) (right loads c g x v) := by
  obtain ⟨⟨C, K⟩, a, ⟨bad, L, S, l⟩, t⟩ := u
  obtain ⟨v, a', k, b, t'⟩ := v
  obtain ⟨e₁, e₂, e₃, o, fit⟩ := e
  dsimp only at e₁ e₂ e₃ fit
  subst e₁ e₂ t'
  refine Coupled.map ?_
  dsimp only
  have pass (x : Many.Move T N F) (y : Net.Move T N F) (q : Open y) (f : y.Ans T N D F → x.Ans T N D F)
      (e : plain T N loads D F c x (bad, L, S, l) = (fun r => (f r, bad, L, S, l)) <$> step T N D F y) :
      Coupled (fun r r' => r.2.2.1.1 ∨ r.1.1 = r'.1.1 ∧ Alike (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
        (lawWith (above loads c g) ((·, L.toFinset, K) <$> call (Sum.inl x)) (a, (bad, L, S, l), t))
        (lawWith (below g) ((fun r => (f r, L, merged S K, l)) <$> move T N D F y) (a', k, b, t)) := by
    rw [lawWith_map, lawWith_call, above_move, e, lawWith_map, step, lawWith_call, lawWith_map, move, lawWith_call, below_move _ _ _ _ q]
    simp only [PMF.map_comp]
    exact map_same _ fun r _ => .inr ⟨rfl, rfl, rfl, rfl, o, fit⟩
  rcases x with (z | i | ⟨j, y⟩ | j | ⟨j, i, r, held⟩ | ⟨e, d⟩ | d | j) | ⟨j, z⟩
  · rcases z with z | z
    exacts [pass (.ask (.inl z)) (.base (.move (.oracle z))) trivial id rfl,
      pass (.ask (.inr z)) (.base (.stream z)) trivial id rfl]
  · simp only [padded, sorts_fall]
    rw [lawWith_map, lawWith_call, above_move]
    simp only [plain]
    split_ifs with q
    swap
    · rw [lawWith_pure, PMF.pure_map, PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, rfl, rfl, rfl, o, fit⟩)
    rw [lawWith_map, lawWith_map, step, move, lawWith_call, lawWith_call, below_fall]
    simp only [PMF.map_comp]
    refine map_same _ ?_
    rintro ⟨_ | z, t'⟩ -
    · exact .inl (.inr rfl)
    obtain ⟨m₁, m₂⟩ := merged_fall fit.len i (some z)
    refine .inr ⟨congrArg some m₁.symm, by simp, congrArg (fun y => (L ++ [i], y, l ++ [some z])) m₂, rfl, o, by simp [fit.len], fun j u run => ?_,
      fun n => ⟨by rw [(fit.before n).1]; rfl, (fit.before n).2⟩, fun j n => by simp [fit.after j n], fit.tabs,
      fun i z le => fit.fresh i z (by simpa using le)⟩
    simp only [comp_apply, List.getElem?_map, Option.map_eq_some_iff] at run
    obtain ⟨u', run, rfl⟩ := run
    simpa using fit.pick j u' run
  · rw [padded_within, sorts_within, merged_get]
    rcases run : S[j]? with _ | ⟨d, s⟩
    · rw [List.getElem?_eq_none_iff.2 (fit.len ▸ List.getElem?_eq_none_iff.1 run)]
      exact Coupled.pure (.inr ⟨rfl, rfl, rfl, rfl, o, fit⟩)
    obtain ⟨k', cov⟩ := fit.get run
    simp only [cov, Option.bind_some, Option.map_some, Option.filter_some]
    split_ifs with q
    swap
    · exact Coupled.pure (.inr ⟨rfl, rfl, rfl, rfl, o, fit⟩)
    have few := answer_still (D := D) Cover.fell (x := .inl (.inl y)) (fun i e => of_decide_eq_true q i (by cases e; rfl)) k'
    have lt := (List.getElem?_eq_some_iff.1 run).1
    rcases s with _ | s
    · obtain rfl := (fit.pick j _ run).1 rfl
      obtain rfl : k' = k := Option.some.inj (cov.symm.trans (fit.after j rfl))
      simp only [Option.elim_some, Option.map_none, Option.elim_none]
      rw [lawWith_map, lawWith_map, move, lawWith_call, below_base, PMF.map_comp]
      refine Coupled.map ((inside_chosen few run fit.tabs t).mono ?_ le_rfl le_rfl)
      rintro ⟨r, a₂, v⟩ ⟨r', b₂, t₂⟩ ⟨e₁, e₂, tabs⟩
      dsimp only at e₁ e₂ tabs
      subst r' v
      exact .inr ⟨rfl, rfl, by simp only [comp_apply, merged_own run], rfl, some j, by simp [fit.len], fit.pick, nofun,
        fun _ n => by cases n; exact List.getElem?_set_self (fit.len ▸ lt), tabs, fit.fresh⟩
    · have n : o ≠ some j := fun n => nomatch (fit.pick j _ run).2 n
      simp only [Option.elim_some, Option.map_some]
      rw [lawWith_map, lawWith_map]
      refine Coupled.map ((inside_other few run n fit.tabs fit.fresh k t).mono ?_ le_rfl le_rfl)
      rintro ⟨r, a₂, v⟩ ⟨⟨r', s₂⟩, a₃, k₂, b₂, t₂⟩ ⟨e₁, e₂, e₃, e₄, tabs, fresh⟩
      dsimp only at e₁ e₂ e₃ e₄ tabs fresh
      subst r' v k₂ b₂
      refine .inr ⟨rfl, rfl, by simp only [merged_set], rfl, o, by simp [fit.len], fun i u run' => ?_, fit.before, fun i m => ?_, tabs,
        fun i z le => fresh i z (by simpa using le)⟩
      · rcases Many.get_set run' with ⟨rfl, rfl⟩ | ⟨-, run'⟩
        exacts [⟨nofun, fun m => (n m).elim⟩, fit.pick i u run']
      · exact (List.getElem?_set_ne fun w : j = i => n (w ▸ m)).trans (fit.after i m)
  · exact pass (.start j) (.start j) trivial id rfl
  · exact pass (.reply j i r held) (.reply j i r held) trivial id rfl
  · exact pass (.coin e d) (.coin e d) trivial id rfl
  · simp only [padded, sorts_pass _ _ _ _ (merged_length fit.len), merged_keys fit.len]
    rw [lawWith_map, lawWith_call, above_move]
    simp only [plain]
    split_ifs with q
    · rw [lawWith_pure, PMF.pure_map, PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, rfl, rfl, rfl, o, fit⟩)
    rw [lawWith_call_seq, lawWith_call_seq, below_side, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    refine bind_same _ ?_
    have more {u : Net.Digest N × Option (Real T N D F)} {i u'} (run : (S ++ [u])[i]? = some u') : S[i]? = some u' ∨ i = S.length ∧ u' = u := by
      have lt := (List.getElem?_eq_some_iff.1 run).1
      rw [List.getElem?_append] at run
      split_ifs at run with w
      exacts [.inl run, .inr ⟨by simp at lt; omega, List.mem_singleton.1 (List.mem_of_getElem? run)⟩]
    rintro ⟨_ | _ | x, t'⟩ -
    · simp only [comp_apply, Option.elim_none, lawWith_pure, PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, rfl, rfl, rfl, o, fit⟩)
    · simp only [comp_apply, Option.elim_some, Option.elim_none]
      rw [lawWith_map, lawWith_map, step, move, lawWith_call, lawWith_call, below_move _ _ _ _ (by trivial)]
      simp only [PMF.map_comp]
      refine map_same _ fun r _ => ?_
      rcases o with _ | j
      swap
      · obtain ⟨u, run⟩ : ∃ u, S[j]? = some u := ⟨_, List.getElem?_eq_getElem (fit.len ▸ (List.getElem?_eq_some_iff.1 (fit.after j rfl)).1)⟩
        exact .inl (.inr ⟨u, List.mem_of_getElem? run, (fit.pick j u run).2 rfl⟩)
      obtain ⟨rfl, rfl⟩ := fit.before rfl
      refine .inr ⟨rfl, rfl, by simp only [comp_apply, Option.isSome_some, if_true, merged_append fit.len]; rfl, rfl, some S.length,
        by simp [fit.len], fun i u run => ?_, nofun, fun _ n => by cases n; simp [← fit.len], fun i z => ?_,
        fun i z le => fit.fresh i z (by simp at le; omega)⟩
      · rcases more run with run | ⟨rfl, rfl⟩
        · have := (List.getElem?_eq_some_iff.1 run).1
          exact ⟨fun m => (nomatch (fit.pick i u run).1 m), fun m => by cases m; omega⟩
        · exact ⟨fun _ => rfl, fun _ => rfl⟩
      · refine (fit.tabs i z).trans ((if_neg nofun).trans ?_)
        split_ifs with w
        exacts [by cases w; exact fit.fresh _ z le_rfl, rfl]
    · simp only [comp_apply, Option.elim_some]
      rw [lawWith_map, lawWith_map]
      erw [below_down]
      simp only [PMF.map_comp]
      refine map_same _ fun r _ => .inr ⟨rfl, rfl, by simp only [comp_apply, Option.isSome_some, if_true, merged_append fit.len]; rfl, rfl, o,
        by simp [fit.len], fun i u run => ?_, fit.before, fun i n => ?_, fit.tabs, fun i z le => fit.fresh i z (by simp at le; omega)⟩
      · rcases more run with run | ⟨rfl, rfl⟩
        · exact fit.pick i u run
        · exact ⟨nofun, fun m => absurd (List.getElem?_eq_some_iff.1 (fit.after _ m)).1 (by rw [fit.len]; exact lt_irrefl _)⟩
      · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 (fit.after i n)).1).trans (fit.after i n)
  · exact pass (.tape j) (.tape j) trivial id rfl
  · rw [padded_look, sorts_look, merged_get]
    rcases run : S[j]? with _ | ⟨d, s⟩
    · rw [List.getElem?_eq_none_iff.2 (fit.len ▸ List.getElem?_eq_none_iff.1 run)]
      exact Coupled.pure (.inr ⟨rfl, rfl, rfl, rfl, o, fit⟩)
    obtain ⟨k', cov⟩ := fit.get run
    simp only [cov, Option.bind_some, Option.map_some, Option.elim_some]
    have few := answer_still (D := D) (T := T) (N := N) (F := F) Cover.fell (x := .inr z) nofun k'
    rcases s with _ | s
    · obtain rfl := (fit.pick j _ run).1 rfl
      obtain rfl : k' = k := Option.some.inj (cov.symm.trans (fit.after j rfl))
      simp only [Option.map_none, Option.elim_none]
      rw [lawWith_map, lawWith_map, lawWith_call, below_look, PMF.map_comp]
      refine Coupled.map ((NetBack.flip (Keygen.Whole.Mirror.with_left (NetBack.flip (inside_chosen few run fit.tabs t))
        (look_keeps z k' _))).mono ?_ le_rfl le_rfl)
      rintro ⟨r, a₂, v⟩ ⟨r', b₂, t₂⟩ ⟨same, e₁, e₂, tabs⟩
      dsimp only at same e₁ e₂ tabs
      subst r' v
      exact .inr ⟨rfl, rfl, rfl, rfl, some j, fit.len, fit.pick, nofun, fun i n => (fit.after i n).trans (congrArg some same.symm), tabs, fit.fresh⟩
    · have n : o ≠ some j := fun n => nomatch (fit.pick j _ run).2 n
      simp only [Option.map_some, Option.elim_some]
      rw [lawWith_map, lawWith_map]
      refine Coupled.map ((NetBack.flip (Keygen.Whole.Mirror.with_left (NetBack.flip (inside_other few run n fit.tabs fit.fresh k t))
        (look_native j z k' s _))).mono ?_ le_rfl le_rfl)
      rintro ⟨r, a₂, v⟩ ⟨⟨r', s₂⟩, a₃, k₂, b₂, t₂⟩ ⟨e₀, e₁, e₂, e₃, e₄, tabs, fresh⟩
      dsimp only at e₀ e₁ e₂ e₃ e₄ tabs fresh
      subst s r' v k₂ b₂
      obtain ⟨lt, nth⟩ := List.getElem?_eq_some_iff.1 run
      have same : S.set j (d, some s₂) = S := by rw [← nth, List.set_getElem_self]
      dsimp only
      rw [same]
      exact .inr ⟨rfl, rfl, rfl, rfl, o, fit.len, fit.pick, fit.before, fit.after, tabs, fresh⟩
theorem plain_stays (x) (v : Sheet T N D F) (t) (e : v.1) : ∀ r ∈ (lawWith g (plain T N loads D F c x v) t).support, r.1.2.1 := fun r m => by
  obtain ⟨bad, L, S, l⟩ := v
  rcases x with z | i | ⟨j, y⟩ | j | ⟨j, i, x, held⟩ | ⟨x, d⟩ | d | j <;> simp only [plain] at m
  case fall =>
    split_ifs at m
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact .inl e
    · rw [mem_lawWith_pure.1 m]; exact e
  case within =>
    rcases q : S[j]?.filter _ with _ | ⟨d, _ | s⟩ <;> rw [q] at m
    · rw [show r = _ from mem_lawWith_pure.1 m]; exact e
    all_goals obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact e
  case pass =>
    split_ifs at m
    · rw [mem_lawWith_pure.1 m]; exact e
    obtain ⟨⟨_ | _ | x, t'⟩, -, m⟩ := mem_lawWith_seq.1 m
    · rw [show r = _ from mem_lawWith_pure.1 m]; exact e
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact .inl e
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact e
  all_goals obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact e
theorem stays (x : Move T N F) (u : Left T N D F τ) (e : u.2.2.1.1) : ∀ r ∈ (left loads c g x u).support, r.2.2.2.1.1 := fun r m => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  refine lawWith_inv (Inv := fun s : Looks × Sheet T N D F × τ => s.2.1.1) ?_ _ e y hy
  rintro (x | z) ⟨a, v, t⟩ e r m
  · rw [above_move] at m
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact plain_stays x v t e y hy
  · rcases q : a z with _ | w
    · rw [show above loads c g (.inr z) (a, v, t) = _ from NetBack.beside_none q _] at m
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact e
    · rw [show above loads c g (.inr z) (a, v, t) = _ from NetBack.beside_some q _] at m
      rw [(PMF.mem_support_pure_iff ..).1 m]; exact e
theorem refactors : Refactors := fun T N loads D E F c A s τ g t φ one zero => by
  have run := Keygen.Whole.Mirror.run (stays (loads := loads) (c := c) (g := g)) one_step (A s)
    (s := ((∅, []), fun _ => none, (False, [], [], []), t)) (t := (([], [], []), fun _ => none, .start 0, fun _ => none, t))
    ⟨rfl, rfl, rfl, none, rfl, nofun, fun _ => ⟨rfl, rfl⟩, nofun, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have cv : covering T N D F (focused T N loads D F c A) s = aside (fun _ : Edge => unif Padded)
      (Prod.fst <$> (focused T N loads D F c A s).serve cov (Cover.start 0)) := by
    unfold covering; congr 3
  rw [cv]
  refine ((mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans
    ((mean_lawWith_map ..).trans (mean_lawWith_serve ..)))))).trans_le (le_trans ?_ (le_of_eq (Eq.symm ((mean_lawWith_map ..).trans
      ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans
        ((mean_lawWith_serve ..).trans ((mean_lawWith_seq ..).trans (mean_lawWith_serve ..)))))))))))
  refine (run _ _ (fun _ => mean_le_one _ fun _ => one ..) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨f, ⟨C, K⟩, a, ⟨bad, L, S, l⟩, t⟩ ⟨f', v, a', k, b, t'⟩ e
  refine (mean_pure ..).trans_le (le_trans ?_ (Eq.ge (mean_pure ..)))
  dsimp only
  by_cases q : ¬ bad ∧ ∃ d, S[f.1]? = some (d, none)
  swap
  · rw [if_neg q, zero]; exact zero_le
  obtain e | ⟨e₀, -, e₂, e₃, o, fit⟩ := e
  · exact (q.1 e).elim
  dsimp only at e₀ e₂ e₃ fit
  subst f' v t'
  obtain ⟨d, run⟩ := q.2
  obtain ⟨k', cov⟩ := fit.get run
  rw [if_pos q, if_pos ⟨d, (merged_get _).trans (by rw [run, cov]; rfl)⟩]
end Graupel.Adaptive.Keygen.ManyBack.Part
