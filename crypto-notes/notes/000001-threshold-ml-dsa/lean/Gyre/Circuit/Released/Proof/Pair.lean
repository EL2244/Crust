import Gyre.Circuit.Released.Statement
import Gyre.Circuit.Proof.ReduceJoin
import Common.Tools.Mean
/-! # The game and the reduction's run, step beside step -/
noncomputable section
namespace Gyre.Circuit.Released
open Common Classical Gyre.Circuit.Reduce
open scoped ENNReal
variable {α ρ Sh En : Type} {len : ℕ}

/-- How a game with held masks keeps its attempts. -/
structure Book (Sh En : Type) where
  (new : Bytes → Sh → Option Sig → En) (mark : En → En) (shown : En → Sh) (pair : En → Bytes × Option Sig) (out : En → Bool)
  (shown_new : ∀ m x s, shown (new m x s) = x) (pair_new : ∀ m x s, pair (new m x s) = (m, s))
  (out_new : ∀ m x s, out (new m x s) = false) (pair_mark : ∀ e, pair (mark e) = pair e)
variable (G : Runs len ρ) (att : ρ → Bytes → PMF (Sh × Option Sig)) (first : ρ → Sh → List (List Fq))
  (tail : Sh → Option (List Fq)) (K : Book Sh En)

/-- The game, with the hidden values drawn at the message. -/
def whole (x : Call) : St len Log → PMF (List Fq × St len Log) :=
  step G (fun r m log => (att r m).map fun y => (first r y.1 ++ (tail y.1).toList, (place x, m, y.2) :: log)) x
/-- The reduction inside the game with held masks. -/
def parted (x : Call) (s : St len (List ℕ × List En)) : PMF (List Fq × St len (List ℕ × List En)) :=
  let j := s.2.1.idxOf (place x)
  if x = .step (place x) ∧ s.1[place x]? = some (.after []) then
    .pure ((s.2.2[j]?.bind fun e => tail (K.shown e)).getD [], s.1.set (place x) .over, s.2.1,
      (s.2.2[j]?).elim s.2.2 fun e => s.2.2.set j (K.mark e))
  else step G (fun r m t => (att r m).map fun y => (first r y.1, t.1 ++ [place x], t.2 ++ [K.new m y.1 y.2])) x s

/-- The two runs at place `i`. -/
inductive Beside (log : Log) (ix : List ℕ) (es : List En) (i : ℕ) : Option (Attempt len) → Option (Attempt len) → Prop
  | none : i ∉ ix → Beside log ix es i none none
  | before (τ n) : i ∉ ix → Beside log ix es i (some (.before τ n)) (some (.before τ n))
  | after (rest e) : i ∈ ix → es[ix.idxOf i]? = some e → (i, K.pair e) ∈ log →
      Beside log ix es i (some (.after (rest ++ (tail (K.shown e)).toList))) (some (.after rest))
  | ended : Beside log ix es i (some .over) (some .over)
  | done : Beside log ix es i (some (.after [])) (some .over)
structure Rel (s : St len Log) (s' : St len (List ℕ × List En)) : Prop where
  length : s.1.length = s'.1.length
  count : s'.2.1.length = s'.2.2.length
  each : ∀ i, Beside tail K s.2 s'.2.1 s'.2.2 i s.1[i]? s'.1[i]?
  given : ∀ e ∈ s'.2.2, K.out e → ∃ i, (i, K.pair e) ∈ s.2 ∧ s.1[i]? = some (.after [])

variable {tail K}
theorem Rel.set {as as' : List (Attempt len)} {log log' : Log} {ix ix' : List ℕ} {es es' : List En} {i : ℕ}
    {a a' b : Attempt len} (h : Rel tail K (as, log) (as', ix, es)) (hi : as[i]? = some b) (hb : b = .after [] → a = .after [])
    (hc : ix'.length = es'.length) (hl : ∀ y ∈ log, y ∈ log') (ha : Beside tail K log' ix' es' i (some a) (some a'))
    (hix : ∀ k, k ≠ i → (k ∈ ix' ↔ k ∈ ix) ∧ (k ∈ ix → es'[ix'.idxOf k]? = es[ix.idxOf k]?))
    (he : ∀ e ∈ es', K.out e → e ∈ es ∨ (i, K.pair e) ∈ log' ∧ a = .after []) :
    Rel tail K (as.set i a, log') (as'.set i a', ix', es') := by
  have hlt : i < as.length := (List.getElem?_eq_some_iff.1 hi).1
  have hn : as.length = as'.length := h.length
  refine ⟨by simp [hn], hc, fun k => ?_, fun e he' ho => ?_⟩
  · by_cases e : k = i
    · subst e
      show Beside tail K log' ix' es' k (as.set k a)[k]? (as'.set k a')[k]?
      rwa [List.getElem?_set_self hlt, List.getElem?_set_self (hn ▸ hlt)]
    · show Beside tail K log' ix' es' k (as.set i a)[k]? (as'.set i a')[k]?
      rw [List.getElem?_set_ne (Ne.symm e), List.getElem?_set_ne (Ne.symm e)]
      have := h.each k
      dsimp only at this
      generalize as[k]? = u at this
      generalize as'[k]? = v at this
      cases this with
      | none hk => exact .none ((hix k e).1.not.2 hk)
      | before τ n hk => exact .before τ n ((hix k e).1.not.2 hk)
      | after rest y hk h1 h2 => exact .after rest y ((hix k e).1.2 hk) (((hix k e).2 hk).trans h1) (hl _ h2)
      | ended => exact .ended
      | done => exact .done
  · rcases he e he' ho with h1 | ⟨h1, rfl⟩
    · obtain ⟨k, h2, h3⟩ := h.given e h1 ho
      refine ⟨k, hl _ h2, ?_⟩
      show (as.set i a)[k]? = _
      by_cases e : k = i
      · subst e
        rw [List.getElem?_set_self hlt, hb (Option.some.inj (hi.symm.trans h3))]
      · rw [List.getElem?_set_ne (Ne.symm e)]; exact h3
    · exact ⟨i, h1, List.getElem?_set_self hlt⟩
theorem Rel.same {as as' : List (Attempt len)} {log : Log} {ix : List ℕ} {es : List En} {i : ℕ} {a a' b : Attempt len}
    (h : Rel tail K (as, log) (as', ix, es)) (hi : as[i]? = some b) (hb : b = .after [] → a = .after [])
    (ha : Beside tail K log ix es i (some a) (some a')) : Rel tail K (as.set i a, log) (as'.set i a', ix, es) :=
  h.set hi hb h.count (fun _ h => h) ha (fun _ _ => ⟨.rfl, fun _ => rfl⟩) fun _ h _ => .inl h

/-- One draw gives both answers, with one reply and related states. -/
def Coupled (p : PMF (List Fq × St len Log)) (p' : PMF (List Fq × St len (List ℕ × List En))) : Prop :=
  ∃ (γ : Type) (ν : PMF γ) (f : γ → _) (f' : γ → _), p = ν.map f ∧ p' = ν.map f' ∧
    ∀ c, (f c).1 = (f' c).1 ∧ Rel tail K (f c).2 (f' c).2
theorem Coupled.pure {o : List Fq} {s s'} (h : Rel tail K s s') :
    Coupled (len := len) (tail := tail) (K := K) (.pure (o, s)) (.pure (o, s')) :=
  ⟨Unit, .pure (), fun _ => (o, s), fun _ => (o, s'), (PMF.pure_map (fun _ => (o, s)) ()).symm,
    (PMF.pure_map (fun _ => (o, s')) ()).symm, fun _ => ⟨rfl, h⟩⟩

theorem coupled (x : Call) {s s'} (h : Rel tail K s s') :
    Coupled (tail := tail) (K := K) (whole G att first tail x s) (parted G att first tail K x s') := by
  obtain ⟨as, log⟩ := s
  obtain ⟨as', ix, es⟩ := s'
  have hn : as.length = as'.length := h.length
  have hc : ix.length = es.length := h.count
  cases x with
  | start =>
    rw [parted, if_neg (by simp)]
    refine ⟨_, unif (Tp len), _, _, rfl, rfl, fun τ => ⟨rfl, by simp [hn], hc, fun k => ?_, fun e he ho => ?_⟩⟩
    · show Beside tail K log ix es k (as ++ [.before τ 0])[k]? (as' ++ [.before τ 0])[k]?
      have := h.each k
      dsimp only at this
      rcases lt_trichotomy k as.length with l | l | l
      · rwa [List.getElem?_append_left l, List.getElem?_append_left (hn ▸ l)]
      · rw [List.getElem?_eq_none l.ge, List.getElem?_eq_none (hn ▸ l.ge)] at this
        rw [l, List.getElem?_concat_length, hn, List.getElem?_concat_length, ← hn, ← l]
        cases this with | none hk => exact .before τ 0 hk
      · rw [List.getElem?_eq_none l.le, List.getElem?_eq_none (hn ▸ l.le)] at this
        rwa [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · obtain ⟨k, h2, h3⟩ := h.given e he ho
      exact ⟨k, h2, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h3).1).trans h3⟩
  | step i =>
    have hb := h.each i
    simp only [whole, parted, place, step, true_and] at hb ⊢
    generalize hu : as[i]? = u at hb
    generalize hv : as'[i]? = v at hb
    cases hb with
    | none => rw [if_neg nofun]; exact .pure h
    | before τ n hk => rw [if_neg nofun]; exact .pure (h.same hu nofun (.before τ _ hk))
    | ended => rw [if_neg nofun]; exact .pure h
    | done => rw [if_neg nofun]; exact .pure h
    | after rest e hk h1 h2 =>
      cases rest with
      | cons o rest => rw [if_neg nofun]; exact .pure (h.same hu nofun (.after rest e hk h1 h2))
      | nil =>
        rw [if_pos rfl, h1]
        have key : Rel tail K (as.set i (.after []), log) (as'.set i .over, ix, es.set (ix.idxOf i) (K.mark e)) := by
          refine h.set hu (fun _ => rfl) (by simpa using hc) (fun _ h => h) .done (fun k hk' => ⟨.rfl, fun hk'' => ?_⟩)
            fun y hy _ => ?_
          · exact List.getElem?_set_ne fun e => hk' ((List.idxOf_inj hk).1 e).symm
          · rcases List.mem_or_eq_of_mem_set hy with hy | rfl
            exacts [.inl hy, .inr ⟨by rwa [K.pair_mark], rfl⟩]
        simp only [Option.bind_some, Option.elim, List.nil_append] at hu ⊢
        cases ht : tail (K.shown e) with
        | none =>
          rw [ht] at hu
          rw [set_same (a := .after []) hu] at key
          exact .pure key
        | some o => exact .pure key
  | message i m =>
    have hb := h.each i
    rw [parted, if_neg (by simp)]
    simp only [whole, place, step, readyAt] at hb ⊢
    generalize hu : as[i]? = u at hb
    generalize hv : as'[i]? = v at hb
    cases hb with
    | none => exact .pure h
    | ended => exact .pure h
    | done => exact .pure h
    | after => exact .pure h
    | before τ n hk =>
      dsimp only
      cases ready G τ n with
      | none => exact .pure h
      | some r =>
        refine ⟨_, att r m, _, _, PMF.map_comp _ _ _, PMF.map_comp _ _ _, fun y => ⟨rfl, ?_⟩⟩
        have hj : (ix ++ [i]).idxOf i = es.length := by rw [List.idxOf_append_of_notMem hk, ← hc]; simp
        have hB := Beside.after (len := len) (tail := tail) (K := K) (log := (i, m, y.2) :: log) (ix := ix ++ [i])
          (es := es ++ [K.new m y.1 y.2]) (i := i) (first r y.1) (K.new m y.1 y.2) (by simp)
          (by rw [hj, List.getElem?_concat_length]) (by simp [K.pair_new])
        rw [K.shown_new] at hB
        refine h.set hu nofun (by simp [hc]) (fun _ h => List.mem_cons_of_mem _ h) hB
          (fun k hk' => ⟨by simp [hk'], fun hk'' => ?_⟩) fun e he ho => ?_
        · rw [List.idxOf_append_of_mem hk'', List.getElem?_append_left (hc ▸ List.idxOf_lt_length_of_mem hk'')]
        · rcases List.mem_append.1 he with he | he
          · exact .inl he
          · rw [List.mem_singleton.1 he, K.out_new] at ho; cases ho
  | disclose i =>
    have hb := h.each i
    rw [parted, if_neg (by simp)]
    simp only [whole, step] at hb ⊢
    generalize hu : as[i]? = u at hb
    generalize hv : as'[i]? = v at hb
    cases hb with
    | none => exact .pure h
    | ended => exact .pure h
    | done => exact .pure h
    | after => exact .pure h
    | before τ n hk => exact .pure (h.same hu nofun .ended)

theorem beside_run {φ : α × St len Log → ℝ≥0∞} {φ' : α × St len (List ℕ × List En) → ℝ≥0∞}
    (hφ : ∀ o s s', Rel tail K s s' → φ (o, s) ≤ φ' (o, s')) (p : Prog Call (fun _ => List Fq) α) {s s'} (h : Rel tail K s s') :
    mean (lawWith (whole G att first tail) p s) φ ≤ mean (lawWith (parted G att first tail K) p s') φ' := by
  induction p generalizing s s' with
  | ret o => simp only [lawWith, mean_pure]; exact hφ o _ _ h
  | draw κ k ih => simp only [lawWith, mean_bind]; exact mean_mono κ fun b _ => ih b h
  | ask x k ih =>
    obtain ⟨γ, ν, f, f', e, e', hf⟩ := coupled G att first x h
    simp only [lawWith, e, e', mean_bind, mean_map]
    exact mean_mono ν fun c _ => (hf c).1 ▸ ih _ (hf c).2
theorem rel_empty : Rel (len := len) tail K ([], []) ([], [], []) := ⟨rfl, rfl, fun _ => .none (by simp), by simp⟩
end Gyre.Circuit.Released
