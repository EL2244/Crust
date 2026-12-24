import Ml87.ShortLived.Proof.SealedHost
import Ml87.ShortLived.Proof.SealedFix
-- A copy of `ShortLived.Proof.SealedTrue` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The host fits Hide, and its world true is the middle world until a seed equals a secret of a smaller number -/
noncomputable section
namespace ShortLived.Shown
open Common Classical Function
open scoped ENNReal
variable {St Sd Z : Type} {Y : St → Type} {V : Z → Type}

/-- The secrets that scan returns. -/
def secrets (z : St × ℕ → Sd) (k : ℕ) (s : St) : ℕ → Option Sd := fun i => if i < k then some (z (s, i)) else none
theorem fixed_scan (g : (c : St × ℕ ⊕ Z) → Two (fun _ => Sd) V c) (s : St) (k : ℕ) :
    fixed g (scan s k) = .pure (secrets (fun q => g (.inl q)) k s) := by
  induction k with
  | zero => exact congrArg PMF.pure (funext fun i => by simp [secrets])
  | succ k ih =>
    simp only [scan, fix_bind, ih, fix_call, fix_pure, PMF.pure_bind]
    refine congrArg PMF.pure (funext fun i => ?_)
    by_cases h : i = k
    · subst h; simp [secrets]
    · simp only [update_of_ne h, secrets]; exact if_congr (by omega) rfl rfl
theorem noDraw_bind {α β : Type} {p : Prog Z V α} {f : α → Prog Z V β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) :
    NoDraw (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw p k ih => exact hp.elim
  | ask z k ih => exact fun v => ih v (hp v)
theorem noDraw_scan (s : St) (k : ℕ) : NoDraw (scan (Sd := Sd) (V := V) s k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact noDraw_bind ih fun _ _ => trivial
theorem spot_injective (v : St → ℕ → Option Sd) : Injective fun p : St × Sd => spot (v p.1) p := by
  rintro ⟨s, a⟩ ⟨s', b⟩ h
  simp only [spot, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  split_ifs at h with h1 h2
  · have e := Nat.find_spec h1
    rw [Sum.inr.inj h, Nat.find_spec h2] at e
    rw [Option.some.inj e]
  · rw [Sum.inl.inj h]
theorem fixed_fetch (g : (c : St × ℕ ⊕ St × (Sd ⊕ ℕ)) → Bot Sd Y c) (m : ℕ) (p : St × Sd) :
    fixed g (do let v ← scan p.1 m; call (Sum.inr (spot v p)) : Prog _ (Bot Sd Y) (Y p.1)) =
      .pure (g (.inr (spot (secrets (fun q => g (.inl q)) m p.1) p))) := by
  refine (fix_bind g _ _).trans ?_
  rw [fixed_scan, PMF.pure_bind]; rfl
variable [Fintype Sd] [Nonempty Sd] (ν : (s : St) → PMF (Y s)) (m : ℕ)
theorem host_ok : (host ν m (Sd := Sd)).Ok := by
  refine ⟨fun b (B : Box Sd Y) p => ?_, fun (B : Box Sd Y) p => ?_, fun g (B : Box Sd Y) p h => ?_⟩
  · show NoDraw (read m b B p)
    unfold read
    cases B.cells p with
    | some v => trivial
    | none =>
      cases b with
      | true => exact noDraw_bind (noDraw_scan _ _) fun _ _ => trivial
      | false => exact fun _ => trivial
  · show NoDraw (hit m B p)
    unfold hit
    split_ifs
    · exact noDraw_bind (noDraw_scan _ _) fun _ => trivial
    · trivial
  · change fixed g (hit m B p) = _ at h
    show fixed g (read m true B p) = fixed g (read m false B p)
    unfold read
    cases e : B.cells p with
    | some v => rfl
    | none =>
      rw [hit, if_pos e, fix_map, fixed_scan, PMF.pure_map] at h
      have h' : ¬ ∃ i, secrets (fun q => g (.inl q)) m p.1 i = some p.2 := fun h' => by
        have := congrArg (· false) h
        simp [h'] at this
      refine (fixed_fetch g m p).trans (congrArg PMF.pure ?_)
      let f : Sd ⊕ ℕ → Y p.1 := fun a => g (.inr (p.1, a))
      exact congrArg f (dif_neg h')

section
variable (z : St × ℕ → Sd) (gb : (q : St × (Sd ⊕ ℕ)) → Y q.1)
/-- The oracle that world true reads where no cell is written. -/
def seen (p : St × Sd) : Y p.1 := gb (spot (secrets z m p.1) p)
/-- No secret of a smaller number at this stem equals the secret of n. -/
def First (s : St) (n : ℕ) : Prop := ∀ i < n, z (s, i) ≠ z (s, n)
omit [Fintype Sd] [Nonempty Sd] in
theorem seen_first {s : St} {n : ℕ} (hn : n < m) (h : First z s n) : seen m z gb (s, z (s, n)) = gb (s, .inr n) := by
  have e : ∃ i, secrets z m s i = some (z (s, n)) := ⟨n, if_pos hn⟩
  have f : Nat.find e = n := (Nat.find_eq_iff e).2 ⟨if_pos hn, fun i hi hs => h i hi (by
    rw [secrets, if_pos (hi.trans hn)] at hs; exact Option.some.inj hs)⟩
  show gb (s, if h : _ then _ else _) = _
  rw [dif_pos e, f]
structure Rel (B B' : Box Sd Y) : Prop where
  next : B'.next = B.next
  gone : ∀ n, B.made n = none → B'.made n = none
  made : ∀ n s sd v, B.made n = some ⟨s, sd, v⟩ → (∃ sd', B'.made n = some ⟨s, sd', v⟩) ∧ sd = z (s, n) ∧
    v = seen m z gb (s, sd) ∧ First z s n ∧ n < B.next
  cells : ∀ p v, B'.cells p = some v → v = seen m z gb p
  apart : B.shown.Nodup
  shown : ∀ p ∈ B.shown, ∃ n < B.next, B.made n = none ∧ First z p.1 n ∧ p.2 = z (p.1, n)
def good (b : Bool) (s : Box Sd Y × Prop) : ℝ≥0∞ := ind ((b = true ∨ ¬ s.1.shown.Nodup) ∧ ¬ s.2)
omit [Fintype Sd] [Nonempty Sd] in
theorem dead (g) (D : Player Sd Y Bool) : ∀ (B : Box Sd Y) (bad : Prop), bad → fval g (mid m) good D (B, bad) = 0 := by
  induction D with
  | ret b => intro B bad h; simp [fval_ret, good, ind, h]
  | draw p k ih => intro B bad h; simp [fval_draw, ih _ B bad h]
  | ask c k ih =>
    intro B bad h
    rw [fval_ask]
    rcases c with (⟨s, n⟩ | n) | p | p
    · simp only [mid]
      split_ifs
      · simp only [fix_bind, fixed_scan, fix_call, fix_pure, PMF.pure_bind, mean_pure]; exact ih _ _ _ (.inl h)
      · simp only [fix_pure, mean_pure]; exact ih _ _ _ h
    · simp only [mid]
      cases B.made n <;> simp only [Option.elim, fix_pure, mean_pure] <;> exact ih _ _ _ h
    · simp only [mid, fix_map, fix_call, PMF.pure_map, mean_pure]; exact ih _ _ _ h
    · simp only [mid, fix_map, fix_call, PMF.pure_map, mean_pure]; exact ih _ _ _ h
variable {m z gb}
omit [Fintype Sd] [Nonempty Sd] in
theorem Rel.close {B B' : Box Sd Y} (r : Rel m z gb B B') {s : St} {n : ℕ} (h : B.next ≤ n) (f : First z s n) (sd' : Sd) :
    Rel m z gb { B with next := n + 1, made := update B.made n (some ⟨s, z (s, n), seen m z gb (s, z (s, n))⟩) }
      { B' with next := n + 1, made := update B'.made n (some ⟨s, sd', seen m z gb (s, z (s, n))⟩) } := by
  refine ⟨rfl, fun i hi => ?_, fun i s' sd v hi => ?_, r.cells, r.apart, fun p hp => ?_⟩
  · by_cases e : i = n
    · subst e; simp at hi
    · simp only [update_of_ne e] at hi ⊢; exact r.gone i hi
  · by_cases e : i = n
    · subst e
      simp only [update_self, Option.some.injEq] at hi ⊢
      cases hi
      exact ⟨⟨sd', rfl⟩, rfl, rfl, f, Nat.lt_succ_self _⟩
    · simp only [update_of_ne e] at hi ⊢
      obtain ⟨a, b, c, d, l⟩ := r.made i s' sd v hi
      exact ⟨a, b, c, d, by omega⟩
  · obtain ⟨i, l, a, b⟩ := r.shown p hp
    exact ⟨i, by simp only; omega, by simp only; rw [update_of_ne (by omega), a], b⟩
omit [Fintype Sd] [Nonempty Sd] in
theorem Rel.reveal {B B' : Box Sd Y} (r : Rel m z gb B B') {s : St} {n : ℕ} {v : Y s}
    (h : B.made n = some ⟨s, z (s, n), v⟩) :
    Rel m z gb { B with made := update B.made n none, shown := (s, z (s, n)) :: B.shown } { B' with
      made := update B'.made n none, shown := (s, z (s, n)) :: B'.shown
      cells := update B'.cells (s, z (s, n)) (some v) } := by
  obtain ⟨-, -, hv, f, l⟩ := r.made n s _ v h
  refine ⟨r.next, fun i hi => ?_, fun i s' sd v hi => ?_, fun p w hp => ?_, List.nodup_cons.2 ⟨fun hp => ?_, r.apart⟩,
    fun p hp => ?_⟩
  · by_cases e : i = n
    · subst e; simp
    · simp only [update_of_ne e] at hi ⊢; exact r.gone i hi
  · by_cases e : i = n
    · subst e; simp at hi
    · simp only [update_of_ne e] at hi ⊢; exact r.made i s' sd v hi
  · by_cases e : p = (s, z (s, n))
    · subst e; simp only [update_self, Option.some.injEq] at hp; rw [← hp, hv]
    · simp only [update_of_ne e] at hp; exact r.cells p w hp
  · obtain ⟨i, -, a, b, c⟩ := r.shown _ hp
    rcases lt_trichotomy i n with e | e | e
    · exact f i e c.symm
    · subst e; rw [a] at h; cases h
    · exact b n e c
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨n, l, update_self .., f, rfl⟩
    · obtain ⟨i, l, a, b⟩ := r.shown p hp
      refine ⟨i, l, ?_, b⟩
      by_cases e : i = n
      · subst e; simp
      · simp only [update_of_ne e]; exact a
omit [Fintype Sd] [Nonempty Sd] in
theorem fixed_read {B B' : Box Sd Y} (r : Rel m z gb B B') (p : St × Sd) :
    fixed (both z gb) (read m true B' p) = .pure (seen m z gb p) := by
  unfold read
  cases e : B'.cells p with
  | some v => rw [r.cells p v e]; rfl
  | none => exact fixed_fetch _ m p
/-- The host's answers in world true. -/
def answers (m : ℕ) : (c : Hide.Call (Msg St) (St × Sd)) → Box Sd Y →
    Prog _ (Bot Sd Y) (c.Reply (Msg.Reply Sd Y) (Ans Sd Y) × Box Sd Y)
  | .send x, B => send m x B
  | .ask p, B | .look p, B => (·, B) <$> read m true B p
theorem follows (D : Player Sd Y Bool) : ∀ (B B' : Box Sd Y) (bad : Prop), ¬ bad → Rel m z gb B B' →
    fval (both z (seen m z gb)) (mid m) good D (B, bad) ≤
      fval (both z gb) (answers m) (fun b _ => ind (b = true)) D B' := by
  induction D with
  | ret b => intro B B' bad h r; simp [fval_ret, good, r.apart, h]
  | draw p k ih => intro B B' bad h r; rw [fval_draw, fval_draw]; exact mean_mono _ fun b _ => ih b B B' bad h r
  | ask c k ih =>
    intro B B' bad h r
    rw [fval_ask, fval_ask]
    rcases c with (⟨s, n⟩ | n) | p | p
    · show _ ≤ mean (fixed _ (send m (.close s n) B')) _
      simp only [mid, send, r.next]
      split_ifs with t
      · simp only [fix_bind, fixed_scan, fix_call, fix_pure, fix_sample, PMF.pure_bind, mean_pure, mean_bind]
        by_cases f : First z s n
        · refine (mean_const (unif Sd) _).symm.trans_le (mean_mono _ fun sd' _ => ?_)
          have := ih (some (seen m z gb (s, z (s, n)))) _ _ (bad ∨ ∃ i, secrets z n s i = some (z (s, n))) (by
            rintro (e | ⟨i, e⟩)
            · exact h e
            · unfold secrets at e
              split_ifs at e with l
              exact f i l (Option.some.inj e)) (r.close t.1 f sd')
          rw [seen_first m z gb t.2 f] at this
          show fval _ _ _ (k (some (seen m z gb (s, z (s, n))))) ({ B with
            next := n + 1, made := update B.made n (some ⟨s, z (s, n), seen m z gb (s, z (s, n))⟩) }, _) ≤ _
          rw [seen_first m z gb t.2 f]
          exact this
        · refine (dead m _ _ _ _ (.inr ?_)).trans_le zero_le
          simp only [First, not_forall, not_not] at f
          obtain ⟨i, l, e⟩ := f
          exact ⟨i, (if_pos l).trans (congrArg some e)⟩
      · simp only [fix_pure, mean_pure]; exact ih _ _ _ _ h r
    · show _ ≤ mean (fixed _ (send m (.reveal n) B')) _
      simp only [mid, send]
      cases e : B.made n with
      | none => simp only [r.gone n e, Option.elim, fix_pure, mean_pure]; exact ih _ _ _ _ h r
      | some a =>
        obtain ⟨s, sd, v⟩ := a
        obtain ⟨⟨sd', e'⟩, rfl, -⟩ := r.made n s sd v e
        simp only [e', Option.elim, fix_pure, fix_bind, fix_call, PMF.pure_bind, mean_pure]
        exact ih _ _ _ _ h (r.reveal e)
    · show _ ≤ mean (fixed _ ((·, B') <$> read m true B' p)) _
      simp only [mid, fix_map, fix_call, fixed_read r, PMF.pure_map, mean_pure]; exact ih _ _ _ _ h r
    · show _ ≤ mean (fixed _ ((·, B') <$> read m true B' p)) _
      simp only [mid, fix_map, fix_call, fixed_read r, PMF.pure_map, mean_pure]; exact ih _ _ _ _ h r
end
theorem mean_ind_bool (p : PMF Bool) : mean p (fun b => ind (b = true)) = p true := by
  simp [mean, ind, tsum_fintype]
theorem composed : Composed := by
  intro St Sd Y _ _ _ ν m D
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← mean_ind_true, ← mean_ind_bool]
  have e1 : midLaw (Sd := Sd) ν = laws (V' := Ans Sd Y) (fun _ => unif Sd) fun p => ν p.1 := by funext c; cases c <;> rfl
  have e2 : (host ν m (Sd := Sd)).ν = laws (V' := Val Sd Y) (fun _ => unif Sd) fun q => ν q.1 := by funext c; cases c <;> rfl
  rw [e1, e2]
  refine lazy_le_composed (VA := Ans Sd Y) (VB := Val Sd Y) _ _ _ (fun z p => spot (secrets z m p.1) p) (fun _ _ v => v)
    (fun z => spot_injective _) (fun _ _ => PMF.map_id _) _ _ _ _ fun z gb => ?_
  have := follows (m := m) (z := z) (gb := gb) D Box.empty Box.empty False not_false
    ⟨rfl, fun _ _ => rfl, fun _ _ _ _ h => by simp [Box.empty] at h, fun _ _ h => by simp [Box.empty] at h,
      List.nodup_nil, fun _ h => by simp [Box.empty] at h⟩
  rw [fix_map, mean_map]
  refine this.trans (le_of_eq ?_)
  have e3 : (host ν m (Sd := Sd)).answer true = answers m := by funext c; rcases c with _ | _ | _ <;> rfl
  rw [e3]
  show _ = mean (fixed _ (D.serve (answers m) Box.empty >>= fun r => pure r.1)) _
  simp only [fix_bind, fix_pure, mean_bind, mean_pure, fval]
end ShortLived.Shown
