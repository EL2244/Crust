import Graupel.Adaptive.Whole.Proof.SignKeys
open Common.Hop
/-! # Graupel under adaptive corruption: strings drawn at the seal are hidden names -/
noncomputable section
namespace Graupel.Falls.Signer
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign
open Graupel.Lock (Stage with_map with_call with_bind with_sample with_pure)
open Common.Hop.Key (avg_bind' avg_mono avg_redraw earlyCall)
open scoped ENNReal
set_option maxRecDepth 8000

section
variable {Q α β σ τ W : Type} {R : Q → Type}
theorem mean_swap (p : PMF α) (p' : PMF β) (F : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' fun b => F a b) = avg p' fun b => avg p fun a => F a b := Hop.Key.avg_comm ..
theorem lazy_add {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool} {d : ℝ≥0∞}
    (h : ∀ g, fixed g p true ≤ fixed g p' true + d) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true + d := by
  simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 d fun g => (h g).trans (by rw [one_mul]; gcongr; exact le_self_add)
theorem avg_push (p : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : avg (p.map f) φ = avg p fun a => φ (f a) := Hop.Key.avg_map ..
/-- A host with its secrets in the state, against a host that reads them from a table drawn from w and fitted to the state. -/
theorem val_le_mean (w : PMF W) {h : (x : Q) → σ → PMF (R x × σ)} {h' : W → (x : Q) → τ → PMF (R x × τ)}
    {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (π : σ → τ) (fit : σ → W → W) (last : ∀ a s, fin a s ≤ fin' a (π s))
    (step : ∀ x s (F : R x × σ → ℝ≥0∞) (F' : W → R x × τ → ℝ≥0∞), (∀ r s', F (r, s') ≤ avg w fun K => F' (fit s' K) (r, π s')) →
      avg (h x s) F ≤ avg w fun K => avg (h' (fit s K) x (π s)) (F' (fit s K))) (p : Prog Q R α) :
    ∀ s, val h fin p s ≤ avg w fun K => val (h' (fit s K)) fin' p (π s) := by
  induction p with
  | ret a => intro s; simp only [val_ret, avg_const]; exact last a s
  | draw q k ih => intro s; simp only [val_draw]; rw [mean_swap]; exact avg_mono _ fun b => ih b s
  | ask x k ih =>
    intro s; simp only [val_ask]
    exact step x s _ (fun K r => val (h' K) fin' (k r.1) r.2) fun r s' => ih r s'
theorem with_each {h : (x : Q) → σ → PMF (R x × σ)} {t : σ} {n : ℕ} {f : Fin n → Prog Q R β} {v : Fin n → β}
    (e : ∀ j, lawWith h (f j) t = .pure (v j, t)) : lawWith h (each n f) t = .pure (v, t) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, t)) (Subsingleton.elim ..)
  | succ n ih =>
    refine (with_bind ..).trans ?_
    rw [e, PMF.pure_bind]
    refine (with_bind ..).trans ?_
    rw [ih fun j => e j.succ, PMF.pure_bind]
    exact congrArg (fun v => PMF.pure (v, t)) (Fin.cons_self_tail v)
/-- The function K with the values v on the row a. -/
def rowed {A B Y : Type} (a : A) (v : B → Y) (K : A × B → Y) (h : A × B) : Y := if h.1 = a then v h.2 else K h
/-- The values of a uniform function on one row may be drawn again. -/
theorem avg_row {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y] [Nonempty Y] [Fintype (A × B → Y)] [Fintype (B → Y)] (a : A)
    (F : (A × B → Y) → ℝ≥0∞) : avg (unif (A × B → Y)) F =
      avg (unif (B → Y)) fun v => avg (unif (A × B → Y)) fun K => F (rowed a v K) := by
  have e (φ : (A × B → Y) → ℝ≥0∞) : avg (unif (A × B → Y)) φ = avg (unif (A → B → Y)) fun f => φ (uncurry f) :=
    (mean_unif_congr (Equiv.curry A B Y).symm φ).symm
  simp only [e]
  refine (avg_redraw a _).trans (congrArg _ (funext fun v => congrArg _ (funext fun f => congrArg F (funext fun h => ?_))))
  by_cases i : h.1 = a
  · rw [rowed, if_pos i, uncurry, i, update_self]
  · rw [rowed, if_neg i, uncurry, update_of_ne i]; rfl
end

variable {C : Caps} {E : Engine}
theorem encoded_congr (S H : Finset Party) {sd sd' : Party → Key} (h : ∀ j ∈ H, sd j = sd' j) :
    encoded C S H sd = encoded C S H sd' := funext fun π => by
  rw [encoded, encoded, sum_congr rfl fun j m => by rw [h j m]]
/-- The state with no string. -/
def Strings.bare (s : Strings) : Strings := { s with sealed := fun τ => (s.sealed τ).map fun p => (p.1, 0) }
/-- The names, with the strings of the state where it has them. -/
def Strings.fit (s : Strings) (K : Handle → Key) (h : Handle) : Key := ((s.sealed h.1).map (·.2 h.2)).getD (K h)
variable (G : (z : Inner) → z.Ans) (U : Handle × Handle → Fine)
/-- The mask at a point. -/
def maskAt (τ : Name) (j : Party) (n : Key) : Fine := G (.inl (.hide τ j n))
theorem early_all (K : Handle → Key) (τ : Name) (l : List Party) : ∀ sd, ∃ v, (∀ j, v j = if j ∈ l then K (τ, j) else sd j) ∧
    beneath (joined G K U) (earlyCall Eq) (showAll τ l sd) () = .pure (v, ()) := by
  induction l with
  | nil => exact fun sd => ⟨sd, fun _ => rfl, rfl⟩
  | cons i l ih =>
    intro sd
    obtain ⟨v, a, b⟩ := ih (update sd i (K (τ, i)))
    refine ⟨v, fun j => ?_, (PMF.pure_bind ..).trans b⟩
    rw [a]
    by_cases e : j = i
    · subst e; simp
    · simp [e]
theorem early_round (stage x) (s : Strings) (F : x.Reply C × Strings → ℝ≥0∞) (F' : (Handle → Key) → x.Reply C × Strings → ℝ≥0∞)
    (h : ∀ r s', F (r, s') ≤ avg (unif (Handle → Key)) fun K => F' (s'.fit K) (r, s'.bare)) :
    avg (fixed G ((bare C E).serve stage x s)) F ≤ avg (unif (Handle → Key)) fun K =>
      avg (beneath (joined G (s.fit K) U) (earlyCall Eq) (keyed C E stage x s.bare) ()) fun r => F' (s.fit K) r.1 := by
  have stay (r) : F (r, s) ≤ avg (unif (Handle → Key)) fun K =>
      avg (PMF.pure ((r, s.bare), ())) fun r => F' (s.fit K) r.1 := by simpa only [avg_pure] using h r s
  rcases x with ⟨τ, H⟩ | ⟨τ, j⟩ | ⟨τ, l', S, H⟩
  · by_cases y : Seals stage s τ H
    swap
    · rw [serve_unsealed _ y, keyed_unsealed E (s := s.bare) fun n => y ⟨n.1, Option.map_eq_none_iff.1 n.2.1, n.2.2⟩]
      exact (avg_pure ..).trans_le (stay none)
    obtain ⟨⟨c, a, z, g⟩, e, ne⟩ := y
    have e' : s.bare.sealed τ = none := congrArg (Option.map _) e
    simp only [Last.serve, keyed, e, e', g, if_pos ne]
    have masks (K : Handle → Key) : beneath (joined G K U) (earlyCall Eq) (each 128 fun j => if j ∈ H then masking (τ, j) else pure 0) () =
        .pure (fun j => if j ∈ H then maskAt G τ j (K (τ, j)) else 0, ()) :=
      with_each fun j => by split; exacts [with_call .., rfl]
    have mine (sd : Party → Key) : fixed G (each 128 fun j => if j ∈ H then (bare C E).hide τ j (sd j) else pure 0) =
        .pure fun j => if j ∈ H then maskAt G τ j (sd j) else 0 := by
      rw [Labels.fixed_each, ← Lock.each_pmf_pure]
      exact congrArg _ (funext fun j => by split <;> rfl)
    simp only [with_map, masks, PMF.pure_map, avg_pure, fixed_bind, Labels.fixed_sample, mine, PMF.pure_bind, fixed_pure, avg_bind']
    rw [avg_row τ]
    refine avg_mono _ fun sd => (h ..).trans_eq (congrArg _ (funext fun K => ?_))
    have fits : Strings.fit { s with sealed := update s.sealed τ (some (H, sd)) } K =
        s.fit (rowed τ sd K) := funext fun h => by
      by_cases i : h.1 = τ
      · simp only [Strings.fit, rowed, i, update_self, e, if_true, Option.map, Option.getD]
      · simp only [Strings.fit, rowed, update_of_ne i, if_neg i]
    have bare : Strings.bare { s with sealed := update s.sealed τ (some (H, sd)) } =
        { s.bare with sealed := update s.bare.sealed τ (some (H, 0)) } :=
      congrArg (fun f => ({ s with sealed := f } : Strings)) (funext fun υ => by
        by_cases i : υ = τ
        · subst i; simp only [update_self]; rfl
        · simp only [update_of_ne i]; rfl)
    rw [fits, bare]
    have here (j) : s.fit (rowed τ sd K) (τ, j) = sd j := by simp only [Strings.fit, rowed, e, if_true]; rfl
    simp only [here]
  · rcases e : s.sealed τ with _ | ⟨H, sd⟩
    · have e' : s.bare.sealed τ = none := congrArg (Option.map _) e
      simp only [Last.serve, keyed, e, e']
      exact (avg_pure ..).trans_le (stay none)
    have e' : s.bare.sealed τ = some (H, 0) := congrArg (Option.map _) e
    simp only [Last.serve, keyed, e, e']
    by_cases g : j ∈ H ∧ ∃ k ∈ H.erase j, k ∉ s.shown τ
    · rw [if_pos g, if_pos (show j ∈ H ∧ ∃ k ∈ H.erase j, k ∉ s.bare.shown τ from g)]
      refine (avg_pure ..).trans_le ((h ..).trans_eq (congrArg _ (funext fun K => ?_)))
      have one : beneath (joined G (s.fit K) U) (earlyCall Eq) (showing (τ, j)) () = .pure (sd j, ()) :=
        (with_call ..).trans (congrArg (fun n => PMF.pure (n, ())) (by simp only [joined, Strings.fit, e]; rfl))
      rw [beneath, with_map, show lawWith _ _ _ = _ from one, PMF.pure_map, avg_pure]; rfl
    · rw [if_neg g, if_neg (show ¬ (j ∈ H ∧ ∃ k ∈ H.erase j, k ∉ s.bare.shown τ) from g)]
      exact (avg_pure ..).trans_le (stay none)
  · by_cases y : Locks stage s τ H
    swap
    · rw [serve_unlocked _ y, keyed_unlocked E (s := s.bare) fun ⟨r, p, e, n⟩ => y (by
        obtain ⟨p', e', rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨r, p', e', n⟩)]
      exact (avg_pure ..).trans_le (stay none)
    obtain ⟨⟨c, a, z, g⟩, ⟨H₀, sd⟩, e, ok⟩ := y
    have e' : s.bare.sealed τ = some (H₀, 0) := congrArg (Option.map _) e
    simp only [Last.serve, keyed, e, e', g]
    rw [if_pos ok, if_pos (show ¬ s.bare.locked τ ∧ H ⊆ H₀ from ok), fixed_map, avg_push]
    have law (K : Handle → Key) : beneath (joined G (s.fit K) U) (earlyCall Eq) (if Opens (c, a, z) l' then
        showAll τ H.sort 0 >>= fun sd => (fun Y : Centres C => (Y + encoded C S H sd : Centres C)) <$> sample (noise C E l')
        else sample (unif (Centres C))) () =
        (fixed G ((bare C E).centres τ (c, a, z) l')).map fun Y => (Y + encoded C S H sd, ()) := by
      refine Eq.trans ?_ (congrArg _ (Labels.fixed_sample ..).symm)
      split
      · obtain ⟨v, a, b⟩ := early_all G U (s.fit K) τ H.sort 0
        rw [beneath, with_bind, show lawWith _ _ _ = _ from b, PMF.pure_bind, with_map, with_sample, PMF.map_comp,
          encoded_congr S H (sd := v) (sd' := sd) fun j m => by rw [a, if_pos ((mem_sort _).2 m), Strings.fit, e]; rfl]
        rfl
      · rw [beneath, with_sample, ← unif_map_equiv (Equiv.addRight (encoded C S H sd)), PMF.map_comp, unif_map_equiv]; rfl
    simp only [with_map, law, avg_push]
    rw [mean_swap]
    exact avg_mono _ fun Y => h _ (s.lock τ (Opens (c, a, z) l'))
theorem early_plain (s : State Holder E.Block Cover) (y : Sign.Call Inner (Fin 8)) (p : Plain y)
    (F : Sign.InReply y × _ → ℝ≥0∞) (F' : _ → Sign.InReply y × _ → ℝ≥0∞)
    (h : ∀ r (s' : State Holder E.Block Cover), F (r, s') ≤ avg (unif (Handle → Key)) fun K =>
      F' (s'.2.2.fit K) (r, (s'.1, s'.2.1, s'.2.2.bare), ())) :
    avg (fixed G (noting C (quiet C E) (·.pk) y s)) F ≤ avg (unif (Handle → Key)) fun K =>
      avg ((beneath (joined G (s.2.2.fit K) U) (earlyCall Eq) ((noting C (quiet C E) (·.pk) y (s.1, s.2.1, s.2.2.bare)).via side)
        ()).map fun r => (r.1.1, r.1.2, r.2)) (F' (s.2.2.fit K)) := by
  simp only [beneath_plain _ _ _ _ p]
  simp only [noting, fixed_map, avg_push]
  rw [mean_swap]
  exact avg_mono _ fun r => h _ (s.1, r.2, s.2.2.note s.2.1.1 r.2.1 y)
theorem set_noting (y : Sign.Call Inner (Fin 8)) (p : Plain y) (s) :
    noting C (code C E .set) (·.pk) y s = noting C (quiet C E) (·.pk) y s := by
  rcases y with _ | _ | _ | _
  · rw [noting, noting, set_ora]
  · rw [noting, noting, set_more]
  · rw [noting, noting, set_moment]
  · exact p.elim
theorem early_step (x) (s : State Holder E.Block Cover) (F : InReply C x × _ → ℝ≥0∞) (F' : _ → InReply C x × _ → ℝ≥0∞)
    (h : ∀ r (s' : State Holder E.Block Cover), F (r, s') ≤ avg (unif (Handle → Key)) fun K =>
      F' (s'.2.2.fit K) (r, (s'.1, s'.2.1, s'.2.2.bare), ())) :
    avg (fixed G (hosting C (code C E .set) (closer C E true) (·.pk) x s)) F ≤ avg (unif (Handle → Key)) fun K =>
      avg ((beneath (joined G (s.2.2.fit K) U) (earlyCall Eq) (naming C E x (s.1, s.2.1, s.2.2.bare)) ()).map
        fun r => (r.1.1, r.1.2, r.2)) (F' (s.2.2.fit K)) := by
  rcases x with ((y | ⟨τ, j, sd⟩) | c) | x | x | x
  · rw [hosting_ora, set_noting _ (by trivial)]; exact early_plain G U s (.ora (.inl (.h y))) trivial F F' h
  · refine (avg_pure (G (.inl (.hide τ j sd)), s) F).trans_le ((h ..).trans_eq (congrArg _ (funext fun K => ?_)))
    rw [naming, beneath, with_map, with_call, avg_push, avg_push]
    exact (avg_pure (G (.inl (.hide τ j sd)), ()) fun a => F' (s.2.2.fit K) (a.1, (s.1, s.2.1, s.2.2.bare), a.2)).symm
  · rw [hosting_ora, set_noting _ (by trivial)]; exact early_plain G U s (.ora (.inr c)) trivial F F' h
  · rw [hosting_more, set_noting _ (by trivial)]; exact early_plain G U s (.more x) trivial F F' h
  · rw [hosting_moment, set_noting _ (by trivial)]; exact early_plain G U s (.use (.moment x)) trivial F F' h
  · rw [hosting_round, fixed_map, avg_push]
    simp only [naming, with_map, avg_push]
    exact early_round G U s.2.1.1.stage x s.2.2 _ (fun K r => F' K (r.1, (s.1, s.2.1, r.2), ())) fun r s' => h r (s.1, s.2.1, s')
omit G U
variable (C E) (rel : Bool)
theorem early_le (B) : (tried C E rel .set true).chance B ≤
    (Keyed.early (N := Key) Eq fun _ : Handle => unif Fine).chance ((toKeys C E rel).run B) := by
  have e : Keyed.early (N := Key) Eq (fun _ : Handle => unif Fine) =
      Hop.box (Keyed.Cell.law fun _ => unif Fine) () (earlyCall Eq) fun _ => True := by unfold Keyed.early; congr 1
  rw [e, box_chance, tried, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_add _ fun G => le_add_right ?_).trans_eq (add_zero _))
  rw [fixed_drawn, Lock.fixed_play, fixed_map, Labels.fixed_sample, avg_push]
  simp only [fixed_box]
  refine (avg_const (unif (Handle × Handle → Fine)) _).symm.trans_le (avg_mono _ fun U => ?_)
  rw [mean_swap]
  refine avg_mono _ fun k => val_le_mean (unif (Handle → Key))
    (h' := fun K x s => (beneath (joined G K U) (earlyCall Eq) (naming C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (fin' := fun o s => fixed G (forges (quiet C E s.1.1) s.1.1.pk rel o s.1.2) true)
    (fun s : State Holder E.Block Cover => ((s.1, s.2.1, s.2.2.bare), ())) (fun s => s.2.2.fit) (fun o s => ?_)
    (early_step G U) _ (k, (.start, fun _ => none), .start)
  simp only [decide_true, Bool.and_true, id_map', forges_eq, set_forges]
  exact le_rfl
end Graupel.Falls.Signer
