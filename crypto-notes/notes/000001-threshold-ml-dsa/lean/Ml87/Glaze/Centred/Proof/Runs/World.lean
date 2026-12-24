import Ml87.Glaze.Centred.Proof.Runs.Tools
import Ml87.Glaze.Centred.Statement.Runs
-- A copy of `Glaze.Centred.Proof.Runs.World` at the constants of ML-DSA-87.
/-! # Honest key generation: the hosts, and one step of all parties -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {own binds : Prop} {u α γ : Type} {L : PMF γ}

abbrev Host (Γ : Setting) (π : Primitives) (u : Type) := (z : Hash₅ Γ π) → u → PMF (Hashes₅ Γ π z × u)
abbrev Whole (Γ : Setting) (π : Primitives) := Tab (Hashes₅ Γ π)
abbrev Fn (Γ : Setting) (π : Primitives) := (z : Hash₅ Γ π) → Hashes₅ Γ π z
abbrev OnHash (Γ : Setting) (π : Primitives) := Prog (Hash₅ Γ π) (Hashes₅ Γ π)
abbrev Linked (Γ : Setting) (π : Primitives) := Prog (Hash₅ Γ π ⊕ Ask₅ Γ π) (Two (Hashes₅ Γ π) Ask₅.Ans)
abbrev Input (Γ : Setting) (π : Primitives) := Command (types₅ Γ) ⊕ In₅ π Γ
abbrev Secret (π : Primitives) := π.sig.SK × π.kem.DK
/-- How the calls of party `i` reach the oracles and the register. -/
def reach (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) : (x : Hash₅ Γ π ⊕ Ask₅ Γ π) → Register Γ π → OnHash Γ π (Two (Hashes₅ Γ π) Ask₅.Ans x × Register Γ π)
  | .inl x, z => (·, z) <$> call x
  | .inr x, z => register bad (some i) x z
def route (i : Party Γ.ρ) (k : Secret π) : (y : (Hash₅ Γ π ⊕ Ask₅ Γ π) ⊕ Crypt Γ π) → Linked Γ π (Two (Two (Hashes₅ Γ π) Ask₅.Ans) Crypt.Ans y)
  | .inl (.inl z) => onOracles (call z) | .inl (.inr y) => call (R := Two (Hashes₅ Γ π) Ask₅.Ans) (.inr y) | .inr y => onOracles (byKeys i k y)
abbrev lo (H : Host Γ π u) (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) := Common.under H (reach bad i)
/-- A party with its secret keys. -/
structure Seat (Γ : Setting) (π : Primitives) where (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) (k : Secret π)
/-- How the calls in the code of a party are answered, and how its operations are. -/
def code (H : Host Γ π u) (c : Seat Γ π) (y : (Hash₅ Γ π ⊕ Ask₅ Γ π) ⊕ Crypt Γ π) (w : Register Γ π × u) :
    PMF (Two (Two (Hashes₅ Γ π) Ask₅.Ans) Crypt.Ans y × Register Γ π × u) := lawWith (lo H c.bad c.i) (route c.i c.k y) w
abbrev low (D : Draws Γ.Δ Γ.R) (test : ℕ → Pair → Prop) (H : Host Γ π u) (c : Seat Γ π) := Common.under (code H c) (operate₅ (D := D) c.i test 0)
theorem link_eq (bad i) : (scheme₅ π D test own binds).link bad i = reach bad i := by funext x _; cases x <;> rfl
abbrev State₅ (π : Primitives) (D : Draws Γ.Δ Γ.R) := Secret π × (ℕ → Option (Run π Γ.ρ) × Secrets Γ.ρ) × Folder × Stored D
/-- The reply and the state after a step. -/
def after (s : State₅ π D) (r : (Said₅ π Γ × Option (Run π Γ.ρ) × Folder) × Secrets Γ.ρ × Stored D) : (Said₅ π Γ × List (Note (types₅ Γ))) × State₅ π D :=
  ((r.1.1, match r.1.1 with | .loaded k => [.key k] | _ => []), s.1, update s.2.1 0 (r.1.2.1, r.2.1), r.1.2.2, r.2.2)
theorem step_eq (i x) (s : State₅ π D) : (scheme₅ π D test own binds).step i 0 x () s = after s <$>
    ((control₅ i own binds x (s.2.1 0).1 s.2.2.1).serve (operate₅ i test 0) ((s.2.1 0).2, s.2.2.2)).via (route i s.1) :=
  congrArg (fun f => after s <$> ((control₅ i own binds x (s.2.1 0).1 s.2.2.1).serve (operate₅ i test 0) ((s.2.1 0).2, s.2.2.2)).via f)
    (funext fun y => by rcases y with (y | y) | y <;> rfl)
variable {H : Host Γ π u} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ}
theorem via_turn {x} {s : State₅ π D} {w : Register Γ π × u} {P}
    (a : Via (low D test H ⟨bad, i, s.1⟩) (control₅ i own binds x (s.2.1 0).1 s.2.2.1) (((s.2.1 0).2, s.2.2.2), w) L
      fun c r v => P c (after s (r, v.1)) v.2) : Via (lo H bad i) ((scheme₅ π D test own binds).step i 0 x () s) w L P := by
  rw [step_eq]
  refine via_fmap fun φ g e => ?_
  rw [lawWith_via]
  exact via_served (g := code H ⟨bad, i, s.1⟩) (P := fun c r t => P c (after s r) t) a φ g e

/-! ## The game -/
abbrev Conf (π : Primitives) (D : Draws Γ.Δ Γ.R) (test : ℕ → Pair → Prop) (own binds : Prop) := Config (scheme₅ π D test own binds)
/-- How the moves of a network are answered. -/
abbrev net (H : Host Γ π u) (M : Model (scheme₅ π D test own binds)) := Common.under H M.answer
variable {M : Model (scheme₅ π D test own binds)} {z : Conf π D test own binds × u}
theorem mean_obey (p : Linked Γ π α) (c : z.1.log.Corrupt i) (φ) : mean (lawWith (net H M) (Rounds.obey (S := scheme₅ π D test own binds) i p) z) φ =
    mean (lawWith (lo H z.1.log.Corrupt i) p (z.1.shared, z.2)) fun r => φ (some r.1, { z.1 with shared := r.2.1 }, r.2.2) := by
  induction p generalizing z with
  | ret a => simp only [Rounds.obey, lawWith, mean_pure, mean_lawWith_pure]
  | draw l k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b c)).trans (mean_bind ..).symm)
  | ask x k ih =>
    rcases x with x | x
    · simp only [Rounds.obey, lawWith, mean_bind, Common.under, Model.answer, reach, mean_map, mean_lawWith_map]
      exact congrArg _ (funext fun r => ih r.1 (z := (z.1, r.2)) c)
    · rw [Rounds.obey]
      simp only [lawWith, mean_bind, Common.under, Model.answer, reach, mean_map]
      rw [if_pos (by simpa using c), mean_lawWith_map]
      exact congrArg _ (funext fun r => ih r.1.1 (z := ({ z.1 with shared := r.1.2 }, r.2)) c)
theorem via_obey {p : Linked Γ π α} {P} (c : z.1.log.Corrupt i) (a : Via (lo H z.1.log.Corrupt i) p (z.1.shared, z.2) L P) :
    Via (net H M) (Rounds.obey (S := scheme₅ π D test own binds) i p) z L fun b o y =>
      ∃ a, o = some a ∧ y.1.log = z.1.log ∧ y.1.state = z.1.state ∧ P b a (y.1.shared, y.2) :=
  fun φ g e => (mean_obey p c φ).trans_le (a _ g fun b r h => e b _ ⟨r.1, rfl, rfl, rfl, h⟩)
/-- The model lets party `i` take the input `x` in the run 0. -/
def Lets (M : Model (scheme₅ π D test own binds)) (x : Input Γ π) (i : Party Γ.ρ) (w : Log (scheme₅ π D test own binds)) : Prop :=
  M.allows w i 0 x ∧ (x.isLeft → ∀ t, ¬ w.Started i 0 t)
theorem via_step {x P} (c : ¬ z.1.log.Corrupt i) (l : Lets M x i z.1.log)
    (a : Via (lo H z.1.log.Corrupt i) ((scheme₅ π D test own binds).step i 0 x () (z.1.state i)) (z.1.shared, z.2) L P) :
    Via (net H M) (call (.step i 0 x)) z L fun b o y => ∃ a, o = some a.1 ∧ y.1.log = z.1.log.add (.step i 0 x a.1.1 a.1.2) ∧
      (∀ j, y.1.state j = update z.1.state i a.2 j) ∧ P b a (y.1.shared, y.2) := fun φ g h => by
  rw [lawWith_call, net, Common.under, mean_map, Model.answer, if_pos ⟨c, l⟩, mean_lawWith_sample_seq, mean_pure', mean_lawWith_seq,
    mean_lawWith_serve, link_eq]
  exact a _ g fun b r p => (mean_pure ..).trans_le (h b _ ⟨r.1, rfl, rfl, fun j => by simp [update_apply], p⟩)
/-- The network holds the states of the corrupt parties. -/
def Tied (st : Held₅ π D test own binds) (g : Conf π D test own binds) : Prop := ∀ i, st i = none ↔ ¬ g.log.Corrupt i
abbrev full (st : Held₅ π D test own binds) (g : Conf π D test own binds) (i : Party Γ.ρ) : State₅ π D := (st i).getD (g.state i)
abbrev Turn (π : Primitives) (D : Draws Γ.Δ Γ.R) (test : ℕ → Pair → Prop) (own binds : Prop) := (Party Γ.ρ → Said₅ π Γ) × Held₅ π D test own binds
/-- The step of party `i` inside `everyone`. -/
def one (x : Party Γ.ρ → Input Γ π) (a : Turn π D test own binds) (i : Party Γ.ρ) : Net π D test own binds (Turn π D test own binds) := (a.2 i).elim
  ((fun r => (update a.1 i (r.elim .quiet (·.1)), a.2)) <$> call (Q := Move (scheme₅ π D test own binds)) (.step i 0 (x i))) fun s =>
  (·.elim a fun r => (update a.1 i r.1.1, update a.2 i (some r.2))) <$> Rounds.obey i ((scheme₅ π D test own binds).step i 0 (x i) () s)
theorem everyone_eq (x st) : everyone (π := π) (D := D) (test := test) (own := own) (binds := binds) x st =
    (List.finRange Γ.ρ.N).foldlM (one x) (fun _ => .quiet, st) := rfl
/-- What one step of all parties on the inputs `x` keeps. -/
structure Stepped (x : Party Γ.ρ → Input Γ π) (z : Conf π D test own binds) (st : Held₅ π D test own binds) (y : Conf π D test own binds) : Prop where
  tied : Tied st y
  events : ∀ e ∈ y.log.events, e ∈ z.log.events ∨ ∃ i o n, e = .step i 0 (x i) o n
/-- **One step of all parties.** The step of `i` draws from `L` and gives `P i`, and all steps keep to `G`. -/
theorem round_via {x st} (G : Register Γ π × u → Register Γ π × u → Prop) (rf : ∀ w, G w w) (tr : ∀ a b c, G a b → G b c → G a c)
    (P : Party Γ.ρ → γ → Said₅ π Γ → State₅ π D → u → Prop) (tied : Tied st z.1) (lets : ∀ i, Lets M (x i) i z.1.log)
    (still : ∀ i j w o n, j ≠ i → Lets M (x i) i w → Lets M (x i) i (w.add (.step j 0 (x j) o n)))
    (keep : ∀ i a y s w w', G w w' → P i a y s w.2 → P i a y s w'.2)
    (step : ∀ i bad w, G (z.1.shared, z.2) w →
      Via (lo H bad i) ((scheme₅ π D test own binds).step i 0 (x i) () (full st z.1 i)) w L fun a r w' => G w w' ∧ P i a r.1.1 r.2 w'.2) :
    Via (net H M) (everyone x st) z (each Γ.ρ.N fun _ => L) fun a r y =>
      Stepped x z.1 r.2 y.1 ∧ G (z.1.shared, z.2) (y.1.shared, y.2) ∧ ∀ i, P i (a i) (r.1 i) (full r.2 y.1 i) y.2 := by
  suffices ∀ (l : List (Party Γ.ρ)) (b : Party Γ.ρ → γ) (a : Turn π D test own binds) (y : Conf π D test own binds × u), l.Nodup → Stepped x z.1 a.2 y.1 →
      G (z.1.shared, z.2) (y.1.shared, y.2) → (∀ i ∉ l, P i (b i) (a.1 i) (full a.2 y.1 i) y.2) → (∀ i ∈ l, Lets M (x i) i y.1.log ∧ full a.2 y.1 i = full st z.1 i) →
      Via (net H M) (l.foldlM (one x) a) y (turns L l b) fun a r y =>
        Stepped x z.1 r.2 y.1 ∧ G (z.1.shared, z.2) (y.1.shared, y.2) ∧ ∀ i, P i (a i) (r.1 i) (full r.2 y.1 i) y.2 by
    intro φ g e
    obtain ⟨b, -⟩ := L.support_nonempty
    refine (this _ (fun _ => b) _ z (List.nodup_finRange _) ⟨tied, fun _ => .inl⟩ (rf _) (fun i n => (n (List.mem_finRange i)).elim)
      (fun i _ => ⟨lets i, rfl⟩) φ g e).trans_eq ?_
    simp [mean_turns L (List.nodup_finRange _)]
  intro l
  induction l with
  | nil => exact fun b a y _ t g p _ φ f e => (mean_pure ..).trans_le ((e b (a, y) ⟨t, g, fun i => p i List.not_mem_nil⟩).trans_eq (mean_pure ..).symm)
  | cons i l ih =>
    rintro b ⟨o, h⟩ y nd ⟨t, v⟩ g p q
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨li, fi⟩ := q i List.mem_cons_self
    have run := step i y.1.log.Corrupt _ g
    rw [← fi] at run
    have next {h' y'} (a : γ) (r : (Said₅ π Γ × List (Note (types₅ Γ))) × State₅ π D) (t' : Tied h' y'.1)
        (f : ∀ j, full h' y'.1 j = update (full h y.1) i r.2 j)
        (v' : ∀ e ∈ y'.1.log.events, e = .step i 0 (x i) r.1.1 r.1.2 ∨ e ∈ y.1.log.events)
        (lt : ∀ j ≠ i, Lets M (x j) j y.1.log → Lets M (x j) j y'.1.log) (d : G (y.1.shared, y.2) (y'.1.shared, y'.2) ∧ P i a r.1.1 r.2 y'.2) :=
      ih (update b i a) (update o i r.1.1, h') y' nd ⟨t', fun e m => (v' e m).elim (fun e => .inr ⟨i, _, _, e⟩) (v e)⟩ (tr _ _ _ g d.1) (fun j n => by
        by_cases e : j = i
        · subst e; simpa [f] using d.2
        · simpa [f, e] using keep j _ _ _ _ _ d.1 (p j (by simp [e, n]))) fun j m => by
        have e : j ≠ i := fun e => ni (e ▸ m)
        obtain ⟨lj, fj⟩ := q j (List.mem_cons_of_mem _ m)
        exact ⟨lt j e lj, by simpa [f, e] using fj⟩
    intro φ f hf
    rw [List.foldlM_cons, mean_lawWith_seq, turns, mean_bind, one]
    rcases e : h i with _ | s
    · simp only [e, Option.elim_none, full, Option.getD_none] at run ⊢
      rw [mean_lawWith_map]
      refine via_step ((t i).1 e) li run _ _ ?_
      rintro a ⟨_, y'⟩ ⟨r, rfl, a', b', d⟩
      dsimp only at a' b' d
      have c' : y'.1.log.Corrupt = y.1.log.Corrupt := by rw [a']; funext j; simp [Log.Corrupt, Log.add]
      refine next a r (fun j => c' ▸ t j) (fun j => ?_) (fun e m => List.mem_cons.1 (by rwa [a'] at m))
        (fun j n => a' ▸ still j i _ _ _ n.symm) d φ f hf
      by_cases n : j = i
      · subst n; simp [full, b', e]
      · simp [full, b', n]
    · have cor : y.1.log.Corrupt i := not_not.1 fun n => by simpa [e] using (t i).2 n
      simp only [e, Option.elim_some, full, Option.getD_some] at run ⊢
      rw [mean_lawWith_map]
      refine via_obey cor run _ _ ?_
      rintro a ⟨_, y'⟩ ⟨r, rfl, a', b', d⟩
      dsimp only at a' b' d
      refine next a r (fun j => ?_) (fun j => ?_) (fun e m => .inr (a' ▸ m)) (fun j _ => a' ▸ id) d φ f hf
      · by_cases n : j = i
        · subst n; simpa [a'] using cor
        · simpa [a', n] using t j
      · by_cases n : j = i
        · subst n; simp [full]
        · simp [full, b', n]

/-! ## The points that a step reads -/
/-- The order in which the points with a law to keep are read. -/
def rank : Hash₅ Γ π → ℕ | .inl _ => 6 | .inr (.toss ..) => 1 | .inr (.matrix _) => 2 | .inr (.piece ..) => 3 | .inr (.noise ..) => 4 | .inr (.pair ..) => 5 | _ => 0
def Fresh (k : ℕ) (T : Whole Γ π) : Prop := ∀ z, k ≤ rank z → T z = none
def FineOp (k : ℕ) : Op₅ π Γ → Prop | .ora z => rank (Γ := Γ) (.inr z) < k | .draw _ => 4 < k | .store .. => 5 < k | .session .. => False | _ => 0 < k
def FineCall (k : ℕ) : (Hash₅ Γ π ⊕ Ask₅ Γ π) ⊕ Crypt Γ π → Prop | .inl (.inl z) => rank z < k | _ => True
def FineLink (k : ℕ) : Hash₅ Γ π ⊕ Ask₅ Γ π → Prop | .inl z => rank z < k | _ => True
def FineIn (own binds : Prop) (k : ℕ) (x : Input Γ π) : Prop := ∀ i r f, Only (FineOp k) (control₅ i own binds x r f)
def FineMove (k : ℕ) : Move (scheme₅ π D test own binds) → Prop | .oracle z => rank z < k | .step _ run x => run = 0 ∧ FineIn own binds k x | _ => True
variable {k : ℕ}
theorem only_operate (x : Op₅ π Γ) (s : Secrets Γ.ρ × Stored D) (h : FineOp k x) : Only (FineCall k) (operate₅ i test 0 x s) := by
  have o {z : Ora₅ π Γ.ρ} (h : rank (Γ := Γ) (.inr z) < k) : Only (FineCall k) (ora₅ (Γ := Γ) (.inr z)) := only_call h
  cases x with
  | ora z => exact only_map (o h)
  | crypt x => exact only_map (only_call trivial)
  | describe => exact only_map (only_call trivial)
  | toss => exact only_bind only_sample fun _ => only_map (o h)
  | draw r =>
    have h : 4 < k := h
    exact only_bind (only_across fun _ => only_ite only_pure (only_bind (o (by change 0 < k; omega)) fun _ => o (by change 3 < k; omega))) fun _ =>
      only_bind (only_across fun _ => only_ite only_pure (only_bind (o (by change 0 < k; omega)) fun _ => only_map (o h))) fun _ => only_pure
  | commit r =>
    refine only_bind only_sample fun _ => only_bind (only_each fun _ => only_ite (only_ite only_pure (o h)) only_pure) fun _ => ?_
    exact only_bind only_sample fun _ => only_map (o h)
  | agree => exact only_map (o h)
  | store => exact only_bind (only_each fun _ => o h) fun _ => only_pure
  | session => exact h.elim
  | _ => exact only_pure
theorem only_step {x} (h : FineIn own binds k x) (s) : Only (FineLink k) ((scheme₅ π D test own binds).step i 0 x () s) := by
  rw [step_eq]
  refine only_map (only_via (only_serve (h ..) (fun x s h => only_operate x s h) _) ?_)
  rintro ((y | y) | y) h
  exacts [only_call h, only_call trivial, by cases y <;> first | exact only_pure | exact only_via (only_closed (P := fun _ => False) _) fun _ => False.elim]
theorem only_register (c x) (z : Register Γ π) : Only (rank · < k) (register (R := Hashes₅ Γ π) bad c x z) := by
  cases x; exacts [only_pure, only_pure, only_map only_sample]
theorem only_answer (x) (g) (h : FineMove k x) : Only (rank · < k) (M.answer x g) := by
  cases x with
  | oracle z => exact only_map (only_call h)
  | step i run x =>
    obtain ⟨rfl, h⟩ := h
    refine only_ite (only_bind only_sample fun _ => only_bind (only_serve (only_step h _) ?_ _) fun _ => only_pure) only_pure
    rintro (y | y) s h
    exacts [only_map (only_call h), only_register ..]
  | corrupt i => exact only_pure
  | ideal c x => exact only_ite (only_map (only_register ..)) only_pure
theorem only_obey {p : Linked Γ π α} (h : Only (FineLink k) p) : Only (FineMove k) (Rounds.obey (S := scheme₅ π D test own binds) i p) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    rcases x with x | x
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · rw [Rounds.obey]; exact ⟨trivial, fun | some r => ih r (h.2 r) | none => trivial⟩
theorem only_everyone {x} (h : ∀ i, FineIn own binds k (x i)) (st : Held₅ π D test own binds) : Only (FineMove k) (everyone x st) := by
  rw [everyone_eq]
  generalize ((fun _ => .quiet, st) : Turn π D test own binds) = a
  induction List.finRange Γ.ρ.N generalizing a with
  | nil => trivial
  | cons i l ih =>
    exact only_bind (only_elim (only_map (only_call ⟨rfl, h i⟩)) fun s => only_map (only_obey (only_step (h i) s))) ih
theorem fresh_net {p : Net π D test own binds α} (h : Only (FineMove k) p) {g T} (f : Fresh k T) :
    Sat (net (ro laws₅) M) p (g, T) fun _ y => Fresh k y.2 :=
  sat_serve.1 (sat_off (P := (k ≤ rank ·)) (only_serve h (fun x s h => by simpa using only_answer x s h) g) f)
theorem net_ever {p : Net π D test own binds α} {g T P} {S : Fn Γ π → α → Conf π D test own binds → Prop} (pre : Ever T P)
    (h : ∀ f, P f → Sat (net (fix f) M) p (g, ()) fun a y => S f a y.1) :
    Sat (net (ro laws₅) M) p (g, T) fun a y => Keeps T y.2 ∧ Ever y.2 fun f => P f ∧ S f a y.1 :=
  sat_serve.1 (sat_ever (S := fun f a => S f a.1 a.2) pre fun f a => sat_serve.2 (h f a))

end Glaze.Game.Generated.Runs
