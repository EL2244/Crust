import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftPlan
import Ml87.Glaze.Centred.Game.Proof.Argument.Argues.Top
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftArguesMoves` at the constants of ML-DSA-87.
/-! # The environment around the argument, under a shifted key -/
noncomputable section
namespace Glaze.Game.Generated.Arguing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop Argument
open Finset hiding image
open Argument.Host hiding Input Ready
variable {Γ : Setting} (g : Host.Fixed Γ) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) {α : Type}

/-! ## The environment -/
/-- The public output and the first states under the shift `w`. -/
def setUp (x : Drawn Γ.ρ) (w : Pair) : (types Γ).Pub × (Party Γ.ρ → State₂ Γ) := ((begun x w).1, fun i => ((begun x w).2 i, fun _ => none))
/-- How the environment reads the oracles. -/
def oracleAt : (z : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → User Γ (Hashes₃ Γ z)
  | .inl x => pure (g (.inl x))
  | .inr (.inl z) => pure (g (.inr z))
  | .inr (.inr z) => call (R := Uses Γ) (.inl z)
/-- How the environment answers the moves and the shift. -/
def hostingLate (x : Drawn Γ.ρ) : (y : Late (scheme₃ Γ)) → Option (Host.Run Γ) → User Γ (Late.Reply _ y × Option (Host.Run Γ))
  | .inl y, none => idle (fun z => (·, none) <$> oracleAt g z) none y
  | .inl y, some w => (fun r => (r.1, some r.2)) <$> hosting g C Qa Qs Qr y w
  | .inr w, none => pure (some (Host.handed C (setUp x w)), some (.start C (setUp x w)))
  | .inr _, some w => pure (none, some w)
variable (pass : Deal Γ.ρ → Prop) (V : Finset (Party Γ.ρ))
/-- **The environment.** -/
def aroundLate (A : Shifter (scheme₃ Γ) (Forgery (types Γ))) : User Γ Prop := do
  let x ← sample (drawing (deal Γ.ρ))
  (fun r => ∃ w ∈ r.2, Won g (model₃ Γ Qa Qs Qr) r.1 w.log ∧ pass x.2.1) <$> (A (early V C x)).serve (hostingLate g C Qa Qs Qr x) none
theorem under_hosting {σ : Type} (H : (x : Ora₃ Γ ⊕ Use Γ) → σ → PMF (Uses Γ x × σ)) (x y w s) :
    under H (hostingLate g C Qa Qs Qr x) (.inl y) (some w, s) =
      (under H (hosting g C Qa Qs Qr) y (w, s)).map fun r => (r.1, some r.2.1, r.2.2) := by
  simp only [under, hostingLate, lawWith_map, PMF.map_comp]; rfl
theorem good_start (x : Drawn Γ.ρ) (w : Pair) : Host.Good C (setUp x w).1.1 (.start C (setUp x w)) {} :=
  ⟨fun l => by simp [Host.Run.start, Log.Corrupt], fun l _ => ⟨rfl, nofun, nofun, nofun, nofun⟩,
    ⟨fun _ => (Nat.zero_mul _).trans_lt (by norm_num), nofun⟩, fun _ => ∅, by simp, fun _ => ⟨empty_subset _, nofun⟩⟩

/-! ## Beside the argument -/
/-- Before the shift the tables agree and nothing is used. After it the relation is that of the dealt key. -/
def RealLate (u : Option (Config (scheme₃ Γ)) × Table₃ Γ) (v : Option (Host.Run Γ) × (Noted Γ × Mades Γ) × Table₃ Γ) : Prop :=
  (u.1 = none ∧ v.1 = none ∧ v.2.1 = ({}, fun _ => none) ∧ u.2 = v.2.2) ∨
    ∃ c w k, u.1 = some c ∧ v.1 = some w ∧ Host.Real C k (c, u.2) (w, v.2)
theorem real_late (hK : ∀ r, 5 ≤ (Γ.row r).K) (tame : g.Tame) (x : Drawn Γ.ρ) (y : Late (scheme₃ Γ)) (u v) (rel : RealLate C u v) :
    Tied (fun r r' => r.1 = r'.1 ∧ RealLate C r.2 r'.2) (under (hash₃ g) (shifting (model₃ Γ Qa Qs Qr) C (begun₃ x)) y u)
      (under (realHost C (Γ.ρ.N * Qa)) (hostingLate g C Qa Qs Qr x) y v) := by
  obtain ⟨c, T⟩ := u
  obtain ⟨w, n, T'⟩ := v
  obtain ⟨rfl, rfl, rfl, rfl⟩ | ⟨c, w, k, rfl, rfl, rel⟩ :
    (c = none ∧ w = none ∧ n = ({}, fun _ => none) ∧ T = T') ∨ ∃ c' w' k, c = some c' ∧ w = some w' ∧ Host.Real C k (c', T) (w', n, T') := rel
  · have still : RealLate C (none, T) (none, ({}, fun _ => none), T) := .inl ⟨rfl, rfl, rfl, rfl⟩
    rcases y with y | w
    · cases y with
      | oracle y =>
        rcases y with y | y | y <;>
          simp only [under, shifting, hostingLate, idle, oracleAt, lawWith_map, lawWith_call, hash₃, lawWith_pure, PMF.pure_map, realHost,
            serving, ora₃, PMF.map_comp]
        · exact Coupled.pure ⟨rfl, still⟩
        · exact Coupled.pure ⟨rfl, still⟩
        · exact Tied.maps _ fun r _ => ⟨rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
      | _ => simp only [under, shifting, hostingLate, idle, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, still⟩
    · simp only [under, shifting, hostingLate, lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, .inr ⟨_, _, _, rfl, rfl, good_start C x w, rfl, rfl, rfl,
        fun l _ => ⟨rfl, fun _ => rfl, fun _ ⟨_, e, _⟩ => nomatch e⟩⟩⟩
  · rcases y with y | w'
    · have e : under (hash₃ g) (shifting (model₃ Γ Qa Qs Qr) C (begun₃ x)) (.inl y) (some c, T) =
          (under (hash₃ g) (model₃ Γ Qa Qs Qr).answer y (c, T)).map fun r => (r.1, some r.2.1, r.2.2) := by
        simp only [under, shifting, lawWith_map, PMF.map_comp]; rfl
      rw [e, under_hosting]
      exact Coupled.map (Tied.imp (real_move g C Qa Qs Qr k hK tame y _ _ rel) fun r r' e => ⟨e.1, .inr ⟨_, _, k, rfl, rfl, e.2⟩⟩)
    · simp only [under, shifting, hostingLate, lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, .inr ⟨_, _, k, rfl, rfl, rel⟩⟩

/-! ## Beside the board -/
/-- The game over the board at the fixed oracles. -/
def gameLate (x : Drawn Γ.ρ) (y : Late (scheme₂ Γ)) (c : Option (Config (scheme₂ Γ))) : PMF (Late.Reply _ y × Option (Config (scheme₂ Γ))) :=
  fixed g (shifting (model₂ Γ Qa Qs Qr) C (begun₂ x) y c)
theorem law_after (x) (p : OnBoard Γ α) (c) :
    lawWith (gameLate g C Qa Qs Qr x) (p.via fun z => call (R := Late.Reply (scheme₂ Γ)) (.inl z)) (some c) =
      (lawWith (game₂ g Qa Qs Qr) p c).map fun r => (r.1, some r.2) := by
  rw [lawWith_via, ← lawWith_abs (h := game₂ g Qa Qs Qr) some]
  intro y c
  simp only [lawWith_call, gameLate, shifting, fixed_map, game₂]
/-- The state of the reduction at the shift, with the desk `d`. -/
def fresh (y : Input (scheme₂ Γ)) (d : Desk Γ) : Outer Γ :=
  (⟨y.1, []⟩, fun _ => ((y.1.1, {}, { key := ⟨0, 0⟩, pair := 0 }), fun _ => none), d)
/-- The host of the reduction. -/
def carried : (y : Late (scheme₃ Γ)) → Option (Input (scheme₂ Γ)) × Outer Γ →
    Prog (Late (scheme₂ Γ)) (Late.Reply _) (Late.Reply _ y × Option (Input (scheme₂ Γ)) × Outer Γ) :=
  carry (fun y => extractor C Qa Qs Qr y.1.1) (fun y => (y.1, fun i => (y.2 i).map (·, 0, fun _ => none))) fun y s => fresh y s.2.2
/-- Before the shift the desks agree and nothing is used. After it the relation is that of the dealt key. -/
def BoardLate (v : Option (Host.Run Γ) × Noted Γ × Desk Γ × Ideal Γ) (u : (Option (Input (scheme₂ Γ)) × Outer Γ) × Option (Config (scheme₂ Γ))) : Prop :=
  (v.1 = none ∧ v.2.1 = {} ∧ v.2.2.2 = {} ∧ u.1.1 = none ∧ u.1.2.2.2 = v.2.2.1 ∧ u.2 = none) ∨
    ∃ w y c, v.1 = some w ∧ u.1.1 = some y ∧ u.2 = some c ∧ Boarded C y.1.1 (w, v.2) (u.1.2, c)
theorem law_free {σ : Type} (H : (y : Late (scheme₂ Γ)) → σ → PMF (Late.Reply _ y × σ)) (s : σ) (d : Desk Γ) (p : Pen Γ α) :
    lawWith H ((d.pen p : OnBoard Γ _).via fun z => call (R := Late.Reply (scheme₂ Γ)) (.inl z)) s = (shut (d.pen p)).map (·, s) := by
  rw [lawWith_via, law_pen]
theorem board_late (tame : g.Tame) (hK : ∀ r, 5 ≤ (Γ.row r).K) (x : Drawn Γ.ρ) (y : Late (scheme₃ Γ)) (v u) (rel : BoardLate C v u) :
    Tied (fun r r' => r.1 = r'.1 ∧ BoardLate C r.2 r'.2) (under (boardHost C (Γ.ρ.N * Qa)) (hostingLate g C Qa Qs Qr x) y v)
      (under (gameLate g C Qa Qs Qr x) (carried C Qa Qs Qr) y u) := by
  obtain ⟨w, n, d, b⟩ := v
  obtain ⟨⟨i, wl, st, d'⟩, c⟩ := u
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨w, i, c, rfl, rfl, rfl, rel⟩ :
    (w = none ∧ n = {} ∧ b = {} ∧ i = none ∧ d' = d ∧ c = none) ∨
      ∃ w' i' c', w = some w' ∧ i = some i' ∧ c = some c' ∧ Boarded C i'.1.1 (w', n, d, b) ((wl, st, d'), c') := rel
  · have still : BoardLate C (none, {}, d', {}) ((none, wl, st, d'), none) := .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases y with y | w
    · cases y with
      | oracle y =>
        rcases y with y | y | y
        · simp only [under, carried, carry, hostingLate, idle, oracleAt, extractor, move₂, via_map, via_call, lawWith_map, lawWith_call,
            gameLate, shifting, fixed_map, fixed_call, lawWith_pure, PMF.pure_map]
          exact Coupled.pure ⟨rfl, still⟩
        · simp only [under, carried, carry, hostingLate, idle, oracleAt, extractor, move₂, via_map, via_call, lawWith_map, lawWith_call,
            gameLate, shifting, fixed_map, fixed_call, lawWith_pure, PMF.pure_map]
          exact Coupled.pure ⟨rfl, still⟩
        · simp only [under, carried, carry, hostingLate, idle, oracleAt, extractor, via_map, lawWith_map, lawWith_call, law_free,
            boardHost, serving, shut_map, PMF.map_comp]
          exact Tied.maps _ fun r _ => ⟨rfl, .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      | _ => simp only [under, carried, carry, hostingLate, idle, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, still⟩
    · simp only [under, carried, carry, hostingLate, lawWith_map, lawWith_call, gameLate, shifting, fixed_pure, lawWith_pure, PMF.pure_map]
      refine Coupled.pure ⟨?_, .inr ⟨_, _, _, rfl, rfl, rfl, good_start C x w, rfl, rfl, rfl, ?_, fun l hl => ⟨⟨rfl, rfl, fun _ => rfl, nofun⟩, nofun⟩⟩⟩
      · refine congrArg some (Prod.ext rfl (funext fun i => ?_))
        simp only [Host.handed]; split <;> rfl
      · have j : joins₂ (plainLog (Host.Run.start C (setUp x w)).log) = [] ∧ answers₂ (plainLog (Host.Run.start C (setUp x w)).log) = [] ∧
            joins₂ (Γ := Γ) ⟨(setUp x w).1, C.toList.map .corrupt⟩ = [] ∧ answers₂ (Γ := Γ) ⟨(setUp x w).1, C.toList.map .corrupt⟩ = [] := by
          simp [joins₂, answers₂, plainLog, Host.Run.start]
        show Logs C _ ⟨(setUp x w).1, []⟩ ⟨(setUp x w).1, C.toList.map .corrupt⟩
        exact ⟨rfl, by funext l; simp [Log.Corrupt], by simp [Log.Started, Host.Run.start], by simp [Log.Noted, Host.Run.start],
          ⟨by rw [j.1]; rfl, by rw [j.1]; exact fun _ _ => .rfl, j.2.1⟩, ⟨by rw [j.1, j.2.2.1], by rw [j.1, j.2.2.1]; exact fun _ _ => .rfl,
            by rw [j.2.1, j.2.2.2]⟩⟩
  · rcases y with y | w'
    · have e : under (gameLate g C Qa Qs Qr x) (carried C Qa Qs Qr) (.inl y) ((some i, wl, st, d'), some c) =
          (under (game₂ g Qa Qs Qr) (extractor C Qa Qs Qr i.1.1) y ((wl, st, d'), c)).map fun r => (r.1, (some i, r.2.1), some r.2.2) := by
        simp only [under, carried, carry, lawWith_map, law_after, PMF.map_comp]; rfl
      rw [e, under_hosting]
      exact Coupled.map (Tied.imp (board_move g C i.1.1 Qa Qs Qr tame hK y _ _ rel) fun r r' e => ⟨e.1, .inr ⟨_, _, _, rfl, rfl, rfl, e.2⟩⟩)
    · simp only [under, carried, carry, hostingLate, lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, .inr ⟨_, _, _, rfl, rfl, rfl, rel⟩⟩

/-! ## Counts -/
section Counts
open Hybrid Hybrid.Count
variable {a b : ℕ} (hN : Γ.ρ.N ≤ 25) (hK : ∀ r, (Γ.row r).K ≤ 388)
include hN hK
theorem hostingLate_paid (x y w) :
    Paid (userCost a b) (hostingLate g C Qa Qs Qr x y w) (if Late.isOracle _ y then a else 2 ^ 5 * b) := by
  rcases y with y | y <;> rcases w with _ | w
  · cases y with
    | oracle y => rcases y with y | y | y; exacts [trivial, trivial, Count.map (one _ le_rfl)]
    | _ => trivial
  · exact Count.map (hosting_paid g C hN hK ..)
  · trivial
  · trivial
theorem aroundLate_calls {q m : ℕ} {A} (cnt : Moving q m A) :
    Law.Calls Sum.isLeft (aroundLate g C Qa Qs Qr pass V A) q ∧ Law.Calls Sum.isRight (aroundLate g C Qa Qs Qr pass V A) (2 ^ 5 * m) := by
  have h (a b : ℕ) : Paid (userCost a b) (aroundLate g C Qa Qs Qr pass V A) (a * q + 2 ^ 5 * b * m) :=
    free (draw _) fun _ => Count.map (serve (hostingLate_paid g C _ _ _ hN hK _) (two _ _ (cnt _).1 (cnt _).2) _)
  exact ⟨calls (c := userCost 1 0) (fun y => by cases y <;> rfl) ((h 1 0).mono (by simp)),
    calls (c := userCost 0 1) (fun y => by cases y <;> rfl) ((h 0 1).mono (by simp))⟩
omit hN hK in
def lateCost (a b : ℕ) : Late (scheme₂ Γ) → ℕ | .inl y => moveCost a b y | .inr _ => b
theorem carried_paid (y u) :
    Paid (lateCost a b) (carried C Qa Qs Qr y u) (if Late.isOracle _ y then a else 2 ^ 16 * a + 2 ^ 5 * b) := by
  have run (k y s) : Paid (lateCost a b) ((extractor C Qa Qs Qr k y s).via fun z => call (R := Late.Reply (scheme₂ Γ)) (.inl z))
      (if y.isOracle then a else 2 ^ 16 * a + 2 ^ 5 * b) := via (fun _ => one _ le_rfl) (extractor_paid C hN hK ..)
  obtain ⟨i, s⟩ := u
  rcases y with y | y <;> rcases i with _ | i
  · cases y with
    | oracle y => exact Count.map (run ..)
    | _ => trivial
  · exact Count.map (run ..)
  · exact Count.map (one _ (by simp [lateCost, Late.isOracle]; omega))
  · trivial
theorem extracting'_counts {n : Numbers} {A : Shifter (scheme₃ Γ) α} (cnt : Moving n.q n.qM A) :
    Moving n.extracted.q n.extracted.qM (extracting' C n Qr A) := fun e => by
  have h (a b : ℕ) : Paid (lateCost a b) (extracting' C n Qr A e) (a * n.q + (2 ^ 16 * a + 2 ^ 5 * b) * n.qM) :=
    Count.map (serve (carried_paid C _ _ _ hN hK) (two _ _ (cnt _).1 (cnt _).2) _)
  exact ⟨calls (c := lateCost 1 0) (fun y => by rcases y with y | y; (· cases y <;> rfl); rfl) ((h 1 0).mono (by simp [Numbers.extracted])),
    calls (c := lateCost 0 1) (fun y => by rcases y with y | y; (· cases y <;> rfl); rfl) ((h 0 1).mono (by simp [Numbers.extracted]))⟩
end Counts

end Glaze.Game.Generated.Arguing
