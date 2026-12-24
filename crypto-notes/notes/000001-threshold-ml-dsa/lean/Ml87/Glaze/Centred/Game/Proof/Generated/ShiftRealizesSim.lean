import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftRealizesCaller
import Ml87.Glaze.Centred.Game.Proof.Pool.Simulated
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftRealizesSim` at the constants of ML-DSA-87.
/-! # Under a shifted key and with no flag up, the last hybrid is the simulator over the check -/
noncomputable section
namespace Glaze.Game.Generated.Pooled
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Hybrid
open scoped ENNReal
variable {Γ : Setting} (pass : Deal Γ.ρ → Prop) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (x : Drawn Γ.ρ)

/-! ## Hosts -/
abbrev Standing (Γ : Setting) := Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Stand Γ
abbrev LeftLate (Γ : Setting) := Option (Keeping Γ) × Below Γ
abbrev RightLate (Γ : Setting) := (Option (Input (scheme Γ)) × Standing Γ) × Option (Config (scheme Γ)) × Tab (Hashes Γ)
/-- The state of the simulator for the input `y`, with the tables `g`. -/
def fresh (y : Input (scheme Γ)) (g : Stand Γ) : Standing Γ :=
  (⟨y.1, C.toList.map .corrupt⟩, fun i => ((y.1.1, {}, { key := ⟨0, 0⟩, pair l := if l ∈ C then (y.2 l).elim 0 (·.2.2.pair i) else 0 }),
    fun _ => none), g)
def carried := carry (fun y : Input (scheme Γ) => standing C Qa Qs Qr y.1.1) (fun y => (y.1, fun i => (y.2 i).map (·, fun _ => none)))
  fun y g => fresh C y g.2.2
def gameLate := under (envHost Γ) (shifting (model Γ Qa Qs) C (begun₁ x))
def leftLate : (m : Late (scheme₂ Γ)) → LeftLate Γ → PMF (Late.Reply _ m × LeftLate Γ) :=
  under (topHost C Qa Qr) (callingLate C Qa Qs Qr x)
def rightLate : (m : Late (scheme₂ Γ)) → RightLate Γ → PMF (Late.Reply _ m × RightLate Γ) :=
  under (gameLate C Qa Qs x) (carried C Qa Qs Qr)
/-- The simulator and the game over the check at the shift. -/
def entered (w : Pair) (g : Stand Γ) (T : Tab (Hashes Γ)) : Right Γ := let y := begun x w
  ((⟨y.1, C.toList.map .corrupt⟩, fun i => ((y.1.1, {}, { key := ⟨0, 0⟩, pair l := if l ∈ C then x.2.2 (min l i) (max l i) else 0 }),
    fun _ => none), g), ⟨⟨y.1, C.toList.map .corrupt⟩, y.2, fun _ => none⟩, T)
theorem fresh_eq (w g T) : fresh C ((begun x w).1, fun i => if i ∈ C then some ((begun x w).2 i) else none) g = (entered C x w g T).1 := by
  simp only [fresh, entered]; congr 2; funext i; congr 4; funext l; split_ifs <;> rfl
/-- After the shift, the game is the game over the check. -/
theorem late_via {α : Type} (p : OnCheck Γ α) (c T) :
    lawWith (gameLate C Qa Qs x) (p.via fun z => call (R := Late.Reply (scheme Γ)) (.inl z)) (some c, T) =
    (lawWith (checkHost Qa Qs) p (c, T)).map fun r => (r.1, some r.2.1, r.2.2) := by
  rw [lawWith_via]
  refine (lawWith_abs (fun u : Game₁ Γ => (some u.1, u.2)) (fun m u => ?_) p (c, T)).symm
  rw [lawWith_call]
  simp only [gameLate, checkHost, under, shifting, lawWith_map, PMF.map_comp]; rfl
/-- Before the shift no toss is set, so the simulator answers a call of an oracle by its tables and the oracles alone. -/
theorem early_below (y) {g : Stand Γ} (hg : g.tossed = fun _ => none) (T) : ∃ μ : PMF ((Hashes₂ Γ y × Stand Γ) × Tab (Hashes Γ)),
    lawWith (gameLate C Qa Qs x) ((below C none (.inl y) g).via fun z => call (R := Late.Reply (scheme Γ)) (.inl z)) (none, T) =
      μ.map (fun r => (r.1, none, r.2)) ∧
    ∀ c, lawWith (checkHost Qa Qs) (below C none (.inl y) g) (c, T) = μ.map fun r => (r.1, c, r.2) := by
  have ora (z) : gameLate C Qa Qs x (.inl (.oracle z)) (none, T) = (envHost Γ z T).map fun r => (r.1, none, r.2) := by
    simp only [gameLate, under, shifting, idle]
    rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
  rcases y with y | z | z
  · refine ⟨(envHost Γ (.inl y) T).map fun r => ((r.1, g), r.2), ?_, fun c => ?_⟩
    · rw [below, move, via_map, via_call, lawWith_map, lawWith_call, ora, PMF.map_comp, PMF.map_comp]; rfl
    · rw [below, move, lawWith_map, lawWith_call, check_oracle, PMF.map_comp, PMF.map_comp]; rfl
  · refine ⟨(envHost Γ (.inr z) T).map fun r => ((r.1, g), r.2), ?_, fun c => ?_⟩
    · rw [below, move, via_map, via_call, lawWith_map, lawWith_call, ora, PMF.map_comp, PMF.map_comp]; rfl
    · rw [below, move, lawWith_map, lawWith_call, check_oracle, PMF.map_comp, PMF.map_comp]; rfl
  · have e : below C none (.inl (.inr (.inr z))) g = g.read z := by cases z <;> simp [below, hg]
    rw [e, Stand.read]
    rcases g.table z with _ | v
    · refine ⟨z.law.map fun v => ((v, { g with table := update g.table z (some v) }), T), ?_, fun c => ?_⟩
      · rw [Option.elim_none, via_map, via_sample, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
      · rw [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
    · exact ⟨.pure ((v, g), T), by rw [PMF.pure_map]; rfl, fun c => by rw [PMF.pure_map]; rfl⟩
/-- A call of an oracle leaves the upper layer as it is. -/
theorem oracles_up (y) (b : Below Γ) : ∀ r ∈ (lawWith (topHost C Qa Qr) (oracles y) b).support, r.2.2.1 = b.2.1 := by
  have up (m : Mid Γ) (p : Low Γ m.Ans) (e : upper C Qa Qr m b.2.1 = (·, b.2.1) <$> p) :
      ∀ r ∈ (lawWith (topHost C Qa Qr) (mid m) b).support, r.2.2.1 = b.2.1 := by
    intro r hr
    rw [mid, lawWith_call, top_mid, e, lawWith_map, PMF.map_comp] at hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
  rcases y with y | z | z
  · intro r hr
    rw [oracles, Hybrid.hash, lawWith_call, top_hash] at hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
  · exact up (.ora z) _ rfl
  · exact up (.ora₂ z) _ rfl

/-! ## The relation -/
/-- Before the shift, the tables fit the start under some shift, and the upper layer is empty. -/
inductive Tied : LeftLate Γ → RightLate Γ → Prop
  | early {b σ T} : Hybrid.Rel C (begun x 0).1.1 ((opened C x 0).2, b) (entered C x 0 σ.2.2 T) → b.2.1 = {} → Tied (none, b) ((none, σ), none, T)
  | late {y b z σ c T} : Hybrid.Rel C z.1.1 (y, b) (σ, c, T) → Tied (some (z.1.1, y), b) ((some z, σ), some c, T)
variable {C x}
/-- The start of the last hybrid and of the simulator, on given tables. -/
def Begins (k : Public) (u : Pair) (d : Deal Γ.ρ) (K : PairKeys Γ.ρ) (b : Below Γ) (g : Stand Γ) (T : Tab (Hashes Γ)) : Prop :=
  Hybrid.Rel C k ((⟨(k, u), C.toList.map .corrupt⟩, fun i => ({}, { key := d.heldBy i, pair := 0 })), b)
    ((⟨(k, u), C.toList.map .corrupt⟩, fun i => ((k, {}, { key := ⟨0, 0⟩, pair l := if l ∈ C then K (min l i) (max l i) else 0 }),
      fun _ => none), g), ⟨⟨(k, u), C.toList.map .corrupt⟩, dealt k d K, fun _ => none⟩, T)
theorem Begins.move {k u d K b g T} (h : Begins (C := C) k u d K b g T) (up : b.2.1 = {}) (k' u' d') : Begins (C := C) k' u' d' K b g T where
  log := rfl
  logs := { h.logs with pub := rfl, key := rfl }
  tables := { h.tables with tr := fun y (e : b.2.1.tr = some y) => by rw [up] at e; cases e }
  seats := { h.seats with }
  parties := { h.parties with
    stand i hi := congrArg (fun s : State₂ Γ => ((k', s.1.2), s.2)) (h.parties.stand i hi)
    key i hi := ⟨rfl, congrArg (fun v : Vault Γ => { v with key := d'.heldBy i }) (h.parties.key i hi).2⟩
    pools _ _ _ := .none }
  pools := ⟨h.pools.absent, fun _ _ e => nomatch e⟩
  good := h.good
/-- Then they fit the start under each shift. -/
theorem restart {b g T} (h : Hybrid.Rel C (begun x 0).1.1 ((opened C x 0).2, b) (entered C x 0 g T)) (up : b.2.1 = {}) (w) :
    Hybrid.Rel C (begun x w).1.1 ((opened C x w).2, b) (entered C x w g T) :=
  Begins.move (k := (begun x 0).1.1) (u := (begun x 0).1.2) (d := shift x.2.1 0) (K := x.2.2) h up (begun x w).1.1 (begun x w).1.2
    (shift x.2.1 w)
theorem follows_all (row : Γ.Δ.OnRows) (few : #C < Γ.ρ.T) (k) (m : Move (scheme₂ Γ)) : Follows C Qa Qs Qr k m := by
  rcases m with m | ⟨i, run, m | m⟩ | i | ⟨c, m⟩
  · exact onOracles _ _ _ _ _ _ _ row few rfl
  · exact onOracles _ _ _ _ _ _ _ row few rfl
  · cases m
    exacts [onJoin _ _ _ _ _ _ _ row few rfl, onList _ _ _ _ _ _ _ row few rfl, onPool _ _ _ _ _ _ _ row few rfl,
      onPool _ _ _ _ _ _ _ row few rfl, onPool _ _ _ _ _ _ _ row few rfl, onPool _ _ _ _ _ _ _ row few rfl, onPool _ _ _ _ _ _ _ row few rfl,
      onCommit _ _ _ _ _ _ _ row few rfl, onCommit _ _ _ _ _ _ _ row few rfl, onScore _ _ _ _ _ _ _ row few rfl,
      onProve _ _ _ _ _ _ _ row few rfl, onAnswer _ _ _ _ _ _ _ row few rfl]
  · exact onOracles _ _ _ _ _ _ _ row few rfl
  · exact onOracles _ _ _ _ _ _ _ row few rfl
theorem follows_late (row : Γ.Δ.OnRows) (few : #C < Γ.ρ.T) (m : Late (scheme₂ Γ)) (s t) (h : Tied C x s t) :
    Coupled (fun r r' => r.2.2.Bad ∨ r.1 = r'.1 ∧ Tied C x r.2 r'.2) 1 0 (leftLate C Qa Qs Qr x m s) (rightLate C Qa Qs Qr x m t) := by
  rcases m with m | w <;> rcases h with @⟨b, σ, T, h, up⟩ | @⟨y, b, z, σ, c, T, h⟩
  · cases m with
    | oracle y =>
      have hg : σ.2.2.tossed = fun _ => none := h.tables.tossed.trans (funext fun tag => by
        rcases e : b.2.2.2.2.2.tossed tag with _ | id
        · rfl
        · have a : b.2.1.lists id = none := by rw [up]
          exact nomatch ((h.seats.lists id).1.1 a).symm.trans (h.seats.tossed tag id e))
      obtain ⟨μ, e, e'⟩ := early_below C Qa Qs x y hg T
      have l : leftLate C Qa Qs Qr x (.inl (.oracle y)) (none, b) =
          (lawWith (topHost C Qa Qr) (oracles y) b).map fun r => (r.1, none, r.2) := by
        simp only [leftLate, under, callingLate, idle, lawWith_map, PMF.map_comp]; rfl
      have r : rightLate C Qa Qs Qr x (.inl (.oracle y)) ((none, σ), none, T) =
          μ.map fun r => (r.1.1, (none, σ.1, σ.2.1, r.1.2), none, r.2) := by
        simp only [rightLate, under, carried, carry, idle, standing, via_map, lawWith_map, e, PMF.map_comp]; rfl
      have := follows_oracle (Qa := Qa) (Qs := Qs) (Qr := Qr) y _ _ h
      rw [left_oracle, right_oracle, show lawWith (checkHost Qa Qs) (below C none (.inl y) (entered C x 0 σ.2.2 T).stand) (entered C x 0 σ.2.2 T).2 = _
        from e' _, PMF.map_comp] at this
      rw [l, r]
      exact Coupled.map (coupled_support this.of_map fun a ha _ f => f.imp_right fun f =>
        ⟨f.1, .early f.2 ((oracles_up C Qa Qr y b a ha).trans up)⟩)
    | _ =>
      simp only [leftLate, rightLate, under, callingLate, carried, carry, idle, lawWith_pure, PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, .early h up⟩)
  · have l : leftLate C Qa Qs Qr x (.inl m) (some (z.1.1, y), b) =
        (left C Qa Qs Qr z.1.1 m (y, b)).map fun r => (r.1, some (z.1.1, r.2.1), r.2.2) := by
      simp only [leftLate, Hybrid.left, under, callingLate, lawWith_map, PMF.map_comp]; rfl
    have r : rightLate C Qa Qs Qr x (.inl m) ((some z, σ), some c, T) =
        (right C Qa Qs Qr z.1.1 m (σ, c, T)).map fun r => (r.1, (some z, r.2.1), some r.2.2.1, r.2.2.2) := by
      simp only [rightLate, Hybrid.right, under, carried, carry, lawWith_map, late_via, PMF.map_comp]; rfl
    rw [l, r]
    exact Coupled.map (coupled_mono (follows_all Qa Qs Qr row few _ m _ _ h) fun _ _ f => f.imp_right fun f => ⟨f.1, .late f.2⟩)
  · have g : gameLate C Qa Qs x (.inr w) (none, T) = .pure (some ((begun x w).1, fun i => if i ∈ C then some ((begun x w).2 i) else none),
        some (entered C x w σ.2.2 T).cfg, T) := PMF.pure_map ..
    simp only [leftLate, rightLate, under, callingLate, carried, carry, lawWith_pure, PMF.pure_map]
    rw [lawWith_map, lawWith_call, g, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure (.inr ⟨congrArg (fun v => some (_, v)) (funext fun i => ?_), ?_⟩)
    · dsimp only; split_ifs <;> rfl
    · simp only [Option.elim_some, fresh_eq C x w _ T]
      exact .late (z := (_, _)) (restart h up w)
  · simp only [leftLate, rightLate, under, callingLate, carried, carry, lawWith_pure, PMF.pure_map]
    exact Coupled.pure (.inr ⟨rfl, .late h⟩)
variable (C) in
theorem simulated_late (n : Numbers) (V A) (row : Γ.Δ.OnRows) (few : #C < Γ.ρ.T) :
    Hybrid.odds (run C n.Qa Qr true true true (callerLate pass C n.Qa n.Qs Qr V A)) (fun e => e.1.1.1 ∧ ¬ e.Bad) ≤
      late₁ pass C n V (realize' C n Qr A) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_of_le_of_eq ?_ (law_world
    (lateGame (model Γ n.Qa n.Qs) C begun₁ ((model Γ n.Qa n.Qs).unapproved 0) pass V (realize' C n Qr A))).symm)
  rw [mean_run]
  simp only [callerLate, aside, mean_lawWith_map, mean_lawWith_serve, under_keeps_top, mean_lawWith_sample_seq, lateGame, drawing,
    mean_bind', mean_pure']
  rw [mean_comm]
  refine mean_mono _ fun a _ => ?_
  rw [mean_comm]
  refine mean_mono _ fun d _ => mean_mono _ fun K _ => ?_
  rw [lawWith_seq, lawWith_each_fixed fun i => lawWith_each_fixed fun l => top_key C n.Qa Qr i l _, PMF.pure_bind]
  simp only [KeySt.pair, playing_keys]
  simp only [playingLate, realize', mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_map]
  have key := coupled_run (h := leftLate C n.Qa n.Qs Qr (a, d, K)) (Bad := fun s => s.2.Bad)
    (under_keeps (P := Below.Bad) (top_stays C n.Qa Qr)) (follows_late n.Qa n.Qs Qr row few) (A (early V C (a, d, K)))
    (.early (σ := fresh C (0, fun _ => none) {}) (start_rel C a (shift d 0) K) rfl)
  simp only [Coupled, one_mul, add_zero] at key
  refine key _ _ (fun _ => mean_le _ fun _ _ => ind_le_one _) ?_
  rintro ⟨f, s⟩ ⟨f', t⟩ (bad | ⟨rfl, rel⟩)
  · exact (mean_le _ fun r hr => (ind_neg fun h => h.2 (lawWith_inv (top_stays C n.Qa Qr) _ bad r hr)).le).trans zero_le
  rcases rel with _ | @⟨y, b, z, σ, c, T, rel⟩
  · exact (mean_le _ fun r hr => (ind_neg fun h => by rw [mem_lawWith_pure.1 hr] at h; exact h.1).le).trans zero_le
  simp only [judged, Option.elim_some, mean_lawWith_seq, mean_lawWith_pure]
  by_cases ok : pass d
  · simp only [ok, and_true]
    exact (mean_mono _ fun r _ => ind_mono fun h => h.1).trans (verdict_follows C n.Qa n.Qs Qr _ f rel _)
  · exact (mean_le _ fun r _ => (ind_neg fun h => ok h.1.2).le).trans zero_le

end Glaze.Game.Generated.Pooled
