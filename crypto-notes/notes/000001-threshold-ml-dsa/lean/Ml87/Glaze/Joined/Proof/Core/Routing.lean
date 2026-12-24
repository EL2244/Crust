import Ml87.Glaze.Joined.Proof.Core.Steering
import Ml87.Glaze.Joined.Proof.Core.Costs
import Ml87.Glaze.Centred.JointTest.Proof.Routing
-- A copy of `Glaze.Joined.Proof.Core.Routing` at the constants of ML-DSA-87.
/-! # The game's dispatch of calls is a router over units -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest Core Units
open JointTest.Proof (lawWith_abs_inv)
open Finset hiding image
open scoped ENNReal
variable {T : Test} (N : Counts) {σ : Type} (pub : Public)
/-- A unit for blocks. -/
abbrev Host (T : Test) (σ : Type) := (x : T.Call) → Option (T.Blk σ) → PMF (Shows x.Reply × Option (T.Blk σ))
/-- The state of the game that router and units hold. -/
def desk (s : Names N × (Fin N.a → Option (T.Blk σ))) : T.Desk σ := ⟨fun b => (s.1.1 b).bind s.2, s.1.2.1, s.1.2.2⟩
/-- The router over copies of a unit. -/
abbrev overUnits (h : T.Host σ) := routed (σ := fun _ : Fin N.a => Option (T.Blk σ)) (V := fun _ (x : T.Call) => Shows x.Reply) (T.router N pub) fun _ => h
/-- The dispatch of the game, over a unit. -/
def onDesk (h : T.Host σ) : (x : T.Call) → T.Desk σ → PMF (Shows x.Reply × T.Desk σ)
  | .key, s => pure ((pub, []), s)
  | .start b A e, s => if s.blocks b = none ∧ s.attempts + T.size A ≤ N.a then
      (h (.start b A e) none).map fun r => (r.1, { s with blocks := update s.blocks b r.2, attempts := s.attempts + T.size A }) else pure ((none, []), s)
  | .act b n x, s => if s.blocks b ≠ none ∧ (x.isRelease → s.releases < N.s) then (h (.act b n x) (s.blocks b)).map fun r =>
      (r.1, { s with blocks := update s.blocks b r.2, releases := if Call.Released (.act b n x) r.1 then s.releases + 1 else s.releases }) else pure ((none, []), s)
/-- Named units have started, below the count of attempts, and under one name each. -/
def Tidy (s : Names N × (Fin N.a → Option (T.Blk σ))) : Prop :=
  (∀ b o, s.1.1 b = some o → o.val < s.1.2.1 ∧ s.2 o ≠ none) ∧ (∀ b b' o, s.1.1 b = some o → s.1.1 b' = some o → b = b') ∧ ∀ o : Fin N.a, s.1.2.1 ≤ o.val → s.2 o = none
variable {N pub}
theorem over_call {h : T.Host σ} {α : Type} (o : Fin N.a) (x : T.Call) (f : Shows x.Reply → α) (u : Fin N.a → Option (T.Blk σ)) :
    lawWith (copies (Fin N.a) h) (f <$> call (R := fun y : Σ _ : Fin N.a, T.Call => Shows y.2.Reply) ⟨o, x⟩) u = (h x (u o)).map fun r => (f r.1, update u o r.2) := by
  rw [Common.lawWith_map, Common.lawWith_call]
  refine (PMF.map_comp ..).trans ?_
  congr 1; funext r; simp only [comp]; congr; exact Subsingleton.elim ..
theorem over_desk (sizes : ∀ A, 0 < T.size A) {h : T.Host σ} (first : ∀ b A e, ∀ r ∈ (h (.start b A e) none).support, r.2 ≠ none)
    (alive : ∀ b n x s, s ≠ none → ∀ r ∈ (h (.act b n x) s).support, r.2 ≠ none) {α : Type} (D : Prog T.Call (fun x => Shows x.Reply) α) :
    (lawWith (overUnits N pub h) D ((fun _ => none, 0, 0), fun _ => none)).map (fun r => (r.1, desk N r.2)) = lawWith (onDesk N pub h) D {} := by
  refine lawWith_abs_inv (desk N) (Tidy N) ?_ ?_ D ⟨nofun, nofun, fun _ _ => rfl⟩
  · rintro (_ | ⟨b, A, e⟩ | ⟨b, n, x⟩) ⟨ρ, u⟩ ⟨named, once, high⟩
    · exact (PMF.map_comp ..).trans (PMF.pure_map ..)
    · have same : (ρ.1 b).bind u = none ↔ ρ.1 b = none := ⟨fun a => by
        cases c : ρ.1 b with
        | none => rfl
        | some o => rw [c] at a; exact ((named b o c).2 a).elim, fun a => by rw [a]; rfl⟩
      rw [overUnits, routed, router, onDesk]
      by_cases c : ρ.2.1 < N.a ∧ ρ.1 b = none ∧ ρ.2.1 + T.size A ≤ N.a
      · rw [dif_pos c, if_pos ⟨same.2 c.2.1, c.2.2⟩, over_call, high _ le_rfl, PMF.map_comp, PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun r => congrArg (fun f => (r.1, Desk.mk f _ _)) (funext fun b' => ?_))
        by_cases q : b' = b
        · subst q; simp only [update_self, Option.bind_some]
        · simp only [update_of_ne q, desk]
          cases d : ρ.1 b' with
          | none => rfl
          | some o => exact update_of_ne (fun z => (named b' o d).1.ne (congrArg Fin.val z)) ..
      · rw [dif_neg c, if_neg fun d => c ⟨by have := sizes A; have := d.2; simp only [desk] at this; omega, same.1 d.1, d.2⟩]
        exact (PMF.map_comp ..).trans (PMF.pure_map ..)
    · rw [overUnits, routed, router, onDesk]
      cases d : ρ.1 b with
      | none => rw [if_neg fun z => z.1 (by simp only [desk, d]; rfl)]; exact (PMF.map_comp ..).trans (PMF.pure_map ..)
      | some o =>
        have e : (desk N (ρ, u)).blocks b = u o := by simp only [desk, d]; rfl
        rw [Option.elim_some, e]
        by_cases c : x.isRelease → ρ.2.2 < N.s
        · rw [if_pos c, if_pos ⟨(named b o d).2, c⟩, over_call, PMF.map_comp, PMF.map_comp]
          refine congrArg (PMF.map · _) (funext fun r => congrArg (fun f => (r.1, Desk.mk f _ _)) (funext fun b' => ?_))
          by_cases q : b' = b
          · subst q; simp only [update_self, d, Option.bind_some]
          · simp only [update_of_ne q, desk]
            cases d' : ρ.1 b' with
            | none => rfl
            | some o' => exact update_of_ne (fun z : o' = o => q (once b' b o (z ▸ d') d)) ..
        · rw [if_neg c, if_neg fun z => c z.2]; exact (PMF.map_comp ..).trans (PMF.pure_map ..)
  · rintro (_ | ⟨b, A, e⟩ | ⟨b, n, x⟩) ⟨ρ, u⟩ ⟨named, once, high⟩ r hr <;> obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    · rw [mem_lawWith_pure.1 hr']; exact ⟨named, once, high⟩
    · rw [router] at hr'
      split_ifs at hr' with c
      swap; · rw [mem_lawWith_pure.1 hr']; exact ⟨named, once, high⟩
      rw [over_call, high _ le_rfl] at hr'
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr'
      have := sizes A
      have old (b' o) (q : b' ≠ b) (d : update ρ.1 b (some ⟨ρ.2.1, c.1⟩) b' = some o) := named b' o (by rwa [update_of_ne q] at d)
      refine ⟨fun b' o d => ?_, fun b' b'' o d d' => ?_, fun o l => ?_⟩ <;> dsimp only at *
      · by_cases q : b' = b
        · rw [q, update_self] at d; cases d
          exact ⟨Nat.lt_add_of_pos_right this, by rw [update_self]; exact first _ _ _ y hy⟩
        · exact ⟨(old b' o q d).1.trans_le (by omega), by rw [update_of_ne fun z => (old b' o q d).1.ne (congrArg Fin.val z)]; exact (old b' o q d).2⟩
      · by_cases q : b' = b <;> by_cases q' : b'' = b
        · rw [q, q']
        · rw [q, update_self] at d; cases d; exact (lt_irrefl _ (old b'' _ q' d').1).elim
        · rw [q', update_self] at d'; cases d'; exact (lt_irrefl _ (old b' _ q d).1).elim
        · rw [update_of_ne q] at d; rw [update_of_ne q'] at d'; exact once _ _ _ d d'
      · rw [update_of_ne fun z => by rw [z] at l; dsimp only at l; omega]; exact high o (by omega)
    · rw [router] at hr'
      cases d : ρ.1 b with
      | none => rw [d, Option.elim_none] at hr'; rw [mem_lawWith_pure.1 hr']; exact ⟨named, once, high⟩
      | some o =>
        rw [d, Option.elim_some] at hr'
        split_ifs at hr'
        swap; · rw [mem_lawWith_pure.1 hr']; exact ⟨named, once, high⟩
        rw [over_call] at hr'
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr'
        refine ⟨fun b' o' d' => ⟨(named b' o' d').1, ?_⟩, once, fun o' l => ?_⟩ <;> dsimp only at *
        · by_cases q : o' = o
          · rw [q, update_self]; exact alive _ _ _ _ (named b o d).2 y hy
          · rw [update_of_ne q]; exact (named b' o' d').2
        · rw [update_of_ne fun z : o' = o => (named b o d).1.not_ge (z ▸ l)]; exact high o' l
section Unit
variable {F : Type → Type} {shot : σ → T.Shot} {bare : {α : Type} → α → F α} {start : T.Team → T.Entries → PMF (T.Toss × (ℕ → σ))}
  {run : T.Head → ℕ → (x : T.Act) → σ → PMF (F (Option x.Ans) × σ)}
theorem unit_first (b A e) : ∀ r ∈ (T.unit pub shot bare start run (.start b A e) none).support, r.2 ≠ none := fun r hr => by
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact Option.some_ne_none _
theorem unit_alive (b n x s) (h : s ≠ none) : ∀ r ∈ (T.unit pub shot bare start run (.act b n x) s).support, r.2 ≠ none ∧ started r.2 = started s := fun r hr => by
  obtain _ | y := s
  · exact (h rfl).elim
  rw [unit] at hr
  split_ifs at hr
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨Option.some_ne_none _, rfl⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨h, rfl⟩
end Unit
theorem unit_shows {shot : σ → T.Shot} {start : T.Team → T.Entries → PMF (T.Toss × (ℕ → σ))} {run : T.Head → ℕ → (x : T.Act) → σ → PMF (x.Full × σ)} :
    T.shows (T.unit (F := T.Full) pub shot T.bareFull start run) = T.unit (F := Shows) pub shot bareShows start fun p n x z => (run p n x z).map fun r => (r.1.1, r.2) := by
  funext x s
  obtain _ | _ | _ := x <;> obtain _ | y := s <;> rw [shows, unit, unit]
  all_goals first | exact PMF.pure_map .. | exact PMF.map_comp .. | skip
  split_ifs
  · rw [PMF.map_comp, PMF.map_comp]; rfl
  · exact PMF.pure_map ..
/-- One call of the game's dispatch, under a host for its own calls. -/
theorem route_eq {τ Q : Type} {R : Q → Type} {F : Type → Type} {shot : σ → T.Shot} {bare : {α : Type} → α → F α} {start : T.Team → T.Entries → Prog Q R (T.Toss × (ℕ → σ))}
    {run : T.Team → (x : T.Act) → σ → Prog Q R (F (Option x.Ans) × σ)} {g : (y : Q) → τ → PMF (R y × τ)} {t : τ} (out : {α : Type} → F α → τ → Shows α)
    {start' : T.Team → T.Entries → PMF (T.Toss × (ℕ → σ))} {run' : T.Head → ℕ → (x : T.Act) → σ → PMF (Shows (Option x.Ans) × σ)} (x : T.Call) (s : T.Desk σ)
    (plain : ∀ {α : Type} (a : α), out (bare a) t = (a, [])) (first : ∀ A e, lawWith g (start A e) t = (start' A e).map (·, t))
    (step : ∀ b n y p z, x = .act b n y → s.blocks b = some (p, z) → n < T.size p.team → p.Allows n (shot (z n)) y →
      (lawWith g (run p.team y (z n)) t).map (fun r => (out r.1.1 r.2, r.1.2)) = run' p n y (z n))
    (rel : ∀ p n π z, ∀ r ∈ (run' p n (.release π) z).support, r.1.1 ≠ none) :
    (lawWith g (T.route N pub shot bare start run x s) t).map (fun r => (out r.1.1 r.2, r.1.2)) = onDesk N pub (T.unit pub shot bareShows start' run') x s := by
  obtain _ | ⟨b, A, e⟩ | ⟨b, n, y⟩ := x
  · rw [route, Common.lawWith_pure, PMF.pure_map, plain]; rfl
  · rw [route, onDesk]
    split_ifs
    · rw [Common.lawWith_map, first, unit, PMF.map_comp, PMF.map_comp, PMF.map_comp]
      simp only [comp_def, plain]; rfl
    · rw [Common.lawWith_pure, PMF.pure_map, plain]; rfl
  rw [route, onDesk]
  cases d : s.blocks b with
  | none => rw [if_neg fun z => z.1 rfl, Common.lawWith_pure, PMF.pure_map, plain]; rfl
  | some w =>
    obtain ⟨p, z⟩ := w
    dsimp only
    by_cases c : y.isRelease → s.releases < N.s
    swap; · rw [if_neg fun q => c q.2.2, if_neg fun q => c q.2, Common.lawWith_pure, PMF.pure_map, plain]; rfl
    rw [if_pos (And.intro (Option.some_ne_none _) c), unit]
    by_cases ok : n < T.size p.team ∧ p.Allows n (shot (z n)) y
    · rw [if_pos ⟨ok.1, ok.2, c⟩, if_pos ok, Common.lawWith_map, PMF.map_comp, PMF.map_comp, ← step b n y p z rfl d ok.1 ok.2, PMF.map_comp]
      refine bind_congr_support _ fun r hr => congrArg PMF.pure (congrArg (fun m => (out r.1.1 r.2, Desk.mk _ _ m)) ?_)
      cases y
      case release π => exact (if_pos (rel p n π _ _ (step b n _ p z rfl d ok.1 ok.2 ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩))).symm
      all_goals exact (if_neg not_false).symm
    · rw [if_neg fun q => ok ⟨q.1, q.2.1⟩, if_neg ok, Common.lawWith_pure, PMF.pure_map, plain]
      refine Eq.trans (congrArg PMF.pure ?_) (PMF.pure_map ..).symm
      rw [← d, update_eq_self, if_neg (by cases y <;> simp [Call.Released, bareShows])]; rfl
variable (N)
/-- The simulator is a router over simulated units. -/
theorem simulator_eq (sizes : ∀ A, 0 < T.size A) (κ k ball) {α : Type} (D : Prog T.Call (fun x => Shows x.Reply) α) :
    lawWith (fun x s => fixed ball (T.simulator (T.seen κ) N (Key.pub k) x s)) D {} =
      (lawWith (overUnits N k.pub (T.fakeUnit κ k ball N.L)) D ((fun _ => none, 0, 0), fun _ => none)).map fun r => (r.1, desk N r.2) := by
  rw [fakeUnit, over_desk sizes unit_first fun b n x s h r hr => (unit_alive b n x s h r hr).1]
  refine congrArg (lawWith · D _) (funext₂ fun x s => ?_)
  rw [simulator, fixed_eq_lawWith]
  refine route_eq (F := Shows) (fun r _ => r) x s (fun _ => rfl) (fun A e => ?_) (fun b n y p z _ _ _ _ => (fixed_eq_lawWith ..).symm) fun p n π z r hr => ?_
  · rw [fixed_eq_lawWith, PMF.map_comp]; exact (PMF.map_id _).symm
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact Option.some_ne_none _
theorem cost_start {K M : ℝ≥0∞} (hK : 1 ≤ K) {b A e a s} (l : a + T.size A ≤ N.a) (r) :
    Call.charge K M (.start b A e) r * (K ^ (N.a - (a + T.size A)) * M ^ (N.s - s)) ≤ K ^ (N.a - a) * M ^ (N.s - s) := by
  rw [← mul_assoc, show N.a - a = T.size A + (N.a - (a + T.size A)) by omega, pow_add]
  refine mul_le_mul_left (mul_le_mul_left ?_ _) _
  rw [Call.charge]; split_ifs
  exacts [one_le_pow₀ hK, le_rfl]
theorem cost_act {K M : ℝ≥0∞} {b n a s} {x : T.Act} (l : x.isRelease → s < N.s) (r) :
    Call.charge K M (.act b n x) r * (K ^ (N.a - a) * M ^ (N.s - if Call.Released (.act b n x) r then s + 1 else s)) ≤ K ^ (N.a - a) * M ^ (N.s - s) := by
  show (if Call.Released (.act b n x) r then M else 1) * _ ≤ _
  split_ifs with c
  · have : s < N.s := l (by cases x <;> first | rfl | exact c.elim)
    rw [show N.s - s = N.s - (s + 1) + 1 by omega, pow_succ, mul_comm, mul_assoc]
  · rw [one_mul]
/-- The charges on a path through the router. -/
theorem router_costs {α : Type} (pub : Public) {K M : ℝ≥0∞} (hK : 1 ≤ K) (hM : 1 ≤ M) (D : Prog T.Call (fun x => Shows x.Reply) α) (ρ : Names N) :
    Costs (fun (y : Σ _ : Fin N.a, T.Call) (r : Shows y.2.Reply) => y.2.charge K M r) (D.serve (T.router N pub) ρ) (K ^ (N.a - ρ.2.1) * M ^ (N.s - ρ.2.2)) ∧
    Costs (fun (y : Σ _ : Fin N.a, T.Call) (r : T.Full y.2.Reply) => y.2.charge K M r.1) (D.serve (T.fullRouter N pub) ρ) (K ^ (N.a - ρ.2.1) * M ^ (N.s - ρ.2.2)) := by
  induction D generalizing ρ with
  | ret a => exact ⟨one_le_mul (one_le_pow₀ hK) (one_le_pow₀ hM), one_le_mul (one_le_pow₀ hK) (one_le_pow₀ hM)⟩
  | draw l k ih => exact ⟨fun b _ => (ih b ρ).1, fun b _ => (ih b ρ).2⟩
  | ask x k ih =>
    obtain _ | ⟨b, A, e⟩ | ⟨b, n, x⟩ := x
    · exact ih _ ρ
    · rw [Prog.serve, Prog.serve, fullRouter, router]
      split_ifs with c
      · exact ⟨fun r => ⟨_, (ih r _).1, cost_start N hK c.2.2 r⟩, fun r => ⟨_, (ih r.1 _).2, cost_start N hK c.2.2 r.1⟩⟩
      · exact ih _ ρ
    · rw [Prog.serve, Prog.serve, fullRouter, router]
      cases ρ.1 b with
      | none => exact ih _ ρ
      | some o =>
        rw [Option.elim_some]
        split_ifs with c
        · exact ⟨fun r => ⟨_, (ih r _).1, cost_act N c r⟩, fun r => ⟨_, (ih r.1 _).2, cost_act N c r.1⟩⟩
        · exact ih _ ρ
theorem sum_started {u : Fin N.a → Option (T.Blk σ)} {o : Fin N.a} {v : Option (T.Blk σ)} {c : ℝ≥0∞} [DecidableEq (Fin N.a)] (l : started v ≤ started (u o) + c) :
    ∑ i, started (update u o v i) ≤ ∑ i, started (u i) + c := by
  rw [← add_sum_erase _ _ (mem_univ o), ← add_sum_erase _ _ (mem_univ o), update_self, sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)], add_right_comm]
  exact add_le_add_left l _
theorem full_call {h : (x : T.Call) → Option (T.Blk σ) → PMF (T.Full x.Reply × Option (T.Blk σ))} {α : Type} (o : Fin N.a) (x : T.Call) (f : Shows x.Reply → α)
    (u : Fin N.a → Option (T.Blk σ)) {y} (hy : y ∈ (lawWith (copies (Fin N.a) h) ((f <$> call (R := fun y : Σ _ : Fin N.a, T.Call => Shows y.2.Reply) ⟨o, x⟩).via
      fun y => Prod.fst <$> call (R := fun y : Σ _ : Fin N.a, T.Call => T.Full y.2.Reply) y) u).support) :
    ∃ r ∈ (h x (u o)).support, y = (f r.1.1, update u o r.2) := by
  obtain ⟨w', hw', hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw'
  refine ⟨w, hw, ((PMF.mem_support_pure_iff ..).1 hy).trans ?_⟩
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases e : j = o
  · subst e; simp only [update_self]
  · simp only [update_apply, if_neg e]
theorem sizes_le {h : (x : T.Call) → Option (T.Blk σ) → PMF (T.Full x.Reply × Option (T.Blk σ))}
    (first : ∀ b A e s, ∀ r ∈ (h (.start b A e) s).support, started r.2 ≤ started s + T.size A) (later : ∀ b n x s, ∀ r ∈ (h (.act b n x) s).support, started r.2 ≤ started s + 0)
    {α : Type} (D : Prog T.Call (fun x => Shows x.Reply) α) :
    ∀ r ∈ (lawWith (copies (Fin N.a) h) (D.serve (T.fullRouter N pub) (fun _ => none, 0, 0)) fun _ => none).support, ∑ i, started (r.2 i) ≤ N.a := by
  intro r hr
  rw [Ladder.lawWith_serve] at hr
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have := lawWith_inv (Inv := fun s : Names N × (Fin N.a → Option (T.Blk σ)) => ∑ i, started (s.2 i) ≤ s.1.2.1 ∧ s.1.2.1 ≤ N.a) (fun x s hs y' hy' => ?_) D
    ⟨by simp [started], Nat.zero_le _⟩ r' hr'
  · exact this.1.trans (Nat.cast_le.2 this.2)
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy'
  obtain _ | ⟨b, A, e⟩ | ⟨b, n, x⟩ := x
  · rwa [mem_lawWith_pure.1 hy]
  · rw [fullRouter, router] at hy
    split_ifs at hy with c
    swap; · rwa [mem_lawWith_pure.1 hy]
    obtain ⟨w, hw, rfl⟩ := full_call N _ _ _ _ hy
    exact ⟨(sum_started N (first _ _ _ _ w hw)).trans ((add_le_add_left hs.1 _).trans_eq (Nat.cast_add ..).symm), c.2.2⟩
  · rw [fullRouter, router] at hy
    cases d : s.1.1 b with
    | none => rw [d] at hy; rwa [mem_lawWith_pure.1 hy]
    | some o =>
      rw [d, Option.elim_some] at hy
      split_ifs at hy
      swap; · rwa [mem_lawWith_pure.1 hy]
      obtain ⟨w, hw, rfl⟩ := full_call N _ _ _ _ hy
      exact ⟨(sum_started N (later _ _ _ _ w hw)).trans ((add_zero _).trans_le hs.1), hs.2⟩
/-- The blocks that start hold at most `N.a` attempts. -/
theorem router_sizes {α : Type} (κ k ball) (mk : T.Marks) (D : Prog T.Call (fun x => Shows x.Reply) α) :
    ∀ r ∈ (lawWith (copies (Fin N.a) (T.realUnit κ k ball mk)) (D.serve (T.fullRouter N k.pub) (fun _ => none, 0, 0)) fun _ => none).support,
      ∑ i, started (r.2 i) ≤ N.a := by
  refine sizes_le N (fun b A e s r hr => ?_) (fun b n x s r hr => ?_) D <;> obtain _ | z := s
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact le_add_self
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact le_self_add
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact le_self_add
  · exact (unit_alive b n x _ (Option.some_ne_none _) r hr).2.trans_le le_self_add
end Glaze.Game.Joined.Test
