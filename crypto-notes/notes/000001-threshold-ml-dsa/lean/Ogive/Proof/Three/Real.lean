import Ogive.Proof.Three.RealMoves
import Ogive.Proof.Three.BaseHop
import Ogive.Proof.Three.TidyShapeBase
/-! # The real game is the clerk on the plain vault -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Common Common.Hop Three.Front AllLive.Proof
open Function hiding eval
open scoped ENNReal
namespace RealStep
variable {Γ : Setting} {α : Type} {g : Table Γ} {a : Rho × Mat} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ} {σ : State Γ}

theorem good_move (h : Rel g a x₀ β e σ) (m : Move Γ) (nd : ¬ Draws m) : Good g a x₀ (eval (ora g) (Three.answer a x₀ m σ))
    (onHost (vaultOn a x₀ g) (Clerk.answer m (stripS σ)) (β, e)) := by
  have at' {γ : Type} {i} {L : Keeper Γ → Three.Code Γ (γ × Keeper Γ)} {R : Clerk.Desk Γ → Clerk.Code Γ (γ × Clerk.Desk Γ)}
      (f : Fits g a x₀ σ i (eval (ora g) (L (σ.keepers i))) (onHost (vaultOn a x₀ g) (R (strip (σ.keepers i))) (β, e))) :
      Good g a x₀ (eval (ora g) (σ.at i L)) (onHost (vaultOn a x₀ g) ((stripS σ).at i R) (β, e)) := by
    rw [State.at, Clerk.State.at, eval_map, on_map]; exact good_at f
  cases m with
  | pool | toss => exact absurd trivial nd
  | deal => exact good_deal h _
  | keep => exact good_keep h ..
  | list => exact good_list h ..
  | commit => simp only [Three.answer, Clerk.answer]; exact at' (fits_commit h ..)
  | «open» => simp only [Three.answer, Clerk.answer]; exact at' (fits_open h ..)
  | take => simp only [Three.answer, Clerk.answer]; exact at' (fits_take h ..)
  | reclaim => simp only [Three.answer, Clerk.answer]; exact at' (fits_reclaim h ..)
  | score i d r =>
    simp only [Three.answer, Clerk.answer]
    cases k : σ.key with
    | some s => simp only [Option.elim_some]; exact at' (fits_score h i d r k)
    | none =>
      obtain ⟨x, y⟩ := good_keyless h k i d
      simp only [Clerk.State.at, on_map, Clerk.score, on_orElse, on_optionBind, on_need, show (stripS σ).keepers i = strip (σ.keepers i) from rfl, y]; exact x
  | release i d n told =>
    simp only [Three.answer, Clerk.answer]
    cases k : σ.key with
    | some s => simp only [Option.elim_some]; exact at' (fits_release h i d n told k)
    | none =>
      obtain ⟨x, y⟩ := good_keyless h k i d
      simp only [Clerk.State.at, on_map, Clerk.release, on_orElse, on_optionBind, on_need, show (stripS σ).keepers i = strip (σ.keepers i) from rfl, y]; exact x
theorem answer_dead' (m : Move Γ) (d : Dead σ) : Leaves (fun r => Dead r.2) (Three.answer a x₀ m σ) := by
  have at' {β : Type} (i) (step : Keeper Γ → Three.Code Γ (β × Keeper Γ)) : Leaves (fun r => Dead r.2) (σ.at i step) := leaves_map' _ fun _ => d
  cases m <;> simp only [Three.answer, d.1, d.2, if_true, Option.elim_none, Option.isSome_none, Bool.false_eq_true, false_and, if_false]
  case deal | pool | score | release | list => exact d
  case toss => cases (σ.making _).filter _; exacts [d, leaves_map' _ fun _ => ⟨rfl, rfl⟩]
  case keep => refine leaves_ret' ?_; split <;> [split_ifs; skip] <;> first | exact d | exact ⟨rfl, rfl⟩
  all_goals exact at' _ _
abbrev Right (Γ : Setting) := Clerk.State Γ × All Γ
def hostR (x : Ora .three Γ ⊕ Move Γ) (t : Right Γ) : L Γ (Reply Γ x × Right Γ) := (fun r => (r.1.1, r.1.2, r.2)) <$> (Clerk.host x t.1).serve (host v₀) t.2
variable (g) in
def Both' (s : Left Γ) (t : Right Γ) : Prop := ∃ β e, t = (stripS s.2.2, s.1, s.2.1, β, e, W0) ∧ Rel g s.1 s.2.1 β e s.2.2
theorem worth_good {ρ : Type} {F F'} (w : Worth (ρ := ρ) (fun s : Left Γ => Dead s.2.2) (fun t : Right Γ => Won v₀ t.2) (Both' g) F F') {L R} (h : Good g a x₀ L R) :
    F (L.1, a, x₀, L.2) ≤ F' (R.1.1, R.1.2, a, x₀, R.2.1, R.2.2, W0) := by
  rcases h with h | h | ⟨x, y, z⟩
  · rw [w.lost _ _ h]; exact zero_le
  · rw [w.won _ _ ⟨h, rfl⟩]; exact w.le_one _
  · rw [x]; exact w.rel _ _ _ ⟨_, _, by rw [y], z⟩
theorem fixed_up (p : Three.Code Γ α) : fixed g (up p) = fixed (ora g) p := fixed_via g (r := fun z => cell (.ora z)) (fun _ => noDraw_call _) p
theorem step_le (x : Ora .three Γ ⊕ Move Γ) (s : Left Γ) (t : Right Γ) (F F') (h : Both' g s t)
    (w : Worth (fun s : Left Γ => Dead s.2.2) (fun t : Right Γ => Won v₀ t.2) (Both' g) F F') : avg (fixed g (host₁ x s)) F ≤ avg (fixed g (hostR x t)) F' := by
  obtain ⟨a, x₀, σ⟩ := s
  obtain ⟨β, e, rfl, h⟩ := h
  dsimp only at h ⊢
  rcases x with z | m
  · obtain ⟨l, y, rel⟩ := good_ora h z
    rw [hostR, fixed_map, fixed_clerk _ _ _ _ _ (p := Clerk.host (.inl z) (stripS σ)) (noDraw_map _ (noDraw_call _)), show host₁ (.inl z) (a, x₀, σ) = up ((·, a, x₀, σ) <$> z.answer) from rfl, fixed_up,
      fixed_eval _ (noDraw_map _ (noDraw_answer z)), PMF.pure_map, avg_pure, avg_pure, Clerk.host, on_map, on_ask, y, eval_map]
    exact w.rel _ _ _ ⟨_, _, rfl, rel⟩
  by_cases d : Draws m
  swap
  · have : host₁ (.inr m) (a, x₀, σ) = up ((fun r => (r.1, a, x₀, r.2)) <$> Three.answer a x₀ m σ) := by cases m <;> first | rfl | exact absurd trivial d
    rw [this, hostR, fixed_map, Clerk.host, fixed_clerk _ _ _ _ _ (noDraw_clerk m (fun _ _ _ c => d (c ▸ trivial)) _), fixed_up,
      fixed_eval _ (noDraw_map _ (noDraw_move m d)), PMF.pure_map, avg_pure, avg_pure, eval_map]
    exact worth_good w (good_move h m d)
  cases m with
  | pool S J J' =>
    show avg (fixed g (up ((fun r => (r.1, a, x₀, r.2)) <$> Three.answer a x₀ (.pool S J J') σ))) F ≤ _
    simp only [hostR, Clerk.host, Three.answer, Clerk.answer, show (stripS σ).keyed = σ.key.isSome from rfl]
    split_ifs with c
    · refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun pid _ => (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)) (avg_bind ..).symm)
      exact w.rel _ _ _ ⟨β, e, by simp only [stripS], rel_pool h c.1 pid ⟨S, J, J', none⟩ rfl⟩
    · exact (avg_pure ..).trans_le ((w.rel _ _ _ ⟨β, e, rfl, h⟩).trans_eq (avg_pure ..).symm)
  | toss pid named =>
    rw [hostR, fixed_map, Clerk.host, fixed_clerk _ _ _ _ _ (noDraw_clerk _ (fun _ _ _ c => by cases c) _), PMF.pure_map, avg_pure]
    simp only [host₁, Clerk.answer, show (stripS σ).making = σ.making from rfl, show (stripS σ).attempts = σ.attempts from rfl]
    cases c : (σ.making pid).filter _ with
    | none => exact (avg_pure ..).trans_le (w.rel _ _ _ ⟨β, e, rfl, h⟩)
    | some P =>
      obtain ⟨hP, c⟩ := Option.filter_eq_some_iff.1 c
      simp only [Option.elim_some, on_map, on_ask, vault_fine _ _ _ _ _ _ h.fine, step, eval_map, eval_sec, plainAns]
      exact (avg_pure ..).trans_le (w.rel _ _ _ ⟨_, e, by simp only [stripS, tossed], good_toss h named hP (Option.isNone_iff_eq_none.1 (of_decide_eq_true c).1)⟩)
  | _ => exact d.elim
theorem unopened_iff (h : Rel g a x₀ β e σ) (msg) : Unopened σ.log msg ↔ Unopened' β msg := by
  refine not_congr ⟨fun ⟨⟨i, d, r⟩, x, y, z⟩ => ?_, fun ⟨i, d, l, x, y, z⟩ => ⟨⟨i, d, l.more⟩, (h.log ..).2 ⟨l, x, rfl⟩, y, fun q u => ?_⟩⟩
  · obtain ⟨l, x', rfl⟩ := (h.log ..).1 x
    exact ⟨i, d, l, x', y, fun q u => (h.log ..).1 (z q u)⟩
  · exact (h.log ..).2 (z q u)
theorem last_le (o : Forgery) (s : Left Γ) (t : Right Γ) (h : Both' g s t) : fixed g (up (last₀ o s)) true ≤ fixed g (final v₀ o t.2) true := by
  obtain ⟨a, x₀, σ⟩ := s
  obtain ⟨β, e, rfl, h⟩ := h
  rw [final, fixed_map, show v₀.mode = .plain from rfl, fixed_calm g a.2 (calm_verdict ..), PMF.pure_map, fixed_up, last₀, verdict, if_neg h.fine.1, if_neg h.fine.2]
  dsimp only
  rcases h.key with ⟨n, n', -⟩ | ⟨r, n', n, c, -⟩ <;> rw [show σ.key = _ from n, n']
  · exact le_of_eq rfl
  · rw [Option.elim_some, Option.elim_some, fixed_eval _ (noDraw_wins (f := .three) Unopened (.of a (vector a.2 (allOf r x₀))) σ.log o), eval_wins]
    simp only [eval_open', eval_bind, eval_pure, unopened_iff h, c, true_and, show v₀.mode = .plain from rfl, if_true, le_refl]
theorem rel_start : Rel g a x₀ .start .start (State.start : State Γ) :=
  ⟨⟨id, id⟩, .inl ⟨rfl, rfl, rfl⟩, fun _ => rfl, nofun, fun _ _ _ => ⟨nofun, nofun⟩, nofun, nofun, fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨nofun, nofun, nofun, nofun⟩⟩
end RealStep
open RealStep in
theorem splits : Splits := fun Γ 𝒜 => by
  refine (toss_cell 𝒜).trans ?_
  rw [vaultGame, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (lazy_le (Cell.law false) _ (play start (host v₀) (final v₀) (clerk 𝒜)) (pure false) 1 0 fun g => ?_).trans (by simp [lazy_pure]; rfl)
  rw [one_mul, add_zero]
  refine le_trans ?_ le_self_add
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => ?_) (bind_true ..).symm)
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun x _ => ?_) (bind_true ..).symm)
  have e : (clerk 𝒜 a).serve (host v₀) (first a x) >>= (fun r => final v₀ r.1 r.2) =
      (𝒜 a).serve hostR (Clerk.start, first a x) >>= fun r => final v₀ r.1 r.2.2 := by
    rw [clerk, serve_map, serve_serve_pair]; simp only [bind_map_left, Functor.map_map]; rfl
  show fixed g ((𝒜 a).serve host₁ (a, x, State.start) >>= fun r => RealStep.up (last₀ r.1 r.2)) true ≤
    fixed g ((clerk 𝒜 a).serve (host v₀) (first a x) >>= fun r => final v₀ r.1 r.2) true
  rw [e, fixed_run g host₁ fun o s => RealStep.up (last₀ o s), fixed_run g hostR fun o t => final v₀ o t.2]
  refine val_sim (fun s : Left Γ => Dead s.2.2) (fun t : Right Γ => Won v₀ t.2) (Both' g) (fun _ _ => PMF.coe_le_one _ _) (fun x s d => leaves_fixed g ?_)
    (fun o s d => by rw [last₀, d.2]; exact (PMF.pure_apply false true).trans (if_neg nofun)) (fun x t d => leaves_fixed g ?_) (fun o t d => by rw [final_won _ _ d]; exact (PMF.pure_apply true true).trans (if_pos rfl))
    (fun o s t h _ _ => last_le o s t h) (fun x s t F F' h _ _ w => step_le x s t F F' h w) _ _ _ ⟨_, _, rfl, rel_start⟩
  · obtain ⟨a, x₀, σ⟩ := s
    rcases x with z | m
    · exact lv_via (p := host₀ (.inl z) (a, x₀, σ)) (leaves_map' _ fun _ => d) _
    · have other : Leaves (fun r => Dead r.2.2.2) (RealStep.up (host₀ (.inr m) (a, x₀, σ))) := lv_via (p := host₀ (.inr m) (a, x₀, σ)) (leaves_then (answer_dead' m d) fun _ h => leaves_ret' h) _
      cases m with
      | toss => simp only [host₁]; cases (σ.making _).filter _; exacts [d, leaves_map' _ fun _ => by simpa only [Dead, tossed] using d]
      | _ => exact other
  · exact leaves_then (leaves_serve' (B := Won v₀) _ (fun x s w => by rw [host_dead _ _ (not_fine_of_won w)]; exact w) _ _ d) fun _ h => h
end Ogive.Three.Proof
