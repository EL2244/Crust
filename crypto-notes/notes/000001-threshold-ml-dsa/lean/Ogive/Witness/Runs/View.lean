import Ogive.Witness.Runs.Own
import Ogive.Witness.Runs.Picks
/-! # Three keepers in one view, and the game with and without u in the set -/
noncomputable section
namespace Ogive.Witness.Runs
open Classical Common Common.Hop Function Three
open Finset hiding image
open Rime.Live.Sign (ev ev_map ev_pure ev_mem mem_unif)
open Shared.Games.Lifted.OneH.Live (Path path_map)
open Shared.Games.Roster.Core.Wit
open Three.Adaptive (party alone)
variable {π : Plan} {S : Three.Seats π.Γ}

structure View (π : Plan) where
  (dealt : Bool) (making : Hash → Option (Making π.Γ)) (attempts : ℕ) (ks : Fin 3 → Three.Keeper π.Γ) (log : List (Entry .three π.Γ))
/-- The step of the game for a request, on the keeper k of its party. -/
def solo (m : Move π.Γ) (k : Three.Keeper π.Γ) : Three.Code π.Γ (m.Reply × Three.Keeper π.Γ × List (Entry .three π.Γ)) :=
  (fun r => (r.1, r.2.keepers (party m), r.2.log)) <$> answer 0 none m ⟨true, some 0, fun _ => none, 0, fun _ => k, []⟩
variable (S) in
def pool (p : Fin 3) (next used : ℕ) : Three.Pool π.Γ := ⟨S, p, 0, 16, next, 16, used, 0, 0⟩
variable (S) in
inductive Does : Rel (Three.Reply π.Γ) (View π)
  | ora (z v) : Does (.inl z) v (ev zeros z.answer, v)
  | deal {mk n ks log} : Does (.inr (.deal 0)) ⟨false, mk, n, ks, log⟩ (some 0, ⟨true, mk, n, ks, log⟩)
  | pool (pid) {mk n ks log} (h : mk pid = none) :
    Does (.inr (.pool S 16 16)) ⟨true, mk, n, ks, log⟩ (some pid, ⟨true, update mk pid (some ⟨S, 16, 16, none⟩), n, ks, log⟩)
  | toss {pid mk n ks log} (h : mk pid = some ⟨S, 16, 16, none⟩) (c : n + 16 ≤ π.cap) :
    Does (.inr (.toss pid ⟨0, 0⟩)) ⟨true, mk, n, ks, log⟩ (some 0, ⟨true, update mk pid (some ⟨S, 16, 16, some (0, ⟨0, 0⟩)⟩), n + 16, ks, log⟩)
  | keep (p) {pid mk n ks log} (h : mk pid = some ⟨S, 16, 16, some (0, ⟨0, 0⟩)⟩) :
    Does (.inr (.keep (S p) pid)) ⟨true, mk, n, ks, log⟩ ((), ⟨true, mk, n, update ks p ((ks p).keep pid (pool S p 0 0)), log⟩)
  | ask (m p) {mk n ks log y k l} (hm : Asks m) (i : party m = S p) (sits : Sits S p (ks p)) (e : ev zeros (solo m (ks p)) = (y, k, l))
    (own : ∀ x ∈ l, x.i = S p) : Does (.inr m) ⟨true, mk, n, ks, log⟩ (y, ⟨true, mk, n, update ks p k, l ++ log⟩)

abbrev Whole (π : Plan) := (Rho × Mat) × Option Pair × State π.Γ
def host : (x : Ora .three π.Γ ⊕ Move π.Γ) → Whole π → Three.Code π.Γ (Three.Reply π.Γ x × Whole π)
  | .inl z, σ => (·, σ) <$> z.answer
  | .inr m, (a, x, σ) => (fun r => (r.1, a, x, r.2)) <$> answer a x m σ
abbrev Answers : Rel (Three.Reply π.Γ) (Whole π) := fun x s r => Path zeros (host x s) r
variable (S) in
def seats (ks : Fin 3 → Three.Keeper π.Γ) (i : Fin π.N) : Three.Keeper π.Γ := if i = π.u then .empty else extend S ks (fun _ => .empty) i
variable (S) in
def View.game (v : View π) : Whole π :=
  (0, some 0, ⟨v.dealt, if v.dealt then some 0 else none, v.making, v.attempts, seats S v.ks, v.log.filter (·.i ≠ π.u)⟩)
theorem path_ev {α : Type} {f : Form} {p : Ogive.Code f π.Γ α} {a} (e : ev zeros p = a) : Path zeros p a := path_iff.2 (e ▸ ev_mem zeros p)
theorem local_step {m : Move π.Γ} (hm : Asks m) (x mk n ks log) : ev zeros (answer 0 x m ⟨true, some 0, mk, n, ks, log⟩) =
    let r := ev zeros (solo m (ks (party m))); (r.1, ⟨true, some 0, mk, n, update ks (party m) r.2.1, r.2.2 ++ log⟩) := by
  cases m with
  | list i r =>
    simp only [solo, answer, ev_map, ev_orElse, ev_oBind, ev_need, Option.bind_some, party]
    rcases ev zeros (Three.list (ks i) _ r).run with _ | _ <;> simp
  | commit | «open» | take | score | release | reclaim => simp only [solo, answer, State.at, ev_map, party, update_self, Option.elim_some, List.nil_append]
  | _ => exact hm.elim
variable (hS : Seated .three S) (key : π.ρ.Passes 0)
include hS
theorem seats_at {p} (h : S p ≠ π.u) (ks) : seats S ks (S p) = ks p := by rw [seats, if_neg h, hS.injective.extend_apply]
theorem seats_update (p ks k) : seats S (update ks p k) = if S p = π.u then seats S ks else update (seats S ks) (S p) k := by
  funext i
  by_cases c : i = S p
  · subst c; split_ifs with h
    · simp [seats, h]
    · rw [seats_at hS h, update_self, update_self]
  · rw [show (if S p = π.u then seats S ks else update (seats S ks) (S p) k) i = seats S ks i from by split_ifs; exacts [rfl, update_of_ne c ..]]
    refine if_congr Iff.rfl rfl ?_
    by_cases e : ∃ q, S q = i
    · obtain ⟨q, rfl⟩ := e
      rw [hS.injective.extend_apply, hS.injective.extend_apply, update_of_ne fun e => c (congrArg S e)]
    · rw [extend_apply' _ _ _ e, extend_apply' _ _ _ e]
/-- The request addresses u. -/
def ForU : Ora .three π.Γ ⊕ Move π.Γ → Prop | .inl _ => False | .inr (.keep i _) => i = π.u | .inr m => Asks m ∧ party m = π.u
omit hS in
theorem forU_ask {m : Move π.Γ} (hm : Asks m) : ForU (.inr m) ↔ party m = π.u := by
  cases m <;> first | exact hm.elim | exact and_iff_right trivial
include key
theorem passes {x v r} (h : Does S x v r) (n : ¬ ForU x) : Answers x (v.game S) (r.1, r.2.game S) := by
  cases h with
  | ora z v => exact path_map (path_ev rfl)
  | deal =>
    have c : Checked (Γ := π.Γ) 0 := fun S _ g => by simpa [triple] using key
    exact path_map_iff.2 ⟨_, rfl, by simp [View.game, Option.filter, c, image_zero']⟩
  | pool pid h =>
    refine path_map_iff.2 ⟨(some pid, _), ?_, rfl⟩
    rw [answer, if_pos ⟨rfl, hS, by decide⟩]
    exact path_map_iff.2 ⟨pid, ⟨_, mem_unif _, rfl⟩, by simp only [h]; rfl⟩
  | toss h c =>
    refine path_map_iff.2 ⟨(some 0, _), ?_, rfl⟩
    simp only [answer, h, Option.filter, Option.isNone_none, c, and_self, decide_true, if_true, Option.elim_some]
    exact path_map_iff.2 ⟨0, ⟨_, mem_unif _, rfl⟩, rfl⟩
  | keep p h =>
    have c : S p ≠ π.u ∧ ∃ q, S q = S p := ⟨n, p, rfl⟩
    refine path_map_iff.2 ⟨_, rfl, ?_⟩
    simp only [h, dif_pos c, show c.2.choose = p from hS.injective c.2.choose_spec, View.game, seats_update hS, if_neg c.1, seats_at hS c.1, pool]
  | ask m p hm i _ e own =>
    have c : S p ≠ π.u := fun c => n ((forU_ask hm).2 (i.trans c))
    refine path_map_iff.2 ⟨_, path_ev (local_step hm ..), ?_⟩
    simp only [i, seats_at hS c, e, View.game, seats_update hS, if_neg c, List.filter_append, if_true]
    rw [List.filter_eq_self.2 fun x hx => decide_eq_true ((own x hx).trans_ne c)]
theorem direct (out : ∀ p, S p ≠ π.u) (x v r) (h : Does S x v r) : Answers x (v.game S) (r.1, r.2.game S) := passes hS key h fun n => by
  cases h with
  | keep p => exact out p n
  | ask m p hm i => exact out p (i ▸ (forU_ask hm).1 n)
  | ora => exact n
  | _ => exact n.1
omit hS key in
theorem act_ask {m : Move π.Γ} (hm : Asks m) (a k) : act a (.inr m) k = if party m = π.u then
    (fun r => (r.1, { k with keeper := r.2.1 })) <$> within known (alone a k.key k.keeper m) () else (·, k) <$> .lift (send m) := by
  cases m <;> first | exact hm.elim | rfl
def View.held (p : Fin 3) (v : View π) : Held π.Γ := ⟨if v.dealt then some 0 else none, v.making, v.ks p⟩
theorem acted {p₀} (e₀ : S p₀ = π.u) (x v r) (h : Does S x v r) :
    Gets Answers (act 0 x (v.held p₀)) (v.game S) (r.1, r.2.held p₀) (r.2.game S) := by
  have down := passes hS key h
  have at₀ {p} : S p = π.u ↔ p = p₀ := e₀ ▸ hS.injective.eq_iff
  cases h with
  | ora z v => exact .map _ (.lift (.call (down id)))
  | deal =>
    have z : update (0 : Fin π.N → Pair) π.u (Ogive.Adaptive.standIn 0) = 0 := by
      rw [show Ogive.Adaptive.standIn 0 = 0 from Prod.ext rfl (funext fun i => by simp [Ogive.Adaptive.standIn, centred])]; exact update_eq_self ..
    rw [act]; exact .map' (.mk (.call (down (·.1)))) (by rw [z]; rfl)
  | pool => rw [act]; exact .map' (.mk (.call (down (·.1)))) (by simp only [View.held])
  | toss h c => rw [act]; exact .map' (.mk (.call (down (·.1)))) (by simp only [View.held, h]; rfl)
  | @keep p pid mk n ks log h =>
    rw [act]
    split_ifs with c
    · obtain rfl := at₀.1 c
      have c' : ∃ q, S q = π.u := ⟨p, c⟩
      simp only [View.game, seats_update hS, if_pos c]
      refine .pure' (congrArg (Prod.mk ()) ?_)
      simp only [View.held, h, Adaptive.keep, dif_pos c', show c'.choose = p from at₀.1 c'.choose_spec, update_self, Adaptive.mine, Pi.zero_apply, ite_self]
      rfl
    · exact .map' (.lift (.call (down c))) (by simp only [View.held, update_of_ne (Ne.symm fun e => c (at₀.2 e))])
  | @ask m p mk n ks log y k l hm i sits e own =>
    rw [act_ask hm]
    split_ifs with c
    · obtain rfl := at₀.1 (i ▸ c)
      have run := gets_known (h := Answers) (s := View.game S ⟨true, mk, n, ks, log⟩) (fun z => path_map (path_ev rfl)) (own_alone hS e₀ sits 0 0 hm c)
      rw [show alone 0 (some 0) (ks p) m = solo m (ks p) from by rw [solo, c]; rfl, e] at run
      have z : l.filter (·.i ≠ π.u) = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [own x hx, e₀]
      simp only [View.game, seats_update hS, if_pos e₀, List.filter_append, z, List.nil_append, View.held, update_self]
      rw [show alone 0 (if True then some 0 else none) (ks p) m = solo m (ks p) from by rw [solo, c]; rfl]
      exact .map _ run
    · exact .map' (.lift (.call (down fun n => c ((forU_ask hm).1 n)))) (by simp only [View.held, update_of_ne (Ne.symm fun e => c (i.trans (at₀.2 e)))])
omit hS key in
theorem chance_of {G : Goal .three π.Γ} {𝒜 : Three.Adversary π.Γ} {v : View π} (d : v.dealt = true) (w : Walk Answers (𝒜 0) (0, some 0, .start) (([], π.sig .three), v.game S))
    (win : G (v.log.filter (·.i ≠ π.u)) []) : 0 < (game G).chance 𝒜 := by
  have e : game (Γ := π.Γ) G = .on Ora.law (do let a ← sample (unif (Rho × Mat)); let x ← sample π.Γ.D.piece; pure (a, a, x, (State.start : State π.Γ))) host
      fun o s => s.2.2.key.elim (pure false) fun k => wins G (.of s.1 (vector s.1.2 k)) s.2.2.log o := by
    unfold game; congr 1; funext x s; rcases x with z | x <;> rfl
  rw [e]
  refine chance_pos zeros_mem ⟨(0, 0, some 0, .start), _, ⟨_, mem_unif _, _, π.δ.piece, rfl⟩, w.path,
    AllLive.Witness.path_true ?_⟩
  simp only [View.game, d, if_true, Option.elim_some, Prod.snd_zero, show vector (Γ := π.Γ) 0 0 = 0 from by simp [vector, image_zero']]
  exact signed win
end Ogive.Witness.Runs
