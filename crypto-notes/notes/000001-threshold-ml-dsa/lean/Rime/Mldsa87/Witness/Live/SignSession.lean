import Rime.Mldsa87.Witness.Live.SignToy
noncomputable section
namespace Rime.Mldsa87.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Play Plays Goes onGame plays_of wins_of fixed_lower toyScheme toyKem toyScheme_binds)
open Rime.Live.Sign (any any_mem ev ev_mem ev_pure ev_bind ev_map ev_call ev_sample ev_each ev_ite fixed_via nd_call nd_bind nd_map nd_each nd_ite all_bind all_pure mem_bind mem_ev mem_unif mem_each scale_zero modq_zero goes_lower free)
open Rime.Mldsa87.Stamped Rime.Mldsa87.Ctl
attribute [local irreducible] keyCheckOne gaussianSample cells admissible accept narrow
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n} {Qs : ℕ} {stop : Bool}
  {g : Group (setting ρ (Wd C h Qs stop))} {a : Fin ρ.n → Share (setting ρ (Wd C h Qs stop))}
theorem step_eq {W : World ρ.n} : (step : Ctl.Step (signer ρ W)) = fun g a => stepWith g a .all :=
  funext fun g => funext fun a => (same ρ _ g a).symm
theorem passes_all (hl : Rowed ρ) (u S) : Passes (hand 0 (calm ρ)) g .all (tok u S) ⟨0, 0⟩ 0 0 [] [] free u :=
  passes 0 _ g .all u S _ 0 0 [] [] (fun _ => rfl) (fun _ => by decide) (Nat.zero_le _) (fun _ _ _ => take_zero ..)
    (fun _ => low_zero _) (fun _ => narrow_calm hl.lam) fun _ => rfl
theorem bound_run (hl : Rowed ρ) (ms : List (Fin ρ.n)) (n : ms.Nodup) (S : SignerSet (setting ρ (Wd C h Qs stop))) (c : ∀ i ∈ ms, (a i).i ∈ S.1) :
    ∃ l L, Runs (T := signer ρ (Wd C h Qs stop)) (fun g a => stepWith g a .all) free (hand 0 (calm ρ)) g a (fun _ => ⟨none, none⟩) l L ∧
      (∀ y ∈ l, y.i ∈ ms) ∧ l.length = 3 * ms.length ∧ ∀ i ∈ ms, L i = ⟨some 0, some (tok 0 S, some ⟨0, 0⟩)⟩ ∧
        (∃ r n, ⟨i, .commit 0 0 S, some r, n⟩ ∈ l) ∧ ⟨i, .bind 0 0 0, some (0 : Seed), []⟩ ∈ l := by
  let v : Handler (signer ρ (Wd C h Qs stop)) := hand 0 (calm ρ)
  have z : B.take 64 (0 : Seed) = 0 := take_zero ..
  obtain ⟨L₁, r₁, e₁, -⟩ := Runs.phase (st := fun g a => stepWith g a .all) (ρ := free) (v := v) (g := g) (a := a) ms n
    (fun _ => ⟨none, none⟩) (fun _ => ⟨some 0, none⟩) (fun _ => .offer) (fun _ => some (0 : Dig)) (fun _ => [.offer])
    fun i _ => ⟨z ▸ offers v g (a i) .all free rfl none none 0, by simp⟩
  obtain ⟨L₂, r₂, e₂, -⟩ := Runs.phase (st := fun g a => stepWith g a .all) (ρ := free) (v := v) (g := g) (a := a) ms n
    L₁ (fun _ => ⟨some 0, some (tok 0 S, none)⟩) (fun _ => .commit 0 0 S) (fun _ => some (0, shown g.A (body0 ρ), 0))
    (fun _ => [.offer, .commit]) fun i hi => ⟨by
      have := commit_ok 0 (calm ρ) g (a i) .all hl free ⟨rfl, rfl⟩ 0 S none 0 fun _ => c i hi
      rw [z] at this; rw [e₁ i hi]; exact this, by simp⟩
  obtain ⟨L₃, r₃, e₃, -⟩ := Runs.phase (st := fun g a => stepWith g a .all) (ρ := free) (v := v) (g := g) (a := a) ms n
    L₂ (fun _ => ⟨some 0, some (tok 0 S, some ⟨0, 0⟩)⟩) (fun _ => .bind 0 0 0) (fun _ => some (0 : Seed)) (fun _ => [])
    fun i hi => ⟨e₂ i hi ▸ binds v g (a i) .all free 0 0 0 _ (tok 0 S) none (fun _ => rfl) (fun _ => rfl) fun _ => rfl, by simp⟩
  refine ⟨_, L₃, r₁.append (r₂.append r₃), fun m hm => ?_, by simp; omega, fun i hi => ⟨e₃ i hi,
    ⟨_, _, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨i, hi, rfl⟩))⟩,
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨i, hi, rfl⟩))⟩⟩
  simp only [List.mem_append, List.mem_map] at hm
  rcases hm with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact hi
theorem session (hl : Rowed ρ) (hs : stop = false) (ms : List (Fin ρ.n)) (n : ms.Nodup) (S : SignerSet (setting ρ (Wd C h Qs stop)))
    (c : ∀ i ∈ ms, (a i).i ∈ S.1 ∧ (a i).E = fun _ => 0) (m : Fin ρ.K) :
    ∃ l L, Runs (T := signer ρ (Wd C h Qs stop)) step free (hand 0 (calm ρ)) g a (fun _ => ⟨none, none⟩) l L ∧
      (∀ y ∈ l, y.i ∈ ms) ∧ l.length = 4 * ms.length ∧ ∀ i ∈ ms, (∃ r n, ⟨i, .commit 0 0 S, some r, n⟩ ∈ l) ∧
        ⟨i, .bind 0 0 0, some (0 : Seed), []⟩ ∈ l ∧ ∃ r n, (r m).isSome ∧ ⟨i, .sign 0 0 0 [] [], some r, n⟩ ∈ l := by
  rw [step_eq]
  obtain ⟨l, L, r, hm, hn, q⟩ := bound_run (g := g) (a := a) hl ms n S fun i hi => (c i hi).1
  obtain ⟨L', r', -, -⟩ := Runs.phase (st := fun g a => stepWith g a .all) (ρ := free) (v := hand 0 (calm ρ)) (g := g) (a := a) ms n
    L _ (fun _ => .sign 0 0 0 [] []) _ _ fun i hi =>
      ⟨(q i hi).1 ▸ sign_ok 0 (calm ρ) g (a i) .all 0 S ⟨0, 0⟩ 0 0 [] [] hl hs (passes_all hl 0 S) _, by simp⟩
  refine ⟨_, L', r.append r', fun y hy => ?_, by simp; omega, fun i hi => ⟨?_, List.mem_append_left _ (q i hi).2.2, _, _,
    (out_ok 0 (calm ρ) g (a i) 0 S ⟨0, 0⟩ 0 0 [] [] hl (c i hi).2 (by decide) m).1,
    List.mem_append_right _ (List.mem_map.2 ⟨i, hi, rfl⟩)⟩⟩
  · rcases List.mem_append.1 hy with hy | hy
    · exact hm y hy
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact hi
  · obtain ⟨x, y, e⟩ := (q i hi).2.1; exact ⟨x, y, List.mem_append_left _ e⟩
theorem stopped (hl : Rowed ρ) (hs : stop = true) (i : Fin ρ.n) (S : SignerSet (setting ρ (Wd C h Qs stop))) (c : (a i).i ∈ S.1) :
    ∃ l L, Runs (T := signer ρ (Wd C h Qs stop)) step free (hand 0 (calm ρ)) g a (fun _ => ⟨none, none⟩) l L ∧
      (∀ y ∈ l, y.i = i) ∧ l.length = 4 ∧ ⟨i, .sign 0 0 0 [] [], some fun _ => none, []⟩ ∈ l := by
  rw [step_eq]
  obtain ⟨l, L, r, hm, hn, q⟩ := bound_run (g := g) (a := a) hl [i] (by simp) S (by simpa using c)
  refine ⟨_, _, r.append (.cons ((q i (by simp)).1 ▸ sign_stops 0 (calm ρ) g (a i) .all 0 S ⟨0, 0⟩ 0 0 [] [] hs (passes_all hl 0 S) _)
    (by simp) (.nil _)), fun y hy => ?_, by simpa using hn, by simp⟩
  rcases List.mem_append.1 hy with hy | hy
  · simpa using hm y hy
  · rw [List.mem_singleton.1 hy]
end Rime.Mldsa87.Live.Sign
