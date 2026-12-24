import Refine.MoulinMajorityFull.Proof.ClaimUnsignedCoreBase
import MoulinMajority.Proof.LinkCoreSettle
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (leaves_bind leaves_map leaves_true)
open MoulinMajority.Linking.Core (hooks serve_spec leaves_mono leaves_map')
variable {G : Setup}

structure SettleOpen (c : ℕ) (a : OnlineRun G) (s : State G) (y : Response G) (s' : State G) : Prop where
  phases : s'.sessions = s.sessions
  tags : ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ τ.1 = a.party ∧ τ.2.1 = a.transcript ∧ ∃ b, y = .sent b
  clean : WaitsClean s → WaitsClean s'

theorem waitsClean_modify {s : State G} {c : ℕ} {f : OnlineRun G → OnlineRun G} (hf : ∀ x, (f x).wait = x.wait)
    (hc : WaitsClean s) : ∀ a' ∈ s.runs.modify c f, ∀ k ∈ a'.wait, ∀ r l, NoSpend (k r l) := by
  intro a' ha' k hk r l
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
  have hi' : i < s.runs.length := by simpa using hi
  rw [List.getElem_modify] at hk
  split_ifs at hk
  · rw [hf] at hk; exact hc _ (List.getElem_mem hi') k hk r l
  · exact hc _ (List.getElem_mem hi') k hk r l

theorem serve_phases (s : State G) (a : OnlineRun G) (x : Ask) (hx : ∀ key A m, x ≠ .spend key A m) :
    Leaves (fun r => r.2.runs = s.runs ∧ r.2.tags = s.tags ∧ r.2.sessions = s.sessions) (s.serve a x) := by
  cases x with
  | spend key A m => exact absurd rfl (hx key A m)
  | offsets r A mu wt => exact leaves_map' (leaves_true _) fun _ _ => ⟨rfl, rfl, rfl⟩
  | store key share => exact ⟨rfl, rfl, rfl⟩
  | report key => exact ⟨rfl, rfl, rfl⟩
  | matrix rho => exact leaves_map' (leaves_true _) fun _ _ => ⟨rfl, rfl, rfl⟩
  | weights rid ω => exact leaves_map' (leaves_true _) fun _ _ => ⟨rfl, rfl, rfl⟩

theorem settle_clean (wide : Bool → X Vals) {c : ℕ} {a : OnlineRun G} (p : PostCommit G (Option ReadyBatch)) (hp : NoSpend p) :
    ∀ s : State G, s.runs[c]? = some a → Leaves (fun r => SettleOpen c a s r.1 r.2) (State.settle (hooks wide) c p s) := by
  induction hp with
  | done b =>
    intro s h
    exact ⟨rfl, fun τ hτ => .inl hτ, fun hc => waitsClean_modify (fun _ => rfl) hc⟩
  | fail => exact fun s h => ⟨rfl, fun τ hτ => .inl hτ, id⟩
  | send m f hf _ =>
    intro s h
    have l := (List.getElem?_eq_some_iff.1 h).1
    simp only [State.settle, h, Option.elim, pure_bind, Option.getD_some]
    refine ⟨rfl, fun τ hτ => ?_, fun hc => ?_⟩
    · change τ ∈ (if a.party ∈ m.echo then _ :: s.tags else s.tags) at hτ
      split_ifs at hτ
      · rcases List.mem_cons.1 hτ with rfl | u
        · exact .inr ⟨rfl, rfl, _, rfl⟩
        · exact .inl u
      · exact .inl hτ
    · intro a' ha' k hk r l'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
      have hi' : i < s.runs.length := by simpa using hi
      rw [List.getElem_set] at hk
      split_ifs at hk
      · cases hk; exact hf r l'
      · exact hc _ (List.getElem_mem hi') k hk r l'
  | ask x k hx _ ih =>
    intro s h
    simp only [State.settle, h, Option.elim]
    exact leaves_bind (serve_phases s a x hx) fun r u => leaves_mono (ih r.1 r.2 (u.1 ▸ h)) fun r' v =>
      ⟨v.phases.trans u.2.2, fun τ hτ => (v.tags τ hτ).imp_left (u.2.1 ▸ ·), fun hc => v.clean fun b hb => hc b (u.1 ▸ hb)⟩
structure SettleOnline (c : ℕ) (a : OnlineRun G) (key : KeyInfo) (m : Bytes) (s : State G) (y : Response G) (s' : State G) : Prop where
  phases : ∃ mu, s'.sessions = (key.keyNo, a.transcript, m, mu) :: s.sessions
  tags : ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ τ.1 = a.party ∧ τ.2.1 = a.transcript ∧ ∃ b, y = .sent b
  clean : WaitsClean s → WaitsClean s'

theorem settle_signing (wide : Bool → X Vals) {c : ℕ} {a : OnlineRun G} (t : MoulinMajority.Task G) (i : Party G) (pool : ReadyBatch) (ts : List ℕ)
    (m : Bytes) : ∀ s : State G, s.runs[c]? = some a →
    Leaves (fun r => SettleOnline c a pool.key m s r.1 r.2)
      (State.settle (hooks wide) c ((fun _ => none) <$> signing t i pool ts m) s) := by
  intro s h
  obtain ⟨rest, e, hr'⟩ := signing_form t i pool ts m
  rw [e]
  show Leaves _ (State.settle (hooks wide) c (.ask (.spend pool.key pool.A m) fun mu => (fun _ => none) <$> rest mu) s)
  simp only [State.settle, h, Option.elim]
  refine leaves_bind (p := s.serve a (.spend pool.key pool.A m))
    (P := fun r => r.2 = { s with sessions := (pool.key.keyNo, a.transcript, m, r.1) :: s.sessions }) (leaves_map' (leaves_true _) fun _ _ => rfl)
    fun r hr => ?_
  have h1 : r.2.runs[c]? = some a := by rw [hr]; exact h
  refine leaves_mono (settle_clean wide _ (NoSpend.map _ (hr' r.1)) r.2 h1) fun r' v => ?_
  refine ⟨⟨r.1, by rw [v.phases, hr]⟩, fun τ hτ => ?_, fun hc => v.clean ?_⟩
  · have u := v.tags τ hτ; rw [hr] at u; exact u
  · rw [hr]; exact hc
end Refine.MoulinMajorityFull
