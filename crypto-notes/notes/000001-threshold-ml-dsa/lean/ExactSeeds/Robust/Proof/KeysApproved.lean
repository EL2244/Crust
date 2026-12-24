import ExactSeeds.Robust.Proof.Rules
import ExactSeeds.Robust.Statement.Keys
/-! Approvals under each of many keys. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open ExactSeeds.Proof (leaves_mono leaves_serve leaves_then leaves_bind leaves_all)

theorem keysApproved : Keys.Approved := fun H e Γ ρ C cap _ B V hC => by
  let I (ks : List (Keys.KeyRec Γ ρ)) : Prop := ∀ y ∈ ks, Core C (hintOf H (y.a, image y.a.2 y.s)) y.st
  have set {ks k y} (i : I ks) (h : Core C (hintOf H (y.a, image y.a.2 y.s)) y.st) : I (ks.set k y) := fun z hz =>
    (List.mem_or_eq_of_mem_set hz).elim (i z) fun c => c ▸ h
  refine leaves_mono (leaves_serve (I := I) (fun x ks i => ?_) B (by simp [I])) fun _ i y hy _ hm => (i y hy).settles.signed hm
  rcases x with y | x
  · exact y.elim
  cases x with
  | generate => exact leaves_then fun a => leaves_then fun s z hz =>
      (List.mem_append.1 hz).elim (i z) fun c => by rw [List.mem_singleton.1 c]; exact .start V hC _
  | spoil k =>
    simp only [Keys.own]; split
    · next h => have := i _ (List.mem_of_getElem? h); exact set i this
    · exact i
  | store k =>
    simp only [Keys.own]; split
    · next h => have := i _ (List.mem_of_getElem? h); exact set i this
    · exact i
  | under k x =>
    simp only [Keys.own]; split
    · next a s st h =>
      have c := i _ (List.mem_of_getElem? h)
      dsimp only at c
      have k' := core_host (cap := cap) (up := fun y => call (R := (World.plain H e).R) y) (hash := (World.plain H e).hash) (H := H)
        (pk := (a, image a.2 s)) (val := trueValues Γ.N ρ Γ.σ a.2 s) V hC (fun _ => rfl) (.inr x) st c
      generalize host Γ ρ C cap _ _ _ _ _ st = p at k' ⊢
      exact leaves_bind k' fun r c' => set (y := ⟨a, s, some true, r.2⟩) i c'
    · exact i
end ExactSeeds.Robust.Proof
