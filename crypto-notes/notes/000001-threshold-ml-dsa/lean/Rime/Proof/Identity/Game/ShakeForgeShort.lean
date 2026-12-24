import Rime.Proof.Identity.Game.ShakeFlat
import Rime.Proof.Shake.Forge
open Rime.Keygen Rime.Shake.Forge
noncomputable section
namespace Rime.Shake.Identity.Forging
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell Rime.Tool Rime.Shake.Forge
variable {G : Setting} {T : Signer G}
theorem short_round : (context "round").length < 256 := by simp [context, ascii]
theorem short_certify : (context "certify").length < 256 := by simp [context, ascii]
def Short (s : Now T) : Prop := ∀ f ∈ s.2.forged, f.2.1.1.length < 256
theorem seals_short (p : Description G) (r) : Gives Any (seals (T := T) p r) fun l => ∀ f ∈ l, f.2.1.1.length < 256 :=
  gives_then fun _ => gives_then fun _ => gives_then fun _ =>
    gives_mapM (P := fun f : Forged G => f.2.1.1.length < 256) (fun _ => gives_then fun _ => gives_pure short_certify) _
theorem brought_short (s : Rime.State T) (x) : Gives Any (brought s x) fun l => ∀ f ∈ l, f.2.1.1.length < 256 := by
  unfold brought
  split
  · split
    · exact gives_mapM (P := fun f : Forged G => f.2.1.1.length < 256) (fun _ => gives_then fun _ => gives_then fun _ => gives_pure short_round) _
    · exact gives_pure nofun
  · cases s.description with
    | none => exact gives_pure nofun
    | some p => exact seals_short p _
  · split
    · exact gives_then fun _ => gives_then fun _ => gives_then fun _ => gives_pure fun f m => by
        rw [List.mem_singleton.1 m]; exact short_certify
    · exact gives_pure nofun
  · exact gives_pure nofun
theorem spot_short {s : Now T} {o : Option (List (Forged G))} {f} (h : ∀ l ∈ o, ∀ f ∈ l, f.2.1.1.length < 256)
    (e : Shell.spot s o = some f) : f.2.1.1.length < 256 := by
  have m := List.mem_of_find?_eq_some e
  cases o with
  | none => exact nomatch m
  | some l => exact h l rfl f m
theorem work_forged (x : Call T) (s : Now T) : Forge.Ends Any (work' x s) fun r => r.2.2.forged = s.2.forged := by
  cases x with
  | start i => exact Ends.map (ends_all fun r => by dsimp only; split <;> rfl)
  | step m r =>
    rw [work']
    split
    · exact ends_then fun _ => ends_then fun _ => ends_then fun _ => rfl
    · exact rfl
  | away i y =>
    rw [work']
    split_ifs
    · exact ends_then fun _ => ends_then fun _ => rfl
    · exact rfl
  | _ => exact Ends.map (ends_all fun _ => rfl)
theorem serve_short (x : Call T) (s : Now T) (h : Short s) : Forge.Ends Any (Shell.serve x s) fun r => Short r.2 := by
  rw [Shell.serve]
  split_ifs
  · exact Ends.map (ends_all fun _ => h)
  · refine Ends.bind (brought_short s.1 x).viaAny.viaAny fun o u => ?_
    split
    · rename_i f e
      exact Ends.map (ends_all fun _ f' d => Option.some.inj d ▸ spot_short u e)
    · exact (work_forged x s).mono fun r e f m => h f (e ▸ m)
theorem found_short (f : Forgery G) (s : Now T) (h : Short s) : Forge.Ends Any (Shell.found f s) fun o => ∀ y ∈ o, y.2.1.1.length < 256 := by
  unfold Shell.found
  cases e : s.2.forged with
  | some y => exact fun z d => Option.some.inj d ▸ h y e
  | none =>
    refine Ends.map (Ends.mono (P := fun o => ∀ l ∈ o, ∀ y ∈ l, y.2.1.1.length < 256) (Ends.viaAny ?_) fun o u y d => spot_short u d)
    cases s.1.description with
    | none => exact gives_pure nofun
    | some p => exact seals_short p _

variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (Tm W₀ lab σ)) (use : Bool)
def before (m : ℕ) : (c : Shell.Sg (Gm W₀ lab σ) ⊕ (chain C use).Z) → Prog (Shell.Sg (Gm W₀ lab σ) ⊕ (chain C use).Z)
    (Two (Signing (marks lab σ) (HonestParty (Gm W₀ lab σ))) (chain C use).V) (Two (Signing (marks lab σ) (HonestParty (Gm W₀ lab σ))) (chain C use).V c)
  | .inr (.inr (.inr (.inr (.inr z)))) => (Identity.fresh m z).via fun z => call (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr z)))))
  | c => call c
theorem via_routed (m : ℕ) (p : Prog _ (Two (Signing (marks lab σ) (HonestParty (Gm W₀ lab σ))) (chain C use).V) α) :
    p.via (routed C use m) = (p.via (before C use m)).via (route C use) := by
  refine Eq.trans (congrArg (Prog.via · p) (funext fun c => ?_)) (Swing.via_via ..).symm
  rcases c with c | e | e | y | e | z
  · simp only [routed, before]; exact (Keygen.via_call (route C use) _).symm
  · exact e.elim
  · exact e.elim
  · simp only [routed, before]; exact (Keygen.via_call (route C use) _).symm
  · exact e.elim
  · exact Eq.trans (congrArg (Prog.via · _) (funext fun z => (Keygen.via_call (route C use) _).symm)) (Swing.via_via ..).symm
theorem moving_eq (y) (s : (chain C use).σ) :
    moving C use y s = grounded C use (((chain C use).host (.inr y) s).via (before C use (runOf C use y s))) :=
  congrArg (Prog.via (ground C)) (via_routed ..)
theorem moving_post {ok} (i : Fin ρ.n) (y) (s : (chain C use).σ) : Forge.Ends ok (moving C use y s) fun r =>
    Forge.Holds (brings y) (nowOf C use s) (nowOf C use r.2) ∧ Forge.Moved (nowOf C use s).2 y r.1 (nowOf C use r.2).2 := by
  rw [moving_eq]
  exact ends_grounded (Forge.Ends.via (ok := onLeft Marking) (fun | .inl _ => fun _ e => e | .inr _ => ends_all fun _ => trivial)
    (move_post C use i y s))
theorem moving_short {ok} (y) (s : (chain C use).σ) (h : Short (nowOf C use s).2) :
    Forge.Ends ok (moving C use y s) fun r => Short (nowOf C use r.2).2 := by
  rw [moving_flat]
  refine Ends.map ((Ends.serve (ok := Any) (P := fun _ => True) (Inv := fun t : Swing.Rest ρ (marked W₀ lab σ) => Short t.2.2.2)
    (fun c t u => ?_) (ends_all fun _ => trivial) _ h).mono fun _ v => v.2)
  rcases c with ((_ | _) | c) | e
  · exact ⟨trivial, u⟩
  · exact ⟨trivial, u⟩
  · exact Ends.map ((serve_short c.call _ u).viaAny.mono fun _ v => ⟨trivial, v⟩)
  · exact e.elim
theorem last_short {ok} (f) (s : (chain C use).σ) (h : Short (nowOf C use s).2) :
    Forge.Ends ok (grounded C use ((chain C use).last f s)) fun o => ∀ y ∈ o, y.2.1.1.length < 256 := by
  rw [Swing.chain_last]
  exact (found_short _ _ h).viaAny.viaAny
end Rime.Shake.Identity.Forging
