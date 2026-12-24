import Rime.Estimates.Repair.Proof.MoveKemStep
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps] (c : Win)
def Post (r : (β × Over G) × Still.State T) (A₁ : Tab (V3 T)) (r' : (β × Over G) × Still.State T × (Bk G × Unit))
    (B₁ : Tab (V5 T)) : Prop :=
  r.1 = r'.1 ∧ r.2 = r'.2.1 ∧ (∀ o, A₁ (.inr o) = B₁ (.inl (.inr o))) ∧ (r.1.2.lost = false → Good r.1.2 r'.2.2.1 A₁ B₁)
theorem couple_special {x : Call T} {s : Over G} (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T))
    (hl : s.lost = false) (core : LC law3 law5 ((act 1 x s).serve down t) A ((lastAct x s).serve (downL true c) (t, b)) B Post) :
    Couple c x ((s, t), A) (((s, t), b), B) := by
  unfold Couple; dsimp only
  erw [host_live hl, hostL_live true c hl]
  exact core.map fun r A₁ r' B₁ ⟨e1, e2, ho, hg⟩ => by
    obtain ⟨r1, r2⟩ := r; obtain ⟨r1', r2', r3'⟩ := r'
    simp only at e1 e2 ho hg ⊢; subst e1 e2; exact ⟨rfl, rfl, ho, hg⟩
theorem Good.kept {s s' : Over G} {bk : Bk G} {A A₁ : Tab (V3 T)} {B B₁ : Tab (V5 T)} (g : Good s bk A B)
    (k : Calm s s') (ha : ∀ z, markShaped z = false → A₁ z = B₁ (.inl z))
    (hb : ∀ z, markShaped z = true → A₁ z = A z ∧ B₁ (.inl z) = B (.inl z)) (hw : ∀ w, B₁ (.inr w) = B (.inr w)) :
    Good s' bk A₁ B₁ := by
  refine g.calm k (fun sp gid e _ => hb (.inl sp) (by simp [markShaped, e])) (fun sp hm => ?_) (fun sp hm => ?_) hw
  · obtain ⟨gid, e, -⟩ := g.moved hm; exact (hb (.inl sp) (by simp [markShaped, e])).1
  · cases e : markShaped (.inl sp : Z3 T) with
    | false => exact ha _ e
    | true => rw [(hb _ e).1, (hb _ e).2]; exact g.same sp hm
theorem couple_checked {s : Over G} (r : RecoveryData G) (no : β) (f : Dig → Over G → Mid T (β × Over G))
    (f' : Dig → Over G → Top T (β × Over G)) (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T))
    (g : Good s b.1 A B) (ag : ∀ o, A (.inr o) = B (.inl (.inr o)))
    (hf : ∀ gid pub (t₁ : Still.State T) (A₁ : Tab (V3 T)) (B₁ : Tab (V5 T)), gid ∉ s.far →
      Good { s with near := (gid, pub) :: s.near } b.1 A₁ B₁ → (∀ o, A₁ (.inr o) = B₁ (.inl (.inr o))) →
      LC law3 law5 ((f gid { s with near := (gid, pub) :: s.near }).serve down t₁) A₁
        ((f' gid { s with near := (gid, pub) :: s.near }).serve (downL true c) (t₁, b)) B₁ Post) :
    LC law3 law5 ((checked 1 s r no f).serve down t) A ((lastChecked s r no f').serve (downL true c) (t, b)) B Post := by
  unfold checked lastChecked
  rw [Keygen.serve_bind', Keygen.serve_bind', serve_up, bind_map_left]
  have calls : Law.Calls markShaped ((s.params.elim (pure none) fun p => text (.inr 0) (check p r) : Mid T _).serve down t) 0 := by
    refine calls_serve_down (fun sp => (Shaped sp).isSome) ?_ t
    cases s.params with
    | none => trivial
    | some p => exact calls_text _ (calls_check p r)
  refine (LC.left (μ := Lasting.law) markShaped _ A B calls fun z hz => ?_).bind fun r₁ A₁ r₁' B₁ kp => ?_
  · rcases z with sp | o
    · exact g.same sp fun hm => by obtain ⟨gid, e, -⟩ := g.moved hm; simp [markShaped, e] at hz
    · exact ag o
  · obtain ⟨e, ha, hb, hw⟩ := kp; subst e
    rcases r₁ with ⟨o, t₁⟩
    rcases o with _ | gr
    · exact .pure ⟨rfl, rfl, fun o => ha (.inr o) rfl, fun _ => g.kept (Calm.refl s) ha hb hw⟩
    · dsimp only; split_ifs with hc
      · exact .pure ⟨rfl, rfl, fun o => ha (.inr o) rfl, fun h => by simp at h⟩
      · exact hf gr.gid r.publicValues t₁ A₁ B₁ (fun h => hc ⟨le_rfl, .inl h⟩)
          (g.kept (calm_near s _ _ fun h => hc ⟨le_rfl, .inl h⟩) ha hb hw)
          fun o => ha (.inr o) rfl
end Rime.Estimates.Repair.Moves.Kem
