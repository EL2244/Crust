import Rime.Proof.Shake.ForgeInv
import Rime.Reasons.Proof.Shake.ForgeChain
import Rime.Reasons.Proof.Shake.ForgeGames
noncomputable section
namespace Rime.Shake.Forge
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable {C : Whole.Coding (Tm W₀ lab σ)} (S : Coded C.L VK σ) {use : Bool} (i : HonestParty (Gm W₀ lab σ)) (g : (z : Hash) → Ans C.L z)
namespace Shown
abbrev now (t : Listed C use) : Both W₀ lab σ := nowOf C use t.1.2
def Fine (t : Listed C use) (mr : Mark σ) : Prop := Real S g t.2.1 mr ∨ (i.1, mr.1.1) ∈ (now t).2.2.signed
def Wins (t : Listed C use) (f : Forged (Gm W₀ lab σ)) : Prop := ∃ s ∈ f.2.2.2, Ver S g t.2.1 f.2.1 s ∧ f.2.1 ∉ t.2.2
structure Core (t : Listed C use) : Prop where
  list : (now t).2.2.forged = none → ∀ y ∈ t.2.2, (i.1, y) ∈ (now t).2.2.signed
  found : ∀ f ∈ (now t).2.2.forged, f.1 = i → Wins S g t f
  kept : ∀ r ∈ (now t).1, Fine S i g t (r.certifications i.1).2
structure Inv (n : Notes ρ (marked W₀ lab σ) σ) (t : Listed C use) : Prop where
  core : Core S i g t
  seats : n.runs.map (·.1) = partiesOf (now t).2
  key : n.vk i.1 = some t.2.1
  params : ∀ p ∈ n.params, p.keys i.1 = t.2.1
  waits : ∀ j e s mr, (j, .wait e s mr) ∈ n.runs → (j, mr.1.1) ∈ (now t).2.2.signed
end Shown
variable {S i g}
namespace Shown
theorem fresh_wins {t : Listed C use} (c : Core S i g t) {b f} (n : (now t).2.2.forged = none) (h : Fresh b (now t).2 f) (e : f.1 = i)
    (fine : ∀ mr ∈ b i.1, Fine S i g t mr) : Wins S g t f := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst e
  rcases fine _ h1 with (u | ⟨s, u, v⟩) | u
  · rw [u] at h3; exact (h2 (congrArg Prod.fst h3).symm).elim
  · exact ⟨s, u, h3 ▸ v, fun m => h4 (c.list n _ m)⟩
  · exact (h4 (h3 ▸ u)).elim
theorem Core.move {t t' : Listed C use} (c : Core S i g t) {b} (h : Holds b (now t) (now t')) (e : t'.2 = t.2)
    (fine : ∀ mr ∈ b i.1, Fine S i g t mr) : Core S i g t' := by
  have up {mr} (u : Fine S i g t mr) : Fine S i g t' mr := u.imp (fun v => by rw [e]; exact v) fun v => h.kept.grow v
  refine ⟨fun n y m => h.kept.grow (c.list (h.kept.stay n) y (e ▸ m)), fun f m u => ?_, fun r m => up ?_⟩
  · unfold Wins; rw [e]
    rcases h.kept.found f m with v | ⟨n, v⟩
    · exact c.found f v u
    · exact fresh_wins c n v u fine
  · exact (h.record r m).elim (c.kept r) fun v => fine _ (v _)
def Asked (j : Fin ρ.n) (y : Rime.Signed) (t t' : Listed C use) : Prop :=
  t'.1 = t.1 ∧ t'.2.1 = t.2.1 ∧ (t'.2.2 = t.2.2 ∨ j = i.1 ∧ t'.2.2 = y :: t.2.2)
theorem Core.want {t t' : Listed C use} (c : Core S i g t) {j y} (h : Asked (i := i) j y t t') (n : (now t).2.2.forged = none)
    (m : (j, y) ∈ (now t).2.2.signed) : Core S i g t' := by
  obtain ⟨⟨a, k⟩, vk, l⟩ := t
  obtain ⟨⟨a', k'⟩, vk', l'⟩ := t'
  obtain ⟨h1, h2, h3⟩ := h
  cases h1; cases h2
  refine ⟨fun _ z u => ?_, fun f u => (Option.not_mem_none f (n ▸ u)).elim, c.kept⟩
  rcases h3 with e | ⟨rfl, e⟩ <;> cases e
  · exact c.list n z u
  · exact (List.mem_cons.1 u).elim (fun e => e ▸ m) (c.list n z)
end Shown
variable (plain : ∀ vk c m s, Model.Drawless (S.verify vk c m s))
include plain
namespace Shown
theorem reply_fine {n} {t : Listed C use} (h : Inv S i g n t) {p} (hp : p ∈ n.params) {j st} (hm : (j, st) ∈ n.runs) (m r) :
    Ends (At g) (markReply C S p j st r) fun r' => ∀ mr ∈ brings (.deliver m r') i.1, Fine S i g t mr := by
  cases r with
  | two e =>
    cases st with
    | wait e₁ s mk =>
      refine ends_then fun _ => Ends.map ((Ends.each (E := fun k (y : _ × Mark σ) => k = i.1 → Fine S i g t y.2) fun k =>
        ends_then fun _ => (mark_real plain ..).bind fun a u => ends_pure fun e => ?_).mono fun _ v mr w => Option.some.inj w ▸ v i.1 rfl)
      subst e
      dsimp only
      split_ifs with c
      · exact .inr (c ▸ h.waits _ _ _ _ hm)
      · exact .inl (.inl rfl)
      · exact .inl (h.params p hp ▸ u)
    | _ => exact fun mr w => Option.some.inj w ▸ .inl (.inl rfl)
  | _ => cases st <;> exact nofun
end Shown
end Rime.Shake.Forge
