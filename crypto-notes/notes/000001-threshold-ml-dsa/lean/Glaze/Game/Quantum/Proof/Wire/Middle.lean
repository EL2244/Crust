import Glaze.Game.Quantum.Proof.Wire.MidMove
/-! # The middle step over any ideal host for tosses -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Anew
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α β γ : Type} {Γ : Suite G} [Tosser Γ.plan] {K : Rest G α} {ρ : Rules G} {s : Crs G} {L : Limits} {u : St K Γ} {D : Desk G}
attribute [local irreducible] plant matrix Common.each PMF.uniformOfFintype PMF.map PMF.bind PMF.pure ZMod
attribute [local irreducible] answer World.settle logged Parties.run crs
theorem tri_move (hG : G.Ok) (hρ : ρ.Ok) (hK : Blind K) (hS : Shapes) (hN : Nevers) (hP : Plants) (I : Inv L (u.core D))
    (x : Move K.face Γ) (n : ℕ) (hn : ∀ c r h s t, x = .reply c r h s t → n = 1) (hR : u.cr.length + n ≤ G.R) :
    Tri ρ s L u (wire L s.W x D) (wire L s.W x D) (Done L u n) := by
  have up {β : Type} {p p' : Code K.face Γ (β × Desk G)} (h : Tri ρ s L u p p' (Done L u 0)) : Tri ρ s L u p p' (Done L u n) :=
    h.mono fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.trans (by omega)⟩
  cases x with
  | base x => exact up (.map ((tri_base x).mono (by rintro _ _ _ ⟨rfl, k, rfl⟩; exact ⟨rfl, I, le_rfl⟩)))
  | start j t => exact up (tri_start hG hS hN hρ I j t)
  | begin c ns => exact up (tri_begin I c ns)
  | reply c r held sum tags => cases hn _ _ _ _ _ rfl; exact tri_reply hG hP I hR c r held sum tags
  | pass c v tags => exact up (tri_passes hK I c v tags)
  | G x =>
    refine up (.map ((tri_toss (.G x) (by rintro _ _ _ _ ⟨⟩)).mono ?_))
    rintro _ _ _ ⟨rfl, z, rfl, m⟩
    have kz : Tosses.Keeps u.toss z := Tosser.hash m
    exact ⟨rfl, by simpa only [St.core, kz.1, kz.2.1, kz.2.2] using I, le_rfl⟩
  | key n i j k => exact up (.map ((tri_key n i j k).mono (by rintro _ _ _ ⟨k, rfl⟩; exact ⟨rfl, I, le_rfl⟩)))
theorem tri_all (hG : G.Ok) (hρ : ρ.Ok) (hK : Blind K) (hS : Shapes) (hN : Nevers) (hP : Plants) {o : Move K.face Γ → Bool}
    (ho : ∀ c r h s t, o (.reply c r h s t) = true) (p : Prog (Move K.face Γ) Move.Reply β) :
    ∀ n (D : Desk G) (u : St K Γ), p.Calls o n → Inv L (u.core D) → u.cr.length + n ≤ G.R →
      Tri ρ s L u (p.serve (wire L s.W) D) (p.serve (wire L s.W) D) fun a b _ => a = b := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ => .pure rfl
  | draw μ k ih => exact fun n D u h I hR => Cp.same μ fun b _ => ih b n D u (h b) I hR
  | ask x k ih =>
    intro n D u h I hR
    refine Tri.bind (tri_move hG hρ hK hS hN hP I x (o x).toNat (by rintro _ _ _ _ _ rfl; rw [ho]; rfl) (by have := h.1; omega)) ?_
    rintro a _ u' ⟨rfl, I', le⟩
    exact ih a.1 _ a.2 u' (h.2 a.1) I' (by have := h.1; omega)
theorem middle : Middle := by
  intro G Γ _ α ρ L K A n hG hρ hK hm hn seeded hs
  intro W
  unfold midGame constants
  erw [LawfulMonad.bind_assoc]
  refine Cp.pr (V := K.V) ((Cp.refl _).bind ?_) _
  rintro s₀ _ rfl
  refine Cp.same _ fun c _ => ?_
  let s : Crs G := { s₀ with W := fun j => nth c (G.point j - 1) }
  refine Cp.bind (Cp.map (f := fun r : K.I × K.σ => (r.1, r.2, ([] : Tossed G))) (f' := fun r : K.I × K.σ => (r.1, r.2, ([] : Tossed G)))
    (Rel₂ := fun a b => a = b ∧ a.2.2 = []) ((Cp.refl K.init).mono ?_)) ?_
  · rintro r _ rfl; exact ⟨rfl, rfl⟩
  rintro ⟨i, k, _⟩ _ ⟨rfl, rfl⟩
  let u : St K Γ := ⟨0, fun _ => none, ⟨[], [], [], []⟩, fun _ => none, .init _, fun y => if y.1 = 0 ∧ (y.2.2 ↔ Marked L G y.2.1) then some (nth c y.2.1) else none,
    fun _ _ _ => default, k, [], []⟩
  have := (tri_all (s := s) (L := L) hG hρ hK shapes nevers plants (fun _ _ _ _ _ => rfl) (A (i, s)) n ⟨fun _ => none, fun _ => {}, fun _ => [], seeded s⟩ u (hm _)
    ⟨nofun, fun _ _ => rfl, nofun, nofun, fun _ _ _ _ _ h => absurd rfl h, nofun, nofun, nofun, nofun, nofun, fun h a m e j hj => by
        obtain ⟨rfl, rfl, q⟩ := hs s h a m e
        refine (if_pos ⟨rfl, fun b => ⟨j, mem_inter.2 ⟨hj, b⟩, rfl⟩, fun ⟨i, hi, e⟩ => ?_⟩).trans (congrArg some (q j hj).symm)
        exact index_inj hG (mem_inter.1 hi).1 hj (congrArg _ e) ▸ (mem_inter.1 hi).2,
      fun a z h => absurd (if_neg fun e => z e.1) h⟩ (by simpa [u] using hn)).mono (Q' := fun a b _ => a.1 = b.1) fun _ _ _ h => h ▸ rfl
  refine Cp.bind (Tri.map (Q := fun a b _ => a = b) this) ?_
  rintro ⟨a, _⟩ ⟨_, _⟩ ⟨u', rfl, rfl, rfl⟩
  exact Cp.refl _
end MoulinUnaided.EngineWire.Anew
