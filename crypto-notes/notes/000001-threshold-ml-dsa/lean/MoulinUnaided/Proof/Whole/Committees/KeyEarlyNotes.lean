import MoulinUnaided.Proof.Whole.Channels.KeyEarlyInv
import MoulinUnaided.Proof.Whole.Committees.KeyPlan
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight} {text : Bool}
  {u : Notes N T} {z z' : B.sight.St} {v : Vault N T} {F : Table N T} {a : Aim G T}

theorem Notes.keep_ne {w new y} (h : y.1 ≠ w) : (u.keep w new).rings y = u.rings y := by simp [Notes.keep, h]
theorem Notes.keep_none {w new j} (h : u.rings (w, j) = none) : (u.keep w new).rings (w, j) = new j := by simp [Notes.keep, h]
theorem Notes.key_congr {u' : Notes N T} {w j} (h : u'.rings (w, j) = u.rings (w, j)) (i) : u'.key w j i = u.key w j i := by
  simp only [Notes.key, h]
theorem Inv.dropped (h : Inv g text u z v F) (l : List ℕ) : Inv g text { u with out := l } z v F := { h with }
theorem Inv.started (h : Inv g text u z v F) (hw : g.Went z (some a) .started z') {own used}
    (h1 : ∀ i, ¬ Keyed a.task a.seat i → own i = none)
    (h2 : ∀ i ∉ G.C, Keyed a.task a.seat i → ∃ s, own i = some (.inl s) ∧ s.sender = a.seat ∧ s.receiver = i)
    (h3 : ∀ no ∈ B.record a.task, a.seat ∈ a.task.old → (u.rings (.inr no, a.seat)).isSome)
    (h4 : ∀ i s, own i = some (.inl s) → u.host s.receiver = some s.slot.1 ∧ (u.host s.sender).isSome) :
    Inv g text { u with own := Function.update u.own a.run own, used := used } z' v F := by
  obtain ⟨b, hb, hs, hn, hb', hok, hcrew⟩ := hw.started rfl
  obtain rfl : a = b := Option.some.inj hb
  have rid := hw.rid_eq (.inl nofun)
  have met := hw.met_eq fun b hb d y e => by cases hb; rw [hs] at e; cases e
  have passed := hw.passed_eq nofun
  have stored := hw.stored_eq nofun
  have born {c} (hc : c ≠ a.run) : g.born z' c = g.born z c := (hw.born c).elim id fun ⟨_, b, hb, e⟩ => by cases hb; exact (hc e).elim
  have is : g.Is z' = g.Is z := by
    funext c j t r
    by_cases hc : c = a.run
    · subst hc; simp [Ghost.Is, rid, h.unborn _ hn]
    · simp only [Ghost.Is, rid, born hc]
  refine { h with
    good := hw.good, rid := rid ▸ h.rid, ring := is ▸ h.ring, once := is ▸ h.once, named := is ▸ h.named, taken := is ▸ h.taken
    met := is ▸ met ▸ h.met, unmet := rid ▸ met ▸ h.unmet, passed := is ▸ passed ▸ h.passed, pads := passed ▸ h.pads
    waves := stored ▸ h.waves, own := ?_, unborn := ?_, sent := ?_, stored := ?_, bound := ?_ }
  · intro c j t hc
    by_cases e : c = a.run
    · subst e; rw [hb'] at hc; cases hc
      simpa only [Function.update_self] using ⟨hok, hcrew, h1, h2, h3⟩
    · simpa only [Function.update_of_ne e] using h.own c j t (born e ▸ hc)
  · intro c hc
    have e : c ≠ a.run := by rintro rfl; rw [hb'] at hc; cases hc
    exact rid ▸ h.unborn c (born e ▸ hc)
  · intro k e he
    obtain ⟨c, t, r, h1, h2, h3, h4, h5⟩ := h.sent k e he
    exact ⟨c, t, r, is ▸ h1, hw.root _ _ h2, h3, hw.logged _ _ _ _ h4, met ▸ h5⟩
  · intro ht n d π hπ
    obtain ⟨t, r, h1, hp, h2⟩ := h.stored ht n d π (stored ▸ hπ)
    exact ⟨t, r, hw.root _ _ h1, passed ▸ hp, h2⟩
  · intro c
    by_cases e : c = a.run
    · subst e; simpa only [Function.update_self] using h4
    · simpa only [Function.update_of_ne e] using h.bound c
theorem Inv.seated (h : Inv g text u z v F) (k : Party G → Option (Host N)) :
    Inv g text { u with host := fun j => (u.host j).or (k j) } z { v with host := fun j => (v.host j).or (k j) } F :=
  { h with
    host := by dsimp only; rw [h.host]
    bound := fun c i s e => by
      obtain ⟨h1, h2⟩ := h.bound c i s e
      obtain ⟨b, h2⟩ := Option.isSome_iff_exists.1 h2
      simp [h1, h2] }
end MoulinUnaided.Whole.Pairwise.OnHosts
