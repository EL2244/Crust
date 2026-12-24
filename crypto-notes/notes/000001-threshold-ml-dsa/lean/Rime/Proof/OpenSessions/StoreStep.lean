import Rime.Proof.OpenSessions.StoreKeep
noncomputable section
namespace Rime.Sess.Store
open Classical Finset Function Common Rime.Open
open Shared.Games Shared.GamesRime
variable {ℓ : Line} {W : World ℓ.n}
attribute [local irreducible] gaussianSample floorRule short sumTest
variable (g : Tab' ℓ W) (gid : Dig) (A : Mat) (i : Parties ℓ) (C' : PieceSet (setting ℓ W))
def OfferRel (K : Kept ℓ W) (s : Option (Seed × Dig)) (t : Option (Off ℓ)) : Prop :=
  s = none ∧ t = none ∨ ∃ f u o, s = some (f, u) ∧ t = some o ∧ OffRel g gid i K f u o
def OtherRel (K : Kept ℓ W) (s : Option (Open.Token ℓ W × Option (Open.Content ℓ))) (t : Option (Tok ℓ W × Option (Cont ℓ))) : Prop :=
  s = none ∧ t = none ∨ ∃ k k' c, s = some (k, c.map Cont.content) ∧ t = some (k', c) ∧ TokRel g gid A i C' K k k'
def LinkRel (K : Kept ℓ W) (s : Open.Link ℓ W) (t : Link ℓ W) : Prop :=
  OfferRel g gid i K s.offer t.offer ∧ OtherRel g gid A i C' K s.other t.other
def StepRel {ρ : Type} (K : Kept ℓ W) (r : ρ × Open.Link ℓ W × List (Note (setting ℓ W)))
    (r' : ((ρ × Link ℓ W × List (Note (setting ℓ W))) × Bool) × Kept ℓ W) : Prop :=
  r'.1.1.1 = r.1 ∧ r'.1.1.2.2 = r.2.2 ∧ r'.1.2 = false ∧ LinkRel g gid A i C' r'.2 r.2.1 r'.1.1.2.1 ∧ Grow K r'.2
variable {g gid A i C'} {K K' : Kept ℓ W}
theorem OfferRel.grow {s t} (h : OfferRel g gid i K s t) (w : Grow K K') : OfferRel g gid i K' s t :=
  h.imp id fun ⟨f, u, o, a, b, c⟩ => ⟨f, u, o, a, b, c.grow w⟩
theorem OtherRel.grow {s t} (h : OtherRel g gid A i C' K s t) (w : Grow K K') : OtherRel g gid A i C' K' s t :=
  h.imp id fun ⟨f, u, o, a, b, c⟩ => ⟨f, u, o, a, b, c.grow w⟩
theorem LinkRel.grow {s t} (h : LinkRel g gid A i C' K s t) (w : Grow K K') : LinkRel g gid A i C' K' s t :=
  ⟨h.1.grow w, h.2.grow w⟩
theorem still {ρ : Type} {s t} (h : LinkRel g gid A i C' K' s t) (w : Grow K K') (y : ρ) (n) :
    Under (.pure (y, s, n)) (.pure (((y, t, n), false), K')) (StepRel g gid A i C' K) := Under.pure ⟨rfl, rfl, rfl, h, w⟩

variable (k : Parties ℓ → Key) {G : Group (setting ℓ W)} {a : Share (setting ℓ W)} (room : Room)
local notation "Goal" x:max s:max t:max => Under (fixed (asks g (Share.i a) k) (Open.step G a room x s))
  (fixed g (step real C' G a room x t K)) (StepRel g (Group.gid G) (Group.A G) (Share.i a) C' K)
theorem under_offerStep {s t} (h : LinkRel g G.gid G.A a.i C' K s t) : Goal .offer s t := by
  have e : s.offer = none ↔ t.offer = none := by
    rcases h.1 with ⟨x, y⟩ | ⟨f, u, o, x, y, -⟩ <;> simp [x, y]
  simp only [Open.step, step, e]
  split_ifs with c
  · rw [fx_bind, run_bind, fx_bind]
    exact (under_offer g k G a K).bind fun r r' ⟨o, w⟩ => Under.pure
      ⟨congrArg some o.u, rfl, rfl, ⟨.inr ⟨r.1, r.2, _, rfl, rfl, o⟩, h.2.grow w⟩, w⟩
  · exact still h (.refl K) _ _
theorem under_commit {s t} (h : LinkRel g G.gid G.A a.i C' K s t) (u salt S) : Goal (.commit u salt S) s t := by
  rcases s with ⟨s₁, s₂⟩; rcases t with ⟨t₁, t₂⟩
  rcases h.1 with ⟨rfl, rfl⟩ | ⟨f, u', o, rfl, rfl, ho⟩
  · exact still h (.refl K) _ _
  simp only [Open.step, step, ho.u]
  split_ifs with c
  · obtain rfl := c.1
    obtain ⟨pass, void⟩ := fx_commit g G a C' ho salt S
    rw [fx_bind, fx_values, PMF.pure_bind]
    split_ifs with v
    · obtain ⟨tk, K₁, e, w, r, sw⟩ := pass v
      rw [fx_step g e, fx_bind]
      dsimp only
      rw [run_bind, fx_bind]
      refine (under_offer g k G a K₁).bind fun r₁ r₂ ⟨o', w'⟩ => Under.pure
        ⟨?_, rfl, rfl, ⟨.inr ⟨r₁.1, r₁.2, _, rfl, rfl, o'⟩, .inr ⟨_, _, none, rfl, rfl, r.grow w'⟩⟩, w.trans w'⟩
      show some (tk.cm, tk.sw, digests o.cell, r₂.1.u) = _
      rw [r.cm, sw, ho.cell, o'.u]; rfl
    · obtain ⟨K₁, e, w⟩ := void v
      rw [fx_step g e]
      exact still (s := ⟨none, s₂⟩) (t := ⟨none, t₂⟩) ⟨.inl ⟨rfl, rfl⟩, h.2.grow w⟩ w _ _
  · exact still h (.refl K) _ _
theorem under_reveal {s t} (h : LinkRel g G.gid G.A a.i C' K s t) (u pick cms sealed ctx M) :
    Goal (.reveal u pick cms sealed ctx M) s t := by
  rcases s with ⟨s₁, s₂⟩; rcases t with ⟨t₁, t₂⟩
  rcases h.2 with ⟨rfl, rfl⟩ | ⟨tk, tk', _ | c, rfl, rfl, r⟩
  · exact still h (.refl K) _ _
  swap
  · exact still h (.refl K) _ _
  have gone {L} (w : Grow K L) : LinkRel g G.gid G.A a.i C' L ⟨s₁, none⟩ ⟨t₁, none⟩ := ⟨h.1.grow w, .inl ⟨rfl, rfl⟩⟩
  have hr (i k c) : real.renew G i k c = pure (some k) := rfl
  simp only [Open.step, step, r.off.u, Option.map_none, hr, ite_self]
  split_ifs with c₁ c₂
  · rw [fx_bind, fx_values, PMF.pure_bind, if_pos (c₂.trans r.cm)]
    set o := g (.f (take 64 (g (.f G.pk.encode)) ++ format ctx M))
    obtain ⟨K₁, e₁, k₁⟩ := fx_look g (.ct G.gid (B.take 64 o).bytes tk'.S pick (cms ·) sealed)
      (K.note (.inr (take 64 (g (.f G.pk.encode)) ++ format ctx M)) (B.take 64 o))
    have w : Grow K K₁ := Keep.grow ⟨k₁.1, k₁.2⟩
    rw [fx_step g (a := B.take 64 o) rfl, fx_step g e₁, fx_bind, show fixed (asks g a.i k) (digest Open.fips G.pk (format ctx M)) =
      .pure (B.take 64 o).bytes from congrArg PMF.pure (take_bytes o).symm, PMF.pure_bind, fx_bind, fxH_ct, PMF.pure_bind, ← r.S]
    split_ifs with c₃
    · rw [fx_bind, fxO_rnd, PMF.pure_bind, ← r.rnd, fx_step g (a := W.identity.sign (W.identity.gen a.ks).2 (ascii "rime/open-65/session")
        (signed G.gid (_root_.Rime.number a.i) _) tk'.rnd) rfl]
      cases W.identity.sign (W.identity.gen a.ks).2 (ascii "rime/open-65/session") (signed G.gid (_root_.Rime.number a.i) _) tk'.rnd with
      | none => exact still (gone w) w _ _
      | some sig =>
        have e := fx_shows g G a C' (r.grow w) pick
        dsimp only
        rw [fx_step g (a := some tk') rfl]
        dsimp only
        rw [fx_step g e]
        exact Under.pure ⟨rfl, rfl, rfl, ⟨h.1.grow w, .inr ⟨_, _, some _, rfl, rfl, r.grow w⟩⟩, w⟩
    · exact still (gone w) w _ _
  · rw [fx_bind, fx_values, PMF.pure_bind, if_neg fun x => c₂ (x.trans r.cm.symm)]
    exact still (gone (.refl K)) (.refl K) _ _
  · exact still h (.refl K) _ _
end Rime.Sess.Store
