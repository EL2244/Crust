import MoulinCores.Witness.Engine.First.Check
import MoulinCores.Proof.Engine.First.Tags

/-! # Check on the replies of the program -/
noncomputable section
namespace MoulinCores.Run.First.Tags
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire.First SeedEngine.Proof.Plain
set_option maxRecDepth 20000 in
/-- Check on the replies, masks and outputs of the program for attempts, under any keys, with the maps `replies` and `moved` of the game. -/
theorem check_on_replies [Draws] {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') (panel : p.Crew → Finset p.Party) {ε : ℝ}
    (ok : F.Ok) (hR : Ok F.rings panel ε) (o : F.Order) (h w e) (a : F.Index) (v : p.Party) (tg : o.Tags a v) (hS : #C'.1 < #(p.signers o.crew))
    (m : Named F.rings) (s : Hidden F.rings) (s₂ : Vec 6 Fq) (y₁ y₂) (x : p.Party → F.rings.Values) (y : p.Party → Vec 5 Fq) (hand : p.Party → Products F.rings)
    (ξ : p.Party → Twin F.rings) (n t) (vw : View)
    (kl : ∀ g, h.las .low (v, g) = F.keyLow (tagKey C'.1 m.tagKey s.tagKeys v) g) (kh : ∀ z g, h.las .high (z, v, g) = F.keyTop (tagKey C'.1 m.tagKey s.tagKeys v) g) :
    let P := o.program' (X.layout o)
    ∀ (ζ : Tag F.rings) (pt : Vec 6 Fq), (o.out .low (a, v)).map (P.wire ·.wire none h e) = some ζ.1 → (o.out .high (a, v)).map (P.wire ·.wire none h e) = some ζ.2 →
    (∀ i, (o.out .residue (true, a, i)).map (P.wire ·.wire none h e) = some (pt i)) →
    ∑ j ∈ p.signers o.crew, (ownTerm panel C'.1 o.crew m s (fun i => F.embQ (s₂ i)) (x j)
        (fun _ => (F.rings.pointOf C'.1 j .low (default, y₁) ζ.1, F.rings.pointOf C'.1 j .top (default, y₂) ζ.2)) (y j) (hand j) (ξ j) j (.stage n t vw) (p.signers o.crew)).2.2 v +
      replies (P.truth h w e) a v =
    tagOf (R := F.rings) (tagKey C'.1 m.tagKey s.tagKeys v) (fun z => F.embE (P.wire (o.topWire a z.1 z.2) none h e))
      fun i => F.embQ ((pt - 16 * scale (n := 6) vw.chal s₂) i - moved e a i) := by
  intro P ζ pt z₁ z₂ z₃
  have V := valuesTags p F C C' X o ok
  obtain ⟨l, r⟩ := V.2.2.2.1 h w e a v _ tg kl kh
  obtain ⟨m₁, m₂⟩ := V.2.2.2.2.2.1 h e a v
  rw [if_pos tg] at m₁ m₂
  clear V
  have e₁ := Option.some.inj (z₁.symm.trans m₁)
  have e₂ := Option.some.inj (z₂.symm.trans m₂)
  have core : pt = (fun i => P.wire (o.coreWire a i) none h e) + moved e a := funext fun i => by
    have := z₃ i
    rw [Frame.Order.out, if_pos tg.2.1, Option.map_some, Option.some.injEq, wire_add_none, Wired.wire_const] at this
    rw [← this, moved, dif_pos a.2]; rfl
  have got : replies (P.truth h w e) a v = tagOf (R := F.rings) (tagKey C'.1 m.tagKey s.tagKeys v) (fun z => F.embE (P.wire (o.topWire a z.1 z.2) none h e))
      (fun i => F.embQ (P.wire (o.coreWire a i) none h e)) - ζ := by
    rw [replies, dif_pos a.2]
    refine Prod.ext (l.trans ?_) (r.trans ?_)
    · simp only [Prod.fst_sub, e₁, tagOf]
      exact congrArg₂ (· - ·) (sum_congr rfl fun _ _ => rfl) rfl
    · simp only [Prod.snd_sub, e₂, tagOf]
      exact congrArg₂ (· - ·) (sum_congr rfl fun _ _ => rfl) rfl
  rw [got, core]
  exact check_true panel C'.1 hR o.crew hS m s s₂ _ (moved e a) _ ζ y₁ y₂ x y hand ξ n t vw v

end MoulinCores.Run.First.Tags
