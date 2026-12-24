import SeedEngine.Proof.Game.MidStay
import SeedEngine.Proof.Game.MidLink
import SeedEngine.Proof.Game.ClashTools
/-! How programs run on the helper and the tape, and bad events stay. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

theorem Bad.stays {s s' : Vault G × Tape G} (hb : Bad X s) (k : Stays X s s') : Bad X s' := by
  rcases hb with hb | hb | hb | hb | ⟨a, b, hb⟩
  · exact .inl (k.tape.bad hb)
  · exact .inr (.inl (hb.mono k.tape))
  · exact .inr (.inr (.inl (hb.mono k.tape)))
  · exact .inr (.inr (.inr (.inl (k.early hb))))
  · exact .inr (.inr (.inr (.inr ⟨k.F.known a ▸ a, k.kside b ▸ b, hb.imp (k.lucky a b) (k.lucky a b)⟩)))

theorem Bad.inner {s : Vault G × Tape G} (hb : Bad X s) {β : Type} (p : Plays G β) :
    ∀ r ∈ (lawWith (inner X M true) p s).support, Bad X r.2 := fun r hr => hb.stays (plays_stay p s r hr)

theorem mid_stays (c : G.Call) : ∀ r ∈ (mid X M true c m).support, Stays X m.2 r.2.2 := fun r hr => by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact plays_stay _ _ w hw

theorem Bad.mid (hb : Bad X m.2) (c : G.Call) : ∀ r ∈ (mid X M true c m).support, Bad X r.2.2 :=
  fun r hr => hb.stays (mid_stays c r hr)

/-- A clash stays. -/
theorem clash_inner {s : Vault G × Tape G} (hb : s.2.bad) {β : Type} (p : Plays G β) :
    ∀ r ∈ (lawWith (inner X M true) p s).support, r.2.2.bad := fun r hr => (plays_stay p s r hr).tape.bad hb

theorem clash_onInner {s : Vault G × Tape G} (hb : s.2.bad) {β : Type} (p : Plays G (β × G.Sim)) :
    ∀ r ∈ (onInner X M p s).support, r.2.2.2.bad := fun r hr => by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact clash_inner hb p w hw

theorem Coined.mono {T T' : Tb G} (g : Grows T T') {P : G.Program} {r d m z} (w : Coined T P j r d m z) : Coined T' P j r d m z := by
  unfold Coined at *
  split_ifs at w ⊢
  exacts [w.imp fun _ => Grown.mono g, w]

/-- A tape with more calls, and the same salts and mark, keeps the invariant. -/
theorem Inv.longer (hs : Inv X M m Γ pend) {Tp : Tape G} (g : Grows m.2.2.tab Tp.tab) (hb : ¬ Tp.bad) (fit : Tp.Fit X)
    (e₁ : Tp.salts = m.2.2.salts) (e₂ : Tp.marked = m.2.2.marked) (e₃ : Tp.early = m.2.2.early) (e₄ : Tp.las = m.2.2.las) :
    Inv X M (m.1, m.2.1, Tp) Γ pend :=
  { hs with
    base := { hs.base with
      good := hb, fit := fit, marked := e₂.trans hs.base.marked
      salt := fun i a k => by simpa only [e₁, e₃] using hs.base.salt i a k
      stood := fun i s l w k => ⟨(hs.base.stood i s l w k).1, fun a x e c => e₄ ▸ (hs.base.stood i s l w k).2 a x e
        (c.imp_left fun c => by_contra fun n => g.ne_none n c)⟩ }
    run := fun i n h hh => by
      obtain ⟨B, T, hB, hT, k⟩ := hs.run i n h hh
      exact ⟨B, T, hB, hT, { k with
        name := ⟨k.name.1, g _ _ k.name.2.1, fun e => k.name.2.2 (e₃ ▸ e)⟩
        salt := ⟨e₁ ▸ k.salt.1, k.salt.2⟩
        leads := k.leads.mono g
        las := fun s l hl => e₄ ▸ k.las s l hl
        lists := fun hp r a b c => (k.lists hp r a b c).imp fun _ w => ⟨w.1.mono g, w.2⟩ }⟩
    name := fun rid B hB => by
      obtain ⟨T, hT, k⟩ := hs.name rid B hB
      exact ⟨T, hT, { k with
        carries := k.carries.mono g
        first := fun d ys e => (k.first d ys e).imp fun _ w => ⟨w.1, w.2.1.mono g, w.2.2⟩ }⟩ }

/-- Calls of the hash keep the invariant and the links that match. -/
theorem Inv.hashes (hs : Inv X M m Γ pend) {β : Type} (p : Prog G.Hash (Hash.Ans G) β) :
    ∀ r ∈ (lawWith (tape X) (lift p) m.2.2).support, ¬ r.2.bad → Inv X M (m.1, m.2.1, r.2) Γ pend := fun r hr hb =>
  have k := lift_keeps p r hr
  hs.longer (lift_grows hr) hb (run_fit _ hs.base.fit r hr) k.1 k.2.1 k.2.2.1 k.2.2.2.2

/-- The tape does not enter the links that match. -/
theorem matches_tape (Tp : Tape G) (u : G.Table) : Matches X (m.1, m.2.1, Tp) Γ u ↔ Matches X m Γ u := Iff.rfl

end SeedEngine.Proof.Game
