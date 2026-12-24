import MoulinTables.Witness.Engine.Top.At
import MoulinTables.Witness.Engine.Top.Down

/-! # Pads cancel and the first link of a chain opens in the topmost game, in three rounds -/
noncomputable section
namespace MoulinTables.Run.Top
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Wire.Witness Wire.Clerk Opened Forest
open _root_.MoulinTables.Run.Frame Over Honest MoulinTables.Top SeedEngine.Specified.Witness
open MoulinCores (Valid commitment)

/-- From a memory with layer keys that agree, each end of Commit and one list in the topmost game has a valid signature. Pads, digests, chain values and the streams over bodies are those of
any functions. The premises are those of `Down` and `SignsAt`. -/
def Ends : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (V : Build (F.setting ∅ C')) (L : Layers V) (G : Digests L) (N r : ℕ) (ε : ℝ) H a b g₀
  (g : (z : Wire.Table F.R) → z.Val) (σ : Type) (h : (c : V.Call) → σ → PMF (c.Ans V.O.Ans × σ)) (key : Key) (s : F.Home) (k : L.Rings) (u : σ) κ (W : Vault p)
  (Y : Named F.R) (seed : p.Party → L.Seed) (S : Finset p.Party) (msg : Bytes) (terms : List (Vec 6 Fq)),
  p.Ok → F.R.Ok ε → s.desk = { book := filled 0 p key.pub } → Full k κ →
  (∀ j ∈ p.preparers, ∃ m₀, Holds C'.1 key W g j m₀ ∧ Moved C'.1 Y j (s.mine j) m₀) → (∀ z, g (.hash z) = hashOf G b z) →
  (∀ l, shifted C'.1 g Y (.pads l) = padsOf G a b κ l) → (∀ x j, a (.seed x j 0) = seed j) →
  (∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ ∀ i, p.narrow a i ⊆ p.preparers) → S ⊆ p.preparers → #S = p.T → 1 ≤ N →
  p.rank = Moulin.ranked → 11 ≤ r → p.T₂ ≤ 25 → terms.length + 1 = p.T₂ → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 →
  Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) → (∀ B, Wide ∅ C'.1 g B) → (∀ a, (W.nonces a).mask = 0) → (W.shifts = fun _ => none) →
  (∀ w, W.Passes key ⟨0, w, 0⟩ (sampleInBall (H (commitment H key.pub.pk msg 0)))) → (shiftOf G b = fun _ => MoulinTables.Honest.still) →
  let y (j : p.Party) := L.noise (a (.stream (seed j))) ((s.mine j).shares j 0)
  (∀ i, ∑ j ∈ p.wide 0 i, modq (y j).1 i = -offset 0 i) → (∀ i, ∑ j ∈ p.narrow 0 i, modq (y j).2 i = 0) →
  ∀ e ∈ (lawWith (step G H a b g₀ h N key) (((When.ending terms 0 F.R C'.1 N r S key.pub msg).via (lateOn _ _)).via (toTop G)) ((s, k), u)).support,
    ∃ σ ∈ e.1.2.bind (·.sig), Valid H key.pub.pk msg σ ∧ msg ∈ e.2.1.1.desk.book.signed
/-- **Each end signs,** whatever values pads, digests and chains take. -/
theorem ends : Ends := by
  intro p F C' V L G N r ε H a b g₀ g σ h key s k u κ W Y seed S msg terms hp hR hs full hm hh pads hd pan hS cS hN rk hr h₂ len h1 h2 hc wide zero none' pass sh y y₁ y₂ e he
  have d := down p F C' V L G N ε H a b g₀ g σ _ h key s k u κ W Y seed (When.ending terms 0 F.R C'.1 N r S key.pub msg) hp hR hs full hm hh pads hd (When.ending_after _)
  have q := congrArg PMF.support d
  rw [PMF.support_map, PMF.support_map, sh, hs] at q
  obtain ⟨c, hc', ec⟩ := q.subset (Set.mem_image_of_mem _ he)
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj ec
  rw [← e₁, ← (Prod.mk.inj e₂).1]
  exact signsAt p F.R C'.1 S N r ε H g key msg W terms y hp hR C'.2 pan hS cS hN rk hr h₂ len h1 h2 hc wide zero none' pass y₁ y₂ c hc'

end MoulinTables.Run.Top
