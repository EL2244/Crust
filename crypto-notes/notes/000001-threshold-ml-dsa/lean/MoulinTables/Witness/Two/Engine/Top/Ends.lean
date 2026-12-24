import MoulinTables.Witness.Two.Engine.Top.At
import MoulinTables.Witness.Two.Engine.Top.Down

/-! # Pads cancel, tables open and the first link of a chain opens in the topmost game, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Top
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Forest
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Wire.Witness _root_.MoulinTables.Two.Wire.Clerk
open _root_.MoulinTables.Two.Run.Frame Over Honest Honest.Mail MoulinTables.Top SeedEngine.Specified.Witness
open MoulinCores (Valid commitment)

/-- From a memory with layer keys that agree, each end of Commit and one list in the topmost game has a valid signature. Pads, values `ρ`, draws of garblers and the streams over bodies, tables and rows
are those of any functions. Digests, locks, bundles, shifts and noise must meet the premises, which are those of `Down` and `SignsAt`. -/
def Ends : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (V : Build (F.setting ∅ C')) (L : Layers V) (G : Digests L) (N r : ℕ) (ε : ℝ) H a b g₀
  (g g' : (z : Wire.Table F.R) → z.Val) (σ : Type) (h : (c : V.Call) → σ → PMF (c.Ans V.O.Ans × σ)) (key : Key) (s : F.Home) (k : L.Rings) (u : σ) κ (W : Vault p)
  (n : Name) Y (first : p.Party → L.First) (S : Finset p.Party) (msg : Bytes) (terms : List (Vec 6 Fq)),
  p.Ok → F.R.Ok ε → s.desk = { book := filled n p key.pub } → Full k κ →
  (∀ j ∈ p.preparers, Holds C'.1 key W g j (s.mine j) n Y) → Mirror.Near C'.1 g' g Y n → (∀ z, g' (.hash z) = hashOf G b g₀ z) → (∀ l, g' (.pads l) = padsOf G a b κ l) →
  (∀ j, Mirror.asideAt g' n j = (fun l c => a (.part (κ s(j, l)) n j l c), L.draws (first j))) → (∀ x j, a (.seed x j n) = first j) →
  (∀ j ρ, let own := Named.bunch ∅ C'.1 {} (Clerk.hiddenAt g n) n j true; b (.inl (.key n j true ρ), []) = b (.inl (.key n j true own), []) → ρ = own) →
  Ready' F.R C'.1 S N ε key n W terms → terms.length + 1 = p.T₂ → p.rank = Moulin.ranked → 11 ≤ r → p.T₂ ≤ 25 → size key.2.2 ≤ 4 →
  Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) → (∀ B, Wide ∅ C'.1 g B) → (W.attempts n).mask = 0 →
  (∀ w, W.Passes ⟨n, w, n⟩ (sampleInBall (H (commitment H key.pub.pk msg 0)))) → (shiftOf G b = fun _ _ => 4) →
  let y (j : p.Party) := L.noise (a (.stream (L.short (first j)))) ((s.mine j).shares j n)
  (∀ i, ∑ j ∈ p.wide n i, modq (y j).1 i = -offset 0 i) → (∀ i, ∑ j ∈ p.narrow n i, modq (y j).2 i = 0) →
  ∀ e ∈ (lawWith (step G H a b g₀ h N key) (((ending terms n F.R C'.1 N r S key.pub msg).via (lateOn _ _)).via (toTop G)) ((s, k), u)).support,
    ∃ σ ∈ e.1.2.bind (·.sig), Valid H key.pub.pk msg σ ∧ msg ∈ e.2.1.1.desk.book.signed
/-- **Each end signs,** whatever values pads and the streams over bodies, tables and rows take. -/
theorem ends : Ends := by
  intro p F C' V L G N r ε H a b g₀ g g' σ h key s k u κ W n Y first S msg terms hp hR hs full hm near hh pads side seed only rd len rk hr hT h2 hc wide zero pass sh y y₁ y₂ e he
  have d := down p F C' V L G N ε H a b g₀ g g' σ _ h key s k u κ W n Y first (ending terms n F.R C'.1 N r S key.pub msg) hp hR hs full hm near hh pads side seed only
    (ending_after _)
  have q := congrArg PMF.support d
  rw [PMF.support_map, PMF.support_map, sh, hs] at q
  obtain ⟨c, hc', ec⟩ := q.subset (Set.mem_image_of_mem _ he)
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj ec
  rw [← e₁, ← (Prod.mk.inj e₂).1]
  exact signsAt p F.R C'.1 S N r ε H g key msg n W terms y rd len rk hr hT h2 hc wide zero pass y₁ y₂ c hc'

end MoulinTables.Two.Run.Top
