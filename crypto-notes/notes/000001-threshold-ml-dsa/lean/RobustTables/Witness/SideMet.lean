import RobustTables.Main
import RobustTables.MainCoded
import RobustTables.Witness.Run.Prepare

/-! # Premises of three side claims can be met -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine MoulinTables MoulinTables.Wire Firm
open RobustTools (Checks)
section
open Firm.Joint
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
/-- **The premises of `RunCleared` on the world, the view, the replies and the rows hold together** on a batch with no fold, for any values under the run. -/
theorem run_cleared_met (U : Sets p.Party p.f) (ε : ℝ) (fine : X.Fine C U.1 ε) (ok : J.Ok C) (b : Name) (plain : J.R.blocks b = none) (under : Course.Under) (g : J.R.Dg)
    (coins : J.R.Coins) : ∃ (W : J.World C) (G : J.R.Ground) (u : J.R.Sight) (d : ℕ → J.R.Dg) (m : ℕ → p.Party → J.R.Msg) (e : p.Party → J.R.Λ)
      (h : p.Party → (J.accounting C).Hand) (y : p.Party → (J.accounting C).Part), G.under = under ∧ Ties W G b ∧ (∀ j c, (h j c).1 = hand U W j c) ∧
      u.said.length = Course.Sight.rounds J.R b ∧
      let v (n : ℕ) : J.R.Sight := { u with last := d n, said := u.said.take n }
      (∀ n (hn : n < u.said.length), (v n).Takes b u.said[n].1 ∧ Adds b (v n) (m n) u.said[n].1) ∧
      ∀ j ∈ X.crew b, Checks.Sound (G := (J.accounting C).toChecks) (onRun b j ⟨u, (List.range u.said.length).map fun n => (v n, m n j), some (e j)⟩) (h j) (y j) := by
  let G : J.R.Ground := ⟨under, Run.blankKnown J.R, Run.blankOffer J.R, 0, fun a => { slot := J.R.slotOf a }⟩
  let W : J.World C := ({ named := fun | some (.attempt a) => G.named a | _ => {}, points := 0, side := {}, nonce := under.x },
    { under := under, known := some G.known, offers := fun _ => some (G.offer, G.masks) })
  have T : Ties W G b := ⟨rfl, rfl, rfl, fun a _ => ⟨rfl, rfl, rfl⟩⟩
  let u₀ : J.R.Sight := ⟨g, g, []⟩
  let m (j : p.Party) : J.R.Msg := RobustTools.Wording.real W.2.words (u₀.sending C U.1 G b j)
  let e₀ (a : Name) (c : Fin 256) := X.R.pr₁ (J.R.slots₁.decode (X.crew b) (fun j => m j (.inl (J.R.group a, c))) (J.R.slotOf a))
  let u : J.R.Sight := ⟨g, g, [(.first e₀ ∅, coins)]⟩
  let e (j : p.Party) : J.R.Λ := RobustTools.Tallying.real W.2.tally (.enter u.last j ⟨X.crew b, univ, u.name⟩ (u.entering C G b j U)) ()
  let h (j : p.Party) : (J.accounting C).Hand := fun c => (hand U W j c, 0)
  let r (j : p.Party) : J.Record := ⟨u, [(u₀, m j)], some (e j)⟩
  refine ⟨W, G, u, fun _ => g, fun _ => m, e, h, fun j => Checks.part (G := (J.accounting C).toChecks) (onRun b j (r j)) [] (h j), rfl, T, fun _ _ => rfl,
    by simp [u, Course.Sight.rounds, plain], fun n hn => ?_, fun j hj => ?_⟩
  · obtain rfl : n = 0 := by simpa [u] using hn
    exact ⟨⟨rfl, empty_subset _⟩, fun _ _ _ => rfl⟩
  · refine (Main.runRows p X J C U ε W G b j (r j) (h j) fine ok hj T fun _ => rfl).2 ⟨fun y hy => ?_, fun _ he => ?_⟩
    · obtain rfl := List.mem_singleton.1 hy
      exact fun _ _ => rfl
    · obtain rfl : e j = _ := Option.some.inj he
      rfl
end
/-- **The premises of the last part of `RowsExact` are met** by zero points and by the view of Mask on one position and its Release. -/
theorem regular_met {p : Profile} (X : Firm p) (l : Listing p) (κ : Toss) (D : Fp) : X.Residues {} ∧ Regular (⟨l, κ, [([], 1), ([D], 0)]⟩ : View p) := by
  refine ⟨⟨fun _ _ => ⟨0, map_zero _⟩, fun _ _ => ⟨0, map_zero _⟩, fun _ => ⟨0, map_zero _⟩⟩, fun n => ?_, by simp⟩
  rcases n with _ | _ | n <;> simp [upTo, done]
open Coded in
/-- **The premise of `CodedReplies` on keys is met** by the scheme in which a signature is the text, which also has numbered signatures, as `coded_met` asks. -/
theorem keys_coded : ∃ (Γ : Adaptive.Records.Scheme) (_ : Cost.Data Γ.PK) (_ : Cost.Data Γ.SK), OneToOne Γ.PK ∧ OneToOne Γ.SK ∧ ∃ g : Γ.Sig → ℕ, Injective g :=
  ⟨{ PK := Unit, SK := Unit, Sig := Bytes, keygen := .pure ((), ()), sign _ m := .pure (some m), checks _ m σ := σ = m }, ⟨fun _ => Cost.Data.code ()⟩, ⟨fun _ => Cost.Data.code ()⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl, exists_injective_nat Bytes⟩

end RobustTables.Witness
