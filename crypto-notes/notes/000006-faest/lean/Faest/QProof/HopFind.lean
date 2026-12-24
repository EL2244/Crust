import Faest.QProof.Games
import Faest.QProof.Run
/-! Without key tests nothing is found. -/
namespace Faest
open Prog Ctx
namespace Find
variable {S : Sig} {m d : Nat} {σ : Type}

/-- The program outputs `true` only behind measurement outcomes that cannot occur. -/
def Never : QProg S m d Bool → Prop
  | .pure b => b = false
  | .unif _ k => ∀ i, Never (k i)
  | .query _ k => ∀ r, Never (k r)
  | .gate _ _ k => Never k
  | .measure b k => Never (k false) ∧ (Never (k true) ∨ ((∀ w, b w = false) ∧ k true = .pure true))
  | .qquery _ _ _ k => Never k

theorem never_zero {H : Fn m} {h : (q : S.Q) → σ → Prog (RO m) (S.R q × σ)} {ov}
    {B : QProg S m d Bool} (hB : Never B) :
    ∀ s ψ, (B.simulate h ov s).runK H ψ (fun r χ => b2r r.1 * qnorm χ) = 0 := by
  induction B with
  | pure b => intro s ψ; cases hB; exact Rat.zero_mul _
  | unif n k ih => intro s ψ; rw [runK_sim_unif]; simp only [ih _ (hB _), avg_zero]
  | query q k ih =>
    intro s ψ; rw [runK_sim_query]; simp only [ih _ (hB _)]
    generalize h q s = p
    induction p with
    | pure a => rfl
    | unif n k ih => simp only [Prog.ev, ih, avg_zero]
    | query q k ih => exact ih _
  | gate U hU k ih => intro s ψ; exact ih hB _ _
  | measure b k ih =>
    intro s ψ
    rw [runK_sim_measure, ih _ hB.1, Rat.add_zero]
    rcases hB.2 with e | ⟨e, e'⟩
    · exact ih _ e _ _
    · have : cut b true ψ = fun _ => 0 := funext fun w => by simp [cut, e w]
      rw [e', this, runK_sim_pure, qnorm_zero, Rat.mul_zero]
  | qquery x put hk k ih => intro s ψ; exact ih hB _ _

variable {C : Ctx} {α : Type}

theorem hits_false (q) : C.hitsKey (fun _ => false) q = false := by simp [hitsKey]

theorem never_pick (B : QProg C.WSig C.P.M d α) : ∀ i, Never (C.pick (fun _ => false) B i) := by
  induction B with
  | pure a => intro _; rfl
  | unif n k ih => exact fun i j => ih j i
  | query q k ih =>
    intro i
    cases q with
    | ro q =>
      unfold pick; split
      · split
        · exact hits_false q
        · exact fun r => ih r _
      · exact fun r => ih r _
    | sign msg => unfold pick; exact fun r => ih r _
  | gate U hU k ih => exact ih
  | measure b k ih => exact fun i => ⟨ih _ i, .inl (ih _ i)⟩
  | qquery x put hk k ih =>
    intro i
    unfold pick; split
    · split
      · exact ⟨rfl, .inr ⟨fun w => hits_false _, rfl⟩⟩
      · exact ih _
    · exact ih _

theorem never_punct (B : QProg C.WSig C.P.M d α) :
    Never ((C.punct (fun _ => false) B).bind fun r => .pure r.isNone) := by
  induction B with
  | pure a => rfl
  | unif n k ih => exact ih
  | query q k ih =>
    cases q with
    | ro q => unfold punct; rw [hits_false]; exact ih
    | sign msg => unfold punct; exact ih
  | gate U hU k ih => exact ih
  | measure b k ih => exact ⟨ih _, .inl (ih _)⟩
  | qquery x put hk k ih => exact ⟨ih, .inr ⟨fun w => hits_false _, rfl⟩⟩

theorem g6_zero {pk} {B : QProg C.WSig C.P.M d Bool} (hB : Never B) :
    probQROM (C.G6 pk B (C.finBit pk)) = 0 := by
  obtain ⟨N, hN⟩ := probQROM_large (C.G6 pk B (C.finBit pk))
  obtain ⟨L, _, hL⟩ := exists_covers N
  rw [hN L hL]
  have : ∀ H, (C.G6 pk B (C.finBit pk)).run H (qinit d) b2r = 0 := fun H => by
    unfold G6 qSimGame qSimRun QProg.run
    rw [runK_bind]
    exact never_zero hB _ _
  simp only [this, E0, Es_const]
end Find

variable {C : Ctx} {d : Nat} {α : Type} {pk : PK C.P} {B : QProg C.WSig C.P.M d α}

theorem find_zero_pick (n) :
    probQROM (C.G6 pk (.unif n fun i => C.pick (fun _ => false) B i) (C.finBit pk)) = 0 :=
  Find.g6_zero fun i => Find.never_pick B i

theorem find_zero_punct :
    probQROM (C.G6 pk ((C.punct (fun _ => false) B).bind fun r => .pure r.isNone) (C.finBit pk)) = 0 :=
  Find.g6_zero (Find.never_punct B)

end Faest
