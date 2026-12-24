import Sylvanite.Spec.Cost.Sharp
import Sylvanite.Proof.Math.Cost.TimedLeak
/-! The claims with running time under a change of leakage. -/
namespace Sylvanite.Cost
open Final Model Scheme Bridge _root_.Sylvanite.Comp
variable {G α : Type} {RG RG' : G → Type} {Leak Leak' : Type}

theorem Asks.seeing (φ : ∀ q, RG q → RG' q) {A : timed.Adv G RG' α} {a b x m} (h : Asks A a b x m) :
    Asks (seeing φ A) a b x m :=
  ⟨(bound_seeing φ (.of_cost h.tests)).cost, (bound_seeing φ (.of_cost h.bytes)).cost, h.spare.seeing φ,
    h.calls.seeing φ⟩

theorem Wide.seeing (φ : ∀ q, RG q → RG' q) {A : timed.Adv G RG' α} {a b c d n t l} (h : Wide A a b c d n t l) :
    Wide (seeing φ A) a b c d n t l := ⟨h.effort.seeing φ, h.calls.seeing φ, h.requests⟩

/-- Every hash call may be counted as a test. -/
theorem Asks.all {A : timed.Adv G RG α} {nums strs out t l h spare s m} (a : Model.Hashes A h)
    (e : Effort A nums strs out t l) (z : Calls A spare s) (y : Calls A (fun q => size (strs q) + 1) m) :
    Asks A strs spare ⟨h, l, s⟩ m := by
  refine ⟨a.mono_weight ?_, ?_, z, y⟩
  · rintro ((_ | _) | _)
    exacts [Nat.zero_le _, by dsimp only [Sum.elim]; split <;> simp, Nat.zero_le _]
  · simpa using (bound_dominate (β := 1)
      (W := Sum.elim (Sum.elim (fun _ => 0) fun b => if isOutput b then b.length + 1 else 0) fun _ => 0) e.writes (Cost.zero A) (by
      rintro ((_ | b) | _) hq
      · exact Nat.zero_le _
      · dsimp only [Sum.elim] at hq ⊢
        split_ifs at hq ⊢ <;> simp [size] at * <;> omega
      · exact Nat.zero_le _)).cost

variable {Z : Suite} {S : Scheme Bytes (RB Bytes Block) Leak} {good} {L : S.Last} {Y : Simulator Rom Rom Leak}
  {M : Machines Z Leak} {k : Numbers} {r : Rates} (f : Leak → Leak')

theorem Sharp.mapLeak (h : Sharp r (S.play good Rom) S Y M k) :
    Sharp r ((S.mapLeak f).play good Rom) (S.mapLeak f) (Y.mapLeak f) (M.seeing f) k := by
  have ch : ∀ {G α} {RG RG' : G → Type} (φ : ∀ q, RG q → RG' q) {A : timed.Adv G RG' α} {F n x t l m},
      Quick r M (Model.seeing φ A) F n x t l m → Quick r (M.seeing f) A F n x t l m :=
    fun φ _ _ _ _ _ _ _ c i hi => ⟨(c i hi).1, fun w => (c i hi).2 (w.seeing φ)⟩
  refine ⟨fun A n x T t l m a z e b b' c d g w => ?_, fun A n x T t l m a z e b b' w => ?_,
    fun A n x T t l m a z e b b' w => ?_,
    fun g p A B n x T t l m a s a' z e b b' w => ?_⟩
  · have := h.omu _ n x T t l m (a.seeing (Srv.relabel f))
      ⟨z.tests.seeing _, z.bytes.seeing _, z.spare.seeing _, bound_seeing _ z.calls⟩ (e.seeing _) b b' c d g w
    rw [untimed_seeing] at this
    exact ⟨(S.omuAdv_mapLeak f _).trans_le this.1, ch _ this.2⟩
  · have := h.poprf _ n x T t l m (a.seeing (Srv.relabel f)) (z.seeing _) (e.seeing _) b b' w
    rw [untimed_seeing] at this
    exact ⟨(S.poprfAdv_mapLeak f Y _).trans_le this.1, ch _ this.2⟩
  · have := h.omuAll _ n x T t l m (a.seeing (Srv.relabel f)) (z.seeing _) (e.seeing _) b b' w
    rw [untimed_seeing] at this
    exact ⟨(S.omuAdv_mapLeak f _).trans_le this.1, ch _ this.2⟩
  · have := h.password g p _ _ n x T t l m (a.seeing (Pw.relabel f))
      (drawn_seeing f A ▸ s.seeing (Told.relabel f)) (a'.seeing _) (z.seeing _) (e.seeing _) b b' w
    rw [untimed_seeing] at this
    exact ⟨(S.pwAdv_mapLeak f g p _).trans_le this.1, ch _ this.2⟩

end Sylvanite.Cost
