import Sylvanite.Spec.Cost.Data
import Sylvanite.Proof.Impl.ReduceLayer
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Math.Cost.LayerMain
import Sylvanite.Proof.Math.Cost.Cross
import Sylvanite.Proof.Math.Final.SecureLeak
/-!
Removing ticks from timed adversaries with `untimed`, and lemmas that bounds, `Effort`, `Words`, `Alike` and `drawn`
carry over under a change of leakage by `seeing`, with a lemma on dominated weights.
-/
open ENNReal
namespace Sylvanite.Cost
open Final Model Scheme Bridge _root_.Sylvanite.Comp
variable {G α : Type} {RG RG' : G → Type} {Leak Leak' : Type}

/-- A weight that is dominated on the calls that fit in the budget `l`. -/
theorem bound_dominate {Q} {R : Q → Type} {c : Comp Q R α} {w v W : Q → ℕ} {l m β : ℕ} {P}
    (h : c.Bound w l P) (hv : c.Cost v m) (e : ∀ q, w q ≤ l → W q ≤ β * w q + v q) :
    c.Bound W (β * l + m) P := by
  induction c generalizing l m with
  | pure a => exact h
  | query q k ih =>
    obtain ⟨v1, v2⟩ := hv.of_query
    have e1 := e q h.1
    have e2 : β * l = β * w q + β * (l - w q) := by rw [← Nat.mul_add, Nat.add_sub_cancel' h.1]
    exact ⟨by omega, fun r => (ih r (h.2 r) (v2 r) fun q' x => e q' (by omega)).mono (by omega) fun _ x => x⟩
  | sample p k ih => exact fun b => ih b (h b) (hv.of_sample b) e

theorem untimed_cost {A : timed.Adv G RG α} {w : (timed.E ⊕ Bytes) ⊕ G → ℕ} {w' : (Rom.E ⊕ Bytes) ⊕ G → ℕ}
    (h1 : ∀ b, w' (.inl (.inr b)) ≤ w (.inl (.inr b))) (h2 : ∀ g, w' (.inr g) ≤ w (.inr g)) {n}
    (h : A.Cost w n) : (untimed A).Cost w' n :=
  Cost.subst (by
    rintro ((e | b) | g)
    exacts [.pure _ _, (Comp.Cost.ask _).mono (h1 b), (Comp.Cost.ask _).mono (h2 g)]) h

theorem within_untimed {A : timed.Adv G RG α} {s c n} (h : Within A s c n) : Within (untimed A) s c n := by
  have k : ∀ {w m}, Calls A w m → Calls (untimed A) w m := untimed_cost (fun _ => le_rfl) fun _ => le_rfl
  exact ⟨untimed_cost (fun _ => le_rfl) (fun _ => le_rfl) h.hash, k h.key, k h.upkeep, k h.eval, k h.value,
    k h.check, k h.session, k h.close, k h.load, k h.start, k h.finish⟩

theorem fix_untimed (H) (A : timed.Adv G RG α) : fix H (timedOf (untimed A)) = fix H A := by
  induction A with
  | pure a => rfl
  | query q k ih =>
    rcases q with (n | b) | g
    exacts [ih _, ih _, congrArg (Comp.query g) (funext ih)]
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem fixP_untimed (two H) (A : timed.Adv G RG α) : fixP two H (timedOf (untimed A)) = fixP two H A := by
  induction A with
  | pure a => rfl
  | query q k ih =>
    rcases q with (n | b) | g
    · exact ih _
    · exact congrArg (str two H b >>= ·) (funext ih)
    · exact congrArg (Comp.query _) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem untimed_seeing (φ : ∀ q, RG q → RG' q) (A : timed.Adv G RG' α) :
    untimed (seeing φ A) = seeing φ (untimed A) := by
  induction A with
  | pure a => rfl
  | query q k ih =>
    rcases q with (n | b) | g
    · exact ih _
    · exact congrArg (Comp.query _) (funext ih)
    · exact congrArg (Comp.query _) (funext fun r => ih _)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem bound_seeing (φ : ∀ q, RG q → RG' q) {A : timed.Adv G RG' α} {w n P} (h : A.Bound w n P) :
    (seeing φ A).Bound w n P :=
  h.subst (by rintro (q | q); exacts [Comp.Cost.ask _, (Comp.Cost.ask _).map _])

theorem Effort.seeing (φ : ∀ q, RG q → RG' q) {A : timed.Adv G RG' α} {a b c t l}
    (h : Effort A a b c t l) : Effort (seeing φ A) a b c t l :=
  ⟨(bound_seeing φ (.of_cost h.ticks)).cost, bound_seeing φ h.writes⟩

theorem Words.seeing (φ : ∀ q, RG q → RG' q) {A : timed.Adv G RG' α} (h : Words isTick A) :
    Words isTick (seeing φ A) := by
  induction h with
  | pure a => exact .pure a
  | query q k _ ih =>
    rcases q with q | q
    exacts [.query _ _ ih, .query _ _ fun r => ih _]
  | word q k e _ ih =>
    rcases q with (n | b) | q
    exacts [.word (Q := (timed.E ⊕ Bytes) ⊕ G) (R := SumR (SumR timed.RE fun _ => Block) RG)
      (.inl (.inl n)) (fun r w => Model.seeing φ (k r w)) e ih, e.elim, e.elim]

theorem Alike.seeing (φ : ∀ q, RG q → RG' q) {A B : timed.Adv G RG' α} (h : Alike A B) :
    Alike (seeing φ A) (seeing φ B) := fun τ g t => by
  rw [untimed_seeing, untimed_seeing, Model.seeing, Model.seeing, run_subst, run_subst]; exact h ..

theorem drawn_seeing (f : Leak → Leak') (A : timed.Adv Pw (Pw.Ans Leak') α) :
    drawn (seeing (Pw.relabel f) A) = seeing (Told.relabel f) (drawn A) := by
  refine (subst_subst ..).trans (Eq.trans ?_ (subst_subst ..).symm)
  congr 1; funext q
  rcases q with q | q
  · rfl
  · cases q <;> rfl

end Sylvanite.Cost
