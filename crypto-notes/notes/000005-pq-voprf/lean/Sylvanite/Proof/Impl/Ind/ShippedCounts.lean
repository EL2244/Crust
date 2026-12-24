import Sylvanite.Proof.Impl.Ind.ShippedLift
/-! The calls that the model of the client makes. -/
open Aeneas Aeneas.Std sylvanite_bridge
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Final.Scheme Function Impl Impl.Tok Tok Tok.Engine holder
variable {Q : Type} {R : Q → Type} {M : Model Q R} {D Leak α : Type} (g : Config) (shows : Bool)
  (sh : sylvanite_core.scheme.Shape) (short : Bytes → Comp Q R (Option Bytes))

theorem cost_wrap {G G' σ : Type} {RG : G → Type} {RG' : G' → Type} {u : M.E ⊕ Q → ℕ} {w : G → ℕ} {w' : G' → ℕ}
    {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} (hk : ∀ q s, (k q s).Cost (Sum.elim u w') (w q))
    {A : M.Adv G RG α} {n} (h : A.Cost (Sum.elim u w) n) (s : σ) : (wrap k A s).Cost (Sum.elim u w') n := by
  rw [wrap_eq]
  refine Comp.Cost.sim ?_ h s
  rintro (q | q) s
  · exact Comp.Cost.map (Comp.Cost.ask ..) _
  · exact hk q s

def coreW (a b d : ℕ) : Core D → ℕ | .load _ => a | .start .. => b | .finish .. => d | .value .. => 0

/-- The price of a call. -/
def callW (v l s f : ℕ) : Call → ℕ
  | .Validate .. => v | .Load .. => l | .Blind .. => s | .Finalize .. => f | _ => 0
def wireW (v l s f : ℕ) : Wire → ℕ
  | .step _ (.on _ c _) => callW v l s f c | .ask (.vouch ..) => l | _ => 0

section
variable {u : M.E ⊕ Q → ℕ} {a b' d c : ℕ} (hc : ∀ pk, (short pk).Cost (fun q => u (.inr q)) c)

theorem cost_key (i l j) : (Holder.simKey (M := M) (D := D) (Leak := Leak) i l j).Cost (Sum.elim u (coreW a b' d)) a := by
  unfold Holder.simKey
  repeat' split
  all_goals first | exact .pure .. | exact (Comp.Cost.ask ..).map _

theorem cost_job (i l j) : (Holder.simJob (M := M) (D := D) (Leak := Leak) i l j).Cost (Sum.elim u (coreW a b' d))
    (match i with | .blind .. => b' | .finalize .. => d | _ => 0) := by
  unfold Holder.simJob
  split
  · split
    exacts [.pure .., (Comp.Cost.ask ..).map _]
  · exact (Comp.Cost.ask ..).map _
  all_goals exact .pure ..

include hc in
theorem cost_serve (x e l y j) : (serve (M := M) (D := D) (Leak := Leak) g sh short x e l y j).Cost
    (Sum.elim u (coreW a b' d)) (callW (a + c) a b' d x) := by
  have hon' : ∀ {β n} (p : Comp Q R β), p.Cost (fun q => u (.inr q)) n →
      (alone (hon p) : Sim M D Leak _).Cost (Sum.elim u (coreW a b' d)) n := fun p h =>
    Comp.Cost.subst (w := u) (fun q => Comp.Cost.ask (R := SumR (SumR M.RE R) (Core.Ans Leak)) (.inl q))
      (Comp.Cost.subst (w' := u) (fun q => Comp.Cost.ask (R := SumR M.RE R) (.inr q)) h)
  cases x <;> simp only [serve] <;> repeat' split
  all_goals first
    | exact .pure ..
    | exact (cost_job ..).map _
    | exact (cost_key ..).bind fun _ => by split; exacts [(hon' _ ((hc _).map _)).map _, .pure ..]
    | exact (cost_key ..).bind (m := c) fun _ => by split; exacts [(hon' _ (.pure ..)).map _, .pure ..]
    | exact (cost_key ..).bind (m := 0) fun _ => by split; exacts [(hon' _ (.pure ..)).map _, .pure ..]

include hc in
theorem cost_world (one : D) (q : Wire) (hq : ∀ n k, q ≠ .step n (.collect k)) (s : WorldSt g) :
    (Ideal.world shows one (keeper (M := M) (Leak := Leak) g sh short) q s).Cost
      (Sum.elim u (coreW a b' d)) (wireW (a + c) a b' d q) := by
  obtain ⟨x, z, s⟩ := s
  rcases q with ⟨n, i⟩ | _ | y | _
  · cases i
    case collect => exact (hq _ _ rfl).elim
    all_goals simp only [Ideal.world]; (repeat' split)
    all_goals first | exact .pure .. | exact ((cost_serve g sh short hc ..).map _).map _
  · exact .pure ..
  · cases y
    exacts [((Comp.Cost.ask ..).map _).map _, .pure ..]
  · exact .pure ..

variable {w : Cli (List Bytes) → ℕ} (ha : ∀ l, w (.load l) ≤ a) (hb : ∀ k t x, w (.start k t x) ≤ b')
  (hd : ∀ j r, w (.finish j r) ≤ d)
include ha hb hd

theorem cost_turn (k xs) (q : Core Unit) (z) :
    (turn (M := M) (Leak := Leak) k xs q z).Cost (Sum.elim u w) (coreW a b' d q) := by
  have ask : ∀ q n, w q ≤ n → (call (M := M) (RG := Cli.Ans Leak) q).Cost (Sum.elim u w) n :=
    fun q n h => (Comp.Cost.ask ..).mono h
  cases q
  exacts [(ask _ _ (ha _)).map _, (ask _ _ (hb ..)).map _, (ask _ _ (hd ..)).map _, .pure ..]

include hc

theorem cost_mid (q s) : (mid (M := M) (Leak := Leak) g shows sh short q s).Cost (Sum.elim u w)
    (wireW (a + c) a b' d q) := by
  unfold mid
  split
  · exact .pure ..
  · exact (cost_wrap (cost_turn ha hb hd _ _) (cost_world g shows sh short hc () _ (fun _ _ e => by cases e) _) _).map _
  · rename_i h _
    exact (cost_wrap (cost_turn ha hb hd _ _) (cost_world g shows sh short hc () _ (fun n k e => h n k e) _) _).map _

/-- The clients add to the cost of the adversary the price of its calls. -/
theorem play_cost {v : Wire → ℕ} (hv : ∀ q, wireW (a + c) a b' d q ≤ v q)
    {A : M.Adv Wire Wire.Ans α} {n} (h : A.Cost (Sum.elim u v) n) :
    (midPlay (Leak := Leak) g shows sh short A).Cost (Sum.elim u w) n :=
  (cost_wrap (fun q s => (cost_mid g shows sh short hc ha hb hd q s).mono (hv q)) h _).map _
end

end Sylvanite.Ind.Shipped
