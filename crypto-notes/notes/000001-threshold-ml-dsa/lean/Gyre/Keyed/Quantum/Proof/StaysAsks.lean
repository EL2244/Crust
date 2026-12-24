import Gyre.Keyed.Quantum.Proof.Stays
import Gyre.Keyed.Quantum.Proof.StaysKeys
/-! # The calls of the signer and of decapsulation that the solvers make -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog Quantum
variable {p : Setup} {π : Primitives}
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat)

def keyed (kS kD : Bool) : Service p.N π → Bool := fun x => kc kS kD (.inl x)
theorem client_keys (kS kD : Bool) (Γ NG N) (𝒜 : Adversary p π) {a} (ha : ∀ k, Law.Calls Sum.isRight (𝒜 k) a) (k) :
    Law.Calls (keyed kS kD) (client enc mat Γ H E NG N 𝒜 k) ((p.N * (kS.toNat + kD.toNat) + kS.toNat) * a) := by
  have h₁ : Law.Calls (kc kS kD) (served enc mat Γ H E 𝒜 k) ((p.N * (kS.toNat + kD.toNat) + kS.toNat) * a) := law_serve (by
    rintro (x | mv) s
    · cases x <;> first | trivial | exact .map (.call_zero rfl _)
    · exact (Keys.drive ..).mono (by simp)) (ha k) _
  have h₂ : Law.Calls (keyed kS kD) (aside In.law (served enc mat Γ H E 𝒜 k)) ((p.N * (kS.toNat + kD.toNat) + kS.toNat) * a) := Law.calls_map.2 (by
    simpa using law_serve (o' := keyed kS kD) (k := 1) (h := keeps In.law) (by
      rintro (x | x) T
      · exact ((Prog.Calls.call (o := keyed kS kD) x).mono (by simp [keyed])).map
      · simp only [keeps]; split; exacts [.pure .., .map (.sample _ _)]) h₁ fun _ => none)
  refine Law.calls_bind.2 (Law.spends_of_calls h₂ le_rfl fun ⟨⟨_, _, _⟩, s⟩ m _ => Prog.Calls.law ?_)
  refine .ite trivial ?_
  split; exacts [(Busy.closed' _ 0).bind_le (fun _ => .pure _ 0) (Nat.zero_le _), trivial]
theorem calls_serveWith {Q : Type} {R : Q → Type} {o : Q → Bool} (kS kD : Bool) (a b : Prop) (z : Seeds p.N π) {sg op}
    (h₁ : ∀ j m, (sg j m).Calls o kS.toNat) (h₂ : ∀ j c, (op j c).Calls o kD.toNat) (x bk) :
    (serveWith (Q := Q) (R := R) p.C a b z sg op x bk).Calls o (1 * (keyed kS kD x).toNat) := by
  cases x <;> simp only [serveWith]
  case sign => exact .ite trivial ((h₁ _ _).map.mono (by simp [keyed, kc]))
  case decaps => exact .ite trivial (.map (by cases uniformKey .. ; exacts [(h₂ _ _).mono (by simp [keyed, kc]), trivial]))
  all_goals repeat' first | exact trivial | exact .map (Busy.closed' ..) | split
theorem asks : Asks := by
  intro p π _ enc mat H E 𝒜 NG N L a ha B
  have lead {Q α β : Type} {R : Q → Type} {o : Q → Bool} (c : Prog Empty Nil α) {f : α → Prog Q R β} {n} (h : ∀ a, Law.Calls o (f a) n) :
      Law.Calls o (closed c >>= f) n := Law.calls_bind.2 (Law.spends_of_calls (Busy.closed' c 0).law (Nat.zero_le _) fun a m l => Law.calls_mono (h a) l)
  refine ⟨fun g => Online.asksOnce' _ L N _ (Late.begins p _ _ H E _ N g), fun i vk => lead _ fun z => ?_, fun i l x => lead _ fun z => lead _ fun y => ?_⟩
  · refine (Law.calls_map (f := fun r : _ × _ × Option (Bytes × π.sig.Sig) => r.2.2.getD ([], default))).2 ?_
    refine Law.calls_mono (law_serve (k := 1) (fun x s => .map (calls_serveWith true false _ _ _ (fun j m => ?_) (fun _ _ => .pure _ _) x _))
      (client_keys enc mat H E true false gyre NG N 𝒜 ha _) _) (by simp)
    exact .ite (Busy.closed' _ _) (.ite (.pure _ _) (.call_one _))
  · refine Law.calls_map.2 ?_
    refine Law.calls_mono (law_serve (o' := Sum.isRight) (k := 1) (fun x s => calls_serveWith false true _ _ _ (fun j m => Busy.closed' _ _)
      (fun _ _ => .ite (.map (.call_one _)) (.pure _ _)) x s) (client_keys enc mat H E false true gyre NG N 𝒜 ha _) _) (by simp)
end Gyre.Keyed.Typed.Lifted
