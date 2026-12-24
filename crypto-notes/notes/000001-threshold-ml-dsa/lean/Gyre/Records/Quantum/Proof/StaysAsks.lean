import Gyre.Records.Quantum.Proof.Stays
import Gyre.Records.Quantum.Proof.StaysKeys
/-! # The calls of the signer and of decapsulation that the solvers make -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog Quantum
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (law_serve)
open Gyre.Keyed.Typed.Lifted.Busy (closed')
variable {p : Setup} {π : Primitives}
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat)

def keyed (kS kD : Bool) : Service p.N π → Bool := fun x => kc kS kD (.inl x)
theorem marked_keys [Inhabited π.kem.EK] (kS kD : Bool) (Γ k x) (s : State p π × Prop) (hs : ∀ x ∈ s.1.procs, Tidy x) :
    Keys kS kD (Givers.marked enc mat Γ H E k x s) ((p.T * (kS.toNat + kD.toNat) + kS.toNat) * x.isRight.toNat) ∧
    Leaves (fun r => ∀ x ∈ r.2.1.procs, Tidy x) (Givers.marked enc mat Γ H E k x s) := by
  have back {α β : Type} {P : β → Prop} {f : α → β} {c : Code p π α} (h : Leaves P (f <$> c)) : Leaves (fun a => P (f a)) c := by
    induction c with
    | ret => exact h
    | draw _ _ ih => exact fun b => ih b (h b)
    | ask _ _ ih => exact fun b => ih b (h b)
  refine (?_ : _ ∧ Leaves (fun r => ∀ x ∈ r.2.procs, Tidy x) (answer enc mat Γ H E k x s.1)).imp (marked_calls enc mat H E Γ) fun h =>
    back (Givers.same p π enc mat Γ H E k x s ▸ h)
  rcases x with x | mv
  · cases x <;> first | exact ⟨trivial, hs⟩ | exact ⟨.map (.call_zero rfl _), Tidy.map fun _ => hs⟩
  · exact ⟨(Keys.drive (hs := hs) ..).mono (by simp), Tidy.drive (hs := hs) ..⟩
theorem client_keys [Inhabited π.kem.EK] (kS kD : Bool) (Γ NG N) (𝒜 : Adversary p π) {a} (ha : ∀ k, Law.Calls Sum.isRight (𝒜 k) a) (k) :
    Law.Calls (keyed kS kD) (Givers.client enc mat Γ H E NG N 𝒜 k) ((p.T * (kS.toNat + kD.toNat) + kS.toNat) * a) := by
  let run := (𝒜 k).serve (Givers.marked enc mat Γ H E k) (⟨[], [], [], [], []⟩, False)
  have h₁ : Law.Calls (kc kS kD) run ((p.T * (kS.toNat + kD.toNat) + kS.toNat) * a) :=
    Tidy.served (I := fun s : State p π × Prop => ∀ x ∈ s.1.procs, Tidy x) (marked_keys enc mat H E kS kD Γ k) (ha k) _ (by simp)
  have h₂ : Law.Calls (keyed kS kD) (aside In.law run) ((p.T * (kS.toNat + kD.toNat) + kS.toNat) * a) := Law.calls_map.2 (by
    simpa using law_serve (o' := keyed kS kD) (k := 1) (h := keeps In.law) (by
      rintro (x | x) T
      · exact ((Prog.Calls.call (o := keyed kS kD) x).mono (by simp [keyed])).map
      · simp only [keeps]; split; exacts [.pure .., .map (.sample _ _)]) h₁ fun _ => none)
  refine Law.calls_bind.2 (Law.spends_of_calls h₂ le_rfl fun ⟨⟨_, _, _⟩, s, _⟩ m _ => Prog.Calls.law ?_)
  dsimp only
  split; exacts [(closed' _ 0).bind_le (fun _ => .pure _ 0) (Nat.zero_le _), trivial]
theorem calls_serveWith {Q : Type} {R : Q → Type} {o : Q → Bool} (kS kD : Bool) (a b : Prop) (z : Seeds p.N π) {sg op}
    (h₁ : ∀ j m, (sg j m).Calls o kS.toNat) (h₂ : ∀ j c, (op j c).Calls o kD.toNat) (x bk) :
    (serveWith (Q := Q) (R := R) p.C a b z sg op x bk).Calls o (1 * (keyed kS kD x).toNat) := by
  cases x <;> simp only [serveWith]
  case sign => exact .ite trivial ((h₁ _ _).map.mono (by simp [keyed, kc]))
  case decaps => exact .map (by cases uniformKey .. ; exacts [(h₂ _ _).mono (by simp [keyed, kc]), trivial])
  all_goals repeat' first | exact trivial | exact .map (closed' ..) | split
theorem asks : Asks := by
  intro p π _ _ enc mat H E 𝒜 NG N L a ha B
  have lead {Q α β : Type} {R : Q → Type} {o : Q → Bool} (c : Prog Empty Nil α) {f : α → Prog Q R β} {n} (h : ∀ a, Law.Calls o (f a) n) :
      Law.Calls o (closed c >>= f) n := Law.calls_bind.2 (Law.spends_of_calls (closed' c 0).law (Nat.zero_le _) fun a m l => Law.calls_mono (h a) l)
  refine ⟨fun g => Online.asksOnce' _ L N _ fun pk => (closed' _ 0).bind_le (fun _ => Late.Load.starts _ H E _ N g pk) (by omega), fun i vk => lead _ fun z => ?_, fun i l x => lead _ fun z => lead _ fun y => ?_⟩
  · refine (Law.calls_map (f := fun r : _ × _ × Option (Bytes × π.sig.Sig) => r.2.2.getD ([], default))).2 ?_
    refine Law.calls_mono (law_serve (k := 1) (fun x s => .map (calls_serveWith true false _ _ _ (fun j m => ?_) (fun _ _ => .pure _ _) x _))
      (client_keys enc mat H E true false gyre NG N 𝒜 ha _) _) (by simp)
    exact .ite (closed' _ _) (.ite (.pure _ _) (.call_one _))
  · refine Law.calls_map.2 ?_
    refine Law.calls_mono (law_serve (o' := Sum.isRight) (k := 1) (fun x s => calls_serveWith false true _ _ _ (fun j m => closed' _ _)
      (fun _ _ => .ite (.map (.call_one _)) (.pure _ _)) x s) (client_keys enc mat H E false true gyre NG N 𝒜 ha _) _) (by simp)
end Gyre.Records.Typed.Lifted
