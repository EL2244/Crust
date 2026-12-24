-- Counterpart under static corruption: `MoulinHelped.Proof.ByteCount`.
import Common.Hops.Proof.ToolsHold
import MoulinHelped.Proof.ByteCountServe
import MoulinHelped.Adaptive.OnBytes.Proof.LinkWatch
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Byte
open MoulinHelped.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinHelped MoulinHelped.Adaptive MoulinHelped.Adaptive.OnBytes MoulinHelped.Adaptive.OnBytes.Linking
open Common (Layer onBelow)
open Common.Hop (Weigh)
open Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

theorem weigh_call_fun (f : Fun) (n : ℕ) :
    Weigh (Z := Empty) (V := Nothing) Vault.isOra n ((callFun (G := G) f).via fun y => .ask (.inl y) .ret) (2 * n) := by
  cases f with
  | g s y =>
    refine ⟨rfl, by omega, fun z => ?_⟩
    dsimp only
    split_ifs with h
    · exact ⟨rfl, by omega, fun _ => trivial⟩
    · trivial
  | hash y => exact ⟨rfl, by omega, fun _ => trivial⟩
  | prf key label y => exact ⟨rfl, by omega, fun _ => trivial⟩

theorem wire_profile (k : Kit G) (α : Type) : (wire k α).Profile ByteMove.isOra Vault.isOra (2 * ·) := by
  intro x s hx
  cases x with
  | ora z => exact ⟨.ask (.inl (.ora z)) .ret, rfl, fun n => ⟨rfl, by dsimp only; omega, fun _ => trivial⟩⟩
  | fn f =>
    refine ⟨(callFun f).via fun y => .ask (.inl y) .ret, ?_, weigh_call_fun f⟩
    show ((fun a => (a, s)) <$> callFun f).via _ = _
    rw [Common.via_map]
    rfl
  | _ => exact absurd hx (by simp [ByteMove.isOra])
def Low.isOra : StepCall G ⊕ SecretCall G → Bool | .inl (.move (.online (.ora _))) | .inr (.ask _) => true | _ => false

theorem vault_profile (ideal : Bool) (I α : Type) : (vault (G := G) ideal I α).Profile Vault.isOra Low.isOra id := by
  intro x s hx
  cases x with
  | ora z => exact ⟨.ask (.inl (.inl (.move (.online (.ora z))))) .ret, rfl, fun n => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  | sec y free =>
    cases y with
    | ask f => exact ⟨.ask (.inl (.inr (.ask f))) .ret, rfl, fun n => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    | _ => exact absurd hx (by simp [Vault.isOra])
  | _ => exact absurd hx (by simp [Vault.isOra])

theorem core_profile (last : α → Stand G → X Bool) : (core last).Profile Low.isOra Sec.isOra (max · 1) := by
  intro x s hx
  rcases x with (b | y)
  · rcases b with (m | _ | _ | _ | _ | _ | _)
    · cases m with
      | online a =>
        cases a with
        | ora z => exact ⟨.ask (.inr z) .ret, rfl, fun n => ⟨le_max_right _ _, fun _ => trivial⟩⟩
        | _ => exact absurd hx (by simp [Low.isOra])
      | _ => exact absurd hx (by simp [Low.isOra])
    all_goals exact absurd hx (by simp [Low.isOra])
  · cases y with
    | ask f => exact ⟨.ask (.inl (.ask f)) .ret, rfl, fun n => ⟨rfl, le_max_left _ _, fun _ => trivial⟩⟩
    | _ => exact absurd hx (by simp [Low.isOra])
theorem above_profile (k : Kit G) (last : α → Stand G → X Bool) :
    (above k last).Profile ByteMove.isOra Sec.isOra (fun n => 2 * max n 1) := by
  have h1 := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (vault_profile (G := G) false (Party G → Bytes) α)).2.2 _ _ _ _ _ _ _
    (core_profile last)
  exact (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (wire_profile k α)).2.2 _ _ _ _ _ _ _ h1
theorem weigh_calls {Q' Z β : Type} {R' : Q' → Type} {V : Z → Type} {o' : Q' → Bool} {f : Prog (Q' ⊕ Z) (Two R' V) β} {m : ℕ}
    (h : Weigh o' 1 f m) : Law.Calls (onBelow o') f m := by
  induction f generalizing m with
  | ret a => trivial
  | draw p c ih => exact h.elim
  | ask y c ih =>
    rcases y with x | z
    · exact ⟨by simpa [h.1] using h.2.1, fun r => by simpa [h.1] using ih r (h.2.2 r)⟩
    · exact ⟨Nat.zero_le _, fun r => Law.calls_mono (ih r (h.2 r)) (by simp)⟩
/-- The oracle calls of a classical adversary pass through a layer. -/
theorem calls_run {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool}
    {c : ℕ → ℕ} {A : I → Prog Q R α} {q n : ℕ} (h : L.Profile o o' c) (u : L.Own o (onBelow o') A n) (a : ∀ i, Law.Calls o (A i) q) (i : I') :
    Law.Calls o' (L.run A i) (c 1 * q + n) := by
  have all (p : Prog Q R α) : ∀ (s : L.σ) q n, Law.Calls o p q → L.Mine o (onBelow o') p s n →
      Law.Calls (onBelow o') ((p.serve L.host s).bind fun r => L.last r.1 r.2) (c 1 * q + n) := by
    induction p with
    | ret b => exact fun _ q n _ u => Law.calls_mono u (Nat.le_add_left ..)
    | draw p f ih => exact fun s q n c u b hb => ih b s q n (c b hb) (u b hb)
    | ask x f ih =>
      intro s q n a u
      unfold Layer.Mine at u
      rw [show (Prog.ask x f : Prog Q R α).serve L.host s = (L.host x s).bind fun r => (f r.1).serve L.host r.2 from rfl,
        Law.bind_assoc, Law.calls_bind]
      split_ifs at u with hx
      · obtain ⟨g, e, w⟩ := h x s hx
        obtain ⟨c1, c2⟩ := a
        simp only [hx, Bool.toNat_true] at c1 c2
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' c1
        rw [e, Law.spends_map, Nat.mul_add, Nat.mul_one]
        exact Law.spends_of_calls (weigh_calls (w 1)) (by omega) fun r m l => Law.calls_mono (ih r s q n (c2 r) (u r)) (by omega)
      · have c' : ∀ r, Law.Calls o (f r) q := by
          obtain ⟨-, c2⟩ := a; simpa [hx] using c2
        exact Pass.spends_up u (Nat.le_add_left ..) fun r m m' e l => Law.calls_mono (ih r.1 r.2 q m (c' r.1) e) (by omega)
  rw [Layer.run, aside, serve_keeps, Law.calls_map, Law.calls_iff]
  exact spends_down L.ν (Law.calls_iff.1 (Law.calls_bind.2 (Pass.spends_up (u i) (Nat.le_add_left ..)
    fun y m m' e l => Law.calls_mono (all _ _ _ _ (a y.1) e) (by omega)))) _
end MoulinHelped.Adaptive.OnBytes.Byte
