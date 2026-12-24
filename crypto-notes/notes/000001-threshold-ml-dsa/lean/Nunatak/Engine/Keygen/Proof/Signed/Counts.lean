import Nunatak.Engine.Keygen.Proof.Signed.Inv
import Nunatak.Engine.Keygen.Proof.Bind.Counts
import Nunatak.Whole.Proof.Calls
/-! # The asks of the two reductions -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
open Bind (Sent helloOf OProg Table digestOf noteAfter Checks ro_keeps)
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Γ : Scheme} {Yb Y α β σ : Type} {L : ℕ}
variable (c : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ)

/-- The starts, the deliveries, and the asks that may sign. -/
abbrev isStart : Call G κ ⊕ Ask G κ Γ Yb → Bool := (· matches .inr (.start _))
abbrev isDeliver : Call G κ ⊕ Ask G κ Γ Yb → Bool := (· matches .inr (.deliver ..))
abbrev isSign : Call G κ ⊕ Ask G κ Γ Yb → Bool := (· matches .inr (.deliver ..) | .inr (.other ..))
theorem keys_calls {Q : Type} {R : Q → Type} (o : Q → Bool) : (keys c : Prog Q R (Party → Γ.PK × Γ.SK)).Calls o 0 :=
  bind0 (shut_calls ..) fun _ => bind0 (shut_calls ..) fun _ => trivial
/-- The marked calls of one answer of the layer, if a call of an oracle counts at most `l`, a start `a`, a delivery `b` and the other
asks nothing. -/
theorem layer_calls {o : Call G κ ⊕ Bind.Ask G κ Yb → Bool} {l a b u : ℕ} (one : ∀ ik ρ hs, ((dg ik ρ hs).via
      fun y => call (R := Two Call.Reply Bind.Ask.Reply) (.inl y)).Calls o u)
    (hl : ∀ x, (o (.inl x)).toNat ≤ l) (ha : ∀ ρ, (o (.inr (.start ρ))).toNat ≤ a)
    (hb : ∀ k i bad peer d src xs, (o (.inr (.deliver k i bad peer d src xs))).toNat ≤ b) (h₁ : ∀ k i, o (.inr (.share k i)) = false)
    (h₂ : ∀ k i p x, o (.inr (.batch k i p x)) = false) (h₃ : ∀ k i, o (.inr (.link k i)) = false)
    (h₄ : ∀ k i, o (.inr (.opens k i)) = false) (ks x t) :
    (layer c code dg ks x t).Calls o (l * x.isLeft.toNat + a * (isStart x).toNat + (b + u) * (isSign x).toNat) := by
  rcases x with x | i | ⟨i, m | ⟨k, x, cts⟩⟩ | ρ | ⟨k, i, bad, peer, ik, d, msg, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩ <;>
    simp only [layer]
  · exact ((Prog.Calls.call _).mono ((hl x).trans (by simp))).map
  · trivial
  · exact .ite trivial ((shut_calls ..).mono (Nat.zero_le _)).map
  · exact .ite trivial (Prog.Calls.bind_le (b := 0) (one ..) (fun _ => (shut_calls ..).map) (by simp))
  · exact ((Prog.Calls.call _).mono ((ha ρ).trans (by simp))).map
  · split
    · trivial
    refine Prog.Calls.bind_le (a := 0) (b := b + u) (shut_calls ..) (fun ok => Prog.Calls.bind ((Prog.Calls.call _).mono (hb ..)) fun y => ?_)
      (by simp)
    split
    · trivial
    · trivial
    refine Prog.Calls.bind_le (b := 0) (one ..) (fun g => bind0 ?_ fun _ => trivial) le_rfl
    generalize Option.map _ _ = w
    cases w
    exacts [trivial, shut_calls ..]
  · exact (Prog.Calls.call_zero (h₁ ..) _).map
  · exact (Prog.Calls.call_zero (h₂ ..) _).map
  · exact (Prog.Calls.call_zero (h₃ ..) _).map
  · exact (Prog.Calls.call_zero (h₄ ..) _).map
theorem lift_calls {o : Call G κ ⊕ Bind.Ask G κ Yb → Bool} (h : ∀ x, o (.inl x) = false) (p : OProg G κ α) :
    (p.via fun y => call (R := Two Call.Reply Bind.Ask.Reply) (.inl y)).Calls o 0 :=
  Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun _ => .call_zero (h _) _) (.none _ _)
theorem layer_starts (ks x t) : (layer (Yb := Yb) c code dg ks x t).Calls Bind.isStart (1 * (isStart x).toNat) := by
  simpa using layer_calls c code dg (o := Bind.isStart) (l := 0) (a := 1) (b := 0) (fun _ _ _ => lift_calls (fun _ => rfl) _) (fun _ => le_rfl)
    (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ks x t
theorem layer_delivers (ks x t) : (layer (Yb := Yb) c code dg ks x t).Calls Bind.isDeliver (1 * (isSign x).toNat) := by
  simpa using layer_calls c code dg (o := Bind.isDeliver) (l := 0) (a := 0) (b := 1) (fun _ _ _ => lift_calls (fun _ => rfl) _)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) ks x t
theorem layer_oracles (one : ∀ ik ρ hs, (dg ik ρ hs).Calls (fun _ => true) 1) (ks x t) :
    (layer (Yb := Yb) c code dg ks x t).Calls Sum.isLeft (1 * x.isLeft.toNat + 1 * (isSign x).toNat + 0) := by
  simpa using layer_calls c code dg (o := Sum.isLeft) (l := 1) (a := 0) (b := 0) (u := 1 * 1)
    (fun _ _ _ => (one ..).via fun _ => Prog.Calls.call _) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ks x t
theorem strip_starts {B : Adversary G κ Γ Yb α} {n : ℕ} (h : B.Calls isStart n) : (strip c code dg B).Calls Bind.isStart n :=
  Prog.Calls.bind_le (keys_calls c _) (fun ks => (h.serve (layer_starts c code dg ks) []).map) (by omega)

variable [Fintype Yb] [Nonempty Yb] (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat)
theorem host_signs (pk x s) : (host c code C nm Mac F expandA dg pk x s).Calls Sum.isRight (1 * (isSign x).toNat) := by
  have zero {β : Type} (p : OProg G κ β) : (p.via oracle : SProg G κ Γ β).Calls Sum.isRight 0 :=
    Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun _ => .call_zero rfl _) (.none _ _)
  rcases x with x | i | ⟨i, m | ⟨k, x, cts⟩⟩ | ρ | ⟨k, i, bad, peer, ik, d, msg, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩ <;>
    simp only [host]
  · exact (Prog.Calls.call_zero rfl _).map
  · trivial
  · exact .ite trivial (Prog.Calls.call _).map
  · split
    · trivial
    exact .ite trivial (Prog.Calls.bind_le (b := 1) (zero _) (fun _ => (Prog.Calls.call _).map) le_rfl)
  · exact fun _ _ _ => trivial
  · split
    · trivial
    refine .ite trivial (Prog.Calls.map ?_)
    have last (ok : Prop) (z : Option (Sent G κ) × Keygen.Run G κ (Yb × Wire.Link L)) {P : Prop} [Decidable P] {γ : Type} {a : γ → Option (Said κ)}
        {p : OProg G κ γ} {f : γ → Option Γ.Sig → _} : ((p.via oracle : SProg G κ Γ γ) >>= fun v => if P then
          ((a v).elim (pure none) fun w => outerCall (i, code i w)) >>= fun x => pure (f v x) else
          pure none >>= fun x => (pure (f v x) : SProg G κ Γ (Option (Sent G κ × Option (Str64 × Option Γ.Sig)) ×
            Run G κ Γ (Yb × Wire.Link L)))).Calls Sum.isRight 1 := by
      refine Prog.Calls.bind_le (b := 1) (zero p) (fun v => .ite (Prog.Calls.bind_le (a := 1) (b := 0) ?_ (fun _ => trivial) le_rfl) trivial) le_rfl
      cases a v
      exacts [trivial, Prog.Calls.call _]
    unfold deliver
    refine .ite (Prog.Calls.bind_le (b := 1) (shut_calls ..) (fun ok => ?_) le_rfl) (Prog.Calls.bind_le (a := 0) (b := 1) trivial (fun ok => ?_) le_rfl)
    all_goals
      refine .ite (Prog.Calls.bind_le (a := 0) (b := 1) ?_ (fun z => last ok z) le_rfl) (Prog.Calls.bind_le (a := 0) (b := 1) ?_ (fun z => last ok z) le_rfl)
      · rw [Bind.take_eq]; exact zero _
      · rw [Bind.wire_eq]; exact zero _
  iterate 3 simp only [read, Bind.read, Bind.wire_host_eq]; exact (zero _).map.map
  split
  exacts [trivial, .ite trivial trivial]
theorem counts : Counts := by
  intro G κ Γ _ Yb _ _ L C nm Mac F expandA c code dg α B
  refine ⟨fun n h => ?_, fun d q one hd hq => ?_, fun m j pk h => ?_⟩
  · exact (strip_starts c code dg (h.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h))).of_le
      (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h)
  · replace hd : B.Calls isSign d := .of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h) hd
    refine ⟨Prog.Calls.of_le (o₂ := Bind.isDeliver) (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h)
      (Prog.Calls.bind_le (keys_calls c _) (fun ks => (hd.serve (layer_delivers c code dg ks) []).map) (by omega)),
      Prog.Calls.bind_le (keys_calls c _) (fun ks => (Bind.serve_budget (fun _ => 0) (fun x t => ⟨0, le_rfl,
        layer_oracles c code dg one ks x t, leaves_all (fun _ => le_rfl) _⟩) hq hd []).map) (by omega)⟩
  · replace h : B.Calls isSign m := .of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h) h
    refine aside_calls _ (Prog.Calls.bind_le (shut_calls ..) (fun k => Prog.Calls.bind_le (b := 0) (h.serve (k := 1 * 1) (fun x s => ?_) ([], none))
      (fun _ => trivial) le_rfl) (by omega))
    rw [mul_assoc]
    refine Prog.Calls.map ((host_signs c code dg C nm Mac F expandA _ x s.1).via ?_)
    rintro (z | ⟨i, m⟩)
    · exact .call_zero rfl _
    · exact .ite ((shut_calls ..).mono (Nat.zero_le _)) (.ite trivial (Prog.Calls.call _))
end Nunatak.Engine.Keygen.Signed
