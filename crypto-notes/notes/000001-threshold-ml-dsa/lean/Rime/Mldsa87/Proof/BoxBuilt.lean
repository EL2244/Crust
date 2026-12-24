import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.BoxSpec
import Shared.Circuit.Base1
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Finset Function Shared.Games Common
namespace Built
variable {ρ : Row} {W : World ρ.n} {Q α : Type} {R : Q → Type} {c : Q → Bool}

theorem calls_pick {a : ℕ} (hash : Bytes → Prog Q R Out) (h : ∀ y, Law.Calls c (hash y) a) (filt : ℕ) (x : Bytes) :
    Law.Calls c (pick hash filt x) (2 * a) := by
  unfold pick
  exact calls_le (Law.calls_map.2 (h x)) (fun _ => calls_le (h _) (fun _ => calls_pure (n := 0) _) le_rfl) (by omega)
theorem calls_accepted {a : ℕ} (hash : Bytes → Prog Q R Out) (h : ∀ y, Law.Calls c (hash y) a) (k : PK) (mu : Dig) (y : Bytes) :
    Law.Calls c (accepted hash k mu y) (2 * a) := by
  unfold accepted
  cases Strong.sigDecode y with
  | none => exact calls_pure _
  | some s => exact calls_le (h _) (fun _ => calls_le (h _) (fun _ => calls_pure (n := 0) _) le_rfl) (by omega)
theorem calls_ending {a : ℕ} {κ : Type} (s : Front ρ W κ) (hash : Bytes → Prog Q R Out) (h : ∀ y, Law.Calls c (hash y) a) (o) :
    Law.Calls c (s.ending hash o) (2 * a) := by
  unfold Front.ending
  cases s.img with
  | none => exact calls_pure _
  | some img => exact Law.calls_map.2 (calls_accepted hash h _ _ _)
theorem calls_draw {β : Type} {p : PMF β} {f : β → Prog Q R α} {k : ℕ} (h : ∀ v, Law.Calls c (f v) k) :
    Law.Calls c (sample p >>= f) k := calls_le (n := 0) (calls_sample p) h (by omega)
theorem toNat_zero {b : Bool} (h : ¬ b = true) : b.toNat ≤ 0 := by cases b <;> simp_all
theorem steps_of {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool}
    {c : Q' ⊕ L.Z → Bool} {w : ℕ} (first : ∀ i, Law.Calls c (L.first i) w) (host : ∀ x s, ¬ o x → Law.Calls c (L.host x s) w)
    (last : ∀ a s, Law.Calls c (L.last a s) w) : L.Steps o c (fun _ => True) w :=
  ⟨fun i => spends_of (first i) (leaves_true _), fun x s n _ => spends_of (host x s n) (leaves_true _), fun a s _ => last a s⟩
variable (C' : PieceSet (Gs ρ W))
structure TokCost (c : Tokens.Call ρ W.qC ⊕ Low ρ W → Bool) (a b d : ℕ) : Prop where
  low : ∀ z, Law.Calls c (low' z) a
  oracle : ∀ x : Tokens.Call ρ W.qC, x.isOra → Law.Calls c (token x) b
  other : ∀ x : Tokens.Call ρ W.qC, ¬ x.isOra → Law.Calls c (token x) d
theorem calls_tokens {c : Tokens.Call ρ W.qC ⊕ Low ρ W → Bool} {a b d : ℕ} (h : TokCost c a b d) (x : Call ρ W)
    (s : (toTokens C').σ) (o : ¬ x.isOra) :
    Law.Calls c ((toTokens C').host x s) (a + b + ρ.K * b + (d + (a + ρ.K * (2 * a)))) := by
  cases x
  case f | gm | ct | digits | offset => exact absurd rfl o
  case tries | deal | load | activate => exact calls_pure _
  case commit i S =>
    dsimp only [toTokens]
    split
    · refine calls_draw fun v => ?_
      split
      · exact calls_pure _
      · split
        · exact Law.calls_mono (Law.calls_map.2 (h.other _ (by simp [Tokens.Call.isOra]))) (by omega)
        · exact Law.calls_map.2 (calls_sample _)
    · exact calls_pure _
  case askOff n ct c =>
    dsimp only [toTokens]
    split
    · refine calls_draw fun v => ?_
      split
      · exact calls_pure _
      · exact Law.calls_map.2 (calls_sample _)
    · exact calls_pure _
  case ask n tk mu =>
    dsimp only [toTokens]
    split
    next i sl _ =>
      have rest (u : Mixes ρ) (v : Option (Cores ρ × Cores ρ)) (m : ℕ) :
          Law.Calls c (v.elim (pure (some none, { s with book := s.book.stop n })) fun v => do
            let y ← low' (Low.offsets tk mu)
            let p ← each ρ.K fun k => pick (fun y => low' (Low.f y)) ρ.filt (points s.k.A sl.total mu y u k)
            (fun r => (some (some r.1), { s with book := r.2.1, x := (s.x.1, r.2.2) })) <$>
              sample (respond s.book s.x.2 n sl (tk, mu) (Front.share s i sl.S) v (points s.k.A sl.total mu y u) p))
            (m + (a + ρ.K * (2 * a))) := by
        cases v with
        | none => exact calls_pure _
        | some v =>
          refine calls_le (n := a) (m := ρ.K * (2 * a)) (h.low _) (fun y => ?_) (by omega)
          refine calls_le (n := ρ.K * (2 * a)) (m := 0) (calls_each fun k => calls_pick (fun y => low' (Low.f y)) (fun y => h.low _) _ _)
            (fun p => Law.calls_map.2 (calls_sample _)) (by omega)
      refine calls_le (n := a) (m := b + ρ.K * b + (d + (a + ρ.K * (2 * a)))) (h.low _) (fun g => ?_) (by omega)
      refine calls_le (n := b) (m := ρ.K * b + (d + (a + ρ.K * (2 * a)))) (h.oracle _ rfl) (fun ct => ?_) (by omega)
      refine calls_le (n := ρ.K * b) (m := d + (a + ρ.K * (2 * a))) (calls_each fun k => h.oracle _ rfl) (fun u => ?_) le_rfl
      split
      · split
        · exact calls_le (n := d) (m := 0 + (a + ρ.K * (2 * a))) (Law.calls_map.2 (h.other _ (by simp [Tokens.Call.isOra])))
            (fun v => rest u v 0) (by omega)
        · exact calls_draw fun v => rest u v d
      · exact calls_pure _
    · exact calls_pure _
variable {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)
structure IdealCost (c : Ideal.Call ρ W.qC ⊕ Fin W.qC × Dig → Bool) (a b d : ℕ) : Prop where
  side : ∀ z, Law.Calls c (call (Sum.inr z) : Y ρ W Dig) a
  oracle : ∀ x : Ideal.Call ρ W.qC, x.isOra → Law.Calls c (below x) b
  other : ∀ x : Ideal.Call ρ W.qC, ¬ x.isOra → Law.Calls c (below x) d
theorem calls_ideal {c : Ideal.Call ρ W.qC ⊕ Fin W.qC × Dig → Bool} {a b d : ℕ} (h : IdealCost c a b d) (x : Call ρ W)
    (s : (toIdeal C' O).σ) (o : ¬ x.isOra) :
    Law.Calls c ((toIdeal C' O).host x s) (b + a + ρ.K * b + (d + (ρ.K * b + ρ.K * (2 * b)))) := by
  cases x
  case f | gm | ct | digits | offset => exact absurd rfl o
  case tries | load => exact calls_pure _
  case deal img =>
    dsimp only [toIdeal]
    split
    · exact Law.calls_mono (Law.calls_map.2 (h.other _ (by simp [Ideal.Call.isOra]))) (by omega)
    · exact calls_pure _
  case commit i S =>
    dsimp only [toIdeal]
    split
    · refine calls_draw fun v => ?_
      split
      · exact calls_pure _
      · exact Law.calls_map.2 (calls_sample _)
    · exact calls_pure _
  case activate tk total lists =>
    dsimp only [toIdeal]
    split
    · exact Law.calls_mono (Law.calls_map.2 (h.other _ (by simp [Ideal.Call.isOra]))) (by omega)
    · exact calls_pure _
  case askOff n ct c =>
    dsimp only [toIdeal]
    split
    · refine calls_draw fun v => ?_
      split
      · exact calls_pure _
      · exact Law.calls_map.2 (calls_sample _)
    · exact calls_pure _
  case ask n tk mu =>
    dsimp only [toIdeal]
    split
    next i sl _ =>
      refine calls_le (n := b) (m := a + ρ.K * b + (d + (ρ.K * b + ρ.K * (2 * b)))) (h.oracle _ rfl) (fun g => ?_) (by omega)
      refine calls_le (n := a) (m := ρ.K * b + (d + (ρ.K * b + ρ.K * (2 * b)))) (h.side _) (fun ct => ?_) (by omega)
      refine calls_le (n := ρ.K * b) (m := d + (ρ.K * b + ρ.K * (2 * b))) (calls_each fun k => h.oracle _ rfl) (fun u => ?_) le_rfl
      split
      · refine calls_draw fun v => ?_
        split
        · exact calls_pure _
        · split
          · exact Law.calls_mono (Law.calls_map.2 (h.other _ (by simp [Ideal.Call.isOra]))) (by omega)
          · refine calls_le (n := ρ.K * b) (m := ρ.K * (2 * b)) (calls_each fun k => h.oracle _ rfl) (fun y => ?_) (by omega)
            exact calls_le (n := ρ.K * (2 * b)) (m := 0) (calls_each fun k => calls_pick (fun y => below (Ideal.Call.f y))
              (fun y => h.oracle _ rfl) _ _) (fun p => Law.calls_map.2 (calls_sample _)) (by omega)
      · exact calls_pure _
    · exact calls_pure _
end Built
open Rime.Mldsa87.Box.Built in
theorem shape (_G : Given) : Shape := by
  intro ρ W C' Cn _ _ O
  have zero {Q R : Type} {c : Q → Bool} {V : Q → Type} {p : Prog Q V R} (h : Law.Calls c p 0) (w : ℕ) : Law.Calls c p w :=
    Law.calls_mono h (Nat.zero_le _)
  refine ⟨⟨⟨fun s x o => ?_, fun t x k o => ?_⟩, ?_, ?_, ?_⟩, ⟨⟨fun s x o => ?_, fun t x k o => ?_⟩, ?_, ?_, ?_⟩, fun _ => rfl, fun z => ?_⟩
  · cases x
    all_goals first
      | (simp [Call.isOra] at o; done)
      | rfl
  · cases x
    all_goals first
      | (simp [Call.isOra] at o; done)
      | exact weigh_side _ (le_max_right _ _)
      | (dsimp only [overTokens]; split
         · first | exact weigh_below rfl (le_max_left _ _) | exact weigh_map _ (weigh_side _ (le_max_right _ _))
         · trivial)
  · exact steps_of (fun i => zero (calls_draw fun _ => calls_draw fun _ => calls_draw fun _ => calls_pure _) _)
      (fun x s o => Law.calls_mono (calls_tokens C' (a := 1) (b := 1) (d := 0) ⟨fun z => calls_one _, fun x _ => calls_one _,
        fun x h => calls_call _ (toNat_zero h)⟩ x s o) (by omega))
      fun a s => Law.calls_mono (calls_ending (a := 1) _ _ (fun y => calls_one _) _) (by omega)
  · exact steps_of (fun i => zero (calls_draw fun _ => calls_draw fun _ => calls_draw fun _ => calls_pure _) _)
      (fun x s o => Law.calls_mono (calls_tokens C' (a := 0) (b := 1) (d := 0) ⟨fun z => calls_call _ (Nat.le_of_eq rfl),
        fun x _ => calls_one _, fun x h => calls_call _ (toNat_zero h)⟩ x s o) (by omega))
      fun a s => Law.calls_mono (calls_ending (a := 0) _ _ (fun y => calls_call _ (Nat.le_of_eq rfl)) _) (by omega)
  · exact steps_of (fun i => zero (calls_draw fun _ => calls_draw fun _ => calls_draw fun _ => calls_pure _) _)
      (fun x s o => Law.calls_mono (calls_tokens C' (a := 0) (b := 0) (d := 1) ⟨fun z => calls_call _ (Nat.le_of_eq rfl),
        fun x h => calls_call _ (toNat_zero (show ¬ (!x.isOra) = true by simp [h])), fun x _ => calls_one _⟩ x s o) (by omega))
      fun a s => Law.calls_mono (calls_ending (a := 0) _ _ (fun y => calls_call _ (Nat.le_of_eq rfl)) _) (by omega)
  · cases x
    all_goals first
      | (simp [Call.isOra] at o; done)
      | rfl
  · cases x
    all_goals first
      | (simp [Call.isOra] at o; done)
      | exact weigh_below rfl (le_max_left _ _)
      | (dsimp only [overIdeal]; split
         · exact weigh_side _ (le_max_right _ _)
         · trivial)
  · exact steps_of (fun i => zero (calls_draw fun _ => calls_pure _) _)
      (fun x s o => Law.calls_mono (calls_ideal C' O (a := 1) (b := 1) (d := 0) ⟨fun z => calls_one _, fun x _ => calls_one _,
        fun x h => calls_call _ (toNat_zero h)⟩ x s o) (by omega)) fun a s => calls_pure _
  · exact steps_of (fun i => zero (calls_draw fun _ => calls_pure _) _)
      (fun x s o => Law.calls_mono (calls_ideal C' O (a := 0) (b := 1) (d := 0) ⟨fun z => calls_call _ (Nat.le_of_eq rfl),
        fun x _ => calls_one _, fun x h => calls_call _ (toNat_zero h)⟩ x s o) (by omega)) fun a s => calls_pure _
  · exact steps_of (fun i => zero (calls_draw fun _ => calls_pure _) _)
      (fun x s o => Law.calls_mono (calls_ideal C' O (a := 0) (b := 0) (d := 1) ⟨fun z => calls_call _ (Nat.le_of_eq rfl),
        fun x h => calls_call _ (toNat_zero (show ¬ (!x.isOra) = true by simp [h])), fun x _ => calls_one _⟩ x s o) (by omega)) fun a s => calls_pure _
  · cases z <;> exact ⟨inferInstance, inferInstance, rfl⟩
end Rime.Mldsa87.Box
