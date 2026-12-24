import Sponge.FiveDef
import OneOracle.Upper
import Moulin.JSim
/-! The chunks that the simulator asks for one call of the permutation have one input, so they read one entry of the table. -/
namespace Threshold.Moulin.Ora
open Skel Classical E2E Quant.Cnt OneOracle Sponge

theorem one_input (L : Nat) (σ : Sim) (p : PQ) : ∃ x, Asks (·.2.1 = x) (Five.step L σ p) := by
  obtain ⟨_ | _, y⟩ := p <;> simp only [Five.step] <;> split
  · exact ⟨[], trivial⟩
  · exact ⟨[], fun _ => trivial⟩
  · exact ⟨[], trivial⟩
  · cases Five.capped L σ y with
    | none => exact ⟨[], fun _ => trivial⟩
    | some l =>
      dsimp only
      cases Five.parse l with
      | none => exact ⟨[], fun _ => trivial⟩
      | some z =>
        refine ⟨z.2.1, fun _ => LazyTools.asks_map (LazyTools.asks_map (LazyTools.asks_mapM _ fun _ _ => ?_) _) _⟩
        exact ⟨rfl, fun _ => trivial⟩
variable {D R Q Z S F : Type} {A : Prog (D ⊕ PQ) (R ⊕ St) F} {q n : Nat}
theorem paid {a b : D → Nat} (h0 : A.Budget (onCmd a) 0) (h : A.Budget (onCmd b) n) (c : Nat) : A.Budget (onCmd fun x => a x + c * b x) (c * n) := by
  have k := h0.add (h.scale c)
  rw [Nat.zero_add] at k
  rwa [show (onCmd fun x => a x + c * b x) = fun x => onCmd a x + c * onCmd b x from funext fun x => by cases x <;> rfl]
variable {xof : XQ → D} {get : R → Option Y} {st : Sb → S → D → Prog Q Z (R × S)} {ψ : S → Nat} {d : D → Nat}
  (hx : ∀ s p v, RP none' False (fun r => ψ r.2) (ψ s) fun sb => st (setAt sb (keyOf p.2.1) v) s (xof p))
include hx
theorem lift_rp {α : Type} {x : Bytes} {T : Orc α} (h : Asks (·.2.1 = x) T) (v s) :
    RP none' False (fun r => ψ r.2) (ψ s) fun sb => (Sponge.lift xof get T).via (st (setAt sb (keyOf x) v)) s := by
  induction T generalizing s with
  | ret a => exact .ret (a, s) (Nat.le_refl _)
  | coin e k ih => exact .coin e fun b _ => ih b (h b) s
  | ask p k ih =>
    simp only [Sponge.lift, Prog.via]
    refine (h.1 ▸ hx s p v).bind fun r => ?_
    cases get r.1 with
    | none => exact .coin Dist.zero fun b _ => b.elim
    | some y => exact ih y (h.2 y) r.2
omit hx in
theorem joined_rp {L : Nat} (h : ∀ s c, RP none' False (fun r => ψ r.2) (d c + ψ s) (st · s c))
    (hx : ∀ s p v, RP none' False (fun r => ψ r.2) (ψ s) fun sb => st (setAt sb (keyOf p.2.1) v) s (xof p))
    (hq : A.Budget isPerm q) (hn : A.Budget (onCmd d) n) (T s) :
    RP none' False none' (q + n + ψ s) fun sb => (Five.joined L xof get T A).via (st sb) s := by
  simp only [Five.joined, Prog.map, via_bind]
  refine RP.bind (m := none') ?_ fun r => .ret (r.1.1, r.2) (Nat.le_refl _)
  generalize Sim.start T = σ
  induction A generalizing q n σ s with
  | ret o => exact .ret ((o, σ), s) (Nat.zero_le _)
  | coin e k ih => exact .coin e fun b hb => ih b (hq b hb) (hn b hb) _ _
  | ask c k ih =>
    cases c with
    | inl c =>
      have l : d c ≤ n := hn.1
      exact .more (((h s c).frame (q + (n - d c))).bind fun r => .more (ih _ (hq.2 _) (hn.2 _) r.2 σ)
        (Nat.le_of_eq (Nat.add_comm ..))) (by omega)
    | inr p =>
      have l : 1 ≤ q := hq.1
      obtain ⟨x, a⟩ := one_input L σ p
      simp only [Prog.via, via_bind, passoc, Prog.bind]
      exact .more (((RP.read (keyOf x) fun v => lift_rp hx a v s).frame (q - 1 + n)).bind fun r => .more (ih _ (hq.2 _) (hn.2 _) r.2 r.1.2)
        (Nat.le_of_eq (Nat.add_comm ..))) (by omega)
end Threshold.Moulin.Ora
