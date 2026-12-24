import Cost.Proof.Leak.Plan
/-! # Programs that make no bad call -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Val Cost.Mldsa Cost.Ladder
open Cost.Short (pairOf)
open Cost.Nilas (lib)
open Data (code)
variable {I Q α I' Q' α' β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {bad : Q → Bool}
/-- The program with its calls read as calls that are not bad. -/
def narrow [Nonempty α] (bad : Q → Bool) : Prog Q R α → Prog {x // bad x = false} (fun x => R x.1) α
  | .ret a => .ret a | .draw l k => .draw l fun b => narrow bad (k b)
  | .ask x k => if h : bad x = false then .ask ⟨x, h⟩ fun r => narrow bad (k r) else .ret (Classical.arbitrary α)
theorem not_bad {x : Q} (h : (bad x).toNat ≤ 0) : bad x = false := by cases e : bad x <;> simp_all
variable [Nonempty α]
theorem narrow_serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) : ∀ {p : Prog Q R α} s, Law.Calls bad p 0 →
    Alike ((narrow bad p).serve (fun x : {x // bad x = false} => h x.1) s) (p.serve h s)
  | .ret _, _, _ => .refl _
  | .draw l k, s, u => Alike.draw l fun b hb => narrow_serve h s (u b hb)
  | .ask x k, s, u => by
    have e := not_bad u.1
    rw [narrow, dif_pos e]
    exact Alike.bind_right _ fun r => narrow_serve h r.2 (by simpa [e] using u.2 r.1)
theorem narrow_charged {o : Q → Bool} {fee out} : ∀ {p : Prog Q R α} {N}, Law.Calls bad p 0 → Charged o fee out p N →
    Charged (fun x => o x.1) (fun x => fee x.1) out (narrow bad p) N
  | .ret _, _, _, c => c
  | .draw l k, _, u, c => fun b hb => narrow_charged (u b hb) (c b hb)
  | .ask x k, _, u, c => by
    have e := not_bad u.1
    have u' (r) : Law.Calls bad (k r) 0 := by simpa [e] using u.2 r
    rw [narrow, dif_pos e]
    change ite _ _ _ at c ⊢
    split_ifs at c ⊢
    exacts [fun r => narrow_charged (u' r) (c r), ⟨c.1, fun r => narrow_charged (u' r) (c.2 r)⟩]
variable [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data Q'] [∀ x, Data (R' x)] [Data α']
instance narrowData : Data {x // bad x = false} := ⟨fun x => code x.1⟩
theorem narrow_own {E ρ b ok} {M : Reduction} {o : Q → Bool} : ∀ {p : Prog Q R α} {s n}, Law.Calls bad p 0 →
    M.Own α' R' E (fun x : {x // bad x = false} => o x.1) ρ b ok (narrow bad p) s n → M.Own α' R' E o ρ b ok p s n
  | .ret _, _, _, _, h => h
  | .draw l k, _, _, u, h => ⟨h.1, fun c hc => narrow_own (u c hc) (h.2 c hc)⟩
  | .ask x k, _, _, u, h => by
    have e := not_bad u.1
    have u' (r) : Law.Calls bad (k r) 0 := by simpa [e] using u.2 r
    rw [narrow, dif_pos e] at h
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    change ite _ _ _ at h2 ⊢
    split_ifs at h2 ⊢
    exacts [fun r => narrow_own (u' r) (h2 r), Ends.mono (fun r m v => ⟨v.1, v.2.1, narrow_own (u' _) v.2.2⟩) h2]
end Cost.Leak
