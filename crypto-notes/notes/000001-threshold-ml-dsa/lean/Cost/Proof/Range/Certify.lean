import Cost.Proof.Range.Base
import Cost.Proof.Nilas.Certify
/-! # From code for four steps to a counted reduction, where some moves are ruled out -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Gyre (up' hosted run_hosted)
section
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
local instance : Data {x // bad x = false} := ⟨fun x => code x.1⟩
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
variable {g : ℕ} {more : Val → ℕ}
abbrev low (R' : Q' → Type) [∀ x, Data (R' x)] (g : ℕ) (more : Val → ℕ) : Port (Q' ⊕ Empty) (Two R' Void) :=
  Port.low (library g more) R' (2 ^ 17) Empty.elim fun _ _ => ()
omit [Nonempty α] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data α'] in
theorem lifted {T : β → γ → ℕ → Prop} {p : Prog Q' R' β} {m : Cost.Run γ} (h : Sim 0 (wire R' g more) T p m) :
    Sim 0 (low R' g more) T (p.via (up' R')) m := by
  induction h with
  | ret h => exact .ret h
  | @ask T x u k k' hc _ ih => exact Sim.ask (J := low R' g more) (x := Sum.inl x) hc fun r w hr => ih r w hr
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
omit [Nonempty α] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data α'] in
theorem ends_of {v p} {r : Rep β} {c n} [Inj Q'] (e : Ex lib 0 (wire R' g more) v p r c n) (u : ℕ) :
    Ends R' (library g more) (2 ^ 17) (fun y k => ∃ a, r a y.1 ∧ y.2 + k ≤ n + u) (run (library g more) c v) u :=
  run_library g more c ▸ Ends.mono (fun y k ⟨a, j, ⟨h1, h2⟩, h3⟩ => ⟨a, h1, by omega⟩) (e.out.ends
    (fun x _ e => ⟨e ▸ le_rfl, .inl ⟨x, e, fun r hr => ⟨r, rfl, hr⟩⟩⟩ : Grounded (library g more) R' (2 ^ 17) (wire R' g more)) u)
variable [Data I] [Nonempty I] [Data I'] [Nonempty α'] [Faithful I] [∀ x, Faithful (R x)] [Faithful Q'] [Faithful α']
theorem certify {first : I' → Prog Q' R' (I × σ)} {host : (x : Q) → σ → Prog Q' R' (R x × σ)} {last : α → σ → Prog Q' R' α'} {S : Rep σ}
    {M : Reduction} {o : Q → Bool} {n₀ b f qS W k T : ℕ} {τ : Q → ℕ} {out : α → ℕ} {ok : Val → Prop} {fine : α → Prop}
    (h₁ : ∀ i, Ex lib 0 (wire R' g more) (code i) (first i) (both (sized b) S) M.first n₀)
    (h₂ : ∀ y s t, o y → S s t → ∃ p, host y s = (·, s) <$> p ∧ Ex lib 0 (wire R' g more) (pair (code y) t) p (sized (2 ^ 17)) M.ans (τ y))
    (h₃ : ∀ y s t, ¬ o y → bad y = false → S s t → Ex lib 0 (wire R' g more) (pair (code y) t) (host y s) (both (sized b) S) M.host f)
    (h₄ : ∀ a s t, S s t → Ex lib 0 (wire R' g more) (pair (code a) t) (last a s) (fun x w => w = code x ∧ w.size + (code a).size ≤ out a) M.last (out a))
    (hb : 2 ^ 17 ≤ b) (hW : ∀ y, ¬ o y → bad y = false → (code y).size ≤ W) (hk : ∀ a, fine a → 2 * out a ≤ k)
    (hok : ∀ s t, S s t → M.Quick R R' (library g more) o (2 ^ 17) (2 ^ 17) (fun y => τ y + (code y).size) t → ok t)
    (hT : n₀ + 2 ^ 18 + (qS * (f + W) + k) ≤ T) {A : I → Prog Q R α} (hA : ∀ i, Law.Calls (!o ·) (A i) qS ∧ Law.Calls bad (A i) 0 ∧ Leaves fine (A i)) :
    M.Costs I' α' R' (library g more) o (2 ^ 17) b A (2 ^ 18) T ok ∧ ∀ i : I', (code i).size ≤ 2 ^ 18 →
      Close (2 ^ 17) 0 (first i >>= fun y => (A y.1).serve host y.2 >>= fun r => last r.1 r.2)
        ((M.layer (library g more) o : Layer I R α I' R' α').run A i) := by
  have up {δ : Type} {v p} {r : Rep δ} {c n} (e : Ex lib 0 (wire R' g more) v p r c n) :=
    lifted (run_library g more c ▸ e.out : Sim _ _ _ _ (run (library g more) c v))
  have C : Certified (library g more) 0 M (fun x : {x // bad x = false} => o x.1) (hosted first (fun x => host x.1) last) (low R' g more)
      (fun k s t => k = 0 ∧ S s t) (2 ^ 18) (n₀ + 2 ^ 18) b (fun y => τ y.1 + (code y.1).size) (fun y => f + (code y.1).size) fun a => 2 * out a := ⟨
    fun i hi => (up (h₁ i)).mono fun y z j ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, 0, ⟨rfl, h2⟩, by omega⟩,
    fun y s t k hy hS => by
      obtain ⟨p, e, h⟩ := h₂ y.1 s t hy hS.2
      change Sim _ _ _ ((host _ s).via _) _
      rw [e, run_library]
      exact lifted (h.out.left (·, s) fun r z j ⟨u, u'⟩ => ⟨sized_le hb u, rfl, by change z.2 + (code y.1).size + j ≤ _; omega⟩),
    fun y s t k hy hS => (up (h₃ y.1 s t hy y.2 hS.2)).mono fun r z j ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨h1, 0, ⟨rfl, h2⟩, by change z.2 + (code y.1).size + j + 0 ≤ _; omega⟩,
    fun a s t k hS => (up (h₄ a s t hS.2)).mono fun r z j ⟨h1, h2⟩ => ⟨h1.1, by have := h1.2; omega⟩⟩
  have H := C.sound (A := fun i => narrow bad (A i)) (N := qS * (f + W) + k) Lands.rfl (fun z => z.elim) (fun z => z.elim) fun i =>
    narrow_charged (fee := fun y => f + (code y).size) (hA i).2.1 (Charged.of_calls (bad := bad) (fun y hy hb => by have := hW y hy (by simpa using hb); omega)
      (hA i).1 (hA i).2.1 (spends_mono hk (Short.spends_of_leaves (hA i).2.2)))
  refine ⟨costs_mono (fun i hi => Ends.mono (fun r m u => ⟨u.1, u.2.1, narrow_own (hA _).2.1 u.2.2⟩) (H.1 ok (fun k s t hS _ => hok s t hS.2 fun y hy => by
    obtain ⟨p, -, h⟩ := h₂ y s t hy hS.2
    exact Ends.mono (fun z k ⟨a, h1, h2⟩ => ⟨by beta_reduce; omega, ⟨a, h1.1.symm⟩, h1.2⟩) (ends_of h _)) i hi)) hT, fun i hi σ' h s hρ φ hφ => ?_⟩
  have := H.2 i hi σ' h s hρ φ hφ
  rw [zero_mul, run_hosted] at this
  have e₁ := ((Alike.bind_right (first i) fun y => (narrow_serve host y.2 (hA y.1).2.1).bind_left (fun r => last r.1 r.2)).lawWith_eq h s)
  let L : Layer I R α I' R' α' := M.layer (library g more) o
  have e₂ : lawWith h ((M.layer (library g more) (fun x : {x // bad x = false} => o x.1) : Layer I _ α I' R' α').run (fun i => narrow bad (A i)) i) s =
      lawWith h (L.run A i) s := by
    exact ((((Alike.bind_right (L.first i) fun y => (narrow_serve L.host y.2 (hA y.1).2.1).bind_left (fun r => L.last r.1 r.2)).serve_left
      (keeps L.ν) fun _ => none).fmap Prod.fst).lawWith_eq h s :)
  exact (e₂ ▸ e₁ ▸ this :)
end
end Cost.Range
