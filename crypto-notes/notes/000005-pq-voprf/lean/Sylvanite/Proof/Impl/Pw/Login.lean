import Sylvanite.Spec.Lemmas.Code.Pw.Login
import Sylvanite.Proof.Impl.Pw.Envelope
import Sylvanite.Spec.Passwords.Login
/-! Steps for proofs about parties and parsers. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw
variable {𝒪 : List Byte → Block} [Hashing 𝒪]
variable {η K St SK κ D : Type} {I : host.Host η K St SK} (H : HostSpec I)
theorem does_bind {ρ α τ} {x : Result (Res ρ × η)} {h : η} {p : Party K St SK α} {v : ρ → α} {ok}
    (hx : H.Does x h p v ok) {k : Res ρ × η → Result τ} {Q : τ → Prop}
    (h₁ : ∀ a h', exec H.ans p.run h = some (.ok (v a), h') → ok a → k (.Ok a, h') ⦃ t => Q t ⦄)
    (h₂ : ∀ x e h', errV x = some e → exec H.ans p.run h = some (.error e, h') → k (.Err x, h') ⦃ t => Q t ⦄) :
    (x >>= k) ⦃ t => Q t ⦄ := by
  refine WP.spec_bind hx ?_
  rintro ⟨r, h'⟩ ⟨⟨e, e1, e2⟩, k1⟩
  cases r with
  | Ok o => cases e1; exact h₁ o h' e2 (k1 _ rfl)
  | Err x => obtain ⟨e', h1, rfl⟩ := resV_err_eq e1; exact h₂ x e' h' h1 e2
theorem gives_bind {ρ α τ} {x : Result (Res ρ)} {p : Party K St SK α} {v : ρ → α} {ok}
    (hx : H.Gives x p v ok) {k : Res ρ → Result τ} {Q : τ → Prop}
    (h₁ : ∀ a, (∀ h, exec H.ans p.run h = some (.ok (v a), h)) → ok a → k (.Ok a) ⦃ t => Q t ⦄)
    (h₂ : ∀ x e, errV x = some e → (∀ h, exec H.ans p.run h = some (.error e, h)) → k (.Err x) ⦃ t => Q t ⦄) :
    (x >>= k) ⦃ t => Q t ⦄ := by
  refine WP.spec_bind hx ?_
  rintro r ⟨⟨e, e1, e2⟩, k1⟩
  cases r with
  | Ok o => cases e1; exact h₁ o e2 (k1 _ rfl)
  | Err x => obtain ⟨e', h1, rfl⟩ := resV_err_eq e1; exact h₂ x e' h1 e2

attribute [-simp] ExceptT.run_bind ExceptT.run_map ExceptT.run_pure ExceptT.run_throw ExceptT.run_lift

theorem make_val {T} (n : Usize) (l : List T) (h) : (Array.make n l h).to_slice.val = l := by
  simp [Array.to_slice, Array.make]
attribute [scalar_tac_simps] deref_val
attribute [simp] deref_sV
theorem parser_step {α β} (p : Parser α) (f : α → Parser β) (b : Bytes) :
    (p >>= f) b = match p b with | .ok o => f o.1 o.2 | .error e => .error e := by
  show p b >>= _ = _
  cases p b <;> rfl
theorem parser_all {α} (p : Parser α) (b : Bytes) : p.all b =
    match p b with | .ok o => if o.2 = [] then .ok o.1 else .error .malformed | .error e => .error e := by
  unfold Parser.all; cases p b <;> rfl
theorem parser_map {α β} (f : α → β) (p : Parser α) (b : Bytes) :
    (f <$> p) b = match p b with | .ok o => .ok (f o.1, o.2) | .error e => .error e := by
  show p b >>= _ = _
  cases p b <;> rfl
/-- One reader in a chain: an error ends the chain with the parser's error. -/
theorem reads_bind {ρ α τ} {x : Result (Res (ρ × Str))} {b : Str} {p : Parser α} {v : ρ → α} {ok}
    (hx : Reads x b p v ok) {k : Res (ρ × Str) → Result τ} {Q : τ → Prop}
    (h₁ : ∀ a r, p (sV b) = .ok (v a, sV r) → r.val <:+ b.val → ok a → k (.Ok (a, r)) ⦃ t => Q t ⦄)
    (h₂ : ∀ x e, errV x = some e → p (sV b) = .error e → k (.Err x) ⦃ t => Q t ⦄) : (x >>= k) ⦃ t => Q t ⦄ := by
  refine WP.spec_bind hx fun r ⟨e, h⟩ => ?_
  cases r with
  | Ok o => exact h₁ o.1 o.2 (Option.some.inj e).symm (h _ rfl).1 (h _ rfl).2
  | Err x => obtain ⟨e', h1, h2⟩ := resV_err_eq e; exact h₂ x e' h1 h2
theorem vec_clone {T} (C : core.clone.Clone T) (v : alloc.vec.Vec T) (h : ∀ x, C.clone x = .ok x) :
    alloc.vec.CloneVec.clone C v = .ok v := by
  obtain ⟨s, e, rfl⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := C.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e]
theorem buf_clone (v : Buf) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = .ok v := vec_clone _ _ fun _ => rfl

end Sylvanite.Impl.Pw
