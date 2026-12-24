import Sylvanite.Proof.Math.Passwords.Aided.MidKit
/-! The game of the many on numbers, and the layer over the game of the one, make the same calls. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc
open Sylvanite.Comp hiding pure

variable {α β γ δ ε : Type}

/-- Calls with a flag, which says that the layer makes them. -/
abbrev LabR := SumR (fun q : Bool × Call ℕ Tagged ℕ => q.2.Ans) fun _ : Bytes × Bytes => Option ℕ
abbrev Lab := Comp ((Bool × Call ℕ Tagged ℕ) ⊕ Bytes × Bytes) LabR

def Call.mine : Call ℕ Tagged ℕ → Prop
  | .oprf .gen | .oprf (.corrupt _) | .oprf (.evaluate ..) => False
  | .oprf (.finalize st _) => st.2 = true
  | _ => True

def Call.flagged (b : Bool) : ∀ c : Call ℕ Tagged ℕ, c.Ans → Prop
  | .oprf (.blind ..), r => ∀ o ∈ r, o.2.2 = b
  | c, r => c.fit r

theorem Call.flagged.fit {b} {c : Call ℕ Tagged ℕ} {r} (h : c.flagged b r) : c.fit r := by
  rcases c with _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> first | exact h | trivial

inductive Fb (Ψ : α → β → Prop) : Hushed ℕ Tagged ℕ α → Lab β → Prop
  | pure {a b} : Ψ a b → Fb Ψ (.pure a) (.pure b)
  | sample {ι : Type} (p : PMF ι) {k k'} : (∀ r ∈ p.support, Fb Ψ (k r) (k' r)) → Fb Ψ (.sample p k) (.sample p k')
  | query (b : Bool) (c) {k k'} : (b → c.mine) → (∀ r, c.flagged b r → Fb Ψ (k r) (k' r)) →
      Fb Ψ (.query (.inl c) k) (.query (.inl (b, c)) k')
  | again (x) {k k'} : (∀ r, Fb Ψ (k r) (k' r)) → Fb Ψ (.query (.inr x) k) (.query (.inr x) k')

namespace Fb
variable {Φ : α → β → Prop} {Ψ : γ → δ → Prop} {c c'}
theorem bind (h : Fb Φ c c') {f f'} (hf : ∀ a b, Φ a b → Fb Ψ (f a) (f' b)) : Fb Ψ (c >>= f) (c' >>= f') := by
  induction h with
  | pure h => exact hf _ _ h
  | sample p _ ih => exact .sample p ih
  | query b c x _ ih => exact .query b c x ih
  | again x _ ih => exact .again x ih
theorem map (h : Fb Φ c c') {f : α → γ} {f' : β → δ} (hf : ∀ a b, Φ a b → Ψ (f a) (f' b)) : Fb Ψ (f <$> c) (f' <$> c') :=
  h.bind fun a b e => .pure (hf a b e)
theorem mono {Φ' : α → β → Prop} (h : Fb Φ c c') (e : ∀ a b, Φ a b → Φ' a b) : Fb Φ' c c' := by
  simpa using h.bind (Ψ := Φ') (f := Comp.pure) (f' := Comp.pure) fun a b x => .pure (e a b x)
theorem of_again {x k l} (h : Fb Φ (.query (.inr x) k) l) : ∃ k', l = .query (.inr x) k' ∧ ∀ r, Fb Φ (k r) (k' r) := by
  cases h with | again _ f => exact ⟨_, rfl, f⟩
end Fb

def theirs (p : Hon ℕ Tagged ℕ α) : Lab α := p.subst fun c => Comp.ask (R := LabR) (.inl (false, c))

theorem Fb.of_bis {Φ : α → β → Prop} {p p'} (h : Bis Φ p p') : Fb Φ (aloud p) (theirs p') := by
  induction h with
  | pure h => exact .pure h
  | query q _ ih => exact .query false q nofun fun r _ => ih r
  | sample p _ ih => exact .sample p fun r _ => ih r

theorem Fb.of_sp {P : α → Prop} {w n} {p : Hon ℕ Tagged ℕ α} (h : SP w Call.fit P p n) :
    Fb (fun a b => a = b ∧ P a) (aloud p) (theirs p) := by
  induction p generalizing n with
  | pure a => exact .pure ⟨rfl, h⟩
  | query q k ih => exact .query false q nofun fun r e => ih r (h.2 r e.fit)
  | sample p k ih => exact .sample p fun r e => ih r (h r e)

variable {Leak O : Type} {M : Model Bytes H} {W : World Bytes H O} (hard : Stretch → Bytes → Bytes → Bytes)
  (S : Scheme Bytes H Leak) (X : Simulator M W Leak) (ver : Bool)

noncomputable def lab : ∀ q, Mid X → W.M.Prog (LabR q × Mid X)
  | .inl q, s => midCall hard S X ver q.1 q.2 s
  | .inr _, s => pure (s.last, s)

theorem lab_theirs (p : Hon ℕ Tagged ℕ α) (s) :
    (theirs p).sim (lab hard S X ver) s = p.sim (midCall hard S X ver false) s := by
  induction p generalizing s with
  | pure a => rfl
  | query q k ih => exact congrArg (midCall hard S X ver false q s >>= ·) (funext fun o => ih _ _)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun r => ih r _)

/-- Handles are the numbers, and flagged sessions are the layer's. -/
structure Diag (T : Tab ℕ Tagged ℕ) (s : HS X) (μ : Mid X) : Prop where
  eq : μ.1 = s
  sks : T.sks.length = s.2.2.keys.length
  ks : T.ks.length = s.2.2.held.length
  sts : T.sts.length = s.2.2.sessions.length
  sk : ∀ a j, T.IsSK a j → a = j
  k : ∀ a j, T.IsK a j → a = j
  st : ∀ a j, T.IsSt a j → a.1 = j ∧ (a.2 → j ∈ μ.2)

theorem get_snoc {τ} {l : List (Option τ)} {o : Option τ} {a} {j : ℕ} (h : (l ++ [o])[j]? = some (some a)) :
    l[j]? = some (some a) ∨ j = l.length ∧ o = some a := by
  rcases lt_trichotomy j l.length with e | rfl | e
  · exact .inl (by rwa [List.getElem?_append_left e] at h)
  · exact .inr ⟨rfl, by simpa using h⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

def Latest : ∀ c : Call ℕ Tagged ℕ, c.Ans → Mid X → Prop
  | .oprf (.validate ..), r, μ => μ.last = r
  | _, _, _ => True

variable {X}
theorem Diag.same {T s l s'} (d : Diag X T s (s, l)) (g : Grown 0 0 0 s.2.2 s'.2.2) : Diag X T s' (s', l) :=
  ⟨rfl, d.sks.trans g.1.symm, d.ks.trans g.2.1.symm, d.sts.trans g.2.2.symm, d.sk, d.k, d.st⟩

end Sylvanite.Pw
