import Sylvanite.Proof.Math.Passwords.ToolsBytes
import Sylvanite.Spec.Passwords.LoginStory
/-! Honest runs, and what it means that the OPRF calls work. -/
namespace Sylvanite.Pw.Recover
open Final
variable {K St SK α β : Type}

/-- Every result is in `Φ` as long as the answers are in `G`. -/
inductive Always {Q : Type} {R : Q → Type} (G : ∀ q, R q → Prop) {α : Type} (Φ : α → Prop) : Comp Q R α → Prop
  | pure (a) : Φ a → Always G Φ (.pure a)
  | query (q) (k : R q → Comp Q R α) : (∀ r, G q r → Always G Φ (k r)) → Always G Φ (.query q k)
  | sample {β : Type} (p : PMF β) (k : β → Comp Q R α) :
      (∀ b ∈ p.support, Always G Φ (k b)) → Always G Φ (.sample p k)

/-- Fixed functions, and the relations between keys, sessions and responses. -/
structure Works (K St SK : Type) where
  H : Bytes → Block
  hard : Stretch → Bytes → Bytes → Bytes
  shape : Shape
  Pair : K → SK → Prop
  Sess : St → K → (tag x req : Bytes) → Prop
  Resp : SK → (tag req resp : Bytes) → Prop
  F : K → (tag x : Bytes) → Bytes

/-- Hashes and hardening answer as `W` says and random strings have the length asked. Blinding succeeds, the
paired server answers, and its answer gives the value of `F`. -/
def Works.Good (W : Works K St SK) : ∀ q : Call K St SK, q.Ans → Prop
  | .block s, r => r = W.H s
  | .rand n, r => r.length = n
  | .hard c salt y, r => r = W.hard c salt y
  | .oprf (.blind k t x), r => ∃ req st, r = some (req, st) ∧ W.Sess st k t x req ∧
      W.shape.minReq ≤ req.length ∧ req.length ≤ W.shape.maxReq ∧ req.length < 2 ^ 32
  | .oprf (.evaluate sk t req), r => (∃ st k x, W.Pair k sk ∧ W.Sess st k t x req) →
      ∃ resp, r = some resp ∧ W.Resp sk t req resp ∧ resp.length = W.shape.resp
  | .oprf (.finalize st resp), r => ∀ k sk t x req, W.Pair k sk → W.Sess st k t x req →
      W.Resp sk t req resp → r = some (W.F k t x)
  | _, _ => True

theorem Always.mono {Q : Type} {R : Q → Type} {G : ∀ q : Q, R q → Prop} {Φ Ψ : α → Prop} {c : Comp Q R α} (h : Always G Φ c) (hm : ∀ a, Φ a → Ψ a) :
    Always G Ψ c := by
  induction h with
  | pure a h => exact .pure _ (hm _ h)
  | query q k _ ih => exact .query _ _ ih
  | sample p k _ ih => exact .sample _ _ ih

theorem Always.bind {Q : Type} {R : Q → Type} {G : ∀ q : Q, R q → Prop} {Φ : α → Prop} {Ψ : β → Prop} {c : Comp Q R α} {f : α → Comp Q R β}
    (h : Always G Φ c) (hf : ∀ a, Φ a → Always G Ψ (f a)) : Always G Ψ (c >>= f) := by
  induction h with
  | pure a h => exact hf _ h
  | query q k _ ih => exact .query _ _ ih
  | sample p k _ ih => exact .sample _ _ ih

/-- Against an oracle whose answers are good, every outcome is in `Φ`. -/
theorem Always.run {Q σ : Type} {R : Q → Type} {G : ∀ q : Q, R q → Prop} {Φ : α → Prop} {c : Comp Q R α} (hc : Always G Φ c)
    (h : ∀ q, σ → PMF (R q × σ)) (hG : ∀ q s, ∀ o ∈ (h q s).support, G q o.1) (s : σ) :
    ∀ o ∈ (c.run h s).support, Φ o.1 := by
  induction hc generalizing s with
  | pure a h => intro o ho; simp at ho; exact ho ▸ h
  | query q k _ ih =>
    intro o ho
    simp only [Comp.run, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    exact ih _ (hG _ _ _ ha) _ _ ho
  | sample p k _ ih =>
    intro o ho
    simp only [Comp.run, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    exact ih _ ha _ _ ho

end Sylvanite.Pw.Recover
