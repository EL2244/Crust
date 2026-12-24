import Sylvanite.Proof.Math.Passwords.Login.Alw
import Sylvanite.Proof.Math.Passwords.LawsMore
import Sylvanite.Proof.Math.Passwords.BridgeCost
/-!
Lemmas on `Recover.Always`: it passes through map, ask, simulation and substitution; traced runs keep good answers and
their results.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Recover

section
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {G : ∀ q, R q → Prop} {G' : ∀ q, R' q → Prop}
  {Φ : α → Prop} {c : Comp Q R α}

theorem Recover.Always.map {β} {Ψ : β → Prop} {f : α → β} (h : Always G (fun a => Ψ (f a)) c) :
    Always G Ψ (f <$> c) := h.bind fun _ e => .pure _ e
theorem Recover.Always.triv (c : Comp Q R α) : Always G (fun _ => True) c := by
  induction c with
  | pure a => exact .pure _ trivial
  | query q k ih => exact .query _ _ fun r _ => ih r
  | sample p k ih => exact .sample _ _ fun b _ => ih b
theorem Recover.Always.ask (q : Q) : Always G (G q) (Comp.ask q) := .query _ _ fun _ e => .pure _ e
theorem Recover.Always.sim {h : ∀ q, σ → Comp Q' R' (R q × σ)} (hh : ∀ q s, Always G' (fun o => G q o.1) (h q s))
    (hc : Always G Φ c) (s : σ) : Always G' (fun o => Φ o.1) (c.sim h s) := by
  induction hc generalizing s with
  | pure a h => exact .pure _ h
  | query q k _ ih => exact (hh q s).bind fun o e => ih _ e _
  | sample p k _ ih => exact .sample _ _ fun b e => ih b e s
theorem Recover.Always.subst {h : ∀ q, Comp Q' R' (R q)} (hh : ∀ q, Always G' (G q) (h q))
    (hc : Always G Φ c) : Always G' Φ (c.subst h) := by
  induction hc with
  | pure a h => exact .pure _ h
  | query q k _ ih => exact (hh q).bind fun o e => ih _ e
  | sample p k _ ih => exact .sample _ _ fun b e => ih b e
theorem traced_good (c : Comp Q R α) (t : Trace R) (ht : ∀ e ∈ t, G e.1 e.2) :
    Always G (fun o => ∀ e ∈ o.2, G e.1 e.2) (c.sim traced t) := by
  induction c generalizing t with
  | pure a => exact .pure _ ht
  | query q k ih => exact .query _ _ fun r e => ih r _ (List.forall_mem_cons.2 ⟨e, ht⟩)
  | sample p k ih => exact .sample _ _ fun b _ => ih b t ht
theorem traced_fst (c : Comp Q R α) (t : Trace R) : Prod.fst <$> c.sim traced t = c := by
  induction c generalizing t with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext fun r => ih r _)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun r => ih r _)
end

end Sylvanite.Pw
