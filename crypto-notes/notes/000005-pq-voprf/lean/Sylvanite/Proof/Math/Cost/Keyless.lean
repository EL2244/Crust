import Sylvanite.Proof.Math.Passwords.InstRom
import Sylvanite.Proof.Math.Passwords.InstRogue
import Sylvanite.Spec.Uc.Forger
/-! An environment without honest keys gives a forger that never wins. -/
open ENNReal
namespace Sylvanite
open Final Final.Model _root_.Sylvanite.Comp

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {c : Comp Q R α}
/-- On all paths. -/
private abbrev All (P : α → Prop) (c : Comp Q R α) : Prop := SP (fun _ => 0) (fun _ _ => True) P c 0
private theorem All.any (c : Comp Q R α) : All (fun _ => True) c := .of_cost (Cost.zero c)
private theorem All.after {T : β → Prop} {f : α → Comp Q R β} (h : ∀ a, All T (f a)) : All T (c >>= f) :=
  (All.any c).bind (fun a _ => h a) le_rfl
private theorem All.image {T : β → Prop} {f : α → β} (h : ∀ a, T (f a)) : All T (f <$> c) :=
  (All.any c).map (fun a _ => h a) le_rfl
private theorem All.under (h : All P c) (k : ∀ q, σ → Comp Q' R' (R q × σ)) (s) : All (fun o => P o.1) (c.sim k s) :=
  (SP.sim (fun _ => True) (fun q s _ => (All.any _).mono (fun _ _ => ⟨trivial, trivial⟩) le_rfl) h trivial).mono
    (fun _ e => e.1) le_rfl
private theorem All.support (h : All P c) (k : ∀ q, σ → PMF (R q × σ)) (s) : ∀ o ∈ (c.run k s).support, P o.1 := by
  induction c generalizing s with
  | pure a => intro o ho; simp at ho; subst ho; exact h
  | query q f ih =>
    intro o ho
    obtain ⟨x, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih _ (h.2 _ trivial) _ o ho
  | sample p f ih =>
    intro o ho
    obtain ⟨x, hx, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih _ (h x hx) _ o ho

private theorem omu_zero {Leak} {M : Model Q R} (S : Scheme Q R Leak) {A : M.Adv Srv (Srv.Ans Leak) Scheme.Forgery}
    (h : All (·.2.2 = []) A) : S.omuAdv A = 0 := by
  have : All (· = false) (S.omu A) := (h.under _ _).bind (fun ⟨f, b⟩ e => by
    dsimp only
    rw [if_neg fun o => by have := o.2.1; rw [show f.2.2 = [] from e] at this; simp at this]; rfl) le_rfl
  have : All (· = false) (Prod.fst <$> serve S.servers (S.omu A) {}) := (this.under _ _).map (fun _ e => e) le_rfl
  refine (PMF.apply_eq_zero_iff _ _).2 fun hm => ?_
  simp only [Scheme.real, Model.run, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
  obtain ⟨t, -, o, ho, e⟩ := hm
  exact Bool.noConfusion (e.symm.trans (All.support this _ _ o ho))
end

namespace Final.Uc
variable {Q A O F Leak α : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} (P : Shape S C O F) (bytes : O → Bytes)
  (T : Tools Q A F Leak) {free : Q → Prop} (lim : ℕ∞) (n m : ℕ)

omit [Fintype O] [Nonempty O] in
private theorem step_keyless (q) (hq : ∀ k, q ≠ .inr (.key k)) (s : Books F) (h : s.f.keys = [] ∧ s.short = none) :
    All (fun o => o.2.f.keys = [] ∧ o.2.short = none) (bookStep (free := free) P bytes lim n m q s) := by
  have ow : ∀ r, s.f.owner r = none := fun r => by simp [Fn.owner, h.1]
  rcases q with (e | q) | q
  · exact e.elim
  · simp only [bookStep, bookHash, ow]
    split
    · exact h
    · split <;> exact .image fun _ => h
  simp only [bookStep]
  split
  · exact h
  rcases q with _ | k | _ | _ | _ | _ | _ | _ | _ | _
  · exact .image fun _ => h
  · exact (hq k rfl).elim
  · simp only [bookCall, h.1]; exact h
  · exact .image fun _ => h
  · refine .image fun r => ?_
    rcases r with ⟨_, _ | _⟩
    · exact h
    · refine ⟨?_, h.2⟩
      simp only [Option.elim, Fn.grant]; split <;> exact h.1
  · simp only [bookCall, h.1]; exact h
  · simp only [bookCall, h.1]; exact h
  · simp only [bookCall]
    exact SP.ite (fun _ => h) fun _ => All.image fun _ => h
  · simp only [bookCall]; split
    · simp only [ow, Option.bind_none]
      exact All.after (c := op _) fun _ => h
    · exact h
  · simp only [bookCall]; split
    · split
      · exact h
      · simp only [Fn.owner, h.1, List.idxOf?_nil]
        exact .image fun _ => by split <;> exact ⟨by simp, h.2⟩
    · exact h

omit [DecidableEq Q] in
def Call.keyed : Call free → ℕ | .key _ => 1 | _ => 0

/-- **No key, no forgery.** -/
theorem forger_keyless {Z : Env (rom Q fun _ => A) free Leak α} (hZ : Calls Z Call.keyed 0) :
    S.omuAdv (forger P bytes T lim n m Z) = 0 := by
  have b : All (·.short = none) (books P bytes lim n m Z) := by
    refine (SP.sim_idx (w := fun _ => 0) (fun k (s : Books F) => k = 0 ∧ s.f.keys = [] ∧ s.short = none)
      (fun q k s h => ?_) (Cost.zero Z) hZ ⟨rfl, rfl, rfl⟩).map (fun _ ⟨_, e⟩ => e.2.2) le_rfl
    exact (step_keyless P bytes lim n m q (by rintro _ rfl; simp [Call.keyed] at h) s h.2).mono (fun _ e => ⟨by omega, e⟩) le_rfl
  refine omu_zero S ((((b.under _ _).under _ _).under _ _).bind ?_ le_rfl)
  rintro ⟨⟨⟨b, d⟩, _, sts⟩, book⟩ e
  simp only [show b.short = none from e]; rfl
end Final.Uc

namespace Pw
open Final.Uc
variable {Leak Leak' G α : Type} {RG : G → Type} {M : Model Bytes H} (hard : Stretch → Bytes → Bytes → Bytes)

theorem env_keyless {g : Game G RG α} {v} (C : g.Costed { gen := 1 } 0 v (fun _ => 0) 0) (hv : ∀ q, v q = 0)
    (A : Adv M Leak G RG α) : Calls (env hard g A) Call.keyed 0 :=
  (envOf_cost hard C (fun _ => 0) (A := A) (n := 0)
    ((Cost.zero A).mono_weight (by rintro (_ | q | _) <;> simp [hv]))
    ((Cost.zero A).mono_weight (by rintro (_ | q | _) <;> simp))).mono_weight
    (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [Price.uc, Call.keyed])

theorem seen_keyless {fr : Bytes → Prop} (f : Leak → Leak') (h : ∀ b, free b → fr b) {Z : Env M free Leak' α}
    (c : Calls Z Call.keyed 0) : Calls (seen f h Z) Call.keyed 0 :=
  cost_widen h _ ((Calls.seeing _ c).mono_weight (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> exact le_rfl))

variable (shape : Bytes → Option Shape)
theorem Harden.rogue_keyless (win : ∀ {K St}, Harden.Shop K St → Bool) (A : Adv M Leak _ _ Unit) :
    Calls (env hard (Harden.rogue shape win) A) Call.keyed 0 :=
  env_keyless hard (Harden.rogue_costed shape win _) (by rintro (_ | _ | _ | _ | _) <;> rfl) A
theorem Harden.oblivious_keyless (b) (A : Adv M Leak _ _ Bool) :
    Calls (env hard (Harden.oblivious shape b) A) Call.keyed 0 :=
  env_keyless hard (Harden.oblivious_costed shape b _) (by rintro (_ | _ | _ | _ | _) <;> rfl) A

end Pw
end Sylvanite
