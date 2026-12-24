import Sylvanite.Proof.Math.Passwords.RecoverHonestDefs
import Sylvanite.Proof.Math.Final.Average
import Sylvanite.Spec.Passwords.World
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
/-! Adversaries that run parties of their own, and a rule for what they achieve. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Recover
open Comp hiding pure
variable {Leak G α β : Type} {RG : G → Type} (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)
  {M : Model Bytes H}

/-- A program of party calls and game calls. -/
abbrev Script (K St SK G : Type) (RG : G → Type) := Comp (Call K St SK ⊕ G) (SumR Call.Ans RG)

noncomputable def Script.adv (c : Script S.CK S.St S.SK G RG α) : Adv M Leak G RG α :=
  c.subst fun
    | .inl q => alone (hon (Prod.fst <$> world S hard q []))
    | .inr q => Model.call (RG := SumR RG fun _ => List Leak) (.inl q)

variable {K St SK : Type}
def Script.own (c : Party K St SK α) : ExceptT Err (Script K St SK G RG) α :=
  ExceptT.mk (c.run.subst fun q => Comp.ask (Q := Call K St SK ⊕ G) (R := SumR Call.Ans RG) (.inl q))
def Script.op (q : G) : Script K St SK G RG (RG q) := Comp.ask (Q := Call K St SK ⊕ G) (R := SumR Call.Ans RG) (.inr q)

/-- With answers in `P`, the script ends in `Φ`; its own calls run while ticks change nothing. -/
inductive Runs (g : Game G RG β) (P : ∀ q : Call K St SK, q.Ans → Prop) (Φ : α → g.σ K St SK → Prop) :
    Script K St SK G RG α → g.σ K St SK → Prop
  | pure {a s} : Φ a s → Runs g P Φ (.pure a) s
  | own {q k s} : (∀ n, g.tick n s = s) → (∀ r, P q r → Runs g P Φ (k r) s) → Runs g P Φ (.query (.inl q) k) s
  | op {q k s} (Ψ : RG q × g.σ K St SK → Prop) : Always P Ψ (g.step q s) → (∀ o, Ψ o → Runs g P Φ (k o.1) o.2) →
      Runs g P Φ (.query (.inr q) k) s
  | sample {γ : Type} {p : PMF γ} {k s} : (∀ b ∈ p.support, Runs g P Φ (k b) s) → Runs g P Φ (.sample p k) s

variable {g : Game G RG β} {P : ∀ q : Call K St SK, q.Ans → Prop}

theorem Runs.bind {γ} {Φ : α → g.σ K St SK → Prop} {Ψ : γ → g.σ K St SK → Prop} {c s} {f : α → Script K St SK G RG γ}
    (h : Runs g P Φ c s) (hf : ∀ a t, Φ a t → Runs g P Ψ (f a) t) : Runs g P Ψ (c >>= f) s := by
  induction h with
  | pure h => exact hf _ _ h
  | own ht _ ih => exact .own ht ih
  | op Ψ h _ ih => exact .op Ψ h ih
  | sample _ ih => exact .sample ih

theorem Runs.party {Φ : Except Err α → Prop} {c : Party K St SK α} {s} (ht : ∀ n, g.tick n s = s)
    (h : Always P Φ c.run) : Runs g P (fun a t => Φ a ∧ t = s) (Script.own (RG := RG) c).run s := by
  change Runs _ _ _ (Comp.subst _ c.run) _
  generalize c.run = c at h
  induction h with
  | pure a h => exact .pure ⟨h, rfl⟩
  | query q k _ ih => exact .own ht ih
  | sample p k _ ih => exact .sample ih

theorem Runs.step {q} {Ψ : RG q × g.σ K St SK → Prop} {s} (h : Always P Ψ (g.step q s)) :
    Runs g P (fun a t => Ψ (a, t)) (Script.op q) s := .op Ψ h fun _ h => .pure h

/-- The handler of `Game.play`. -/
noncomputable def Game.handle (g : Game G RG β) : ∀ q : (M.E ⊕ Bytes) ⊕ (G ⊕ Unit),
    g.σ S.CK S.St S.SK × List Leak → M.Prog (SumR (SumR M.RE H) (SumR RG fun _ => List Leak) q ×
      (g.σ S.CK S.St S.SK × List Leak))
  | .inl q, s => (·, g.tick (Sum.elim M.cost (fun _ => 1) q) s.1, s.2) <$> Comp.ask q
  | .inr (.inl q), s => hon ((fun o => (o.1.1, o.1.2, o.2)) <$> (g.step q s.1).sim (world S hard) s.2)
  | .inr (.inr _), s => pure (s.2, s)

theorem Game.play_eq (g : Game G RG α) (A : Adv M Leak G RG α) : g.play S hard A = M.run (do
    let s ← hon (g.init.sim (world S hard) [])
    (fun o => g.judge o.1 o.2.1) <$> A.sim (g.handle S hard) s) := by
  unfold Game.play; congr 2

/-- Under `f` every answer of the scheme is in `P`. -/
def Obeys (f : Bytes → Block) (P : ∀ q : Call S.CK S.St S.SK, q.Ans → Prop) : Prop :=
  ∀ q l, ∀ o ∈ ((world S hard q l).eval f).support, P q o.1

variable {S hard} {f : Bytes → Block} {P : ∀ q : Call S.CK S.St S.SK, q.Ans → Prop} (hP : Obeys S hard f P)
  {τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ)

/-- The handler of `M.at`. -/
noncomputable def atStep (f : Bytes → Block) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) :
    ∀ q : M.E ⊕ Bytes, τ → PMF (SumR M.RE H q × τ)
  | .inl x, s => e x s
  | .inr q, s => PMF.pure (f q, s)

theorem run_hon_at (c : Comp Bytes H α) (t) : (hon (M := M) c).run (atStep f e) t = (c.eval f).map (·, t) := by
  induction c with
  | pure a => simp [hon, PMF.pure_map]
  | query q k ih =>
    change (PMF.pure (f q, t)).bind _ = _
    rw [PMF.pure_bind]; exact ih _
  | sample p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm

include hP in
theorem Obeys.always {Φ : α → Prop} {c : Hon S.CK S.St S.SK α} (h : Always P Φ c) (l) :
    ∀ o ∈ ((c.sim (world S hard) l).eval f).support, Φ o.1 := by
  rw [eval_sim]; exact h.run _ (fun q l o ho => hP q l o ho) l

theorem own_sim (g : Game G RG β) {s} (ht : ∀ n, g.tick n s = s) (l) (c : Comp Bytes H α) :
    (alone (hon (M := M) c) : Adv M Leak G RG α).sim (g.handle S hard) (s, l) = (·, s, l) <$> hon c := by
  induction c with
  | pure a => rfl
  | query q k ih =>
    change Comp.query (Sum.inr q) (fun r => (alone (hon (M := M) (k r)) : Adv M Leak G RG α).sim (g.handle S hard)
      (g.tick 1 s, l)) = Comp.query (Sum.inr q) _
    rw [ht]; exact congrArg _ (funext ih)
  | sample p k ih => exact congrArg _ (funext ih)

include hP in
theorem Runs.sound {g : Game G RG β} {Φ : α → g.σ S.CK S.St S.SK → Prop} {c s} (h : Runs g P Φ c s) (l t) :
    ∀ o ∈ (((Script.adv S hard (M := M) c).sim (g.handle S hard) (s, l)).run (atStep f e) t).support,
      Φ o.1.1 o.1.2.1 := by
  induction h generalizing l t with
  | pure h => intro o ho; simp [Script.adv] at ho; exact ho ▸ h
  | @own q k s ht _ ih =>
    intro o ho
    simp only [Script.adv, subst_query, sim_bind, own_sim g ht, run_bind, run_map, run_hon_at,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff, eval_map] at ho
    obtain ⟨_, ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, ho⟩ := ho
    exact ih _ (hP q [] a ha) l t o ho
  | @op q k s Ψ h _ ih =>
    intro o ho
    change o ∈ ((g.handle S hard (.inr (.inl q)) (s, l) >>= fun o => _).run _ t).support at ho
    simp only [Game.handle, run_bind, run_hon_at, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, eval_map] at ho
    obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, ho⟩ := ho
    exact ih _ (hP.always h l a ha) _ t o ho
  | sample _ ih =>
    intro o ho
    obtain ⟨b, hb, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih b hb l t o ho

theorem adv_bind_run {γ δ} (g : Game G RG β) (c : Script S.CK S.St S.SK G RG α) (k : α → Script S.CK S.St S.SK G RG γ)
    (j : γ × g.σ S.CK S.St S.SK × List Leak → δ) (s t) :
    ((j <$> (Script.adv S hard (M := M) (c >>= k)).sim (g.handle S hard) s).run (atStep f e) t).map Prod.fst =
      (((Script.adv S hard (M := M) c).sim (g.handle S hard) s).run (atStep f e) t).bind fun o =>
        ((j <$> (Script.adv S hard (M := M) (k o.1.1)).sim (g.handle S hard) o.1.2).run (atStep f e) o.2).map Prod.fst := by
  simp only [Script.adv, subst_bind, sim_bind, map_bind, run_bind, PMF.map_bind]

theorem adv_op_run (g : Game G RG β) (q : G) (s l t) :
    ((Script.adv S hard (M := M) (Script.op q)).sim (g.handle S hard) (s, l)).run (atStep f e) t =
      (((g.step q s).sim (world S hard) l).eval f).map fun o => ((o.1.1, o.1.2, o.2), t) := by
  change (g.handle S hard (.inr (.inl q)) (s, l) >>= fun o => pure o).run _ t = _
  simp only [bind_pure, Game.handle, run_hon_at, eval_map, PMF.map_comp]; rfl

end Sylvanite.Pw
