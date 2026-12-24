import Sylvanite.Proof.Math.Passwords.ArgonLeftKit
import Sylvanite.Proof.Math.Passwords.RaidIdealB
import Sylvanite.Proof.Math.Passwords.Bridge
/-! The game with Argon2id in cells, and under fixed functions as a game with a simulator that knows it. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon
open Harden Final Final.Uc Final.Model Sylvanite.Comp
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  (hard : Stretch → Bytes → Bytes → Bytes) {Leak α β G : Type} {RG : G → Type} {M : Model Bytes H} (S : Scheme Bytes H Leak)
  (X : Uc.Simulator M (ef.world ob blank) Leak) (ver : Bool) (g : Game G RG α)

abbrev QA (ef : Effect O) (blank : O) := (ef.model blank).Adv Arg fun _ => O
noncomputable abbrev upA (c : (ef.world ob blank).M.Prog β) : QA ef blank β := alone (M := ef.model blank) c
noncomputable abbrev cellA (a : Arg) : QA ef blank O := Model.call (RG := fun _ : Arg => O) a

noncomputable def hcallQ : ∀ q : Pw.Call ℕ ℕ ℕ, HS X → QA ef blank (q.Ans × HS X)
  | .hard c s y, t => (fun a => (ob a, t)) <$> cellA (c, s, y)
  | q, t => upA (hcall hard S X ver q t)

noncomputable def stepQ : ∀ q : (M.E ⊕ Bytes) ⊕ ((G ⊕ Arg) ⊕ Unit), g.σ ℕ ℕ ℕ × HS X →
    QA ef blank (SumR (SumR M.RE H) (SumR (SumR RG fun _ => Bytes) fun _ => List Leak) q × (g.σ ℕ ℕ ℕ × HS X))
  | .inl q, s => (fun o => (o.1, s.1, s.2.1, o.2)) <$> upA (Uc.sim X (.inl q) s.2.2)
  | .inr (.inl (.inl q)), s => (fun o => (o.1.1, o.1.2, o.2)) <$> (g.step q s.1).sim (hcallQ hard S X ver) s.2
  | .inr (.inl (.inr a)), s => (fun y => (ob y, g.tick 1 s.1, s.2)) <$> cellA a
  | .inr (.inr _), s => Pure.pure (s.2.1, s)

noncomputable def progQ (A : Adv M Leak (G ⊕ Arg) (SumR RG fun _ => Bytes) α) : QA ef blank (α × (g.σ ℕ ℕ ℕ × HS X)) := do
  let s ← g.init.sim (hcallQ hard S X ver) ([], X.init, {})
  A.sim (stepQ hard S X ver g) s

/-! ### The table and the cells -/
section
variable {hard S X ver g} (law : (PMF.uniformOfFintype O).map ob = bytes num(digestBytes))
  {F : ∀ q : (ef.model blank).E ⊕ Pw.X, SumR (ef.model blank).RE (RX O) q}

noncomputable abbrev tab : ∀ q : ((ef.model blank).E ⊕ Pw.X) ⊕ Arg, Log Arg (fun _ => O) →
    (ef.model blank).Prog (SumR (SumR (ef.model blank).RE (RX O)) (fun _ => O) q × Log Arg fun _ => O)
  | .inl q, s => (·, s) <$> Comp.ask q
  | .inr p, L => hon (Comp.coin (ro (unif fun _ : Arg => O) p L))
def TabRel (ob : O → Bytes) (L : Log Arg fun _ => O) (t : ArgTable) : Prop := ∀ a, t.get a = (L.get a).map ob

theorem tab_up (c : (ef.world ob blank).M.Prog β) (L) : (upA c).sim tab L = (·, L) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

include law
theorem tab_cell (a : Arg) {L t} (h : TabRel ob L t) : LE F F (fun o o' => ob o.1 = o'.1 ∧ TabRel ob o.2 o'.2)
    ((cellA a).sim tab L) (Comp.coin (ro (fun _ => bytes num(digestBytes)) a t)) := by
  change Lift _ 0 (Comp.eval F ((Comp.coin _ >>= _ : (ef.model blank).Prog _))) _
  simp only [eval_bind, eval_coin]
  erw [PMF.bind_pure]
  refine ro_lift (R := fun _ : Arg => O) (R' := fun _ : Arg => Bytes) (D := unif _) (D' := fun _ => bytes num(digestBytes)) ob law (h a) (fun _ _ => ⟨rfl, h⟩) fun y _ => ⟨rfl, fun a' => ?_⟩
  by_cases e : a' = a
  · subst e; simp [Log.get]
  · have := h a'; simp only [Log.get] at this ⊢
    rw [List.dlookup_cons_ne _ _ e, List.dlookup_cons_ne _ _ e, this]

theorem tab_party (c : Hon ℕ ℕ ℕ β) (s : HS X) {L t} (h : TabRel ob L t) :
    LE F F (fun o o' => o.1.1 = o'.1.1 ∧ o.1.2 = o'.2 ∧ TabRel ob o.2 o'.1.2)
      ((c.sim (hcallQ hard S X ver) s).sim tab L) ((c.sim withArgon t).sim (hcall hard S X ver) s) := by
  erw [sim_sim, sim_sim]
  refine (LE.sim' c (fun (u : HS X × _) (u' : ArgTable × HS X) => u.1 = u'.2 ∧ TabRel ob u.2 u'.1) ?_ ⟨rfl, h⟩).map
    fun _ _ e => ⟨e.1, e.2⟩
  rintro q ⟨s, L⟩ ⟨t, _⟩ ⟨rfl, h⟩
  have o : ∀ q, LE F F (fun o o' => o.1.1 = o'.1.1 ∧ o.1.2 = o'.2 ∧ TabRel ob o.2 o'.1.2)
      ((upA (hcall hard S X ver q s)).sim tab L) ((((·, t) <$> Comp.ask q : Hon ℕ ℕ ℕ _)).sim (hcall hard S X ver) s) := fun q => by
    erw [tab_up, sim_map, sim_ask]
    exact LE.map (Lift.refl _ fun _ _ => rfl) fun _ _ e => by cases e; exact ⟨rfl, rfl, h⟩
  cases q
  case hard =>
    simp only [hcallQ, withArgon, argon, sim_map, sim_coin, Functor.map_map]
    exact (tab_cell law _ h).map fun _ _ e => ⟨e.1, rfl, e.2⟩
  all_goals exact (o _).map fun _ _ e => e

theorem tab_prog (A : Adv M Leak (G ⊕ Arg) (SumR RG fun _ => Bytes) α) :
    LE F F (fun o o' => o.1.1 = o'.1 ∧ o.1.2.1 = o'.2.1.1)
      ((progQ hard S X ver g A).sim tab []) (hybProg hard S X ver g.stretched A) := by
  rw [progQ, sim_bind, hybProg]
  refine (tab_party law g.init _ (L := []) (t := []) fun _ => rfl).bind ?_
  rintro ⟨⟨s, u⟩, L⟩ ⟨⟨_, t⟩, _⟩ ⟨rfl, rfl, h⟩
  rw [sim_sim]
  refine (LE.sim' A (fun (x : (g.σ ℕ ℕ ℕ × HS X) × _) (y : (g.σ ℕ ℕ ℕ × ArgTable) × HS X) =>
    x.1.1 = y.1.1 ∧ x.1.2 = y.2 ∧ TabRel ob x.2 y.1.2) ?_ ⟨rfl, rfl, h⟩).mapL fun _ _ e => ⟨e.1, e.2.1⟩
  rintro (q | (q | a) | q) ⟨⟨s, u⟩, L⟩ ⟨⟨_, t⟩, _⟩ ⟨rfl, rfl, h⟩
  · simp only [stepQ, hybStep, sim_map, tab_up]
    erw [Functor.map_map, Functor.map_map]
    exact LE.map (Lift.refl _ fun _ _ => rfl) fun _ _ e => by cases e; exact ⟨rfl, rfl, rfl, h⟩
  · simp only [stepQ, hybStep, Game.stretched, sim_map, Functor.map_map]
    exact (tab_party law _ _ h).map fun _ _ e => ⟨by rw [e.1], by rw [e.1], e.2⟩
  · simp only [stepQ, hybStep, Game.stretched, argon, sim_map, sim_coin, Functor.map_map]
    exact (tab_cell law _ h).map fun _ _ e => ⟨e.1, rfl, rfl, e.2⟩
  · exact .pure ⟨rfl, rfl, rfl, h⟩

theorem run_progQ (he : IsEmpty ef.E) (A : Adv M Leak (G ⊕ Arg) (SumR RG fun _ => Bytes) α) :
    (runP _ (progQ hard S X ver g A)).map (fun o => (o.1, o.2.1)) =
      ((ef.world ob blank).M.run (hybProg hard S X ver g.stretched A)).map fun o => (o.1, o.2.1.1) := by
  have : Model.serve (fun p L => Comp.coin (ro (unif fun _ : Arg => O) p L)) (progQ hard S X ver g A) [] =
      (progQ hard S X ver g A).sim tab [] := by
    unfold Model.serve; congr 1; funext q L; rcases q with q | q <;> rfl
  rw [runP, this, ← Model.run_map', Functor.map_map]
  erw [← Model.run_map', ← runP_alone (RP := fun _ : ℕ => Block), ← runP_alone (RP := fun _ : ℕ => Block)]
  refine runP_congr fun ω => ?_
  rw [ev_ans he, ev_ans he]
  erw [eval_subst_ask, eval_subst_ask, eval_map, eval_map]
  exact ((tab_prog law A).mono fun _ _ e => Prod.ext e.1 e.2).eq
end

/-! ### A fixed function -/

def hardOf (ob : O → Bytes) (φA : Arg → O) (c : Stretch) (s y : Bytes) : Bytes := ob (φA (c, s, y))

/-- The simulator that answers calls on Argon2id from `φA`. -/
noncomputable def selfSim (φA : Arg → O) : Uc.Simulator (argM M) (ef.world ob blank) Leak where
  σ := X.σ
  init := X.init
  step
    | .inl (.inl (.inl q)), s => X.step (.inl q) s
    | .inl (.inl (.inr a)), s => Pure.pure (ob (φA a), s)
    | .inl (.inr q), s => X.step (.inl (.inr q)) s
    | .inr q, s => X.step (.inr q) s

section
variable {hard S X ver g} {φA : Arg → O} {F : ∀ q : (ef.model blank).E ⊕ Pw.X, SumR (ef.model blank).RE (RX O) q}

theorem self_cost {a c} (h : XCost X a c) : XCost (selfSim X φA) (2 * a + 2) (2 * c) (wA M) := by
  rintro (((x | x) | x) | x) s
  · exact (h (.inl x) s).mono (Nat.mul_le_mul_right _ (by omega))
  · exact .pure _ _
  · exact (h (.inl (.inr x)) s).mono (Nat.mul_le_mul_right _ (by omega))
  · exact (h (.inr x) s).mono (show c ≤ 2 * c by omega)

def FQ (φA : Arg → O) (F : ∀ q : (ef.model blank).E ⊕ Pw.X, SumR (ef.model blank).RE (RX O) q) :
    ∀ q : ((ef.model blank).E ⊕ Pw.X) ⊕ Arg, SumR (SumR (ef.model blank).RE (RX O)) (fun _ => O) q
  | .inl q => F q
  | .inr a => φA a

theorem LE.up (c : (ef.world ob blank).M.Prog β) : LE (FQ φA F) F Eq (upA c) c := by
  unfold LE; erw [eval_subst_ask]; exact Lift.refl _ fun _ _ => rfl

theorem hcall_self (q) (s : HS X) : LE (FQ φA F) F (fun o o' => o.1 = o'.1 ∧ o.2 = o'.2) (hcallQ hard S X ver q s)
    (hcall (hardOf ob φA) S (selfSim X φA) ver q s) := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
  case hard => exact LE.of_eq rfl rfl ⟨rfl, rfl⟩
  all_goals exact (LE.up (ob := ob) _).mono fun _ _ e => by cases e; exact ⟨rfl, rfl⟩

theorem hyb_self (h0 : ∀ s : g.σ ℕ ℕ ℕ, g.tick 0 s = s) (A : Adv M Leak (G ⊕ Arg) (SumR RG fun _ => Bytes) α) :
    LE (FQ φA F) F (fun o o' => o.1 = o'.1 ∧ o.2 = o'.2) (progQ hard S X ver g A)
      (hybProg (hardOf ob φA) S (selfSim X φA) ver g (lift A)) := by
  rw [progQ, hybProg]
  refine (LE.sim' g.init (fun (s : HS X) (s' : HS (selfSim X φA)) => s = s') (by rintro q s _ rfl; exact hcall_self q s)
    rfl).bind ?_
  rintro ⟨s, u⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
  rw [lift, sim_subst]
  refine LE.sim' A (fun (x : g.σ ℕ ℕ ℕ × HS X) (y : g.σ ℕ ℕ ℕ × HS (selfSim X φA)) => x = y) ?_ rfl
  rintro (q | (q | a) | q) ⟨s, l, t, f⟩ _ rfl
  · erw [show (liftQ (.inl q)).sim (hybStep (hardOf ob φA) S (selfSim X φA) ver g) _ =
      hybStep _ S (selfSim X φA) ver g (.inl (.inl (.inl q))) _ from sim_ask ..]
    exact (LE.up (ob := ob) (Uc.sim X (.inl q) (t, f))).map (by rintro _ _ rfl; exact ⟨rfl, Prod.ext (h0 _).symm rfl⟩)
  · erw [show (liftQ (.inr (.inl (.inl q)))).sim (hybStep (hardOf ob φA) S (selfSim X φA) ver g) _ =
      hybStep _ S (selfSim X φA) ver g (.inr (.inl q)) _ from sim_ask ..]
    exact (LE.sim' _ (fun (s : HS X) (s' : HS (selfSim X φA)) => s = s') (by rintro q s _ rfl; exact hcall_self q s)
      (s := (l, t, f)) rfl).map fun _ _ e => ⟨by rw [e.1], Prod.ext (congrArg Prod.snd e.1) e.2⟩
  · erw [show (liftQ (.inr (.inl (.inr a)))).sim (hybStep (hardOf ob φA) S (selfSim X φA) ver g) _ =
      hybStep _ S (selfSim X φA) ver g (.inl (.inl (.inr a))) _ from sim_ask ..]
    exact LE.of_eq rfl rfl ⟨rfl, rfl⟩
  · exact .pure ⟨rfl, rfl⟩
end

end Sylvanite.Pw.Raid.Argon
