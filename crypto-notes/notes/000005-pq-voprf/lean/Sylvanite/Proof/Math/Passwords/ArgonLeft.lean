import Sylvanite.Proof.Math.Passwords.ArgonLeftSelf
import Sylvanite.Proof.Math.Passwords.ArgonLeftRel
import Sylvanite.Proof.Math.Passwords.ArgonBaseFree
import Sylvanite.Proof.Math.Passwords.RaidLogCount
import Sylvanite.Proof.Math.Passwords.RaidClash
import Sylvanite.Proof.Math.Passwords.RaidMain
/-! From the game with Argon2id in the ideal world to the game on cells with the changed simulator. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon
open Harden Final Final.Uc Final.Model Privacy MeasureTheory
open Sylvanite.Comp hiding pure
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard hard' : Stretch → Bytes → Bytes → Bytes} {Leak α β : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate} {π : Par} {L : Loss} {a c qH q : ℕ} {b : Bool}

abbrev NA (ef : Effect O) (blank : O) := (ef.model blank).Adv ℕ fun _ => Block

/-! ### The points of honest keys as cells -/

noncomputable def toJ : ∀ q : ((ef.model blank).E ⊕ Pw.X) ⊕ ℕ, (ef.model blank).Adv (Triple ⊕ ℕ) (SumR (fun _ => O) fun _ => Block)
    (SumR (SumR (ef.model blank).RE (RX O)) (fun _ => Block) q)
  | .inl (.inr (.inr (.own i, t))) => Model.call (RG := SumR (fun _ : Triple => O) fun _ : ℕ => Block) (.inl (i, t))
  | .inl q => alone (Comp.ask q)
  | .inr a => Model.call (RG := SumR (fun _ : Triple => O) fun _ : ℕ => Block) (.inr a)

theorem run_toJ (he : IsEmpty ef.E) (d : NA ef blank β) (E) : Pr (runP _ (d.subst toJ)) E = Pr (runP _ d) E := by
  have e : via (hidden ef blank pt) (d.subst toJ) = d := by
    rw [via, subst_subst]
    refine Eq.trans (congrArg d.subst (funext ?_)) (subst_ask_id d)
    rintro ((e | x | ⟨_ | _, _⟩) | a) <;> rfl
  have := alias_eq (pt := pt) (fun a b e => by
    simp only [pt, Prod.mk.injEq, Index.own.injEq] at e; exact Prod.ext e.1 e.2) (c := d.subst toJ)
    (good := fun _ => True) (by
      rw [track, sim_subst]
      refine (All.sim (fun s : List Triple × (Point → Prop) => ∀ j, ¬ s.2 (pt j)) ?_ d fun _ => id).mono fun _ h _ j _ => h j
      rintro ((e | x | ⟨_ | _, _⟩) | a) s h
      · exact he.elim e.1
      case inl.inr.inr.other => exact .query _ _ fun _ => .pure _ fun j e => e.elim (h j) nofun
      all_goals exact .query _ _ fun _ => .pure _ h) E
  simpa only [and_true, e] using this.symm

/-! ### Fixed functions -/
section
variable (he : IsEmpty ef.E) (ω : Fns O (fun _ : ℕ => Block)) (φA : Arg → O) (φF : Triple → O)

/-- The oracle with the second function at the points of honest keys. -/
def ownω : Fns O (fun _ : ℕ => Block)
  | .inl (.inr (.own i, t)) => φF (i, t)
  | q => ω q
def cellω : Fns O (CR O (fun _ : ℕ => Block))
  | .inl x => ω (.inl x)
  | .inr (.inl a) => φA a
  | .inr (.inr (.inl t)) => φF t
  | .inr (.inr (.inr k)) => ω (.inr k)
def envω (ob : O → Bytes) (ω' : Fns O (fun _ : ℕ => Block)) : Fns O EnvR
  | .inl x => ω' (.inl x)
  | .inr (.inl (u, _, z)) => ω (.inl (.inl (ins₂ z (ω (.inl (.inl (ins₁ ob (hardOf ob φA) u.2 (φF u.1))))))))
  | .inr (.inr k) => ω (.inr k)

theorem ev_fix (d : CA ef blank (fun _ : ℕ => Block) β) : ef.ev blank ω (fix₂ φA φF d) = d.eval (ans he (cellω ω φA φF)) := by
  rw [ev_ans he, fix₂, via, via, subst_subst]
  refine eval_subst_of _ _ _ ?_ d
  rintro ((e | x) | a | t | e)
  exacts [he.elim e.1, rfl, rfl, rfl, rfl]

include he in
theorem ev_toJ (d : NA ef blank β) :
    ef.ev blank ω (via (fixP (RP := fun _ => O) φF) (d.subst toJ)) = ef.ev blank (ownω ω φF) d := by
  rw [ev_ans he, ev_ans he, via, subst_subst]
  refine eval_subst_of _ _ _ ?_ d
  rintro ((e | x | ⟨_ | _, _⟩) | e)
  exacts [he.elim e.1, rfl, rfl, rfl, rfl]

theorem ev_real (d : MA ef blank β) : ef.ev blank (ownω ω φF) (via (realEnv ef ob blank (hardOf ob φA)) d) =
    d.eval (ans he (envω ω φA φF ob (ownω ω φF))) := by
  rw [ev_ans he, via]
  refine eval_subst_of _ _ _ ?_ d
  rintro ((e | x) | q | e)
  exacts [he.elim e.1, rfl, rfl, rfl]

variable [AddCommGroup O]
theorem eval_two (d : MA ef blank β) :
    (via untwist (d.subst (cells ef blank (envReal ef ob blank))) : CA ef blank (fun _ : ℕ => Block) β).eval (ans he (cellω ω φA φF)) =
      (d.subst (res ef blank φA φF false)).eval (ans he (envω ω φA φF ob ω)) := by
  let F : ∀ q : MQ ef blank, MR ef blank q := fun
    | .inl (.inr (.inr p)) => match dec (O := O) p with
      | some (.inl t) => φF t
      | some (.inr (.inl e)) => φA e.1
      | some (.inr (.inr p)) => ω (.inl (.inr p))
      | none => ω (.inl (.inr p))
    | q => ans he (envω ω φA φF ob ω) q
  rw [via, subst_subst, eval_subst_of F, eval_subst_of F]
  all_goals
    rintro ((e | x | p) | q | e)
    · exact he.elim e.1
    · rfl
    · simp only [res, cells, F]
      rcases dec (O := O) p with _ | _ | _ | _ <;> rfl
    · rfl
    · rfl
end

/-- Equal images give equal probabilities. -/
theorem pr_of_map {β γ δ} {p : PMF β} {p' : PMF γ} {f : β → δ} {g : γ → δ} (e : p.map f = p'.map g) (E : δ → Prop) :
    Pr p (fun o => E (f o)) = Pr p' fun o => E (g o) := by rw [← Pr_map p f E, e, Pr_map]

variable {X : Uc.Simulator M (ef.world ob blank) Leak} {A : Adv M Leak (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) α}

/-- The game is the mean, over the function `φA` in the place of Argon2id, of the games `top` in which that
function is fixed and the simulator answers from it. -/
theorem pr_left (he : IsEmpty ef.E) (law : (PMF.uniformOfFintype O).map ob = bytes num(digestBytes))
    (win : ∀ {K St SK}, α → Site K St SK → Prop) (E : α → Site Unit Unit Unit → Prop) :
    Pr ((ef.world ob blank).M.run (hybProg hard S X ver (raid shape rates b win).stretched A)) (fun o => E o.1 o.2.1.1.view) =
      ∫⁻ φA, Pr (runReal ef ob blank (hardOf ob φA) (top ef ob blank (hardOf ob φA) S (selfSim X φA) ver shape rates π false b
        (lift A))) (fun o => E o.1 o.2.1.view) ∂fnLaw fun _ : Arg => O := by
  refine (pr_of_map (run_progQ (g := raid shape rates b win) law he A) fun o : α × Site ℕ ℕ ℕ => E o.1 o.2.view).symm.trans ?_
  rw [← reindex (ι := (.inl : Arg → Arg ⊕ Empty)) (RP' := SumR (fun _ => O) fun _ => Unit) Sum.inl_injective (fun _ => id)
    fun _ => PMF.map_id _, pr_fix]
  refine lintegral_congr fun φA => ?_
  refine Eq.trans ?_ (pr_of_map (logd_eq (π := π) (A := lift A) (X := selfSim X φA) win)
    fun o : α × Site Unit Unit Unit × Bool => E o.1 o.2.1)
  erw [← runP_alone (RP := fun _ : Empty => Unit)]
  refine pr_of_map (f := fun o : α × Site ℕ ℕ ℕ × HS X => (o.1, o.2.1))
    (g := fun o : α × Site ℕ ℕ ℕ × HS (selfSim X φA) => (o.1, o.2.1)) ?_ fun o : α × Site ℕ ℕ ℕ => E o.1 o.2.view
  erw [← runP_map, ← runP_map]
  refine runP_congr fun ω => ?_
  erw [ev_ans he, ev_ans he, eval_map, eval_map, via, via, subst_subst,
    eval_subst_of (FQ φA fun q => ans he ω (.inl q)) _ _ (by rintro ((e | x) | a); exacts [he.elim e.1, rfl, rfl])]
  erw [eval_subst_ask]
  refine LE.eq (f := fun o : α × Site ℕ ℕ ℕ × HS X => (o.1, o.2.1))
    (g := fun o : α × Site ℕ ℕ ℕ × HS (selfSim X φA) => (o.1, o.2.1))
    ((hyb_self (g := raid shape rates b win) (fun s => ?_) A).mono fun _ _ e => Prod.ext e.1 (congrArg Prod.fst e.2))
  change ({ s with corrupt := s.corrupt.map (Prod.map id (· + 0)) } : Site ℕ ℕ ℕ) = s
  rw [show (Prod.map id (· + 0) : Bytes × ℕ → _) = id from rfl, List.map_id]; rfl

variable [AddCommGroup O] (he : IsEmpty ef.E) (ω : Fns O fun _ : ℕ => Block) (φA : Arg → O) (φF : Triple → O)

include he in
theorem right_at : (ef.ev blank ω (fix₂ φA φF (via untwist ((top ef ob blank hard' S (codedSim ef ob blank X) ver shape rates π
      true b (lift A)).subst (cells ef blank (envReal ef ob blank)))))).map (fun o => (o.1, o.2.1, o.2.aux)) =
      (ef.ev blank (ownω ω φF) (via (realEnv ef ob blank (hardOf ob φA))
        (top ef ob blank (hardOf ob φA) S (fixedSim ef ob blank X φA φF false) ver shape rates π true b (lift A)))).map fun o => (o.1, o.2.1, o.2.aux) := by
  rw [ev_fix he, eval_two, ev_real he]
  erw [top_res]
  have k := top_rel (hard := hard') (hard' := hardOf ob φA) (S := S) (ver := ver) (shape := shape) (rates := rates) (π := π)
    (F := ans he (envω ω φA φF ob ω)) (F' := ans he (envω ω φA φF ob (ownω ω φF))) _ (fun _ => rfl)
    (by rintro (_ | _) <;> rfl) (fixed_rel (X := X) (φA := φA) (φF := φF) he (fun _ => rfl) fun _ _ _ => rfl)
    ⟨rfl, rfl, .nil⟩ b (lift A)
  exact LE.eq (k.mono fun _ _ e => Prod.ext e.1 (Prod.ext e.2.1 e.2.2))

include he in
theorem self_at : (ef.ev blank ω (via (fixP (RP := fun _ => O) φF) ((via (realEnv ef ob blank (hardOf ob φA))
      (top ef ob blank (hardOf ob φA) S (selfSim X φA) ver shape rates π false b (lift A))).subst toJ))).map
      (fun o => (o.1, o.2.1, o.2.aux.Clash)) =
    (ef.ev blank (ownω ω φF) (via (realEnv ef ob blank (hardOf ob φA))
      (top ef ob blank (hardOf ob φA) S (fixedSim ef ob blank X φA φF false) ver shape rates π false b (lift A)))).map
      fun o => (o.1, o.2.1, o.2.aux.Clash) := by
  rw [ev_toJ he, ev_real he, ev_real he]
  exact LE.eq ((top_self he (fun _ _ => rfl) b (lift A)).mono fun _ _ e => Prod.ext e.1 (Prod.ext e.2.1 (propext e.2.2)))

theorem left [Raid.Ver shape ver] {lP} (h : Setting ef ob blank S X L a c) (hP : CollP (ef.model blank) ob lP) (hp : Plain ef ob)
    (hA : ABounded A qH q) (win : ∀ {K St SK}, α → Site K St SK → Prop) (E : α → Site Unit Unit Unit → Prop) :
    let l := Pr ((ef.world ob blank).M.run (hybProg hard S X ver (raid shape rates b win).stretched A))
      fun o => E o.1 o.2.1.1.view ∧ o.2.1.1.view.Within π
    let r := Pr (run₂ ef ob blank (top ef ob blank hard' S (codedSim ef ob blank X) ver shape rates π true b (lift A)))
      fun o => (E o.1 o.2.1.view ∧ o.2.1.view.Within π) ∧ ¬ o.2.aux.spent
    let t := rtotal (2 * a + 2) (2 * c) qH q
    let ε := L.coll t + lP t + L.search t (1 / 2 ^ num(digestBits))
    l ≤ r + ε ∧ r ≤ l + ε := by
  intro l r t ε
  have he := hp.empty
  let G : α → Site Unit Unit Unit → Prop := fun x s => E x s ∧ s.Within π
  have add : ∀ (f : (Arg → O) → ℝ≥0∞), ∫⁻ φ, f φ + ε ∂fnLaw (fun _ : Arg => O) = ∫⁻ φ, f φ ∂fnLaw (fun _ : Arg => O) + ε :=
    fun f => by rw [lintegral_add_right _ measurable_const]; simp
  have cl := fun φA => clash_le (hard := hardOf ob φA) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b)
    (X := selfSim X φA) ⟨h.laws, h.reg, h.one, self_cost h.cost⟩ hP (lift_bounded hA)
  simp only [l, r]
  rw [pr_left (π := π) he hp.law win G, run₂, pr_fix, ← add, ← add]
  refine ⟨lintegral_mono fun φA => ?_, lintegral_mono fun φA => ?_⟩
  · refine le_trans (Pr_mono _ fun o _ e => (em o.2.aux.Clash).symm.imp_left (And.intro e))
      ((Pr_or _ (fun o : α × GS ef ob blank (selfSim X φA) => G o.1 o.2.1.view ∧ ¬ o.2.aux.Clash) fun o => o.2.aux.Clash).trans (add_le_add ?_ (cl φA)))
    rw [runReal, ← run_toJ he]
    refine (fix_le fun φF => transfer₁ fun ω => ?_).trans_eq (add_zero _)
    refine (pr_of_map (self_at he ω φA φF) fun o : α × Site ℕ St' ℕ × Prop => G o.1 o.2.1.view ∧ ¬ o.2.2).trans_le
      (le_trans ?_ ((pr_of_map (right_at he ω φA φF) fun o : α × Site ℕ St' ℕ × Aux =>
        G o.1 o.2.1.view ∧ ¬ o.2.2.spent).ge.trans le_self_add))
    refine le_trans (Pr_mono _ (F := fun o => G o.1 o.2.1.view ∧ ¬ o.2.aux.spent ∧ ¬ o.2.aux.Clash) fun o m e => ⟨e.1, ?_, e.2⟩)
      (((Sync.top_pair (lift A) (ownω ω φF)).pr_le ?_).trans_eq (add_zero _))
    · simp only [Effect.ev, via, run_subst, PMF.mem_support_map_iff] at m
      obtain ⟨o, m, rfl⟩ := m
      exact (not_spent_all h.one fun _ => fixed_counted he φA φF false).run_fit _ (fun _ _ _ _ => trivial) _ o m
        ((fair_view _).1 e.1.2)
    · rintro o o' ((x | x) | ⟨a, b, c⟩) e
      exacts [absurd x e.2.2, absurd x.1 e.2.1, ⟨a ▸ b ▸ e.1, c ▸ e.2.1⟩]
  · refine le_trans ?_ ((Pr_or _ _ fun o : α × GS ef ob blank (selfSim X φA) => o.2.aux.Clash).trans (add_le_add le_rfl (cl φA)))
    rw [runReal, ← run_toJ he]
    refine (fix_le fun φF => transfer₁ fun ω => ?_).trans_eq (add_zero _)
    refine (pr_of_map (right_at he ω φA φF) fun o : α × Site ℕ St' ℕ × Aux => G o.1 o.2.1.view ∧ ¬ o.2.2.spent).trans_le
      (le_trans ?_ ((pr_of_map (self_at he ω φA φF) fun o : α × Site ℕ St' ℕ × Prop =>
        G o.1 o.2.1.view ∨ o.2.2).ge.trans le_self_add))
    have := (Sync.top_pair (hard := hardOf ob φA) (S := S) (X := fixedSim ef ob blank X φA φF false) (ver := ver) (shape := shape)
      (rates := rates) (π := π) (b := b) (lift A) (ownω ω φF)).pr_le
      (E := fun o => ¬ (G o.1 o.2.1.view ∨ o.2.aux.Clash)) (E' := fun o => ¬ (G o.1 o.2.1.view ∧ ¬ o.2.aux.spent)) (by
        rintro o o' ((x | x) | ⟨a, b, -⟩) e k
        exacts [e (.inr x), k.2 x.2, e (.inl (a ▸ b ▸ k.1))])
    rw [add_zero] at this
    have c : ∀ (p : PMF (α × GS ef ob blank (fixedSim ef ob blank X φA φF false))) P, Pr p P = 1 - Pr p fun o => ¬ P o := fun p P => by
      have := Pr_add_not p P
      exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top one_ne_top (this ▸ le_add_self)) this
    exact (c _ _).trans_le ((tsub_le_tsub_left this _).trans_eq (c _ _).symm)

end Sylvanite.Pw.Raid.Argon
