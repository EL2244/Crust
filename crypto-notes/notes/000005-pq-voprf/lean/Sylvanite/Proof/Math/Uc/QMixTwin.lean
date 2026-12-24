import Sylvanite.Proof.Math.Uc.QMixPair
import Sylvanite.Proof.Math.Uc.QMixLeftDefs
import Sylvanite.Proof.Math.Quantum.PrfGateAt
/-! On fixed functions, the open engine does what the simulator for honest keys does. -/
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace Sylvanite.Final.Uc.Left
open Quantum Model Inside Swap Mix Wrap
open Sylvanite.Comp hiding pure
variable {Q O Leak Q' C N σ : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {M : Reg Q} {R' : Q' → Type} {RC : C → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] [∀ c, Nonempty (RC c)] [Fintype O] [Nonempty O] (K : Kit S O)
  (X : Final.QSim R R' M Leak)
  (one : ∀ x : ((Q ⊕ Q') ⊕ C) ⊕ N, σ → Comp (Q ⊕ Q') (RT R R') (ROut (RE R R' RC) N O x × σ))
  (F : ∀ q, R q) (H : ∀ q, R' q) (ω : ∀ x, Uc.XR R O x)

noncomputable abbrev WEng := WO RC K X (Classical.arbitrary O)
abbrev U₃ (σ : Type) := Fn × Ket X.reg.W × σ
noncomputable abbrev A₄ := compose (access (W := WE (R' := R') (RC := RC) (N := N) K (openReg X)))
  (worldAt K one (openReg X) F H ω)

/-- A program of the engine, in the world of the game. -/
noncomputable def up {α} (c : SimProg (WEng (RC := RC) K X) α) :
    SimProg (WE (R' := R') (RC := RC) (N := N) K (openReg X)) α :=
  (c.subst (openRegroup RC K X _)).subst (emitWide K.bytes (Classical.arbitrary O) N)

noncomputable def A₃ (x : ((WEng (RC := RC) K X).M.E ⊕ (Q ⊕ Point)) ⊕ Triple) (u : U₃ X σ) :
    PMF (SumR (SumR (WEng (RC := RC) K X).M.RE (Uc.XR R O)) (fun _ : Triple => Option O) x × U₃ X σ) :=
  ((openRegroup RC K X _ x).subst (emitWide K.bytes (Classical.arbitrary O) N)).run (A₄ K X one F H ω) u

theorem run_up {α} (c : SimProg (WEng (RC := RC) K X) α) (u) :
    (up (N := N) K X c).run (A₄ K X one F H ω) u = c.run (A₃ K X one F H ω) u := by
  rw [up, subst_subst, run_subst]; rfl

theorem read₃ (p u) : (alone (read p) : SimProg (WEng (RC := RC) K X) O).run (A₃ K X one F H ω) u =
    PMF.pure (seen ω u.1 (.inr p), u) :=
  (run_up K X one F H ω _ u).symm.trans
    (read_at (W := WE (R' := R') (RC := RC) (N := N) K (openReg X)) (fun _ _ => rfl) p u)

theorem buy₃ (p : Triple) (u) :
    (call (M := (WEng (RC := RC) K X).M) (RG := fun _ => Option O) p).run (A₃ K X one F H ω) u =
    PMF.pure ((u.1.spend p.1 p.2.1 1).elim (none, u) fun g => (some (ω (.inr (.own p.1, p.2))), g, u.2)) :=
  (run_up K X one F H ω _ u).symm.trans
    (buy_at (W := WE (R' := R') (RC := RC) (N := N) K (openReg X)) (fun _ _ => rfl) p u)

theorem act₃ (I u) : (effect RC K X _ (.inl (.act I))).run (A₃ K X one F H ω) u =
    (I.born u.2.1).map fun o => (o.1, u.1, o.2, u.2.2) := by
  refine (PMF.bind_pure _).trans ((PMF.bind_pure _).trans ?_)
  simp only [A₄, compose, access, run_map, run_ask, worldAt, opAt, PMF.map_comp]; rfl

theorem query₃ (q u) : (effect RC K X _ (.inl (.query q))).run (A₃ K X one F H ω) u =
    PMF.pure ((), u.1, u.2.1.perm (q.σ (joinH (joinH F H) (seen ω u.1))), u.2.2) := by
  refine (PMF.bind_pure _).trans ((PMF.bind_pure _).trans ?_)
  simp only [A₄, compose, access, run_map, run_ask, worldAt, opAt, PMF.pure_map]; rfl

variable (hone : ∀ q s H, (one (.inl (.inl q)) s).eval H = PMF.pure (H q, s))

include hone in
theorem ask₃ (c u) : (effect RC K X _ (.inr (.inl c))).run (A₃ K X one F H ω) u =
    PMF.pure (joinH F H c, u) := by
  refine (PMF.bind_pure _).trans ((PMF.bind_pure _).trans ?_)
  simp only [A₄, compose, access, run_map, run_ask, worldAt, hone, PMF.pure_map]

/-- Equal books, and the register holds `ψ`. -/
def At (s : σ) (ψ : Ket X.reg.W) (u : Fn × Unit) (u' : U₃ X σ) : Prop := u.1 = u'.1 ∧ u'.2 = (ψ, s)

theorem joint_read₃ (p s ψ) : Joint (A₁ K ω) (A₃ K X one F H ω) (At X s ψ) (alone (read p)) (alone (read p))
    fun a b u u' => a = b ∧ At X s ψ u u' := fun u u' h => by
  rw [read₁, read₃]; exact .pure ⟨by rw [h.1], h⟩

theorem joint_purchase₃ (p b s ψ) : Joint (A₁ K ω) (A₃ K X one F H ω) (At X s ψ)
    (purchase (S := S) p b) (purchase (S := S) p b)
    fun a a' u u' => a = a' ∧ a'.2.book = b.book ∧ At X s ψ u u' := by
  have buy : ∀ p, Joint (A₁ K ω) (A₃ K X one F H ω) (At X s ψ)
      (call (M := (W₁ K).M) (RG := fun _ => Option O) p)
      (call (M := (WEng (RC := RC) K X).M) (RG := fun _ => Option O) p)
      fun a b u u' => a = b ∧ At X s ψ u u' := by
    rintro p ⟨f, u⟩ ⟨_, u'⟩ ⟨rfl : f = _, h⟩
    rw [buy_at (ω := ω) (fun _ _ => rfl), buy₃]
    refine .pure ?_
    cases f.spend p.1 p.2.1 1 <;> exact ⟨rfl, rfl, h⟩
  unfold purchase; dsimp only
  repeat' first
    | exact (joint_read₃ K X one F H ω _ s ψ).map fun _ _ _ _ h => ⟨by rw [h.1]; rfl, rfl, h.2⟩
    | exact (buy _).map fun _ _ _ _ h => ⟨by rw [h.1]; rfl, rfl, h.2⟩
    | exact .pure fun _ _ h => ⟨rfl, rfl, h⟩
    | split

/-- The calls of `X`'s program in the ideal world, with its oracle fixed. -/
noncomputable def baked : ∀ y : Q' ⊕ Triple, Log Q' R' × Purse O →
    SimProg (W₁ K) (SimR R' y × (Log Q' R' × Purse O))
  | .inl q, t => pure (H q, t)
  | .inr p, t => (fun o => (o.1, t.1, o.2)) <$> purchase (S := S) p t.2

/-- One program of `X`, with the register in the state. -/
noncomputable def leftRun {α} (cs : List ℕ) (c : Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') α)
    (ψ : Ket X.reg.W) (t : Log Q' R' × Purse O) : SimProg (W₁ K) ((α × Ket X.reg.W) × (Log Q' R' × Purse O)) :=
  (c.sim (Quantum.step (askCs cs)) ψ).sim (baked K H) t

include hone in
theorem run_rel₃ {α} {cs} {b₀ : Book} (hc : ∀ i ∈ cs, i ∈ b₀.corrupt)
    (c : Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') α) (s ψ L) (b : Purse O) (hb : b.book = b₀) :
    Joint (A₁ K ω) (A₃ K X one F H ω) (At X s ψ) (leftRun K X H cs c ψ (L, b))
      (c.sim (openOp RC K X _ cs) b) fun o o' u u' =>
        o.1.1 = o'.1 ∧ o.2.2 = o'.2 ∧ o'.2.book = b₀ ∧ At X s o.1.2 u u' := by
  have := Joint.sim (h := A₁ K ω) (h' := A₃ K X one F H ω)
    (k := fun x (t : Ket X.reg.W × Log Q' R' × Purse O) => (fun o => (o.1.1, o.1.2, o.2)) <$>
      (Quantum.step (askCs cs) x t.1).sim (baked (S := S) K H) t.2)
    (k' := openOp RC K X _ cs) (Φ := fun t b u u' => t.2.2 = b ∧ b.book = b₀ ∧ At X s t.1 u u') (by
      clear hb b L ψ
      rintro x ⟨φ, L, b⟩ _ ⟨f, u⟩ ⟨_, _⟩ ⟨rfl, hb, rfl : f = _, rfl⟩
      dsimp only at hb ⊢
      rcases x with (I | q) | (q | p)
      · simp only [openOp, run_map]
        erw [act₃]
        simp only [Quantum.step, sim_coin, run_map, run_coin, PMF.map_comp]
        exact .of_map _ _ _ fun o _ => ⟨rfl, rfl, hb, rfl, rfl⟩
      · obtain ⟨G, e, hG⟩ := run_readAll (hash := askCs (R' := R') cs)
          (h := compose (baked (S := S) K H) (A₁ K ω)) (s := ((L, b), f, u))
          (H := shown K.bytes cs b (fun | .inl c => H c | .inr _ => none) (seen ω f)) (by
            rintro (c | p)
            · simp [askCs, compose, baked, shown, PMF.pure_map]
            · by_cases h : p.1 ∈ cs
              · simp only [askCs, h, if_true, run_ask, compose, baked, purchase, hc _ h, hb, peek, run_map,
                  read₁, PMF.pure_map, shown, site]
                rfl
              · simp [askCs, h, shown]) X.reg.D.toList
        simp only [openOp, run_map]
        erw [query₃]
        simp only [Quantum.step, sim_map, run_map, run_sim, e, PMF.pure_map]
        refine .pure ⟨trivial, rfl, hb, rfl, ?_⟩
        refine congrArg (fun π => (φ.perm π, s)) (q.σ_congr fun x hx => ?_)
        rw [hG x (Finset.mem_toList.2 hx)]
        cases x <;> rfl
      · simp only [openOp, run_map]
        erw [ask₃ K X one F H ω hone]
        simp only [Quantum.step, sim_map, sim_ask, baked, run_map, pure_def, run_pure, PMF.pure_map]
        refine .pure ?_
        exact ⟨rfl, rfl, hb, rfl, rfl⟩
      · have := joint_purchase₃ (S := S) K X one F H ω p b s φ (f, u) (f, φ, s) ⟨rfl, rfl⟩
        simp only [openOp, Quantum.step, sim_map, run_map, PMF.map_comp, sim_ask, baked]
        refine .map_left (this.mono (fun o o' h => ?_) le_rfl)
        exact ⟨by simp [h.1], by simp [h.1], h.2.1.trans hb, h.2.2⟩)
    c (ψ, L, b) b
  rw [leftRun, sim_sim]
  exact fun u u' h => by
    rw [run_map]
    exact .map_left ((this u u' ⟨rfl, hb, h⟩).mono (fun o o' h => h) le_rfl)

noncomputable def bakeH : ∀ x : ((rom Q' R').E ⊕ Q') ⊕ Triple,
    (rom Q' R').Adv Triple (fun _ => Option Bytes) (SumR (SumR (rom Q' R').RE R') (fun _ => Option Bytes) x)
  | .inl (.inl e) => e.elim
  | .inl (.inr c) => pure (H c)
  | .inr p => call (RG := fun _ => Option Bytes) p

theorem exec_baked {α} (cs) (c : Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') α) (ψ t) :
    ((X.exec cs c ψ).subst (bakeH H)).sim (innerH (S := S) (W := W₁ K)) t = leftRun K X H cs c ψ t := by
  rw [Final.QSim.exec, subst_subst, sim_subst, leftRun]
  congr 1; funext y t; cases y
  · rfl
  · exact sim_ask ..

theorem map_baked {α β} (f : α × Ket X.reg.W → β) (cs) (c : Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') α) (ψ t) :
    ((f <$> X.exec cs c ψ).subst (bakeH H)).sim (innerH (S := S) (W := W₁ K)) t =
      (fun o => (f o.1, o.2)) <$> leftRun K X H cs c ψ t := by
  rw [subst_map, sim_map, exec_baked]

theorem inner_baked (q t) : inner (S := S) (W := W₁ K) (bake X.peel.simulator H) q t =
    (fun o => (o.1.1, (o.1.2, o.2.1), o.2.2)) <$> ((X.peel.simulator.step q t.1.1).subst (bakeH H)).sim
      (innerH (S := S)) (t.1.2, t.2) := by
  unfold Wrap.inner bake
  congr 2

variable {X} {I : X.σ → ℕ → List ℕ → Prop} (T : Tame X I)

/-- Related states of the two engines. -/
def Near (I : X.σ → ℕ → List ℕ → Prop) (s : σ) (n : ℕ) (c : List ℕ) (t : (X.σ × Ket X.reg.W) × Log Q' R')
    (t' : X.σ) (u : Fn × Unit) (u' : U₃ X σ) : Prop := t.1.1 = t' ∧ I t' n c ∧ At X s t.1.2 u u'

include hone in
theorem openRun_rel {α} (c : X.σ → Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') (α × X.σ)) (x s ψ L)
    (b : Purse O) {p : X.σ → Prop} (hp : (c x).Leaves fun o => p o.2) (hc : ∀ i ∈ X.corrupt x, i ∈ b.book.corrupt) :
    Joint (A₁ K ω) (A₃ K X one F H ω) (At X s ψ)
      ((fun o => (o.1.1.1, ((o.1.1.2, o.1.2), o.2.1), o.2.2)) <$> leftRun K X H (X.corrupt x) (c x) ψ (L, b))
      (openRun RC K X _ c (x, b)) fun o o' u u' => o.1 = o'.1 ∧ o.2.2 = o'.2.2 ∧ o'.2.2.book = b.book ∧
        o.2.1.1.1 = o'.2.1 ∧ p o'.2.1 ∧ At X s o.2.1.1.2 u u' :=
  ((run_rel₃ K X one F H ω hone hc (c x) s ψ L b rfl).leaves (hp.sim _ _)).map
    fun _ _ _ _ ⟨l, h1, h2, h3, h4⟩ => ⟨by rw [h1], h2, h3, by rw [h1], l, h4⟩

include hone T in
theorem pair (s : σ) : Pair (inner (S := S) (W := W₁ K) (bake X.peel.simulator H)) (openEng RC K X _)
    (A₁ K ω) (A₃ K X one F H ω) (Near I s) where
  bytes := rfl
  call q hq n c t t' b hc := by
    obtain ⟨⟨x, ψ⟩, L⟩ := t
    refine .of_pre ?_
    rintro (rfl : x = _)
    refine .of_pre fun h => ?_
    have := (openRun_rel K one F H ω hone (X.call q) x s ψ L b (p := (I · (nextKeys q n) (nextCorrupt q n c)))
      (T.call q _ _ _ hq h) fun i hi => hc i (T.sub _ _ _ h i hi)).mono (P' := At X s ψ) (fun _ _ h => h)
      (Ψ' := fun o o' u u' => o.1 = o'.1 ∧ o.2.2 = o'.2.2 ∧ o'.2.2.book = b.book ∧
        Near I s (nextKeys q n) (nextCorrupt q n c) o.2.1 o'.2.1 u u') fun _ _ _ _ p => p
    cases q <;>
    · refine Eq.subst (motive := fun y => Joint _ _ _ y _ _) (Eq.symm ?_) this
      exact (inner_baked K X H _ _).trans ((congrArg _ (map_baked K X H _ _ _ _ _)).trans (Functor.map_map ..))
  read p n c t t' := .of_pre fun e => .of_pre fun h =>
    (joint_read₃ K X one F H ω p s _).mono (fun _ _ h => h) fun _ _ _ _ r => ⟨r.1, e, h, r.2⟩

variable {J : List S.CK → σ → Prop} (fgn : List Bytes → Q → Bool) (ld : Bytes → C) (v : Bool)

/-- One step of both simulators under the functionality. -/
theorem joint_sim {γ} {c : SimProg (W₁ K) (γ × (simAt K X H).σ)} {c' : SimProg (WEng (RC := RC) K X) (γ × OpenSt K X)}
    {l ks t} {t' : OpenSt K X} (f : Fn)
    (h : ∀ s, t.1 = t'.2.1 → Joint (A₁ K ω) (A₃ K X one F H ω) (AtBook (Near I s) t.2 t'.2.2) c c'
      fun o o' u u' => o.1 = o'.1 ∧ o.2.1 = o'.2.2.1 ∧ o'.2.1 = t'.1 ∧ AtBook (Near I s) o.2.2 o'.2.2.2 u u') :
    Joint (at₁ K ω) (worldAt K one (openReg X) F H ω) (fun _ u => Rel (RC := RC) (N := N) K X fgn ld I J H l ks (t, {}) (t', {}) u)
      ((fun o => (o.1.1, o.1.2, o.2)) <$> c.sim access f) ((fun o => (o.1.1, o.1.2, o.2)) <$> (up K X c').sim access f)
      (Post fun _ t t' _ u => Rel (RC := RC) (N := N) K X fgn ld I J H l ks (t, {}) (t', {}) u) := by
  rintro u ⟨ψ, s⟩ ⟨-, r2, r3, r4, r5, r6, r7⟩
  rw [run_map, run_map, run_sim, run_sim, PMF.map_comp, PMF.map_comp]
  erw [run_up]
  refine .map_iff ((h s r2 (f, u) (f, ψ, s) ⟨r4, congrArg Prod.fst r3, r5, rfl,
    by rw [show t.2.1.1.2 = ψ from congrArg Prod.snd r3]⟩).mono ?_ le_rfl)
  rintro o o' ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩
  exact ⟨p1, p7, rfl, p2, Prod.ext p5 (congrArg Prod.fst p8).symm, p4, p6, p3 ▸ r6, by
    simp only [Function.comp, p8]; exact r7⟩

theorem step_up (x t f) (c : SimProg (WEng (RC := RC) K X) _) (h : (engineOf (RC := RC) (N := N) K X fgn ld).step x t = up K X c) :
    sim (engineOf (RC := RC) (N := N) K X fgn ld).toSimulator x (t, f) = (fun o => (o.1.1, o.1.2, o.2)) <$> (up K X c).sim access f := by
  rw [← h]; rfl

theorem both_of {γ} {c : (W₁ K).M.Prog (γ × (simAt K X H).σ × Fn)} {c' : _} {l ks t t' u}
    (h : Joint (at₁ K ω) (worldAt K one (openReg X) F H ω) (fun _ u => Rel (RC := RC) (N := N) K X fgn ld I J H l ks (t.1, {}) (t'.1, {}) u) c c'
      (Post fun _ t t' _ u => Rel (RC := RC) (N := N) K X fgn ld I J H l ks (t, {}) (t', {}) u))
    (e : Rel (RC := RC) (N := N) K X fgn ld I J H l ks t t' u) :
    Lift (Both (engineOf (RC := RC) (N := N) K X fgn ld) (Rel (RC := RC) (N := N) K X fgn ld I J H l ks)) 0 ((c.run (at₁ K ω) ()).map Prod.fst) (c'.run (worldAt K one (openReg X) F H ω) u) :=
  .map_left ((h () u ⟨rfl, e.2⟩).mono (fun _ _ p => ⟨p.1, p.2.1, p.2.2.2⟩) le_rfl)

theorem step_lift {l ks} (x : (qrom R M).E ⊕ Q) {t t' f u} (c : SimProg (WEng (RC := RC) K X) _)
    (h : (engineOf (RC := RC) (N := N) K X fgn ld).step (.inl x) t' = up K X c) (e : Rel (RC := RC) (N := N) K X fgn ld I J H l ks (t, f) (t', f) u)
    (hj : ∀ s, t.1 = t'.2.1 → Joint (A₁ K ω) (A₃ K X one F H ω) (AtBook (Near I s) t.2 t'.2.2)
      ((simAt K X H).step (.inl x) t) c
      fun o o' u u' => o.1 = o'.1 ∧ o.2.1 = o'.2.2.1 ∧ o'.2.1 = t'.1 ∧ AtBook (Near I s) o.2.2 o'.2.2.2 u u') :
    Lift (Both (engineOf (RC := RC) (N := N) K X fgn ld) (Rel (RC := RC) (N := N) K X fgn ld I J H l ks)) 0 (outside K v (simAt K X H) ω (.inl x) (t, f))
      ((sim (engineOf (RC := RC) (N := N) K X fgn ld).toSimulator (.inl x) (t', f)).run (worldAt K one (openReg X) F H ω) u) :=
  (step_up K fgn ld _ _ f c h).symm ▸ both_of K one F H ω fgn ld (joint_sim K one F H ω fgn ld f hj) e

include T hone in
theorem twin (l ks) : Twin (simAt K X H) (engineOf (RC := RC) (N := N) K X fgn ld).toSimulator (at₁ K ω) (worldAt K one (openReg X) F H ω)
    fun _ t t' _ u => Rel (RC := RC) (N := N) K X fgn ld I J H l ks (t, {}) (t', {}) u where
  bytes := rfl
  mono _ _ _ _ _ _ h := h
  call q t t' f := joint_sim K one F H ω fgn ld (c' := openCall RC K X _ fgn ld (.inl (.inr q)) t') f fun s e => by
    rw [lifted_call]
    obtain ⟨c, t⟩ := t; obtain ⟨l', _, t'⟩ := t'; cases e
    have := (pair K one F H ω hone T s).callOn K q c t t'
    rw [← id_map (callOn K _ q (c, t))]
    exact this.map fun _ _ _ _ p => ⟨p.1, p.2.1, rfl, p.2.2⟩
  read p _ t t' u u' r :=
    Eq.subst (motive := fun y => Lift _ 0 _ y) (Eq.symm (PMF.bind_pure _))
      (Eq.subst (motive := fun y => Lift _ 0 y _) (Eq.symm (PMF.bind_pure _)) (.pure ⟨rfl, r⟩))

include T hone in
theorem twin_call (l ks q t t' u) (e : Rel (RC := RC) (N := N) K X fgn ld I J H l ks t t' u) :
    Lift (Both (engineOf (RC := RC) (N := N) K X fgn ld) (Rel (RC := RC) (N := N) K X fgn ld I J H l ks)) 0 (outside K v (simAt K X H) ω (.inr q) t)
      ((fn (S := S) (engineOf (RC := RC) (N := N) K X fgn ld) v q t').run (worldAt K one (openReg X) F H ω) u) := by
  obtain ⟨t, f⟩ := t; obtain ⟨t', _⟩ := t'
  obtain rfl : f = _ := e.1
  exact both_of K one F H ω fgn ld ((twin K one F H ω hone T fgn ld l ks).functionality S v ⊤ q
    (fun _ e => e.elim) t t' f) e

theorem twin_names (l t t' u) (e : Rel (RC := RC) (N := N) K X fgn ld I J H none [] t t' u) :
    ∀ o ∈ ((tell (engineOf (RC := RC) (N := N) K X fgn ld) (.names l) t').run (worldAt K one (openReg X) F H ω) u).support, Rel (RC := RC) (N := N) K X fgn ld I J H (some l) [] t o.1 o.2 := by
  intro o ho
  obtain rfl : o = (((l, t'.1.2), t'.2), u) := (PMF.mem_support_pure_iff _ _).1 ho
  exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, by rintro _ ⟨⟩; rfl, e.2.2.2.2.2.2⟩

include T hone in
theorem twin_hash (l ks q t t' u) (e : Rel (RC := RC) (N := N) K X fgn ld I J H (some l) ks t t' u) :
    Lift (Both (engineOf (RC := RC) (N := N) K X fgn ld) (Rel (RC := RC) (N := N) K X fgn ld I J H (some l) ks)) 0
      (if fgn l q then PMF.pure (F q, t) else outside K v (simAt K X H) ω (.inl (.inr q)) t)
      ((sim (engineOf (RC := RC) (N := N) K X fgn ld).toSimulator (.inl (.inr q)) t').run (worldAt K one (openReg X) F H ω) u) := by
  obtain ⟨t, f⟩ := t; obtain ⟨⟨l', t'⟩, _⟩ := t'
  obtain rfl : f = _ := e.1
  obtain rfl : l' = l := e.2.2.2.2.2.1 _ rfl
  by_cases hq : fgn l' q
  · rw [if_pos hq, step_up K fgn ld (.inl (.inr q)) (l', t') f ((·, l', t') <$> effect RC K X _ (.inr (.inl (.inl q))))
      (congrArg (up K X) (if_pos hq)), run_map, run_sim]
    have := (run_up K X one F H ω ((·, l', t') <$> effect RC K X _ (.inr (.inl (.inl q)))) (f, u)).trans
      ((run_map ..).trans (congrArg _ (ask₃ K X one F H ω hone _ _)))
    refine Eq.subst (motive := fun y => Lift _ 0 _ (PMF.map _ (PMF.map _ y))) this.symm ?_
    simp only [PMF.pure_map]
    exact .pure ⟨rfl, e⟩
  · rw [if_neg hq]
    refine step_lift K one F H ω fgn ld v (.inr q) ((fun o : R q × X.σ × Purse O => (o.1, l', t'.1, o.2)) <$>
      openRun RC K X _ (X.call (.inl q)) t'.2) (congrArg (up K X) (if_neg hq)) e fun s e => ?_
    exact ((pair K one F H ω hone T s).plain (.inl q) trivial (fun _ => rfl) (fun _ _ => rfl) t.2 t'.2).map
      fun _ _ _ _ p => ⟨p.1, e, rfl, p.2⟩

theorem lifted_adv (x c t) : (simAt K X H).step (.inl x) (c, t) =
    (fun o => (o.1.1, c, (o.1.2, o.2.1), o.2.2)) <$> ((X.peel.simulator.step (.inl x) t.1.1).subst (bakeH H)).sim
      (innerH (S := S) (W := W₁ K)) (t.1.2, t.2) :=
  Eq.trans (b := (fun o => (o.1, c, o.2)) <$> inner (S := S) (bake X.peel.simulator H) (.inl x) t) rfl
    (by rw [inner_baked, Functor.map_map])

include T hone in
theorem wake_rel (x s ψ L) (b : Purse O) (h : I x b.book.keys b.book.corrupt) :
    Joint (A₁ K ω) (A₃ K X one F H ω) (At X s ψ) (leftRun K X H (X.corrupt x) (X.wake x) ψ (L, b))
      ((X.wake x).sim (openOp RC K X _ (X.corrupt x)) b) fun o o' u u' =>
        I o'.1 b.book.keys b.book.corrupt ∧
          o.1.1 = o'.1 ∧ o.2.2 = o'.2 ∧ o'.2.book = b.book ∧ At X s o.1.2 u u' :=
  (run_rel₃ K X one F H ω hone (T.sub _ _ _ h) _ s ψ L b rfl).leaves ((T.wake _ _ _ h).sim _ _)

theorem openWake_eq (t) : openWake RC K X (Classical.arbitrary O) t =
    (X.wake t.1).sim (openOp RC K X _ (X.corrupt t.1)) t.2 := by
  simp only [openWake, openRun, sim_map, Functor.map_map]
  exact id_map _

include T hone in
theorem twin_act (l ks A t t' u) (e : Rel (RC := RC) (N := N) K X fgn ld I J H l ks t t' u) :
    Lift (Both (engineOf (RC := RC) (N := N) K X fgn ld) (Rel (RC := RC) (N := N) K X fgn ld I J H l ks)) 0 (outside K v (simAt K X H) ω (.inl (.inl (.act A))) t)
      ((sim (engineOf (RC := RC) (N := N) K X fgn ld).toSimulator (.inl (.inl (.act A))) t').run (worldAt K one (openReg X) F H ω) u) := by
  obtain ⟨⟨c, ⟨⟨x, ψ⟩, L⟩, b⟩, f⟩ := t; obtain ⟨⟨l', c', x', b'⟩, _⟩ := t'
  obtain rfl : f = _ := e.1
  refine step_lift K one F H ω fgn ld v _ (openWake RC K X _ (x', b') >>= fun t =>
    (·, l', c', t) <$> effect RC K X _ (.inl (.act (A.onLeft X.e)))) (by
      simp only [up, subst_bind, subst_map]
      exact (congrArg (· >>= _) ((congrArg _ (subst_map ..)).trans (subst_map ..))).trans (bind_map_left ..))
    e fun s e => ?_
  refine .of_pre ?_
  rintro (rfl : b = _)
  refine .of_pre ?_
  rintro (rfl : x = _)
  refine .of_pre fun h => ?_
  have := (wake_rel K one F H ω hone T x s ψ L b h).bind
    (Θ := fun (o : Fin A.n × (simAt K X H).σ) (o' : Fin A.n × OpenSt K X) u u' => o.1 = o'.1 ∧ o.2.1 = o'.2.2.1 ∧
      o'.2.1 = l' ∧ AtBook (Near I s) o.2.2 o'.2.2.2 u u')
    (k := fun o => (fun a => (a.1, c, ((o.1.1, a.2), o.2.1), o.2.2)) <$> Comp.coin ((A.onLeft X.e).born o.1.2))
    (k' := fun t => (·, l', c', t) <$> effect RC K X _ (.inl (.act (A.onLeft X.e)))) (by
      rintro o o' u ⟨g, _⟩ ⟨h1, h2, h3, h4, h5, rfl⟩
      rw [run_map, run_map, act₃, run_coin, PMF.map_comp, PMF.map_comp]
      exact .of_map _ _ _ fun a _ => ⟨rfl, e, rfl, h3, h2, h4 ▸ h1, h5, rfl⟩)
  rw [openWake_eq]
  refine Eq.subst (motive := fun y => Joint _ _ _ y _ _) (Eq.symm ?_) this
  refine (lifted_adv K H _ c _).trans ?_
  rw [← exec_baked K X H]
  simp only [Final.QSim.simulator, sim_bind, sim_coin, map_def, bind_assoc', pure_bind', subst_bind, subst_pure,
    sim_pure, subst_coin]
  rfl

theorem born_onLeft (π : Equiv.Perm M.W) (ψ) : ((Instr.perm π).onLeft X.e).born ψ =
    PMF.pure ((0 : Fin 1), ψ.perm ((X.e.trans (π.prodCongr (.refl _))).trans X.e.symm)) := by
  have : ∀ (A B : Fin 1 → Matrix X.reg.W X.reg.W ℂ) h h', A = B →
      (⟨1, A, h⟩ : Instr X.reg.W).born ψ = (⟨1, B, h'⟩ : Instr X.reg.W).born ψ := by
    rintro A _ h h' rfl; rfl
  refine (this _ _ ((Instr.perm π).onLeft X.e).sum (Instr.perm ((X.e.trans (π.prodCongr (.refl _))).trans X.e.symm)).sum (funext fun _ => ?_)).trans
    (born_perm ((X.e.trans (π.prodCongr (.refl _))).trans X.e.symm) ψ)
  ext a b
  simp [Instr.onLeft, onLeft, Instr.perm, Equiv.eq_symm_apply, Prod.ext_iff, ← ite_and, and_comm]

theorem get_both (f : Q → Bool) (P : Log Q R) {c} (hc : c ∈ M.D) :
    Log.get (P ++ tbl F (M.D.toList.filter f)) c = (P.get c).or (if f c then some (F c) else none) := by
  rw [get_app', get_tbl]; simp [hc]

theorem still_eq (f : Q → Bool) (P) (q : Query R M) (G) :
    (overQuery (P ++ tbl F (M.D.toList.filter f)) q).onB Option.isNone G =
      (overQuery P q).onB (·.all f) F := by
  ext w
  rw [Query.onB_apply, Query.onB_apply]
  simp only [overQuery]
  rcases Option.eq_none_or_eq_some (q.at' w) with e | ⟨c, e⟩
  · simpa [e] using q.reads _ _ w (by simp [e])
  · have := get_both F f P (q.dom _ _ e)
    rcases Option.eq_none_or_eq_some (P.get c) with e' | ⟨r, e'⟩ <;> by_cases hf : f c <;>
      simp [e, Option.filter, this, e', hf] <;>
      exact q.reads _ _ w fun c' h => by cases e.symm.trans h; simp [this, e', hf]

theorem rest_eq (f : Q → Bool) (P) (q : Query R M) :
    (overQuery (P ++ tbl F (M.D.toList.filter f)) q).part (fun _ => true) =
      (overQuery P q).part fun c => !f c := by
  have : ∀ w G, ((overQuery (P ++ tbl F (M.D.toList.filter f)) q).part fun _ => true).at' w =
      ((overQuery P q).part fun c => !f c).at' w ∧
      ((overQuery (P ++ tbl F (M.D.toList.filter f)) q).part fun _ => true).σ G w =
      ((overQuery P q).part fun c => !f c).σ G w := fun w G => by
    simp only [Query.part, Query.onB_apply, overQuery]
    rcases Option.eq_none_or_eq_some (q.at' w) with e | ⟨c, e⟩
    · simp [e]
    · have := get_both F f P (q.dom _ _ e)
      rcases Option.eq_none_or_eq_some (P.get c) with e' | ⟨r, e'⟩ <;> by_cases hf : f c <;>
        simp [e, Option.filter, this, e', hf]
      exact q.reads _ _ w fun c' h => by cases e.symm.trans h; simp [this, e', hf]
  have h1 := funext fun w => (this w F).1
  have h2 := funext fun G => Equiv.ext fun w => (this w G).2
  revert h1 h2
  cases (overQuery (P ++ tbl F (M.D.toList.filter f)) q).part fun _ => true
  cases (overQuery P q).part fun c => !f c
  rintro rfl rfl; rfl

theorem query_left (f : Q → Bool) (P) (q : Query R M) (c x ψ L b u) :
    ((simAt K X H).step (.inl (.inl (.query (overQuery (P ++ tbl F (M.D.toList.filter f)) q))))
      (c, ((x, ψ), L), b)).run (A₁ K ω) u =
    (leftRun K X H (X.corrupt x) (X.wake x) ψ (L, b) >>= fun o =>
      (fun a => ((), c, (a.1, a.2.1), a.2.2)) <$> leftRun K X H (X.corrupt x)
        (X.query ((overQuery P q).part fun c => !f c) o.1.1)
        (o.1.2.perm ((X.e.trans (((overQuery P q).onB (·.all f) F).prodCongr (.refl _))).trans X.e.symm)) o.2).run
      (A₁ K ω) u := by
  rw [lifted_adv]
  refine (congrArg (fun y => Comp.run (A₁ K ω) (_ <$> y) u) (map_baked K X H _ (X.corrupt x)
    (X.peel.query _ x) ψ (L, b))).trans ?_
  rw [← still_eq F f P q fun _ => Classical.arbitrary _, ← rest_eq F]
  generalize overQuery (P ++ tbl F (M.D.toList.filter f)) q = q
  simp only [Final.QSim.peel, leftRun, sim_bind, sim_ask, Quantum.step, born_onLeft,
    run_map, run_bind, sim_coin, run_coin, PMF.map_bind, PMF.pure_map, PMF.pure_bind, PMF.map_comp]
  rfl

theorem openAsk_eq (q : Query R M) (l c x b) :
    ((), ·) <$> openAsk RC K X (Classical.arbitrary O) fgn q (l, c, x, b) =
      (X.wake x).sim (openOp RC K X _ (X.corrupt x)) b >>= fun t =>
        effect RC K X _ (.inl (.query (foreignQuery X (fgn l) q))) >>= fun _ => (fun a => ((), l, c, a)) <$>
          (X.query (q.part fun c => !fgn l c) t.1).sim (openOp RC K X _ (X.corrupt t.1)) t.2 := by
  simp only [openAsk, openWake_eq, openRun, _root_.map_bind, sim_map, Functor.map_map]

include T hone in
theorem query_rel (hw : Calm X) (f : Q → Bool) (q q' : Query R M) (l : List Bytes) (c : Core S) (x s ψ L)
    (b : Purse O) (h : I x b.book.keys b.book.corrupt) :
    Joint (A₁ K ω) (A₃ K X one F H ω) (At X s ψ)
      (leftRun K X H (X.corrupt x) (X.wake x) ψ (L, b) >>= fun o =>
        (fun a => ((), c, (a.1, a.2.1), a.2.2)) <$> leftRun K X H (X.corrupt x) (X.query q' o.1.1)
          (o.1.2.perm ((X.e.trans ((q.onB (·.all f) F).prodCongr (.refl _))).trans X.e.symm)) o.2)
      ((X.wake x).sim (openOp RC K X _ (X.corrupt x)) b >>= fun t =>
        effect RC K X _ (.inl (.query (foreignQuery X f q))) >>= fun _ => (fun a => ((), l, c, a)) <$>
          (X.query q' t.1).sim (openOp RC K X _ (X.corrupt t.1)) t.2)
      fun o o' u u' => o.1 = o'.1 ∧ o.2.1 = o'.2.2.1 ∧ o'.2.1 = l ∧ AtBook (Near I s) o.2.2 o'.2.2.2 u u' := by
  refine ((wake_rel K one F H ω hone T x s ψ L b h).leaves ((hw x).sim _ _)).bind ?_
  rintro ⟨⟨y, φ⟩, L, d⟩ ⟨_, _⟩ ⟨g, u⟩ ⟨_, _⟩ ⟨h0, h1, rfl : y = _, rfl : d = _, h4, rfl : g = _, rfl⟩
  dsimp only at h0 h1 h4 ⊢
  rw [run_bind, query₃, PMF.pure_bind, h0]
  refine (((run_rel₃ K X one F H ω hone (T.sub _ _ _ h) _ s _ L d h4).leaves
    ((T.query q' _ _ _ h1).sim _ _)).map (k := fun a => ((), c, (a.1, a.2.1), a.2.2)) (k' := fun a => ((), l, c, a))
    (Θ := fun o o' u u' => o.1 = o'.1 ∧ o.2.1 = o'.2.2.1 ∧ o'.2.1 = l ∧ AtBook (Near I s) o.2.2 o'.2.2.2 u u')
    ?_) (g, u) (g, _, s) ⟨rfl, rfl⟩
  rintro _ _ _ _ ⟨a0, a1, a2, a3, a4⟩
  exact ⟨rfl, rfl, rfl, a2, a1, a3 ▸ a0, a4⟩

include T hone in
theorem twin_query (hw : Calm X) (l ks P q t t' u) (e : Rel (RC := RC) (N := N) K X fgn ld I J H (some l) ks t t' u) :
    Lift (Both (engineOf (RC := RC) (N := N) K X fgn ld) (Rel (RC := RC) (N := N) K X fgn ld I J H (some l) ks)) 0 (outside K v (simAt K X H) ω
      (.inl (.inl (.query (overQuery (P ++ tbl F (M.D.toList.filter (fgn l))) q)))) t)
      ((sim (engineOf (RC := RC) (N := N) K X fgn ld).toSimulator (.inl (.inl (.query (overQuery P q)))) t').run (worldAt K one (openReg X) F H ω) u) := by
  obtain ⟨⟨c, ⟨⟨x, ψ⟩, L⟩, b⟩, f⟩ := t; obtain ⟨⟨l', c', x', b'⟩, _⟩ := t'
  obtain rfl : f = _ := e.1
  obtain rfl : l' = l := e.2.2.2.2.2.1 _ rfl
  have hj : ∀ s, c = c' → Joint (A₁ K ω) (A₃ K X one F H ω) (AtBook (Near I s) (((x, ψ), L), b) (x', b'))
      ((simAt K X H).step (.inl (.inl (.query (overQuery (P ++ tbl F (M.D.toList.filter (fgn l'))) q))))
        (c, ((x, ψ), L), b)) (((), ·) <$> openAsk RC K X _ fgn (overQuery P q) (l', c', x', b'))
      fun o o' u u' => o.1 = o'.1 ∧ o.2.1 = o'.2.2.1 ∧ o'.2.1 = l' ∧ AtBook (Near I s) o.2.2 o'.2.2.2 u u' := by
    rintro s rfl u u' ⟨rfl : b = b', rfl : x = x', h, r⟩
    rw [openAsk_eq, query_left]
    exact query_rel K one F H ω hone T hw _ _ _ l' c x s ψ L b h u u' r
  rw [step_up K fgn ld (.inl (.inl (.query (overQuery P q)))) (l', c', x', b') f
    (((), ·) <$> openAsk RC K X _ fgn (overQuery P q) (l', c', x', b')) (by simp only [up, subst_map]; rfl)]
  exact both_of K one F H ω fgn ld (joint_sim K one F H ω fgn ld f hj) e

end Sylvanite.Final.Uc.Left
