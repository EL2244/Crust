import Sylvanite.Proof.Math.Quantum.SimDefs
import Sylvanite.Proof.Math.Quantum.SeekLazyTame
/-! Programs of the thin simulator that the limited random function never refuses. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function Model Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {E : (C.suite N).cl.Thin} {M : Reg Bytes} {α β : Type}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F} {hT : Tags T}
  {d : (C.suite N).ServerKey} {K₁ : Type} [LinearOrder K₁] {κ : (M.on (inD T u E M)).D ↪ K₁} {n : ℕ}
  {O : Bytes → Block} {Z : Outs (C.suite N) u} {b : Book} {cs : List ℕ} {f : Fn}

variable (T E κ n) in
abbrev OnL := Quantum.Prog (OutR N u) (regO T E κ n) (Out C N u) (OutR N u)
variable (T E κ n) in
abbrev KetL := Ket (regL T E κ n).W

variable (T u E M) in
noncomputable abbrev regH := (M.on (inD T u E M)).held (OutR N u) (outD T u M) 67

variable (O Z) in
/-- A program on the list, on fixed functions. -/
noncomputable def runP (c : OnL T E κ n α) (ψ : KetL T E κ n) : PMF (α × KetL T E κ n × Unit) :=
  c.run (stepAt (M := regO T E κ n) (fun _ => outAt O Z) fun y t => PMF.pure (outAt O Z y, t)) (ψ, ())

variable (O Z b cs) in
/-- A program of the simulator in the ideal world. -/
noncomputable def runW (c : SimL T E κ n α) (ψ : KetL T E κ n) (f : Fn) :=
  runI T.sch (regL T E κ n) O b cs c ψ f (tape T Z)

open Classical in
variable (cs) in
/-- Zero on instruments and on queries that read outputs of the keys `cs` only. -/
noncomputable def wLoud : Op (OutR N u) (regO T E κ n) ⊕ Out C N u → ℕ
  | .inl (.act _) => 0
  | .inl (.query q) => if ∀ w p, q.at' w = some (.inr p) → p.1.1 ∈ cs then 0 else 1
  | .inr _ => 1

theorem runW_quiet (hc : ∀ i ∈ cs, i ∈ b.corrupt) {c : OnL T E κ n α} (h : c.Cost (wLoud cs) 0) (ψ) :
    runW O Z b cs (c.subst (routeS T E κ n)) ψ f =
      (runP O Z c ψ).map fun o => (((o.1, o.2.1), f), tape T Z) := by
  unfold runW runP
  induction c generalizing ψ with
  | pure a => erw [run_pure, PMF.pure_map]; rfl
  | sample p k ih =>
    erw [runI_bind (c := coin p), runI_coin, PMF.bind_map, run_sample, PMF.map_bind]
    exact congrArg _ (funext fun x => ih x (h.of_sample x) ψ)
  | query x k ih =>
    obtain ⟨h₀, hk⟩ := h.of_query
    erw [runI_bind (c := routeS T E κ n x), run_query, PMF.map_bind]
    rcases x with (I | q) | y
    · erw [runI_act, PMF.bind_map]
      simp only [stepAt, opAt, PMF.bind_map]
      exact congrArg _ (funext fun x => ih x.1 (hk x.1) x.2)
    · have hq : ∀ w p, q.at' w = some (.inr p) → p.1.1 ∈ cs := by
        by_contra e; simp only [wLoud, if_neg e] at h₀; omega
      erw [runI_query _ _ _ hc, PMF.pure_bind]
      · simp only [stepAt, opAt, PMF.pure_map, PMF.pure_bind]
        have e : q.σ (pullS T (visible O cs (tape T Z))) = q.σ (outAt O Z) :=
          Equiv.ext fun w => q.reads _ _ w fun c hc => by
            rcases c with c | p
            · rfl
            · simp only [pullS, visible, joinH, Function.comp]
              erw [if_pos (hq w p hc), tape_get]
              exact partialInv_left encD_injective _
        erw [e]
        exact ih _ (by simpa using hk ()) _
      · intro p hp
        obtain ⟨c, -, e⟩ := Finset.mem_image.1 hp
        rcases c with c | p <;> cases e
        rw [tape_get]; simp
    · simp [wLoud] at h₀

variable (T b) in
/-- The point is given, and `f` becomes `f'`. -/
def Grant (p : Triple) (f f' : Fn) : Prop :=
  T.sch.limitedO (M' := rom Bytes (RB Bytes Block)) b p f = (some ·, f') <$> Scheme.readFn p

theorem grant_corrupt {p : Triple} (h : p.1 ∈ b.corrupt) : Grant T b p f f := if_pos (.inl h)

theorem grant_paid {p : Triple} (h : paid f (p.1, p.2.1) < b.cnt p.1 p.2.1 * P.nMain) :
    ∃ f', Grant T b p f f' ∧ ∀ g, paid f' g ≤ paid f g + if g = (p.1, p.2.1) then 1 else 0 := by
  by_cases e : p.1 ∈ b.corrupt ∨ p ∈ f.used
  · exact ⟨f, if_pos e, fun _ => Nat.le_add_right ..⟩
  · refine ⟨{ f with used := p :: f.used }, (if_neg e).trans (if_pos h), fun g => ?_⟩
    simp only [paid, List.countP_cons, decide_eq_true_eq, eq_comm (a := g)]; exact le_rfl

variable (O Z b cs) in
/-- On `O`, the program reads outputs only where they are given, and ends in `Φ`. -/
def FineM : SimM T u E M α → Fn → (α → Fn → Prop) → Prop
  | .pure a, f, Φ => Φ a f
  | .sample _ k, f, Φ => ∀ x, FineM (k x) f Φ
  | .query (.inl (.query m)) k, f, Φ =>
      (∀ j w p, m.p j w = some (.inr p) → p.1.1 ∈ cs) ∧ FineM (k ()) f Φ
  | .query (.inl (.act _)) k, f, Φ => ∀ r, FineM (k r) f Φ
  | .query (.inl (.ap _)) k, f, Φ => ∀ r, FineM (k r) f Φ
  | .query (.inl (.peek _)) k, f, Φ => ∀ r, FineM (k r) f Φ
  | .query (.inl (.meas _)) k, f, Φ => ∀ r, FineM (k r) f Φ
  | .query (.inr (.inl s)) k, f, Φ => FineM (k (O s)) f Φ
  | .query (.inr (.inr p)) k, f, Φ => ∃ f', Grant T b (enc T p) f f' ∧ FineM (k (some (Z p))) f' Φ

theorem FineM.bind {c : SimM T u E M α} {k : α → SimM T u E M β} {Φ}
    (h : FineM O Z b cs c f fun a f' => FineM O Z b cs (k a) f' Φ) :
    FineM O Z b cs (c >>= k) f Φ := by
  induction c generalizing f with
  | pure a => exact h
  | sample p k ih => exact fun x => ih x (h x)
  | query x k ih =>
    rcases x with (_ | _ | _ | _ | _) | _ | _
    exacts [fun r => ih r (h r), ⟨h.1, ih _ h.2⟩, fun r => ih r (h r), fun r => ih r (h r),
      fun r => ih r (h r), ih _ h, h.imp fun _ h => ⟨h.1, ih _ h.2⟩]

theorem FineM.mono {c : SimM T u E M α} {Φ Φ' : α → Fn → Prop}
    (h : FineM O Z b cs c f Φ) (hΦ : ∀ a f, Φ a f → Φ' a f) : FineM O Z b cs c f Φ' := by
  induction c generalizing f with
  | pure a => exact hΦ _ _ h
  | sample p k ih => exact fun x => ih x (h x)
  | query x k ih =>
    rcases x with (_ | _ | _ | _ | _) | _ | _
    exacts [fun r => ih r (h r), ⟨h.1, ih _ h.2⟩, fun r => ih r (h r), fun r => ih r (h r),
      fun r => ih r (h r), ih _ h, h.imp fun _ h => ⟨h.1, ih _ h.2⟩]

theorem FineM.map {c : SimM T u E M α} {g : α → β} {Φ}
    (h : FineM O Z b cs c f fun a => Φ (g a)) : FineM O Z b cs (g <$> c) f Φ := FineM.bind h

theorem quiet_op (o : MOp (E.Tab ⊕ Option (Tr C N u)) (InR E u) (OutR N u) (M.on (inD T u E M))
      (outD T u M) 67) (h : ∀ m, o = .query m → ∀ j w p, m.p j w = some (.inr p) → p.1.1 ∈ cs) (L) :
    Cost (wLoud (κ := κ) (n := n) cs) (CProg.runS (M := regH T u E M) κ n (compileM (RY := OutR N u) (.inl o) L)) 0 := by
  have pf : ∀ {γ} [Fintype γ] K hK, Cost (wLoud (κ := κ) (n := n) cs)
      (perform (M := regO T E κ n) (RY := OutR N u) (γ := γ) K hK) 0 := fun _ _ => .query _ _ 0 fun _ => .pure ..
  have cp : ∀ o : COp (E.Tab ⊕ Option (Tr C N u)) (InR E u) (OutR N u) (regH T u E M) (outD T u M),
      (∀ L m, o = .oracle L m → ∀ w p, m.rgt w = some (.inr p) → p.1.1 ∈ cs) →
      Cost (wLoud (κ := κ) (n := n) cs) (CProg.runS (M := regH T u E M) κ n
        (cop (RY := OutR N u) o)) 0 := fun o ho => by
    rw [show (cop (RY := OutR N u) o).runS (M := regH T u E M) κ n =
      o.runS (M := regH T u E M) κ n from Comp.subst_ask ..]
    cases o
    case oracle L m => exact (Cost.ask _).mono (by
      simp only [wLoud]; rw [if_pos]; exact fun w => ho L m rfl w.1)
    case meas => exact (pf _ _).map _
    all_goals exact pf _ _
  have ap : ∀ x L, Cost (wLoud (κ := κ) (n := n) cs) (CProg.runS (M := regH T u E M) κ n
      (AP.compile (β := E.Tab ⊕ Option (Tr C N u)) (RY := OutR N u) x L)) 0 := fun x L => by
    cases x with
    | prog => exact .pure ..
    | ask q =>
      cases e : L.get q <;> simp only [AP.compile, e, CProg.runS_map]
      · refine Cost.map ?_ _
        split_ifs
        · exact cp _ (by rintro _ _ ⟨⟩)
        · exact .sample _ _ _ fun _ => .pure ..
      · exact .pure ..
  rcases o with I | m | x | q | g <;> simp only [compileM, CProg.runS_map, CProg.runS_bind]
  · erw [CProg.runS_map]; exact (cp _ (by rintro _ _ ⟨⟩)).map _
  · have ld : ∀ l, Cost (wLoud (κ := κ) (n := n) cs) (CProg.runS (M := regH T u E M) κ n
        (m.loads (β := E.Tab ⊕ Option (Tr C N u)) (RY := OutR N u) L l)) 0 := fun l => by
      induction l with
      | nil => exact .pure ..
      | cons j l ih =>
        rw [Multi.loads, CProg.runS_bind]
        exact (cp _ (by rintro _ _ ⟨⟩ w; exact h m rfl j w.1)).bind (m := 0) fun _ => ih
    refine (ld _).bind (m := 0) fun _ => Cost.bind (n := 0) (m := 0) ?_ fun _ => (ld _).map _
    rw [Mixed.compile, if_pos (show ∀ w, (Mixed.ofQuery m.fed).rgt w = none from fun _ => rfl)]
    simp only [CProg.runS_bind]
    exact (cp _ (by rintro _ _ ⟨⟩)).bind (m := 0) fun _ => (cp _ (by rintro _ _ ⟨⟩)).bind (m := 0) fun _ => cp _ (by rintro _ _ ⟨⟩)
  · exact ap _ _
  · exact (ap _ _).map _
  · exact (cp _ (by rintro _ _ ⟨⟩)).map _

theorem onList_bind (c : SimM T u E M α) (k : α → SimM T u E M β) (L) :
    MProg.onList κ n (c >>= k) L = MProg.onList κ n c L >>= fun o =>
      o.elim (pure none) fun a => MProg.onList κ n (k a.1) a.2 := by
  unfold MProg.onList
  erw [Comp.simE_bind, CProg.runS_bind]
  exact congrArg _ (funext fun o => by cases o <;> rfl)

theorem onList_query (x) (k : _ → SimM T u E M α) (L) :
    MProg.onList κ n (.query x k) L = CProg.runS (M := regH T u E M) κ n (compileM x L) >>= fun o =>
      o.elim (pure none) fun a => MProg.onList κ n (k a.1) a.2 := by
  unfold MProg.onList
  erw [Comp.simE, CProg.runS_bind]
  exact congrArg _ (funext fun o => by cases o <;> rfl)

theorem runP_bind (c : OnL T E κ n α) (k : α → OnL T E κ n β) (ψ) :
    runP O Z (c >>= k) ψ = (runP O Z c ψ).bind fun o => runP O Z (k o.1) o.2.1 := run_bind ..
theorem runP_map (c : OnL T E κ n α) (g : α → β) (ψ) :
    runP O Z (g <$> c) ψ = (runP O Z c ψ).map fun o => (g o.1, o.2) := run_map ..
theorem runW_bind (c : SimL T E κ n α) (k : α → SimL T E κ n β) (ψ) :
    runW O Z b cs (c >>= k) ψ f = (runW O Z b cs c ψ f).bind fun o =>
      runI T.sch (regL T E κ n) O b cs (k o.1.1.1) o.1.1.2 o.1.2 o.2 := runI_bind ..
theorem runW_map (c : SimL T E κ n α) (g : α → β) (ψ) : runW O Z b cs (g <$> c) ψ f =
    (runW O Z b cs c ψ f).map fun o => (((g o.1.1.1, o.1.1.2), o.1.2), o.2) := runI_map ..

theorem runP_call (y L) (k : _ → SimM T u E M α) (ψ : KetL T E κ n) :
    runP O Z (MProg.onList κ n (.query (.inr y) k) L) ψ =
      runP O Z (MProg.onList κ n (k (outAt O Z y)) L) ψ := by
  rw [onList_query, runP_bind]
  exact (congrArg (PMF.bind · _) (show _ = PMF.pure (some (outAt O Z y, L), ψ, ()) by
    simp [runP, compileM, CProg.runS, stepAt, PMF.pure_map])).trans (PMF.pure_bind ..)

theorem FineM.lift (hc : ∀ i ∈ cs, i ∈ b.corrupt) {c : SimM T u E M α} {Φ}
    (h : FineM O Z b cs c f Φ) (L ψ) :
    Lift (fun o o' => ∀ a, o.1 = some a → o'.1.1 = (o.1, o.2.1) ∧ o'.2 = tape T Z ∧ Φ a.1 o'.1.2) 0
      (runP O Z (MProg.onList κ n c L) ψ)
      (runW O Z b cs ((MProg.onList κ n c L).subst (routeS T E κ n)) ψ f) := by
  induction c generalizing f L ψ with
  | pure a => exact .pure (by rintro _ ⟨⟩; exact ⟨rfl, rfl, h⟩)
  | sample p k ih =>
    refine Lift.mono (ε := 0) ?_ (fun _ _ h => h) le_rfl
    erw [runW_bind (c := coin p), runW, runI_coin, PMF.bind_map]
    exact .bind_same _ fun x _ => ih x (h x) L ψ
  | query x k ih =>
    rcases x with o | y
    · have hk : (∀ m, o = .query m → ∀ j w p, m.p j w = some (.inr p) → p.1.1 ∈ cs) ∧
          ∀ r, FineM O Z b cs (k r) f Φ := by
        cases o
        case query => exact ⟨by rintro _ ⟨⟩; exact h.1, fun _ => h.2⟩
        all_goals exact ⟨nofun, h⟩
      rw [onList_query, runP_bind]
      erw [subst_bind, runW_bind, runW_quiet hc (quiet_op o hk.1 L), PMF.bind_map]
      refine .bind_same _ ?_
      rintro ⟨_ | a, φ, _⟩ -
      · exact .pure nofun
      · exact ih _ (hk.2 _) _ _
    · rw [runP_call, onList_query]
      erw [subst_bind, runW_bind]
      rcases y with s | p
      · refine (congrArg (Lift _ 0 _) ((congrArg (PMF.bind · _) (show _ = PMF.pure
          (((some (O s, L), ψ), f), tape T Z) from ?_)).trans (PMF.pure_bind ..))).mpr (ih _ h _ _)
        simp only [compileM, CProg.runS, subst_map, subst_ask, runW_map]
        erw [runW, runI_hash, PMF.pure_map]
      · obtain ⟨f', hf, h⟩ := h
        refine (congrArg (Lift _ 0 _) ((congrArg (PMF.bind · _) (show _ = PMF.pure
          (((some (some (Z p), L), ψ), f'), tape T Z) from ?_)).trans (PMF.pure_bind ..))).mpr (ih _ h _ _)
        simp only [compileM, CProg.runS, subst_map, subst_ask, runW_map, routeS]
        erw [runW, runI_fn _ _ _ _ (tape_get T Z p) hf, PMF.pure_map, PMF.pure_map]
        simp only [Option.bind_some]
        erw [partialInv_left encD_injective]
        rfl

end Sylvanite.Final.QPrf.TS
