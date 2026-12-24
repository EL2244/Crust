import Sylvanite.Spec.Lemmas.Math.Quantum.ChainFix
import Sylvanite.Spec.Math.Quantum.ExtPhys
import Sylvanite.Spec.Math.Nizk.Adapter
import Sylvanite.Spec.Lemmas.Math.Quantum.PhysAlgMore
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Alg
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.PhysAlg
/-! The online extractor as a quantum program, and the bound on online extraction. -/
open ENNReal Kronecker
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Quantum
open Sylvanite.Comp hiding pure

section Alg
variable {Q Q₂ Y β τ α : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q₂]
  [∀ q, Nonempty (R₂ q)] {M : Reg Q} {D₂ : Finset Q₂}

/-- A game on the compressed oracle as a quantum program; `none` is an abort. -/
noncomputable def algX (c : GameX R M β α) (L : Log Q R) :
    Prog R₂ (M.withDb R D₂) Y RY (Option (α × Log Q R)) := (alg (liftL c) L).run

theorem wp_algX (hash : ∀ q, Comp Y RY (R₂ q)) (g : ∀ y, τ → PMF (RY y × τ)) (c : GameX R M β α)
    (L t) (f : α × Log Q R → τ → Vec (Bas R M) → ℝ≥0∞) (ψ) :
    wp ((algX (D₂ := D₂) c L).sim (kstep hash g) t) (fun o φ => o.1.elim 0 fun a => f a o.2 φ) ψ =
      wp (c.sim coX L) (fun a => f a t) ψ := by
  rw [algX, wp_run]
  refine (wp_simE compile (kop hash g) (coBy g) (wp_compile hash g) _ L t
    (fun o => f (o.1, o.2.1) o.2.2) ψ).trans ?_
  induction c generalizing L ψ with
  | pure a => rfl
  | sample p k ih => exact ex_congr _ fun b _ => ih b L ψ
  | query x k ih =>
    simp only [liftL] at ih
    simp only [liftL, subst_query, wp_sim_bind, sim_ask, coBy, wp_map, ih, wp_sim_query]

theorem algX_query (x : CX R M β) (k : CR x → GameX R M β α) (L) :
    algX (R₂ := R₂) (D₂ := D₂) (RY := RY) (.query x k) L =
      (compile (.inl x) L).run >>= fun o => o.elim (pure none) fun o => algX (k o.1) o.2 := by
  refine (subst_bind _ _ _).trans (congrArg _ (funext fun o => ?_))
  cases o <;> rfl

end Alg

variable {St Ctx Tab Wit Mask Coins Msg Part Leaf X D Lk Q₂ Y α σ : Type} {R₂ : Q₂ → Type}
  {RY : Y → Type} [Fintype X] [Nonempty X] [Fintype D] [Inhabited D] [DecidableEq D]
  [Fintype Lk] [DecidableEq Lk] [Inhabited Lk] [DecidableEq (QL St Msg Leaf D Lk)]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  {M : Reg (Q St Msg Leaf D ⊕ Q₂)}

variable (Lk) in
/-- Step 1 also makes the query to the second oracle. -/
def mixed₁ (q : Query (SumR (Ans St Msg Leaf D X) R₂) M) :
    Mixed (AL St Msg Leaf D X Lk) (linkReg Lk M.left) R₂ M.D.toRight where
  q H := step₁ (q.left H)
  rgt b := (Mixed.ofSum q).rgt b.1
  same _ _ := rfl
  dom b := (Mixed.ofSum q).dom b.1
  reads G H H' b h := by
    refine Prod.ext ?_ rfl
    show (q.left H).onB _ _ b.1 = (q.left H').onB _ _ b.1
    simp only [Query.onB_apply]
    rw [show (q.left H).σ (under G default) b.1 = (q.left H').σ (under G default) b.1 from
      (Mixed.ofSum q).reads _ _ _ _ h]
    rfl
  keeps G H b := by
    show (q.at' ((q.left H).onB _ _ b.1)).bind _ = _
    rw [Query.onB_apply]
    split_ifs
    · exact (Mixed.ofSum q).keeps _ _ _
    · rfl

theorem step₂_left (q : Query (SumR (Ans St Msg Leaf D X) R₂) M) (H H') :
    step₂ (Lk := Lk) (q.left H) = step₂ (q.left H') := by
  have : ∀ G, (q.left H).onB isHash G = (q.left H').onB isHash G := fun G => Equiv.ext fun w => by
    simp only [Query.onB_apply]
    change (if isHash ((q.left H).at' w) then _ else _) = if isHash ((q.left H).at' w) then _ else _
    split_ifs with h
    · refine q.reads _ _ w fun c e => ?_
      rcases c with c | c
      · rfl
      · simp [Query.left, e, isHash] at h
    · rfl
  simp only [step₂, this]
  rfl

theorem step₃_left (q : Query (SumR (Ans St Msg Leaf D X) R₂) M) (H H') :
    step₃ (Lk := Lk) (q.left H) = step₃ (q.left H') := by
  unfold step₃ toggle
  rfl

section One
variable {P : Iop St Tab Coins Msg Part Leaf X} {Rel : St → Tab → Prop} {ε : ℕ → ℝ≥0∞} {a : ℕ}
  (r : Rbr P Rel ε a) (K : Rules St Tab Leaf D) (wit : St → Tab → Wit)

/-- The extractor's table of classical reads, and whether all went well so far. -/
abbrev XState (St Msg Leaf D X Lk : Type) := NLog St (Lk × Msg) Leaf D (X × Lk) × Bool

abbrev XQry (M : Reg (Q St Msg Leaf D ⊕ Q₂)) (R₂ : Q₂ → Type) (Part X Y : Type) :=
  Op (SumR (Ans St Msg Leaf D X) R₂) M ⊕ ((Q St Msg Leaf D ⊕ Q₂) ⊕ ((St × Proof Msg Part D) ⊕ Y))
abbrev XAns (RY : Y → Type) (β : Type) : XQry M R₂ Part X Y → Type :=
  SumR OpR (SumR (SumR (Ans St Msg Leaf D X) R₂) (SumR (fun _ => β) RY))

variable (X Lk M) in
/-- The link and the database. -/
def XZ : Type := Option Lk × Db (AL St Msg Leaf D X Lk) (linkReg Lk M.left)
noncomputable instance : DecidableEq (XZ X Lk M) := Classical.decEq _
noncomputable instance : Fintype (XZ X Lk M) := inferInstanceAs (Fintype (_ × _))

variable (X Lk M) in
def xreg : ((linkReg Lk M.left).withDb (AL St Msg Leaf D X Lk) M.D.toRight).W ≃ M.W × XZ X Lk M :=
  Equiv.prodAssoc _ _ _

theorem onLeft_xreg (A : Matrix M.W M.W ℂ) : onLeft (xreg X Lk M) A =
    onDb (M := linkReg Lk M.left) (AL St Msg Leaf D X Lk)
      (A ⊗ₖ (1 : Matrix (Option Lk) (Option Lk) ℂ)) := by
  ext ⟨⟨w, l⟩, d⟩ ⟨⟨w', l'⟩, d'⟩
  have e : (xreg X Lk M ((w, l), d)).2 = (xreg X Lk M ((w', l'), d')).2 ↔ l = l' ∧ d = d' :=
    Prod.mk_inj
  classical
  refine (if_congr e rfl rfl).trans ?_
  by_cases h : l = l' <;> by_cases h' : d = d' <;> simp [onDb, h, h']
  rfl

/-- One call. The proof system's oracle is the linked oracle, compressed. -/
noncomputable def xstep : ∀ x : XQry M R₂ Part X Y, XState St Msg Leaf D X Lk →
    Prog R₂ ((linkReg Lk M.left).withDb (AL St Msg Leaf D X Lk) M.D.toRight) (Q₂ ⊕ Y) (SumR R₂ RY)
      (XAns RY (Option Wit) x × XState St Msg Leaf D X Lk)
  | .inl (.act I), t => (·, t) <$> ask (Q := _ ⊕ (Q₂ ⊕ Y)) (R := SumR OpR (SumR R₂ RY))
      (.inl (.act (@Instr.onLeft _ _ _ _ _ _ _ _ (Reg.dec _) (xreg X Lk M) I)))
  | .inl (.query q), t => (·, t) <$> CProg.run (β := Tab) (do
      (mixed₁ Lk q).compile t.1
      (Mixed.ofQuery (step₂ (q.left fun _ => Classical.arbitrary _))).compile t.1
      (Mixed.ofQuery (step₃ (q.left fun _ => Classical.arbitrary _))).compile t.1)
  | .inr (.inl (.inl q)), t =>
      (fun o => o.elim (Classical.arbitrary _, t.1, false) fun o => (o.1, o.2, t.2)) <$>
        algX (readsX (β := Tab) (linkQ q)) t.1
  | .inr (.inl (.inr q)), t => (·, t) <$>
      ask (Q := _ ⊕ (Q₂ ⊕ Y)) (R := SumR OpR (SumR R₂ RY)) (.inr (.inl q))
  | .inr (.inr (.inl v)), t =>
      (fun o => o.elim (none, t.1, false) fun o =>
        (o.1.2.map (wit v.1), o.2, t.2 && o.1.1 == o.1.2.isSome)) <$> algX (verX r K v) t.1
  | .inr (.inr (.inr y)), t => (·, t) <$>
      ask (Q := _ ⊕ (Q₂ ⊕ Y)) (R := SumR OpR (SumR R₂ RY)) (.inr (.inr y))

/-- Keeps the verdict of an extracting verification. -/
def toVerdict : ∀ x : XQry M R₂ Part X Y, XAns RY (Option Wit) x → XAns RY Bool x
  | .inl _, a => a
  | .inr (.inl _), a => a
  | .inr (.inr (.inl _)), a => a.isSome
  | .inr (.inr (.inr _)), a => a

variable [DecidableEq (Q St Msg Leaf D)] {H : ∀ q, R₂ q} {k : ∀ y, σ → Comp Q₂ R₂ (RY y × σ)}
  {hash : ∀ q, Comp (Q₂ ⊕ Y) (SumR R₂ RY) (R₂ q)} {g : ∀ y, σ → PMF (SumR R₂ RY y × σ)}

theorem guard_le_xstep (hh : ∀ q s, (hash q).run g s = PMF.pure (H q, s))
    (h₁ : ∀ q s, g (.inl q) s = PMF.pure (H q, s)) (h₂ : ∀ y s, g (.inr y) s = (k y s).eval H)
    (x : XQry M R₂ Part X Y) (s L ψ)
    {G : XAns RY Bool x × σ → _ → Vec (Bas _ (linkReg Lk M.left)) → ℝ≥0∞}
    {F : XAns RY Bool x × XState St Msg Leaf D X Lk → σ → _ → ℝ≥0∞}
    (h : ∀ a s L φ, G (a, s) L φ ≤ F (a, L, true) s φ) :
    wp ((guard (fun e => extOf r K e.1 e.2) (fun e w => K.test e.1.1 w)
      (marked Tab Lk P (fixC H k x s))).sim coX L) (fun o φ => o.1.elim 0 fun a => G a o.2 φ) ψ ≤
    wp ((xstep (Lk := Lk) r K wit x (L, true)).sim (kstep hash g) s)
      (fun o φ => F (toVerdict x o.1.1, o.1.2) o.2 φ) ψ := by
  rcases x with (I | q) | (q | q) | v | y
  · refine Finset.sum_le_sum fun j _ => (h ..).trans_eq (congrArg (F _ _) ?_)
    exact (onDb_mulVec ψ).symm.trans (congrArg (Matrix.mulVec · ψ) (onLeft_xreg _).symm)
  · rw [show marked Tab Lk P (fixC H k (.inl (.query q)) s) = toE ((·, s) <$> do
      callX (.inl (.inl (.query (step₁ (q.left H)))))
      callX (.inl (.inl (.query (step₂ (q.left H)))))
      callX (.inl (.inl (.query (step₃ (q.left H)))))) from rfl, guard_toE]
    have e₁ : ∀ (f : Unit × σ → _) φ, wp ((mixed₁ Lk q).co hash g L s) f φ =
        f ((), s) (cquery L (step₁ (q.left H)) φ) := fun f φ => by
      have key : ∀ H', (∀ w c, (mixed₁ Lk q).rgt w = some c → H' c = H c) →
          (mixed₁ Lk q).q H' = step₁ (q.left H) := fun H' e => by
        have : ((mixed₁ Lk q).q H').σ = ((mixed₁ Lk q).q H).σ := funext fun G => Equiv.ext fun w =>
          (mixed₁ Lk q).reads G _ _ w (e w)
        show step₁ (q.left H') = _
        unfold step₁
        congr 1
      unfold Mixed.co
      split
      · rename_i e
        rw [wp_map, wp_apply, Mixed.any, key _ fun w c e' => by simp [e] at e']
      · obtain ⟨H', e, hH⟩ := run_readAll (hh · s) M.D.toRight.toList
        rw [e, wp_sample, ex_pure, wp_map, wp_apply, key H' fun w c e' =>
          hH c (Finset.mem_toList.2 ((mixed₁ Lk q).dom w c e'))]
    have e₂ : ∀ q' (f : Unit × σ → _) φ, wp ((Mixed.ofQuery (D₂ := M.D.toRight) q').co hash g L s)
        f φ = f ((), s) (cquery (M := linkReg Lk M.left) L q' φ) := fun q' f φ => by
      rw [Mixed.co, if_pos (show ∀ w, (Mixed.ofQuery q').rgt w = none from fun _ => rfl), wp_map,
        wp_apply]; rfl
    refine le_trans ?_ ((wp_sim_map ..).trans (wp_run hash g _ _ _ _)).ge
    simp only [wp_sim_map, wp_sim_bind, wp_mixed, e₁, e₂, callX, sim_ask, coX, co,
      wp_map, wp_apply]
    refine (h () s L _).trans (le_of_eq ?_)
    rw [step₂_left q H fun _ => Classical.arbitrary _, step₃_left q H fun _ => Classical.arbitrary _]
  · rw [show marked Tab Lk P (fixC H k (.inr (.inl (.inl q))) s) =
      toE ((·, s) <$> readsX (linkQ q)) by
        simp only [marked, fixC, subst_map, subst_ask, viaLinks, liftR, liftL, subst_subst, toE,
          readsX]
        rfl, guard_toE]
    simp only [xstep, wp_sim_map]
    refine le_trans (wp_mono _ (fun o φ => h ..) _) ?_
    rw [← wp_algX (D₂ := M.D.toRight) hash g _ L s fun a s φ => F (a.1, a.2, true) s φ]
    refine wp_mono _ (fun o φ => ?_) _
    rcases o with ⟨_ | a, t⟩
    · exact zero_le
    · exact le_rfl
  · simp only [xstep, wp_sim_map, sim_ask, kstep, wp_coin, h₁, ex_pure]
    exact h ..
  · rw [show marked Tab Lk P (fixC H k (.inr (.inr (.inl v))) s) = (·, s) <$> toG Tab P (.inr (.inr v))
      by simp only [marked, fixC, subst_map, subst_ask, viaLinks]]
    simp only [xstep, wp_sim_map]
    refine le_trans ?_ (le_trans (wp_algX (D₂ := M.D.toRight) hash g (verX r K v) L s
      (fun a s φ => F ((a.1.2.map (wit v.1)).isSome, a.2, a.1.1 == a.1.2.isSome) s φ) ψ).ge
      (wp_mono _ (fun o φ => ?_) _))
    · simp only [toG, verX, map_def, bind_assoc', guard_bind, guard_toE, wp_sim_bind]
      refine wp_mono _ ?_ _
      rintro ⟨⟨b, lg⟩, L'⟩ φ
      cases b
      · exact h ..
      · refine (wp_sim_query ..).trans_le (le_trans (wp_mono _ (fun o φ => ?_) _) (wp_sim_query ..).ge)
        by_cases ht : K.test v.1 o.1
        · simp only [ht, if_true]
          refine (h true s o.2 φ).trans (le_of_eq ?_)
          simp [Comp.bind, ht]
        · simp only [ht]; exact zero_le
    · rcases o with ⟨_ | a, t⟩
      · exact zero_le
      · simp [toVerdict]
  · rw [show marked Tab Lk P (fixC H k (.inr (.inr (.inr y))) s) = toE (coin ((k y s).eval H))
      from rfl, guard_toE]
    simp only [xstep, wp_sim_map, sim_ask, kstep, wp_coin, h₂, sim_coin, wp_map]
    exact ex_mono _ fun o _ => h ..

theorem guard_le_run (hh : ∀ q s, (hash q).run g s = PMF.pure (H q, s))
    (h₁ : ∀ q s, g (.inl q) s = PMF.pure (H q, s)) (h₂ : ∀ y s, g (.inr y) s = (k y s).eval H)
    (A : Comp (XQry M R₂ Part X Y) (XAns RY Bool) α) (v : α × σ → ℝ≥0∞) (s L ψ) :
    wp ((guard (fun e => extOf r K e.1 e.2) (fun e w => K.test e.1.1 w)
      (marked Tab Lk P (A.sim (fixC H k) s))).sim coX L) (Quantum.out fun o => o.1.elim 0 v) ψ ≤
    wp ((A.sim (fun x t => (fun o => (toVerdict x o.1, o.2)) <$> xstep (Lk := Lk) r K wit x t)
      (L, true)).sim (kstep hash g) s)
      (Quantum.out fun o => if o.1.2.2 then v (o.1.1, o.2) else 0) ψ := by
  induction A generalizing s L ψ with
  | pure a => exact le_rfl
  | sample p c ih => exact ex_mono _ fun b _ => ih b s L ψ
  | query x c ih =>
    have e : marked Tab Lk P ((Comp.query x c).sim (fixC H k) s) = marked Tab Lk P (fixC H k x s) >>=
        fun o => marked Tab Lk P ((c o.1).sim (fixC H k) o.2) := by simp [marked]
    rw [e, guard_bind, wp_sim_bind, sim_query, wp_sim_bind, wp_sim_map]
    refine le_trans (wp_mono _ (fun o φ => ?_) _) (guard_le_xstep r K wit hh h₁ h₂ x s L ψ
      (G := fun a L φ => wp ((guard (fun e => extOf r K e.1 e.2) (fun e w => K.test e.1.1 w)
        (marked Tab Lk P ((c a.1).sim (fixC H k) a.2))).sim coX L)
        (Quantum.out fun o => o.1.elim 0 v) φ)
      (F := fun a s φ => wp (((c a.1).sim (fun x t => (fun o => (toVerdict x o.1, o.2)) <$>
        xstep (Lk := Lk) r K wit x t) a.2).sim (kstep hash g) s)
        (Quantum.out fun o => if o.1.2.2 then v (o.1.1, o.2) else 0) φ)
      fun a s L φ => ih a s L φ)
    rcases o with ⟨_ | a, t⟩
    · simp [Quantum.out]
    · exact le_rfl

/-- Online extraction beside a second oracle and a challenger that uses only that one. -/
theorem online_two [∀ q, Nonempty (SumR (Ans St Msg Leaf D X) R₂ q)] {l g : ℕ} {εm}
    (hp : PosOk P.grind P.pos P.logN l g) (hε : ∀ i < P.n, ε i ≤ εm)
    (hq : epsQuery (2 ^ P.logN) l a g ≤ εm) (hK : ∀ st w, Rel st w → K.test st w)
    (A : Comp (XQry M R₂ Part X Y) (XAns RY Bool) α) {T n : ℕ}
    (hT : A.Cost (weight 1 fun | .inl (.inl _) => 1 | _ => 0) T)
    (hn : A.Cost (weight 0 fun | .inr (.inl _) => 1 | _ => 0) n) {N : ℕ}
    (hN : A.Cost (weight 4 fun | .inl (.inl q) => hot q | .inr (.inl _) => 2 * P.n + 1 | _ => 0) N)
    (k : ∀ y, σ → Comp Q₂ R₂ (RY y × σ)) (k₂ : ∀ y, σ → Comp Q₂ R₂ (SumR R₂ RY y × σ))
    (h₁ : ∀ q s, k₂ (.inl q) s = (·, s) <$> ask q) (h₂ : ∀ y s, k₂ (.inr y) s = k y s)
    (s : σ) (L : Log Q₂ R₂) {v : α × σ → ℝ≥0∞} (hv : ∀ a, v a ≤ 1) :
    rt (Ex (((den (fun q => ask (R := SumR _ (SumR (fun _ => Bool) RY)) (.inl q)) A).sim
      (serveTwo (ver P) k) s).run (prodH (ro (unif _)) (ro (unif R₂))) ([], L)) fun o => v o.1) ≤
    rt (Ex (((den (fun q => ask (R := SumR R₂ RY) (.inl q)) (A.sim (fun x t =>
      (fun o => (toVerdict x o.1, o.2)) <$> xstep (Lk := Lk) r K wit x t) ([], true))).sim k₂ s).run
      (ro (unif R₂)) L) (fun o => if o.1.1.2.2 then v (o.1.1.1, o.1.2) else 0) +
      dlAt D Lk εm (2 * P.n + 1) (2 * P.n + l * (P.logN + 1) + 3) N T n ^ 2) +
    cmOf D (2 * P.n + l * (P.logN + 1) + 3) T n := by
  have m₂ := mean_out ((den (fun q => ask (R := SumR R₂ RY) (.inl q)) (A.sim (fun x t =>
      (fun o => (toVerdict x o.1, o.2)) <$> xstep (Lk := Lk) r K wit x t) ([], true))).sim k₂ s)
    (g := fun o => if o.1.2.2 then v (o.1.1, o.2) else 0) (fun o => by split_ifs <;> simp [hv]) L
  rw [Sylvanite.out, ex_map] at m₂
  have m₃ : ∀ c, Mean (R := R₂) (fun _ => c) c := fun c => by
    simp only [Mean, ex_const]; exact tendsto_const_nhds
  refine (mean_right _ hv L).rt_le (m₂.add (m₃ _)) fun H => ?_
  generalize L.overlay H = H
  rw [out_fixC]
  refine (online_link' (Lk := Lk) (r := r) hp hε hq hK (T := T) (n := n)
    (Cost.sim (fun x s => ?_) hT s) (Cost.sim (fun x s => ?_) hn s)
    (Cost.sim (fun x s => ?_) hN s) hv).trans ?_
  · rcases x with (I | q) | (q | q) | v | y <;>
      first | exact (Cost.ask _).map _ | exact .pure _ _ | exact .coin _ _
  · rcases x with (I | q) | (q | q) | v | y <;>
      first | exact (Cost.ask _).map _ | exact .pure _ _ | exact .coin _ _
  · rcases x with (I | q) | (q | q) | v | y <;>
      first | exact (Cost.ask _).map _ | exact .pure _ _ | exact .coin _ _
  gcongr
  refine rt_mono (add_le_add_left ?_ _)
  rw [eval_sim, ex_den]
  exact guard_le_run r K wit (fun q s => by simp [h₁, PMF.pure_map])
    (fun q s => by simp [h₁, PMF.pure_map]) (fun y s => by rw [h₂]) A v s [] _

omit [DecidableEq (Q St Msg Leaf D)] in
theorem commutes_algX {A} {c : GameX (AL St Msg Leaf D X Lk) (linkReg Lk M.left) Tab α}
    (h : c.Cost (fun | .inl (.inl _) => 1 | _ => 0) 0) (L) :
    (algX (R₂ := R₂) (D₂ := M.D.toRight) (RY := RY) c L).Commutes (onDb _ A) := by
  induction c generalizing L with
  | pure a => exact .pure _
  | sample p k ih => exact .sample _ _ fun b => ih b (h.of_sample b) L
  | query x k ih =>
    rw [algX_query]
    refine Prog.Commutes.bind ?_ fun o => ?_
    · rcases x with (o | x) | e
      · simpa using h.of_query.1
      · exact AP.compile_commutes x L
      · rw [compile, CProg.run_map, CProg.run_cop]; exact (COp.meas_commutes e L).map _
    · cases o
      · exact .pure _
      · exact ih _ ((h.of_query.2 _).mono (Nat.sub_le _ _)) _

omit [DecidableEq (Q St Msg Leaf D)] in
theorem commutes_call (x t A) : (xstep (M := M) (R₂ := R₂) (Lk := Lk) (RY := RY) r K wit
    (.inr x) t).Commutes (onLeft (xreg X Lk M) A) := by
  rw [onLeft_xreg]
  have rd : ∀ {γ} (p : Comp _ (AL St Msg Leaf D X Lk) γ),
      (readsX (M := linkReg Lk M.left) (β := Tab) p).Cost (fun | .inl (.inl _) => 1 | _ => 0) 0 :=
    fun p => Cost.subst (fun _ => Cost.ask _) (Cost.zero p)
  rcases x with (q | q) | v | y
  · exact (commutes_algX (rd _) _).map _
  · exact (Prog.Commutes.askCall _).map _
  · refine (commutes_algX (Cost.bind (m := 0) (rd _) fun o => ?_) _).map _
    split
    · exact (Cost.ask _).map _
    · exact .pure _ _
  · exact (Prog.Commutes.askCall _).map _

omit [DecidableEq (Q St Msg Leaf D)] in
theorem commutes_query (q : Query (SumR (Ans St Msg Leaf D X) R₂) M) (t) {A}
    (h : (Op.query q).Commutes A) : (xstep (Lk := Lk) (RY := RY) r K wit
    (.inl (.query q)) t).Commutes (onLeft (xreg X Lk M) A) := by
  rw [onLeft_xreg]
  have ne : ∀ v w : M.W × Option Lk, (A ⊗ₖ (1 : Matrix (Option Lk) (Option Lk) ℂ)) v w ≠ 0 →
      q.at' v.1 = q.at' w.1 ∧ v.2 = w.2 := fun v w e => by
    have := mul_ne_zero_iff.1 e
    exact ⟨h.2 _ _ this.1, by by_contra e'; exact this.2 (Matrix.one_apply_ne e')⟩
  -- A permutation preserves the matrix if it does so on pairs with the same input and link.
  have pres : ∀ (e : Equiv.Perm (M.W × Option Lk)), (∀ b, q.at' (e b).1 = q.at' b.1) →
      (∀ v w l l', q.at' v = q.at' w → ((e (v, l)).2 = (e (w, l')).2 ↔ l = l')) →
      (∀ v w l, q.at' v = q.at' w → A (e (v, l)).1 (e (w, l)).1 = A v w) →
      ∀ v w, (A ⊗ₖ (1 : Matrix (Option Lk) (Option Lk) ℂ)) (e v) (e w) =
        (A ⊗ₖ (1 : Matrix (Option Lk) (Option Lk) ℂ)) v w := by
    rintro e h1 h2 h3 ⟨v, l⟩ ⟨w, l'⟩
    by_cases hq : q.at' v = q.at' w
    · by_cases hl : l = l'
      · subst hl; simp [Matrix.one_apply, (h2 v w l l hq).2 rfl, h3 v w l hq]
      · simp [Matrix.one_apply, hl, mt (h2 v w l l' hq).1 hl]
    · have a : A v w = 0 := by by_contra e'; exact hq (h.2 _ _ e')
      have b : A (e (v, l)).1 (e (w, l')).1 = 0 := by
        by_contra e'; exact hq ((h1 _).symm.trans ((h.2 _ _ e').trans (h1 _)))
      simp [a, b]
  have on : ∀ H p G v w, q.at' v = q.at' w →
      A ((q.left H).onB p G v) ((q.left H).onB p G w) = A v w := fun H p G v w e => by
    have : (q.left H).at' v = (q.left H).at' w := by simp [Query.left, e]
    simp only [Query.onB_apply, this]
    split_ifs
    · exact h.1 _ _ _
    · rfl
  have at_on : ∀ H p G v, q.at' ((q.left H).onB p G v) = q.at' v := fun H p G v => by
    rw [Query.onB_apply]; split_ifs
    · exact q.keeps _ _
    · rfl
  have tg : ∀ H G v w l l', q.at' v = q.at' w → ((toggle (Lk := Lk) (q.left H) G (v, l)).2 =
      (toggle (q.left H) G (w, l')).2 ↔ l = l') := fun H G v w l l' e => by
    simp [toggle, Query.left, e]
  refine Prog.Commutes.map ?_ _
  simp only [CProg.run_bind]
  refine (Mixed.compile_commutes ⟨fun H => ⟨fun G => ?_, fun v w e => ?_⟩, fun v w e => ?_⟩ _).bind
    fun _ => (Mixed.compile_commutes ⟨fun H => ⟨fun G => ?_, fun v w e => ?_⟩, fun _ _ _ => rfl⟩ _).bind
    fun _ => Mixed.compile_commutes ⟨fun H => ⟨fun G => ?_, fun v w e => ?_⟩, fun _ _ _ => rfl⟩ _
  · exact pres _ (fun b => at_on H _ _ _) (tg H G) fun v w l e => on H _ _ v w e
  · simp [mixed₁, step₁, Query.left, (ne v w e).1]
  · simp [mixed₁, Mixed.ofSum, (ne v w e).1]
  · exact pres _ (fun b => at_on _ _ _ _) (fun _ _ _ _ _ => Iff.rfl) fun v w l e => on _ _ _ v w e
  · simp [Mixed.ofQuery, step₂, Query.left, (ne v w e).1, (ne v w e).2]
  · exact pres _ (fun b => rfl) (tg _ G) fun v w l e => rfl
  · simp [Mixed.ofQuery, step₃, Query.left, (ne v w e).1]

end One

section Sys
variable {ε : ℕ → ℝ≥0∞} {a : ℕ} [DecidableEq (QL St Msg Leaf D D)] [Fintype Coins] [Nonempty Coins] {P : Iop (St × Ctx) Tab Coins Msg Part Leaf X}
  {Rel : St × Ctx → Tab → Prop} {tab : St → Ctx → Wit → Mask → Tab}

/-- The online extractor of the proof system. Links are digests; `pn` and `pl` choose among
preimages; `wit` reads the witness from the table and `test` checks it. -/
noncomputable def Rbr.qext (r : Rbr P Rel ε a) (tab : St → Ctx → Wit → Mask → Tab) (pn : Pick (D × D))
    (pl : Pick Leaf) (wit : St → Ctx → Tab → Wit) (test : St → Ctx → Wit → Bool) (R₂ : Q₂ → Type)
    [∀ q, Nonempty (R₂ q)] (Y : Type) (RY : Y → Type) : (P.toSys D tab).QExt R₂ Y RY where
  reg M := (linkReg D M.left).withDb (AL St Msg Leaf D X D) M.D.toRight
  τ := XState St Msg Leaf D X D
  init := ([], true)
  ok t := t.2
  step ctx _ := xstep (r.comap fun s => (s, ctx s))
    ⟨pn, pl, fun st W => test st (ctx st) (wit st (ctx st) W)⟩ fun st => wit st (ctx st)

/-- The extractor leaves the adversary's private register alone. -/
noncomputable def Rbr.qext_physical (r : Rbr P Rel ε a) (pn pl) (wit : St → Ctx → Tab → Wit) (test) :
    (r.qext (D := D) tab pn pl wit test R₂ Y RY).Physical where
  Z M := XZ X D M
  finZ (M : Reg (Q St Msg Leaf D ⊕ Q₂)) := inferInstanceAs (Fintype (XZ X D M))
  decZ _ := Classical.decEq _
  e M := xreg X D M
  z₀ _ := (none, fun _ => none)
  init_eq M := by
    rintro ⟨⟨w, l⟩, d⟩
    split_ifs with e
    · cases e; simp [Rbr.qext, start]; exact if_pos rfl
    · by_cases h : l = none <;> by_cases h' : d = fun _ => none
      · subst h h'; exact absurd rfl e
      all_goals simp [Rbr.qext, start, h, h']
  act _ _ _ _ := rfl
  query ctx _ q t _ h := commutes_query (r.comap fun s => (s, ctx s))
    ⟨pn, pl, fun st W => test st (ctx st) (wit st (ctx st) W)⟩ (fun st => wit st (ctx st)) q t h
  call ctx _ x t A := commutes_call (r.comap fun s => (s, ctx s))
    ⟨pn, pl, fun st W => test st (ctx st) (wit st (ctx st) W)⟩ (fun st => wit st (ctx st)) x t A

end Sys
end Sylvanite.Nizk
