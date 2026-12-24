import Sylvanite.Spec.Lemmas.Math.Quantum.ChainReal
import Sylvanite.Spec.Lemmas.Math.Quantum.Online
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.ChainImpl
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Equiv
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.ChainQ
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Closure
/-!
Online extraction in the quantum random oracle model for the IOP-based proof system: per-entry bounds `mH` and `mC`,
verifier query costs, and the bound `online_link'` through the marked game.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Quantum Function Privacy
open Sylvanite.Comp hiding pure

section Generic
variable {Q Y Y' : Type} {R : Q → Type} {RY : Y → Type} {RY' : Y' → Type} [DecidableEq Q] {M : Reg Q}
  {α : Type}
def callsBy (k : ∀ y, Comp Y' RY' (RY y)) : ∀ x : Op R M ⊕ Y, Prog R M Y' RY' (SumR OpR RY x)
  | .inl o => ask (Q := Op R M ⊕ Y') (R := SumR OpR RY') (.inl o)
  | .inr y => liftR (k y)

theorem fst_logger (p : Comp Q R α) (l) : Prod.fst <$> p.sim logger l = p := by
  induction p generalizing l with
  | pure a => rfl
  | query q k ih => simp [logger, map_def, ask] at ih ⊢; simp [ih]
  | sample p k ih => simp [map_def] at ih ⊢; simp [ih]

variable [∀ q, Nonempty (R q)]

theorem den_subst' {hash : ∀ q, Comp Y RY (R q)} {hash' : ∀ q, Comp Y' RY' (R q)}
    {k : ∀ y, Comp Y' RY' (RY y)} (hk : ∀ q, (hash q).subst k = hash' q) (c : Prog R M Y RY α) :
    (den hash c).subst k = den hash' (c.subst (callsBy k)) := by
  have hr : ∀ l, (readAll hash l).subst k = readAll hash' l := fun l => by
    induction l with
    | nil => rfl
    | cons q qs ih => simp [readAll, hk, ih]
  rw [den, den, subst_map, subst_sim, sim_subst]
  congr 2
  funext x ψ
  rcases x with (I | q) | y
  · simp [step, callsBy]
  · simp [step, callsBy, hr]
  · simp [step, callsBy, sim_step_liftR]

end Generic

variable {St Wit Coins Msg Part Leaf X D Lk α : Type} [Fintype X] [Nonempty X] [Fintype D]
  [Nonempty D] [DecidableEq D] [Fintype Lk] [Nonempty Lk] [DecidableEq (QL St Msg Leaf D Lk)]
  {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop} {ε : ℕ → ℝ≥0∞} {a : ℕ}
  {r : Rbr P Rel ε a} {K : Rules St Wit Leaf D} {M : Reg (QL St Msg Leaf D Lk)}

/-! ### The measured table -/

def isH : QL St Msg Leaf D Lk → Prop | .inl _ => True | .inr _ => False

theorem insens_extOf (v) (l : NLog St (Lk × Msg) Leaf D (X × Lk)) :
    Insens isH (Fintype.card D : ℝ≥0∞)⁻¹ (extOf r K v l) := by
  refine ⟨fun p c hc => ?_, fun p c u hc => ?_⟩
  · rcases c with c | c
    swap; · cases hc
    refine le_trans (Pr_mono _ fun u _ h => ?_) (Hidden.pr_unif_unique
      (E := fun u : D => expect K.pn (PL.H (update p (.inl c) none)) v.2.rt c.index = some u)
      fun a b h h' => Option.some.inj (h.symm.trans h'))
    by_contra hn
    refine h (congrArg (r.ext v.1 · _ _) (resolve_congr K.pn K.pl (c := c) (fun q hq => ?_)
      (fun d hd => ⟨?_, ?_⟩) _))
    · simp [PL.H, update_of_ne (show (Sum.inl q : QL ..) ≠ .inl c by simpa using hq)]
    · simp [PL.H]
    · simp only [PL.H, update_self]
      rintro ⟨⟩; exact hn hd
  · rcases c with c | c
    · exact absurd trivial hc
    · simp only [extOf, upd_H]

theorem test_extOf {l g : ℕ} (hp : PosOk P.grind P.pos P.logN l g) {v}
    {lg : NLog St (Lk × Msg) Leaf D (X × Lk)} {p : PL St Msg Leaf D X Lk}
    (h1 : lg.evalLog (verL Lk P v) = some true) (h2 : ∀ q o, lg.get q = some o → p q = some o)
    (hg : Good r (fun _ => True) p) : Rel v.1 (extOf r K v lg p) := by
  rw [extOf, resolve_eq _ _ hg.1]
  refine lemmaE hp (p₀ := lg.get) hg h2 trivial ?_
  unfold verL at h1
  split at h1
  · exact ((link_rel (rel_log lg)).verify P _ _).symm.trans h1
  · cases h1

/-! ### Transition bounds -/

variable (D) in
/-- The bound for a hash entry in a table of `s` entries. -/
noncomputable def mH (s : ℕ) : ℝ≥0∞ := (3 * s + 2 : ℕ) / (Fintype.card D : ℝ≥0∞)
variable (Lk) in
/-- The bound for a stream entry. -/
noncomputable def mC (εm : ℝ≥0∞) (s : ℕ) : ℝ≥0∞ := εm + s / (Fintype.card Lk : ℝ≥0∞)

theorem cap_hash (A s c) :
    Cap (Good (D := D) (Lk := Lk) r A) (fun _ => True) s (.inl c) (mH D s) := by
  rintro p ⟨F, h1, h2⟩ hc
  refine (good_hash F.toLeft F.toRight (fun q h => by simpa using h2 _ trivial h)
    (fun q h => by simpa using h2 _ trivial h) hc).trans ?_
  have := Finset.card_toLeft_add_card_toRight (u := F)
  unfold mH
  gcongr ?_ / _
  exact_mod_cast (by omega)

theorem cap_stream {l g : ℕ} {εm} (hp : PosOk P.grind P.pos P.logN l g) (hε : ∀ i < P.n, ε i ≤ εm)
    (hq : epsQuery (2 ^ P.logN) l a g ≤ εm) (A s c) :
    Cap (Good (D := D) (Lk := Lk) r A) (fun _ => True) s (.inr c) (mC Lk εm s) := by
  rintro p ⟨F, h1, h2⟩ hc
  refine (good_stream hp hε hq F.toLeft (fun q h => by simpa using h2 _ trivial h) hc).trans ?_
  unfold mC
  gcongr
  exact Finset.card_toLeft_le.trans h1

theorem good_empty (A) : Good (D := D) (Lk := Lk) r A fun _ => none :=
  ⟨fun _ _ _ h => (by cases h), fun _ _ h => by cases h⟩

open Classical in
/-- Two for a query that can reach `rel`, and one for a read in `rel`. -/
noncomputable def wU {β} (rel : QL St Msg Leaf D Lk → Prop) :
    CX (AL St Msg Leaf D X Lk) M β → ℕ
  | .inl (.inl (.query q)) => if ∃ w c, q.at' w = some c ∧ rel c then 2 else 0
  | .inl (.inr (.ask q)) => if rel q then 1 else 0
  | _ => 0

def noProg {β} : CX (AL St Msg Leaf D X Lk) M β → ℕ
  | .inl (.inr (.prog ..)) => 1
  | _ => 0

/-- The amplitude that a call can move to bad views. -/
noncomputable def dev {β} (εm : ℝ≥0∞) (s : ℕ) (x : CX (AL St Msg Leaf D X Lk) M β) : ℝ≥0∞ :=
  wU (¬ isH ·) x * rt (2 * mC Lk εm s) + wU isH x * rt (2 * mH D s) + noProg x * 1

theorem rt_eight (m : ℝ≥0∞) : rt (8 * m) = 2 * rt (2 * m) := by
  rw [show 8 * m = 2 ^ 2 * (2 * m) by ring, rt_mul, rt_of_sq]

theorem step_dev {β} {l g : ℕ} {εm} (hp : PosOk P.grind P.pos P.logN l g)
    (hε : ∀ i < P.n, ε i ≤ εm) (hq : epsQuery (2 ^ P.logN) l a g ≤ εm) (A s)
    (x : CX (AL St Msg Leaf D X Lk) M β) : Step (Good r A) (fun _ => True) s x (dev εm s x) := by
  classical
  have cap : ∀ c, Cap (Good (D := D) (Lk := Lk) r A) (fun _ => True) s c
      (Sum.elim (fun _ => mH D s) (fun _ => mC Lk εm s) c) := fun
    | .inl c => cap_hash A s c
    | .inr c => cap_stream hp hε hq A s c
  rcases x with ((I | q) | (q | ⟨q, u⟩)) | g
  · exact .inr trivial
  · refine .inr ⟨(if ∃ w c, q.at' w = some c ∧ ¬ isH c then mC Lk εm s else 0) +
      (if ∃ w c, q.at' w = some c ∧ isH c then mH D s else 0), fun w c e => (cap c).mono ?_, ?_⟩
    · rcases c with c | c
      · rw [if_pos (c := ∃ w c, q.at' w = some c ∧ isH c) ⟨w, _, e, trivial⟩]; exact le_add_self
      · rw [if_pos ⟨w, _, e, id⟩]; exact le_self_add
    · rw [mul_add]
      refine (rt_add_le _ _).trans ?_
      simp only [dev, wU, noProg]
      split_ifs <;> simp [rt_eight, rt_zero]
  · refine .inr ⟨_, cap q, ?_⟩
    rcases q with q | q <;> simp [dev, wU, noProg, isH]
  · exact .inl (by simp [dev, noProg])
  · exact .inr trivial

/-! ### The game with marks -/

abbrev Mark (St Msg Part Leaf D X Lk : Type) :=
  (St × Proof Msg Part D) × NLog St (Lk × Msg) Leaf D (X × Lk)

variable (P Wit) in
/-- Each call as a game; an accepted proof leaves a mark with the verifier's record. -/
noncomputable def toG : ∀ x : Op (AL St Msg Leaf D X Lk) M ⊕ (QL St Msg Leaf D Lk ⊕ St × Proof Msg Part D),
    GameE (AL St Msg Leaf D X Lk) M Wit (Mark St Msg Part Leaf D X Lk)
      (SumR OpR (SumR (AL St Msg Leaf D X Lk) fun _ => Bool) x)
  | .inl o => toE (callX (.inl (.inl o)))
  | .inr (.inl q) => toE (callX (.inl (.inr (.ask q))))
  | .inr (.inr v) => toE (readsX ((verL Lk P v).sim logger [])) >>= fun o =>
      if o.1 then (fun _ => true) <$> mark (v, o.2) else pure false

variable (P) in
def accepted (e : Mark St Msg Part Leaf D X Lk) (L : NLog St (Lk × Msg) Leaf D (X × Lk)) : Prop :=
  Extends e.2 L ∧ e.2.evalLog (verL Lk P e.1) = some true

theorem readsX_eq {Q R} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {β α}
    (p : Comp Q R α) : readsX (M := M) (β := β) p = toX β (inGame (reads p)) := by
  simp only [readsX, toX, inGame, reads, subst_subst]; rfl

theorem tri_toG (c : LProg M X (St × Proof Msg Part D) Bool α) (L) :
    Tri (accepted P) (c.subst (toG Wit P)) L fun _ _ => True := by
  induction c generalizing L with
  | pure a => trivial
  | sample p k ih => exact fun b _ => ih b L
  | query x k ih =>
    refine Tri.bind (Tri.mono (post := fun _ _ => True) ?_ fun a L _ => ih a L)
    rcases x with o | q | v
    · exact Tri.toE _ _
    · exact Tri.toE _ _
    · rw [toG, readsX_eq]
      refine Tri.bind ((Tri.reads (det_logger (det_verL v) []) L).mono ?_)
      rintro ⟨b, lg⟩ L' ⟨h, -⟩
      obtain ⟨h1, h2, -⟩ := evalLog_logger (fun _ _ e => by cases e) h
      cases b
      · trivial
      · exact ⟨⟨h2, h1⟩, trivial⟩

/-- The verifier's reads: `2n + 1` streams and `2n + l (logN + 1) + 3` digests. -/
theorem cost_verL {l g : ℕ} (hp : PosOk P.grind P.pos P.logN l g) (v) (rc rh : ℕ) :
    (verL Lk P v : Comp _ (AL St Msg Leaf D X Lk) _).Cost (Sum.elim (fun _ => rh) fun _ => rc)
      (rc * (2 * P.n + 1) + rh * (2 * P.n + l * (P.logN + 1) + 3)) := by
  unfold verL
  split
  swap; · exact .pure _ _
  rename_i hn
  have one : ∀ w : QL St Msg Leaf D Lk → ℕ, (∀ q q', w (.inl q) + w (.inr q') ≤ 1) →
      (∀ q, ((Oracle.link romOracle).hash q : Comp _ (AL St Msg Leaf D X Lk) _).Cost w 1) ∧
      ∀ q, ((Oracle.link romOracle).xof q : Comp _ (AL St Msg Leaf D X Lk) _).Cost w 1 := fun w h => by
    have d : D := Classical.arbitrary _
    refine ⟨fun q => ?_, fun q => ((Cost.ask _).map _).mono (le_of_add_le_right (h (.init v.1) _))⟩
    cases q with
    | absorb i h' m =>
      exact .query' (n := 1 - w (.inr (.chal i h'))) (fun o => (Cost.ask _).mono (by
        have := h (.absorb i h' (o.2, m)) (.chal i h'); omega))
        (by have := h (.init v.1) (.chal i h'); omega)
    | _ => exact (Cost.ask _).mono (le_of_add_le_left (h _ (.chal 0 d)))
  obtain ⟨a1, a2⟩ := one (Sum.elim (fun _ => 1) fun _ => 0) (by simp)
  obtain ⟨b1, b2⟩ := one (Sum.elim (fun _ => 0) fun _ => 1) (by simp)
  have hH := graded_verify (G := gradedCost _ _) a1 a2 P (fun x S e => (hp.shape x S e).1.le) v.1 v.2
  have hC : (P.verify (Oracle.link romOracle) v.1 v.2 : Comp _ (AL St Msg Leaf D X Lk) _).Cost
      (Sum.elim (fun _ => 0) fun _ => 1) (2 * P.n + 1) := by
    let S : Merkle.Sim (Comp _ (AL St Msg Leaf D X Lk)) (Comp _ (AL St Msg Leaf D X Lk)) :=
      ⟨fun x _ => x.Cost (Sum.elim (fun _ => 0) fun _ => 1) 0, fun _ => .pure _ _,
        fun h h' => h.bind h'⟩
    refine Cost.mono (n := 0 + (0 + (2 * v.2.msgs.length + (1 + 0)))) (Cost.bind (Cost.ask _) fun _ =>
      Cost.bind (Cost.ask _) fun _ => Cost.bind (graded_replay (G := gradedCost _ _) b1 b2 ..) fun _ =>
      (b2 _).bind fun x => ?_) (by omega)
    split
    · exact .pure _ _
    · have z : ∀ {x : Comp _ _ Bool}, S.rel x x →
          x.Cost (Sum.elim (fun _ => 0) fun _ => 1) 0 := id
      exact z <| S.bind (sim_mapM S (fun _ => S.bind (Cost.ask _) fun _ => S.pure _) _) fun _ =>
        S.bind (S.root (fun _ _ _ => Cost.ask _) ..) fun _ => S.pure _
  rw [hn] at hH
  exact ((hC.smul rc).add (hH.smul rh)).mono_weight fun q => by cases q <;> simp

/-! ### Online extraction -/

variable [DecidableEq Lk] [Inhabited Lk] [DecidableEq (Q St Msg Leaf D)]
  {M : Reg (Q St Msg Leaf D)}

variable (P) in
/-- The verifier of `Iop.toSys`. -/
def ver (v : St × Proof Msg Part D) : Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) Bool :=
  if v.2.msgs.length = P.n then P.verify romOracle v.1 v.2 else pure false

theorem ver_link (v : St × Proof Msg Part D) : (ver P v).subst linkQ = verL Lk P v := by
  unfold ver verL
  split
  · exact Oracle.Rel.verify (O := romOracle) (O' := Oracle.link romOracle)
      (S := .ofHom (fun x => Comp.subst (linkQ (Lk := Lk)) x) (fun _ => rfl)
      fun _ _ => subst_bind ..) ⟨fun q => subst_ask (g := linkQ) (.inl q),
        fun q => subst_ask (g := linkQ) (.inr q)⟩ P _ _
  · rfl

/-- Programs that query the proof system's oracle and have proofs verified. -/
abbrev VProg (M : Reg (Q St Msg Leaf D)) (Part X β : Type) :=
  Prog (Ans St Msg Leaf D X) M (Q St Msg Leaf D ⊕ St × Proof Msg Part D)
    (SumR (Ans St Msg Leaf D X) fun _ => β)

variable (Lk Wit P) in
noncomputable def marked (c : VProg M Part X Bool α) :
    GameE (AL St Msg Leaf D X Lk) (linkReg Lk M) Wit (Mark St Msg Part Leaf D X Lk) α :=
  (c.subst (viaLinks Lk)).subst (toG Wit P)

theorem cost_marked {l g : ℕ} (hp : PosOk P.grind P.pos P.logN l g) {c : VProg M Part X Bool α}
    {T n : ℕ} (hT : c.Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) T)
    (hn : c.Cost (weight 0 (Sum.elim (fun _ => 0) fun _ => 1)) n)
    (W : CX (AL St Msg Leaf D X Lk) (linkReg Lk M) Wit ⊕ Mark St Msg Part Leaf D X Lk → ℕ)
    (A rc rh mk : ℕ) (h₀ : ∀ I, W (.inl (.inl (.inl (.act I)))) = 0)
    (h₁ : ∀ q, W (.inl (.inl (.inl (.query (step₁ q))))) + (W (.inl (.inl (.inl (.query (step₂ q))))) +
      W (.inl (.inl (.inl (.query (step₃ q)))))) ≤ A)
    (h₂ : ∀ q, W (.inl (.inl (.inr (.ask q)))) ≤ Sum.elim (fun _ => rh) (fun _ => rc) q)
    (h₃ : rc + rh ≤ A) (h₄ : ∀ e, W (.inr e) ≤ mk) :
    (marked Wit Lk P c).Cost W (A * T +
      (rc * (2 * P.n + 1) + rh * (2 * P.n + l * (P.logN + 1) + 3) + mk) * n) := by
  rw [marked, subst_subst]
  refine Cost.subst (fun x => ?_) ((hT.smul A).add (hn.smul _))
  rcases x with (I | q) | q | v
  · exact (Cost.ask _).mono (by simp [h₀])
  · exact ((Cost.ask _).bind fun _ => (Cost.ask _).bind fun _ => Cost.ask _).mono
      (by simpa [weight] using h₁ q)
  · have : (linkQ q : Comp _ (AL St Msg Leaf D X Lk) _).Cost
        (Sum.elim (fun _ => rh) fun _ => rc) (rc + rh) := by
      rcases q with (_ | _ | _ | _ | _) | q
      case inl.absorb => exact (Cost.ask _).bind fun _ => Cost.ask _
      case inr => exact ((Cost.ask _).map _).mono le_self_add
      all_goals exact (Cost.ask _).mono le_add_self
    simp only [viaLinks, liftR, liftL, subst_subst]
    exact (Cost.subst (fun q => (Cost.ask _).mono (h₂ q)) this).mono (by simpa [weight] using h₃)
  · simp only [viaLinks, subst_ask, toG]
    refine Cost.bind' (n := rc * (2 * P.n + 1) + rh * (2 * P.n + l * (P.logN + 1) + 3)) (m := mk)
      ?_ (fun o => ?_) (by simp [weight])
    · simp only [readsX, toE, subst_subst]
      exact Cost.subst (fun q => (Cost.ask _).mono (h₂ q)) (cost_logger (cost_verL hp v rc rh) [])
    · split
      · exact ((Cost.ask _).map _).mono (h₄ _)
      · exact .pure _ _

theorem skip_marked (c : VProg M Part X Bool α) : skip (marked Wit Lk P c) = toX Wit (toGame
    ((c.subst (viaLinks Lk)).subst (callsBy (serveBy fun v => (ver P v).subst linkQ)))) := by
  rw [marked]
  generalize c.subst (viaLinks Lk) = c'
  rw [skip, toX, toGame, subst_subst, subst_subst, subst_subst]
  congr 1
  funext x
  rcases x with o | q | v
  · rfl
  · rfl
  · show skip _ = _
    rw [toG, skip_bind, skip_toE]
    simp only [callsBy, serveBy, ver_link, liftR, subst_subst]
    conv_rhs => rw [← fst_logger (verL Lk P v) []]
    rw [subst_map, map_def]
    congr 1
    funext ⟨b, lg⟩
    cases b <;> rfl

variable (D Lk) in
/-- The amplitude of a failed extraction (as `dlOf`) when the steps that can reach a stream weigh `H` in all. -/
noncomputable def dlAt (εm : ℝ≥0∞) (cc cv H T n : ℕ) : ℝ≥0∞ :=
  H * rt (2 * mC Lk εm (3 * T + (cc + cv) * n)) +
    (2 * T + cv * n : ℕ) * rt (2 * mH D (3 * T + (cc + cv) * n))

/-- The classical queries that read a stream of the linked oracle. -/
def hot : Q St Msg Leaf D → ℕ
  | .inl (.absorb ..) => 1
  | .inl _ => 0
  | .inr _ => 1

variable (D) in
/-- The disturbance that the extractions cause, in amplitude. -/
noncomputable def cmOf (cv T n : ℕ) : ℝ≥0∞ :=
  (T + cv * n : ℕ) * (8 * rt (2 * n * (Fintype.card D : ℝ≥0∞)⁻¹))

theorem real_eq_law (c : VProg M Part X Bool α) :
    Sylvanite.out (unif _) ((den hashL c).subst (serveBy (ver P))) [] = law (toGame
      ((c.subst (viaLinks Lk)).subst (callsBy (serveBy fun v => (ver P v).subst linkQ)))) := by
  rw [out_viaLinks (Lk := Lk), den_subst' (hash' := ask) fun _ => rfl, ← qrom_run, qrom_run_eq_law]

theorem costs_marked {l g : ℕ} (hp : PosOk P.grind P.pos P.logN l g) {c : VProg M Part X Bool α}
    {T n cc cv : ℕ} (hT : c.Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) T)
    (hn : c.Cost (weight 0 (Sum.elim (fun _ => 0) fun _ => 1)) n) {H : ℕ}
    (hH : c.Cost (weight 4 (Sum.elim hot fun _ => cc)) H) (hcc : cc = 2 * P.n + 1)
    (hcv : cv = 2 * P.n + l * (P.logN + 1) + 3) (εm : ℝ≥0∞) :
    (marked Wit Lk P c).Cost (Sum.elim (wqX fun _ => True) fun _ => 0) (3 * T + (cc + cv) * n) ∧
    (marked Wit Lk P c).CostE (Sum.elim (dev εm (3 * T + (cc + cv) * n)) fun _ => 0)
      (dlAt D Lk εm cc cv H T n) ∧
    (marked Wit Lk P c).Cost (wx isH) (T + cv * n) ∧ (marked Wit Lk P c).Cost wm n := by
  classical
  subst hcc hcv
  have n2 : ∀ q : Query (Ans St Msg Leaf D X) M,
      ¬ ∃ w c, (step₂ (Lk := Lk) q).at' w = some c ∧ ¬ isH c := by
    rintro q ⟨w, c, e, h⟩
    simp only [step₂] at e
    split at e <;> cases e
    exact h trivial
  have n3 : ∀ q : Query (Ans St Msg Leaf D X) M,
      ¬ ∃ w c, (step₃ (Lk := Lk) q).at' w = some c ∧ isH c := by
    rintro q ⟨w, c, e, h⟩
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact h
  have n1 : ∀ q : Query (Ans St Msg Leaf D X) M,
      ¬ ∃ w c, (step₁ (Lk := Lk) q).at' w = some c ∧ isH c := by
    rintro q ⟨w, c, e, h⟩
    simp only [step₁] at e
    split at e
    · cases e; exact h
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact h
  have cm := cost_marked (Wit := Wit) (Lk := Lk) hp hT hn
  have c1 := cm (Sum.elim (wqX fun _ => True) fun _ => 0) 3 1 1 0 (fun _ => rfl) (fun _ => le_rfl)
    (fun q => by cases q <;> simp [wqX, wq, weight]) (by omega) fun _ => le_rfl
  have c2 : (marked Wit Lk P c).Cost (Sum.elim (wU (¬ isH ·)) fun _ => 0) H := by
    rw [marked, subst_subst]
    refine Cost.subst (fun x => ?_) hH
    rcases x with (I | q) | q | v
    · exact Cost.ask _
    · exact ((Cost.ask _).bind fun _ => (Cost.ask _).bind fun _ => Cost.ask _).mono
        (by simp only [Sum.elim_inl, wU, if_neg (n2 q), weight]; split_ifs <;> omega)
    · have : (linkQ q : Comp _ (AL St Msg Leaf D X Lk) _).Cost
          (Sum.elim (fun _ => 0) fun _ => 1) (hot q) := by
        rcases q with (_ | _ | _ | _ | _) | q
        case inl.absorb => exact Cost.bind (n := 1) (m := 0) (Cost.ask _) fun _ => Cost.ask _
        case inr => exact (Cost.ask _).map _
        all_goals exact Cost.ask _
      simp only [viaLinks, liftR, liftL, subst_subst]
      exact Cost.subst (fun q => (Cost.ask _).mono (by cases q <;> simp [wU, isH])) this
    · simp only [viaLinks, subst_ask, toG]
      refine Cost.bind' (n := 2 * P.n + 1) (m := 0) ?_ (fun o => ?_) (by simp [weight])
      · simp only [readsX, toE, subst_subst]
        exact Cost.subst (fun q => (Cost.ask _).mono (by cases q <;> simp [wU, isH]))
          (cost_logger ((cost_verL hp v 1 0).mono (by omega)) [])
      · split
        · exact (Cost.ask _).map _
        · exact .pure _ _
  have c3 := cm (Sum.elim (wU isH) fun _ => 0) 2 0 1 0 (fun _ => rfl)
    (fun q => by simp only [Sum.elim_inl, wU, if_neg (n1 q), if_neg (n3 q)]; split_ifs <;> omega)
    (fun q => by cases q <;> simp [wU, isH]) (by omega) fun _ => le_rfl
  have c4 := cm (Sum.elim noProg fun _ => 0) 0 0 0 0 (fun _ => rfl) (fun _ => le_rfl)
    (fun q => by cases q <;> simp [noProg]) (by omega) fun _ => le_rfl
  have c5 := cm (wx isH) 1 0 1 0 (fun _ => rfl)
    (fun q => by simp only [wx, if_neg (n1 q), if_neg (n3 q)]; split_ifs <;> omega)
    (fun q => by cases q <;> simp [wx, isH]) (by omega) fun _ => le_rfl
  have c6 := cm wm 0 0 0 1 (fun _ => rfl) (fun _ => le_rfl)
    (fun q => by cases q <;> simp [wm]) (by omega) fun _ => le_rfl
  simp only [one_mul, zero_mul, add_zero, zero_add] at c1 c3 c4 c5 c6
  refine ⟨c1, ?_, c5, c6⟩
  unfold dlAt
  generalize 3 * T + _ = s
  exact (((c2.costE (rt (2 * mC Lk εm s))).add (c3.costE (rt (2 * mH D s)))).add
    (c4.costE 1)).mono (fun x => by cases x <;> simp [dev]) (by simp)

theorem online_link' {l g : ℕ} {εm} (hp : PosOk P.grind P.pos P.logN l g) (hε : ∀ i < P.n, ε i ≤ εm)
    (hq : epsQuery (2 ^ P.logN) l a g ≤ εm) (hK : ∀ st w, Rel st w → K.test st w)
    {c : VProg M Part X Bool α} {T n : ℕ}
    (hT : c.Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) T)
    (hn : c.Cost (weight 0 (Sum.elim (fun _ => 0) fun _ => 1)) n) {H : ℕ}
    (hH : c.Cost (weight 4 (Sum.elim hot fun _ => 2 * P.n + 1)) H) {v : α → ℝ≥0∞} (hv : ∀ a, v a ≤ 1) :
    rt (Ex (Sylvanite.out (unif _) ((den hashL c).subst (serveBy (ver P))) []) v) ≤
      rt (wp ((guard (fun e => extOf r K e.1 e.2) (fun e w => K.test e.1.1 w)
        (marked Wit Lk P c)).sim coX []) (Quantum.out fun o => o.1.elim 0 v) (start _ _) +
        dlAt D Lk εm (2 * P.n + 1) (2 * P.n + l * (P.logN + 1) + 3) H T n ^ 2) +
      cmOf D (2 * P.n + l * (P.logN + 1) + 3) T n := by
  obtain ⟨c1, c2, c3, c4⟩ := costs_marked (Wit := Wit) (Lk := Lk) hp hT hn hH rfl rfl εm
  rw [real_eq_law (Lk := Lk)]
  exact online_law (pre := accepted P) (Good := Good r fun _ => True) (rel := fun _ => True)
    (fun e => insens_extOf e.1 e.2)
    (fun e L db h hg => hK _ _ (test_extOf hp h.2 (fun q o e => view_of_get (h.1 q o e) db) hg))
    (fun _ h => absurd trivial h) (step_dev hp hε hq _ _) (fun _ => by simp [dev, wU, noProg])
    (skip_marked c) c1 c2 c3 c4 (tri_toG _ _) (good_empty _) hv

end Sylvanite.Nizk
