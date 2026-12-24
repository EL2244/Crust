import Sylvanite.Proof.Math.Quantum.ChainSuites
import Sylvanite.Proof.Math.Quantum.CalmSearch
/-! Online extraction when reads of query streams that fail the grinding test are counted apart. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite

namespace ProofSys
open Quantum
open Sylvanite.Comp hiding pure
variable {St Ctx Wit Q₂ Y : Type} {P : ProofSys St Ctx Wit} {R₂ : Q₂ → Type} {RY : Y → Type}
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

/-- A classical query weighs `c` of its answer, a verification one. -/
def wPass (c : ∀ q, P.R q → ℕ) {M : Reg (P.Q ⊕ Q₂)} : ∀ x : Op (SumR P.R R₂) M ⊕ P.VQ Q₂ Y,
    SumR OpR (P.VR R₂ Y RY Bool) x → ℕ
  | .inr (.inl (.inl q)), r => c q r
  | .inr (.inr (.inl _)), _ => 1
  | _, _ => 0

/-- `QExt.Fine` with one more count `j`, of the answers weighted by `pass`. -/
def QExt.Calm (X : P.QExt R₂ Y RY) (c : P.Q → ℕ) (pass : ∀ q, P.R q → ℕ) (cc : ℕ)
    (dl : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞) (cm : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ ctx M {α σ : Type} (A : Prog (SumR P.R R₂) M (P.VQ Q₂ Y) (P.VR R₂ Y RY Bool) α)
    (H j T n : ℕ), A.Cost (weight 4 (wHot c cc)) H → Owes (wPass pass) A j →
    A.Cost (weight 1 wH) T → A.Cost (weight 0 wVer) n →
    ∀ (k : ∀ y, σ → Comp Q₂ R₂ (RY y × σ)) (s : σ) (L : Log Q₂ R₂) (E : α × σ → Prop),
    rt (Pr (((den (fun q => ask (R := P.VR R₂ Y RY Bool) (Sum.inl q)) A).sim (P.serveV ctx k) s).run
        (prodH P.ro (Sylvanite.ro (unif R₂))) ([], L)) fun o => E o.1)
      ≤ rt (Pr (((den (fun q => ask (R := SumR R₂ RY) (Sum.inl q))
          ((A.subst P.verdict).sim (X.step ctx) X.init)).sim (serve₂ k) s).run
          (Sylvanite.ro (unif R₂)) L) (fun o => X.ok o.1.1.2 ∧ E (o.1.1.1, o.1.2)) + dl H j T n ^ 2)
        + cm T n

end ProofSys

namespace Nizk
open Quantum Function Privacy
open Sylvanite.Comp hiding pure
variable {St Ctx Tab Wit Mask Coins Msg Part Leaf X D Lk α : Type}

/-- One for an absorption or a challenge stream. -/
def warm : Q St Msg Leaf D → ℕ
  | .inl (.absorb ..) => 1
  | .inr (.chal ..) => 1
  | _ => 0

/-- One for a query stream that passes the test `g`. -/
def passes (g : X → Bool) : ∀ q : Q St Msg Leaf D, Ans St Msg Leaf D X q → ℕ
  | .inr (.query ..), x => if g x then 1 else 0
  | _, _ => 0

def isQ : Q St Msg Leaf D → Bool | .inr (.query ..) => true | _ => false

def loudQ (g : X → Bool) : ∀ q : QL St Msg Leaf D Lk, AL St Msg Leaf D X Lk q → Bool
  | .inr _, x => g x.1
  | _, _ => true

variable [Fintype X] [Nonempty X] [Fintype D] [Nonempty D] [DecidableEq D] [Fintype Lk]
  [Nonempty Lk] [DecidableEq (QL St Msg Leaf D Lk)] {P : Iop St Wit Coins Msg Part Leaf X}
  {Rel : St → Wit → Prop} {ε : ℕ → ℝ≥0∞} {a : ℕ} {r : Rbr P Rel ε a} {K : Rules St Wit Leaf D}

theorem good_quiet {A h n} {o : X × Lk} (hg : P.grind o.1 = false) (p : PL St Msg Leaf D X Lk)
    (hp : Good r A p) : Good r A (update p (.inr (.query h n)) (some o)) := by
  have ne : ∀ c, c ≠ .query h n → PL.S (update p (.inr (.query h n)) (some o)) c = p.S c :=
    fun c e => update_of_ne (by simpa using e) ..
  have ch : ∀ {st rt ms xs y}, LChain p.H (PL.S (update p (.inr (.query h n)) (some o))) st rt ms xs y →
      LChain p.H p.S st rt ms xs y := fun c => by
    induction c with
    | base h1 h2 => exact .base h1 h2
    | step _ h1 h2 ih => rw [ne _ (by simp)] at h1; exact .step ih h1 h2
  unfold Good
  rw [upd_H]
  refine ⟨hp.1, fun c v hv b => ?_⟩
  by_cases e : c = .query h n
  · subst e
    obtain rfl : o = v := Option.some.inj ((update_self
      (β := fun q => Option (AL St Msg Leaf D X Lk q)) (.inr (.query h n)) (some o) p).symm.trans hv)
    obtain ⟨_, _, _, _, -, -, -, -, g, -⟩ := b
    rw [hg] at g; cases g
  · exact hp.2 c v (ne c e ▸ hv) (b.imp fun _ _ _ _ c => ⟨ch c, rfl⟩)

/-- The verifier reads one query stream. -/
theorem cost_verQ (v) : (verL Lk P v : Comp _ (AL St Msg Leaf D X Lk) _).Cost
    (fun q => if isQ q then 1 else 0) 1 := by
  have hh : ∀ q, ((Oracle.link romOracle).hash q : Comp _ (AL St Msg Leaf D X Lk) _).Cost
      (fun q => if isQ q then 1 else 0) 0 := fun q => by
    cases q with
    | absorb => exact Cost.bind (n := 0) (m := 0) (Cost.ask _) fun _ => Cost.ask _
    | _ => exact Cost.ask _
  have hr : ∀ ms h xs, (Iop.replay (Oracle.link romOracle) h xs ms :
      Comp _ (AL St Msg Leaf D X Lk) _).Cost (fun q => if isQ q then 1 else 0) 0 := fun ms => by
    induction ms with
    | nil => exact fun _ _ => .pure _ _
    | cons mi ms ih =>
      intro h xs
      exact Cost.bind' (n := 0) (m := 0) ((Cost.ask _).map _) (fun x =>
        Cost.bind' (n := 0) (m := 0) (hh (.absorb xs.length h mi)) (fun _ => ih _ _) le_rfl) le_rfl
  unfold verL
  split
  swap; · exact .pure _ _
  let S : Merkle.Sim (Comp _ (AL St Msg Leaf D X Lk)) (Comp _ (AL St Msg Leaf D X Lk)) :=
    ⟨fun x _ => x.Cost (fun q => if isQ q then 1 else 0) 0, fun _ => .pure _ _,
      fun h h' => h.bind h'⟩
  refine Cost.mono (n := 0 + (0 + (0 + (1 + 0)))) (Cost.bind (hh _) fun _ => Cost.bind (hh _) fun _ =>
    Cost.bind (hr ..) fun _ => Cost.bind ((Cost.ask _).map _) fun x => ?_) le_rfl
  split
  · exact .pure _ _
  · have z : ∀ {x : Comp _ _ Bool}, S.rel x x → x.Cost (fun q => if isQ q then 1 else 0) 0 := id
    exact z <| S.bind (sim_mapM S (fun _ => S.bind (hh _) fun _ => S.pure _) _) fun _ =>
      S.bind (S.root (fun _ _ _ => hh _) ..) fun _ => S.pure _

variable (D Lk) in
/-- `dlAt` with the reads of query streams apart; `j` of them pass the grinding test. -/
noncomputable def dlCalm (εm : ℝ≥0∞) (cc cv H j T n : ℕ) : ℝ≥0∞ :=
  dlAt D Lk εm cc cv H T n + rt (j * ((T + n : ℕ) * (2 * mC Lk εm (3 * T + (cc + cv) * n))))

variable [DecidableEq Lk] [Inhabited Lk] [DecidableEq (Q St Msg Leaf D)]
  {M : Reg (Q St Msg Leaf D)}

def passV (g : X → Bool) : ∀ x : Op (Ans St Msg Leaf D X) M ⊕ (Q St Msg Leaf D ⊕ St × Proof Msg Part D),
    SumR OpR (SumR (Ans St Msg Leaf D X) fun _ => Bool) x → ℕ
  | .inr (.inl q), x => passes g q x
  | .inr (.inr _), _ => 1
  | _, _ => 0

theorem online_link_calm {l g : ℕ} {εm} (hp : PosOk P.grind P.pos P.logN l g)
    (hε : ∀ i < P.n, ε i ≤ εm) (hq : epsQuery (2 ^ P.logN) l a g ≤ εm)
    (hK : ∀ st w, Rel st w → K.test st w) {c : VProg M Part X Bool α} {T n : ℕ}
    (hT : c.Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) T)
    (hn : c.Cost (weight 0 (Sum.elim (fun _ => 0) fun _ => 1)) n) {H j : ℕ}
    (hH : c.Cost (weight 4 (Sum.elim warm fun _ => 2 * P.n + 1)) H)
    (hj : Owes (passV P.grind) c j)
    {v : α → ℝ≥0∞} (hv : ∀ a, v a ≤ 1) :
    rt (Ex (Sylvanite.out (unif _) ((den hashL c).subst (serveBy (ver P))) []) v) ≤
      rt (wp ((guard (fun e => extOf r K e.1 e.2) (fun e w => K.test e.1.1 w)
        (marked Wit Lk P c)).sim coX []) (Quantum.out fun o => o.1.elim 0 v) (start _ _) +
        dlCalm D Lk εm (2 * P.n + 1) (2 * P.n + l * (P.logN + 1) + 3) H j T n ^ 2) +
      cmOf D (2 * P.n + l * (P.logN + 1) + 3) T n := by
  classical
  obtain ⟨c1, -, c3, c4⟩ := costs_marked (Wit := Wit) (Lk := Lk) hp hT hn (cost_hot hT hn) rfl rfl εm
  have cm := cost_marked (Wit := Wit) (Lk := Lk) hp hT hn
  set s := 3 * T + (2 * P.n + 1 + (2 * P.n + l * (P.logN + 1) + 3)) * n
  let cool : CX (AL St Msg Leaf D X Lk) (linkReg Lk M) Wit → ℕ := fun x =>
    if wSoft isQ x = 0 then wU (¬ isH ·) x else 0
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
  have ver : ∀ {W : CX (AL St Msg Leaf D X Lk) (linkReg Lk M) Wit ⊕ Mark St Msg Part Leaf D X Lk → ℕ}
      {w k} (v : St × Proof Msg Part D), (verL Lk P v : Comp _ (AL St Msg Leaf D X Lk) _).Cost w k →
      (∀ q, W (.inl (.inl (.inr (.ask q)))) ≤ w q) → (∀ e, W (.inr e) = 0) →
      (toG Wit P (M := linkReg Lk M) (.inr (.inr v))).Cost W k := fun v h h1 h2 => by
    refine Cost.bind' (m := 0) ?_ (fun o => ?_) le_rfl
    · simp only [readsX, toE, subst_subst]
      exact Cost.subst (fun q => (Cost.ask _).mono (h1 q)) (cost_logger h [])
    · split
      · exact ((Cost.ask _).map _).mono (h2 _).le
      · exact .pure _ _
  have d2 : (marked Wit Lk P c).Cost (Sum.elim cool fun _ => 0) H := by
    rw [marked, subst_subst]
    refine Cost.subst (fun x => ?_) hH
    rcases x with (I | q) | q | v
    · exact (Cost.ask _).mono (by simp [cool, wU])
    · exact ((Cost.ask _).bind fun _ => (Cost.ask _).bind fun _ => Cost.ask _).mono
        (by simp only [Sum.elim_inl, cool, wSoft, if_true, wU, if_neg (n2 q), weight]
            split_ifs <;> omega)
    · have : (linkQ q : Comp _ (AL St Msg Leaf D X Lk) _).Cost
          (fun | .inr (.chal ..) => 1 | _ => 0) (warm q) := by
        rcases q with (_ | _ | _ | _ | _) | _ | _
        case inl.absorb => exact Cost.bind (n := 1) (m := 0) (Cost.ask _) fun _ => Cost.ask _
        case inr.chal => exact (Cost.ask _).map _
        case inr.query => exact (Cost.ask _).map _
        all_goals exact Cost.ask _
      simp only [viaLinks, liftR, liftL, subst_subst]
      exact Cost.subst (fun q => (Cost.ask _).mono (by
        rcases q with _ | _ | _ <;> simp [cool, wSoft, isQ, wU, isH])) this
    · simp only [viaLinks, subst_ask]
      exact ver (W := Sum.elim cool fun _ => 0) (k := 2 * P.n + 1) v ((cost_verL hp v 1 0).mono (by omega)) (fun q => by
        rcases q with _ | _ | _ <;> simp [cool, wSoft, isQ, wU, isH]) fun _ => rfl
  have d3 := cm (Sum.elim (wU isH) fun _ => 0) 2 0 1 0 (fun _ => rfl)
    (fun q => by simp only [Sum.elim_inl, wU, if_neg (n1 q), if_neg (n3 q)]; split_ifs <;> omega)
    (fun q => by cases q <;> simp [wU, isH]) (by omega) fun _ => le_rfl
  have d4 := cm (Sum.elim noProg fun _ => 0) 0 0 0 0 (fun _ => rfl) (fun _ => le_rfl)
    (fun q => by cases q <;> simp [noProg]) (by omega) fun _ => le_rfl
  simp only [one_mul, zero_mul, add_zero, zero_add] at d3 d4
  have d5 : (marked Wit Lk P c).Cost (Sum.elim (wSoft isQ) fun _ => 0) (T + n) := by
    rw [marked, subst_subst]
    refine Cost.subst (fun x => ?_) (hT.add hn)
    rcases x with (I | q) | q | v
    · exact Cost.ask _
    · exact ((Cost.ask _).bind fun _ => (Cost.ask _).bind fun _ => Cost.ask _).mono (Nat.zero_le _)
    · have : (linkQ q : Comp _ (AL St Msg Leaf D X Lk) _).Cost (fun q => if isQ q then 1 else 0) 1 := by
        rcases q with (_ | _ | _ | _ | _) | _ | _
        case inl.absorb => exact Cost.bind (n := 0) (m := 1) (Cost.ask _) fun _ =>
          (Cost.ask _).mono (Nat.zero_le _)
        case inr.chal => exact ((Cost.ask _).map _).mono (Nat.zero_le _)
        case inr.query => exact (Cost.ask _).map _
        all_goals exact (Cost.ask _).mono (Nat.zero_le _)
      simp only [viaLinks, liftR, liftL, subst_subst]
      exact Cost.subst (fun q => Cost.ask _) this
    · simp only [viaLinks, subst_ask]
      exact ver (W := Sum.elim (wSoft isQ) fun _ => 0) v (cost_verQ v) (fun _ => le_rfl) fun _ => rfl
  have d6 : Owes (wLoudE isQ (loudQ P.grind)) (marked Wit Lk P c) j := by
    rw [marked, subst_subst]
    refine Owes.subst (fun x t => ?_) hj
    rcases x with (I | q) | q | v
    · exact fun _ => le_rfl
    · exact fun _ _ _ => le_rfl
    · rcases q with (_ | _ | _ | _ | _) | _ | _
      case inl.absorb => exact fun _ _ => le_rfl
      all_goals exact fun _ => le_rfl
    · simp only [viaLinks, subst_ask]
      refine (ver (W := Sum.elim (wSoft isQ) fun _ => 0) v (cost_verQ v) (fun _ => le_rfl)
        fun _ => rfl).owed ?_ t
      rintro (((_ | (q | _)) | _) | _) y <;> simp only [wLoudE, wLoud, wSoft, Sum.elim_inl, Sum.elim_inr, le_refl]
      cases isQ q <;> simp; split_ifs <;> simp
  rw [real_eq_law (Lk := Lk)]
  refine online_calm (pre := accepted P) (Good := Good r fun _ => True) (rel := fun _ => True)
    (d := fun x => cool x * rt (2 * mC Lk εm s) + wU isH x * rt (2 * mH D s) + noProg x * 1)
    (fun e => insens_extOf e.1 e.2)
    (fun e L db h hg => hK _ _ (test_extOf hp h.2 (fun q o e => view_of_get (h.1 q o e) db) hg))
    (fun _ h => absurd trivial h) (fun x e => ?_) (fun q e => ?_)
    (fun _ => by simp [cool, wSoft, wU, noProg]) (skip_marked c) c1
    ((((d2.costE (rt (2 * mC Lk εm s))).add (d3.costE (rt (2 * mH D s)))).add (d4.costE 1)).mono (fun x => by cases x <;> simp)
      (by simp [dlAt, s])) d5 d6 c3 c4 (tri_toG _ _) (good_empty _) hv
  · simpa only [cool, e, if_true, dev] using step_dev hp hε hq _ s x
  · rcases q with _ | _ | _ <;> cases e
    exact ⟨cap_stream hp hε hq _ _ _, fun o e => good_quiet e⟩

end Nizk

namespace Nizk
open Quantum
open Sylvanite.Comp hiding pure
variable {St Ctx Tab Wit Mask Coins Msg Part Leaf X D Q₂ Y : Type} {R₂ : Q₂ → Type}
  {RY : Y → Type} [Fintype X] [Nonempty X] [Fintype D] [Inhabited D] [DecidableEq D]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] {ε : ℕ → ℝ≥0∞} {a : ℕ}
  [DecidableEq (QL St Msg Leaf D D)] [Fintype Coins] [Nonempty Coins]
  {P : Iop (St × Ctx) Tab Coins Msg Part Leaf X} {Rel : St × Ctx → Tab → Prop}
  {tab : St → Ctx → Wit → Mask → Tab}

theorem Iop.toSys_calm {l g εm} (r : Rbr P Rel ε a) (hp : PosOk P.grind P.pos P.logN l g)
    (hε : ∀ i < P.n, ε i ≤ εm) (hq : epsQuery (2 ^ P.logN) l a g ≤ εm) (pn pl)
    {wit : St → Ctx → Tab → Wit} {test : St → Ctx → Wit → Bool}
    (hw : ∀ st ctx W, Rel (st, ctx) W → test st ctx (wit st ctx W)) :
    (r.qext (D := D) tab pn pl wit test R₂ Y RY).Calm warm (passes P.grind) (2 * P.n + 1)
      (dlCalm D D εm (2 * P.n + 1) (2 * P.n + l * (P.logN + 1) + 3))
      (cmOf D (2 * P.n + l * (P.logN + 1) + 3)) := by
  intro ctx M α σ A N j T n hN hj hT hn k s L E
  classical
  let _ : DecidableEq (Q St Msg Leaf D) := (P.toSys D tab).decQ
  have _ : ∀ q, Nonempty (SumR (Ans St Msg Leaf D X) R₂ q) := fun q => by
    cases q <;> infer_instance
  let r' := r.comap fun s => (s, ctx s)
  let K : Rules St Tab Leaf D := ⟨pn, pl, fun st W => test st (ctx st) (wit st (ctx st) W)⟩
  let v : α × σ → ℝ≥0∞ := fun a => if E a then 1 else 0
  have hv : ∀ a, v a ≤ 1 := fun a => by simp only [v]; split_ifs <;> simp
  have e₁ : (P.toSys D tab).serveV ctx k = serveTwo (ver (P.comap fun s => (s, ctx s))) k := by
    funext x s; rcases x with _ | _ | _ <;> rfl
  have e₂ : (fun x t => ((P.toSys D tab).verdict x).sim
      ((r.qext (D := D) tab pn pl wit test R₂ Y RY).step ctx (M := M)) t) = fun x t =>
      (fun o => (toVerdict x o.1, o.2)) <$>
        (r.qext (D := D) tab pn pl wit test R₂ Y RY).step ctx (M := M) x t := by
    funext x t
    rcases x with _ | _ | _ | _ <;> simp only [ProofSys.verdict, sim_ask, sim_map]
    all_goals first | rfl | exact (bind_pure' _).symm
  have m₂ := mean_out ((den (fun q => ask (R := SumR R₂ RY) (.inl q)) (Comp.sim (fun x t =>
      (fun o => (toVerdict x o.1, o.2)) <$> xstep (Lk := D) (M := M) r' K (fun st => wit st (ctx st)) x t)
      A ([], true))).sim (ProofSys.serve₂ k) s)
    (g := fun o => if o.1.2.2 then v (o.1.1, o.2) else 0) (fun o => by split_ifs <;> simp [hv]) L
  rw [Sylvanite.out, ex_map] at m₂
  have m₃ : ∀ c, Mean (R := R₂) (fun _ => c) c := fun c => by
    simp only [Mean, ex_const]; exact tendsto_const_nhds
  have key := (mean_right ((den (fun q => ask (R := SumR _ (SumR (fun _ => Bool) RY)) (.inl q)) A).sim
      (serveTwo (ver (P.comap fun s => (s, ctx s))) k) s) hv L).rt_le
    (ε := cmOf D (2 * P.n + l * (P.logN + 1) + 3) T n) (m₂.add (m₃
      (dlCalm D D εm (2 * P.n + 1) (2 * P.n + l * (P.logN + 1) + 3) N j T n ^ 2))) fun H => by
    generalize L.overlay H = H
    erw [out_fixC]
    refine (online_link_calm (Lk := D) (r := r') (K := K) hp hε hq (fun st W h => hw _ _ _ h)
      (T := T) (n := n) (Cost.sim (fun x s => ?_) hT s) (Cost.sim (fun x s => ?_) hn s)
      (Cost.sim (fun x s => ?_) hN s) (Owes.sim (fun x s t => ?_) hj s) hv).trans ?_
    iterate 3
      rcases x with (I | q) | (q | q) | v | y <;>
        first | exact (Cost.ask _).map _ | exact .pure _ _ | exact .coin _ _
    · rcases x with (I | q) | (q | q) | v | y <;> first | exact fun _ => le_rfl | exact le_rfl
    refine add_le_add (rt_mono (add_le_add_left ?_ _)) le_rfl
    rw [eval_sim, ex_den]
    exact guard_le_run r' K _ (fun q s => by simp [ProofSys.serve₂, PMF.pure_map])
      (fun q s => by simp [ProofSys.serve₂, PMF.pure_map]) (fun y s => rfl) A v s [] _
  rw [pr_eq_ex, pr_eq_ex, sim_subst, e₁, e₂]
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · congr
  · congr 3
    refine congrArg (Ex _) (funext fun o => ?_)
    by_cases h : o.1.1.2.2 <;> simp [h, Rbr.qext, v]

end Nizk
end Sylvanite
