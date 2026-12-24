import Sylvanite.Proof.Math.Quantum.ThinParts
/-! Once the rest of the oracle is fixed, the links do nothing. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Quantum Quantum.Piece
open Sylvanite.Comp hiding pure
variable {St Tab Wit Coins Msg Part Leaf X D Lk Q₂ Y α σ : Type} {R₂ : Q₂ → Type}
  {RY : Y → Type} [Fintype X] [Nonempty X] [Fintype D] [Inhabited D] [DecidableEq D]
  [Fintype Lk] [DecidableEq Lk] [Inhabited Lk] [DecidableEq (QL St Msg Leaf D Lk)]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  [DecidableEq (Q St Msg Leaf D)] [DecidableEq (Tree Leaf D)]
  {M : Reg (Q St Msg Leaf D ⊕ Q₂)} {DT : Finset (Tree Leaf D)}
  {P : Iop St Tab Coins Msg Part Leaf X} {Rel : St → Tab → Prop}
  {ε : ℕ → ℝ≥0∞} {a : ℕ} (r : Rbr P Rel ε a) (K : Rules St Tab Leaf D) (wit : St → Tab → Wit)

/-! ### The challenges in the verifier's record -/

section Record
variable (H : ∀ q, Ans St Msg Leaf D X q)

/-- Entries outside the tree are those of `H`. -/
def Cons (l : NLog St Msg Leaf D X) : Prop := ∀ q u, treeOf q = none → l.get q = some u → u = H q
def Keeps (l l' : NLog St Msg Leaf D X) : Prop := ∀ q, l.get q ≠ none → l'.get q ≠ none

variable {H}

theorem keeps_cons (l : NLog St Msg Leaf D X) (q u) : Keeps l (⟨q, u⟩ :: l) := fun x hx => by
  by_cases e : x = q
  · subst e; simp
  · rwa [Log.get_cons_ne e]

theorem Cons.cons {l} (h : Cons H l) {q u} (e : treeOf q = none → u = H q) :
    Cons H (⟨q, u⟩ :: l) := fun x v hx hv => by
  by_cases e' : x = q
  · subst e'; rw [Log.get_cons_self] at hv; cases hv; exact e hx
  · exact h x v hx ((Log.get_cons_ne e' ..).symm.trans hv)

theorem ends_logger {γ} (p : Comp _ (Ans St Msg Leaf D X) γ) {l} (h : Cons H l) :
    ((p.sim logger l).subst (treeAt H)).Ends fun o => Cons H o.2 ∧ Keeps l o.2 := by
  induction p generalizing l with
  | pure a => exact .pure _ ⟨h, fun _ h => h⟩
  | sample p k ih => exact .sample _ _ fun b => ih b h
  | query q k ih =>
    have : (treeAt H q).Ends fun u => treeOf q = none → u = H q := by
      cases e : treeOf q with
      | none => rw [treeAt_out e]; exact .pure _ fun _ => rfl
      | some t => exact (Ends.triv _).mono fun _ _ => nofun
    exact this.bind fun u hu => (ih u (h.cons hu)).mono fun o ho =>
      ⟨ho.1, fun x hx => ho.2 x (keeps_cons l q u x hx)⟩

variable (H) in
/-- `c` reads nothing in the tree and returns `a`. -/
def Free {γ} (c : Comp _ (Ans St Msg Leaf D X) γ) (a : γ) : Prop :=
  ∀ l, Cons H l → ∃ l', (c.sim logger l).subst (treeAt H) = pure (a, l') ∧ Cons H l' ∧ Keeps l l' ∧
    ∀ lg, Cons H lg → Keeps l' lg → lg.evalLog c = some a

theorem Free.pure {γ} (a : γ) : Free H (pure a) a := fun l h => ⟨l, rfl, h, fun _ h => h, fun _ _ _ => rfl⟩

theorem Free.bind {γ δ} {c : Comp _ (Ans St Msg Leaf D X) γ} {f : γ → Comp _ _ δ} {a b}
    (h : Free H c a) (hf : Free H (f a) b) : Free H (c >>= f) b := fun l hl => by
  obtain ⟨l₁, e₁, c₁, k₁, v₁⟩ := h l hl
  obtain ⟨l₂, e₂, c₂, k₂, v₂⟩ := hf l₁ c₁
  refine ⟨l₂, by rw [sim_bind, subst_bind, e₁]; exact e₂, c₂, fun x h => k₂ x (k₁ x h), fun lg c k => ?_⟩
  exact ((simLog lg).bind (v₁ lg c fun x h => k x (k₂ x h)) fun _ => rfl).trans (v₂ lg c k)

theorem Free.ask {q : Q St Msg Leaf D} (h : treeOf q = none) : Free H (ask q) (H q) := fun l hl => by
  refine ⟨⟨q, H q⟩ :: l, ?_, hl.cons fun _ => rfl, keeps_cons l _ _, fun lg c k => ?_⟩
  · show (treeAt H q).bind _ = _
    rw [treeAt_out h]; rfl
  · obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 (k q (by simp))
    show (lg.get q).bind _ = _
    rw [e, c q u h e]; rfl

end Record

/-- The first part of the verifier. -/
def chainM {m : Type → Type*} [Monad m] (O : Oracle m St Msg Leaf D X) (st : St)
    (π : Proof Msg Part D) : m (D × List X) := do
  let h₀ ← O.hash (.init st)
  let h₁ ← O.hash (.root h₀ π.rt)
  Iop.replay O h₁ [] π.msgs

abbrev idO (H : ∀ q, Ans St Msg Leaf D X q) : Oracle Id St Msg Leaf D X :=
  ⟨fun q => H (.inl q), fun q => H (.inr q)⟩

theorem free_chain (H : ∀ q, AL St Msg Leaf D X Lk q) (st) (π : Proof Msg Part D) :
    Free H (chainM (Oracle.link romOracle) st π) (chainM (idO (shown H)) st π) := by
  suffices ∀ ms h xs, Free H (Iop.replay (Oracle.link romOracle) h xs ms)
      (Iop.replay (idO (shown H)) h xs ms) from
    (Free.ask (q := .inl (.init st)) rfl).bind ((Free.ask (q := .inl (.root _ _)) rfl).bind (this _ _ _))
  intro ms
  induction ms with
  | nil => exact fun _ _ => Free.pure (H := H) _
  | cons m ms ih =>
    exact fun h xs => ((Free.ask (q := .inr _) rfl).bind (Free.pure (H := H) _)).bind
      (((Free.ask (q := .inr _) rfl).bind (Free.ask (q := .inl (.absorb ..)) rfl)).bind (ih _ _))

theorem ends_verL (H : ∀ q, AL St Msg Leaf D X Lk q) (v : St × Proof Msg Part D) :
    (((verL Lk P v).sim logger []).subst (treeAt H)).Ends fun o => o.1 = true →
      chals (logOracle o.2).link v.1 v.2 = chalsM (idO (shown H)) v.1 v.2 := by
  unfold verL
  split
  swap; · exact .pure _ nofun
  obtain ⟨rest, e⟩ : ∃ rest, P.verify (Oracle.link (romOracle (X := X × Lk) (Msg := Lk × Msg))) v.1 v.2 =
      chainM (Oracle.link romOracle) v.1 v.2 >>= rest :=
    ⟨_, by simp only [Iop.verify, chainM, bind_assoc]; rfl⟩
  obtain ⟨l, e₁, c, -, k⟩ := free_chain H v.1 v.2 [] nofun
  rw [e, sim_bind, subst_bind, e₁]
  refine (ends_logger _ c).mono fun o ho _ => ?_
  have h := link_rel (rel_log o.2)
  have : o.2.evalLog (chainM (Oracle.link romOracle) v.1 v.2) = chainM (logOracle o.2).link v.1 v.2 :=
    (simLog o.2).bind (h.hash _) fun _ => (simLog o.2).bind (h.hash _) fun _ => h.replay ..
  rw [k _ ho.1 ho.2] at this
  exact congrArg (fun o => (o.map Prod.snd).getD []) this.symm

theorem bind_congr_ends {Z β γ : Type} {RZ : Z → Type} {c : Comp Z RZ β} {E : β → Prop}
    (hc : c.Ends E) {f g : β → Comp Z RZ γ} (h : ∀ a, E a → f a = g a) : c >>= f = c >>= g := by
  induction hc with
  | pure a ha => exact h a ha
  | query q k _ ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k _ ih => exact congrArg (Comp.sample p) (funext ih)

theorem linkQ_treeAt (H : ∀ q, AL St Msg Leaf D X Lk q) (q) :
    (linkQ q).subst (treeAt H) = treeAt (shown H) q := by
  rcases q with (_ | _ | _ | ⟨i, _⟩ | ⟨i, _⟩) | _
  case inl.leaf | inl.node =>
    refine (subst_ask ..).trans ?_
    by_cases h : i < 2 ^ 32 <;> simp only [treeAt, treeOf, h, dite_true, dite_false] <;> rfl
  all_goals rfl

/-! ### The empty link -/

variable (Lk) in
noncomputable def unl {M : Reg (Q St Msg Leaf D ⊕ Q₂)} (φ : Vec (Bas (TreeR Leaf D) (treeReg M DT))) :
    Vec (Bas (TreeR Leaf D) (reg (linkReg Lk M.left) DT)) :=
  fun b => if b.1.2 = none then φ (b.1.1, b.2) else 0

variable {φ : Vec (Bas (TreeR Leaf D) (treeReg M DT))} {L : Log _ (TreeR Leaf D)}

theorem swap_unl (x) : swap (M := reg (linkReg Lk M.left) DT) x (unl Lk φ) =
    unl Lk (swap (M := treeReg M DT) x φ) := by
  funext b; by_cases h : b.1.2 = none <;> simp [swap_apply, unl, h]

theorem take_unl (x u) : take (M := reg (linkReg Lk M.left) DT) x u (unl Lk φ) =
    unl Lk (take (M := treeReg M DT) x u φ) := by
  funext b; by_cases h : b.1.2 = none <;> simp [take_apply, unl, h]

theorem nsq_unl : nsq (unl Lk φ) = nsq φ := by
  simp only [nsq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single none] <;> simp +contextual [unl]

theorem start_unl : start _ _ = unl Lk (start (TreeR Leaf D) (treeReg M DT)) := by
  funext b
  by_cases h : b.1.2 = none <;> by_cases h' : b.2 = fun _ => none <;> simp [start, unl, h, h']

theorem wp_reads_unl {β γ} (p : Comp _ (TreeR Leaf D) γ) (F) :
    wp ((readsX (β := β) p).sim coX L) F (unl Lk φ) =
      wp ((readsX (β := β) p).sim coX L) (fun o ψ => F o (unl Lk ψ)) φ := by
  induction p generalizing L φ with
  | pure a => rfl
  | sample p k ih => exact ex_congr _ fun b _ => ih b
  | query t k ih =>
    refine (wp_sim_query ..).trans (Eq.trans ?_ (wp_sim_query ..).symm)
    show wp (cread t L) _ _ = wp (cread t L) _ _
    cases e : L.get t with
    | some u => rw [cread_of_some e, cread_of_some e]; exact ih u
    | none =>
      by_cases h : t ∈ DT
      · rw [wp_cread_in (M := reg _ DT) ⟨t, h⟩ e, wp_cread_in (M := treeReg M DT) ⟨t, h⟩ e]
        exact Finset.sum_congr rfl fun u _ => by rw [swap_unl, take_unl]; exact ih u
      · rw [wp_cread_out (M := reg _ DT) h e, wp_cread_out (M := treeReg M DT) h e]
        exact ex_congr _ fun u _ => ih u

theorem shown_withTree (G) (H : ∀ q, AL St Msg Leaf D X Lk q) :
    shown (withTree G H) = withTree G (shown H) := by
  funext q; rcases q with (_ | _ | _ | _ | _) | _ <;> rfl

theorem onW_unl (I : Instr M.W) (j) :
    onW (M := reg (linkReg Lk M.left) DT) ((I.first _).K j) (unl Lk φ) =
      unl Lk (onW (M := treeReg M DT) (I.K j) φ) := by
  funext b
  have := I.first_mulVec j (fun w : M.W × Option Lk => unl Lk φ (w, b.2)) b.1
  refine this.trans ?_
  by_cases h : b.1.2 = none <;> simp [unl, onW, h]

theorem proj_unl (p : Db (TreeR Leaf D) (treeReg M DT) → Prop) :
    proj (fun b => p b.2) (unl Lk φ) = unl Lk (proj (fun b => p b.2) φ) := by
  classical
  funext b; simp only [proj_apply, unl]; split_ifs <;> rfl

section Generic
variable {T : Type} {RT : T → Type} [DecidableEq T] [∀ t, Fintype (RT t)] [∀ t, Nonempty (RT t)]
  {N : Reg T} {L : Log T RT} {q q' : Query RT N} (h : ∀ w, q.at' w = none)
include h

theorem cquery_blind (G ψ) : cquery L q ψ = fun b => ψ ((q.σ G).symm b.1, b.2) := by
  funext b
  rw [cquery_of_none (by simp [Option.eq_none_iff_forall_ne_some, target_eq_some, h]), ctrl_apply, src,
    q.reads_symm (H' := G) fun c e => by simp [h] at e]

theorem swapAt_blind (h' : ∀ G w, q'.at' (q.σ G w) = q'.at' w) (ψ) :
    swapAt L q' (cquery L q ψ) = cquery L q (swapAt L q' ψ) := by
  have G : ∀ t, RT t := fun _ => Classical.arbitrary _
  funext b
  have : target L q' ((q.σ G).symm b.1) = target L q' b.1 :=
    target_congr (by rw [← h' G, Equiv.apply_symm_apply]) fun _ _ => rfl
  simp only [cquery_blind h G]
  cases e : target L q' b.1 with
  | none => rw [swapAt_of_none e, swapAt_of_none (b := (_, b.2)) (this.trans e)]
  | some x => rw [swapAt_of_some e, swapAt_of_some (b := (_, b.2)) (this.trans e)]; rfl

end Generic

theorem cquery_unl (hD : TreeDom M DT) (q : Query (SumR (Ans St Msg Leaf D X) R₂) M)
    (H₂ : ∀ q, R₂ q) (H : ∀ q, AL St Msg Leaf D X Lk q) :
    cquery L (Piece.query _ (link_dom hD) (step₃ (q.left H₂)) H)
      (cquery L (Piece.query _ (link_dom hD) (step₂ (q.left H₂)) H)
        (cquery L (Piece.query _ (link_dom hD) (step₁ (q.left H₂)) H) (unl Lk φ))) =
    unl Lk (cquery L (treeQuery hD q (shown H) H₂) φ) := by
  set q₁ := Piece.query _ (link_dom hD) (step₁ (Lk := Lk) (q.left H₂)) H
  set q₂ := Piece.query _ (link_dom hD) (step₂ (Lk := Lk) (q.left H₂)) H
  set q₃ := Piece.query _ (link_dom hD) (step₃ (Lk := Lk) (q.left H₂)) H
  set q' := treeQuery hD q (shown H) H₂
  have a₁ : ∀ w, q₁.at' w = none := fun w => by
    simp only [q₁, Piece.query, step₁]
    split
    · rfl
    · cases needs _ <;> rfl
  have a₃ : ∀ w, q₃.at' w = none := fun w => by
    simp only [q₃, Piece.query, step₃]
    cases needs _ <;> rfl
  have a₂ : ∀ w, q₂.at' w = q'.at' w.1 := fun w => by
    show ((step₂ (q.left H₂)).at' w).bind treeOf = ((q.left H₂).at' w.1).bind treeOf
    simp only [step₂]
    rcases (q.left H₂).at' w.1 with _ | (_ | _ | _ | _ | _) | _ <;> rfl
  have k₁ : ∀ G w, q₂.at' (q₁.σ G w) = q₂.at' w := fun G w => by
    rw [a₂, a₂]
    exact congrArg (Option.bind · treeOf) ((q.left H₂).at_onB ..)
  have k₃ : ∀ G w, q₂.at' (q₃.σ G w) = q₂.at' w := fun G w => by rw [a₂, a₂]; rfl
  have sw : ∀ φ, swapAt L q₂ (unl Lk φ) = unl Lk (swapAt L q' φ) := fun φ => by
    funext b
    have : target L q₂ b.1 = target L q' b.1.1 := Option.ext fun x => by
      rw [target_eq_some, target_eq_some, a₂]
    cases e : target L q' b.1.1 with
    | none =>
      rw [swapAt_of_none (this.trans e), unl, unl,
        swapAt_of_none (M := treeReg M DT) (b := (b.1.1, b.2)) e]
    | some x =>
      rw [swapAt_of_some (this.trans e), swap_unl, unl, unl,
        swapAt_of_some (M := treeReg M DT) (b := (b.1.1, b.2)) e]
  rw [cquery_eq (q := q₂), cquery_eq (q := q'), ← swapAt_blind a₃ k₃, swapAt_blind a₁ k₁, sw φ,
    ← sw (ctrl L q' _)]
  congr 1
  generalize swapAt L q' φ = φ
  funext b
  have := congrFun (perm_noLink (M := M.left)
    (e := ((q₁.σ (view L b.2).total).trans (q₂.σ (view L b.2).total)).trans (q₃.σ (view L b.2).total))
    (e' := q'.σ (view L b.2).total) (fun w => (steps (q.left H₂) _ w).trans (by
      rw [show (treePiece St (Lk × Msg) Leaf (X × Lk) D).join = withTree from rfl, shown_withTree]; rfl))
    fun w => φ (w, b.2)) b.1
  rw [cquery_blind a₃ (view L b.2).total, cquery_blind a₁ (view L b.2).total]
  exact this

theorem wp_lgame (hD : TreeDom M DT) (H₂ : ∀ q, R₂ q) (g : ∀ y, σ → PMF (RY y × σ))
    (H : ∀ q, AL St Msg Leaf D X Lk q) (x s F) :
    wp ((lgame r K wit hD H₂ g H x s).sim coX L) F (unl Lk φ) =
      wp ((tgame r K wit hD (shown H) H₂ g x s).sim coX L) (fun o ψ => F o (unl Lk ψ)) φ := by
  rcases x with (I | q) | (q | q) | v | y
  · exact Finset.sum_congr rfl fun j _ => congrArg (F _) (onW_unl I j)
  · simp only [lgame, tgame, wp_sim_map, wp_sim_bind, callX, sim_ask, coX, co, wp_map, wp_apply]
    rw [cquery_unl]
  · simp only [lgame, tgame, wp_sim_map, linkQ_treeAt, wp_reads_unl]
  · rfl
  · have e : ∀ {γ} (f : Bool → List X → GameX (TreeR Leaf D) (reg (linkReg Lk M.left) DT) Tab γ),
        (∀ xs xs', f false xs = f false xs') →
        (readsX (((verL Lk P v).sim logger []).subst (treeAt H)) >>= fun o =>
          f o.1 (chals (logOracle o.2).link v.1 v.2)) =
        readsX ((ver P v).subst (treeAt (shown H))) >>= fun b =>
          f b (chalsM (idO (shown H)) v.1 v.2) := fun f hf => by
      have h₁ := ends_verL (P := P) H v
      rw [bind_congr_ends (g := fun o => f o.1 (chalsM (idO (shown H)) v.1 v.2))
        (E := fun o => o.1 = true → chals (logOracle o.2).link v.1 v.2 = chalsM (idO (shown H)) v.1 v.2)]
      · conv_rhs => rw [← funext (linkQ_treeAt H), ← subst_subst, ver_link,
          ← fst_logger (verL Lk P v) [], subst_map, readsX, subst_map, map_def, bind_assoc']
        rfl
      · generalize ((verL Lk P v).sim logger []).subst (treeAt H) = c at h₁
        induction h₁ with
        | pure a ha => exact .pure _ ha
        | query _ _ _ ih => exact .query _ _ ih
        | sample _ _ _ ih => exact .sample _ _ ih
      · rintro ⟨_ | _, l⟩ h
        · exact hf ..
        · rw [h rfl]
    simp only [lgame, tgame]
    rw [e (fun b xs => if b then (fun w => (true, if K.test v.1 w then some w else none)) <$>
      callX (.inr (extT r K v xs)) else pure (false, none)) fun _ _ => rfl]
    simp only [wp_sim_map, wp_sim_bind, wp_reads_unl]
    refine congrArg (wp _ · φ) (funext fun o => funext fun ψ => ?_)
    rcases o with ⟨_ | _, L'⟩
    · rfl
    · simp only [if_true, wp_sim_map, callX, sim_ask, coX, wp_map, wp_cmeas]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← proj_unl fun db => extT r K v _ (view L' db) = i]
      by_cases h : K.test v.1 i <;> simp [h] <;> rfl
  · rfl

theorem xval_lgame (hD : TreeDom M DT) (H₂ : ∀ q, R₂ q) (g : ∀ y, σ → PMF (RY y × σ))
    (H : ∀ q, AL St Msg Leaf D X Lk q) (A : Comp (XQry M R₂ Part X Y) (XAns RY (Option Wit)) α)
    (s f) : xval (A.simE (lgame r K wit hD H₂ g H) s) f L (unl Lk φ) =
      xval (A.simE (tgame r K wit hD (shown H) H₂ g) s) f L φ := by
  induction A generalizing s L φ with
  | pure a => exact congrArg (f _ * ·) nsq_unl
  | sample p c ih => exact ex_congr _ fun b _ => ih b s
  | query x c ih =>
    refine (wp_sim_bind coX _ _ L _ _).trans ((wp_lgame ..).trans
      (Eq.trans (congrArg (wp _ · φ) ?_) (wp_sim_bind coX _ _ L _ φ).symm))
    funext o ψ
    rcases o with ⟨_ | a, L'⟩
    · exact congrArg (f _ * ·) nsq_unl
    · exact ih ..

end Sylvanite.Nizk
