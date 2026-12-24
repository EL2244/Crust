import Sylvanite.Proof.Math.Quantum.KRel
import Sylvanite.Proof.Math.Quantum.Multi
/-! A database inside a register with a second database is one database over both oracles. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q Ta Tb Q₂ β : Type} {Ra : Ta → Type} {Rb : Tb → Type} {M : Reg Q} {Da : Finset Ta}
  {Db' : Finset Tb} {D₂ : Finset Q₂} {Dm : Finset (Ta ⊕ Tb)} [DecidableEq Ta] [∀ q, Fintype (Ra q)] [∀ q, Nonempty (Ra q)]
  [DecidableEq Tb] [∀ q, Fintype (Rb q)] [∀ q, Nonempty (Rb q)] [DecidableEq (Ta ⊕ Tb)]
  [∀ q, Fintype (SumR Ra Rb q)] [∀ q, Nonempty (SumR Ra Rb q)]

variable (Ra M Da Db' D₂) in
/-- The register with the first database, querying the second oracle. -/
noncomputable abbrev regN : Reg Tb := ((M.on Da).withDb Ra D₂).on Db'
/-- `Dm` is made of `Da` and `Db`. -/
structure Splits (Dm : Finset (Ta ⊕ Tb)) (Da : Finset Ta) (Db : Finset Tb) : Prop where
  l : ∀ {x}, .inl x ∈ Dm ↔ x ∈ Da
  r : ∀ {y}, .inr y ∈ Dm ↔ y ∈ Db
variable (sp : Splits Dm Da Db')

@[reducible] def inA (x : (M.on Da).D) : (M.on Dm).D := ⟨.inl x.1, sp.l.2 x.2⟩
@[reducible] def inB (y : (regN Ra M Da Db' D₂).D) : (M.on Dm).D := ⟨.inr y.1, sp.r.2 y.2⟩
def dbA (db : Db (SumR Ra Rb) (M.on Dm)) : Db Ra (M.on Da) := fun x => db (inA sp x)
def dbB (db : Db (SumR Ra Rb) (M.on Dm)) : Db Rb (regN Ra M Da Db' D₂) := fun y => db (inB sp y)

/-- The vector on the joint database. -/
def unn (ψ : Vec (Bas Rb (regN Ra M Da Db' D₂))) : Vec (Bas (SumR Ra Rb) (M.on Dm)) :=
  fun b => ψ ((b.1, dbA sp b.2), dbB sp b.2)

/-- An operator on the inner register. -/
def inner (K : Lin (Bas Ra (M.on Da))) (ψ : Vec (Bas Rb (regN Ra M Da Db' D₂))) :
    Vec (Bas Rb (regN Ra M Da Db' D₂)) := fun b => K (fun a => ψ (a, b.2)) b.1

theorem onW_toMatrix (K : Lin (Bas Ra (M.on Da))) [i : DecidableEq (Bas Ra (M.on Da))]
    (ψ : Vec (Bas Rb (regN Ra M Da Db' D₂))) :
    onW (M := regN Ra M Da Db' D₂) (LinearMap.toMatrix' K) ψ = inner K ψ := by
  funext b
  have := congrFun (LinearMap.toMatrix'_mulVec K fun a => ψ (a, b.2)) b.1
  exact this

theorem vec_inl (x : Ta) (o : Option (Ra x)) : vec (R := SumR Ra Rb) (.inl x) o = vec x o := by
  cases o
  · rfl
  · simp only [vec]; congr!
theorem vec_inr (x : Tb) (o : Option (Rb x)) : vec (R := SumR Ra Rb) (.inr x) o = vec x o := by
  cases o
  · rfl
  · simp only [vec]; congr!

variable {sp} {db : Db (SumR Ra Rb) (M.on Dm)}
theorem dbA_A (x : (M.on Da).D) (o : Option (Ra x.1)) :
    dbA sp (update db (inA sp x) o) = update (dbA sp db) x o := by
  funext y
  by_cases h : y = x
  · subst h; exact (update_self (inA sp y) o db).trans (update_self y o (dbA sp db)).symm
  · have : inA sp y ≠ inA sp x := fun e => h (Subtype.ext (Sum.inl.inj (congrArg Subtype.val e)))
    exact (update_of_ne this o db).trans (update_of_ne h o (dbA sp db)).symm
theorem dbB_B (x : (regN Ra M Da Db' D₂).D) (o : Option (Rb x.1)) :
    dbB sp (update db (inB sp x) o) = update (dbB (D₂ := D₂) sp db) x o := by
  funext y
  by_cases h : y = x
  · subst h; exact (update_self (inB sp y) o db).trans (update_self y o (dbB sp db)).symm
  · have : inB sp y ≠ inB sp x := fun e => h (Subtype.ext (Sum.inr.inj (congrArg Subtype.val e)))
    exact (update_of_ne this o db).trans (update_of_ne h o (dbB sp db)).symm
theorem dbB_A (x : (M.on Da).D) (o) : dbB (D₂ := D₂) sp (update db (inA sp x) o) = dbB sp db := by
  funext y; exact update_of_ne (fun e => by cases congrArg Subtype.val e) ..
theorem dbA_B (x : (regN Ra M Da Db' D₂).D) (o) : dbA sp (update db (inB sp x) o) = dbA sp db := by
  funext y; exact update_of_ne (fun e => by cases congrArg Subtype.val e) ..

variable {ψ : Vec (Bas Rb (regN Ra M Da Db' D₂))}
theorem unn_A (b : Bas (SumR Ra Rb) (M.on Dm)) (x) (o : Option (Ra x.1)) :
    unn sp ψ (b.1, update b.2 (inA sp x) o) = ψ ((b.1, update (dbA sp b.2) x o), dbB sp b.2) :=
  congrArg ψ (Prod.ext (Prod.ext rfl (dbA_A x o)) (dbB_A x o))
theorem unn_B (b : Bas (SumR Ra Rb) (M.on Dm)) (x) (o : Option (Rb x.1)) :
    unn sp ψ (b.1, update b.2 (inB sp x) o) = ψ ((b.1, dbA sp b.2), update (dbB sp b.2) x o) :=
  congrArg ψ (Prod.ext (Prod.ext rfl (dbA_B x o)) (dbB_B x o))
theorem swap_A (x) : swap (inA sp x) (unn sp ψ) = unn sp (inner (swap x) ψ) := funext fun b =>
  congrArg (_ - ·) (congrArg₂ (· * ·) (vec_inl ..) (Finset.sum_congr (Finset.ext (by simp))
    fun o _ => congrArg₂ (· * ·) (vec_inl ..) (unn_A b x o)))
theorem swap_B (y) : swap (inB sp y) (unn sp ψ) = unn sp (swap y ψ) := funext fun b =>
  congrArg (_ - ·) (congrArg₂ (· * ·) (vec_inr ..) (Finset.sum_congr (Finset.ext (by simp))
    fun o _ => congrArg₂ (· * ·) (vec_inr ..) (unn_B b y o)))
theorem take_A (x r) : take (inA sp x) r (unn sp ψ) = unn sp (inner (take x r) ψ) := funext fun b =>
  congrArg (ite _ · _) (unn_A b x (some r))
theorem take_B (y r) : take (inB sp y) r (unn sp ψ) = unn sp (take y r ψ) := funext fun b =>
  congrArg (ite _ · _) (unn_B b y (some r))
theorem onW_unn (K) : onW (M := M.on Dm) K (unn sp ψ) = unn sp (inner (onW (M := M.on Da) K) ψ) := rfl
theorem db_empty : (db = fun _ => none) ↔
    (dbA sp db = fun _ => none) ∧ dbB (D₂ := D₂) sp db = fun _ => none := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => funext ?_⟩
  rintro ⟨x | x, hx⟩
  · exact congrFun h.1 ⟨x, sp.l.1 hx⟩
  · exact congrFun h.2 ⟨x, sp.r.1 hx⟩

theorem unn_start : unn sp (start Rb (regN Ra M Da Db' D₂)) = start _ (M.on Dm) := by
  funext b
  have e := db_empty (sp := sp) (D₂ := D₂) (db := b.2)
  by_cases h : b.2 = fun _ => none
  · exact ((if_pos (e.1 h).2).trans (if_pos (e.1 h).1)).trans (if_pos h).symm
  · refine Eq.trans ?_ (if_neg h).symm
    by_cases h' : dbB (D₂ := D₂) sp b.2 = fun _ => none
    · exact (if_pos h').trans (if_neg fun a => h (e.2 ⟨a, h'⟩))
    · exact if_neg h'

variable (sp) in
/-- The joint database from its parts. -/
def dbE : Db (SumR Ra Rb) (M.on Dm) ≃ Db Ra (M.on Da) × Db Rb (regN Ra M Da Db' D₂) where
  toFun db := (dbA sp db, dbB sp db)
  invFun p
    | ⟨.inl x, h⟩ => p.1 ⟨x, sp.l.1 h⟩
    | ⟨.inr x, h⟩ => p.2 ⟨x, sp.r.1 h⟩
  left_inv db := by funext x; rcases x with ⟨x | x, h⟩ <;> rfl
  right_inv _ := rfl

theorem nsq_unn : nsq (unn sp ψ) = nsq ψ :=
  Fintype.sum_equiv (((Equiv.refl M.W).prodCongr (dbE (D₂ := D₂) sp)).trans (Equiv.prodAssoc ..).symm) _ _
    fun _ => rfl

/-- The joint table holds the two tables. -/
structure Both (La : Log Ta Ra) (Lb : Log Tb Rb) (L : Log (Ta ⊕ Tb) (SumR Ra Rb)) : Prop where
  l : ∀ x, L.get (.inl x) = La.get x
  r : ∀ y, L.get (.inr y) = Lb.get y

variable {La : Log Ta Ra} {Lb : Log Tb Rb} {L : Log (Ta ⊕ Tb) (SumR Ra Rb)}
theorem Both.nil : Both ([] : Log Ta Ra) ([] : Log Tb Rb) [] := ⟨fun _ => rfl, fun _ => rfl⟩
theorem Both.consA (h : Both La Lb L) (x r) : Both (⟨x, r⟩ :: La) Lb (⟨.inl x, r⟩ :: L) :=
  ⟨fun y => by
    by_cases e : y = x
    · subst e; rw [Log.get_cons_self, Log.get_cons_self]
    · rw [Log.get_cons_ne e, Log.get_cons_ne (fun e' => e (Sum.inl.inj e')), h.l],
   fun y => by rw [Log.get_cons_ne (by simp), h.r]⟩
theorem Both.consB (h : Both La Lb L) (x r) : Both La (⟨x, r⟩ :: Lb) (⟨.inr x, r⟩ :: L) :=
  ⟨fun y => by rw [Log.get_cons_ne (by simp), h.l], fun y => by
    by_cases e : y = x
    · subst e; rw [Log.get_cons_self, Log.get_cons_self]
    · rw [Log.get_cons_ne e, Log.get_cons_ne (fun e' => e (Sum.inr.inj e')), h.r]⟩

theorem Both.viewA (h : Both La Lb L) (x) : view L db (.inl x) = view La (dbA sp db) x := by
  simp only [view, h.l]
  by_cases e : x ∈ Da
  · rw [dif_pos (sp.l.2 e), dif_pos e]; rfl
  · rw [dif_neg (e <| sp.l.1 ·), dif_neg e]
theorem Both.viewB (h : Both La Lb L) (y) :
    view L db (.inr y) = view Lb (dbB (D₂ := D₂) sp db) y := by
  simp only [view, h.r]
  by_cases e : y ∈ Db'
  · rw [dif_pos (sp.r.2 e), dif_pos e]; rfl
  · rw [dif_neg (e <| sp.r.1 ·), dif_neg e]
theorem Both.total (h : Both La Lb L) : (view L db).total =
    joinH (view La (dbA sp db)).total (view Lb (dbB (D₂ := D₂) sp db)).total := by
  funext x; cases x
  exacts [congrArg (Option.getD · _) (h.viewA _), congrArg (Option.getD · _) (h.viewB _)]

/-- `q` reads where `qa` or `qb` reads, and acts as `qb` does with the first view. -/
structure Joint (La : Log Ta Ra) (qa : Query Ra (M.on Da)) (qb : Query Rb (regN Ra M Da Db' D₂))
    (q : Query (SumR Ra Rb) (M.on Dm)) : Prop where
  l : ∀ w da x, qa.at' w = some x → q.at' w = some (.inl x) ∧ qb.at' (w, da) = none
  r : ∀ w da, qa.at' w = none → q.at' w = (qb.at' (w, da)).map .inr
  σ : ∀ G w da, qb.σ G (w, da) = (q.σ (joinH (view La da).total G) w, da)

variable {qa : Query Ra (M.on Da)} {qb : Query Rb (regN Ra M Da Db' D₂)}
  {q : Query (SumR Ra Rb) (M.on Dm)}

theorem Joint.ctrl (j : Joint La qa qb q) (h : Both La Lb L) :
    ctrl L q (unn sp ψ) = unn sp (ctrl Lb qb ψ) := by
  funext b
  simp only [ctrl_apply, unn, src, h.total (sp := sp) (D₂ := D₂)]
  congr 2
  symm
  rw [Equiv.symm_apply_eq, j.σ, Equiv.apply_symm_apply]

theorem Joint.target (j : Joint La qa qb q) (h : Both La Lb L) (w : M.W) (da) :
    (∃ x, target La qa w = some x ∧ (∀ da, target Lb qb (w, da) = none) ∧
      target L q w = some (inA sp x)) ∨
    target La qa w = none ∧ target L q w = (target Lb qb (w, da)).map (inB sp) := by
  cases e : qa.at' w with
  | some x =>
    have nb : ∀ da, Quantum.target Lb qb (w, da) = none := fun da =>
      Option.eq_none_iff_forall_ne_some.2 fun y hy => by
        simpa [(j.l _ da _ e).2] using (target_eq_some.1 hy).1
    by_cases g : La.get x = none
    · exact .inl ⟨⟨x, qa.dom _ _ e⟩, target_eq_some.2 ⟨e, g⟩, nb,
        target_eq_some.2 ⟨(j.l _ da _ e).1, (h.l x).trans g⟩⟩
    · refine .inr ⟨Option.eq_none_iff_forall_ne_some.2 fun y hy => ?_, ?_⟩
      · obtain ⟨a, c⟩ := target_eq_some.1 hy
        rw [e] at a; cases a; exact g c
      · rw [nb]
        refine Option.eq_none_iff_forall_ne_some.2 fun y hy => ?_
        obtain ⟨a, c⟩ := target_eq_some.1 hy
        rw [(j.l _ da _ e).1] at a
        rw [← Option.some.inj a, h.l] at c; exact g c
  | none =>
    refine .inr ⟨Option.eq_none_iff_forall_ne_some.2 fun y hy => by
      simpa [e] using (target_eq_some.1 hy).1, ?_⟩
    have hq := j.r _ da e
    cases tb : Quantum.target Lb qb (w, da) with
    | some y =>
      obtain ⟨a, c⟩ := target_eq_some.1 tb
      exact target_eq_some.2 ⟨by rw [hq, a]; rfl, (h.r _).trans c⟩
    | none =>
      refine Option.eq_none_iff_forall_ne_some.2 fun y hy => ?_
      obtain ⟨a, c⟩ := target_eq_some.1 hy
      rw [hq] at a
      obtain ⟨z, hz, e'⟩ := Option.map_eq_some_iff.1 a
      rw [← e', h.r] at c
      have := (target_eq_some (L := Lb) (q := qb) (x := ⟨z, qb.dom _ _ hz⟩)).2 ⟨hz, c⟩
      rw [tb] at this; cases this

theorem swapAt_def {T : Type} {RT : T → Type} [DecidableEq T] [∀ q, Fintype (RT q)]
    [∀ q, Nonempty (RT q)] {N : Reg T} (L) (q : Query RT N) (φ b) :
    swapAt L q φ b = (target L q b.1).elim (φ b) fun x => swap x φ b := rfl

theorem Joint.swapAt (j : Joint La qa qb q) (h : Both La Lb L) :
    swapAt L q (unn sp ψ) = unn sp (inner (swapAt La qa) (swapAt Lb qb ψ)) ∧
    swapAt L q (unn sp ψ) = unn sp (swapAt Lb qb (inner (swapAt La qa) ψ)) := by
  constructor <;> funext b <;> rcases j.target h b.1 (dbA sp b.2) with ⟨x, ta, nb, t⟩ | ⟨ta, t⟩
  · rw [swapAt_of_some t, swap_A]
    simp only [unn, inner, swapAt_def La, ta, Option.elim]
    exact swap_congr fun o => by simp only [swapAt_def Lb, put, nb, Option.elim]
  · simp only [swapAt_def L, t, unn, inner, swapAt_def La, ta, Option.elim, swapAt_def Lb]
    cases Quantum.target Lb qb (b.1, dbA sp b.2) with
    | none => rfl
    | some y => exact congrFun (swap_B y) b
  · rw [swapAt_of_some t, swap_A]
    simp only [unn, inner, swapAt_def La, ta, Option.elim, swapAt_def Lb, nb]
  · simp only [swapAt_def L, t, unn, swapAt_def Lb]
    cases Quantum.target Lb qb (b.1, dbA sp b.2) with
    | none => simp only [inner, swapAt_def La, ta, Option.elim, Option.map, unn]
    | some y =>
      refine (congrFun (swap_B y) b).trans (swap_congr fun o => ?_)
      simp only [inner, swapAt_def La, put, ta, Option.elim]

/-- **A query between the two reflections of the inner database** is one query. -/
theorem Joint.cquery (j : Joint La qa qb q) (h : Both La Lb L) :
    unn sp (inner (Quantum.swapAt La qa) (cquery Lb qb (inner (Quantum.swapAt La qa) ψ))) =
      cquery L q (unn sp ψ) := by
  rw [cquery_eq, cquery_eq, (j.swapAt h).2, j.ctrl h, (j.swapAt h).1]

theorem inner_swapAt (ψ : Vec (Bas Rb (regN Ra M Da Db' D₂))) :
    inner (swapAt La qa) (inner (swapAt La qa) ψ) = ψ := by
  funext b; exact congrFun (swapAt_swapAt (L := La) (q := qa) fun a => ψ (a, b.2)) b.1

/-- `inner` as an operator. -/
def innerL (K : Lin (Bas Ra (M.on Da))) : Lin (Bas Rb (regN Ra M Da Db' D₂)) where
  toFun := inner K
  map_add' φ χ := funext fun b => congrFun (K.map_add (fun a => φ (a, b.2)) fun a => χ (a, b.2)) b.1
  map_smul' c φ := funext fun b => congrFun (K.map_smul c fun a => φ (a, b.2)) b.1

/-- A program of the inner register. -/
def liftK {α} (m : KProg (Bas Ra (M.on Da)) α) : KProg (Bas Rb (regN Ra M Da Db' D₂)) α :=
  m.subst fun K : Ins _ => .query ⟨K.1, fun j => innerL (K.2 j)⟩ .pure

theorem wp_liftK_measure {γ} [Fintype γ] (K : γ → Lin (Bas Ra (M.on Da))) (F) :
    wp (liftK (measure K)) F ψ = ∑ a, F a (inner (K a) ψ) := wp_measure (fun a => innerL (K a)) F ψ

theorem liftK_map {α γ} (f : α → γ) (m : KProg (Bas Ra (M.on Da)) α) :
    liftK (Rb := Rb) (Db' := Db') (D₂ := D₂) (f <$> m) = f <$> liftK m := Comp.subst_map ..

theorem krel_measure {B B' γ} [Fintype B] [Fintype B'] {e : Vec B → Vec B'} {i j : Fintype γ}
    {K : γ → Lin B} {K' : γ → Lin B'} (h : ∀ a ψ, e (K a ψ) = K' a (e ψ)) :
    KRel e Eq (@measure _ _ i K) (@measure _ _ j K') := by
  cases Subsingleton.elim i j; exact KRel.measure h

theorem krel_unif {B B' γ} [Fintype B] [Fintype B'] {e : Vec B → Vec B'} {i j : Fintype γ}
    [Nonempty γ] : KRel e Eq (Comp.coin (@PMF.uniformOfFintype γ i _))
      (Comp.coin (@PMF.uniformOfFintype γ j _)) := Subsingleton.elim i j ▸ KRel.coin _

theorem krel_peek (h : Both La Lb L) (x : Ta) :
    KRel (unn (D₂ := D₂) sp) (fun o o' => o.1 = o'.1 ∧ Both o.2 Lb o'.2)
      (liftK (cpeek (M := M.on Da) x La)) (cpeek (M := M.on Dm) (.inl x) L) := by
  unfold cpeek
  rw [h.l]
  cases La.get x with
  | some r => exact KRel.pure ⟨rfl, h⟩
  | none =>
    dsimp only
    rw [liftK_map]
    refine KRel.map (r := Eq) ?_ ?_
    swap
    · rintro (_ | r) _ rfl; exacts [⟨rfl, h⟩, ⟨rfl, h.consA _ _⟩]
    by_cases e : x ∈ Da
    · rw [dif_pos (show x ∈ (M.on Da).D from e), dif_pos (show .inl x ∈ (M.on Dm).D from sp.l.2 e)]
      refine krel_measure (K := fun a => innerL (readKraus (M := M.on Da) ⟨x, e⟩ a))
        (K' := readKraus (R := SumR Ra Rb) (inA sp ⟨x, e⟩)) fun a ψ => ?_
      cases a
      · exact (congrArg (proj _) (swap_A ⟨x, e⟩)).symm
      · exact ((congrArg (take _ _) (swap_A ⟨x, e⟩)).trans (take_A ..)).symm
    · rw [dif_neg (show x ∉ (M.on Da).D from e),
        dif_neg (show .inl x ∉ (M.on Dm).D from fun a => e (sp.l.1 a))]
      exact KRel.map (f := some) (f' := some) (r' := Eq) krel_unif fun _ _ h => congrArg _ h

theorem krel_read (h : Both La Lb L) (y : Tb) :
    KRel (unn (D₂ := D₂) sp) (fun o o' => o.1 = o'.1 ∧ Both La o.2 o'.2)
      (cread (M := regN Ra M Da Db' D₂) y Lb) (cread (M := M.on Dm) (.inr y) L) := by
  unfold cread
  rw [h.r]
  cases Lb.get y with
  | some r => exact KRel.pure ⟨rfl, h⟩
  | none =>
    refine KRel.map (r := Eq) ?_ (by rintro r _ rfl; exact ⟨rfl, h.consB _ _⟩)
    by_cases e : y ∈ Db'
    · rw [dif_pos (show y ∈ (regN Ra M Da Db' D₂).D from e),
        dif_pos (show .inr y ∈ (M.on Dm).D from sp.r.2 e)]
      exact krel_measure fun a ψ =>
        ((congrArg (take _ _) (swap_B ⟨y, e⟩)).trans (take_B ..)).symm
    · rw [dif_neg (show y ∉ (regN Ra M Da Db' D₂).D from e),
        dif_neg (show .inr y ∉ (M.on Dm).D from fun a => e (sp.r.1 a))]
      exact krel_unif

open Classical in
/-- A measurement whose outcomes are renamed by the injection `f`. -/
theorem wp_cmeas_inj {γ} {f : β → γ} (hf : Injective f) {ι} [Fintype ι] {g : ι → β}
    {g' : Part (SumR Ra Rb) → γ} {p : Db (SumR Ra Rb) (M.on Dm) → ι} (hp : Surjective p)
    (e : ∀ db, g' (view L db) = f (g (p db))) (F φ) :
    wp (cmeas g' L) F φ = ∑ i ∈ Finset.univ.image g, F (f i) (proj (fun b => g (p b.2) = i) φ) := by
  rw [wp_cmeas, show (Finset.univ.image fun db : Db (SumR Ra Rb) (M.on Dm) => g' (view L db)) =
    (Finset.univ.image g).image f from ?_, Finset.sum_image fun _ _ _ _ h => hf h]
  · exact Finset.sum_congr rfl fun i _ => by simp only [e, hf.eq_iff]
  · ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, e]
    exact ⟨fun ⟨db, h⟩ => ⟨_, ⟨_, rfl⟩, h⟩, fun ⟨_, ⟨i, rfl⟩, h⟩ => let ⟨db, a⟩ := hp i; ⟨db, a ▸ h⟩⟩

theorem krel_measA (h : Both La Lb L) {γ} {f : β → γ} (hf : Injective f) (g : Part Ra → β) :
    KRel (unn (D₂ := D₂) sp) (fun o o' => f o = o') (liftK (cmeas (M := M.on Da) g La))
      (cmeas (M := M.on Dm) (fun p => f (g fun x => p (.inl x))) L) := fun F F' hF ψ => by
  classical
  rw [wp_cmeas_inj hf (g := fun da => g (view La da)) (p := dbA sp)
    (fun da => ⟨(dbE (D₂ := D₂) sp).symm (da, fun _ => none), rfl⟩)
    fun db => congrArg (fun p => f (g p)) (funext h.viewA), cmeas, liftK_map, wp_map,
    wp_liftK_measure, ← Finset.sum_coe_sort (Finset.univ.image _)]
  exact Finset.sum_congr (by congr!) fun i _ => hF _ _ _ rfl

theorem krel_measB (h : Both La Lb L) {γ} {f : β → γ} (hf : Injective f) (g : Part Rb → β) :
    KRel (unn (D₂ := D₂) sp) (fun o o' => f o = o') (cmeas (M := regN Ra M Da Db' D₂) g Lb)
      (cmeas (M := M.on Dm) (fun p => f (g fun x => p (.inr x))) L) := fun F F' hF ψ => by
  classical
  rw [wp_cmeas_inj hf (g := fun da => g (view Lb da)) (p := dbB (D₂ := D₂) sp)
    (fun da => ⟨(dbE (D₂ := D₂) sp).symm (fun _ => none, da), rfl⟩)
    fun db => congrArg (fun p => f (g p)) (funext h.viewB), wp_cmeas]
  exact Finset.sum_congr (by congr!) fun i _ => hF _ _ _ rfl

end Sylvanite.Quantum
