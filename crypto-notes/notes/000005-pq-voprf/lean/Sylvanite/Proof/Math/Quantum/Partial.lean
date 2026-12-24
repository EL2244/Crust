import Sylvanite.Proof.Math.Quantum.Equiv
import Sylvanite.Proof.Math.Quantum.Window
import Sylvanite.Spec.Lemmas.Math.Quantum.Extract
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Extract
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Window
/-! Partial compression: a game whose measurements see only part of the oracle needs a database
for that part only. -/
open ENNReal Function Filter
set_option linter.unusedSectionVars false
namespace Sylvanite

section Mean
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem Mean.const (c : ℝ≥0∞) : Mean (R := R) (fun _ => c) c := by
  simp only [Mean, ex_const]; exact tendsto_const_nhds

theorem Mean.sum {ι : Type} (s : Finset ι) {f : ι → (∀ q, R q) → ℝ≥0∞} {v : ι → ℝ≥0∞}
    (h : ∀ i ∈ s, Mean (f i) (v i)) : Mean (fun H => ∑ i ∈ s, f i H) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Mean.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem Mean.ex {β : Type} (p : PMF β) {f : β → (∀ q, R q) → ℝ≥0∞} {v : β → ℝ≥0∞}
    (hf : ∀ b H, f b H ≤ 1) (h : ∀ b, Mean (f b) (v b)) :
    Mean (fun H => Ex p fun b => f b H) (Ex p v) := by
  simp only [Mean, Hidden.ex_comm (window R _) p]
  exact tendsto_ex p (fun _ _ => ex_le_of_le _ fun _ _ => hf ..) h

/-- A new entry may be drawn first. -/
theorem Mean.step {L : Log Q R} {q} (e : L.get q = none) {f : (∀ q, R q) → ℝ≥0∞}
    (hf : ∀ H, f H ≤ 1) {v : R q → ℝ≥0∞}
    (h : ∀ r, Mean (fun H => f (Log.overlay (⟨q, r⟩ :: L) H)) (v r)) :
    Mean (fun H => f (L.overlay H)) (Ex (unif R q) v) := by
  refine Tendsto.congr' ?_ (tendsto_ex (unif R q) (fun _ _ => ex_le_of_le _ fun _ _ => hf _) h)
  filter_upwards [eventually_ge_atTop {q}] with D hD
  rw [ex_window_update (Finset.singleton_subset_iff.1 hD)]
  exact ex_congr _ fun r _ => ex_congr _ fun H _ => by rw [Log.overlay_cons e]

end Mean

namespace Quantum
variable {Q T : Type} {R : Q → Type} {RT : T → Type}

/-- The inputs `ι t` of an oracle, seen as an oracle of their own. -/
structure Piece (RT : T → Type) (R : Q → Type) where
  ι : T → Q
  e : ∀ t, RT t ≃ R (ι t)
  dec : Q → Option T
  dec_iff : ∀ q t, dec q = some t ↔ ι t = q
  join : (∀ t, RT t) → (∀ q, R q) → ∀ q, R q
  join_in : ∀ G H t, join G H (ι t) = e t (G t)
  join_out : ∀ G H q, dec q = none → join G H q = H q

namespace Piece
variable (E : Piece RT R)

theorem dec_ι (t) : E.dec (E.ι t) = some t := (E.dec_iff ..).2 rfl
theorem inj {t t'} (h : E.ι t = E.ι t') : t = t' := by
  have := E.dec_ι t; rw [h, E.dec_ι] at this; exact (Option.some.inj this).symm
theorem cases (q) : E.dec q = none ∨ ∃ t, E.ι t = q := by
  cases h : E.dec q with
  | none => exact .inl rfl
  | some t => exact .inr ⟨t, (E.dec_iff ..).1 h⟩

def pull (p : Part R) : Part RT := fun t => (p (E.ι t)).map (E.e t).symm

/-- The same register with the inputs `DT`. -/
@[reducible] def reg (M : Reg Q) (DT : Finset T) : Reg T where
  W := M.W
  D := DT
  init := M.init

variable {M : Reg Q} {DT : Finset T} (hD : ∀ t, t ∈ DT ↔ E.ι t ∈ M.D)

/-- The query when the other inputs are answered by `H`. -/
def query (q : Query R M) (H : ∀ q, R q) : Query RT (reg M DT) where
  at' w := (q.at' w).bind E.dec
  σ G := q.σ (E.join G H)
  dom w t h := by
    obtain ⟨c, e, e'⟩ := Option.bind_eq_some_iff.1 h
    exact (hD t).2 ((E.dec_iff ..).1 e' ▸ q.dom w c e)
  reads G G' w h := q.reads _ _ w fun c e => by
    rcases E.cases c with h' | ⟨t, rfl⟩
    · rw [E.join_out _ _ _ h', E.join_out _ _ _ h']
    · rw [E.join_in, E.join_in, h t (by simp [e, E.dec_ι])]
  keeps G w := by rw [q.keeps]

variable {α β γ : Type}

/-- `c' H` is the game `c` with the other inputs answered by `H`. -/
inductive Parts : GameX R M β α → ((∀ q, R q) → GameX RT (reg M DT) β α) → Prop
  | pure (a) : Parts (.pure a) fun _ => .pure a
  | sample {δ : Type} (p : PMF δ) (k) (k' : δ → (∀ q, R q) → GameX RT (reg M DT) β α) : (∀ b, Parts (k b) (k' b)) →
      Parts (.sample p k) fun H => .sample p (k' · H)
  | act (I : Instr M.W) (k) (k' : Fin I.n → (∀ q, R q) → GameX RT (reg M DT) β α) : (∀ j, Parts (k j) (k' j)) →
      Parts (.query (.inl (.inl (.act I))) k) fun H => .query (.inl (.inl (.act (M := reg M DT) I))) (k' · H)
  | query (q k) (k' : Unit → (∀ q, R q) → GameX RT (reg M DT) β α) : Parts (k ()) (k' ()) → Parts (.query (.inl (.inl (.query q))) k)
      fun H => .query (.inl (.inl (.query (E.query hD q H)))) (k' · H)
  | askIn (t k) (k' : RT t → (∀ q, R q) → GameX RT (reg M DT) β α) : (∀ r, Parts (k (E.e t r)) (k' r)) →
      Parts (.query (.inl (.inr (.ask (E.ι t)))) k) fun H => .query (.inl (.inr (.ask t))) (k' · H)
  | askOut (q k) (k' : R q → (∀ q, R q) → GameX RT (reg M DT) β α) : E.dec q = none → (∀ r, Parts (k r) (k' r)) →
      Parts (.query (.inl (.inr (.ask q))) k) fun H => k' (H q) H
  | meas (g g' k) (k' : β → (∀ q, R q) → GameX RT (reg M DT) β α) : (∀ p, g p = g' (E.pull p)) → (∀ b, Parts (k b) (k' b)) →
      Parts (.query (.inr g) k) fun H => .query (.inr g') (k' · H)

variable {E hD}

theorem Parts.bind {c : GameX R M β α} {c'} (h : E.Parts hD c c') {f : α → GameX R M β γ}
    {f' : α → (∀ q, R q) → GameX RT (reg M DT) β γ}
    (hf : ∀ a, E.Parts hD (f a) (f' a)) : E.Parts hD (c >>= f) fun H => c' H >>= (f' · H) := by
  induction h with
  | pure a => exact hf a
  | sample p k k' _ ih => exact .sample p _ _ ih
  | act I k k' _ ih => exact .act I _ _ ih
  | query q k k' _ ih => exact .query q _ (fun u H => k' u H >>= (f' · H)) ih
  | askIn t k k' _ ih => exact .askIn t _ _ ih
  | askOut q k k' e _ ih => exact .askOut q _ (fun r H => k' r H >>= (f' · H)) e ih
  | meas g g' k k' e _ ih => exact .meas g g' _ _ e ih

theorem Parts.map {c : GameX R M β α} {c'} (h : E.Parts hD c c') (f : α → γ) :
    E.Parts hD (f <$> c) fun H => f <$> c' H := h.bind fun a => .pure (f a)

theorem Parts.congr {c : GameX R M β α} {c'} (hc : E.Parts hD c c') {H H'}
    (h : ∀ q, E.dec q = none → H q = H' q) : c' H = c' H' := by
  induction hc with
  | pure a => rfl
  | query q k k' _ ih =>
    have : ∀ G, E.join G H = E.join G H' := fun G => funext fun c => by
      rcases E.cases c with d | ⟨t, rfl⟩
      · rw [E.join_out _ _ _ d, E.join_out _ _ _ d, h c d]
      · rw [E.join_in, E.join_in]
    have e : E.query hD q H = E.query hD q H' := by
      unfold Piece.query; congr 1; exact funext fun G => by rw [this]
    show Comp.query _ _ = Comp.query _ _
    rw [e]
    exact congrArg _ (funext fun _ => ih)
  | askOut q k k' d _ ih => exact (ih _).trans (by rw [h q d])
  | sample _ _ _ _ ih => exact congrArg _ (funext ih)
  | act _ _ _ _ ih => exact congrArg _ (funext ih)
  | askIn _ _ _ _ ih => exact congrArg _ (funext ih)
  | meas _ _ _ _ _ _ ih => exact congrArg _ (funext ih)

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [DecidableEq T] [∀ t, Fintype (RT t)] [∀ t, Nonempty (RT t)]

variable (E hD) in
def dbOf (db : Db R M) : Db RT (reg M DT) := fun t =>
  (db ⟨E.ι t.1, (hD _).1 t.2⟩).map (E.e t.1).symm

variable (E) in
/-- The other registers are empty. -/
def Bare (db : Db R M) : Prop := ∀ y : M.D, E.dec y.1 = none → db y = none

open Classical in
variable (E hD) in
/-- A vector beside empty registers. -/
noncomputable def lift (φ : Vec (Bas RT (reg M DT))) : Vec (Bas R M) := fun b =>
  if E.Bare b.2 then φ (b.1, E.dbOf hD b.2) else 0

/-- The register of `t`. -/
abbrev up (t : (reg M DT).D) : M.D := ⟨E.ι t.1, (hD _).1 t.2⟩

theorem bare_update (t) (db : Db R M) (o) : E.Bare (update db (up (hD := hD) t) o) ↔ E.Bare db :=
  forall_congr' fun y => forall_congr' fun hy => by
    rw [update_of_ne]; rintro rfl; simp [E.dec_ι] at hy

theorem dbOf_update (t) (db : Db R M) (o) : E.dbOf hD (update db (up (hD := hD) t) o) =
    update (E.dbOf hD db) t (o.map (E.e t.1).symm) := by
  funext s
  by_cases h : s = t
  · subst h; simp [dbOf]
  · rw [update_of_ne h, dbOf, dbOf, update_of_ne fun e => h (Subtype.ext (E.inj (congrArg Subtype.val e)))]

theorem vec_e (t) (o : Option (R (E.ι t))) : vec (E.ι t) o = vec t (o.map (E.e t).symm) := by
  cases o
  · rfl
  · simp [vec, Fintype.card_congr (E.e t)]

theorem lift_put (φ t) (b : Bas R M) (o) : E.lift hD φ (put b (up (hD := hD) t) o) =
    open Classical in if E.Bare b.2 then
      φ (put (b.1, E.dbOf hD b.2) t (o.map (E.e t.1).symm)) else 0 := by
  simp only [lift, put, dbOf_update]; rw [bare_update]

theorem swap_lift (φ t) : swap (up (hD := hD) t) (E.lift hD φ) = E.lift hD (swap t φ) := by
  funext b
  rw [swap_apply]
  simp only [lift_put]
  by_cases h : E.Bare b.2
  · simp only [lift, h, if_true, swap_apply, vec_e]
    rw [← (E.e t.1).symm.optionCongr.sum_comp]; rfl
  · simp [lift, h]

theorem take_lift (φ t r) :
    take (up (hD := hD) t) (E.e t.1 r) (E.lift hD φ) = E.lift hD (take t r φ) := by
  funext b
  rw [take_apply, lift_put]
  by_cases h : E.Bare b.2
  · simp [lift, h, take_apply, dbOf]
  · simp [lift, h]

theorem onW_lift (φ K) : onW K (E.lift hD φ) = E.lift hD (onW (M := reg M DT) K φ) := by
  funext b; by_cases h : E.Bare b.2 <;> simp [lift, onW, h]

theorem lift_smul (a : ℂ) (φ) : E.lift hD (a • φ) = a • E.lift hD φ := by
  funext b; by_cases h : E.Bare b.2 <;> simp [lift, h]

theorem lift_empty (φ) {x : M.D} (hx : E.dec x.1 = none) (b : Bas R M) (hb : b.2 x ≠ none) :
    E.lift hD φ b = 0 := if_neg fun h => hb (h x hx)

theorem bij : Bijective fun db : {db : Db R M // E.Bare db} => E.dbOf hD db.1 := by
  refine ⟨fun a b h => Subtype.ext (funext fun y => ?_), fun d => ?_⟩
  · rcases E.cases y.1 with e | ⟨t, e⟩
    · rw [a.2 y e, b.2 y e]
    · obtain ⟨y, hy⟩ := y
      subst e
      exact Option.map_injective (E.e t).symm.injective (congrFun h ⟨t, (hD t).2 hy⟩)
  · classical
    have : ∀ y : M.D, ∃ o : Option (R y.1), (E.dec y.1 = none → o = none) ∧
        ∀ t (e : y = up (hD := hD) t), HEq o ((d t).map (E.e t.1)) := by
      rintro ⟨y, hy⟩
      rcases E.cases y with e | ⟨t, rfl⟩
      · refine ⟨none, fun _ => rfl, fun t e' => ?_⟩
        cases e'; simp [E.dec_ι] at e
      · refine ⟨(d ⟨t, (hD t).2 hy⟩).map (E.e t), by simp [E.dec_ι], fun s e' => ?_⟩
        obtain rfl : s = ⟨t, (hD t).2 hy⟩ := Subtype.ext (E.inj (congrArg Subtype.val e')).symm
        rfl
    choose db h₁ h₂ using this
    refine ⟨⟨db, h₁⟩, funext fun t => ?_⟩
    simp [dbOf, eq_of_heq (h₂ _ t rfl)]

theorem nsq_lift (φ) : nsq (E.lift hD φ) = nsq φ := by
  classical
  simp only [nsq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← (bij (E := E) (hD := hD)).sum_comp, ← Finset.sum_filter_of_ne (p := E.Bare)
    (fun db _ h => by_contra fun e => h (by simp [lift, e])), Finset.sum_subtype (p := E.Bare) _ (by simp)]
  exact Finset.sum_congr rfl fun db _ => by simp [lift, db.2]

theorem lift_start : E.lift hD (start RT (reg M DT)) = start R M := by
  funext b
  by_cases h : b.2 = fun _ => none
  · have : E.Bare (M := M) fun _ => none := fun y _ => rfl
    simp [lift, start, this, h, show E.dbOf hD (fun _ => none) = fun _ => none from rfl]
  · simp only [lift, start, h, if_false]
    split_ifs with h₁ h₂
    · exact absurd (congrArg Subtype.val ((bij (E := E) (hD := hD)).1
        (a₁ := ⟨_, h₁⟩) (a₂ := ⟨fun _ => none, fun _ _ => rfl⟩) h₂)) h
    all_goals rfl

variable (E) in
/-- The tables agree on the piece. -/
def Agree (L : Log Q R) (LT : Log T RT) : Prop := ∀ t, L.get (E.ι t) = (LT.get t).map (E.e t)

variable {L : Log Q R} {LT : Log T RT}

theorem Agree.out (h : E.Agree L LT) {q} (e : E.dec q = none) (r) : E.Agree (⟨q, r⟩ :: L) LT :=
  fun t => (Log.get_cons_ne (by rintro rfl; simp [E.dec_ι] at e) ..).trans (h t)

theorem Agree.cons (h : E.Agree L LT) (t r) : E.Agree (⟨E.ι t, E.e t r⟩ :: L) (⟨t, r⟩ :: LT) :=
  fun s => by
    by_cases e : s = t
    · subst e; simp
    · rw [Log.get_cons_ne e, Log.get_cons_ne fun e' => e (E.inj e'), h]

theorem pull_view (h : E.Agree L LT) (db : Db R M) :
    E.pull (view L db) = view LT (E.dbOf hD db) := by
  funext t
  simp only [pull, view, h t]
  cases LT.get t with
  | some r => simp
  | none =>
    by_cases e : t ∈ DT
    · simp [e, (hD t).1 e, dbOf]
    · simp [e, mt (hD t).2 e]

theorem swapAt_lift (h : E.Agree L LT) (hL : ∀ y ∈ M.D, E.dec y = none → L.get y ≠ none)
    (q : Query R M) (H φ) :
    swapAt L q (E.lift hD φ) = E.lift hD (swapAt LT (E.query hD q H) φ) := by
  funext b
  cases e : target LT (E.query hD q H) b.1 with
  | some t =>
    obtain ⟨h₁, h₂⟩ := target_eq_some.1 e
    obtain ⟨c, e₁, e₂⟩ := Option.bind_eq_some_iff.1 h₁
    obtain rfl := (E.dec_iff ..).1 e₂
    rw [swapAt_of_some (x := up (hD := hD) t) (target_eq_some.2 ⟨e₁, by rw [h, h₂]; rfl⟩), swap_lift]
    simp only [lift]
    rw [swapAt_of_some (M := reg M DT) (b := (b.1, E.dbOf hD b.2)) e φ]
  | none =>
    rw [swapAt_of_none (Option.eq_none_iff_forall_ne_some.2 fun x ex => ?_)]
    · simp only [lift]
      rw [swapAt_of_none (M := reg M DT) (b := (b.1, E.dbOf hD b.2)) e φ]
    obtain ⟨h₁, h₂⟩ := target_eq_some.1 ex
    rcases E.cases x.1 with d | ⟨t, d⟩
    · exact hL _ x.2 d h₂
    · have : target LT (E.query hD q H) b.1 = some ⟨t, (hD t).2 (d ▸ x.2)⟩ :=
        target_eq_some.2 ⟨by simp [query, h₁, ← d, E.dec_ι], by
          have := h t
          rw [show L.get (E.ι t) = none by obtain ⟨x, hx⟩ := x; cases d; exact h₂] at this
          simpa using this.symm⟩
      rw [e] at this; cases this

theorem cquery_lift (hA : ∀ t, E.e t (Classical.arbitrary _) = Classical.arbitrary _)
    (h : E.Agree L LT) (hL : ∀ y ∈ M.D, E.dec y = none → L.get y ≠ none) (q : Query R M) (H φ) :
    cquery L q (E.lift hD φ) = E.lift hD (cquery LT (E.query hD q (L.overlay H)) φ) := by
  rw [cquery_eq, cquery_eq, ← swapAt_lift h hL, swapAt_lift h hL q (L.overlay H)]
  congr 1
  funext b
  simp only [ctrl_apply, lift, src]
  rw [q.reads_symm (H := (view L b.2).total)
    (H' := E.join (view LT (E.dbOf hD b.2)).total (L.overlay H)) fun c e => ?_]
  · rfl
  rcases E.cases c with d | ⟨t, rfl⟩
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (hL c (q.dom _ _ e) d)
    simp [E.join_out _ _ _ d, Part.total, view_of_get hr, Log.overlay, hr]
  · rw [E.join_in, ← pull_view h]
    simp only [Part.total, pull]
    cases view L b.2 (E.ι t) <;> simp [hA]

/-- The value of a game that measures. -/
noncomputable abbrev xval (c : GameX R M β α) (g : α → ℝ≥0∞) (L : Log Q R) (ψ : Vec (Bas R M)) :
    ℝ≥0∞ := wp (c.sim coX L) (out fun o => g o.1) ψ

variable {g : α → ℝ≥0∞} {ψ : Vec (Bas R M)}

theorem xval_smul (c : GameX R M β α) (a : ℂ) : xval c g L (a • ψ) = ‖a‖ₑ ^ 2 * xval c g L ψ :=
  Homog.wp _ (Homog.out _) a ψ

theorem xval_le (hg : ∀ a, g a ≤ 1) (c : GameX R M β α) : xval c g L ψ ≤ nsq ψ :=
  (Eff.wp (Sub.sim coX_sub c L) (Eff.out fun o => hg o.1)).le ψ

theorem xval_cread {q} (h : L.get q = none) (k : R q → GameX R M β α) :
    wp (cread q L) (fun o φ => xval (k o.1) g o.2 φ) ψ =
      ∑ r, xval (k r) g (⟨q, r⟩ :: L) (rd q r ψ) := by
  by_cases hq : q ∈ M.D
  · rw [wp_cread_in ⟨q, hq⟩ h]; simp only [rd_in ⟨q, hq⟩]
  · rw [wp_cread_out hq h, ex_unif_eq]; simp only [rd_out hq, xval_smul]

theorem xval_act (I : Instr M.W) (k) : xval (.query (.inl (.inl (.act I))) k : GameX R M β α) g L ψ =
    ∑ j : Fin I.n, xval (k j) g L (onW (I.K j) ψ) := wp_bind ..
theorem xval_cquery (q k) : xval (.query (.inl (.inl (.query q))) k : GameX R M β α) g L ψ =
    xval (k ()) g L (cquery L q ψ) := (wp_bind ..).trans (wp_co_query ..)
theorem xval_ask (q k) : xval (.query (.inl (.inr (.ask q))) k : GameX R M β α) g L ψ =
    wp (cread q L) (fun o φ => xval (k o.1) g o.2 φ) ψ := wp_bind ..
open Classical in
theorem xval_meas (e k) : xval (.query (.inr e) k : GameX R M β α) g L ψ =
    ∑ i ∈ Finset.univ.image fun db : Db R M => e (view L db),
      xval (k i) g L (proj (fun b => e (view L b.2) = i) ψ) :=
  (wp_bind ..).trans ((wp_map ..).trans (wp_cmeas ..))

theorem xval_same (c : GameX R M β α) {L' : Log Q R} (h : L.Same L') :
    xval c g L ψ = xval c g L' ψ := wp_coX_same (fun _ _ _ _ => rfl) c h ψ

theorem rd_proj {q} {p : Db R M → Prop} (hp : ∀ (h : q ∈ M.D) db o, p (update db ⟨q, h⟩ o) ↔ p db)
    (r) : rd q r (proj (fun b => p b.2) ψ) = proj (fun b => p b.2) (rd q r ψ) := by
  by_cases hq : q ∈ M.D
  · simp only [rd_in ⟨q, hq⟩]
    rw [swap_proj _ fun b o => hp hq ..]
    classical
    funext b
    simp only [take_apply, proj_apply, hp hq]
    split_ifs <;> rfl
  · simp only [rd_out hq, map_smul]

theorem pull_update {q} (e : E.dec q = none) (p : Part R) (o) : E.pull (update p q o) = E.pull p :=
  funext fun t => by rw [pull, pull, update_of_ne]; rintro rfl; simp [E.dec_ι] at e

theorem pull_view_update {q} (e : E.dec q = none) (h : q ∈ M.D) (db : Db R M) (o) :
    E.pull (view L (update db ⟨q, h⟩ o)) = E.pull (view L db) :=
  funext fun t => by rw [pull, pull, view_update_ne]; rintro rfl; simp [E.dec_ι] at e

/-- A read outside the piece is invisible. -/
theorem Parts.rd {c : GameX R M β α} {c'} (hc : E.Parts hD c c') {q} (e : E.dec q = none)
    (hL : L.get q = none) (h : ValidQ q ψ) :
    ∑ r, xval c g (⟨q, r⟩ :: L) (rd q r ψ) = xval c g L ψ := by
  have ask : ∀ q' (k : R q' → GameX R M β α), (∀ r' {L ψ}, Log.get L q = none → ValidQ q ψ →
      ∑ r, xval (k r') g (⟨q, r⟩ :: L) (Quantum.rd q r ψ) = xval (k r') g L ψ) →
      ∀ {L ψ}, Log.get L q = none → ValidQ q ψ →
      ∑ r, xval (.query (.inl (.inr (.ask q'))) k) g (⟨q, r⟩ :: L) (Quantum.rd q r ψ) =
        xval (.query (.inl (.inr (.ask q'))) k) g L ψ := by
    intro q' k ih L ψ hL h
    simp only [xval_ask]
    by_cases ne : q' = q
    · subst ne
      rw [xval_cread hL]
      exact Finset.sum_congr rfl fun r _ => by rw [cread_of_some (Log.get_cons_self ..)]; rfl
    have eg : ∀ r, Log.get (⟨q, r⟩ :: L) q' = L.get q' := fun r => Log.get_cons_ne ne ..
    cases e : L.get q' with
    | some r' => simp only [cread_of_some e, cread_of_some ((eg _).trans e)]; exact ih r' hL h
    | none =>
      simp only [xval_cread e, xval_cread ((eg _).trans e), rd_rd ne]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [← ih r' ((Log.get_cons_ne (Ne.symm ne) ..).trans hL) (h.rd ne r')]
      exact Finset.sum_congr rfl fun r _ => xval_same _ (Log.same_swap ne _ _ _)
  classical
  induction hc generalizing L ψ with
  | pure a =>
    show ∑ r, g a * nsq _ = g a * nsq _
    rw [← Finset.mul_sum, h.nsq]
  | sample p k k' _ ih =>
    simp only [xval, wp_sim_sample, Ex, ← ih _ hL h, Finset.mul_sum]
    exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
  | act I k k' _ ih =>
    simp only [xval_act, ← rd_onW]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => ih j hL fun hq => (h hq).onW _
  | query qy k k' _ ih =>
    simp only [xval_cquery, ← rd_cquery hL]
    exact ih hL fun hq => (h hq).cquery _ _
  | askIn t k k' _ ih =>
    exact ask _ k (fun r' => by obtain ⟨r, rfl⟩ := (E.e t).surjective r'; exact ih r) hL h
  | askOut q' k k' _ _ ih => exact ask _ k ih hL h
  | meas m m' k k' hm _ ih =>
    have hp : ∀ i (h : q ∈ M.D) db o, m' (E.pull (view L (update db ⟨q, h⟩ o))) = i ↔
        m' (E.pull (view L db)) = i := fun i h db o => by rw [pull_view_update e]
    simp only [xval_meas, hm, view_cons, pull_update e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← rd_proj (p := fun db => m' (E.pull (view L db)) = i) (hp i)]
    refine ih i hL fun hq b hb => ?_
    rw [swap_proj _ fun b o => hp i hq .., proj_apply, h hq b hb]; simp

theorem rd_lift {q} (e : E.dec q = none) (r φ) (F : Vec (Bas R M) → ℝ≥0∞) (hF : Homog F) :
    F (rd q r (E.lift hD φ)) = ‖vec q (some r)‖ₑ ^ 2 * F (E.lift hD φ) := by
  by_cases hq : q ∈ M.D
  · rw [rd_in ⟨q, hq⟩, take_swap_empty (lift_empty φ e), hF, enorm_neg]
  · rw [rd_out hq, hF]

theorem Parts.draw {c : GameX R M β α} {c'} (hc : E.Parts hD c c') {q} (e : E.dec q = none)
    (hL : L.get q = none) (φ) : xval c g L (E.lift hD φ) =
      Ex (unif R q) fun r => xval c g (⟨q, r⟩ :: L) (E.lift hD φ) := by
  rw [← hc.rd e hL fun hq => validAt_empty (lift_empty φ e), ex_unif_eq]
  exact Finset.sum_congr rfl fun r _ => rd_lift e r φ _ fun a _ => xval_smul c a

theorem fill {f : (∀ q, R q) → ℝ≥0∞} (hf : ∀ H, f H ≤ 1) {V : Log Q R → ℝ≥0∞}
    (hV : ∀ q L, E.dec q = none → Log.get L q = none → V L = Ex (unif R q) fun r => V (⟨q, r⟩ :: L))
    (l : List Q) (hl : ∀ q ∈ l, E.dec q = none) (h : E.Agree L LT)
    (hm : ∀ L', E.Agree L' LT → (∀ q, L.get q ≠ none ∨ q ∈ l → L'.get q ≠ none) →
      Mean (fun H => f (L'.overlay H)) (V L')) : Mean (fun H => f (L.overlay H)) (V L) := by
  induction l generalizing L with
  | nil => exact hm L h fun q hq => by simpa using hq
  | cons q l ih =>
    have hl' := fun x hx => hl x (List.mem_cons_of_mem q hx)
    by_cases e : L.get q = none
    · have d := hl q (by simp)
      rw [hV q L d e]
      refine Mean.step e hf fun r => ih hl' (h.out d r) fun L' h₁ h₂ => hm L' h₁ fun x hx => h₂ x ?_
      by_cases ex : x = q
      · subst ex; simp
      · simpa [Log.get_cons_ne ex, ex] using hx
    · refine ih hl' h fun L' h₁ h₂ => hm L' h₁ fun x hx => h₂ x ?_
      by_cases ex : x = q
      · subst ex; exact .inl e
      · simpa [ex] using hx

theorem proj_lift (p : Db RT (reg M DT) → Prop) (φ) :
    proj (fun b => p (E.dbOf hD b.2)) (E.lift hD φ) = E.lift hD (proj (fun b => p b.2) φ) := by
  classical
  funext b; simp only [proj_apply, lift]; split_ifs <;> rfl

theorem nsq_onW_le (I : Instr M.W) (j) : nsq (onW (I.K j) ψ) ≤ nsq ψ := by
  have := wsq_onW (m := fun _ => 1) I ψ
  simp only [wsq_one] at this
  exact this ▸ Finset.single_le_sum (f := fun j => nsq (onW (I.K j) ψ)) (fun _ _ => zero_le)
    (Finset.mem_univ j)

theorem nsq_read_le (x : M.D) (r) : nsq (take x r (swap x ψ)) ≤ nsq ψ := by
  have := wsq_read_le (ψ := ψ) x (m := fun _ => 1) fun _ _ => rfl
  simp only [wsq_one] at this
  exact (Finset.single_le_sum (f := fun r => nsq (take x r (swap x ψ))) (fun _ _ => zero_le)
    (Finset.mem_univ r)).trans this

theorem Parts.mean_from (hA : ∀ t, E.e t (Classical.arbitrary _) = Classical.arbitrary _)
    (hg : ∀ a, g a ≤ 1) {c : GameX R M β α} {c'} (hc : E.Parts hD c c') (h : E.Agree L LT)
    {φ} (hφ : nsq φ ≤ 1) :
    Mean (fun H => xval (c' (L.overlay H)) g LT φ) (xval c g L (E.lift hD φ)) := by
  classical
  have le1 : ∀ (c : GameX RT (reg M DT) β α) LT φ, nsq φ ≤ 1 → xval c g LT φ ≤ 1 :=
    fun c _ _ h => (xval_le hg c).trans h
  induction hc generalizing L LT φ with
  | pure a =>
    show Mean (fun _ => g a * nsq φ) (g a * nsq _)
    rw [nsq_lift]; exact .const _
  | sample p k k' _ ih => exact .ex p (fun _ _ => le1 _ _ _ hφ) fun b => ih b h hφ
  | act I k k' _ ih =>
    simp only [xval_act, xval_act (M := reg M DT), onW_lift]
    exact .sum _ fun j _ => ih j h ((nsq_onW_le (M := reg M DT) I j).trans hφ)
  | query q k k' hk ih =>
    refine fill (f := fun H => xval (.query (.inl (.inl (.query (E.query hD q H)))) (k' · H)) g LT φ)
      (fun _ => le1 _ _ _ hφ) (V := fun L => xval _ g L (E.lift hD φ))
      (fun x L d e => (Parts.query q k k' hk).draw d e φ) (M.D.filter (E.dec · = none)).toList
      (by simp) h fun L' h₁ h₂ => ?_
    have hL : ∀ y ∈ M.D, E.dec y = none → L'.get y ≠ none := fun y a b => h₂ y (.inr (by simp [a, b]))
    have H₀ : ∀ q, R q := fun _ => Classical.arbitrary _
    have e : ∀ H, E.query hD q (L'.overlay H) = E.query hD q (L'.overlay H₀) := fun H => by
      unfold Piece.query
      congr 1
      refine funext fun G => Equiv.ext fun w => q.reads _ _ w fun c ec => ?_
      rcases E.cases c with d | ⟨t, rfl⟩
      · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (hL c (q.dom _ _ ec) d)
        simp [E.join_out _ _ _ d, Log.overlay, hr]
      · rw [E.join_in, E.join_in]
    simp only [xval_cquery, e, cquery_lift hA h₁ hL q H₀]
    exact ih h₁ (by rwa [nsq_cquery])
  | askIn t k k' hk ih =>
    simp only [xval_ask]
    cases e : LT.get t with
    | some r =>
      simp only [cread_of_some e, cread_of_some ((h t).trans (congrArg _ e))]
      exact ih r h hφ
    | none =>
      have e' : L.get (E.ι t) = none := (h t).trans (congrArg _ e)
      have o : ∀ r H, k' r (L.overlay H) = k' r (Log.overlay (⟨E.ι t, E.e t r⟩ :: L) H) :=
        fun r H => (hk r).congr fun q d => by
          simp [Log.overlay, Log.get_cons_ne (show q ≠ E.ι t by rintro rfl; simp [E.dec_ι] at d)]
      rw [xval_cread e', ← (E.e t).sum_comp]
      refine Mean.congr (.sum Finset.univ fun r _ => ?_) fun H =>
        (xval_cread (M := reg M DT) e (k' · (L.overlay H))).symm
      refine Mean.congr ?_ fun H => congrArg (xval · g _ _) (o r H).symm
      by_cases ht : t ∈ DT
      · rw [rd_in (M := reg M DT) ⟨t, ht⟩, rd_in (up (hD := hD) ⟨t, ht⟩), swap_lift, take_lift]
        exact ih r (h.cons t r) ((nsq_read_le ..).trans hφ)
      · have : Quantum.rd (E.ι t) (E.e t r) (E.lift hD φ) = E.lift hD (Quantum.rd t r φ) := by
          rw [rd_out (M := reg M DT) ht, rd_out (mt (hD t).2 ht), lift_smul, vec_e]; simp
        rw [this]
        refine ih r (h.cons t r) ?_
        rw [rd_out (M := reg M DT) ht, nsq_smul, enorm_vec_some]
        exact mul_le_one' (by simp [Nat.one_le_iff_ne_zero]) hφ
  | askOut q k k' d hk ih =>
    cases e : L.get q with
    | some r =>
      rw [xval_ask, cread_of_some e]
      simpa [Log.overlay, e] using ih r h hφ
    | none =>
      rw [xval_ask, xval_cread e]
      simp only [rd_lift d _ φ _ fun a _ => xval_smul _ a, ← ex_unif_eq]
      refine Mean.step (f := fun H => xval (k' (H q) H) g LT φ) e (fun _ => le1 _ _ _ hφ) fun r => ?_
      simpa [Log.overlay] using ih r (h.out d r) hφ
  | meas m m' k k' hm _ ih =>
    have im : (Finset.univ.image fun db : Db R M => m' (view LT (E.dbOf hD db))) =
        Finset.univ.image fun db : Db RT (reg M DT) => m' (view LT db) := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, e⟩ => ⟨_, e⟩, fun ⟨d, e⟩ => by
        obtain ⟨db, rfl⟩ := (bij (E := E) (hD := hD)).2 d; exact ⟨_, e⟩⟩
    simp only [xval_meas, hm, pull_view (hD := hD) h, im]
    refine .sum _ fun i _ => ?_
    rw [proj_lift (fun db => m' (view LT db) = i)]
    exact ih i h ((nsq_proj_le ..).trans hφ)

/-- **Partial compression.** The value of a game on the compressed oracle is the mean, over the
answers outside the piece, of its value on the database of the piece. -/
theorem Parts.mean (hA : ∀ t, E.e t (Classical.arbitrary _) = Classical.arbitrary _)
    (hg : ∀ a, g a ≤ 1) {c : GameX R M β α} {c'} (hc : E.Parts hD c c') :
    Mean (fun H => xval (c' H) g [] (start _ _)) (xval c g [] (start _ _)) := by
  rw [← lift_start (E := E) (hD := hD)]
  exact hc.mean_from hA hg (L := []) (fun _ => rfl) nsq_start.le

end Piece
end Quantum
end Sylvanite
