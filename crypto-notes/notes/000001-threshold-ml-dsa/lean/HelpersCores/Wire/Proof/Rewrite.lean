import HelpersCores.Wire.Proof.Turn
/-! # From pads and streams to sums of rows -/
set_option linter.unusedSectionVars false
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Common Common.Channels Shape
open scoped ENNReal
variable {Id U ρ Λ K σ : Type} [AddCommGroup U] [LinearOrder Id] [Fintype Id] [Fintype U] (S : Shape Id U ρ Λ)

/-- The pads move to their ideal form. -/
theorem pads_le (P : Prog (ρ ⊕ Λ × Pads.Call Id U) (Two (fun _ => Id → U) fun _ => U) Prop) :
    win (S.ground Pads.real) P (fun _ => none, fun _ => (fun _ => none, fun _ => none)) ≤
      win (S.ground Pads.ideal) P (fun _ => none, fun _ => (fun _ => none, fun _ => none)) := by
  let k : (x : ρ ⊕ Λ × Pads.Call Id U) → (ρ → Option (Id → U)) → Prog (Λ × Pads.Call Id U) (fun _ => U) (Two (fun _ => Id → U) (fun _ => U) x × (ρ → Option (Id → U)))
    | .inl r, T => sample (ro (fun _ => unif (Id → U)) r T)
    | .inr y, T => (·, T) <$> call y
  have e {τ : Type} (pads : Finset Id → Pads.Call Id U → τ → PMF (U × τ)) : S.ground pads = under (family fun l => pads (S.members l)) k := by
    funext x s
    cases x <;> simp only [ground, under, k, lawWith_sample, lawWith_map, lawWith_call, PMF.map_comp, comp_def]
  rw [e, e, ← win_serve, ← win_serve]
  refine family_le (fun l A => le_of_eq ?_) _
  simpa only [mean_map, win] using congrArg (mean · ind) (Pads.claim Id U Prop (S.members l) A)

variable (Id U ρ) in
abbrev Cells := Prog (ρ × Turn Id) fun _ => U
def turn (r : ρ) (x : Turn Id) : Cells Id U ρ U := call (R := fun _ => U) (r, x)
def touches : List (ρ × (U →+ U)) → Cells Id U ρ Unit
  | [] => pure ()
  | y :: l => do let _ ← turn y.1 .touch; touches l
def totals : List (ρ × (U →+ U)) → Cells Id U ρ U
  | [] => pure 0
  | y :: l => do let s ← turn y.1 .total; pure (y.2 s + (← totals l))
variable (Id U ρ Λ) in
/-- The rows that have shown, and the input and the message of each member that has sent. -/
abbrev Notes := (ρ → Option U) × (Λ → Id → Option (U × U))
def Notes.ins (N : Notes Id U ρ Λ) (l : Λ) (i : Id) : Option U := (N.2 l i).map (·.1)
def Notes.outs (N : Notes Id U ρ Λ) (l : Λ) (i : Id) : Option U := (N.2 l i).map (·.2)
def Notes.put (N : Notes Id U ρ Λ) (l : Λ) (j : Id) (x o : U) : Notes Id U ρ Λ := (N.1, update N.2 l (update (N.2 l) j (some (x, o))))
/-- The layer on sums of rows. -/
def onSums (κ : K) : (x : Op Id U ρ Λ K) → Notes Id U ρ Λ → Cells Id U ρ (x.Reply × Notes Id U ρ Λ)
  | .row r y, N => (N.1 r).elim ((fun s => (y κ - s, update N.1 r (some (y κ - s)), N.2)) <$> turn r .total) fun o => pure (o, N)
  | .send j l x _, N => do
    touches (S.rows l)
    if j ∉ S.members l ∨ N.outs l j ≠ none then pure ((N.outs l j).getD 0, N) else
      (fun o => (o, N.put l j (x κ) o)) <$> if Last (N.outs l) (S.members l) j then
        (x κ + others (N.ins l) (S.members l) j + · - others (N.outs l) (S.members l) j) <$> totals (S.rows l) else sample (unif U)
  | .part r j _, N => (·, N) <$> turn r (.part j)
  | .peek r γ, N => (S.test r · = γ, N) <$> turn r .total

abbrev draw (r : ρ) (T : ρ → Option (Id → U)) := ro (fun _ : ρ => unif (Id → U)) r T
abbrev realRows := family fun r => rowReal (U := U) (S.holders r)
theorem real_turn (r : ρ) (x : Turn Id) (T : ρ → Option (Id → U)) :
    lawWith (realRows S) (turn r x) T = (draw r T).map fun o => (x.read (S.holders r) o.1, o.2) := by
  rw [turn, lawWith_call]
  cases e : T r with
  | none => simp only [family, rowReal, e, Option.elim_none, draw, ro_none _ e, PMF.map_comp, comp_def]
  | some ω => simp only [family, rowReal, e, Option.elim_some, draw, ro_some _ e, PMF.pure_map]; rw [← e, update_eq_self]
def touchLaw : List (ρ × (U →+ U)) → (ρ → Option (Id → U)) → PMF (ρ → Option (Id → U))
  | [], T => .pure T
  | y :: l, T => (draw y.1 T).bind fun o => touchLaw l o.2
def Ext (T T' : ρ → Option (Id → U)) : Prop := ∀ r ω, T r = some ω → T' r = some ω
theorem Ext.ne {T T' : ρ → Option (Id → U)} (h : Ext T T') {r} (e : T r ≠ none) : T' r = T r := by
  obtain ⟨ω, e⟩ := Option.ne_none_iff_exists'.1 e; rw [e, h r ω e]
theorem mem_draw {r : ρ} {T : ρ → Option (Id → U)} {o} (h : o ∈ (draw r T).support) : Ext T o.2 ∧ o.2 r = some o.1 := by
  obtain ⟨a, b⟩ := mem_ro _ h
  refine ⟨fun r' ω e => ?_, by rw [a, update_self]⟩
  rw [a]; by_cases z : r' = r
  · subst z; rw [update_self, b ω e]
  · rwa [update_of_ne z]
theorem mem_touch {l : List (ρ × (U →+ U))} {T T' : ρ → Option (Id → U)} (h : T' ∈ (touchLaw l T).support) : Ext T T' ∧ ∀ y ∈ l, T' y.1 ≠ none := by
  induction l generalizing T with
  | nil => rw [(PMF.mem_support_pure_iff _ _).1 h]; exact ⟨fun _ _ => id, nofun⟩
  | cons y l ih =>
    obtain ⟨o, ho, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨a, b⟩ := mem_draw ho
    obtain ⟨c, d⟩ := ih h
    exact ⟨fun r ω e => c r ω (a r ω e), List.forall_mem_cons.2 ⟨by rw [c _ _ b]; nofun, d⟩⟩
def val (T : ρ → Option (Id → U)) (l : List (ρ × (U →+ U))) (f : ρ → (Id → U) → U) : U := (l.map fun y => y.2 (f y.1 ((T y.1).getD 0))).sum
theorem val_ext {T T' : ρ → Option (Id → U)} (h : Ext T T') {l : List (ρ × (U →+ U))} (hl : ∀ y ∈ l, T y.1 ≠ none) (f) : val T' l f = val T l f :=
  congrArg List.sum (List.map_congr_left fun y hy => by rw [h.ne (hl y hy)])
theorem law_gather (pads : Finset Id → Pads.Call Id U → σ → PMF (U × σ)) (j : Id) (l) (T) (c : Λ → σ) :
    lawWith (S.ground pads) (S.gather j l) (T, c) = (touchLaw l T).map fun T' => (val T' l (S.own · · j), T', c) := by
  induction l generalizing T with
  | nil => rw [touchLaw, PMF.pure_map]; rfl
  | cons y l ih =>
    refine ext_mean fun φ => ?_
    simp only [gather, stream, lawWith_call, ground, mean_map, mean_lawWith_seq, ih, mean_lawWith_pure, touchLaw, mean_bind]
    refine mean_congr _ fun o ho => mean_congr _ fun T' h => ?_
    simp only [val, List.map_cons, List.sum_cons, (mem_touch h).1 _ _ (mem_draw ho).2, Option.getD_some]
theorem law_touches (l) (T) : lawWith (realRows S) (touches l) T = (touchLaw l T).map ((), ·) := by
  induction l generalizing T with
  | nil => exact (PMF.pure_map ..).symm
  | cons y l ih => simp only [touches, lawWith_seq, real_turn, PMF.bind_map, comp_def, ih, touchLaw, PMF.map_bind]
theorem law_totals {l : List (ρ × (U →+ U))} {T} (h : ∀ y ∈ l, T y.1 ≠ none) : lawWith (realRows S) (totals l) T = .pure (val T l S.total, T) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨ω, e⟩ := Option.ne_none_iff_exists'.1 (h y List.mem_cons_self)
    simp only [totals, lawWith_seq, real_turn, draw, ro_some _ e, PMF.pure_map, PMF.pure_bind, ih fun z hz => h z (List.mem_cons_of_mem _ hz), lawWith_pure,
      val, List.map_cons, List.sum_cons, e, Option.getD_some, Turn.read, total]
theorem sum_val {ε : ℝ} (ok : S.Ok ε) (T) (l : Λ) : ∑ i ∈ S.members l, val T (S.rows l) (S.own · · i) = val T (S.rows l) S.total := by
  have sub : ∀ y ∈ S.rows l, S.holders y.1 ⊆ S.members l := fun y hy => (List.mem_append.1 hy).elim (ok.reads l y) fun h => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h; exact (ok.lead l r (by simpa using hr)).1
  generalize S.rows l = L at sub
  induction L with
  | nil => simp [val]
  | cons y L ih =>
    have := ih fun z hz => sub z (List.mem_cons_of_mem _ hz)
    simp only [val, List.map_cons, List.sum_cons, sum_add_distrib] at this ⊢
    rw [this, ← map_sum, total]
    simp only [own, sum_ite_mem, inter_eq_right.2 (sub y List.mem_cons_self)]

/-- The state of the ideal pads, read off the notes and the streams. -/
def padsOf (N : Notes Id U ρ Λ) (T : ρ → Option (Id → U)) (l : Λ) : (Id → Option U) × (Id → Option U) :=
  (fun i => (N.ins l i).map (· + val T (S.rows l) (S.own · · i)), N.outs l)
def asPads (u : Notes Id U ρ Λ × (ρ → Option (Id → U))) : (ρ → Option U) × (ρ → Option (Id → U)) × (Λ → (Id → Option U) × (Id → Option U)) :=
  (u.1.1, u.2, padsOf S u.1 u.2)
theorem law_pad (pads : Finset Id → Pads.Call Id U → σ → PMF (U × σ)) (l : Λ) (x) (s) :
    lawWith (S.ground pads) (pad l x) s = (pads (S.members l) x (s.2 l)).map fun r => (r.1, s.1, update s.2 l r.2) := by
  simp only [pad, lawWith_call, ground, family, PMF.map_comp, comp_def]
def Drawn (u : Notes Id U ρ Λ × (ρ → Option (Id → U))) : Prop := ∀ l j, u.1.2 l j ≠ none → j ∈ S.members l ∧ ∀ y ∈ S.rows l, u.2 y.1 ≠ none
theorem Drawn.ext {N : Notes Id U ρ Λ} {T T'} (h : Drawn S (N, T)) (e : Ext T T') (R) : Drawn S ((R, N.2), T') ∧
    (asPads S ((R, N.2), T')).2.2 = (asPads S (N, T)).2.2 := by
  refine ⟨fun l j u => ⟨(h l j u).1, fun y hy => by have := (h l j u).2 y hy; exact (e.ne this).trans_ne this⟩, funext fun l => Prod.ext (funext fun i => ?_) rfl⟩
  show ((N.2 l i).map _).map _ = ((N.2 l i).map _).map _
  cases z : N.2 l i with
  | none => rfl
  | some y => rw [val_ext e (h l i (by simp [z])).2]
theorem sums_eq {ε : ℝ} (ok : S.Ok ε) (κ : K) (P : Prog (Op Id U ρ Λ K) Op.Reply Prop) :
    win (under (S.ground Pads.ideal) (S.code κ)) P (fun _ => none, fun _ => none, fun _ => (fun _ => none, fun _ => none)) =
      win (under (realRows S) (onSums S κ)) P ((fun _ => none, fun _ _ => none), fun _ => none) := by
  refine (win_abs (h := under (realRows S) (onSums S κ)) (h' := under (S.ground Pads.ideal) (S.code κ)) (asPads S) (I := Drawn S) (fun x ⟨N, T⟩ h => ?_)
    (fun x ⟨N, T⟩ h r hr => ?_) P (s := ((fun _ => none, fun _ _ => none), fun _ => none)) fun _ _ h => absurd rfl h).symm
  · refine ext_mean fun φ => ?_
    have one {β : Type} (r : ρ) (x : Turn Id) (f : U → β × (ρ → Option U)) (φ : β × _ → ℝ≥0∞) :
        mean (lawWith (realRows S) (turn r x) T) (fun o => φ ((f o.1).1, asPads S (((f o.1).2, N.2), o.2))) =
        mean (lawWith (S.ground Pads.ideal) (stream r) (asPads S (N, T)).2) fun o => φ ((f (x.read (S.holders r) o.1)).1, (f (x.read (S.holders r) o.1)).2, o.2) := by
      simp only [real_turn, stream, lawWith_call, ground, mean_map]
      exact mean_congr _ fun o ho => congrArg (fun c => φ (_, _, _, c)) (h.ext S (mem_draw ho).1 _).2
    cases x with
    | row r y =>
      simp only [under, onSums, code, mean_map, show (asPads S (N, T)).1 = N.1 from rfl]
      cases N.1 r with
      | none => simp only [Option.elim_none, mean_lawWith_map]; exact one r .total (fun s => (y κ - s, update N.1 r (some (y κ - s)))) φ
      | some o => simp only [Option.elim_some, mean_lawWith_pure]; rfl
    | part r j => simp only [under, onSums, code, mean_map, mean_lawWith_map]; exact one r (.part j) (·, N.1) φ
    | peek r γ => simp only [under, onSums, code, mean_map, mean_lawWith_map]; exact one r .total (S.test r · = γ, N.1) φ
    | send j l x =>
      simp only [under, onSums, code, mean_map, mean_lawWith_seq, law_touches, show asPads S (N, T) = (N.1, T, padsOf S N T) from rfl, law_gather,
        mean_lawWith_map, law_pad]
      refine mean_congr _ fun T' hT => ?_
      obtain ⟨ext, drawn⟩ := mem_touch hT
      rw [← show padsOf S N T' = padsOf S N T from (h.ext S ext N.1).2]
      have e₁ (i) : (padsOf S N T' l).1 i = (N.ins l i).map (· + val T' (S.rows l) (S.own · · i)) := rfl
      have e₂ : (padsOf S N T' l).2 = N.outs l := rfl
      by_cases c : j ∉ S.members l ∨ N.outs l j ≠ none
      · have c' : ¬ (j ∈ S.members l ∧ (padsOf S N T' l).1 j = none) := fun z => c.elim (· z.1) fun u => u (by simpa [e₁, Notes.ins, Notes.outs] using z.2)
        have c'' : (padsOf S N T' l).1 j = none ∨ ((padsOf S N T' l).2 j).isSome := by cases z : N.2 l j <;> simp [e₁, e₂, Notes.ins, Notes.outs, z]
        simp only [if_pos c, mean_lawWith_pure, Pads.ideal, if_neg c', mean_pure, update_self, if_pos c'', update_idem, Prod.mk.eta, update_eq_self]
        rfl
      · obtain ⟨hj, n⟩ : j ∈ S.members l ∧ N.2 l j = none := by simpa [Notes.outs] using c
        have n₁ : (padsOf S N T' l).1 j = none := by simp [e₁, Notes.ins, n]
        have n₂ : N.outs l j = none := by simp [Notes.outs, n]
        have put (o) : asPads S (N.put l j (x κ) o, T') = (N.1, T', update (padsOf S N T') l (update (padsOf S N T' l).1 j
            (some (x κ + val T' (S.rows l) (S.own · · j))), update (N.outs l) j (some o))) := by
          refine Prod.ext rfl (Prod.ext rfl (funext fun l' => ?_))
          by_cases z : l' = l
          · subst z
            refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> by_cases z : i = j <;> simp [asPads, padsOf, Notes.put, Notes.ins, Notes.outs, z]
          · simp only [update_of_ne z]
            refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [asPads, padsOf, Notes.put, Notes.ins, Notes.outs, z]
        have last : (∀ i ∈ (S.members l).erase j, (N.outs l i).isSome) ↔ Last (N.outs l) (S.members l) j := by simp only [Last, Option.isSome_iff_ne_none]
        rw [if_neg c]
        simp only [mean_lawWith_map, Pads.ideal, n₁, n₂, e₂, hj, and_self, if_true, mean_pure, update_self, update_idem, reduceCtorEq,
          Option.isSome_none, Bool.false_eq_true, or_self, if_false, mean_map, last]
        split_ifs with z
        · simp only [mean_lawWith_map, law_totals S drawn, mean_pure, put]
          have : x κ + others (N.ins l) (S.members l) j + val T' (S.rows l) S.total =
              ∑ i ∈ S.members l, (update (padsOf S N T' l).1 j (some (x κ + val T' (S.rows l) (S.own · · j))) i).getD 0 := by
            rw [← sum_val S ok, ← add_sum_erase _ _ hj, ← add_sum_erase _ _ hj, update_self, Option.getD_some, others, add_assoc, add_left_comm _ (val ..), ← add_assoc,
              ← sum_add_distrib]
            refine congrArg _ (sum_congr rfl fun i hi => ?_)
            have := z i hi
            rw [update_of_ne (mem_erase.1 hi).1, e₁]
            cases e : N.2 l i <;> simp_all [Notes.ins, Notes.outs]
          rw [this]; rfl
        · simp only [mean_lawWith_sample, put]
  · have one {β : Type} (r : ρ) (x : Turn Id) (f : U → β × (ρ → Option U)) {o}
        (ho : o ∈ (lawWith (realRows S) ((fun s => ((f s).1, (f s).2, N.2)) <$> turn r x) T).support) : Drawn S (o.1.2, o.2) := by
      rw [lawWith_map, real_turn, PMF.map_comp] at ho
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
      exact (h.ext S (mem_draw hu).1 _).1
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    cases x with
    | row r y =>
      simp only [onSums] at ho
      cases e : N.1 r with
      | none => rw [e] at ho; exact one r .total (fun s => (y κ - s, update N.1 r (some (y κ - s)))) ho
      | some v => rw [e] at ho; rw [mem_lawWith_pure.1 ho]; exact h
    | part r j => exact one r (.part j) (·, N.1) ho
    | peek r γ => exact one r .total (S.test r · = γ, N.1) ho
    | send j l x =>
      obtain ⟨u, hu, ho⟩ := mem_lawWith_seq.1 ho
      rw [law_touches] at hu
      obtain ⟨T', hT, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
      obtain ⟨ext, drawn⟩ := mem_touch hT
      have old := (h.ext S ext N.1).1
      split_ifs at ho with c z
      · rw [mem_lawWith_pure.1 ho]; exact old
      all_goals
        obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 (lawWith_map .. ▸ ho)
        have : v.2 = T' := by
          first
            | rw [lawWith_map, law_totals S drawn, PMF.pure_map] at hv; rw [(PMF.mem_support_pure_iff _ _).1 hv]
            | obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv; rfl
        intro l' i e
        simp only [this, Notes.put] at e ⊢
        by_cases w : l' = l ∧ i = j
        · obtain ⟨rfl, rfl⟩ := w; exact ⟨by_contra fun n => c (.inl n), drawn⟩
        · refine old l' i ?_
          by_cases w' : l' = l
          · subst w'; rwa [update_self, update_of_ne fun e => w ⟨rfl, e⟩] at e
          · rwa [update_of_ne w'] at e
end HelpersCores.Wire
