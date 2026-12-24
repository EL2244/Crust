import Ml87.ShortLived.Proof.VeiledWhole
-- A copy of `ShortLived.Proof.VeiledDefer` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Secrets drawn when they are shown, one handle at a time

A body is the image of the secret plus a uniform pad, so it is uniform, and the secret may be drawn when it is shown. Its
pad is then known later, so that fewer looks are lost. -/
noncomputable section
namespace ShortLived.Veiled
open Common Common.Hop Classical Function Sealed
open scoped ENNReal
variable {H St Sd D W Z : Type} {Pd : St → Type} {V : Z → Type}

/-- The distribution of the secret of the handle `a`, while it is not shown. -/
def Late.secret (t : Late H Sd D W Pd) (a : H) : PMF (Option W) := match t.made a with
  | some e => e.2.2.2.1.map some
  | none => .pure none
/-- The state in which the secret of `a` is `o`, with other known pads and another loss. -/
def Late.back (t : Late H Sd D W Pd) (a : H) (o : Option W) (K : List ((x : St) × D × Pd x)) (L : Prop) : Late H Sd D W Pd :=
  ⟨t.used, update t.made a ((t.made a).bind fun e => o.map fun w => ⟨e.1, e.2.1, e.2.2.1, PMF.pure w, e.2.2.2.2⟩), K, t.noted,
    t.cells, L⟩
theorem back_put (t t' : Late H Sd D W Pd) {a h : H} (ne : h ≠ a) (y) (e : t'.made = update t.made h y) (o K L K' L') :
    (t'.back a o K' L').made = update (t.back a o K L).made h y := by
  simp only [Late.back, e, update_of_ne ne.symm]
  exact update_comm ne _ _ _
theorem secret_put (t t' : Late H Sd D W Pd) {a h : H} (ne : h ≠ a) (y) (e : t'.made = update t.made h y) :
    t.secret a = t'.secret a := by rw [Late.secret, Late.secret, e, update_of_ne ne.symm]
variable [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [∀ x, Fintype (Pd x)] [∀ x, AddCommGroup (Pd x)]
variable (g : (z : Z) → V z) (base : (p : St × Sd) → Prog Z V (D × Pd p.1)) {J : Set H} {a : H}
theorem defer_step (ha : a ∉ J) (c : Call H Sd D W Pd) (F F' : c.Reply × Late H Sd D W Pd → ℝ≥0∞)
    (h : ∀ r (t : Late H Sd D W Pd) (K : Option W → _) (L : Option W → Prop), (∀ o, ∀ e ∈ t.known, e ∈ K o) →
      (∀ o, t.lost → L o) → mean (t.secret a) (fun o => F (r, t.back a o (K o) (L o))) ≤ F' (r, t))
    (t : Late H Sd D W Pd) (K : Option W → _) (L : Option W → Prop) (hK : ∀ o, ∀ e ∈ t.known, e ∈ K o)
    (hL : ∀ o, t.lost → L o) :
    mean (t.secret a) (fun o => mean (fixed g (lateOn base J true c (t.back a o (K o) (L o)))) F) ≤
      mean (fixed g (lateOn base (insert a J) true c t)) F' := by
  have same {r} : mean (t.secret a) (fun o => mean (PMF.pure (r, t.back a o (K o) (L o))) F) ≤ mean (PMF.pure (r, t)) F' := by
    simp only [mean_pure]; exact h r t K L hK hL
  rcases c with ⟨x, n⟩ | ⟨x, n⟩ | ⟨x, d⟩ | ⟨k, x, p, f⟩ | k
  · show mean _ (fun o => mean (fixed g ((·, t.back a o (K o) (L o)) <$> (t.cells (x, n)).elim (base (x, n)) pure)) F) ≤ _
    simp only [lateOn, fixed_map, mean_map]
    rw [mean_comm]
    exact mean_mono _ fun v _ => h v t K L hK hL
  · show mean _ (fun o => mean (fixed g ((fun v => (v, t.back a o (K o) (L o ∨ ∃ pad, ⟨x, v.1, pad⟩ ∈ K o ∧ pad ≠ v.2))) <$>
      (t.cells (x, n)).elim (base (x, n)) pure)) F) ≤ _
    simp only [lateOn, fixed_map, mean_map]
    rw [mean_comm]
    exact mean_mono _ fun v _ => h v { t with lost := t.lost ∨ ∃ pad, ⟨x, v.1, pad⟩ ∈ t.known ∧ pad ≠ v.2 } K _ hK
      fun o => Or.imp (hL o) fun ⟨pad, y, z⟩ => ⟨pad, hK o _ y, z⟩
  · show mean _ (fun o => mean (PMF.pure _) F) ≤ mean (PMF.pure _) F'
    simp only [mean_pure]
    exact h () { t with noted := (x, d) :: t.noted } K L hK hL
  · have u (o) : (t.back a o (K o) (L o)).used = t.used := rfl
    simp only [lateOn, u]
    by_cases hu : k ∈ t.used
    · simp only [if_pos hu]; exact same
    simp only [if_neg hu]
    by_cases e : k = a
    · subst e
      simp only [if_neg ha, if_pos (Set.mem_insert k J)]
      refine mean_le _ fun o _ => ?_
      let t' (v : D × Pd x) : Late H Sd D W Pd := ⟨k :: t.used, update t.made k (some ⟨x, v.1, v.2, p, f⟩), t.known, t.noted,
        t.cells, t.lost ∨ (x, v.1) ∈ t.noted⟩
      let G (v : D × Pd x) (o' : Option W) := F (some v, (t' v).back k o'
        (o'.elim (K o) fun w => ⟨x, v.1, v.2 - f w⟩ :: K o) (L o ∨ (x, v.1) ∈ t.noted))
      show mean (p.bind fun w => (unif (D × Pd x)).bind fun v => .pure _) F ≤ mean ((unif (D × Pd x)).bind fun v => .pure (some v, t' v)) F'
      simp only [mean_bind, mean_pure]
      refine le_of_eq_of_le (b := mean p fun w => mean (unif (D × Pd x)) fun v => G v (some w)) (congrArg _ (funext fun w => ?_)) ?_
      · rw [← mean_unif_equiv (Equiv.prodCongr (Equiv.refl D) (Equiv.addLeft (f w))) fun v => G v (some w)]
        refine congrArg _ (funext fun v => congrArg F (congrArg _ ?_))
        simp [t', Late.back]
      rw [mean_comm]
      refine mean_mono _ fun v _ => le_of_eq_of_le ?_ (h (some v) (t' v)
        (fun o' => o'.elim (K o) fun w => ⟨x, v.1, v.2 - f w⟩ :: K o) (fun _ => L o ∨ (x, v.1) ∈ t.noted) (fun o' y hy => ?_)
        fun _ => Or.imp_left (hL o))
      · simp only [Late.secret, t', update_self, mean_map]; rfl
      · cases o'
        · exact hK o y hy
        · exact List.mem_cons_of_mem _ (hK o y hy)
    by_cases j : k ∈ J
    · simp only [if_pos j, if_pos (Set.mem_insert_of_mem a j)]
      show mean _ (fun o => mean ((unif (D × Pd x)).bind fun v => .pure _) F) ≤ mean ((unif (D × Pd x)).bind fun v => .pure _) F'
      simp only [mean_bind, mean_pure]
      rw [mean_comm]
      refine mean_mono _ fun v _ => ?_
      let t' : Late H Sd D W Pd := ⟨k :: t.used, update t.made k (some ⟨x, v.1, v.2, p, f⟩), t.known, t.noted,
        t.cells, t.lost ∨ (x, v.1) ∈ t.noted⟩
      refine le_of_eq_of_le ?_ (h (some v) t' K (fun o => L o ∨ (x, v.1) ∈ t.noted) hK fun o => Or.imp_left (hL o))
      rw [secret_put t t' e _ rfl]
      refine congrArg _ (funext fun o => congrArg F (congrArg _ ?_))
      rw [← back_put t t' e _ rfl o (K o) (L o) (K o) (L o)]; rfl
    · simp only [if_neg j, if_neg (show k ∉ insert a J from fun c => c.elim e j)]
      show mean _ (fun o => mean (p.bind fun w => (unif (D × Pd x)).bind fun v => .pure _) F) ≤
        mean (p.bind fun w => (unif (D × Pd x)).bind fun v => .pure _) F'
      simp only [mean_bind, mean_pure]
      rw [mean_comm]
      refine mean_mono _ fun w _ => ?_
      rw [mean_comm]
      refine mean_mono _ fun v _ => ?_
      let t' : Late H Sd D W Pd := ⟨k :: t.used, update t.made k (some ⟨x, v.1, f w + v.2, PMF.pure w, f⟩), ⟨x, v⟩ :: t.known,
        t.noted, t.cells, t.lost ∨ (x, v.1) ∈ t.noted⟩
      refine le_of_eq_of_le ?_ (h (some (v.1, f w + v.2)) t' (fun o => ⟨x, v⟩ :: K o) (fun o => L o ∨ (x, v.1) ∈ t.noted)
        (fun o y hy => List.mem_cons.2 ((List.mem_cons.1 hy).imp id (hK o y))) fun o => Or.imp_left (hL o))
      rw [secret_put t t' e _ rfl]
      refine congrArg _ (funext fun o => congrArg F (congrArg _ ?_))
      rw [← back_put t t' e _ rfl o (K o) (L o) (K o) (L o)]; rfl
  · by_cases e : k = a
    · subst e
      rcases hm : t.made k with _ | ⟨x, d, body, p, f⟩
      · have m (o) : (t.back k o (K o) (L o)).made k = none := by simp [Late.back, hm]
        simp only [lateOn, m, hm]; exact same
      have m (w) : (t.back k (some w) (K (some w)) (L (some w))).made k = some ⟨x, d, body, PMF.pure w, f⟩ := by
        simp [Late.back, hm]
      simp only [Late.secret, hm, mean_map, lateOn, m]
      show (mean p fun w => mean ((PMF.pure w).bind fun w => (unif Sd).bind fun n => .pure _) F) ≤
        mean (p.bind fun w => (unif Sd).bind fun n => .pure _) F'
      simp only [mean_bind, mean_pure]
      refine mean_mono _ fun w _ => mean_mono _ fun n _ => ?_
      let t' : Late H Sd D W Pd := ⟨t.used, update t.made k none, ⟨x, d, body - f w⟩ :: t.known, t.noted,
        update t.cells (x, n) (some (d, body - f w)), t.lost⟩
      refine le_of_eq_of_le ?_ (h (some (n, w)) t' (fun _ => ⟨x, d, body - f w⟩ :: K (some w)) (fun _ => L (some w))
        (fun o y hy => List.mem_cons.2 ((List.mem_cons.1 hy).imp id (hK _ y))) fun _ => hL _)
      simp only [Late.secret, t', update_self, mean_pure]
      refine congrArg F (congrArg _ ?_)
      simp [Late.back]
    have m (o) : (t.back a o (K o) (L o)).made k = t.made k := update_of_ne e ..
    simp only [lateOn, m]
    rcases t.made k with _ | ⟨x, d, body, p, f⟩
    · exact same
    show mean _ (fun o => mean (p.bind fun w => (unif Sd).bind fun n => .pure _) F) ≤
      mean (p.bind fun w => (unif Sd).bind fun n => .pure _) F'
    simp only [mean_bind, mean_pure]
    rw [mean_comm]
    refine mean_mono _ fun w _ => ?_
    rw [mean_comm]
    refine mean_mono _ fun n _ => ?_
    let t' : Late H Sd D W Pd := ⟨t.used, update t.made k none, ⟨x, d, body - f w⟩ :: t.known, t.noted,
      update t.cells (x, n) (some (d, body - f w)), t.lost⟩
    refine le_of_eq_of_le ?_ (h (some (n, w)) t' (fun o => ⟨x, d, body - f w⟩ :: K o) L
      (fun o y hy => List.mem_cons.2 ((List.mem_cons.1 hy).imp id (hK o y))) hL)
    rw [secret_put t t' e _ rfl]
    refine congrArg _ (funext fun o => congrArg F (congrArg _ ?_))
    rw [← back_put t t' e _ rfl o (K o) (L o) (K o) (L o)]; rfl
theorem defer_one (ha : a ∉ J) (B : Prog _ (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd)) Bool) :
    ∀ (t : Late H Sd D W Pd) (K : Option W → _) (L : Option W → Prop), (∀ o, ∀ e ∈ t.known, e ∈ K o) → (∀ o, t.lost → L o) →
    mean (t.secret a) (fun o => worth g base J true B (t.back a o (K o) (L o))) ≤ worth g base (insert a J) true B t := by
  induction B with
  | ret b =>
    intro t K L _ hL
    simp only [worth_ret]
    refine mean_le _ fun o _ => ?_
    by_cases l : L o
    · simp [Late.verdict, Late.back, l]
    · simp [Late.verdict, Late.back, l, mt (hL o) l]
  | draw q k ih =>
    intro t K L hK hL
    simp only [worth_draw]
    rw [mean_comm]
    exact mean_mono _ fun b _ => ih b t K L hK hL
  | ask c k ih => intro t K L hK hL; simp only [worth_ask]; exact defer_step g base ha c _ _ ih t K L hK hL
theorem defer_all (B : Prog _ (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd)) Bool) (fin : J.Finite) :
    worth g base ∅ true B Late.empty ≤ worth g base J true B Late.empty := by
  induction J, fin using Set.Finite.induction_on with
  | empty => exact le_rfl
  | @insert a J ha _ ih =>
    have := defer_one g base ha B Late.empty (fun _ => []) (fun _ => False) (fun _ _ e => e) fun _ e => e
    have e (o) : (Late.empty : Late H Sd D W Pd).back a o [] False = Late.empty := by simp [Late.back, Late.empty]
    simp only [e, mean_const] at this
    exact ih.trans this
/-- The box's late world, as a game on `lateOn`. -/
theorem late_eq (J : Set H) : late Sd D W Pd J = Game.on Cell.law (pure ((), Late.empty))
    (lateOn (SmallRange.factored Prod.fst) J true) fun b s => pure (Late.verdict b s) := by
  have e : (lateHost J : (c : Call H Sd D W Pd) → Late H Sd D W Pd → _) = lateOn (SmallRange.factored Prod.fst) J true := by
    funext c s
    rcases c with _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [lateHost, lateOn]; rcases s.made k with _ | ⟨x, d, body, p, f⟩ <;> rfl
  simp only [late, Hop.box, e]
  congr 1
  funext b s; exact congrArg (fun d => pure (b && d)) (decide_eq_decide.2 Iff.rfl)
theorem deferring : Deferring := by
  intro H St Sd D W Pd _ _ _ _ _ _ _ _ J B
  have : ∀ z, Countable (Cell Sd D Pd z) := fun z => by cases z <;> exact Finite.to_countable
  rw [late_eq, late_eq, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine le_trans (lazy_le _ _ (play (pure ((), Late.empty)) (lateOn (SmallRange.factored Prod.fst) J true)
    (fun b s => pure (Late.verdict b s)) B) (pure false) 1 0 fun g => ?_) (by simp [lazy_pure])
  rw [one_mul, add_zero]
  exact (worth_run ..).trans_le ((defer_all g _ (B ()) (Set.toFinite J)).trans ((worth_run ..).ge.trans le_self_add))
end ShortLived.Veiled
