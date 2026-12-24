import Refine.Nunatak.Proof.Link.Forged
/-! # The forger's win against a random function -/
noncomputable section
namespace Refine.Nunatak.Code
open Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open scoped ENNReal

abbrev Point := Bytes × Bytes × Bytes
abbrev Word := Fin 32 → Fin 256
variable {α : Type} {mac : Mac} {T : ℕ}

/-! ## With real keys -/

/-- A noted try is the MAC under the key of its name. -/
def Hit (mac : Mac) (keys : List (Bytes × Word)) (l : List (Point × Bytes)) : Prop :=
  ∃ g ∈ l, (keys.lookup g.1.1).map (fun k => List.ofFn (mac (.ofFn k) g.1.2.1 g.1.2.2)) = some g.2
theorem hits_keyed (l : List (Point × Bytes)) (keys) :
    (hits l).serve (keyed mac) keys = pure (decide (Hit mac keys l), keys) := by
  induction l with
  | nil => simp [hits, Hit]
  | cons g l ih =>
    show (if _ then pure true else hits l : Prog PrfAsk PrfAsk.Reply Bool).serve (keyed mac) keys = _
    split
    · rename_i e; rw [decide_eq_true (show Hit mac keys (g :: l) from ⟨g, by simp, e⟩)]; rfl
    · rename_i e; rw [ih]
      exact congrArg (fun b => pure (b, keys)) (decide_eq_decide.2 ⟨fun ⟨x, a, b⟩ => ⟨x, List.mem_cons_of_mem _ a, b⟩,
        fun ⟨x, a, b⟩ => (List.mem_cons.1 a).elim (fun w => absurd (w ▸ b) e) fun w => ⟨x, w, b⟩⟩)
theorem lookup_fresh {keys : List (Bytes × Word)} {id id' k v} (h : keys.lookup id' = some v) :
    (if (keys.lookup id).isSome then keys else (id, k) :: keys).lookup id' = some v := by
  split
  · exact h
  · rename_i e
    have : id' ≠ id := by rintro rfl; simp [h] at e
    simp [List.lookup_cons, beq_false_of_ne this, h]
/-- The run of the distinguisher from a point on. -/
abbrev told (T : ℕ) (F : Prog LinkAsk LinkAsk.Reply Unit) (G : Tries) : Prog PrfAsk PrfAsk.Reply Bool :=
  F.serve (noting T) G >>= fun r => hits r.2.tried
theorem told_ask (x : LinkAsk) (k) (G : Tries) : told T (.ask x k) G = noting T x G >>= fun r => told T (k r.1) r.2 :=
  Prog.bind_assoc _ _ _
theorem hit_stays (F : Prog LinkAsk LinkAsk.Reply Unit) {G keys} (h : Hit mac keys G.tried) :
    Leaves (·.1 = true) ((told T F G).serve (keyed mac) keys) := by
  induction F generalizing G keys with
  | ret a => show Leaves _ ((hits G.tried).serve _ _); rw [hits_keyed]; exact decide_eq_true h
  | draw l k ih => exact fun b => ih b h
  | ask x k ih =>
    rw [told_ask]
    cases x with
    | fresh id =>
      refine fun b => ih () ?_
      obtain ⟨g, a, e⟩ := h
      obtain ⟨v, u, w⟩ := Option.map_eq_some_iff.1 e
      exact ⟨g, a, by rw [lookup_fresh u]; exact congrArg some w⟩
    | tag => exact ih _ h
    | test =>
      simp only [noting]
      split
      · exact ih _ h
      · refine ih _ ?_
        split
        exacts [h.imp fun g x => ⟨List.mem_cons_of_mem _ x.1, x.2⟩, h]
theorem tests_stay (F : Prog LinkAsk LinkAsk.Reply Unit) {S : Holder} (h : T < S.tests) :
    Leaves (fun r => T < r.2.tests) (F.serve (holder mac) S) :=
  leaves_serve_inv (I := fun S : Holder => T < S.tests) (fun x S h => by
    cases x
    · intro b; show T < Holder.tests (ite _ _ _); split <;> exact h
    · exact h
    · exact Nat.lt_succ_of_lt h) F h
theorem real_le (F : Prog LinkAsk LinkAsk.Reply Unit) {S : Holder} {G : Tries} (a : G.tagged = S.tagged) (b : S.won = false)
    (d : G.tried.length < T ∨ T ≤ S.tests) (d' : G.tried.length ≤ S.tests) :
    odds ((fun r => r.2.won = true ∧ ¬ T < r.2.tests) <$> F.serve (holder mac) S) ≤
      odds ((·.1 = true) <$> (told T F G).serve (keyed mac) S.keys) := by
  induction F generalizing S G with
  | ret x => rw [odds_of_never (p := Prog.serve _ (.ret x) S) (by simp [Leaves, Prog.serve, b])]; exact zero_le
  | draw l k ih =>
    exact (odds_draw _ l _).trans_le ((ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x a b d d') _).trans_eq
      (odds_draw _ l _).symm)
  | ask x k ih =>
    rw [told_ask]
    cases x with
    | fresh id =>
      refine (odds_draw _ _ _).trans_le ((ENNReal.tsum_le_tsum fun y => mul_le_mul_right ?_ _).trans_eq (odds_draw _ _ _).symm)
      have := ih () (S := if (S.keys.lookup id).isSome then S else { S with keys := (id, y) :: S.keys }) (G := G)
        (by split <;> exact a) (by split <;> exact b) (by split <;> exact d) (by split <;> exact d')
      rw [apply_ite Holder.keys] at this
      exact this
    | tag id label data =>
      exact ih _ (S := { S with tagged := if (S.keys.lookup id).isSome then (id, label, data) :: S.tagged else S.tagged })
        (G := { G with tagged := if (S.mac mac id label data).isSome then (id, label, data) :: G.tagged else G.tagged })
        (by simp [Holder.mac, a]) b d d'
    | test id label data y =>
      simp only [noting]
      by_cases t : (id, label, data) ∈ G.tagged
      · rw [if_pos t]
        exact ih _ (S := { S with tests := S.tests + 1, won := _ }) (G := G) a (by simp [b, a ▸ t])
          (d.imp (fun x => x) Nat.le_succ_of_le) (Nat.le_succ_of_le d')
      rw [if_neg t]
      by_cases p : S.mac mac id label data = some y
      · by_cases r : G.tried.length < T
        · rw [if_pos r]
          exact (PMF.coe_le_one _ _).trans_eq (odds_of_leaves (hit_stays (mac := mac) (k false)
            (G := { G with tried := ((id, label, data), y) :: G.tried }) (keys := S.keys)
            ⟨((id, label, data), y), List.mem_cons_self, p⟩)).symm
        · refine (odds_of_never (leaves_mono (tests_stay (T := T) (k _) ?_) fun _ x y => y.2 x)).trans_le zero_le
          exact Nat.lt_succ_of_le (d.resolve_left r)
      · have := ih false (S := { S with tests := S.tests + 1 })
          (G := if G.tried.length < T then { G with tried := ((id, label, data), y) :: G.tried } else G)
          (by split <;> exact a) b (by split <;> simp <;> omega) (by split <;> simp <;> omega)
        refine le_of_eq_of_le ?_ this
        show odds (_ <$> (k (decide _)).serve (holder mac) _) = _
        simp only [decide_eq_false p, Bool.false_and, Bool.or_false]

/-! ## With a random function -/

/-- The chance that a try hits, given the values drawn. -/
def chance (D : Drawn) (g : Point × Bytes) : ℝ≥0∞ :=
  (D.values.lookup g.1).elim (2 ^ 256)⁻¹ fun v => ind (List.ofFn v = g.2)
def chances (D : Drawn) (l : List (Point × Bytes)) : ℝ≥0∞ := (l.map (chance D)).sum
theorem guess_le (y : Bytes) : ∑' v : Word, unif Word v * ind (List.ofFn v = y) ≤ (2 ^ 256)⁻¹ := by
  by_cases h : ∃ v : Word, List.ofFn v = y
  · obtain ⟨v, rfl⟩ := h
    rw [tsum_eq_single v fun w e => by rw [ind_neg fun x => e (List.ofFn_injective x), mul_zero], ind_pos rfl, mul_one,
      PMF.uniformOfFintype_apply]
    simp only [Fintype.card_fun, Fintype.card_fin]
    norm_num
  · simp only [fun v => ind_neg (not_exists.1 h v), mul_zero, tsum_zero, zero_le]
theorem chances_draw {D : Drawn} {x} (h : D.values.lookup x = none) (l : List (Point × Bytes)) :
    ∑' v : Word, unif Word v * chances { D with values := (x, v) :: D.values } l ≤ chances D l := by
  induction l with
  | nil => simp [chances]
  | cons g l ih =>
    simp only [chances, List.map_cons, List.sum_cons, mul_add, ENNReal.tsum_add] at ih ⊢
    refine add_le_add ?_ ih
    by_cases e : g.1 = x
    · simp only [chance, e, List.lookup_cons_self, h, Option.elim]; exact guess_le _
    · simp only [chance, List.lookup_cons, beq_false_of_ne e, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, le_refl]
/-- A value of the random function keeps a bound on what follows. -/
theorem value_le {E : Bool × Drawn → Prop} (x : Point) (f : Option Bytes → Prog PrfAsk PrfAsk.Reply Bool) (D : Drawn)
    (Ψ : Drawn → ℝ≥0∞) (none' : x.1 ∉ D.ids → odds (E <$> (f none).serve random D) ≤ Ψ D)
    (old : ∀ v, D.values.lookup x = some v → odds (E <$> (f (some (.ofFn v))).serve random D) ≤ Ψ D)
    (new : D.values.lookup x = none → ∑' v : Word, unif Word v *
      odds (E <$> (f (some (.ofFn v))).serve random { D with values := (x, v) :: D.values }) ≤ Ψ D) :
    odds (E <$> (call (R := PrfAsk.Reply) (.value x) >>= f).serve random D) ≤ Ψ D := by
  show odds (E <$> (random (.value x) D >>= fun r => (f r.1).serve random r.2)) ≤ _
  simp only [random]
  split
  · exact none' ‹_›
  · split
    · exact old _ ‹_›
    · exact (odds_draw _ _ _).trans_le (new ‹_›)
theorem hits_le (l : List (Point × Bytes)) (D : Drawn) : odds ((·.1 = true) <$> (hits l).serve random D) ≤ chances D l := by
  induction l generalizing D with
  | nil => exact (odds_of_never (p := Prog.ret (false, D)) (by simp [Leaves])).trans_le zero_le
  | cons g l ih =>
    have step (D : Drawn) (v : Word) (h : D.values.lookup g.1 = some v) : odds ((·.1 = true) <$>
        (if some (List.ofFn v) = some g.2 then pure true else hits l : Prog PrfAsk PrfAsk.Reply Bool).serve random D) ≤
        chances D (g :: l) := by
      simp only [chances, List.map_cons, List.sum_cons, chance, h, Option.elim]
      split
      · rename_i e; rw [ind_pos (Option.some.inj e)]; exact (PMF.coe_le_one _ _).trans le_self_add
      · exact (ih D).trans le_add_self
    refine value_le g.1 _ D (chances · (g :: l)) (fun _ => ?_) (step D) fun h => ?_
    · rw [if_neg (by simp)]; exact (ih D).trans le_add_self
    · exact (ENNReal.tsum_le_tsum fun v => mul_le_mul_right (step _ v List.lookup_cons_self) _).trans (chances_draw h _)
theorem ideal_le (F : Prog LinkAsk LinkAsk.Reply Unit) {G : Tries} {D : Drawn}
    (h : ∀ x, D.values.lookup x ≠ none → x ∈ G.tagged) : odds ((·.1 = true) <$> (told T F G).serve random D) ≤
      chances D G.tried + (T - G.tried.length : ℕ) * (2 ^ 256)⁻¹ := by
  induction F generalizing G D with
  | ret x => exact (hits_le _ D).trans le_self_add
  | draw l k ih =>
    refine (odds_draw _ l _).trans_le ((ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x h) _).trans_eq ?_)
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    have drawn {x : Point} (e : D.values.lookup x = none) {Φ : Word → ℝ≥0∞}
        (b : ∀ v, Φ v ≤ chances { D with values := (x, v) :: D.values } G.tried + (T - G.tried.length : ℕ) * (2 ^ 256)⁻¹) :
        ∑' v : Word, unif Word v * Φ v ≤ chances D G.tried + (T - G.tried.length : ℕ) * (2 ^ 256)⁻¹ := by
      refine (ENNReal.tsum_le_tsum fun v => mul_le_mul_right (b v) _).trans ?_
      simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact add_le_add_left (chances_draw e _) _
    have more {x : Point} {v} {l : List Point} (a : x ∈ l) (b : ∀ y ∈ G.tagged, y ∈ l) (y : Point)
        (e : ((x, v) :: D.values).lookup y ≠ none) : y ∈ l := by
      by_cases w : y = x
      · exact w ▸ a
      · exact b y (h y (by simpa [List.lookup_cons, beq_false_of_ne w] using e))
    rw [told_ask]
    cases x with
    | fresh id => exact ih () (D := { D with ids := id :: D.ids }) h
    | tag id label data =>
      simp only [noting, bind_assoc, pure_bind]
      exact value_le _ _ D (fun D => chances D G.tried + (T - G.tried.length : ℕ) * (2 ^ 256)⁻¹) (fun _ => ih _ h)
        (fun v _ => ih _ fun x e => List.mem_cons_of_mem _ (h x e)) fun e => drawn e fun v =>
          ih _ (more List.mem_cons_self fun _ => List.mem_cons_of_mem _)
    | test id label data y =>
      simp only [noting]
      split
      · rename_i t
        simp only [bind_assoc, pure_bind]
        exact value_le _ _ D (fun D => chances D G.tried + (T - G.tried.length : ℕ) * (2 ^ 256)⁻¹) (fun _ => ih _ h)
          (fun v _ => ih _ h) fun e => drawn e fun v => ih _ (more t fun _ x => x)
      · rename_i t
        split
        · rename_i r
          refine (ih false (G := { G with tried := ((id, label, data), y) :: G.tried }) h).trans_eq ?_
          have e : D.values.lookup (id, label, data) = none := by_contra fun e => t (h _ e)
          have n : T - G.tried.length = T - (G.tried.length + 1) + 1 := by omega
          simp only [chances, List.map_cons, List.sum_cons, chance, e, Option.elim, List.length_cons]
          rw [n, Nat.cast_succ]; ring
        · exact ih false h

theorem guessed : Guessed := fun mac F T => by
  have a := real_le (mac := mac) (T := T) F (S := ⟨[], [], 0, false⟩) (G := ⟨[], []⟩) rfl rfl (by simp; omega) le_rfl
  have b := ideal_le (T := T) F (G := ⟨[], []⟩) (D := ⟨[], []⟩) (by simp)
  have a' : world.Pr ((fun r => r.2.won = true ∧ ¬ T < r.2.tests) <$> F.serve (holder mac) ⟨[], [], 0, false⟩) ≤
      world.Pr ((·.1 = true) <$> (teller T F).serve (keyed mac) []) := ENNReal.toReal_mono (PMF.apply_ne_top _ _) a
  have b' : world.Pr ((·.1 = true) <$> (teller T F).serve random ⟨[], []⟩) ≤ T / 2 ^ 256 := by
    refine (ENNReal.toReal_mono (by simp [chances, ENNReal.mul_ne_top]) b).trans_eq ?_
    simp [chances, div_eq_mul_inv]
  have c := Env.pr_le_add_of_imp world.env (F.serve (holder mac) ⟨[], [], 0, false⟩) (A := (·.2.won = true))
    (B := fun r => r.2.won = true ∧ ¬ T < r.2.tests) (C := fun r => T < r.2.tests) fun _ _ x => by tauto
  unfold macWins prfAdvantage macGame
  rw [Functor.map_map, Functor.map_map]
  exact c.trans (add_le_add (a'.trans (by linarith)) le_rfl)
theorem securePrf (h : SecureMac) : SecurePrf := fun W C mac c pair N L B T A hp hN hL hA => by
  have a := h W C mac c pair N L A hp hN hL
  have b := guessed mac (forger mac c A) T
  have d : world.Pr ((T < ·.tests) <$> macGame mac (forger mac c A)) ≤ 0 := by
    rw [← (forged mac c _ A).2 B T hA]
    have := Env.pr_le_add_of_imp world.env (macGame mac (forger mac c A)) (A := (T < ·.tests))
      (B := fun S => B < S.keys.length ∨ T < S.tests) (C := fun _ => False) fun _ _ x => .inl (.inr x)
    have z : world.Pr ((fun _ => False) <$> macGame mac (forger mac c A)) = 0 := pr_zero (leaves_mono (leaves_true _) fun _ _ => id)
    exact this.trans_eq ((congrArg _ z).trans (add_zero _))
  unfold Bounded at a ⊢
  dsimp only at a ⊢
  exact ⟨by linarith [a.1], by linarith [a.2]⟩

end Refine.Nunatak.Code
