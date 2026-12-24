import LowerBounds.Reductions.Proof.Stock
/-! # Witness and control for plain reductions

A protocol whose honest side is the stock signer itself has a plain reduction with no loss, so the premises of the lower
bounds can be met. A coalition that does not draw a fresh message finds an answer of the signer with certainty, so the
premise on the message is needed. -/
noncomputable section
namespace LowerBounds.Reductions.Witness
open Common Classical Function
open scoped ENNReal
variable {PK SK Sig Coins : Type}

/-- The honest side answers each request with the stock signer. -/
abbrev relay (S : Signer PK SK Sig) : Protocol PK Bytes (Option Sig) where
  State := SK
  setup := S.keygen
  step m sk := (S.sign sk m).map (·, sk)
  request := some
/-- The reduction passes each request on to its signer. -/
def passOn (f₀ : Bytes × Sig) : ℕ → Transcript Bytes (Option Sig) → Code Sig Bytes (Option Sig)
  | 0, _ => .ret f₀
  | n + 1, v => .ask (.inr (0, v)) fun
    | .inr f => .ret f
    | .inl m => .ask (.inl m) fun s => passOn f₀ n ((m, s) :: v)

theorem random_abs {View α : Type} (ν : PMF Coins) (p : Prog View (fun _ => Coins) α) (T : Table View Coins) (φ) :
    mean (lawWith (Env.random fun _ => ν).answer p fun v => T (0, v)) φ =
      mean (lawWith (draw ν 0) p T) fun r => φ (r.1, fun v => r.2 (0, v)) := by
  have := lawWith_abs (h := draw ν 0) (h' := (Env.random fun _ : View => ν).answer) (fun T v => T (0, v)) (fun x T => by
    simp only [draw, Env.random]
    cases T (0, x) with
    | some g => exact PMF.pure_map ..
    | none =>
      refine (PMF.map_comp ..).trans (congrArg (ν.map ·) (funext fun g => Prod.ext rfl (funext fun v => ?_)))
      by_cases e : v = x <;> simp [e]) p T
  exact (congrArg (mean · φ) this.symm).trans (mean_map ..)

theorem passOn_run (S : Signer PK SK Sig) (ν : PMF Coins) (A : Adversary PK Sig Bytes (Option Sig) Coins) (pk sk f₀ n v)
    (T : Table (Transcript Bytes (Option Sig)) Coins) :
    mean (lawWith (Env.random fun _ => ν).answer ((relay S).play (A pk)
      (fun f v => S.valid pk f.1 f.2 ∧ ∀ e ∈ v, (relay S).request e.1 ≠ some f.1) n v sk) fun v => T (0, v)) (fun a => ind a.1) ≤
    mean (runA S ν pk sk A (passOn f₀ n v) T v) fun r => ind (S.valid pk r.1.1.1 r.1.1.2 ∧ (r.1.1.1, some r.1.1.2) ∉ r.2) := by
  induction n generalizing v T with
  | zero => exact (mean_pure _ _).trans_le (ind_false.trans_le zero_le)
  | succ n ih =>
    rw [passOn, runA_move]
    refine (mean_lawWith_seq _ _ (A pk v) _ _).trans_le ((random_abs ..).trans_le (mean_mono _ fun ⟨mv, T'⟩ _ => ?_))
    cases mv with
    | inr f =>
      refine (mean_pure _ _).trans_le (le_trans ?_ (Eq.ge (mean_pure _ _)))
      exact ind_mono fun h => ⟨h.1, fun e => h.2 _ e rfl⟩
    | inl m =>
      refine le_trans ?_ (runA_sign ..).ge
      exact (mean_bind ..).trans_le ((mean_map ..).trans_le (mean_mono _ fun s _ => ih _ T'))

theorem passOn_proves (S : Signer PK SK Sig) (ν : PMF Coins) (f₀ n) :
    Reduction.Proves (fun _ => passOn f₀ n []) (relay S) S ν n .id 0 := fun A _ => by
  simp only [Protocol.forges, Protocol.chance, Signer.strong, Signer.run, chance_eq, mean_bind, mean_map, lazy_eq_lawWith,
    Reduction.using, mean_lawWith_map, OrderHom.id_coe, id, Pi.zero_apply, add_zero]
  exact mean_mono _ fun k _ => passOn_run S ν A k.1 k.2 f₀ n [] fun _ => none

/-- The premises of the lower bounds hold for the stock signer itself, with no loss. -/
theorem plain_met (H expandA L) (ν : PMF Coins) (n f₀) (W : Watcher Key Common.Sig Bytes (Option Common.Sig) Coins)
    (h : W.test.Fixed) (h' : W.follow.Fixed) :
    ∃ forge, Plain H expandA L (relay (stock H expandA L)) ν n .id 0 (fun _ => passOn f₀ n []) W forge :=
  (allSignable H expandA L _ _ (relay (stock H expandA L)) fun k hk => ⟨k.2.2, (key_form hk).2.1.trans (by norm_num),
    (key_form hk).2.2.trans (by norm_num), by rw [(key_form hk).1]⟩).imp fun _ f => ⟨passOn_proves _ ν f₀ n, h, h', f⟩

/-- The kind that the hint gate watches for is not empty. -/
theorem many_hints (o : Out) (expandA L k m) :
    ∃ σ, lenient (fun _ => o) expandA L k m σ ∧ 55 < weight σ.h := by
  refine ⟨⟨take 48 o, 0, fun _ => true⟩, (valid_iff _ _ _).2 ⟨⟨?_, rfl⟩, weight_le _⟩, by simp [weight]⟩
  have : centred (0 : Vec 5 Fq) = 0 := funext fun _ => ZMod.valMinAbs_zero _
  rw [this, size_zero]; norm_num

/-- The stock verifier accepts some triple outside the stock set: here `t = 0`, and `A z` lies at the edge of its cell. -/
theorem outside_met (o : Out) (expandA L rho m) :
    ∃ σ, (stock (fun _ => o) expandA L).valid ((rho, fun _ _ _ => 261888), 0) m σ ∧
      ¬ InStockSet (fun _ => o) ((rho, fun _ _ _ => 261888), 0) σ := by
  refine ⟨⟨take 48 o, Pi.single 0 1, fun _ => false⟩, (valid_iff _ _ _).2 ⟨⟨?_, rfl⟩, by simp [weight]⟩, fun h => ?_⟩
  · refine (size_le_iff.2 fun i => size_le_of_int (e := if i = 0 then 1 else 0) (B := 1) ?_ ?_).trans_lt (by norm_num)
    · simp [Pi.single_apply]
    · split_ifs <;> simp
  · have := h.2.1
    dsimp only at this
    rw [app_one, scale_zero, sub_zero] at this
    have e : (decompose 261888).2 = 261888 := by decide +kernel
    have := (natAbs_le_size _ 0).trans_lt this
    simp only [lowBits_form, e] at this
    omega

/-! ## A session can end on a list of one point -/
section
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ)
/-- One round with a commitment that never changes: the honest side answers each request at the point `w₁ = 0`. -/
abbrev fixedPoint : Protocol Key Bytes Common.Sig where
  State := Key
  setup := (stock H expandA L).keygen.map fun k => (k.1, k.1)
  step m k := .pure (if h : ∃ σ, (stock H expandA L).valid k m σ ∧ point H k σ = 0 then h.choose else ⟨[], 0, 0⟩, k)
  request := some
/-- The coalition draws 64 bytes as the message and lists the one point. -/
def onePoint : Lister (stock H expandA L) Bytes Common.Sig Dig where
  follow _ v := List.ofFn <$> call v
  start := List.tail
  shown v := v.headD ([], ⟨[], 0, 0⟩)
  message _ _ := List.ofFn
  kind k _ _ σ := point H k σ ∈ ({0} : Finset _)
  ends k v g := ∃ σ, v = [(List.ofFn g, σ)] ∧ (stock H expandA L).valid k (List.ofFn g) σ ∧ point H k σ = 0
  sound := by rintro k _ g ⟨σ, rfl, h1, h3⟩; exact ⟨h1, rfl, Finset.mem_singleton.2 h3⟩

/-- The premises on the lister hold with `K = 1`, `b = 1` and `κ = 2^(-512)`, and the session always ends on the list. The
check runs the verifier and compares the point. -/
theorem list_met : ShortKeys (fixedPoint H expandA L) ∧ (onePoint H expandA L).follow.Reads 1 ∧
    (∀ k v m, chance (unif Dig) (fun g => (onePoint H expandA L).message k v g = m) ≤ 1 / 2 ^ 512) ∧
    1 ≤ (onePoint H expandA L).watcher.finds (fixedPoint H expandA L) (unif Dig) 2 := by
  refine ⟨fun k hk => ?_, fun _ v => (Prog.Calls.call_one v).map, fun k v m => ?_, ?_⟩
  · obtain ⟨k', hk', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hk
    exact ⟨k'.2.2, (key_form hk').2.1.trans (by norm_num), (key_form hk').2.2.trans (by norm_num), by rw [(key_form hk').1]⟩
  · have := mean_unif_set {g : Dig | List.ofFn g = m} 1 (Set.encard_le_one_iff.2 fun a b ha hb =>
      List.ofFn_injective (ha.trans hb.symm))
    rw [card_Dig, Nat.cast_one] at this
    exact (chance_eq _ _).trans_le this
  · simp only [Watcher.finds, Protocol.chance, chance_eq, mean_bind, mean_map]
    refine le_mean _ fun k hk => ?_
    have h := zero_point (H := H) (expandA := expandA) (L := L) (ω := 55) k.1 ((key_form hk).2.1.trans (by norm_num))
      ((key_form hk).2.2.trans (by norm_num)) (by rw [(key_form hk).1])
    have e0 : ∀ g, ¬ (onePoint H expandA L).ends k.1 [] g := fun g ⟨_, e, _⟩ => nomatch e
    have e1 : ∀ g, (onePoint H expandA L).ends k.1 [(List.ofFn g, (h (List.ofFn g)).choose)] g := fun g =>
      ⟨_, rfl, (h _).choose_spec.1, (h _).choose_spec.2⟩
    simp only [Protocol.play, look_eq, if_neg (e0 _), Prog.ask_seq, lazy, mean_bind]
    refine le_mean _ fun g _ => ?_
    simp only [onePoint, Prog.map_eq, Prog.bind_eq, call, Prog.bind, lazy, update_self, sample, PMF.pure_bind, dif_pos (h _),
      List.tail_cons, List.tail_nil]
    erw [if_pos (e1 g)]
    exact ((mean_pure _ _).trans ind_true).ge
end

/-! ## A session can have one possible output -/
section
variable (o : Out) (expandA : Rho → Mat) (L : ℕ)
/-- The honest side sends nothing. -/
abbrev silent : Protocol Key Bytes Unit where
  State := Unit
  setup := (stock (fun _ => o) expandA L).keygen.map fun k => (k.1, ())
  step _ _ := .pure ((), ())
  request := some
theorem zero_valid (k m) : (stock (fun _ => o) expandA L).valid k m ⟨take 48 o, 0, fun _ => false⟩ := by
  refine (valid_iff _ _ _).2 ⟨⟨?_, rfl⟩, by simp [weight]⟩
  have : centred (0 : Vec 5 Fq) = 0 := funext fun _ => ZMod.valMinAbs_zero _
  rw [this, size_zero]; norm_num
/-- Under a constant hash one triple is valid on each message, and the coalition outputs it. -/
def oneOutput : Lister (stock (fun _ => o) expandA L) Bytes Unit Dig where
  follow _ v := List.ofFn <$> call v
  start := List.tail
  shown v := ((v.headD ([], ())).1, ⟨take 48 o, 0, fun _ => false⟩)
  message _ _ := List.ofFn
  kind _ _ _ σ := σ ∈ ({⟨take 48 o, 0, fun _ => false⟩} : Finset Common.Sig)
  ends _ v g := v = [(List.ofFn g, ())]
  sound := by rintro k _ g rfl; exact ⟨zero_valid o expandA L k _, rfl, Finset.mem_singleton_self _⟩

/-- The premises on few outputs hold with `K = 1`, and each session ends in the set. -/
theorem outputs_met : (oneOutput o expandA L).follow.Reads 1 ∧
    1 ≤ (oneOutput o expandA L).watcher.finds (silent o expandA L) (unif Dig) 2 := by
  refine ⟨fun _ v => (Prog.Calls.call_one v).map, ?_⟩
  simp only [Watcher.finds, Protocol.chance, chance_eq, mean_bind, mean_map]
  refine le_mean _ fun k _ => ?_
  have e0 : ∀ g, ¬ (oneOutput o expandA L).ends k.1 [] g := fun g e => nomatch e
  simp only [Protocol.play, look_eq, if_neg (e0 _), Prog.ask_seq, lazy, mean_bind]
  refine le_mean _ fun g _ => ?_
  simp only [oneOutput, Prog.map_eq, Prog.bind_eq, call, Prog.bind, lazy, update_self, sample, PMF.pure_bind,
    List.tail_cons, List.tail_nil]
  first
    | exact ((mean_pure _ _).trans ind_true).ge
    | (erw [if_pos (show (oneOutput o expandA L).ends k.1 [(List.ofFn g, ())] g from rfl)]
       exact ((mean_pure _ _).trans ind_true).ge)
end

/-! ## Control: the message must be fresh -/

/-- A signer whose answer is one of 100 values. -/
abbrev dice : Signer Unit Unit (Fin 100) := ⟨pure ((), ()), fun _ _ => (unif (Fin 100)).map some, fun _ _ _ => True⟩
/-- A coalition that always uses the empty message, and watches for the last value that it was sent. -/
def stale : Lister dice Unit (Fin 100) Unit where
  follow _ _ := pure ()
  start v := v
  shown v := ([], (v.headD ((), 0)).2)
  message _ _ _ := []
  kind _ v _ s := s = (v.headD ((), 0)).2
  ends _ _ _ := True
  sound _ _ _ _ := ⟨trivial, rfl, rfl⟩
/-- The reduction asks its signer first and shows the answer. -/
def early : Reduction Unit (Fin 100) Unit (Fin 100) := fun _ =>
  .ask (.inl []) fun s => .ask (.inr (0, [((), s.getD 0)])) fun _ => pure ([], 0)

/-- All premises of the claim on chosen kinds hold with `ε = 1/100`, one call of each sort and no further coin, except that
the message is not fresh. The pair found is an answer of the signer with certainty. -/
theorem fresh_needed : early.Makes 1 1 ∧ stale.follow.Reads 0 ∧
    (∀ v, chance ((pure () : PMF Unit).bind fun g => (dice.sign () (stale.message () v g)).map (g, ·))
      (fun (g, o) => ∃ s, o = some s ∧ stale.kind () v g s) ≤ 1 / 100) ∧
    stale.watcher.given dice (pure ()) early = 1 := by
  refine ⟨fun _ => ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ _ => trivial, fun v => ?_, ?_⟩
  · simp only [chance_eq, mean_bind, mean_pure', mean_map, stale, Option.some.injEq, exists_eq_left', mean_ind_eq, unif_apply]
    simp
  · simp only [Watcher.given, chance_eq, Signer.run, mean_bind, mean_pure', mean_map]
    refine (runW_sign dice (pure ()) () () stale.watcher _ [] [] _ _).trans ?_
    rw [mean_map]
    refine (mean_congr _ fun s _ => ?_).trans (mean_const _ 1)
    rw [runW_move, look_eq]
    refine (mean_bind ..).trans ((mean_congr _ fun r _ => ?_).trans (mean_const _ 1))
    simp only [show ∀ v g, stale.ends () v g = True from fun _ _ => rfl, if_true]
    exact (mean_pure _ _).trans ((mean_pure _ _).trans (ind_pos ⟨_, rfl, List.mem_cons_self⟩))

end LowerBounds.Reductions.Witness
