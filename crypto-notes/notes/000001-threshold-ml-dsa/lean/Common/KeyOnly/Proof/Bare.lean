import Common.KeyOnly.Proof.BareTables
/-! # A forger on a bare `μ`: the two worlds -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
open scoped ENNReal
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type}

def accAt (f : Bytes → Out) (pk : PK) (mu : Bytes) (s : Sig) : Prop :=
  (size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 (f (mu ++ w1Encode (wOf f pk s)))) ∧ weight s.h ≤ 55
/-- The forger's run and the verdict, for one key. -/
def trial (B : Public → P (Dig × Sig)) (k : Public) : P Bool := do
  let a ← B k; (fun b => @decide b (propDecidable b)) <$> acceptsAt call k.pk (List.ofFn a.1) a.2
theorem pure_decide (a : Prop) : (PMF.pure (@decide a (propDecidable a)) : PMF Bool) true = ind a := by
  rw [← mean_ind_eq, mean_pure]; exact ind_congr decide_eq_true_iff
theorem fixed_trial {g : (z : Z) → V z} {r : Bytes → Prog Z V Out} {f : Bytes → Out} (e : ∀ x, fixed g (r x) = .pure (f x))
    (B k) : fixed g ((trial B k).via r) true =
      mean (fixed (V := fun _ => Out) f (B k)) fun a => ind (accAt f k.pk (List.ofFn a.1) a.2) := by
  rw [fixed_via g r f e]
  simp only [trial, acceptsAt, KeyOnly.fixed_bind, KeyOnly.fixed_map, fixed_call, PMF.pure_bind, KeyOnly.fixed_pure, PMF.pure_map]
  refine mean_congr _ fun a _ => ?_
  exact (pure_decide _).trans rfl
abbrev Cells (_ : Dig) : Type := Dig × (Tail → Out)
def route (x : Bytes) : Prog (Dig ⊕ Bytes) (Two Cells fun _ => Out) Out := if x.length = 832 then
  .ask (.inl (head x)) fun y => .ret (y.2 (tail x)) else .ask (.inr x) .ret
def toFactor (ι : PMF Key) : Layer Public (fun _ : Bytes => Out) (Dig × Sig) Unit Cells Bool where
  σ := Public
  Z := Bytes
  V _ := Out
  ν _ := unif Out
  first _ := (fun k => (k.pub, k.pub)) <$> sample ι
  host x s := (·, s) <$> route x
  last a k := ((fun b => @decide b (propDecidable b)) <$> acceptsAt call k.pk (List.ofFn a.1) a.2).via route
theorem run_toFactor (ι B) : (toFactor ι).run B = fun _ => aside (fun _ => unif Out)
    (.draw ι fun k => (trial B k.pub).via route) := by
  funext u
  refine congrArg (aside fun _ => unif Out) (congrArg (Prog.draw ι) (funext fun k => ?_))
  have (p : P (Dig × Sig)) : p.serve (toFactor ι).host k.pub = (·, k.pub) <$> p.via route := serve_still ..
  refine (congrArg (· >>= _) (this _)).trans ?_
  rw [trial, via_bind]; exact Law.map_bind ..
theorem bounds_toFactor (ι) {B : Public → P (Dig × Sig)} {v : Gains} (h : v.Bounds (fun _ => true) B) :
    (v.under (max · 1) 2).Bounds (fun _ => true) ((toFactor ι).run B) := by
  have one (x) : (route x).Calls (onBelow fun _ => true) 1 := by
    unfold route; split_ifs
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  have none (p : P (Dig × Sig)) : Law.Calls (fun _ => !true) p 0 := (Prog.Calls.none p 0).law
  refine (Pass.passes _ _ _ _ _ _ _ _ (toFactor ι) _ _ _ fun x s _ => ⟨route x, rfl, fun k => ?_⟩).1 (some_key.map (·.pub)) _ v _
    ((Pass.owns _ _ _ _ _ _ _ _ _ _ _ _ 0 fun i => none _).2.1 (fun _ _ => 2) _ ⟨fun _ _ _ => le_rfl, fun _ _ _ h => absurd rfl h,
      fun a s m => ?_⟩) h
  · unfold route; split_ifs
    · exact ⟨rfl, le_max_left .., fun _ => trivial⟩
    · exact ⟨le_max_right .., fun _ => trivial⟩
  · refine (Prog.Calls.via (k := 1) (o := fun _ => true) (m := 2) one (Prog.Calls.map ?_)).law
    exact (Prog.Calls.call_one _).bind fun _ => (Prog.Calls.call_one _).bind fun _ => Prog.Calls.pure _ 0
/-- A draw comes first in both programs. -/
theorem lazy_first (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (p : PMF β) {f : β → Prog Z V Bool} {f' : β → Prog Z' V' Bool}
    (h : ∀ b, lazy ν (f b) (fun _ => none) true = lazy ν' (f' b) (fun _ => none) true) :
    lazy ν (.draw p f) (fun _ => none) true = lazy ν' (.draw p f') (fun _ => none) true := mean_congr p fun b _ => h b

/-! ## The world of uniform pairs is the forger's game -/
instance {X Y : Type} {U : X → Type} {W : Y → Type} [∀ z, Countable (U z)] [∀ z, Countable (W z)] : ∀ z, Countable (Two U W z)
  | .inl _ => inferInstance
  | .inr _ => inferInstance
theorem unif_same (i i' : Fintype β) (n n' : Nonempty β) : @unif β i n = @unif β i' n' := by
  rw [Subsingleton.elim i i']
theorem upd_self (T : (z : Z) → V z) (z : Z) (v : V z) : update T z v z = v := update_self ..
theorem upd_ne (T : (z : Z) → V z) {z y : Z} (h : y ≠ z) (v : V z) : update T z v y = T y := update_of_ne h ..
def val {O : Type} {W : O → Type} (m : (z : O) → W z → Out) : (c : Paired O) → Two W (fun _ => Out) c → Out
  | .inl z, o => m z o
  | .inr _, o => o
def second' : (z : Bytes ⊕ Dig) → Two (fun _ => Out) Cells z → Two (fun _ => Out) (fun _ => Tail → Out) z
  | .inl _, o => o
  | .inr _, y => y.2
theorem world_false (ν : (z : Dig) → PMF (Cells z)) (hν : ∀ z, ν z = unif _) (p : P Bool) :
    lazy (laws (fun _ : Bytes => unif Out) ν) ((p.via route).via (flatten (V := Cells) call)) (fun _ => none) true =
      lazy (fun _ => unif Out) p (fun _ => none) true := by
  rw [← relabel (ν' := laws (fun _ : Bytes => unif Out) fun _ : (_ : Dig) × Tail => unif Out) (m := fun x => val (fun _ o => o) (cut x))
      cut_inj (fun x => by generalize cut x = c; cases c <;> exact PMF.map_id _) p (fun _ => none) (fun _ => none) fun _ => rfl,
    ← tables.2.1 Bytes Dig Bool _ _ (fun _ => Tail) fun _ _ => Out,
    ← relabel (ν' := laws (fun _ : Bytes => unif Out) ν) (e := id) (m := second') injective_id (fun z => ?_) _ (fun _ => none) (fun _ => none)
      fun _ => rfl]
  · refine lazy_congr _ fun G => ?_
    let f : Paired Bytes → Out := fun | .inl x => G (.inl x) | .inr c => (G (.inr c.1)).2 c.2
    rw [via_via, via_via, via_via, fixed_via G _ (fun x => f (cut x)) fun x => ?_, fixed_via G _ (fun x => f (cut x)) fun x => ?_]
    · generalize cut x = c; cases c <;> rfl
    · unfold route cut; split_ifs <;> rfl
  · rcases z with x | a
    · exact PMF.map_id _
    · show (ν a).map Prod.snd = _
      rw [hν]; exact Ladder.unif_snd.trans (unif_same _ _ _ inferInstance)

/-! ## The world of small range is the reduction's game -/
abbrev Parts : Paired (Bytes ⊕ Dig) → Type := Two (Two (fun _ => Out) fun _ => Dig) fun _ => Out
def split (x : Bytes) : Prog (Paired (Bytes ⊕ Dig)) Parts Out := if x.length = 832 then
  .ask (.inl (.inr (head x))) fun y => .ask (.inr ⟨y, tail x⟩) .ret else .ask (.inl (.inl x)) .ret
def partLaw : (z : Paired (Bytes ⊕ Dig)) → PMF (Parts z) :=
  laws (laws (fun _ => unif Out) fun _ => unif Dig) fun _ => unif Out
abbrev Small := SmallRange.Cell Dig Dig fun _ : Unit => Tail → Out
instance : ∀ z, Countable (Small z)
  | .inl _ => inferInstance
  | .inr _ => inferInstance
def regroup : (Bytes ⊕ Dig) ⊕ Dig → Bytes ⊕ Dig ⊕ Unit × Dig
  | .inl (.inl x) => .inl x
  | .inl (.inr a) => .inr (.inl a)
  | .inr y => .inr (.inr ((), y))
def same : (z : (Bytes ⊕ Dig) ⊕ Dig) → Two (fun _ => Out) Small (regroup z) →
    Two (Two (fun _ => Out) fun _ => Dig) (fun _ => Tail → Out) z
  | .inl (.inl _), o => o
  | .inl (.inr _), o => o
  | .inr _, o => o
theorem world_true (ν : (z : Dig ⊕ Unit × Dig) → PMF (Small z)) (h1 : ∀ a, ν (.inl a) = unif Dig)
    (h2 : ∀ c, ν (.inr c) = unif (Tail → Out)) (p : P Bool) :
    lazy (laws (fun _ : Bytes => unif Out) ν) ((p.via route).via (flatten (SmallRange.factored fun _ => ()))) (fun _ => none) true =
      lazy partLaw (p.via split) (fun _ => none) true := by
  rw [partLaw, ← tables.2.1 (Bytes ⊕ Dig) Dig Bool _ _ (fun _ => Tail) fun _ _ => Out,
    ← relabel (ν' := laws (fun _ : Bytes => unif Out) ν) (e := regroup) (m := same) ?_ (fun z => ?_) _ (fun _ => none) (fun _ => none)
      fun _ => rfl]
  · refine lazy_congr _ fun G => ?_
    let f (x : Bytes) : Out := if x.length = 832 then G (.inr (.inr ((), G (.inr (.inl (head x)))))) (tail x) else G (.inl x)
    rw [via_via, via_via, via_via, fixed_via G _ f fun x => ?_, fixed_via G _ f fun x => ?_]
    · unfold split f; split_ifs <;> rfl
    · unfold route f; split_ifs <;> rfl
  · rintro ((x | a) | y) ((x' | a') | y') h <;> cases h <;> rfl
  · rcases z with (x | a) | y
    · exact PMF.map_id _
    · exact (PMF.map_id _).trans (h1 a)
    · exact (PMF.map_id _).trans ((h2 _).trans (unif_same _ _ _ inferInstance))
def part : (z : Paired (Bytes ⊕ Dig)) → Out → Parts z
  | .inl (.inl _), o => o
  | .inl (.inr _), o => digOf o
  | .inr _, o => o
def placed (pre : Bytes) (pk : PK) (q : Prog (Paired (Bytes ⊕ Dig)) Parts Bool) : P Bool :=
  .ask pk.encode fun o => q.via fun z => part z <$> call (place pre (take 64 o) z)
theorem move_fixed {n : ℕ} {x : Bytes} (h : x.length ≠ n) (h' : x.length ≠ 832) (h'' : x.length < 2000) : move n x = x :=
  if_neg (by omega)
theorem to_hash {pre : Bytes} (hp : pre.length < 704) (pk : PK) (q : Prog (Paired (Bytes ⊕ Dig)) Parts Bool) :
    lazy partLaw q (fun _ => none) true = lazy (fun _ => unif Out) (placed pre pk q) (fun _ => none) true := by
  rw [← lazy_congr partLaw (p := .ask (.inl (.inl pk.encode)) fun _ => q) (p' := q) fun _ => rfl, placed, lazy_ask_none _ rfl,
    lazy_ask_none _ rfl]
  refine mean_congr (unif Out) fun o _ => congrArg (· true) (relabel (place_inj hp (length_take (by norm_num) o)) (fun z => ?_) q _ _
    fun z => ?_).symm
  · rcases z with (x | a) | y
    · exact PMF.map_id _
    · exact law_digOf
    · exact PMF.map_id _
  · have fix : place pre (take 64 o) (.inl (.inl pk.encode)) = pk.encode :=
      move_fixed (by rw [PK.length_encode]; omega) (by rw [PK.length_encode]; omega) (by rw [PK.length_encode]; omega)
    by_cases e : z = .inl (.inl pk.encode)
    · subst e; rw [upd_self, fix, upd_self]; rfl
    · rw [upd_ne _ e, upd_ne _ fun a => e (place_inj hp (length_take (by norm_num) o) (a.trans fix.symm))]; rfl
def bent (g : Bytes → Out) (pre tr x : Bytes) : Out := if x.length = 832 then
  g (take 64 (g (tr ++ (pre ++ x.take 64))) ++ x.drop 64) else g (move (128 + pre.length) x)
theorem accAt_bent {g pre pk} {mu : Dig} {s : Sig} (h : accAt (bent g pre (tr g pk)) pk (List.ofFn mu) s) :
    acc g pk (pre ++ List.ofFn mu) s := by
  obtain ⟨⟨hz, hc⟩, hw⟩ := h
  have len : s.ct.length = 48 := by rw [hc, length_take (by norm_num)]
  have e : bent g pre (tr g pk) s.ct = g s.ct := by rw [bent, if_neg (by omega), move_fixed (by omega) (by omega) (by omega)]
  rw [bent, if_pos (by rw [List.length_append, List.length_ofFn, length_w1Encode]), List.take_left' (List.length_ofFn ..),
    List.drop_left' (List.length_ofFn ..)] at hc
  unfold wOf at hc; rw [e] at hc
  exact ⟨⟨hz, hc⟩, hw⟩
def forgedOn (ι : PMF Key) (B : Public → P (Bytes × Sig)) : P Prop := do
  let k ← sample ι; let a ← B k.pub
  accepts call 55 k.pub.pk a.1 a.2
def forged (χ : PMF Pair) (B : Public → P (Bytes × Sig)) : P Prop := forgedOn (ideal χ) B
theorem forged_eq (χ B) : Pr (forged χ B) = World.rom.nma true χ 55 B := by
  refine Eq.trans ?_ (Ladder.nma_eq (W := World.rom) true χ 55 B).symm
  rw [← Ladder.rom_pr]
  refine Ladder.Same.pr ?_ _
  refine Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun a => ?_)
  exact Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun s => Ladder.Same.sample_pure _ _)
theorem placed_le (ι : PMF Key) (pre B) : (lazy (fun _ => unif Out) (.draw ι fun k => placed pre k.pub.pk ((trial B k.pub).via split))
    (fun _ => none) true).toReal ≤ Pr (forgedOn ι (toMessage pre B)) := by
  have dec (g : Bytes → Out) (p : P Prop) : fixed (V := fun _ => Out) g ((fun b => @decide b (propDecidable b)) <$> p) true =
      fixed (V := fun _ => Out) g p True := by
    rw [KeyOnly.fixed_map, ← mean_ind_true]; exact mean_congr _ fun a _ => pure_decide a
  rw [← lazy_same fun g => dec g _]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_le _ _ ((fun b => @decide b (propDecidable b)) <$>
    forgedOn ι (toMessage pre B)) (.ret false) 1 0 fun g => ?_).trans (le_of_eq ?_))
  · rw [one_mul, add_zero, dec]
    refine le_trans ?_ le_self_add
    simp only [forgedOn, toMessage, KeyOnly.fixed_bind, fixed_sample, fixed_call, PMF.pure_bind, KeyOnly.fixed_pure,
      fixed_accepts (fixed_call g), PMF.bind_bind, KeyOnly.bind_true, pure_true]
    refine mean_mono _ fun k _ => ?_
    rw [fixed_via g _ (bent g pre (tr g k.pub.pk)) fun x => by unfold bend bent; split_ifs <;> rfl]
    refine le_trans (le_of_eq ((congrArg (fixed g · true) (via_via ..)).trans
      (fixed_trial (f := bent g pre (tr g k.pub.pk)) (fun x => ?_) B k.pub))) (mean_mono _ fun a _ => ind_mono accAt_bent)
    unfold split bent; split_ifs with h
    · rw [← ofFn_head h, ← ofFn_tail h, ← ofFn_digOf]; rfl
    · rfl
  · rw [one_mul, add_zero, show lazy _ (Prog.ret false) _ true = 0 by simp [lazy], add_zero]
theorem bare_on (ι : PMF Key) {pre : Bytes} {B : Public → P (Dig × Sig)} {v : Gains} (hp : pre.length < 704)
    (bounds : v.Bounds (fun _ => true) B) : Pr (sample ι >>= fun k => B k.pub >>= fun a => acceptsAt call k.pub.pk (List.ofFn a.1) a.2) ≤
    Pr (forgedOn ι (toMessage pre B)) + v.factor 1 2 (2 ^ 512) := by
  have main := factors Dig Unit Dig (fun _ => Tail → Out) (fun _ => ()) _ _ (2 ^ 512) false (by positivity)
    (le_of_eq (by exact_mod_cast card_Dig.symm)) (bounds_toFactor ι bounds)
  rw [run_toFactor] at main
  have no := (chance_flat (V := Cells) (fun _ => unif _) (fun _ : Bytes => unif Out) call
    (.draw ι fun k => (trial B k.pub).via route)).trans (congrArg _ (lazy_first _ (fun _ => unif Out) _
      fun k => world_false _ (fun _ => rfl) (trial B k.pub)))
  have yes := (chance_flat (V := Small) (fun | .inl _ => unif Dig | .inr _ => unif (Tail → Out)) (fun _ : Bytes => unif Out)
    (SmallRange.factored fun _ => ()) (.draw ι fun k => (trial B k.pub).via route)).trans (congrArg _
      (lazy_first _ (fun _ => unif Out) _ fun k => (world_true _ (fun _ => rfl) (fun _ => rfl) _).trans (to_hash hp k.pub.pk _)))
  rw [← lazy_same (p := .draw ι fun k => trial B k.pub) fun g => ?_]
  · refine no.ge.trans (main.trans (add_le_add (le_trans (le_of_eq ?_) (yes.le.trans (placed_le ..))) (le_of_eq ?_)))
    · refine congrArg (Game.chance · _) ?_
      show Hop.box _ _ _ _ = _
      congr 1; funext z; rcases z with a | c <;> rfl
    · simp only [Gains.under, max_self, zero_add, one_mul]
  · simp only [acceptsAt, KeyOnly.fixed_bind, fixed_sample, fixed_call, PMF.pure_bind, KeyOnly.fixed_pure,
      KeyOnly.bind_true, pure_true]
    exact mean_congr _ fun k _ => (congrArg (fixed g · true) (via_self _).symm).trans (fixed_trial (fixed_call g) B k.pub)
theorem bare_le : Bare := fun χ _ _ _ hp bounds => forged_eq χ _ ▸ bare_on (ideal χ) hp bounds
theorem bend_calls (pre tr x : Bytes) : (bend pre tr x).Calls (fun _ => true) 2 := by
  unfold bend
  split_ifs
  · exact Prog.Calls.bind (a := 1) (b := 1) (Prog.Calls.call_one _) fun _ => Prog.Calls.call_one _
  · exact (Prog.Calls.call_one _).mono (by omega)
theorem bareCosts : BareCosts := ⟨fun _ _ _ => rfl, fun pre B q h k => by
  unfold toMessage
  exact (Prog.Calls.bind (Prog.Calls.call_one _) fun o =>
    Prog.Calls.bind (Prog.Calls.via (k := 2) (fun x => bend_calls pre _ x) (h k)) fun a => Prog.Calls.pure _ 0).mono (by omega)⟩
end Common.KeyOnly
