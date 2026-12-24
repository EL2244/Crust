import Graupel.Flat.Proof.Table.Via
/-! # Flat Graupel: the table becomes uniform, at the price of the two plain problems and a factor -/
noncomputable section
namespace Graupel.Flat.Signer.Routes
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps asked)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk
variable {Q Q' S : Type} {R : Q → Type} {R' : Q' → Type} (C : Caps) (name : Published → Digest)
  (B : Published → Prog (Call Top Batch) TopReply Output)

abbrev State := (Holder × GeneratorSeed) × Tries Named Try × Unit
abbrev Seeded := GeneratorSeed × Rowed
/-- The run of the game after its first step. -/
def signed (k : Holder × GeneratorSeed) (i : Published) : Prog Top Top.Ans Bool :=
  (B i).serve (hosting C (signing C) (·.1.pk)) (k, Tries.start, ()) >>= fun y => (signing C y.2.1).forges y.2.1.1.pk y.1 y.2.2
def route (T : Table) : (z : Top) → Prog Top Top.Ans z.Ans
  | .inl z => call (Sum.inl z)
  | .inr z => written name T (fun z => call (Sum.inr z)) z
/-- The chance of a win when the five points are read from the table. -/
def won (k : Holder) (seed : Key) (r : Seeded) : ℝ≥0∞ := lazy Top.dist
  ((signed C B (k, r.1) (k.table seed r.2).toPublished).via (route name (k.table seed r.2))) (fun _ => none) true
/-- The chance of a win when the generator's seed and the rows have the distribution rows. -/
def table (rows : Holder → PMF Seeded) : ℝ≥0∞ := avg holders fun k => avg (unif Key) fun seed => avg (rows k) (won C name B k seed)
theorem table_bind (p : PMF S) (rows : S → Holder → PMF Seeded) :
    table C name B (fun k => p.bind (rows · k)) = avg p fun s => table C name B (rows s) := by
  simp only [table, avg_then, avg_comm p]
theorem table_le_one (rows : Holder → PMF Seeded) : table C name B rows ≤ 1 := by
  have one {γ : Type} (p : PMF γ) {F : γ → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : avg p F ≤ 1 :=
    (avg_le_avg fun a _ => h a).trans (avg_const p 1).le
  exact one _ fun _ => one _ fun _ => one _ fun _ => PMF.coe_le_one _ _

/-! ## The dealer's game -/
def cells (T : Table) : Tab Top.Ans :=
  put (put (put (put (put (fun _ => none) (.inr (.expandA T.ρ)) T.A) (.inr (.halvesSk T.seed)) T.halvesSk)
    (.inr (.halvesOk T.seed)) T.halvesOk) (.inr (.wMatrix (name T.toPublished))) T.wMatrix) (.inr (.zMatrix T.seed)) T.zMatrix
theorem route_eq (T : Table) : route name T = fromTable (cells name T) := by
  funext z
  rcases z with z | x | x | x | x | x
  · simp [route, fromTable, cells, put_ne]
  all_goals simp only [route, written]; split_ifs with h
  all_goals first | (subst h; simp [fromTable, cells, put_ne, put_same]) | simp [fromTable, cells, put_ne, h]
theorem lazy_cells (T : Table) (p : Prog Top Top.Ans Bool) :
    lazy Top.dist p (cells name T) = lazy Top.dist (p.via (route name T)) fun _ => none := by
  rw [route_eq, lazy_fromTable]; simp only [Option.or_none]
theorem lazy_held {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (f : V z → Prog Z V Bool) {T : Tab V} {v}
    (h : T z = some v) : lazy ν (call z >>= f) T true = lazy ν (f v) T true := congrArg (· true) (lazy_ask_some f h)
/-- The seed and the rows, real or uniform under each key. -/
def rowed (b b' : Bool) (k : Holder) : PMF Seeded := rowsOk.secret.bind fun ok => rowsSk.secret.bind fun x =>
  (rowsSk.samples b x (payloadSk x k.s k.Γ)).bind fun r => (rowsOk.samples b' ok (payloadOk x k.s.1 k.g ok)).map (seedOf x, r, ·)
theorem sign_eq : (sign C name).chance B = (table C name B (rowed true true)).toReal := by
  rw [sign, chance_on, play, bind_map_left, keyGen]
  simp only [LawfulMonad.bind_assoc, lazy_sample, bind_map_left, expand, LawfulMonad.pure_bind]
  refine congrArg _ (Eq.trans (b := avg (unif Key) fun ρ => avg (unif Key) fun seed => avg (unif Mat) fun A =>
    avg (unif rowsSk.R) fun a => avg (unif rowsOk.R) fun a' => avg testedKey fun s => avg (roundedGamma (gammaCentre s)) fun Γ =>
    avg Lock.secrets fun g => avg rowsSk.secret fun x => avg rowsOk.secret fun ok =>
    avg (rowsSk.body a x (payloadSk x s Γ)) fun b => avg (rowsOk.body a' ok (payloadOk x s.1 g ok)) fun b' =>
    avg (unif WMatrix) fun W => avg (unif ZMatrix) fun M =>
      won C name B ⟨⟨ρ, A, Common.image A s, W, M⟩, s, Γ, g⟩ seed (seedOf x, (a, b), a', b')) ?_ ?_)
  · refine congrArg _ (funext fun ρ => congrArg _ (funext fun seed => ?_))
    rw [lazy_call _ _ _ rfl]
    refine congrArg _ (funext fun A => ?_)
    rw [lazy_call _ _ _ (by simp [put_ne])]
    refine congrArg _ (funext fun a => ?_)
    rw [lazy_call _ _ _ (by simp [put_ne])]
    refine congrArg _ (funext fun a' => ?_)
    simp only [lazy_sample]
    refine congrArg _ (funext fun s => congrArg _ (funext fun Γ => congrArg _ (funext fun g => congrArg _ (funext fun x =>
      congrArg _ (funext fun ok => congrArg _ (funext fun b => congrArg _ (funext fun b' => ?_)))))))
    rw [lazy_held (v := A) _ _ _ (by simp [put_ne, put_same]), lazy_held (v := a) _ _ _ (by simp [put_ne, put_same]),
      lazy_held (v := a') _ _ _ (put_same ..), lazy_call _ _ _ (by simp [put_ne])]
    refine congrArg _ (funext fun W => ?_)
    rw [lazy_call _ _ _ (by simp [put_ne])]
    refine congrArg _ (funext fun M => ?_)
    rw [won, ← lazy_cells]
    rfl
  · simp only [table, holders, holder, rowed, Rows.samples, if_true, avg_then, avg_map, comp_def, avg_prod (α := Key),
      avg_prod (α := Mat)]
    simp only [← avg_comm (unif ZMatrix)]
    refine congrArg _ (funext fun M => congrArg _ (funext fun ρ => ?_))
    simp only [← avg_comm (unif WMatrix)]
    refine congrArg _ (funext fun W => ?_)
    rw [avg_comm (unif Key) (unif Mat)]
    refine congrArg _ (funext fun A => ?_)
    simp only [← avg_comm testedKey]
    refine congrArg _ (funext fun s => ?_)
    simp only [← avg_comm (roundedGamma _)]
    refine congrArg _ (funext fun Γ => ?_)
    simp only [← avg_comm Lock.secrets]
    refine congrArg _ (funext fun g => congrArg _ (funext fun seed => ?_))
    simp only [← avg_comm rowsOk.secret]
    refine congrArg _ (funext fun ok => ?_)
    simp only [← avg_comm rowsSk.secret]
    refine congrArg _ (funext fun x => congrArg _ (funext fun a => avg_comm ..))

/-! ## The solvers -/
theorem via_written (r : (x : Q) → Prog Q' R' (R x)) (T : Table) (other : (z : Fixed) → Prog Q R z.Ans) (z : Fixed) :
    (written name T other z).via r = written name T (fun z => (other z).via r) z := by
  rcases z with z | z | z | z | z <;> simp only [written] <;> split_ifs <;> rfl
theorem planted_eq (T : Table) (k : Holder × GeneratorSeed) : planted C name (R := R) (T, k) =
    routed (fun z => (route name T z).via fun z => call (Sum.inr z)) (signing C k) := by
  rw [signing, routed_real, planted]
  simp only [via_batch, via_call, route, Hop.via_map]
  congr 1
  funext z _
  rcases z with z | z
  · rfl
  · simp only [via_written, via_call]
theorem planted_run (T : Table) (k : Holder × GeneratorSeed) (i : Published) :
    ((B i).serve (hosting C (planted C name (R := R)) (·.2.1.pk)) ((T, k), Tries.start, ()) >>= fun y =>
      (planted C name y.2.1).forges y.2.1.2.1.pk y.1 y.2.2) =
      ((signed C B k i).via (route name T)).via fun z => call (Sum.inr z) := by
  rw [via_via]
  exact run_via (fun z => (route name T z).via fun z => call (R := Two R Top.Ans) (Sum.inr z))
    (h := hosting C (signing C) (·.1.pk)) (l := fun o s => (signing C s.1).forges s.1.1.pk o s.2)
    (h' := hosting C (planted C name) (·.2.1.pk)) (l' := fun o s => (planted C name s.1).forges s.1.2.1.pk o s.2)
    (fun s : State => ((T, s.1), s.2))
    (fun x s => by simp only [hosting, Hop.via_map, via_code, planted_eq, Functor.map_map])
    (fun a s => by simp only [via_forges, planted_eq]) (B i) (k, Tries.start, ())
theorem tabled_eq (rows : Holder → Prog Q R Seeded) : (tabled C name rows).run B () = aside Top.dist
    (sample holders >>= fun k => sample (unif Key) >>= fun seed => (rows k).via (fun x => call (Sum.inl x)) >>= fun r =>
      ((signed C B (k, r.1) (k.table seed r.2).toPublished).via (route name (k.table seed r.2))).via
        fun z => call (Sum.inr z)) := by
  refine congrArg (aside Top.dist) ?_
  simp only [← planted_run]
  exact (Law.bind_assoc ..).trans (bind_congr fun k => (Law.bind_assoc ..).trans (bind_congr fun seed => Law.bind_assoc ..))
theorem tabled_asks (rows : Holder → Prog Q R Seeded) (one : ∀ k, Asks (rows k) 1) : Asks ((tabled C name rows).run B ()) 1 := by
  rw [tabled_eq]
  exact calls_aside _ fun k _ _ _ => calls_le (p := (rows k).via _) (n := 1 * 1) (m := 0) (calls_via (one k) fun _ => calls_one _)
    (fun _ => Lock.calls_none (fun _ => calls_call _ le_rfl) _) le_rfl
theorem tell_left {Z α : Type} {V : Z → Type} (a : (x : Q) → PMF (R x)) (p : Prog Q R α) :
    (p.via fun x => call (R := Two R V) (Sum.inl x)).via (tell a) = p.via fun x => sample (a x) := by
  simp only [via_via, via_call, tell]
theorem tell_right {Z α : Type} {V : Z → Type} (a : (x : Q) → PMF (R x)) (p : Prog Z V α) :
    (p.via fun z => call (R := Two R V) (Sum.inr z)).via (tell a) = p := by
  simp only [via_via, via_call, tell, via_self]
theorem asked_tabled (secret : PMF S) (answer : S → (x : Q) → PMF (R x)) (rows : Holder → Prog Q R Seeded)
    (law : S → Holder → PMF Seeded) (h : ∀ s k (f : Seeded → Prog Top Top.Ans Bool),
      lazy Top.dist (((rows k).via fun x => sample (answer s x)) >>= f) (fun _ => none) true =
        avg (law s k) fun r => lazy Top.dist (f r) (fun _ => none) true) :
    (asked secret answer).chance (fun _ => (tabled C name rows).run B ()) =
      (table C name B fun k => secret.bind (law · k)).toReal := by
  rw [table_bind, tabled_eq]
  refine (asked_aside ..).trans (congrArg _ (congrArg _ (funext fun s => ?_)))
  simp only [Hop.via_bind, via_sample, tell_left, tell_right, lazy_sample, table, h]
  rfl

/-! ## The uniform table -/
def swapped : (z : Top) → Prog (Fixed ⊕ Mid) (Two Fixed.Ans Mid.Ans) z.Ans
  | .inl z => call (Sum.inr z)
  | .inr z => call (Sum.inl z)
theorem lazy_swapped (p : Prog Top Top.Ans Bool) :
    lazy (laws Fixed.dist Mid.dist) (p.via swapped) (fun _ => none) = lazy Top.dist p fun _ => none := by
  have := Moment.tables.1 Top (Fixed ⊕ Mid) Bool Top.Ans (Two Fixed.Ans Mid.Ans) Top.dist (laws Fixed.dist Mid.dist)
    Sum.swap (fun | .inl _ => id | .inr _ => id) p Sum.swap_leftInverse.injective (by rintro (z | z) <;> exact PMF.map_id _)
  refine Eq.trans (congrArg (fun r => lazy _ (p.via r) _) (funext fun z => ?_)) this
  rcases z with z | z <;> rfl
theorem coring_eq (T : Table) (k : Holder × GeneratorSeed) : routed (fun z => (route name T z).via swapped) (signing C k) =
    real C k.1 (fun z => call (Sum.inr (Sum.inl z))) (fun z s => (·, s) <$> (route name T z).via swapped)
      (batch C (fun z => call (Sum.inr (Sum.inr z))) k.2) := by
  rw [signing, routed_real]
  simp only [via_batch, via_call, route, swapped, Hop.via_map]
theorem second_eq (k : Holder × GeneratorSeed) : routed (fun z => call (R := Two Fixed.Ans Mid.Ans) (Sum.inr z)) (coring C k) =
    real C k.1 (fun z => call (Sum.inr (Sum.inl z))) (fun z s => (·, s) <$> call (Sum.inr z))
      (batch C (fun z => call (Sum.inr (Sum.inr z))) k.2) := by
  rw [coring, routed_real]
  simp only [via_batch, via_call, Hop.via_map]
def below := Hop.under Fixed.Ans (hosting C (coring C) (·.1.pk))
theorem core_step (T : Table) (x : Call Top Batch) (s : State) : Law.nest (toCore name).host (below C) x (T, s) =
    (fun y => (y.1, T, y.2)) <$> (hosting C (signing C) (·.1.pk) x s).via fun z => (route name T z).via swapped := by
  have pass (x : Call Mid Batch) : (fun r => (r.1.1, r.1.2, r.2)) <$> (Prog.ask (R := Two MidReply Fixed.Ans) (.inl x)
      fun v => .ret (v, T)).serve (below C) s =
      (fun r => (r.1, T, s.1, r.2)) <$> (routed (fun z => call (Sum.inr z)) (coring C s.1)).serve C s.1.1.pk x s.2 := by
    show _ <$> (second (hosting C (coring C) (·.1.pk) x s) >>= fun r => pure ((r.1, T), r.2)) = _
    rw [second, hosting, Hop.via_map, via_code, bind_map_left, _root_.map_bind]
    rfl
  obtain ⟨k, t, s⟩ := s
  simp only [hosting, Hop.via_map, via_code, coring_eq, Functor.map_map]
  rcases x with (z | z) | x | x | ⟨_, _, _⟩ | ⟨_, _⟩ | x
  · rfl
  · rcases z with z | z | z | z | z <;> simp only [Law.nest, toCore, Code.serve, real, route, written] <;> split_ifs <;> rfl
  all_goals exact (pass _).trans (by rw [second_eq]; rfl)
/-- Uniform rows beside the seed K. -/
def beside (K : GeneratorSeed) : PMF Seeded := (unif _).bind fun r => (unif _).map (K, r, ·)
theorem core_eq : (core C).chance ((toCore name).run B) = (table C name B fun _ => (unif GeneratorSeed).bind beside).toReal := by
  have run (T : Table) (k : Holder × GeneratorSeed) (i : Published) := congrArg (lazy (laws Fixed.dist Mid.dist) · (fun _ => none))
    (run_via (fun z => (route name T z).via swapped) (h := hosting C (signing C) (·.1.pk))
      (l := fun o s => (signing C s.1).forges s.1.1.pk o s.2) (h' := Law.nest (toCore name).host (below C))
      (l' := fun a s => second ((coring C s.2.1).forges s.2.1.1.pk a s.2.2)) (fun s : State => (T, s)) (core_step C name T)
      (fun a s => by rw [second, via_forges, via_forges, coring_eq, second_eq]; rfl) (B i) (k, Tries.start, ()))
  simp only [← via_via, lazy_swapped] at run
  rw [core, comp_on, chance_on]
  show (lazy (laws Fixed.dist Mid.dist) (sample holders >>= fun k => sample (unif GeneratorSeed) >>= fun K =>
    sample (unif (Key × Rowed)) >>= fun x => (B (k.table x.1 x.2).toPublished).serve (Law.nest (toCore name).host (below C))
      (k.table x.1 x.2, (k, K), Tries.start, ()) >>= fun y =>
        second ((coring C y.2.2.1).forges y.2.2.1.1.pk y.1 y.2.2.2)) (fun _ => none) true).toReal = _
  simp only [lazy_sample, run, avg_then, avg_prod (α := Key), avg_prod (α := rowsSk.R × rowsSk.R), table, beside,
    avg_map, comp_def]
  exact congrArg _ (congrArg _ (funext fun k => avg_comm ..))
theorem key_le : table C name B (rowed false false) ≤
    table C name B (fun _ => (unif GeneratorSeed).bind beside) + .ofReal (2 ^ (-1480 : ℝ)) := by
  have := avg_le_of_sets Proof.Rows.one_held.1 fun K => table_le_one C name B fun _ => beside K
  rw [← table_bind, ← table_bind] at this
  refine le_trans (le_of_eq (congrArg _ (funext fun k => ?_))) this
  simp only [rowed, Rows.samples, Bool.false_eq_true, if_false, PMF.bind_const, PMF.bind_map, comp_def, beside]

/-! ## The two problems -/
open Graupel.Seed
theorem moved (b : Bool) (T : Graupel.Rows) (x : T.Sec) (m h : T.R) :
    T.samples b x (m + h * T.into x) = (T.samples b x m).map fun y => (y.1 + h, y.2) := by
  cases b
  exacts [(Proof.Two.Sign.drawn_uniform T x m h).symm, (Proof.Two.Sign.drawn_moved T x m h).symm]
theorem opening_asks : Asks ((toOpening C name).run B ()) 1 := by
  refine tabled_asks C name B _ ?_
  exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks : Asks ((toCircular C name).run B ()) 1 := by
  refine tabled_asks C name B _ ?_
  exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
/-- The reduction to ring-LWE under the opening key is exact. -/
theorem opening_table (b : Bool) : (openingLwe b).chance (fun _ => (toOpening C name).run B ()) =
    (table C name B (rowed true b)).toReal := by
  refine (capped_chance _ _ (opening_asks C name B)).trans
    ((asked_tabled C name B _ _ _ (fun ok k => rowsSk.secret.bind fun x =>
    (Rows.samples rowsSk true x (payloadSk x k.s k.Γ)).bind fun r => (Rows.samples openingRows b ok 0).map fun y =>
      (seedOf x, r, arrangeOk y.1 + payloadOkMoved k.g, arrangeOk y.2 + (payloadOkKey x k.s.1 + payloadOkLock k.g)))
    fun s k f => ?_).trans (congrArg _ (congrArg _ (funext fun k => ?_))))
  · simp only [Hop.via_bind, Hop.via_pure, via_sample, via_call, LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
      lazy_sample, avg_then, avg_map, comp_def]
  · refine congrArg _ (funext fun ok => congrArg _ (funext fun x => congrArg _ (funext fun r => ?_)))
    refine Eq.trans ?_ (congrArg (PMF.map _) (moved b rowsOk ok ..)).symm
    refine Eq.trans ?_ (congrArg (fun p => (PMF.map _ p).map _) (arrange_samples b ok (payloadOkKey x k.s.1 + payloadOkLock k.g)))
    refine Eq.symm ((map_thrice ..).trans ?_)
    rfl
/-- The seed with rows under sk that are real or uniform, for the seed values w, beside uniform rows under ok. -/
def seeded (b : Bool) (w : Fin 3 → Graupel.Parts) (k : Holder) : PMF Seeded := (partsOf sparseTernary).bind fun S =>
  (Rows.samples rowsSk b (S, w) (payloadSk (S, w) k.s k.Γ)).bind fun r => (unif _).map (seedOf (S, w), r, ·)
theorem rowed_eq (b : Bool) : rowed b false = fun k => Seed.dealt.bind (seeded b · k) := by
  funext k
  refine Eq.trans (b := rowsSk.secret.bind fun x => (rowsSk.samples b x (payloadSk x k.s k.Γ)).bind fun r =>
    (unif _).map (seedOf x, r, ·)) ?_ (Eq.trans ?_ (PMF.bind_comm ..))
  · simp only [rowed, Rows.samples, Bool.false_eq_true, if_false, PMF.bind_const]
  · exact (PMF.bind_bind ..).trans (congrArg _ (funext fun S => (PMF.bind_bind ..).trans
      (congrArg _ (funext fun w => PMF.pure_bind ..))))
/-- The reduction to circular security is exact for seed values v + tp e. -/
theorem circular_table (b : Bool) : (circular b).chance (fun _ => (toCircular C name).run B ()) =
    (table C name B fun k => Seed.summed.bind (seeded b · k)).toReal := by
  refine (capped_chance _ _ (circular_asks C name B)).trans
    ((asked_tabled C name B _ _ _ (fun S k => seedRest.bind fun v =>
    (Rows.samples circularRows b S (payloadSk (S, 0) 0 0)).bind fun y => (unif (rowsOk.R × rowsOk.R)).map
      (seedOf (0, v), (y.1, y.2 + payloadSk (0, v) k.s k.Γ), ·)) fun s k f => ?_).trans
    (congrArg _ (congrArg _ (funext fun k => ?_))))
  · simp only [Hop.via_bind, Hop.via_pure, via_sample, via_call, LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
      lazy_sample, avg_then]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => Eq.symm ?_))
    exact avg_map ..
  · rw [Seed.summed, PMF.bind_bind]
    refine (PMF.bind_comm ..).trans (congrArg _ (funext fun v => ?_))
    rw [PMF.bind_map]
    refine Eq.trans (congrArg _ (funext fun S => ?_)) (PMF.bind_comm ..)
    simp only [key_joined]
    rw [← PMF.bind_bind, rows_split, PMF.bind_map]; rfl
theorem table_ratio {c : ℝ} (c0 : 0 ≤ c) {p p' : PMF (Fin 3 → Graupel.Parts)} (h : RatioLe (.ofReal c) p p') (b : Bool) :
    (table C name B fun k => p.bind (seeded b · k)).toReal ≤ c * (table C name B fun k => p'.bind (seeded b · k)).toReal := by
  rw [← ENNReal.toReal_ofReal c0, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (table_le_one ..))) ?_
  rw [table_bind, table_bind]
  exact mean_law_le h _
set_option exponentiation.threshold 1480 in
theorem _root_.Graupel.Flat.Signer.rows : Signer.Rows := fun C name B => by
  have fin (rows) : table C name B rows ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (table_le_one ..)
  have real := table_ratio C name B (by positivity) ratio.1 true
  have ideal := table_ratio C name B (by positivity) ratio.2 false
  have seed := toReal_le_add_ofReal (fin _) (by positivity) (key_le C name B)
  rw [← core_eq, Real.rpow_neg zero_le_two, show (1480 : ℝ) = (1480 : ℕ) by norm_num, Real.rpow_natCast, ← one_div] at seed
  rw [← rowed_eq] at real ideal
  rw [sign_eq, advantage, advantage, opening_table, opening_table, circular_table, circular_table, splitFactor]
  have a := le_abs_self ((table C name B (rowed true true)).toReal - (table C name B (rowed true false)).toReal)
  have b := le_abs_self ((table C name B fun k => Seed.summed.bind (seeded true · k)).toReal -
    (table C name B fun k => Seed.summed.bind (seeded false · k)).toReal)
  have a0 := abs_nonneg ((table C name B (rowed true true)).toReal - (table C name B (rowed true false)).toReal)
  have b0 := abs_nonneg ((table C name B fun k => Seed.summed.bind (seeded true · k)).toReal -
    (table C name B fun k => Seed.summed.bind (seeded false · k)).toReal)
  have c : (1 : ℝ) ≤ 1 + 1 / 2 ^ 126 := le_add_of_nonneg_right (by positivity)
  generalize (1 + 1 / 2 ^ 126 : ℝ) = c' at *
  generalize (1 / 2 ^ 1480 : ℝ) = e at *
  nlinarith [mul_le_mul_of_nonneg_left ideal (zero_le_one.trans c), mul_le_mul_of_nonneg_left seed (sq_nonneg c'),
    mul_le_mul_of_nonneg_left b (zero_le_one.trans c), mul_nonneg a0 (sub_nonneg.2 (one_le_pow₀ (n := 2) c)),
    mul_nonneg b0 (mul_nonneg (zero_le_one.trans c) (sub_nonneg.2 c))]
end Graupel.Flat.Signer.Routes
