import NunatakCores.Wire.All.Proof.Couple
import NunatakCores.Wire.Proof.Top
import NunatakCores.Entries.Proof.Many
/-! # The whole run, counts, many keys, and the theorem -/
noncomputable section
namespace NunatakCores.Wire.All
open Classical Function Common Common.KeyOnly Entries
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {R : Rings Γ} {α : Type} (e : Extra Γ) (C' : Finset Γ.Party) (Q : ℕ) {K : ℕ}

/-- The game of `Wire.Statement` with the tag keys that the adversary names. -/
abbrev wired (g : Bytes → Out) (key : Key) (k : Γ.Party → R.Keys) := banded (p := p) (·.1.1) fun b => wire C' Q g key (keys b k)
/-- The calls that may change these keys. -/
def changes (b : Γ.Party → R.Keys) (y : Bytes ⊕ Wire.Move p R) : ℕ := if ∀ B, y.elim (fun _ => b) (named B b) = b then 0 else 1
variable {C' Q} in
theorem wired_keeps {g key k} {b : Γ.Party → R.Keys} {c : Wire.Player p R α} (h : MoulinCores.Costs (changes b) c 0) (s) :
    lawWith (wired C' Q g key k) c (s, b) = (lawWith (wire C' Q g key (keys b k)) c s).map fun r => (r.1, r.2, b) := by
  induction c generalizing s with
  | ret a => exact (PMF.pure_map (fun r : α × _ => (r.1, r.2, b)) (a, s)).symm
  | draw l f ih => exact (bind_congr_support _ fun a ha => ih a (h a ha) s).trans (PMF.map_bind ..).symm
  | ask y f ih =>
    have z : ∀ B, y.elim (fun _ => b) (named B b) = b := by_contra fun z => by simpa [changes, z] using h.1
    simp only [lawWith, wired, banded, z, PMF.bind_map, PMF.map_bind, comp_def]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using h.2 r.1) r.2)
def held (key : Key) (k : Γ.Party → R.Keys) : (x : Bytes ⊕ Move p R) → Held p R → P (Two (fun _ => Out) Move.Shows x × Held p R)
  | .inl x, s => (·, s) <$> call x
  | .inr x, s => step e C' Q key k x s
def up : (x : Bytes ⊕ Move p R) → Two (fun _ => Out) Move.Reply x → Book p Γ → Two (fun _ => Out) Move.Shows x
  | .inl _, o, _ => o
  | .inr _, o, B => (o, B)
def outer' (x : Bytes ⊕ Move p R) (s : Entries.Notes p Γ × Book p Γ × Side p Γ) := (fun o => (up x o.1 (plain o.2.2.1), o.2)) <$> outer e Q x s
theorem hide_eq (A : Player p R α) : hide e Q A = Prod.fst <$> A.serve (outer' e Q) ({}, {}, {}) := by
  rw [hide]; congr 2; funext x s
  rcases x with x | x
  exacts [rfl, rfl]
theorem relay_costs {c : Bytes ⊕ Wire.Move p R → ℕ} (hash : ∀ x, c (.inl x) ≤ 0) (n)
    (no : ∀ y : Act p Γ, ¬ Wire.Finishes (.act n y) → (∀ B o, sends B (.act n y) o = none) → c (.inr (.act n y, {})) ≤ 0) (x N s) :
    MoulinCores.Costs c (relay e Q (.step n x, N) s) 0 := by
  refine .bind (a := 0) (b := 0) (.via (c := fun _ => 0) ?_ (.zero _ _)) (fun o => ?_) le_rfl
  · rintro (y | y)
    · exact .call (hash y)
    · cases y <;> first | exact .map (.call (no _ id fun _ o => by cases o <;> rfl)) | trivial
  · split
    exacts [.map (.call (no _ id fun _ o => by cases o <;> rfl)), trivial]
theorem run_le (ok : e.Ok) (A : Player p R α) (g : Bytes → Out) (key : Key) (k : Γ.Party → R.Keys) (φ : α → List Bytes → ℝ≥0∞) (one : ∀ a l, φ a l ≤ 1) :
    mean (lawWith (fun x s => fixed (V := fun _ => Out) g (held e C' Q key k x s)) A start) (fun r => φ r.1 r.2.1.1.2.1.signed) ≤
      mean (lawWith (wired C' Q g key k) (hide e Q A) ((({}, {}, {}), {}), ({} : Named R).bad)) fun r => φ r.1 r.2.1.1.1.signed := by
  let next (B : Book p Γ) (b : Γ.Party → R.Keys) (x : Bytes ⊕ Move p R) := x.elim (fun _ => b) (after B b)
  let kind' (x : Bytes ⊕ Move p R) (t : Rest p R × (Γ.Party → R.Keys)) := kind Q x t.1
  let core' (x : Bytes ⊕ Move p R) (t : Rest p R × (Γ.Party → R.Keys)) (u : High) :=
    (core e C' Q g key (keys t.2 k) x t.1 u).map fun r => (up x r.1 r.2.1.2.1, r.2, next t.1.1.2.1 t.2 x)
  have e1 := congrArg (mean · fun r => φ r.1 r.2.1.1.1.2.1.signed) (lawWith_abs (h := fun x s => fixed (V := fun _ => Out) g (held e C' Q key k x s))
    (h' := early (unif High) 0 kind' core') (fun t => ((((t.1.1.1, t.1.1.2.1, t.1.1.2.2.1), t.1.2), t.2), t.1.1.2.2.2)) (fun x t => by
      have := congrArg (PMF.map fun r => (up x r.1 r.2.1.1.2.1, (r.2.1, next t.1.1.2.1 t.2 x), r.2.2)) (front_early (e := e) (C' := C') (Q := Q) (g := g) (key := key)
        (k := keys t.2 k) x t.1)
      refine Eq.trans ?_ (this.trans ?_)
      · rcases x with x | x <;> simp only [held, step, front, fixed_fmap, PMF.map_comp, comp_def, next, up, Sum.elim_inl, Sum.elim_inr]
      · simp only [early, kind', core']; split <;> simp only [PMF.map_bind, PMF.map_comp, comp_def]) A start)
  have e2 := early_lazily (unif High) 0 kind' core' A (fun r => φ r.1 r.2.1.1.2.1.signed) ((({}, {}, {}), {}), ({} : Named R).bad) 0
  have e3 := mean_le_until (Doom := fun _ => False) (F := fun r => φ r.1 r.2.1.1.1.2.1.signed) (F' := fun r => φ r.1 r.2.2.1.1.1.signed)
    (h := lazily (unif High) 0 kind' core') (h' := under (wired C' Q g key k) (outer' e Q))
    (Rel := fun t u => t.1.2 = u.2.2 ∧ Tied Q g key (t.1.1, t.2) (u.1, u.2.1)) (fun _ _ d => d.elim) (by
      rintro x ⟨⟨t, b⟩, c⟩ ⟨u, s, _⟩ ⟨rfl, h⟩ -
      have l : lazily (unif High) 0 kind' core' x ((t, b), c) = (lazily (unif High) 0 (kind Q) (core e C' Q g key (keys b k)) x (t, c)).map
          fun r => (up x r.1 r.2.1.1.2.1, (r.2.1, next t.1.2.1 b x), r.2.2) := by
        simp only [lazily, kind', core']; split <;> simp only [PMF.map_bind, PMF.map_comp, comp_def]
      have r : under (wired C' Q g key k) (outer e Q) x (u, s, b) = (under (wire C' Q g key (keys b k)) (outer e Q) x (u, s)).map
          fun r => (r.1, r.2.1, r.2.2, next t.1.2.1 b x) := by
        have kk : t.1.2.1.key = s.1.1.key := by rw [h.2.2.1.2.1, ← h.1]; rfl
        rcases x with x | ⟨⟨x, st⟩ | ⟨n, x⟩, N⟩
        · simp only [under, outer, lawWith_map, lawWith_call, wired, banded, PMF.map_comp, comp_def, next, Sum.elim_inl]
        · have : named s.1.1 b (x, { N with rest := rest u.2.1 u.2.2 x }) = named t.1.2.1 b (x, N) := by cases x <;> simp only [named, kk]
          simp only [under, outer, relay, ask, lawWith_map, lawWith_call, wired, banded, PMF.map_comp, comp_def, next, Sum.elim_inr, after, this]
        · rw [under, under, wired_keeps, PMF.map_comp, PMF.map_comp]
          exacts [rfl, relay_costs e Q (fun _ => (if_pos fun _ => rfl).le) n (fun _ _ _ => (if_pos fun _ => rfl).le) ..]
      have r' : under (wired C' Q g key k) (outer' e Q) x (u, s, b) = (under (wired C' Q g key k) (outer e Q) x (u, s, b)).map
          fun r => (up x r.1 (plain r.2.1.2.1), r.2) := by simp only [under, outer', lawWith_map, PMF.map_comp, comp_def]
      rw [l, r', r, PMF.map_comp]
      exact .map ((couple ok x (t, c) (u, s) h).mono (fun _ _ z => .inr ⟨by rw [z.1, z.2.2.2.1.2.1]; rfl, rfl, z.2⟩) le_rfl le_rfl))
    (fun _ => one ..) (fun _ _ d => d.elim) (fun a t u h => by rw [h.2.2.2.1.2.1, h.2.1]; exact le_rfl) A
    (s := (((({}, {}, {}), {}), ({} : Named R).bad), fun _ => .pure 0)) (t := (({}, {}, {}), (({}, {}, {}), {}), ({} : Named R).bad))
    ⟨rfl, rfl, rfl, ⟨rfl, rfl, Rel.begin⟩, .start⟩
  simp only [mean_map] at e1
  rw [hide_eq, lawWith_map, mean_map]
  exact e1.trans_le (e2.trans_le (e3.trans_eq (mean_lawWith_serve (wired C' Q g key k) (outer' e Q) A ({}, {}, {})
    ((({}, {}, {}), {}), ({} : Named R).bad) fun r => φ r.1.1 r.2.1.1.1.signed).symm))
theorem run_eq (ok : e.Ok) (A : Player p R α) (g : Bytes → Out) (key : Key) (k : Γ.Party → R.Keys) (φ : α → List Bytes → ℝ≥0∞) (one : ∀ a l, φ a l ≤ 1) :
    mean (lawWith (fun x s => fixed (V := fun _ => Out) g (held e C' Q key k x s)) A start) (fun r => φ r.1 r.2.1.1.2.1.signed) =
      mean (lawWith (wired C' Q g key k) (hide e Q A) ((({}, {}, {}), {}), ({} : Named R).bad)) fun r => φ r.1 r.2.1.1.1.signed := by
  have whole {β : Type} (l : PMF β) (f : β → ℝ≥0∞) (h : ∀ b, f b ≤ 1) : mean l (fun b => 1 - f b) = 1 - mean l f :=
    ENNReal.eq_sub_of_add_eq (mean_ne_top _ h) (by rw [← mean_add]; simp only [tsub_add_cancel_of_le (h _), mean_const])
  have back := run_le e C' Q ok A g key k (fun a l => 1 - φ a l) fun _ _ => tsub_le_self
  rw [whole _ _ fun _ => one .., whole _ _ fun _ => one ..] at back
  exact le_antisymm (run_le e C' Q ok A g key k φ one) ((ENNReal.sub_le_sub_iff_left (mean_le_one _ fun _ => one ..) ENNReal.one_ne_top).1 back)
theorem fixed_eq (ok : e.Ok) (A : Player p R (Bytes × Sig)) (g : Bytes → Out) :
    fixed (V := fun _ => Out) g (game e C' Q A) True = fixed (V := fun _ => Out) g (Wire.game C' Q (hide e Q A)) True := by
  have deal (φ) : mean (dealt R) φ = mean (ideal Stock.key) fun key => mean (unif (Γ.Party → R.Keys)) fun k => φ (key, k) := by
    simp only [dealt, Bind.bind, Pure.pure, mean_bind, mean_pure]
  simp only [game, Wire.game, fixed_seq, fixed_draw, ← mean_ind_true, mean_bind, deal]
  refine mean_congr _ fun key _ => mean_congr _ fun k _ => ?_
  let φ (a : Bytes × Sig) (l : List Bytes) := mean (fixed (V := fun _ => Out) g (accepts call 55 key.pub.pk a.1 a.2)) fun b => ind (b ∧ a.1 ∉ l)
  have one (a l) : φ a l ≤ 1 := mean_ind_le_one _ _
  have := run_eq e C' Q ok A g key k φ one
  refine Eq.trans ?_ (this.trans (Eq.symm ?_))
  · rw [← fixed_serve]; simp only [fixed_ret, mean_pure]; rfl
  · rw [fixed_serve]
    simp only [fixed_ret, mean_pure]
    congr 2
    funext x s
    exact fixed_host k x s

theorem costs_hide {c : Bytes ⊕ Wire.Move p R → ℕ} {j n : ℕ} (hash : ∀ x, c (.inl x) ≤ j) (one : ∀ x, c (.inr x) ≤ n)
    {A : Player p R α} {h m : ℕ} (hl : Law.Calls Sum.isLeft A h) (hr : Law.Calls Sum.isRight A m) :
    MoulinCores.Costs c (hide e Q A) (j * h + (4 * j + 2 * n) * m) := by
  refine (MoulinCores.Costs.serve ?_ (.two hl hr j _) _).map
  rintro (x | ⟨x | ⟨b, x⟩, N⟩) ⟨M, B, W⟩
  · exact .map (.call (hash x))
  · exact .map (.map (.call ((one _).trans (by simp only [Sum.elim_inr]; omega))))
  · refine .map <| .bind (a := 4 * j + n) (b := n) (.via (c := Sum.elim (fun _ => j) fun _ => n) ?_
      (costs_relay e Q (j := j) (fun _ => le_rfl) (by omega) (fun _ => by simp) _ _)) (fun o => ?_) (by simp only [Sum.elim_inr]; omega)
    · rintro (y | y)
      · exact .call (hash y)
      · cases y <;> first | exact .map (.call (one _)) | trivial
    · split
      exacts [.map (.call (one _)), trivial]
theorem hides : Hides := fun _ _ _ e C' Q A ok => ⟨le_antisymm (pr_le _ _ fun g => (fixed_eq e C' Q ok A g).le)
    (pr_le _ _ fun g => (fixed_eq e C' Q ok A g).ge), fun _ _ hl hr =>
  ⟨MoulinCores.costs_iff.1 ((costs_hide e Q (j := 1) (n := 0) (fun _ => le_rfl) (fun _ => le_rfl) hl hr).le (by omega)),
    MoulinCores.costs_iff.1 ((costs_hide e Q (j := 0) (n := 1) (fun _ => le_rfl) (fun _ => le_rfl) hl hr).le (by omega))⟩⟩

/-! ## Many keys -/
variable (R) in
abbrev Dealt := Key × (Γ.Party → R.Keys)
/-- One key, with the hash beside it. -/
def oneHost (key : Dealt R) : (x : Bytes ⊕ Move p R) → Held p R → P (Two (fun _ => Out) Move.Shows x × Held p R)
  | .inl x, s => (·, s) <$> call x
  | .inr x, s => step e C' Q key.1 key.2 x s
/-- All keys. -/
def anyHost (key : Fin K → Dealt R) : (x : Bytes ⊕ Fin K × Move p R) → (Fin K → Held p R) →
    P (Two (fun _ => Out) (fun x => x.2.Shows) x × (Fin K → Held p R))
  | .inl x, st => (·, st) <$> call x
  | .inr x, st => (fun r => (r.1, update st x.1 r.2)) <$> step e C' Q (key x.1).1 (key x.1).2 x.2 (st x.1)
/-- All keys but the one at the place `k`. -/
def restHost (k : Fin K) (key : Fin K → Dealt R) : (x : Bytes ⊕ Fin K × Move p R) → (Fin K → Held p R) →
    Player p R (Two (fun _ => Out) (fun x => x.2.Shows) x × (Fin K → Held p R))
  | .inl x, st => (·, st) <$> call (R := Two (fun _ => Out) Move.Shows) (.inl x)
  | .inr x, st => if x.1 = k then (·, st) <$> call (R := Two (fun _ => Out) Move.Shows) (.inr x.2) else
      (fun r => (r.1, update st x.1 r.2)) <$> (step e C' Q (key x.1).1 (key x.1).2 x.2 (st x.1)).via fun y =>
        call (R := Two (fun _ => Out) Move.Shows) (.inl y)
def won (key : Dealt R) (a : Bytes × Sig) (s : Held p R) : P Prop := do
  pure ((← accepts call 55 key.1.pub.pk a.1 a.2) ∧ a.1 ∉ s.1.1.2.1.signed)

theorem signing_whole (A : Player p R (Bytes × Sig)) : game e C' Q A = (do
    let key ← sample (dealt R); let r ← A.serve (oneHost e C' Q key) start; won key r.1 r.2) := by
  unfold game
  refine congrArg _ (funext fun key => ?_)
  congr 2
theorem signingMany_eq (A : AnyPlayer p R K) : gameMany e C' Q A = (do
    let key ← sample (each K fun _ => dealt R); let r ← A.serve (anyHost e C' Q key) fun _ => start
    won (key r.1.1) r.1.2 (r.2 r.1.1)) := by
  unfold gameMany
  refine congrArg _ (funext fun key => ?_)
  congr 2
theorem anyKey_eq [NeZero K] (A : AnyPlayer p R K) : anyKey e C' Q A = (do
    let k ← sample (unif (Fin K)); let key ← sample (each K fun _ => dealt R)
    (·.1.2) <$> A.serve (restHost e C' Q k key) fun _ => start) := by
  unfold anyKey
  refine congrArg _ (funext fun g => congrArg _ (funext fun key => ?_))
  congr 2
theorem passes (k : Dealt R) (x : P α) (s) : (x.via fun y => call (R := Two (fun _ => Out) (Move.Shows (p := p) (R := R))) (.inl y)).serve
    (oneHost e C' Q k) s = (·, s) <$> x := by
  induction x with
  | ret a => rfl
  | draw x f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)

variable (H : Bytes → Out) (A : AnyPlayer p R K)
/-- The run of the guessing adversary at the place `g` is the run with many keys. -/
theorem run_place (g : Fin K) (k : Fin K → Dealt R) (k₀ : Dealt R) :
    (fixed (V := fun _ => Out) H ((A.serve (restHost e C' Q g k) fun _ => start).serve (oneHost e C' Q k₀) start)).map
      (fun r => (r.1.1, update r.1.2 g r.2)) =
    fixed (V := fun _ => Out) H (A.serve (anyHost e C' Q (update k g k₀)) fun _ => start) := by
  rw [fixed_lawWith]
  refine (serve_onto (g := H) _ (restHost e C' Q g k) (anyHost e C' Q (update k g k₀)) (fun s t => update s g t)
    (fun _ _ => True) ?_ A _ start trivial).1.trans (by rw [update_eq_self])
  rintro (x | c) s t -
  · rw [← fixed_lawWith]
    exact ⟨PMF.pure_map .., fun _ _ => trivial⟩
  · refine ⟨?_, fun _ _ => trivial⟩
    rw [← fixed_lawWith, restHost, anyHost, fixed_map]
    by_cases z : c.1 = g
    · obtain ⟨j, c⟩ := c
      obtain rfl : j = g := z
      rw [if_pos rfl, update_self, update_self, serve_map, serve_call, fixed_map, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun r => by simp only [comp_apply, update_idem])
    · rw [if_neg z, update_of_ne z, update_of_ne z, ← via_map, passes, fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun r => by simp only [comp_apply, update_comm z])

variable [NeZero K]
theorem fixed_places : fixed (V := fun _ => Out) H (gameMany e C' Q A) True ≤
    K * fixed (V := fun _ => Out) H (game e C' Q (anyKey e C' Q A)) True := by
  have one (k₀ : Dealt R) : mean (fixed (V := fun _ => Out) H ((anyKey e C' Q A).serve (oneHost e C' Q k₀) start))
      (fun r => fixed (V := fun _ => Out) H (won k₀ r.1 r.2) True) =
      mean (unif (Fin K)) fun g => mean (each K fun _ => dealt R) fun k =>
        mean (fixed (V := fun _ => Out) H (A.serve (anyHost e C' Q (update k g k₀)) fun _ => start)) fun r =>
          fixed (V := fun _ => Out) H (won k₀ r.1.2 (r.2 g)) True := by
    rw [anyKey_eq]
    show mean (PMF.bind _ fun g => PMF.bind _ fun k => fixed H (Prog.serve _ ((·.1.2) <$> A.serve (restHost e C' Q g k) _) _)) _ = _
    simp only [mean_bind]
    refine mean_congr _ fun g _ => mean_congr _ fun k _ => ?_
    rw [← run_place, KeyOnly.mean_map', serve_map, fixed_map, KeyOnly.mean_map']
    simp only [update_self]
  rw [signingMany_eq, signing_whole]
  simp only [fixed_bind, fixed_sample, bind_true, one]
  rw [mean_comm, mean_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by exact_mod_cast NeZero.ne K) (ENNReal.natCast_ne_top K)]
  refine le_trans (mean_mono _ fun k _ => mean_mono _ fun r _ => Finset.single_le_sum
    (f := fun g => fixed (V := fun _ => Out) H (won (k g) r.1.2 (r.2 g)) True) (fun _ _ => zero_le) (Finset.mem_univ r.1.1)) ?_
  simp only [mean_sum]
  refine Finset.sum_le_sum fun g _ => le_of_eq ?_
  rw [mean_each_update _ g]; simp only [update_self]

omit [NeZero K] in
theorem costs_move (key : Key) (k : Γ.Party → R.Keys) (x : Move p R) (s : State p R) : MoulinCores.Costs (fun _ => 1) (move e C' Q key k x s) 4 := by
  obtain ⟨⟨M, B, s⟩, W⟩ := s
  obtain ⟨⟨x, st⟩ | ⟨n, x⟩, N⟩ := x
  · rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | h
    · simp only [move]; split
      exacts [.ite (.ite (.map (.sample _ _)) trivial) trivial, trivial]
    · rw [move_other h]; exact .bind (b := 0) (Entries.costs_move e Q key _ _) (fun _ => .map (.sample _ _)) le_rfl
  · exact (Entries.costs_move e Q key _ _).map
theorem many : Pr (gameMany e C' Q A) ≤ K * Pr (game e C' Q (anyKey e C' Q A)) := by
  have h := Whole.lift (fun _ : Bytes => unif Out) _ _ (pure False) (pure False) K 0 fun g => by
    simpa only [fixed_false, add_zero] using fixed_places e C' Q g A
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, add_zero] at h
  simp only [← law_eq_lazy] at h
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) (PMF.apply_ne_top _ _)) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
theorem any_calls {h m : ℕ} (hl : Law.Calls Sum.isLeft A h) (hr : Law.Calls Sum.isRight A m) :
    Law.Calls Sum.isLeft (anyKey e C' Q A) (h + 4 * m) ∧ Law.Calls Sum.isRight (anyKey e C' Q A) m := by
  constructor <;> rw [anyKey_eq]
  · refine MoulinCores.costs_iff.1 fun g _ key _ => (MoulinCores.Costs.serve ?_ (MoulinCores.Costs.two hl hr 1 4) _).map.le (by omega)
    rintro (x | x) st
    · exact (MoulinCores.Costs.call le_rfl).map
    · exact .ite (.map (.call (Nat.zero_le _))) (.map (.via (fun _ => .call le_rfl) (costs_move e C' Q _ _ _ _).map))
  · refine MoulinCores.costs_iff.1 fun g _ key _ => (MoulinCores.Costs.serve ?_ (MoulinCores.Costs.two hl hr 0 1) _).map.le (by omega)
    rintro (x | x) st
    · exact (MoulinCores.Costs.call le_rfl).map
    · refine .ite (.map (.call ?_)) (.map (.via (fun _ => .call ?_) (.zero _ _))) <;> exact le_rfl
/-- From many keys to the game on messages with one key and one hidden signer. -/
theorem to_wire (ok : e.Ok) {h m : ℕ} (hl : Law.Calls Sum.isLeft A h) (hr : Law.Calls Sum.isRight A m) :
    Pr (gameMany e C' Q A) ≤ K * Pr (Wire.game C' Q (hide e Q (anyKey e C' Q A))) ∧
    Law.Calls Sum.isLeft (hide e Q (anyKey e C' Q A)) (h + 8 * m) ∧ Law.Calls Sum.isRight (hide e Q (anyKey e C' Q A)) (2 * m) :=
  let a := any_calls e C' Q A hl hr; let b := hides p Γ R e C' Q (anyKey e C' Q A) ok
  ⟨(many e C' Q A).trans (mul_le_mul_of_nonneg_left b.1.le (Nat.cast_nonneg _)), (show h + 4 * m + 4 * m = h + 8 * m by omega) ▸ b.2 _ _ a.1 a.2⟩
theorem unforgeable (wire : Wire.Unforgeable) : Unforgeable := fun p Γ R e C' Q K _ A h m ε okp ok rings sub card hl hr => by
  obtain ⟨a, b, c⟩ := to_wire e C' Q A ok hl hr
  have := wire p Γ R C' Q _ _ _ ε okp ok.parties rings sub card b c
  rw [show h + 8 * m + 4 * (2 * m) = h + 16 * m by omega] at this
  exact a.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast this) (Nat.cast_nonneg _))
theorem inNumbers (wire : Wire.InNumbers) : InNumbers := fun p Γ R e C' Q K _ A h m ε okp ok rings sub card hl hr hQ hh hm masks => by
  obtain ⟨a, b, c⟩ := to_wire e C' Q A ok hl hr
  have := wire p Γ R C' Q _ _ _ ε okp ok.parties rings sub card b c hQ (by omega) (by omega) masks
  refine a.trans (mul_le_mul_of_nonneg_left (this.trans_eq ?_) (Nat.cast_nonneg _))
  push_cast; ring
end NunatakCores.Wire.All
