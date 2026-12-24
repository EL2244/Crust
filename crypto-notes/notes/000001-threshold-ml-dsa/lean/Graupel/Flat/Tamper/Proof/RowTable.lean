import Graupel.Flat.Tamper.Proof.RowStages
import Graupel.Proof.IdealKeygen.RowLaws
open Common.Hop
/-! # Flat Graupel after a choice and a change: the game with the ideal signer and the two solvers, as laws at the choice -/
noncomputable section
namespace Graupel.Flat.Tamper.Stages
open Classical Function Common
open Graupel.Proof.Sign (Caps asked)
open Graupel.Tamper (Named any late mm mb bm)
open Graupel.IdealKeygen (drawn half)
open Graupel.Flat.Signer hiding late drawn Named early
open Graupel.Flat.Signer.Routes hiding route cells route_eq lazy_cells won table
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk

def route (t : Table) : (z : Top) → Run z.Ans
  | .inl z => call (Sum.inl z)
  | .inr z => kept t (fun z => call (Sum.inr z)) z
def cells (t : Table) : Tab Top.Ans :=
  Routes.put (Routes.put (Routes.put (Routes.put (fun _ => none) (.inr (.expandA t.ρ)) t.A) (.inr (.halvesSk t.seed)) t.halvesSk)
    (.inr (.halvesOk t.seed)) t.halvesOk) (.inr (.zMatrix t.seed)) t.zMatrix
theorem route_eq (t : Table) : route t = fromTable (cells t) := by
  funext z
  rcases z with z | x | x | x | x | x
  · simp [route, fromTable, cells, Routes.put_ne]
  all_goals simp only [route, kept, written]
  all_goals first
    | (split_ifs with h <;> first | (subst h; simp [fromTable, cells, Routes.put_ne, Routes.put_same]) | simp [fromTable, cells, Routes.put_ne, h])
    | simp [fromTable, cells, Routes.put_ne]
theorem put_comm {Z : Type} {V : Z → Type} (T : Tab V) {z z' : Z} (h : z ≠ z') (v v') :
    Routes.put (Routes.put T z v) z' v' = Routes.put (Routes.put T z' v') z v := update_comm h ..
theorem via_kept {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (t : Table)
    (other : (z : Fixed) → Prog Q R z.Ans) (z : Fixed) : (kept t other z).via r = kept t (fun z => (other z).via r) z := by
  have e := via_written (fun _ => 0) r t other z
  cases z <;> first | exact e | rfl
theorem lazy_cells (t : Table) (p : Run Bool) : lazy Top.dist p (cells t) = lazy Top.dist (p.via (route t)) fun _ => none := by
  rw [route_eq, Routes.lazy_fromTable]; simp only [Option.or_none]

variable {G : Drawing} (K : Caps) (B : Published → Both G.X)
/-- The table with the halves c1 in a, and no halves c0. -/
abbrev plant (k : Holder) (seed : Key) (a : Bodies) : Table := k.table seed ((a.1, 0), a.2, 0)
/-- The chance of a win for the holder k and the halves c1 in a, where law gives the reply to the choice. -/
def won (k : Holder) (seed : Key) (a : Bodies) (law : Law G.X) : ℝ≥0∞ :=
  value K (cells (plant k seed a)) (B ⟨k.ρ, k.t, seed, 0, 0⟩) law
def spread (f : Holder → Key → ℝ≥0∞) : ℝ≥0∞ := avg Signer.holders fun k => avg (unif Key) (f k)
def table (law : Holder → Bodies → Law G.X) : ℝ≥0∞ := spread fun k seed =>
  avg (unif rowsSk.R) fun a => avg (unif rowsOk.R) fun a' => won K B k seed (a, a') (law k (a, a'))
/-- The reply, with the holder and the seed that the change moves. -/
def settled (b : Bodies) (k : Holder) (γ : Gamma) (S : GeneratorSeed) : Bodies × Next :=
  (b, fun d W => .pure (d.move W ({ k with Γ := γ }, S)))
theorem won_avg {β : Type} (k seed a) (μ : PMF β) (law : β → Law G.X) :
    avg μ (fun b => won K B k seed a (law b)) = won K B k seed a fun c => μ.bind (law · c) := value_avg ..
theorem spread_avg {β : Type} (μ : PMF β) (f : β → Holder → Key → ℝ≥0∞) :
    avg μ (fun b => spread (f b)) = spread fun k seed => avg μ fun b => f b k seed := by simp only [spread, avg_comm μ]
theorem table_avg {β : Type} (μ : PMF β) (law : β → Holder → Bodies → Law G.X) :
    avg μ (fun b => table K B (law b)) = table K B fun k a c => μ.bind (law · k a c) := by
  simp only [table, spread_avg, avg_comm μ, won_avg]
theorem table_le_one (law) : table K B law ≤ 1 := by
  have one {γ : Type} (p : PMF γ) {F : γ → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : avg p F ≤ 1 :=
    (avg_le_avg fun a _ => h a).trans (avg_const p 1).le
  exact one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => PMF.coe_le_one _ _

/-! ## The game with the ideal signer -/
variable (G) in
/-- Real rows under sk for seed values from seeds, and real or uniform rows under ok. -/
def mixed (seeds : G.X → PMF (Fin 3 → Graupel.Parts)) (real : Bool) (k : Holder) (a : Bodies) : Law G.X := fun c =>
  (partsOf sparseTernary).bind fun S => (coefficientsOf ternary).bind fun ok => (gammas (G.coset c) k.s).bind fun γ =>
    (seeds c).bind fun w => (Rows.body { rowsSk with noise := G.noiseSk } a.1 (S, w) (payloadSk (S, w) k.s γ)).bind fun b =>
      (half { rowsOk with noise := G.noiseOk } real a.2 ok (payloadOk (S, w) k.s.1 k.g ok)).map fun b' =>
        settled (b, b') k γ (seedOf (S, w))
/-- The holder's first M_w and Γ are not read. -/
def bare (k : Holder) : Holder := { k with wMatrix := 0, Γ := 0 }
theorem won_bare (seeds real k seed a) :
    won K B k seed a (mixed G seeds real k a) = won K B (bare k) seed a (mixed G seeds real (bare k) a) := by
  have e : cells (plant k seed a) = cells (plant (bare k) seed a) := by unfold cells; rfl
  have e' (b γ S) : settled b k γ S = settled b (bare k) γ S := by unfold settled Shift.move; rfl
  unfold won mixed
  simp only [e, e']
  rfl
variable (G) in
def choosing (κ : Keys × Table) (c : G.X) : Run (Bodies × Held) :=
  (fun y => (y.1, { holderOf κ with Γ := y.2.1 }, seedOf (put κ.1 y).sk)) <$> sample (G.draw c κ.1)
theorem sign_eq (name) : (sign G K name).chance B = (table K B (mixed G G.seeds true)).toReal := by
  let μ (κ : Keys × Table) (c : G.X) : PMF (Bodies × Held) :=
    (G.draw c κ.1).map fun y => (y.1, { holderOf κ with Γ := y.2.1 }, seedOf (put κ.1 y).sk)
  have run (κ : Keys × Table) := run_layer K (I₀ := Unit) (Signer.sign K name) (fun z => call (Sum.inr z)) id
    (fun _ _ => (id_map _).symm) (fun _ _ => rfl) (move := fun (d : Shift) s =>
      (fun W => (true, d.move W s.1, s.2)) <$> call (Sum.inr (Sum.inr (Fixed.wMatrix d.place)))) (fun _ _ => rfl)
    (first := fun _ => pure ((Keygen.blank κ.2).toPublished, κ.1, none, fresh (holderOf κ, seedOf κ.1.sk)))
    (choosing G κ) κ.1 (holderOf κ, seedOf κ.1.sk) (choose := fun c κ s =>
      (fun y => (y.1, s.1, ({ s.2.1.1 with Γ := y.2.1 }, seedOf (put κ y).sk), s.2.2)) <$> sample (G.draw c κ)) (fun _ => rfl)
    (B (Keygen.blank κ.2).toPublished)
  have one (κ : Keys × Table) (p T) : lazy _ (whole K (choosing G κ) shifting p) T true =
      value K T p fun c => (G.draw c κ.1).map fun y => settled y.1 (holderOf κ) y.2.1 (seedOf (put κ.1 y).sk) :=
    (whole_value p (μ κ) (fun t d W => .pure (d.move W t)) (fun c f T => by rw [choosing, bm, Routes.lazy_sample, avg_map]; rfl)
      shifting_eq).trans (congrArg _ (funext fun c => PMF.map_comp ..))
  refine congrArg ENNReal.toReal ((congrArg (· true) (fixed_aside ..)).trans ?_)
  have low : keyGen (fun z => call (R := Two Nothing Top.Ans) (Sum.inr (Sum.inr z))) name =
      lower (keyGen (fun z => call (Sum.inr z)) name) := rfl
  refine (congrArg (fun p => lazy _ (raise p) _ true) ((bm ..).trans ((bm ..).trans ((congrArg (· >>= _) low).trans
    ((bind_congr run).trans (Hop.via_bind ..).symm))))).trans ((congrArg (lazy _ · _ true) (raise_lower _)).trans ?_)
  show lazy Top.dist (keyGen (fun z => call (Sum.inr z)) name >>= fun κ =>
    whole K (choosing G κ) shifting (B (Keygen.blank κ.2).toPublished)) (fun _ => none) true = _
  rw [keyGen]
  simp only [LawfulMonad.bind_assoc, Routes.lazy_sample, bind_map_left, expand, LawfulMonad.pure_bind]
  refine Eq.trans (b := avg (unif Key) fun ρ => avg (unif Key) fun seed => avg (unif Mat) fun A =>
    avg (unif rowsSk.R) fun a => avg (unif rowsOk.R) fun a' => avg testedKey fun s => avg Lock.secrets fun g =>
    avg (unif ZMatrix) fun M => won K B ⟨⟨ρ, A, Common.image A s, 0, M⟩, s, 0, g⟩ seed (a, a')
      (mixed G G.seeds true ⟨⟨ρ, A, Common.image A s, 0, M⟩, s, 0, g⟩ (a, a'))) ?_ ?_
  · refine congrArg _ (funext fun ρ => congrArg _ (funext fun seed => ?_))
    rw [Routes.lazy_call _ _ _ rfl]
    refine congrArg _ (funext fun A => ?_)
    rw [Routes.lazy_call _ _ _ (by simp [Routes.put_ne])]
    refine congrArg _ (funext fun a => ?_)
    rw [Routes.lazy_call _ _ _ (by simp [Routes.put_ne])]
    refine congrArg _ (funext fun a' => ?_)
    simp only [Routes.lazy_sample]
    refine congrArg _ (funext fun s => Eq.trans (congrArg _ (funext fun Γ => ?_)) (avg_const ..))
    refine congrArg _ (funext fun g => Eq.trans (b := avg rowsSk.secret fun x => avg rowsOk.secret fun ok =>
      avg (unif ZMatrix) fun M => won K B ⟨⟨ρ, A, Common.image A s, 0, M⟩, s, 0, g⟩ seed (a, a') fun c =>
        (G.draw c ⟨⟨⟨ρ, Common.image A s, seed, 0, 0⟩, A, a, a'⟩, s, 0, g, x, ok⟩).map fun y =>
          settled y.1 ⟨⟨ρ, A, Common.image A s, 0, M⟩, s, 0, g⟩ y.2.1 (seedOf (x.1, y.2.2)))
      (congrArg _ (funext fun x => congrArg _ (funext fun ok => ?_))) ?_)
    · refine (congrArg _ (funext fun b => (congrArg _ (funext fun b' => ?_)).trans (avg_const ..))).trans (avg_const ..)
      rw [lazy_held (v := A) _ _ _ (by simp [Routes.put_ne, Routes.put_same]), lazy_held (v := a) _ _ _ (by simp [Routes.put_ne, Routes.put_same]),
        lazy_held (v := a') _ _ _ (Routes.put_same ..), Routes.lazy_call _ _ _ (by simp [Routes.put_ne])]
      refine Eq.trans (congrArg _ (funext fun W => Routes.lazy_call _ _ _ (by simp [Routes.put_ne]))) ((avg_comm ..).trans ?_)
      refine congrArg _ (funext fun M => Eq.trans (congrArg _ (funext fun W => (one ..).trans ?_))
        (value_put _ _ (.inr (.wMatrix (name ⟨ρ, Common.image A s, seed, b, b'⟩))) (by simp [cells, Routes.put_ne])))
      exact congrArg (value K · _ _) (put_comm _ (by simp) ..)
    · simp only [avg_comm _ (unif ZMatrix), won_avg]
      refine congrArg _ (funext fun M => congrArg _ (funext fun c => ext_mean fun f => ?_))
      simp only [mixed, half, if_true, Drawing.draw, skSecrets, mean_bind, mean_bind', mean_map, mean_pure', mean_const]
  · rw [table, funext₂ fun k seed => congrArg _ (funext fun a => congrArg _ (funext fun a' => won_bare K B _ _ k seed (a, a')))]
    simp only [spread, Signer.holders, holder, avg_then, avg_map, comp_def, avg_prod (α := Key), avg_prod (α := Mat), bare, avg_const]
    simp only [← avg_comm (unif ZMatrix)]
    refine congrArg _ (funext fun M => congrArg _ (funext fun ρ => ?_))
    rw [avg_comm (unif Key) (unif Mat)]
    refine congrArg _ (funext fun A => ?_)
    simp only [← avg_comm testedKey]
    refine congrArg _ (funext fun s => ?_)
    simp only [← avg_comm Lock.secrets]

/-! ## The two solvers -/
section
variable {Q τ : Type} {R : Q → Type} (t : Table)
abbrev inside (z : Top) : Prog (Q ⊕ Top) (Two R Top.Ans) z.Ans := (route t z).via fun z => call (Sum.inr z)
theorem planted_eq (k : Held) : planted K (R := R) (t, k) = routed (inside t) (signing K k) := by
  rw [signing, routed_real, planted, Signer.planted]
  simp only [via_batch, Routes.via_call, inside, route, Hop.via_map, real]
  congr 1
  funext z _
  rcases z with z | z
  exacts [rfl, congrArg _ (via_kept (R := Top.Ans) (R' := Two R Top.Ans) (fun z => call (Sum.inr z)) t
    (fun z => call (Sum.inr z)) z).symm]
theorem told (a : (x : Q) → PMF (R x)) (p : Run Bool) : (p.via (inside t)).via (Routes.tell a) = p.via (route t) :=
  (congrArg _ (Routes.via_via ..).symm).trans (tell_right ..)
variable (start : Holder → Prog Q R (Bodies × τ)) (finish : G.X → Holder → τ → PMF (GeneratorSeed × Bodies))
def finishing (k : Holder) (u : τ) (c : G.X) : Run (Bodies × Held) := sample (gammas (G.coset c) k.s) >>= fun γ =>
  (fun y => (y.2, { k with Γ := γ }, y.1)) <$> sample (finish c { k with Γ := γ } u)
theorem tabled_run (k : Holder) (u : τ) (p) :
    (Prog.serve (tabled G K start finish).host p (some u, none, (t, k, 0), .start, ()) >>= fun y =>
      (tabled G K start finish).last y.1 y.2) = (whole K (finishing finish k u) shifting p).via (inside t) :=
  run_layer K ({ Signer.tabled K (fun _ => 0) (R := R) (fun _ => pure 0) with
      host := Signer.hosting K (planted K) (·.2.1.pk), last o s := (planted K s.1).forges s.1.2.1.pk o s.2 })
    (inside t) (fun s => ((t, s.1), s.2))
    (fun x s => (congrArg (fun c => _ <$> Code.serve c K _ x s.2) (planted_eq K t s.1)).trans ((congrArg _ (via_code ..).symm).trans
      (Eq.symm ((congrArg _ (Hop.via_map ..)).trans ((mm ..).trans rfl)))))
    (fun a s => (congrArg (Code.forges · _ a s.2) (planted_eq K t s.1)).trans (via_forges ..).symm) (fun _ _ => rfl) (finishing finish k u) u (k, 0) (fun _ => rfl) p
theorem tabled_eq : (tabled G K start finish).run B () = aside Top.dist
    (sample Signer.holders >>= fun k => sample (unif Key) >>= fun seed => (start k).via (fun x => call (Sum.inl x)) >>= fun r =>
      (whole K (finishing finish k r.2) shifting (B ⟨k.ρ, k.t, seed, 0, 0⟩)).via (inside (plant k seed r.1))) := by
  refine congrArg (aside Top.dist) ?_
  simp only [← tabled_run K _ start]
  exact (bm ..).trans ((Law.bind_assoc ..).trans (bind_congr fun k => (Law.bind_assoc ..).trans
    (bind_congr fun seed => Law.bind_assoc ..)))
theorem tabled_asks (one : ∀ k, Asks (start k) 1) : Asks ((tabled G K start finish).run B ()) 1 := by
  rw [tabled_eq]
  exact calls_aside _ fun k _ _ _ => calls_le (p := (start k).via _) (n := 1 * 1) (m := 0) (calls_via (one k) fun _ => calls_one _)
    (fun _ => (Routes.via_via ..).symm ▸ Lock.calls_none (fun _ => calls_call _ le_rfl) _) le_rfl
theorem asked_tabled {S : Type} (secret : PMF S) (answer : S → (x : Q) → PMF (R x)) (law : S → Holder → PMF (Bodies × τ))
    (h : ∀ s k (f : _ → Run Bool), lazy Top.dist (((start k).via fun x => sample (answer s x)) >>= f) (fun _ => none) true =
      avg (law s k) fun r => lazy Top.dist (f r) (fun _ => none) true) :
    (asked secret answer).chance (fun _ => (tabled G K start finish).run B ()) = (spread fun k seed => avg secret fun s =>
      avg (law s k) fun r => won K B k seed r.1 fun c => (gammas (G.coset c) k.s).bind fun γ =>
        (finish c { k with Γ := γ } r.2).map fun y => settled y.2 k γ y.1).toReal := by
  rw [← spread_avg, tabled_eq]
  refine (asked_aside ..).trans (congrArg _ (congrArg _ (funext fun s => ?_)))
  simp only [Hop.via_bind, Routes.via_sample, tell_left, told, Routes.lazy_sample, spread, h]
  refine congrArg _ (funext fun k => congrArg _ (funext fun seed => congrArg _ (funext fun r => ?_)))
  refine (congrArg (· true) (lazy_cells ..).symm).trans ((whole_value _ (fun c : G.X => (gammas (G.coset c) k.s).bind fun γ =>
    (finish c { k with Γ := γ } r.2).map fun y => (y.2, { k with Γ := γ }, y.1)) (fun t d W => .pure (d.move W t))
      (fun c f T => ?_) shifting_eq).trans (congrArg _ (funext fun c => ?_)))
  · simp only [finishing, LawfulMonad.bind_assoc, bind_map_left, Routes.lazy_sample, avg_then, avg_map, comp_def]
  · simp only [PMF.map_bind, PMF.map_comp]; rfl
end
end Graupel.Flat.Tamper.Stages
