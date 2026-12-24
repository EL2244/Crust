import Graupel.Keygen.Quantum.Proof.Tosses.Plan
import Common.Hops.Proof.ExpandA.Exact
import Common.OracleGames.Proof.WholeTop
import Common.Tools.Same
/-! # Tools for the games on one host -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted
open Common Common.Hop Classical Function Finset
open Graupel.Keygen.Quantum (Acts Leans)
open scoped ENNReal
variable {P : Plan} {Φ : Strings P} {Q Q' Z Z' Z₀ τ τ' σ α I : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
  {V₀ : Z₀ → Type} {strict : Prop} {A : Player P}

theorem chance_same (Γ : Game I R α) {B B' : I → Prog Q R α} (e : ∀ i, Quantum.Same (B i) (B' i)) : Γ.chance B = Γ.chance B' := by
  rw [chance_eq, chance_eq]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (Prog.Same.lazy_eq (Prog.Same.right _ fun y => ?_) _ _)
  exact (Prog.Same.serve (e y.1) _ _).left _

/-! ## Forms of one chance -/
theorem plain_served (ν : (z : Z) → PMF (V z)) (o : Ops Φ V) : plain ν o strict A = served ν (fun z _ => (·, ()) <$> call z) () o strict A := by
  rw [plain, served, serve_still, via_self, Functor.map_map]
/-- A route that keeps the law of each program. -/
theorem plain_via {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (r : (z : Z) → Prog Z' V' (V z))
    (keep : ∀ p : Prog Z V Bool, lazy ν' (p.via r) (fun _ => none) = lazy ν p fun _ => none) (o : Ops Φ V) :
    plain ν o strict A = served ν' (fun z _ => (·, ()) <$> r z) () o strict A := by
  rw [plain, served, serve_still, Functor.map_map, ← keep, Common.via_map]
/-- A family of oracles may be kept in the state. -/
theorem plain_keeps (ν : (z : Z) → PMF (V z)) (ν₀ : (z : Z₀) → PMF (V₀ z)) (o : Ops Φ (Two V V₀)) :
    plain (laws ν ν₀) o strict A = served ν (keeps ν₀) (fun _ => none) o strict A := by
  rw [plain, served, ← ExpandA.Swap.lazy_aside, aside, serve_map, Functor.map_map]
/-- A layer over a box whose last test always passes. -/
theorem box_served (ν : (z : Z) → PMF (V z)) (t : τ) (H : (y : Q) → τ → Prog Z V (R y × τ)) (ν₀ : (z : Z₀) → PMF (V₀ z))
    (o : Ops Φ (Two R V₀)) : (Hop.box ν t H fun _ => True).chance ((layer ν₀ o strict).run fun _ => A) =
      served (laws ν₀ ν) (Hop.under V₀ H) t o strict A := by
  rw [Hop.box, comp_on, chance_on, served, Ops.run, serve_serve_pair, Functor.map_map]
  refine congrArg (fun p => (lazy (laws ν₀ ν) p (fun _ => none) true).toReal) ?_
  simp only [decide_true, Bool.and_true]
  rfl
theorem plain_game (ν : (z : Z) → PMF (V z)) (o : Ops Φ V) : plain ν o strict A =
    (Game.on ν (pure ((), .init P, False)) o.host fun a u => pure (verdict strict (a, u))).chance fun _ => A := by
  rw [chance_on]; rfl

/-! ## Steps on fixed values -/
/-- The reader g gives the values val under the host from the state t, which it keeps. -/
def Gives (h : (y : Q) → τ → PMF (R y × τ)) (t : τ) (g : (x : Hash P) → Prog Q R x.Ans) (val : (x : Hash P) → x.Ans) : Prop :=
  ∀ x, lawWith h (g x) t = .pure (val x, t)
/-- The result of total on the values val. -/
def sums (val : (x : Hash P) → x.Ans) (s : P.S) (k : P.κ) (r : P.Id → P.Rnd) : List P.Id → P.M → Option P.M
  | [], m => some m
  | j :: l, m => let y := val (.commit s j (r j)); let c := P.list s k j
    if y.1 = c.1 then sums val s k r l (m + P.enc.symm (c.2 - y.2)) else none
def expands (val : (x : Hash P) → x.Ans) (s : P.S) (m : P.M) : P.V × P.U := (val (.toss s m), if P.seeded s then val (.crs m) else default)
section
variable {h : (y : Q) → τ → PMF (R y × τ)} {t : τ} {g : (x : Hash P) → Prog Q R x.Ans} {val : (x : Hash P) → x.Ans} (e : Gives h t g val)
include e
theorem Gives.total (s k r l m) : lawWith h (total g s k r l m) t = .pure (sums val s k r l m, t) := by
  induction l generalizing m with
  | nil => rfl
  | cons j l ih =>
    rw [Lifted.total, lawWith_seq, e, PMF.pure_bind, sums]
    dsimp only
    split_ifs
    exacts [ih _, rfl]
theorem Gives.expand (s m) : lawWith h (expand g s m) t = .pure (some (expands val s m), t) := by
  rw [Lifted.expand, lawWith_seq, e, PMF.pure_bind, lawWith_map, expands]
  dsimp only
  split_ifs
  · rw [e, PMF.pure_map]
  · exact PMF.pure_map ..
theorem Gives.vow (s j z) : lawWith h (vow g s j z) t = (unif P.M).bind fun x => (unif P.Rnd).map fun r =>
    let y := val (.commit s j r); (((y.1, y.2 + P.enc x), vowing z s j (y.1, y.2 + P.enc x) (some r)), t) := by
  rw [Lifted.vow, lawWith_sample_seq]
  refine congrArg _ (funext fun x => ?_)
  rw [lawWith_sample_seq]
  refine congrArg _ (funext fun r => ?_)
  rw [lawWith_seq, e, PMF.pure_bind]
  rfl
end
theorem sums_eq {val : (x : Hash P) → x.Ans} {s k r l m m'} (e : sums val s k r l m = some m') :
    (∀ j ∈ l, (val (.commit s j (r j))).1 = (P.list s k j).1) ∧
      m' = m + (l.map fun j => P.enc.symm ((P.list s k j).2 - (val (.commit s j (r j))).2)).sum := by
  induction l generalizing m with
  | nil => exact ⟨nofun, by simpa [sums] using e.symm⟩
  | cons j l ih =>
    rw [sums] at e
    split_ifs at e with c
    obtain ⟨a, b⟩ := ih e
    exact ⟨List.forall_mem_cons.2 ⟨c, a⟩, by rw [b, List.map_cons, List.sum_cons, add_assoc]⟩
/-- The host of fixed oracles under code. -/
abbrev onFixed (g : (z : Z) → V z) (H : (y : Q) → τ → Prog Z V (R y × τ)) : (y : Q) → τ → PMF (R y × τ) := fun y t => fixed g (H y t)
theorem fixed_served (g : (z : Z) → V z) (H : (y : Q) → τ → Prog Z V (R y × τ)) (p : Prog Q R α) (t : τ) :
    fixed g (p.serve H t) = lawWith (onFixed g H) p t := fixed_serve g H p t

/-! ## Two games on one state -/
/-- The operations o under h and o' under h' act alike on related states. -/
structure Follows (o : Ops Φ R) (h : (y : Q) → τ → PMF (R y × τ)) (o' : Ops Φ R') (h' : (y : Q') → τ' → PMF (R' y × τ'))
    (Rel : State P → τ → τ' → Prop) : Prop where
  look : ∀ z t t', Rel z t t' → ∃ val, Gives h t (o.look z) val ∧ Gives h' t' (o'.look z) val
  early : ∀ z t t' s j c r, Rel z t t' → j ∉ P.late s → z.vowed (s, j) = none → Rel (vowing z s j c (some r)) t t'
  first : ∀ z t t' s j (F : P.Fp × τ → ℝ≥0∞) (F' : P.Fp × τ' → ℝ≥0∞), Rel z t t' → j ∈ P.late s → z.vowed (s, j) = none →
    (∀ f u u', (∀ w, Rel (vowing z s j (f, w) none) u u') → F (f, u) ≤ F' (f, u')) →
    avg (lawWith h (o.first (s, j)) t) F ≤ avg (lawWith h' (o'.first (s, j)) t') F'
  opens : ∀ z t t' s j k c (F : (P.Rnd × P.W) × τ → ℝ≥0∞) (F' : (P.Rnd × P.W) × τ' → ℝ≥0∞), Rel z t t' → z.vowed (s, j) = some (c, none) →
    (∀ y u u', Rel (wrote z s j k c y) u u' → F (y, u) ≤ F' (y, u')) →
    avg (lawWith h (o.opens s j k c z) t) F ≤ avg (lawWith h' (o'.opens s j k c z) t') F'
/-- One step of the two hosts. -/
theorem Follows.step {o : Ops Φ R} {h : (y : Q) → τ → PMF (R y × τ)} {o' : Ops Φ R'} {h' : (y : Q') → τ' → PMF (R' y × τ')} {Rel}
    (e : Follows o h o' h' Rel) (x : Call P) (u : State P × Prop) (t t') (F : (x.Ans × State P × Prop) × τ → ℝ≥0∞)
    (F' : (x.Ans × State P × Prop) × τ' → ℝ≥0∞) (r : Rel u.1 t t') (next : ∀ a u t t', Rel u.1 t t' → F ((a, u), t) ≤ F' ((a, u), t')) :
    avg (lawWith h (o.host x u) t) F ≤ avg (lawWith h' (o'.host x u) t') F' := by
  obtain ⟨val, g, g'⟩ := e.look _ _ _ r
  have still (a) : avg (lawWith h (pure (a, u)) t) F ≤ avg (lawWith h' (pure (a, u)) t') F' := by
    rw [lawWith_pure, lawWith_pure, avg_pure, avg_pure]; exact next _ _ _ _ r
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, y⟩
  · rw [Ops.host, Ops.host, lawWith_map, lawWith_map, g, g', PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
    exact next _ _ _ _ r
  · rw [Ops.host, Ops.host]
    rcases c : u.1.vowed (s, j) with _ | c
    swap; · exact still _
    dsimp only
    split_ifs with l
    · simp only [Hop.avg_eq_mean, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample]
      exact e.first _ _ _ s j _ _ r l c fun f v v' w => mean_mono _ fun y _ => next _ (_, u.2) _ _ (w y)
    · simp only [Hop.avg_eq_mean, mean_lawWith_map, g.vow, g'.vow, mean_bind, mean_map]
      exact mean_mono _ fun x _ => mean_mono _ fun y _ => next _ (_, u.2) _ _ (e.early _ _ _ s j _ y r l c)
  · rw [Ops.host, Ops.host]
    rcases c : u.1.vowed (s, j) with _ | ⟨c, _ | y⟩
    · exact still _
    · simp only [Hop.avg_eq_mean, mean_lawWith_map]
      exact e.opens _ _ _ s j k _ _ _ r c fun y v v' w => next _ (_, u.2) _ _ w
    · exact still _
  · rw [Ops.host, Ops.host, lawWith_seq, lawWith_seq, g.total, g'.total, PMF.pure_bind, PMF.pure_bind]
    rcases sums val s k y _ 0 with _ | m
    · exact still _
    · dsimp only
      rw [lawWith_map, lawWith_map, g.expand, g'.expand, PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
      exact next _ (u.1, _) _ _ r
/-- A chance at fixed oracles, as the value of the program under one host. -/
theorem fixed_verdict (g : (z : Z) → V z) (H : (y : Q) → τ → Prog Z V (R y × τ)) (t : τ) (o : Ops Φ R) :
    fixed g ((fun r => verdict strict r.1) <$> (o.run A).serve H t) true =
      val (Common.under (onFixed g H) o.host) (fun a u => indB (verdict strict (a, u.1))) A ((.init P, False), t) := by
  rw [fixed_map, map_true, fixed_served, Ops.run, Hop.avg_eq_mean, mean_lawWith_serve]; rfl
theorem served_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {H : (y : Q) → τ → Prog Z V (R y × τ)} {H' : (y : Q') → τ' → Prog Z V (R' y × τ')}
    {t t'} {o : Ops Φ R} {o' : Ops Φ R'} (Rel : ((z : Z) → V z) → State P → τ → τ' → Prop)
    (e : ∀ g, Follows o (onFixed g H) o' (onFixed g H') (Rel g)) (start : ∀ g, Rel g (.init P) t t') :
    served ν H t o strict A ≤ served ν H' t' o' strict A := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν ((fun r => verdict strict r.1) <$> (o.run A).serve H t) ((fun r => verdict strict r.1) <$> (o'.run A).serve H' t')
    (pure false) 1 0 fun g => by
    rw [fixed_verdict, fixed_verdict, one_mul, add_zero]
    refine le_trans (val_le_rel (fun u u' => u.1 = u'.1 ∧ Rel g u.1.1 u.2 u'.2) ?_ ?_ A _ _ ⟨rfl, start g⟩) le_self_add
    · rintro a ⟨u, v⟩ ⟨_, v'⟩ ⟨rfl, -⟩; exact le_rfl
    · rintro x ⟨u, v⟩ ⟨_, v'⟩ F F' ⟨rfl, r⟩ next
      rw [Common.under, Common.under, avg_map, avg_map]
      exact (e g).step x u v v' _ _ r fun a u t t' r => next a (u, t) (u, t') ⟨rfl, r⟩
  simpa [lazy_pure] using this

/-! ## Counts -/
theorem calls_total {g : (x : Hash P) → Prog Q R x.Ans} {c : Q → Bool} (one : ∀ x, Law.Calls c (g x) 1) (s k r l m) :
    Law.Calls c (total g s k r l m) l.length := by
  induction l generalizing m with
  | nil => trivial
  | cons j l ih => exact calls_le (one _) (fun _ => calls_ite (ih _) trivial) (by simp [add_comm])
theorem calls_expand {g : (x : Hash P) → Prog Q R x.Ans} {c : Q → Bool} (one : ∀ x, Law.Calls c (g x) 1) (s m) :
    Law.Calls c (expand g s m) 2 := calls_add (one _) fun _ => Law.calls_map.2 (calls_ite (one _) (calls_pure _))
theorem calls_vow {g : (x : Hash P) → Prog Q R x.Ans} {c : Q → Bool} (one : ∀ x, Law.Calls c (g x) 1) (s j z) :
    Law.Calls c (vow g s j z) 1 := fun _ _ r _ => calls_add (p := g (.commit s j r)) (m := 0) (one _) fun _ => trivial
theorem calls_look (o : Ops Φ R) {c : Q → Bool} (base : ∀ p, Law.Calls c (o.base p) 1) (cell : ∀ x, Law.Calls c (o.cell x) 1) (z x) :
    Law.Calls c (o.look z x) 1 := by
  rcases x with ⟨s, j, r⟩ | _ | _
  · rw [Ops.look]; cases z.com (s, j, r); exacts [base _, trivial]
  all_goals exact Law.calls_map.2 (cell _)
/-- If base and cell make one marked call at most, and first and opens make N + 2 at most, so does each step. -/
theorem calls_host (o : Ops Φ R) {c : Q → Bool} {w : ℕ} (l : w ≤ P.N + 2) (base : ∀ p, Law.Calls c (o.base p) 1) (cell : ∀ x, Law.Calls c (o.cell x) 1)
    (first : ∀ l, Law.Calls c (o.first l) w) (opens : ∀ s j k y z, Law.Calls c (o.opens s j k y z) w) (x u) :
    Law.Calls c (o.host x u) (P.N + 2) := by
  have one := calls_look o base cell u.1
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, y⟩ <;> rw [Ops.host]
  · exact Law.calls_map.2 (Law.calls_mono (one x) (by omega))
  · split
    · trivial
    · exact calls_ite (Law.calls_map.2 (Law.calls_mono (calls_vow one s j u.1) (by omega)))
        (calls_le (m := 0) (first _) (fun _ => Law.calls_map.2 (calls_sample _)) l)
  · split
    exacts [trivial, Law.calls_map.2 (Law.calls_mono (opens ..) l), trivial]
  · refine calls_le (m := 2) (calls_total one ..) ?_ (by have := P.few s; rw [length_sort]; omega)
    rintro (_ | m)
    exacts [trivial, Law.calls_map.2 (calls_expand one s m)]
theorem leans_map {o' : Q → Bool} {β : Type} {f : Prog (Q ⊕ Z₀) (Two R V₀) α} {k : ℕ} (e : α → β) (u : Leans o' f k) : Leans o' (e <$> f) k := by
  induction f generalizing k with
  | ret a => trivial
  | draw p f ih => exact u
  | ask x f ih =>
    rcases x with x | z
    · exact ⟨u.1, fun r => let ⟨b, w⟩ := u.2 r; ⟨e b, by show e <$> f r = _; rw [w]; rfl⟩⟩
    · exact ⟨u.1, fun v => ih v (u.2 v)⟩
theorem leans_calls {o' : Q → Bool} {f : Prog (Q ⊕ Z₀) (Two R V₀) α} {k : ℕ} (u : Leans o' f k) : Law.Calls (onBelow o') f 1 := by
  induction f generalizing k with
  | ret a => trivial
  | draw p f ih => exact u.elim
  | ask x f ih =>
    rcases x with x | z
    · exact ⟨Bool.toNat_le _, fun r => let ⟨b, w⟩ := u.2 r; w ▸ trivial⟩
    · exact ⟨Nat.zero_le _, fun v => ih v (u.2 v)⟩
/-- A layer whose base and cell lean keeps q and d. -/
theorem acts_run {o' : Q → Bool} (ν₀ : (z : Z₀) → PMF (V₀ z)) (o : Ops Φ (Two R V₀)) {q d h n : ℕ}
    (u : Acts isG q d h fun _ : Unit => A) (few : Law.Calls isStep A n) (base : ∀ p, Leans o' (o.base p) 2) (cell : ∀ x, Leans o' (o.cell x) 2)
    (first : ∀ l, Law.Calls (onBelow o') (o.first l) 0) (opens : ∀ s j k y z, Law.Calls (onBelow o') (o.opens s j k y z) 0) :
    Acts o' q d (h + 2 * n * (P.N + 2)) ((layer ν₀ o strict).run fun _ => A) := by
  have run := u.run (layer ν₀ o strict) (o' := o') (c := isStep) (k := 2) (w₁ := 0) (w := P.N + 2) (w₃ := 0) (B := fun _ => True) ?_
    (fun _ => few) (fun _ => trivial) ?_ fun _ _ _ => trivial
  · exact run.mono (by nlinarith)
  · rintro (x | _ | _ | _) z hx <;> try cases hx
    refine ⟨o.look z.1 x, ?_, rfl⟩
    rcases x with ⟨s, j, r⟩ | _ | _
    · rw [Ops.look]; cases z.1.com (s, j, r); exacts [base _, trivial]
    all_goals exact leans_map _ (cell _)
  · intro x z hx _
    have : isStep x = true := by simpa [isStep, isG] using hx
    rw [this, Bool.toNat_true, mul_one]
    exact Law.calls_iff.1 (calls_host o (Nat.zero_le _) (fun p => leans_calls (base p)) (fun x => leans_calls (cell x)) first opens x z)
theorem acts_layer {o' : Q → Bool} (ν₀ : (z : Z₀) → PMF (V₀ z)) (o : Ops Φ (Two R V₀)) {q d h n : ℕ}
    (u : Acts isG q d h fun _ : Unit => A) (few : Law.Calls isStep A n) (base : ∀ p, Leans o' (o.base p) 2) (cell : ∀ x, Leans o' (o.cell x) 2)
    (first : ∀ l, Law.Calls (onBelow o') (o.first l) 0) (opens : ∀ s j k y z, Law.Calls (onBelow o') (o.opens s j k y z) 0) :
    ∃ B : Caller R, (gains P q d h n).Bounds o' B ∧ ∀ Γ : Game Unit R Bool, Γ.chance ((layer ν₀ o strict).run fun _ => A) = Γ.chance B :=
  let ⟨B, e, b⟩ := (acts_run ν₀ o u few base cell first opens).gains; ⟨B, b, fun Γ => chance_same Γ e⟩
end MoulinUnaided.EngineWire.Tosses.Lifted
