import HelpedWhiteout.Proof.SolverSim
/-! # The reductions are quantum programs -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Classical Finset Function
variable {G : Setting} {w : ℕ} {I Q α I' Q' α' Z σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
namespace Solver

/-! ## Layers that pass oracle calls on -/
theorem reads_passed {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool} (s₀ : L.σ)
    (h : ∀ x, o x → ∃ (y : Q') (e : R' y → R x), o' y ∧ ∀ s, L.host x s = .ask (.inl y) fun v => .ret (e v, s)) :
    L.Reads o o' (fun _ => ()) (fun _ x => Prod.fst <$> L.host x s₀) id := by
  refine ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩ <;> obtain ⟨y, e, hy, E⟩ := h x hx
  · rw [E, E]; rfl
  · rw [E]; exact ⟨hy, le_rfl, fun _ => trivial⟩
theorem via_once {H H' : (x : Q) → Prog Q' R' (R x)} {x : Q} (h : H x = H' x) (e : R x → α) :
    (Prog.ask x fun v => .ret (e v)).via H = (Prog.ask x fun v => .ret (e v)).via H' := congrArg (·.bind fun v => .ret (e v)) h
/-- A layer below the simulator passes calls of the hash on, makes no other call, and has no private oracle that is not listed. -/
structure Under (G : Setting) {X : Type} {Y : X → Type} (B : Layer I (Two (fun _ : Bytes => Out) Y) α I' R' α') (o' : Q' → Bool)
    (v : Q' → ℕ) : Prop where
  reads : ∃ ans, B.Reads Sum.isLeft o' (fun _ => ()) ans id
  priced : Priced B left v 1 0 0
  uniform : Uniform B.ν (kinds G)
theorem Under.comp {X X' I'' Q'' α'' : Type} {Y : X → Type} {Y' : X' → Type} {R'' : Q'' → Type} {o'' v}
    {B : Layer I (Two (fun _ : Bytes => Out) Y) α I' (Two (fun _ : Bytes => Out) Y') α'}
    {B' : Layer I' (Two (fun _ : Bytes => Out) Y') α' I'' R'' α''} (h : Under G B Sum.isLeft left) (h' : Under G B' o'' v) :
    Under G (B.comp B') o'' v :=
  have ⟨_, r⟩ := h.reads; have ⟨_, r'⟩ := h'.reads
  ⟨⟨_, reads_recode (reads_comp r r') (fun _ => ()) (fun _ => ((), ())) fun _ => rfl⟩, h.priced.comp h'.priced,
    uniform_comp h.uniform h'.uniform⟩

/-! ## The game on nonces -/
section Nonces
variable (ρ : Flurry.Row)
/-- Early images are uniform, and hints come from below. -/
def deferredL (α : Type) : Layer (Mat × Vec 6 Fq) (Two (fun _ : Bytes => Out) (Nonces.Call.Reply (I := Sessions.Place))) α
    (Mat × Vec 6 Fq) (Two (fun _ : Bytes => Out) fun _ : Flurry.Ask => Option Pair) α :=
  flat (fun i => pure (i, Nonces.Count.empty)) fun
    | .inl y, k => (·, k) <$> call (Sum.inl y)
    | .inr x, k => Nonces.late ρ (fun a => call (Sum.inr a)) x k
theorem run_deferredL (D : Nonces.Player Sessions.Place α) :
    (deferredL ρ α).run (fun j => D j.1 j.2) = fun j => Nonces.deferred ρ D j.1 j.2 := funext fun j => (run_flat ..).trans
    (congrArg (fun h => Prod.fst <$> (D j.1 j.2).serve h Nonces.Count.empty) (funext₂ fun x _ => by cases x <;> rfl))
theorem under_deferredL : Under G (deferredL ρ α) Sum.isLeft left := by
  refine ⟨⟨_, reads_passed Nonces.Count.empty ?_⟩, priced_flat (fun _ => trivial) ?_, uniform_empty ..⟩
  · rintro (y | x) hx
    exacts [⟨.inl y, id, rfl, fun _ => rfl⟩, nomatch hx]
  · rintro (y | i | ⟨i, c⟩) k
    exacts [.map (pays_call _ le_rfl), fun _ => trivial, pays_ite (.map (pays_call _ le_rfl)) trivial]
variable (l : PMF Z) (start : I' → Z → (Mat × Vec 6 Fq) × σ) (h : Flurry.Ask → σ → P (Option Pair × σ))
/-- It draws the input and a state, passes calls of the hash on, and answers each call for a hint itself. -/
def hintL (α : Type) : Layer (Mat × Vec 6 Fq) (Two (fun _ : Bytes => Out) fun _ : Flurry.Ask => Option Pair) α I'
    (fun _ : Bytes => Out) α := flat (fun i => start i <$> sample l) fun | .inl y, s => (·, s) <$> call y | .inr x, s => h x s
theorem under_hintL (s₀ : σ) (hh : ∀ x s, Pays (fun _ => 1) (h x s) 0) : Under G (hintL l start h α) (fun _ => true) fun _ => 1 := by
  refine ⟨⟨_, reads_passed s₀ ?_⟩, priced_flat (fun _ _ => trivial) ?_, uniform_empty ..⟩
  · rintro (y | x) hx
    exacts [⟨y, id, rfl, fun _ => rfl⟩, nomatch hx]
  · rintro (y | x) s
    exacts [.map (pays_call _ le_rfl), hh x s]
def keyL (M : Flurry.Machine) := hintL (I' := (Rho × Mat) × Vec 6 Fq) M.opening
  (fun i x => ((i.1.2, i.2 + image i.1.2 (x.1 + x.2)), M.first, (M.opened x Set.univ)⁻¹ • M.opened x)) (fun x s => sample (M.answer x s)) Prop
theorem run_keyL (M : Flurry.Machine) (D : Flurry.Hinted Prop) (i) : (keyL M).run (fun j => D j.1 j.2) i = M.toMlwe D i.1 i.2 :=
  (run_flat ..).trans (congrArg (Prog.draw M.opening) (funext fun x => congrArg
    (fun h => Prod.fst <$> (D i.1.2 (i.2 + image i.1.2 (x.1 + x.2))).serve h _) (funext₂ fun x _ => by cases x <;> rfl)))
theorem serve_kept (g : σ → (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (s : σ) :
    Prod.fst <$> p.serve (fun x s => (·, s) <$> g s x) s = p.via (g s) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => exact congrArg (Prog.draw l) (funext ih)
  | hc x k ih => simp only [serve_seq, serve_call, bind_map_left, _root_.map_bind, ih, Common.via_bind, Common.via_call]
def sisL (χ : PMF Pair) (α : Type) := hintL (I' := (Rho × Mat) × Vec 6 Fq) χ (fun i s => ((i.1.2, i.2), s))
  (fun x s => (·, s) <$> (fun r => some (Flurry.scale₂ x.c s + r)) <$> sample (ρ.wide x.k)) α
theorem run_sisL (χ : PMF Pair) (D : Nonces.Player Sessions.Place α) (i) :
    (sisL ρ χ α).run (fun j => Nonces.deferred ρ D j.1 j.2) i = sample χ >>= fun s => Nonces.apart ρ D s i.1.2 i.2 := by
  refine (run_flat ..).trans (congrArg (Prog.draw χ) (funext fun s => Eq.trans ?_ (serve_kept (fun s (x : Bytes ⊕ Flurry.Ask) =>
    match x with | .inl y => call y | .inr x => (fun r => some (Flurry.scale₂ x.c s + r)) <$> sample (ρ.wide x.k))
    (Nonces.deferred ρ D i.1.2 i.2) s |>.trans ?_)))
  · exact congrArg (fun h => Prod.fst <$> (Nonces.deferred ρ D i.1.2 i.2).serve h s) (funext₂ fun x _ => by cases x <;> rfl)
  · exact congrArg (Nonces.deferred ρ D i.1.2 i.2).via (funext fun x => by cases x <;> rfl)
end Nonces

/-! ## The three reductions -/
theorem moves_le {c a m n : ℕ} (l : m ≤ n) (x : Move G) (hx : ¬ x.isAsk) : moves c a m x ≤ n := by
  cases x <;> first | exact l | exact (hx rfl).elim
theorem moves_eq : moves 0 0 1 = fun x : Move G => (!x.isAsk).toNat := by
  funext x; rcases x with (_ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
theorem solves_under [Nonempty α'] (E : (f : Output w) → Prop → (Fin f.n → Read) → Sessions.Kept G → α)
    {B : Layer (Mat × Vec 6 Fq) (Two (fun _ : Bytes => Out) (Nonces.Call.Reply (I := Sessions.Place))) α I' (fun _ : Bytes => Out) α'}
    (h : Under G B (fun _ => true) fun _ => 1) {F : Adversary G w → I' → World.rom.Prog α'}
    (hF : ∀ 𝒜, F 𝒜 = B.run fun j => Sessions.player E (front 𝒜) j.1 j.2) :
    Solves F Tables.size Tables.Same 2 ((G.most + 4) * (G.N + 2) + 7 * w) := by
  obtain ⟨ans, r⟩ := h.reads
  have rd := reads_comp (reads_desk (G := G) (w := w) fun _ f _ => pure f) (reads_comp reads_outer (reads_comp (reads_sim E) r))
  have pr := (priced_desk (G := G) (w := w) (m := (G.most + 4) * (G.N + 2)) (d := 0) (last := fun _ f _ => pure f) (by nlinarith)
    (by nlinarith) (by nlinarith) fun _ _ _ => trivial).comp (priced_outer.comp ((priced_sim E).comp h.priced))
  have fl := (priced_desk (G := G) (w := w) (m := 1) (d := 0) (last := fun _ f _ => pure f) (by simp) le_rfl (by simp)
    fun _ _ _ => trivial).lower (priced_outer.lower (Fills.upper (L' := B) (fills_sim E)))
  refine solves_of (fun 𝒜 => ?_) (reads_recode rd (fun t => ((t.2.1, t.2.2.1) : Tables G)) (fun t => ((), t.1, t.2, ())) fun _ => rfl) rfl pr
    (moves_eq ▸ fl) (by nlinarith) (by omega) (moves_le (Nat.le_add_right ..))
    (uniform_comp (uniform_empty ..) (uniform_comp uniform_side (uniform_comp uniform_own h.uniform))) fun x t t' hx e => ?_
  · rw [composes, composes, composes, hF]; rfl
  · cases x <;> cases hx
    refine via_once (congrArg right ?_) id
    rename_i y
    rcases y with y | o | ⟨x, sd⟩ | ⟨k, x⟩
    · exact via_once (congrArg (fun o : Option Out => right ((o.elim (Sessions.lowH y) pure).via (readsBoth ans ()))) e) id
    · rfl
    · exact via_once (congrArg (fun p : Sessions.Low G _ => right (p.via (readsBoth ans ()))) (congrArg (Option.elim · _ pure) e)) id
    · simp only [outerAns, outer, show t.1 x.ends = t'.1 x.ends from e]
      split_ifs <;> rfl
/-- The parties' code on a given matrix, with all oracles private. -/
def vaultL (G : Setting) (α : Type) : Layer (Input G) (Hook.Ans (G := G)) α (Rho × Mat) (fun _ : Bytes => Out) α :=
  ⟨Secrets G, Point G, Point.Ans, Point.law, fun a => sample (dealer a), fun x s => (real x s).via fun z => call (Sum.inr z),
    fun d _ => pure d⟩
theorem solves_msis : Solves (G := G) (w := w) toMsis (fun _ : Unit => 0) (fun _ _ _ => True) 1 ((G.most + 4) * (G.N + 2) + 7 * w) := by
  have r : (vaultL G (Vec 5 Fq × Vec 6 Fq)).Reads Hook.isAsk (fun _ => true) (fun _ => ())
      (fun _ x => Prod.fst <$> (vaultL G (Vec 5 Fq × Vec 6 Fq)).host x ⟨0, 0, 0, 0⟩) fun _ => 1 := by
    refine ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩ <;> cases x <;> cases hx
    exacts [rfl, ⟨le_rfl, fun _ => trivial⟩]
  have p : Priced (vaultL G (Vec 5 Fq × Vec 6 Fq)) (hooks 1 1 (G.N + 1) 0 (3 * G.N + 2) 1) (fun _ => 1) 1 0 0 :=
    ⟨fun _ _ => trivial, fun x s => (pays_real x s).via fun _ => pays_call _ le_rfl, fun _ _ => trivial⟩
  have pr := (priced_desk (G := G) (w := w) (m := (G.most + 4) * (G.N + 2)) (d := 7 * w * 1) (last := twins) (by nlinarith)
    (by nlinarith) (by nlinarith) fun _ _ _ => .done (pays_verified (fun _ => pays_call _ le_rfl) ..) fun _ => trivial).comp p
  refine solves_of (fun 𝒜 => funext fun a => ?_) (reads_recode (reads_comp (reads_desk twins) r) (fun _ => ()) (fun _ => ((), ())) fun _ => rfl)
    rfl pr (fills_zero _) (by nlinarith) (by omega) (moves_le (Nat.le_add_right ..)) (uniform_comp (uniform_empty ..) uniform_point)
    fun _ _ _ _ _ => rfl
  rw [composes]
  refine congrArg (aside Point.law) ?_
  simp only [play, vaultL, Common.via_bind, Common.via_serve, Common.via_pure, via_sample]; rfl
end Solver
open Solver
theorem solvers : Solvers := fun G w => by
  refine ⟨solves_msis, fun a1 a2 => solves_under Sessions.won ((under_deferredL G.row).comp (under_hintL _ _ _ (0, 0) fun _ _ _ => trivial))
    (B := (deferredL G.row _).comp (keyL (Nonces.machine G.row G.π1 G.π2 a1 a2))) fun 𝒜 => funext fun i => ?_,
    solves_under Sessions.solution ((under_deferredL G.row).comp (under_hintL _ _ _ 0 fun _ _ _ => trivial))
    (B := (deferredL G.row _).comp (sisL G.row (gauss₂ G.π1 G.π2) _)) fun 𝒜 => funext fun i => ?_⟩
  · rw [composes, run_deferredL, run_keyL]; rfl
  · rw [composes, run_deferredL, run_sisL]; rfl
end HelpedWhiteout
