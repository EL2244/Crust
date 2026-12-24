import Cost.Proof.Flurry.Lattice
import Cost.Proof.Flurry.Checks
import Cost.Proof.Leak.Law
import Cost.Proof.Nilas.Top
/-! # The two lattice solvers, and their laws -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (bare)
open Cost.Nilas (ex_then ex_pure left aside_beside world_made)
open Strong (askH Many)
variable {F : Form} {Q σ υ α : Type} {R : Q → Type} {w : ℕ}

/-! ## The first steps -/
def sisFirst (i : Instance) : Prog Q R ((Rho × Mat) × Vec 6 Fq × Unit) := (fun rho => ((rho, i.1.2), i.2, ())) <$> sample (unif Rho)
def keyFirst (large : Bool) (i : Instance) : Prog Q R ((Rho × Mat) × Vec 6 Fq × Leak.Mem) :=
  sample (Leak.startBy large) >>= fun x => (fun rho => ((rho, i.1.2), i.2 + Common.image i.1.2 x.1, x.2)) <$> sample (unif Rho)
theorem world_size (a : Rho × Mat) : (code a).size ≤ 2 ^ 18 := le_trans (by change _ ≤ (code a).size + (code (0 : Vec 6 Fq)).size + 1; omega) (size_instance (a, 0))
/-- On (the code of the instance, a value `z`, the code of `ρ`): the pair with the new `ρ`, as a code and as tables. -/
theorem fresh_made : Made 500 fun c => ∀ (i : Instance) (z : Val) (rho : Rho), Ev lib (pair (pair (code i) z) (code rho)) (rho, i.1.2)
    (fun a u => sized (2 ^ 18) a u.fst ∧ world a u.snd) c 810000 :=
  ⟨_, fun i z rho => (((⟨_, _, rfl, ⟨rfl, world_size (rho, i.1.2)⟩, le_rfl⟩ : Ev lib (pair (pair (code i) z) (code rho)) (rho, i.1.2) (sized (2 ^ 18))
      (.pair .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) 9).two (evAfter (c' := .pair .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) (k := 9)
        (world_made.spec lib (rho, i.1.2)) rfl)).as fun _ ⟨_, _, e, p, p'⟩ => by subst e; exact ⟨p, p'⟩).le (by decide), Sized.out.trans (by decide +kernel)⟩
theorem vecIn_made : Made 200 fun c => ∀ t : Vec 6 Fq, Ev lib (code t) t (vec 6) c 200000 :=
  ⟨_, fun t => ((⟨_, _, rfl, listed_code (fun y => ⟨rfl, Cost.Small.out y⟩) t, le_rfl⟩ : Ev lib (code t) t (listed (sized (wd q))) .id 1).load fun z => ev_id z.ok).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem plus_made : Made 300 fun c => ∀ (x y : Vec 6 Fq) u w, vec 6 x u → vec 6 y w → Ev lib (pair u w) (x + y) (vec 6) c 1500000 :=
  ⟨_, fun x y u w p p' => have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩; Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem sisFirst_made : Made 1500 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) i, Ex lib 0 J (code i) (sisFirst i)
    (fun y z => sized (2 ^ 18) y.1 z.fst.fst ∧ world y.1 z.fst.snd ∧ vec 6 y.2.1 z.snd.fst ∧ True) c (2 ^ 30) :=
  ⟨_, fun Q R J i => (Ex.mapBy ((bytes_fixed 32).spec lib 0 Q R J _) fun r =>
    ((evAfter (c' := .pair (.pair .fst (.num 0)) .snd) (k := 5) (fresh_made.spec i (num 0) r.a) (by rw [r.ok.1]; rfl)).two
      ((evAfter (c' := .comp .snd .fst) (k := 3) (vecIn_made.spec i.2) rfl).two (⟨_, _, rfl, trivial, le_rfl⟩ : Ev lib _ () (fun _ _ => True) (.num 0) 1))).as
      fun _ ⟨_, _, e, p, _, _, e', p', _⟩ => by subst e e'; exact ⟨p.1, p.2, p', trivial⟩).mono (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem keyFirst_made (h : Leak.StartCode) (large : Bool) : Made 480000 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) i, Ex lib 0 J (code i) (keyFirst large i)
    (fun y z => sized (2 ^ 18) y.1 z.fst.fst ∧ world y.1 z.fst.snd ∧ vec 6 y.2.1 z.snd.fst ∧ Leak.mem y.2.2 z.snd.snd) c (2 ^ 46) :=
  ⟨_, fun Q R J i => (ex_then (f := fun x => (fun rho => ((rho, i.1.2), i.2 + Common.image i.1.2 x.1, x.2)) <$> sample (unif Rho)) ((h large).spec _ Q R J) fun x =>
    Ex.mapBy ((bytes_fixed 32).spec lib 0 Q R J _) fun r => (evAfter (c' := .id) (k := 1) (fresh_made.spec i x.w r.a) (by rw [r.ok.1]; rfl)).keep fun u p =>
      ((ev_snd (r := fun a u => sized (2 ^ 18) a u.fst ∧ world a u.snd) p).two ((((evAfter (c' := .comp .snd (.comp .fst (.comp .fst .fst))) (k := 7) (vecIn_made.spec i.2) rfl).two
        (evAfter (c' := .pair (.comp .snd (.comp .snd .snd)) (.comp .fst (.comp .snd (.comp .fst .fst)))) (k := 13) ((Short.image_wide 28).spec lib _ _ _ _ p.2.2 x.ok.1) rfl)).comp
          fun _ ⟨_, _, e, a, b⟩ => e ▸ plus_made.spec _ _ _ _ a b).two (⟨x.w.snd, _, rfl, x.ok.2, le_rfl⟩ : Ev lib _ x.a.2 Leak.mem (.comp .snd (.comp .snd (.comp .fst .fst))) 7))).as
      fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ => by subst e e'; exact ⟨p.1, p.2, p', p''⟩).mono (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-! ## The laws -/
theorem readingAll_eq (c : _root_.Flurry.Code F.G σ R) (A : Mat) (E) (rho) (f : Many F.G w) (s : σ) : (Strong.readingAll (α := α) c A E rho f) s =
    (fun r => (E f ((∀ i, r.1.1 i) ∧ Injective f.sig ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = rho → f.pk.A = A)) r.1.2, r.2)) <$> checks c.callH f s := by
  change each f.m (fun i => verify c.callH f.pk f.msg (f.sig i)) s >>= _ = _ <$> (each f.m (fun i => verify c.callH f.pk f.msg (f.sig i)) s >>= _)
  rw [_root_.map_bind]; refine congrArg _ (funext fun r => ?_)
  change each f.m (fun i => recompute c.callH f.pk f.msg (f.sig i)) r.2 >>= _ = _ <$> (each f.m (fun i => recompute c.callH f.pk f.msg (f.sig i)) r.2 >>= _)
  rw [_root_.map_bind]; rfl
theorem callH_congr {c c' : _root_.Flurry.Code F.G σ R} (h : c.h = c'.h) (n : c.note = c'.note) : c.callH = c'.callH := by
  funext y s; simp only [Code.callH, h, n]
theorem checks_congr {c c' : _root_.Flurry.Code F.G σ R} (h : c.h = c'.h) (n : c.note = c'.note) (f : Many F.G w) (s : σ) : checks c.callH f s = checks c'.callH f s := by
  rw [callH_congr h n]
theorem checks_guard (f : Sampler) (c : _root_.Flurry.Code F.G σ R) (o : Many F.G w) (s : σ) : checks c.callH o s = checks (redrawn f (_root_.Flurry.guard c)).callH o s :=
  checks_congr rfl rfl o s
theorem bind_eq' {β : Type} {p p' : Prog Q R α} {k k' : α → Prog Q R β} (e : p = p') (e' : ∀ a, k a = k' a) : p >>= k = p' >>= k' := by rw [e, funext e']
theorem checks_via {Q' : Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (h : Bytes → Prog Q R Out) (f : Many F.G w) :
    (checks h f).via g = checks (fun y => (h y).via g) f := by
  simp only [checks, Common.via_bind, Common.via_each, Common.via_verify', Common.via_recompute', Common.via_pure]
theorem checks_call (h : Bytes → Prog Q R Out) (f : Many F.G w) : (checks call f : P _).via h = checks h f := (checks_via ..).trans (by simp only [Common.via_call])
variable [hF : Fine F] {f : Sampler} (near : ∀ (β : Type) [Finite β] (χ : PMF β), f β χ = χ) (laws : SimLaws F)
include near laws
theorem sis_law (A : Rival F w) (τ : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) : toSisBy f (toIdeal (strings F.G F.kit) A) τ a t = aside Own.law
    (sisFirst (a, t) >>= fun y => drawRing F ((sisCode f τ y.1.2 y.2.1).h · .empty) >>= fun r =>
      (A (y.1, r.vk, r.ek)).serve (hostAt (sisCode f τ y.1.2 y.2.1) y.1 r) (r.desk, .empty, .empty) >>= fun o =>
        ((certified (strings F.G F.kit) o.1).run o.2.1).serve (serverOf (sisCode f τ y.1.2 y.2.1) y.1 r).host o.2.2 >>= fun z => sisTail (sisCode f τ y.1.2 y.2.1) id o.1 z.2) := by
  refine congrArg (aside _) ?_
  rw [playBy, near, sisFirst, bind_map_left]
  refine congrArg _ (funext fun rho => ?_)
  erw [show (fun x s => redraw f ((_root_.Flurry.step (_root_.Flurry.guard (sim a.2 (solo (target a.2 t τ)))) rho a.2 x).run s)) = stepBy (sisCode f τ a.2 t) (rho, a.2) from
    funext₂ fun x s => laws.1 f _ _ _ _ (fun _ => rfl) rho x s, ideal_served _ (rho, a.2)]
  simp only [LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => congrArg _ (funext fun o => congrArg _ (funext fun z => ?_)))
  erw [readingAll_eq, bind_map_left]
  rw [sisTail, ← bind_pure_comp]
  refine bind_eq' (checks_guard f (sim a.2 (solo (target a.2 t τ))) _ _) fun r => ?_
  dsimp only [found, id]
  try congr
/-- The solver for a key with the simulator's samplers. -/
def keyBy (f : Sampler) (E : Event F.G) (𝒜 : Player F.G (Forgery F.G)) (τ : ℕ) : Hinted Prop := fun A t => let c := sim A (leaking A τ t)
  aside Own.law (playBy f (_root_.Flurry.guard c) A .empty 𝒜 (reading c A (wonAt E τ)))
abbrev under (F : Form) := Nilas.beside (Own.Ans (G := F.G)) hinting
omit near laws hF in
theorem still (K : Kept F.G) : (∀ x, Still (under F) (readG x K)) ∧ ∀ y, Still (under F) (readH (fun y => call (Sum.inl (Sum.inl y))) y K) := by
  refine ⟨fun x u => ?_, fun y u => ?_⟩
  · cases x with
    | commit st sd => simp only [readG]; cases K.cells (st, sd) <;> rfl
    | _ => rfl
  · simp only [readH]; cases K.set y <;> rfl
omit near laws hF in
theorem serve_under {Z V : Type} {Y : Z → Type} {Y' : V → Type} {M : Type} {N : M → Type} {κ : Type} (g : (x : Z) → υ → Prog V Y' (Y x × υ)) (h : (x : M) → κ × σ → Prog Z Y (N x × κ × σ))
    (h' : (x : M) → κ × σ × υ → Prog V Y' (N x × κ × σ × υ)) (e : ∀ x m s u, h' x (m, s, u) = (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$> (h x (m, s)).serve g u)
    (p : Prog M N α) : ∀ m s u, (p.serve h (m, s)).serve g u = (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> p.serve h' (m, s, u) := by
  induction p with
  | ret a => exact fun _ _ _ => rfl
  | draw l k ih => exact fun m s u => congrArg _ (funext fun b => ih b m s u)
  | ask x k ih =>
    intro m s u
    change (h x (m, s) >>= _).serve g u = _ <$> (h' x (m, s, u) >>= _)
    rw [Common.serve_seq, e, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih _ r.1.2.1 r.1.2.2 r.2)
omit near laws hF in
theorem reading_eq (c : _root_.Flurry.Code F.G σ R) (A : Mat) (E) (rho) (g : Many F.G 1) (e : g.m = 1) (s : σ) (i : Fin g.m) : ∃ ok x : (Fin g.m → Prop) × (Fin g.m → Read) → _,
    (reading (α := α) c A E rho ⟨g.r, g.pk, g.msg, g.sig i⟩) s = (fun r => (E ⟨g.r, g.pk, g.msg, g.sig i⟩ (ok r.1) (x r.1), r.2)) <$> checks c.callH g s := by
  obtain ⟨r, pk, msg, m, few, sig⟩ := g
  obtain rfl : m = 1 := e
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨fun y => y.1 0 ∧ r.pk = pk.encode ∧ (pk.rho = rho → pk.A = A), fun y => y.2 0, ?_⟩
  change verify c.callH pk msg (sig 0) s >>= _ = _ <$> ((verify c.callH pk msg (sig 0) s >>= _) >>= _)
  rw [LawfulMonad.bind_assoc, _root_.map_bind]; refine congrArg _ (funext fun y => ?_)
  change recompute c.callH pk msg (sig 0) y.2 >>= _ = _ <$> ((recompute c.callH pk msg (sig 0) y.2 >>= _) >>= _)
  rw [LawfulMonad.bind_assoc, _root_.map_bind]; rfl
omit near laws hF in
theorem checks_under {Z V : Type} {Y : Z → Type} {Y' : V → Type} {g : (x : Z) → υ → Prog V Y' (Y x × υ)} {c : _root_.Flurry.Code F.G σ Y} (h : ∀ y s, Still g (c.h y s))
    (f : Many F.G w) (s : σ) (u : υ) : checks (c.under g).callH f (s, u) = (fun r => (r.1.1, r.1.2, r.2)) <$> (checks c.callH f s).serve g u := by
  rw [checks_served (γ := 0), checks_served (γ := 0), Common.serve_serve_pair, Functor.map_map]
  refine (congrArg (Prog.serve · _ _) (funext₂ ?_)).trans (id_map _).symm
  rintro (y | e) ⟨s, u⟩
  · change (fun o => (o, c.note (.inr y) (head o) s, u)) <$> Prod.fst <$> (c.h y s).serve g u = _ <$> Prog.serve g (_ <$> c.h y s) u
    rw [Common.serve_map, h y s u]; simp only [Functor.map_map]
  · exact e.elim
theorem key_law (A : Rival F w) (τ : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) :
    Leak.solver F.large (keyBy f Strong.Past (Strong.wrap (toIdeal (strings F.G F.kit) A)) τ) a t = aside Own.law
    (keyFirst F.large (a, t) >>= fun y => drawRing F ((keyCode f τ y.1.2 y.2.1).h · (.empty, y.2.2)) >>= fun r =>
      (A (y.1, r.vk, r.ek)).serve (hostAt (keyCode f τ y.1.2 y.2.1) y.1 r) (r.desk, .empty, .empty, y.2.2) >>= fun o =>
        ((certified (strings F.G F.kit) o.1).run o.2.1).serve (serverOf (keyCode f τ y.1.2 y.2.1) y.1 r).host o.2.2 >>= fun z => keyTail (keyCode f τ y.1.2 y.2.1) Prod.fst τ y.1 o.1 z.2) := by
  let B (x : Pair × Leak.Mem) := let t' := t + Common.image a.2 x.1; let c := sim (G := F.G) a.2 (leaking a.2 τ t')
    playBy f (_root_.Flurry.guard c) a.2 .empty (Strong.wrap (toIdeal (strings F.G F.kit) A)) (reading c a.2 (wonAt Strong.Past τ))
  refine .trans ?_ ((aside_beside Own.law (sample (Leak.startBy F.large)) B (fun _ => hinting) (·.2) fun _ r => pure r.1).symm.trans (congrArg (aside _) ?_))
  · rw [show hinting = Leak.server Leak.hintBy from funext₂ fun | .inl _, _ | .inr _, _ => rfl]
    exact congrArg _ (funext fun x => (Leak.beside_eq ..).trans (bind_pure_comp ..).symm)
  rw [keyFirst, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun x => ?_)
  simp only [B]
  generalize t + Common.image a.2 x.1 = t'
  let c := sim (G := F.G) a.2 (leaking a.2 τ t'); let d := keyCode (F := F) f τ a.2 t'
  rw [playBy, near, bind_map_left, Common.serve_seq, Common.serve_sample, bind_map_left, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun rho => ?_)
  erw [show (fun x s => redraw f ((_root_.Flurry.step (_root_.Flurry.guard c) rho a.2 x).run s)) = stepBy (redrawn f (_root_.Flurry.guard c)) (rho, a.2) from
    funext₂ fun x s => laws.1 f _ _ _ _ (fun _ => rfl) rho x s, Common.serve_seq,
    serve_under (under F) _ (stepBy d (rho, a.2)) (fun x m s u => step_under (fun x s => (still s).1 x) (fun y s => (still s).2 y) rho a.2 x m s u),
    bind_map_left, LawfulMonad.bind_assoc, Strong.wrap, Common.serve_seq, ideal_served d (rho, a.2)]
  simp only [LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => congrArg _ (funext fun o => congrArg _ (funext fun z => ?_)))
  have e₁ : (do
      let ok ← each o.1.f.m fun i => verify (askH (G := F.G)) o.1.f.pk o.1.f.msg (o.1.f.sig i)
      let x ← each o.1.f.m fun i => recompute (askH (G := F.G)) o.1.f.pk o.1.f.msg (o.1.f.sig i)
      pure (⟨o.1.f.r, o.1.f.pk, o.1.f.msg, (handed (rho, a.2) o.1.f (ok, x)).sig ⟨0, one_pos⟩⟩ : Forgery F.G)) =
      (fun y => ⟨o.1.f.r, o.1.f.pk, o.1.f.msg, (handed (rho, a.2) o.1.f y).sig ⟨0, one_pos⟩⟩) <$> (checks call o.1.f : P _).via (askH (G := F.G)) := by
    rw [checks_call, checks]; simp only [_root_.map_bind, map_pure]
  erw [e₁, Common.serve_map, serve_askH, checks_call, Functor.map_map, bind_map_left, keyTail]
  refine congrArg _ (funext fun y => ?_)
  obtain ⟨ok, x', e₂⟩ := reading_eq (α := Prop) c a.2 (wonAt Strong.Past τ) rho (handed (rho, a.2) o.1.f y) rfl z.2.2.1 ⟨0, one_pos⟩
  have e₃ : checks d.callH (handed (rho, a.2) o.1.f y) z.2.2 = _ :=
    checks_under (c := redrawn f (_root_.Flurry.guard c)) (fun y s => (still s).2 y) (handed (rho, a.2) o.1.f y) z.2.2.1 z.2.2.2
  erw [e₂]
  dsimp only
  rw [e₃, bind_map_left, bind_pure_comp, Common.serve_map, bind_map_left, Functor.map_map, ← bind_pure_comp]
  refine bind_eq' (congrArg (Prog.serve (under F) · z.2.2.2) (checks_guard f c _ _)) fun r => ?_
  simp only [Common.via_pure, wonAt, won, Strong.Past]
omit near laws in
theorem lattice_programs (hS : StepCode F (fun _ => True) (2 ^ 18)) (hD : FrontCode F true) (hC : CertifiedCode F) (kit : KitCode F) (hM : SimCode F) (laws : SimLaws F)
    (hT : TailCode F) (hL : Leak.StartCode) : ∃ f : Sampler, f.Near (1 / 2 ^ 512) ∧ ∀ τ < F.U, ∃ K S : Reduction, (K.size ≤ extent F ∧ S.size ≤ extent F) ∧
    ∀ g t w x (A : Rival F w), F.kit.Within (4 * g + 2 ^ 17) t → Capped A x → let E := library g (long g)
      (Runs (Plain F.G) E K Instance Prop A (steps F w g t x) (fun _ => true) 2 (Reads F (Plain F.G) g E K x) ∧
        Runs (Plain F.G) E S Instance World.Target A (steps F w g t x) (fun _ => true) 2 (Reads F (Plain F.G) g E S x)) ∧
      World.rom.mlwe65 (Leak.solver F.large (keyBy f Strong.Past (Strong.wrap (toIdeal (strings F.G F.kit) A)) τ)) =
        (realm F.G).mlwe65 (fun a b => (around (Plain F.G) E K Instance Prop).run A (a, b)) ∧
      World.rom.stmsis65 (toSisBy f (toIdeal (strings F.G F.kit) A) τ) = (realm F.G).stmsis65 fun a b => (around (Plain F.G) E S Instance _).run A (a, b) := by
  obtain ⟨f, near, plain, hM⟩ := hM
  refine ⟨f, near, fun τ hτ => ?_⟩
  obtain ⟨⟨q₁, k₁, s₁, g₁, p₁, S₁, a₁, a₂, a₃, a₄, a₅, b₁, c₁, d₁⟩, q₂, k₂, s₂, g₂, p₂, S₂, a₁', a₂', a₃', a₄', a₅', b₂, c₂, d₂⟩ := hM τ hτ
  obtain ⟨t₁, _, z₁, -, h₁⟩ := hT k₁ g₁ p₁ τ hτ
  obtain ⟨_, t₂, -, z₂, h₂⟩ := hT k₂ g₂ p₂ τ hτ
  obtain ⟨S, sS, hS'⟩ := ideal_program (α' := World.Target) (tail := fun y t o s => sisTail (sisCode f τ y.2 t) id o s) (b := t₁) hS hD hC kit q₁ a₁ a₂ a₃ (by decide) b₁
    (fun A t w₀ n₀ n m s w h => let y := c₁ A t w₀ n₀ n m s w h; ⟨y.1, y.2.2.1, y.2.2.2.1⟩) d₁ (Sized.out.trans (by decide) : sisFirst_made.code.size ≤ _) (by omega)
    (fun g i => (sisFirst_made.spec _ _ _ i).mono (fun _ _ => id) (by decide)) fun g w W n y t r o s z l h => (h₁ _ _ id _ g 0 _ _ (d₁ g y.2 t (num 0) 0 0) (fun b s => (q₁ ..).1 b)
      (fun n m s v h => let y := c₁ _ _ _ _ n m s v h; ⟨y.1, y.2.2.2.2⟩) W w n y r o s z l h).1
  obtain ⟨K, sK, hK⟩ := ideal_program (α' := Prop) (tail := fun y t o s => keyTail (keyCode f τ y.2 t) Prod.fst τ y o s) (b := t₂) hS hD hC kit q₂ a₁' a₂' a₃' le_rfl b₂
    (fun A t w₀ n₀ n m s w h => let y := c₂ A t w₀ n₀ n m s w h; ⟨y.1, y.2.2.1, y.2.2.2.1⟩) d₂ (Sized.out.trans (by decide) : (keyFirst_made hL F.large).code.size ≤ _) (by omega)
    (fun g i => ((keyFirst_made hL F.large).spec _ _ _ i).mono (fun _ _ => id) (by decide)) fun g w W n y t r o s z l h => (h₂ _ _ Prod.fst _ g 0 _ _ (d₂ g y.2 t (num 0) 0 0)
      (fun b s => (q₂ ..).1 b) (fun n m s v h => let y := c₂ _ _ _ _ n m s v h; ⟨y.1, y.2.2.2.2⟩) W w n y r o s z l h).2
  refine ⟨K, S, ⟨sK, sS⟩, fun g t w x A ht hA => ⟨⟨(hK g t w x A ht hA).1, (hS' g t w x A ht hA).1⟩, ?_, ?_⟩⟩
  · have side := Common.Ladder.sideOracles _ _ (Own.law (G := F.G))
    exact (congrArg _ (funext₂ fun a b => key_law plain laws A τ a b)).trans ((side.2.1 _ _).symm.trans (mlwe_same (W := realm F.G) fun a b => (hK g t w x A ht hA).2 (a, b)))
  · have side := Common.Ladder.sideOracles _ _ (Own.law (G := F.G))
    exact (congrArg _ (funext₂ fun a b => sis_law plain laws A τ a b)).trans ((side.2.2.2.1 _ _ _).symm.trans (stmsis_same (W := realm F.G) fun a b => (hS' g t w x A ht hA).2 (a, b)))
end Cost.Flurry
