import Aggregate.Counted.Proof.Planted.Top
import Aggregate.Counted.Statement.Whole
import Aggregate.Costed.Proof.Descent
/-! # The reduction and the adversary as one program -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
namespace Aggregate.Planted
open Classical Common Cost Cost.Val Form Function
open Cost.Data (code)
open Forgers hiding cell first host last Move Reply State Log Low Ctx logAt held keysAt library check Prices Caps Player cell_made
  first_made sign_made corrupt_made hash_made hostCode hostCode_size host_sim credited ev_state ev_read ev_write ex_sign ex_keygen
  ev_blank ev_unsigned ex_request logOf asks hosts ex_check ev_pairs pick_made close_made lastCode lastCode_size last_sim
  charged program certified ends_mono played euf_eq Runs around steps Capped

open scoped ENNReal

/-! ## Code against its own run -/
section
variable {Q α β σ : Type} {R : Q → Type} [Data Q] [∀ x, Data (R x)] {E : Library} {κ : ℕ}
/-- Moves go by their codes, replies are short, and each move has its charge. -/
def short (R : Q → Type) [∀ x, Data (R x)] (κ : ℕ) (φ : Q → ℕ) : Port Q R :=
  ⟨fun x u => u = .inl (code x), fun _ r w => w = code r ∧ w.size ≤ κ, φ⟩
theorem wp_avg (g : (x : Empty) → Unit → PMF (Unit × Unit)) (p : Closed α) (f : α → ℝ≥0∞) :
    wp p f = avg (lawWith g p ()) fun r => f r.1 := by
  induction p with
  | ret a => exact (avg_pure (a, ()) fun a => f a.1).symm
  | draw μ k ih => simp only [wp_draw, ih]; exact (avg_bind _ _ _).symm
  | ask x k ih => exact x.elim
omit [Data Q] [∀ x, Data (R x)] in
theorem via_then_serve {Q' Q'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} (d : (x : Q) → Prog Q' R' (R x))
    (h : (x : Q') → σ → Prog Q'' R'' (R' x × σ)) (p : Prog Q R α) : ∀ s, (p.via d).serve h s = p.serve (fun x s => (d x).serve h s) s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw l k ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact fun s => (Law.serve_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
end
theorem onSupport_map {β : Type} (l : PMF β) : (onSupport l).map Subtype.val = l := by
  rw [PMF.map, ← PMF.bindOnSupport_eq_bind, onSupport, PMF.bindOnSupport_bindOnSupport]
  simp only [PMF.pure_bindOnSupport, Function.comp]
  exact PMF.bindOnSupport_pure l
theorem sim_ran {X : Setting} {U κ : ℕ} {E : Library} {y₀ : X.Y} {φ : Move X U → ℕ} {out : X.Y → ℕ} {P : Val × ℕ → ℕ → Prop} :
    ∀ (m : Run (Val × ℕ)) (u N : ℕ), m.Calls (·.isRight) 0 → Ends (Reply X U) E κ P m u → Charged (fun _ => false) φ out (moves κ y₀ m) N →
    Sim 0 (short (Reply X U) κ φ) (fun y z j => y = decode z.1 ∧ (∃ n, P z n) ∧ j + out y ≤ N) (moves κ y₀ m) m
  | .ret _, _, _, _, h, c => .ret ⟨rfl, ⟨_, h⟩, (Nat.zero_add _).trans_le c⟩
  | .draw l k, u, N, g, h, c => .alike ⟨.refl _, .refl _⟩ (m' := .draw (onSupport l) fun a => k a.1)
      (by conv_lhs => rw [← onSupport_map l]
          exact (Alike.map (onSupport l) Subtype.val (k := fun a => k a.1) (k' := k) fun _ _ => .refl _).symm) (Sim.same _ fun x hx => sim_ran (k x.1) u N (g x.1) (h x.1 x.2) (c x hx))
  | .ask (.inr _) _, _, _, g, _, _ => absurd g.1 (by simp)
  | .ask (.inl v) k, u, N, g, h, c => by
    rw [moves, dif_pos h.1] at c ⊢
    replace c := (if_neg Bool.false_ne_true).mp c
    refine Sim.ask (J := short (Reply X U) κ φ) (congrArg Sum.inl h.1.choose_spec.symm) ?_
    rintro r _ ⟨rfl, hr⟩
    have c' := c.2 r
    dsimp only at c'
    rw [if_pos hr] at c' ⊢
    refine (sim_ran (k (code r)) _ _ (by simpa using g.2 _) (h.2 _ h.1.choose_spec r hr) c').mono fun y z j ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩
    have := c.1
    change j + φ _ + _ ≤ _; omega
variable {C : Ctx} {U : ℕ}
theorem sim_law [Inj C.Q] {β σ : Type} {P : β → Val × ℕ → ℕ → Prop} {p : Low C.ρ C.R β} {c v} (H : Sim 0 C.J P p (run C.E c v))
    (h : (x : C.Q) → σ → PMF (C.R x × σ)) (short : ∀ x s, ∀ r ∈ (h x s).support, (code r.1).size ≤ C.κ) (s : σ)
    {F : β × σ → ℝ≥0∞} {G : (Val × ℕ) × σ → ℝ≥0∞} (hF : ∀ a, F a ≤ 1) (hG : ∀ a y j s, P a y j → F (a, s) ≤ G (y, s)) :
    avg (lawWith h (aside (fun _ => unif C.ρ.Coins) p) s) F ≤
      avg (lawWith h (aside (fun z : ℕ × Val => C.E.law z.1 z.2) (link C.E c v)) s) G := by
  have law (β : C.X.Place) : C.E.law 8 (code β) = (unif C.ρ.Coins).map code := C.law 8 _
  have hJ := base_lands (E := C.E) (R' := C.R) (ρ := C.κ) (ν := fun _ : C.X.Place => unif C.ρ.Coins) (e := fun β => (8, code β)) law
  rw [avg_aside, avg_aside, link_eq, Cost.lawWith_via]
  simpa using H.law (F := fun r => F (r.1, r.2.2)) (G := fun r => G (r.1, r.2.2)) (fun x u s t F G hc hr H =>
    low_couples (fun _ _ h => Inj.out (α := C.X.Place) (Prod.mk.inj h).2) (base_law law) short x u s t F G (hJ x u hc).1 hr fun y w s' t' hy =>
      H y w s' t' ((hJ x u hc).2.1 y w hy)) (fun _ => hF _) 0 (fun _ => none, s) (fun _ => none, s)
    ⟨rfl, fun z => ⟨rfl, fun w hw => by cases hw⟩⟩ fun a y n s' t' hP hr => by simpa [← hr.1] using hG a y n s'.2 hP

/-! ## The program -/
theorem names_made (u : Fin U) : Made (150 + 2 * U.size) fun c => ∀ (C : Ctx) w,
    Ex C.E 0 C.J w ((fun keys => (C.X.addr (keys u).1, keys)) <$> each U fun _ => inside C.X.Γ.keygen) (both (sized C.κ) (keysAt C U)) c
      (C.p.bit * C.κ + (U + 1) * (C.p.keygen + 2 ^ 6 + 2 ^ 3 * U.size)) :=
  ⟨_, fun C w => ex_le (ex_map (ex_keys U) fun z => ev_both (ev_addr (ev_left (ev_get (ev_snd z.ok) (ev_place u)))) (ev_snd z.ok))
    (by simp only [wd_eq]; ring_nf; omega), have := sized_place u
    Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one, show Nat.size 11 = 4 from rfl]; omega)⟩
/-- The keys and the salt, from the input of the second stage. -/
abbrev opened : Code := .pair (.comp .snd .fst) (.pair (.comp .snd .snd) (.num 0))
def linked (u : Fin U) (a cr cs cg : Code) : Code :=
  .comp (lastCode u cg) (.comp (.serve a (hostCode u cr cs cg)) (first_made U u opened).code)
theorem joined_sim {I : Type} {W : Below C.ρ U I C.R} {cr cs cg a : Code} {g : ℕ × ℕ × ℕ} (H : Coded C W cr cs cg g) (u : Fin U) {i w n t N y₀}
    (small : Leaves (fun z => ∀ j, (code (z.1 j).1).size ≤ C.κ) (W.opening i))
    (opens : Ex C.E 0 C.J w (W.opening i) (both (keysAt C U) (both (sized C.κ) (sized C.κ))) opened n)
    (within : Within C.X U C.E a C.κ t) (paid : ∀ i, Charged (fun _ => false)
      (C.fare u g) (fun y => C.ends U g.1 (code y).size) (ran C.X U C.E a C.κ y₀ i) N) :
    Sim 0 C.J (fun y (z : Val × ℕ) j => z.1 = code y ∧ z.2 + z.1.size ≤
      n + C.p.bit * C.κ + (U + 1) * (2 ^ 9 + 2 ^ 5 * U.size) + 2 * C.p.index + t + N + 3)
      (first W u i >>= fun y => (ran C.X U C.E a C.κ y₀ y.1).serve (host W u) y.2 >>= fun r => last W u r.1 r.2) (run C.E (linked u a cr cs cg) w) := by
  have hosts : Hosts C.E 0 (short (Reply C.X U) C.κ (C.fare u g)) C.J
      (credited C U) (host W u) (hostCode u cr cs cg) := ⟨fun x v s t k hx hS => by
    obtain rfl : v = code x := Sum.inl.inj hx
    refine (host_sim H u x s t k hS).mono fun y z j ⟨h1, k', h2, h3⟩ => ⟨h1, k', h2, le_trans ?_ h3⟩
    have : 1 ≤ (code x).size := by cases code x <;> simp [Val.size]
    omega, fun x z s hx => nomatch hx⟩
  change Sim _ _ _ (Prog.bind _ _) (Prog.bind (Prog.bind _ _) _)
  rw [Law.bind_assoc]
  refine (((first_made U u opened).spec C I W i w n opens).out.leaves
    (F := fun y : ((Fin U → C.X.Γ.PK) × C.X.F.Salt) × State C.ρ U => ∀ j, (code (y.1.1 j)).size ≤ C.κ)
    (Ladder.leaves_bind (F := fun z : (Fin U → C.X.Γ.PK × C.X.Γ.SK) × _ => ∀ j, (code (z.1 j).1).size ≤ C.κ) (fun _ k => by exact k) small)).bind fun y z j ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h0⟩ => ?_
  change Sim _ _ _ (Prog.bind _ _) (Prog.bind (Prog.bind (run C.E (.serve _ _) z.1) _) _)
  rw [run_serve, Law.bind_assoc, Law.map_bind, h1]
  have A := within y.1 h0
  have B := paid y.1
  rw [ran, if_pos h0] at B ⊢
  refine (Sim.serve hosts (sim_ran _ 0 N A.1 A.2 B) y.2 z.1.snd (2 * C.p.index) 0
    ⟨1, 1, h3, by omega⟩).bind ?_
  rintro r x j' ⟨j₁, k', ⟨e₁, ⟨m, e₂, ⟨y', e₃⟩, e₄⟩, e₅⟩, h5, h6⟩
  have e₆ : x.1.1 = code r.1 := by rw [e₁, ← e₃, decode_code]
  change Sim _ _ _ _ (Prog.bind (run C.E (lastCode u cg) (pair x.1.1 x.2.1)) _)
  rw [e₆]
  refine (last_sim H u r.1 r.2 _ k' h5).right _ fun b z' j₂ ⟨h7, h8⟩ => ⟨h7, ?_⟩
  simp only at *; omega

/-! ## The two players -/
section
variable {X : Setting} {V : Type} [Data V] (write : X.Y → X.F.proof.Wit → X.Γ.PK × Bytes → V) (lost : V)
abbrev Asks (X : Setting) := Two (fun _ : X.F.List' => X.F.Salt) fun _ : X.Place => X.D.Entry
/-- The role that keeps all that both players read. It is no program. -/
def keeper (X : Setting) : Role X where
  Seed := Unit
  Coins := Unit
  Got := X.D.Entry
  Out := Option ((X.Y × X.F.Salt × X.D.Table × Log X) × X.Γ.PK × Bytes)
  out := ⟨fun _ => num 0⟩
  make z := z.2.2.1
  finish z T log := z.2.1.map fun e => ((z.1, z.2.2.1, T, log), e)
def moverBelow (U : ℕ) : Below (mover write lost) U ((Fin U → X.Γ.PK × X.Γ.SK) × X.F.Salt) (Asks X) where
  opening i := pure (i.1, i.2, ())
  request sk m := inside (X.Γ.sign sk m)
  salt l := call (R := Two (Asks X) _) (.inl (.inl l))
  got β := call (R := Two (Asks X) _) (.inl (.inr β))
def keeperBelow (X : Setting) (U : ℕ) : Below (keeper X) U ((Fin U → X.Γ.PK × X.Γ.SK) × X.F.Salt) (Asks X) where
  opening i := pure (i.1, i.2, ())
  request sk m := inside (X.Γ.sign sk m)
  salt l := call (R := Two (Asks X) _) (.inl (.inl l))
  got β := call (R := Two (Asks X) _) (.inl (.inr β))
variable (u : Fin U) (B : Player X U)
def kept' (i : (Fin U → X.Γ.PK × X.Γ.SK) × X.F.Salt) :
    Prog (X.F.List' ⊕ X.Place) (Asks X) (Option ((X.Y × X.F.Salt × X.D.Table × Log X) × X.Γ.PK × Bytes)) := (layer (keeperBelow X U) u).run B i
/-- The witness of what the keeper keeps. -/
abbrev found (z : X.Y × X.F.Salt × X.D.Table × Log X) := witness X z.1 z.2.1 z.2.2.1 z.2.2.2
theorem keeper_plays (placed : ∀ o e, X.F.place o e = X.addr e.1) (keys s) :
    Alike ((Option.map fun z => (⟨(X.said z.1.1).1, found z.1, z.2⟩ : X.F.Candidate)) <$> kept' u B (keys, s))
      (Lazy.playing X.names (reader B) (fun pk => X.addr (pk u)) (· = u) keys s) := by
  refine .trans (of_eq ((aside_map _ _ _).symm.trans (congrArg (aside _) ?_))) (idled _ fun _ => none)
  refine (run_eq (keeperBelow X U) _ (g := fun z =>
    (z.1.target (fun pk => X.addr (pk u)) (· = u) (pub keys)).map fun y => (⟨z.1.sub, z.1.wit, y.2⟩ : X.F.Candidate)) placed
    (fun y ok v T log => ?_) B).trans (.trans ?_ (Forgers.via_bind _ _ _).symm)
  · change Option.map _ (Option.map _ (Option.map _ _)) = Option.map _ _
    rw [Option.map_map, Option.map_map]; rfl
  · refine congrArg (Prog.bind · _) (.trans ?_ (via_run _ _ _ _ _ _ _).symm)
    congr 1
    exact funext fun i => funext fun m => (ite_self _).trans (via_inside _ _).symm
theorem keeper_moves (i) : (layer (moverBelow write lost U) u).run B i =
    (fun o => o.elim lost fun z => write z.1.1 (found z.1) z.2) <$> kept' u B i := by
  refine .trans (congrArg (aside _) ?_) (aside_map _ _ _)
  have e : host (moverBelow write lost U) u = host (keeperBelow X U) u := by
    funext x s; rcases x with ((x | x | x) | x) | x <;> rfl
  change Prog.bind (Prog.serve (host (moverBelow write lost U) u) _ _) _ = Prog.bind (Prog.bind (Prog.serve (host (keeperBelow X U) u) _ _) _) _
  rw [e]
  refine .trans (congrArg (Prog.bind _) (funext fun r => ?_)) (Law.bind_assoc _ _ _).symm
  refine .trans (congrArg (Prog.bind _) (funext fun T => ?_)) (Law.bind_assoc _ _ _).symm
  refine .trans ?_ (Law.map_bind _ _ _).symm
  refine congrArg (Prog.bind _) (funext fun x => congrArg Prog.ret ?_)
  exact elim_map _ (fun e => ((r.1, r.2.1.2.1, filled T, x.2), e)) lost fun z => write z.1.1 (found z.1) z.2
end
def nobody (x : Empty) (_ : Unit) : PMF (Unit × Unit) := x.elim
theorem wp_served {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} (d : (x : Q) → Prog Q' R' (R x)) (h : (x : Q') → σ → Closed (R' x × σ))
    (p : Prog Q R α) (s : σ) (f : α × σ → ℝ≥0∞) : wp ((p.via d).serve h s) f = avg (lawWith (fun x (u : σ × Unit) =>
      (lawWith nobody ((d x).serve h u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)) p (s, ())) fun r => f (r.1, r.2.1) := by
  rw [via_then_serve, wp_avg nobody, Common.lawWith_serve, avg_map]
theorem avg_mapped {Q α β σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (g : α → β) (p : Prog Q R α) (s : σ) (φ : β × σ → ℝ≥0∞) :
    avg (lawWith h (g <$> p) s) φ = avg (lawWith h p s) fun r => φ (g r.1, r.2) := by rw [Common.lawWith_map, avg_map]
theorem leaves_map {Q α β : Type} {R : Q → Type} {P : β → Prop} {g : α → β} (h : ∀ a, P (g a)) (p : Prog Q R α) : Leaves P (g <$> p) :=
  Ladder.leaves_bind (F := fun _ => True) (f := fun a => .ret (g a)) (fun a _ => h a) (Ladder.leaves_all _)
theorem wp_alike {α : Type} {p p' : Closed α} (h : Alike p p') (f : α → ℝ≥0∞) : wp p f = wp p' f := by
  rw [wp_avg nobody, wp_avg nobody, h.lawWith_eq]
theorem aside_inside {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : ∀ p : Closed α, aside ν (inside p) = p
  | .ret _ => rfl | .draw _ k => congrArg _ (funext fun b => aside_inside ν (k b)) | .ask x _ => x.elim

theorem programmed : Programmed := by
  intro U u
  refine ⟨(names_made u).code, program u opened (.comp (.box 2) (.pair .fst .snd)) (.comp .ask (.pair (.num 0) .id))
    (.comp .ask (.pair (.num 1) .id)), ?_, ?_⟩
  · have h1 : (names_made u).code.size ≤ _ := Sized.out
    have h2 := program_size u opened (.comp (.box 2) (.pair .fst .snd)) (.comp .ask (.pair (.num 0) .id)) (.comp .ask (.pair (.num 1) .id))
    simp only [Code.size, Nat.size_zero, Nat.size_one, show Nat.size 2 = 2 from rfl] at h2
    omega
  intro X _ _ _ S Named M run write lost p κ c s v ω a y₀ g x J won fits role free top lent within capped good
  have agrees : (∀ j < 13, M.library.law j = (library (mover write lost) p).law j ∧ M.library.box j = (library (mover write lost) p).box j ∧
      M.library.fee j = (library (mover write lost) p).fee j) ∧ M.library.toll = (library (mover write lost) p).toll :=
    ⟨fun j hj => ⟨funext fun v => (if_pos (top ▸ hj)).trans (by rw [lent]), funext fun v => (if_pos (top ▸ hj)).trans (by rw [lent]),
      funext fun v => (if_pos (top ▸ hj)).trans (by rw [lent])⟩, funext fun | .inl _ => free.symm | .inr _ => rfl⟩
  let C₀ : Ctx := { X, ρ := mover write lost, κ, c, s, v, ω, fits, role, p, Q := Empty, R := fun _ => Unit, E := M.library, agrees }
  let C : Ctx := { X, ρ := mover write lost, κ, c, s, v, ω, fits, role, p, Q := _, R := Asks X, E := M.library, agrees }
  have : Inj X.Place := ⟨fits.short.2.1.1⟩
  have : Inj X.F.List' := ⟨fits.codes.2.2.2.2⟩
  have : Inj C.Q := inferInstanceAs (Inj (X.F.List' ⊕ X.Place))
  have : Inj C₀.Q := inferInstanceAs (Inj Empty)
  have : Inj M.Said := ⟨role.codes⟩
  have H : Coded C (moverBelow write lost U) (.comp (.box 2) (.pair .fst .snd)) (.comp .ask (.pair (.num 0) .id))
      (.comp .ask (.pair (.num 1) .id)) (κ + 2 ^ 8, 0, 0) :=
    ⟨fun sk m a b w w' h h' => own_sign h h',
      fun l b w h => (ex_below (C := C) (x := .inl l) (ev_inl (ev_id h))).mono (fun y _ k => ⟨k.1, k.1 ▸ fits.values.2 y⟩)
        (by change _ + p.request + _ ≤ _; simp only; omega),
      fun β w h => ex_le (ex_below (C := C) (x := .inr β) (ev_inr (ev_id h))) (by change 1 + 3 + (κ + 3) + p.request + 1 ≤ κ + 2 ^ 8; omega)⟩
  let N := x.q * (p.sign + p.bit * (κ + 1) + 2 ^ 3 * U.size + 2 ^ 8) + x.r * (κ + 2 ^ 8 + 2 * p.entry + 4 * κ + 2 ^ 8) +
    x.n * (p.draw + p.index * (v + 3) + 2 ^ 8) + x.k * 0 + x.g * (p.draw + p.index * (v + 3) + 2 ^ 8) + x.t * (4 * p.index + 8) +
    x.m * p.bit + C.ends U (κ + 2 ^ 8) x.o
  have paid (i) : Charged (fun _ => false) (C.fare u (κ + 2 ^ 8, 0, 0))
      (fun y => C.ends U (κ + 2 ^ 8) (code y).size) (ran X U M.library a κ y₀ i) N :=
    charged (φ := C.base u (κ + 2 ^ 8, 0, 0)) (by rintro (((_ | _ | _) | _) | _) <;> simp [Ctx.base, C]) (capped i).1 (capped i).2.1 (capped i).2.2.1
      ((capped i).2.2.2.2.2.1 u) (capped i).2.2.2.2.2.2.1 (capped i).2.2.2.1 (capped i).2.2.2.2.2.2.2 (leaves_mono (fun _ => ends_mono) (capped i).2.2.2.2.1)
  let P : Costed.Program := ⟨(names_made u).code, linked u a (.comp (.box 2) (.pair .fst .snd)) (.comp .ask (.pair (.num 0) .id))
    (.comp .ask (.pair (.num 1) .id)), g + steps p U κ c s v ω 1 X.most 0 x⟩
  change _ ≤ Descent.pr ((M.programs run).law P) _
  rw [wins_eq, Costed.Proof.law_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (wp_le_one _ fun _ => ind_le_one _)) ?_
  simp only [atEnd, Descent.challenge, Lazy.player, Costed.Format.player, bind_eq, pure_eq, map_eq, wp_bind, wp_ret, sample_bind, wp_draw,
    serve_bind, serve_ret]
  have one (F : (Fin U → X.Γ.PK × X.Γ.SK) → ℝ≥0∞) (G : Val × ℕ → ℝ≥0∞) (hF : ∀ k, F k ≤ 1) (hG : ∀ keys (y : Val × ℕ),
      y.1.fst = code (X.addr (keys u).1) → keysAt C U keys y.1.snd →
      y.2 ≤ p.bit * κ + (U + 1) * (p.keygen + 2 ^ 6 + 2 ^ 3 * U.size) → F keys ≤ G y) :
      wp (each U fun _ => X.Γ.keygen) F ≤ wp (M.exec (fun _ : Empty => Unit) P.names (num 0)) G := by
    have k := sim_law (C := C₀) (((names_made u).spec C₀ (num 0)).out.leaves (F := fun z => z.1 = X.addr (z.2 u).1)
      (leaves_map (fun _ => by rfl) _)) nobody (fun x => x.elim) ()
      (F := fun r => F r.1.2) (G := fun r => G r.1) (fun _ => hF _) fun z y j _ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ =>
        hG z.2 y (h4 ▸ h1.1) h2 ((Nat.le_add_right _ _).trans h3)
    rw [aside_map, ← inside_each, aside_inside, Common.lawWith_map, avg_map] at k
    rw [wp_avg nobody, wp_avg nobody]
    exact k
  refine one _ _ (fun _ => mean_le _ fun _ _ => mean_le _ fun _ _ => wp_le_one _ fun _ => ind_le_one _) fun keys y h1 h2 h3 => ?_
  rw [h1, decode_code]
  refine mean_mono _ fun z _ => mean_mono _ fun s₀ _ => ?_
  rw [← wp_alike ((alike_via (keeper_plays u (ran X U M.library a κ y₀) fits.placed keys s₀) _).serve_left _ _), wp_served, wp_served,
    Common.lawWith_map, avg_map]
  have opens : Ex C.E 0 C.J (pair (pair (code (X.addr (keys u).1)) y.1.snd) (code (z.1, s₀))) ((moverBelow write lost U).opening (keys, s₀))
      (both (keysAt C U) (both (sized κ) (sized κ))) opened 9 :=
    Ex.pure (h := ⟨_, 9, rfl, ⟨h2, ⟨rfl, fits.short.2.2.2.1.2 s₀⟩, rfl, role.short.1.2 ()⟩, le_rfl⟩)
  refine le_trans ?_ (sim_law (joined_sim H u (fun j => (h2 j).1.1 ▸ (h2 j).1.2) opens within paid) _ (fun x _ r _ => ?_) _
    (F := fun r => ind (Descent.Win S J (Descent.out run ⟨X.addr (keys u).1, z.1, X.D.shift (X.addr (keys u).1) z.2, s₀, r.2.1⟩ (M.move r.1))))
    (fun _ => ind_le_one _) fun b w j l ⟨h4, h5⟩ => ?_)
  · refine le_trans ?_ (le_of_eq (congrArg (fun q => avg (lawWith _ q _) _) (keeper_moves write lost u (ran X U M.library a κ y₀) (keys, s₀)).symm))
    refine le_trans ?_ (avg_mapped _ _ _ _ _).ge
    refine avg_mono _ fun r _ => ind_mono fun ⟨c, hc, hw⟩ => ?_
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hc
    simp only [ho, Option.elim_some]
    exact good _ _ _ _ _ _ hw
  · rcases x with x | x
    exacts [fits.short.2.2.2.1.2 _, fits.short.2.2.1.2 _]
  · refine ind_mono fun hw => ?_
    have back : decode (α := M.Said) w.1 = b := h4 ▸ decode_code (α := M.Said) b
    have small : y.2 + w.2 + w.1.size ≤ g + steps p U κ c s v ω 1 X.most 0 x := by
      simp only [N, Ctx.ends, Ctx.each, C] at h5
      unfold steps; rw [free]; ring_nf at *; omega
    rw [if_pos ⟨small, b, h4.symm⟩]
    exact back ▸ hw
end Aggregate.Planted
