import Common.Channels.Proof.Running
import Graupel.Keygen.Joins.Proof.Resharing.Hashes
import Graupel.Keygen.Joins.Proof.Resharing.Run
import Graupel.Keygen.Joins.Proof.Solvers.All
import Graupel.Keygen.Joins.Statement.Clash
import Graupel.IdealKeygen.Resharing.Main
import Graupel.Reshare.Strong.Main
import Graupel.Turns.Request.Proof.Counts
/-! # Resharing after key generation: the step to the game with one change, and the bounds -/
noncomputable section
namespace Graupel.Reshare.Joins
open Classical Finset Function Common Common.Threshold Graupel.Keygen.Joins
open Graupel.Keygen.Links (Tools)
open Graupel.Keygen.Links.Trim (leaves_via leaves_seq leaves_all)
open Common (Layer Game)
open IdealKeygen (Blind fill)
open IdealKeygen.Written (keysAt)
open IdealKeygen.Seeding (liftKeys)
open AfterKeygen (Rings view dealing)
open Strong (Win pointGoal Generated.course)
open Strong.Control.Generated (closing success_eq same_real)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {Λ : Tools} {c : Count} {α : Type}
  {win : Win E L kem α} {out : α → α} (B : Ideal.Adversary (later F C Λ c win out))

/-! ## The clash -/
def playing : Prog Oracles Oracles.Ans (α × Ideal.Stage Λ.Hist × (List (Stored Λ.Hist) ⊕ Board F)) :=
  Ideal.play (L.t 0) (L.n 0) (bad C 0) ((moving F C Λ c win out).drawn (drawing F C)) routing.up seeds (Ideal.Adversary.unover B)
variable (C c win out) in
def settled (u : List (Stored Λ.Hist) ⊕ Board F) : PMF (Board F) :=
  Keygen.Joins.ready (F := moving F C Λ c win out) (μ := drawing F C) u
def readied {β : Type} (φ : α × Left F Λ → Prog Oracles Oracles.Ans β) : Prog Oracles Oracles.Ans β :=
  playing B >>= fun r => sample (settled C c win out r.2.2) >>= fun g => φ (r.1, r.2.1, g)
theorem split_le : Ideal.chance (L.t 0) (L.n 0) (bad C 0) _ B ≤ (Env.random Oracles.dist).Pr (readied B fun r => pure (Clash r.2.1 r.2.2)) +
    (Env.random Oracles.dist).Pr (readied B (clean F C Λ c win out)) := by
  let p := readied B fun r => (r, ·) <$> (moving F C Λ c win out).last r.1 r.2.2
  have map {A : (α × Left F Λ) × Prop → Prop} : A <$> p = readied B fun r => (fun w => A (r, w)) <$> (moving F C Λ c win out).last r.1 r.2.2 := by
    simp only [p, readied, _root_.map_bind, Functor.map_map]
  have := (Env.random Oracles.dist).pr_le_add_of_imp p (A := fun r => r.1.2.1.Passes (L.t 0) (L.n 0) (bad C 0) ∧ r.2)
    (B := fun r => Clash r.1.2.1 r.1.2.2) (C := fun r => (r.1.2.1.Passes (L.t 0) (L.n 0) (bad C 0) ∧ r.2) ∧ ¬ Clash r.1.2.1 r.1.2.2)
    fun r _ h => (Classical.em _).imp_right fun n => ⟨h, n⟩
  rw [map, map, map] at this
  have game : Ideal.game (L.t 0) (L.n 0) (bad C 0) _ routing.up seeds (Ideal.Adversary.unover B) = readied B fun r =>
      (r.2.1.Passes (L.t 0) (L.n 0) (bad C 0) ∧ ·) <$> (moving F C Λ c win out).last r.1 r.2.2 := bind_congr fun _ => _root_.map_bind ..
  refine (sound.chance _ _ _ B).le.trans (game ▸ this.trans (add_le_add_left ?_ _))
  refine Prog.Below.pr (.right _ fun r => .right _ fun g σ h s => ?_) _
  rw [mean_lawWith_map, mean_lawWith_pure]
  exact le_of_eq_of_le (by rfl) (mean_const ..).le
theorem clash_le : (Env.random Oracles.dist).Pr (readied B fun r => pure (Clash r.2.1 r.2.2)) ≤ clash B := by
  let A (r : α × Ideal.Stage Λ.Hist × (List (Stored Λ.Hist) ⊕ Board F)) : Prop := r.2.2.elim (fun _ => False) (Clash r.2.1)
  have empty (l : List (Stored Λ.Hist)) (k) : (l.foldr (moving F C Λ c win out).store (.first F C k)).made = [] := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  have first : (readied B fun r => pure (Clash r.2.1 r.2.2)).Below (A <$> playing B) := by
    refine Prog.Below.right (playing B) ?_
    rintro ⟨a, σ, l | b⟩
    · refine below_of (.refl _) (Prog.Same.sample_const (settled C c win out (.inl l)) _).symm (below_draw _ fun g m => .pure ?_)
      obtain ⟨_, n, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 n
      cases σ
      exacts [id, id, fun ⟨_, h, _⟩ => by rw [empty] at h; cases h]
    · exact .of_same (Prog.Same.sample_pure b _)
  refine (first.pr _).trans ?_
  rw [← sound.law, ← pr_aside, via_map, aside, serve_map, Functor.map_map, clash, Common.collision]
  erw [play_over _ _ _ sound.route_up, Functor.map_map, bind_map_left]
  rw [playing]
  refine Prog.Below.pr (Prog.Below.right _ ?_) _
  rintro ⟨⟨a, σ, l | b⟩, t⟩
  · exact .pure False.elim
  cases σ with
  | storing κ d U =>
    refine .pure fun ⟨x, m, e⟩ => ⟨nofun, ?_⟩
    obtain ⟨y, h⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, m, decide_eq_true e⟩ :
      (b.made.find? fun x => F.hash (.inr (.handle x.1 x.2)) = Λ.digest d.origin).isSome)
    show Λ.hash _ = F.hash (.inr (.handle (Option.getD _ _ : Digest × ByParty Values).1 (Option.getD _ _ : Digest × ByParty Values).2))
    erw [h]
    exact (Channels.chain_eq ..).symm.trans (of_decide_eq_true (List.find?_some h :)).symm
  | _ => exact .pure False.elim

/-! ## The two runs -/
theorem each_draws {Q β : Type} {R : Q → Type} {n : ℕ} {p : Fin n → Prog Q R β} {μ : Fin n → PMF β} (e : ∀ i, (p i).Same (sample (μ i))) :
    (each n p).Same (sample (each n μ)) := by
  induction n with
  | zero => exact (Prog.Same.sample_pure _ pure).symm
  | succ n ih =>
    refine ((e 0).bind fun a => (ih fun i => e i.succ).left _).trans fun σ h s => ?_
    simp only [lawWith_sample, each_succ, bind, pure, PMF.map_bind, PMF.pure_map]
    rfl
abbrev Capsules (L : Line) (kem : Kem) := Fin (L.last + 1) → Fin 128 → kem.EK × kem.DK
def ringsOf (k : Capsules L kem) (hk : Seat L → Key) (K : Party × Party → Key) : Rings L kem :=
  (fun s => (k s.1 s.2).1, fun s => ⟨(k s.1 s.2).2, hk s, fun j => if s.1 = 0 then K (min s.2 j, max s.2 j) else hk s, fun _ _ => none, fun _ _ => 0⟩)
/-- The draws of both runs, in one order. -/
def draws (p : Rings L kem → (Party × Party → Key) → Key → Key → Prog Oracles Oracles.Ans Prop) : Prog Oracles Oracles.Ans Prop :=
  sample (each (L.last + 1) fun _ => each 128 fun _ => kem.keygen) >>= fun k => sample (unif (Seat L → Key)) >>= fun hk =>
    sample (unif (Party × Party → Key)) >>= fun K => sample (unif Key) >>= fun ρ => sample (unif Key) >>= p (ringsOf k hk K) K ρ
def leftRest (k : Rings L kem) (K : Party × Party → Key) (κ : Keys) : Prog Oracles Oracles.Ans Prop := let b := Board.first F C (bared k)
  (B (fill 0 κ.table)).serve (fun x a => ((unover _ routing x).via (undrawn (moving F C Λ c win out) (drawing F C) b)).serve
    (Ideal.answer (L.t 0) (L.n 0) (bad C 0) ((moving F C Λ c win out).from b) routing.up K) a) (.choosing κ, b) >>= clean F C Λ c win out
def rightRest (k : Rings L kem) (κ : Keys) : Prog Oracles Oracles.Ans Prop := sample (unif (Fin (L.t 0 - 1) → RQ)) >>= fun a =>
  let s := spread κ.table.ρ κ.table.seed
  (B (IdealKeygen.seeded s (fill 0 κ.table))).serve
    (rightHost F C Λ c win out s κ.table.seed k fun i => ringElement κ.ok + ∑ j, point i ^ (j.val + 1) • a j) ((.choosing, ∅), .dealt κ) >>=
      fun r => closing win (out r.1) r.2.2
attribute [local irreducible] keysAt
theorem tied_draws (f : Keys → (Party × Party → Key) → Prog Oracles Oracles.Ans Prop) :
    ((IdealKeygen.tiedKeys seeds).via routing.up >>= fun κ => sample (unif _) >>= f κ).Same (sample (unif _) >>= fun K =>
      sample (unif Key) >>= fun ρ => sample (unif Key) >>= fun u => (keysAt ρ (spread ρ u)).via routing.up >>= fun κ => f κ K) := by
  refine (Prog.Same.sample_comm _ _ fun K κ => f κ K).symm.trans (.right _ fun K => ?_)
  rw [show IdealKeygen.tiedKeys seeds = sample (unif Key) >>= fun ρ => sample (seeds ρ) >>= keysAt ρ by unfold keysAt; rfl, via_bind,
    LawfulMonad.bind_assoc]
  refine .right _ fun ρ => ?_
  rw [via_bind, LawfulMonad.bind_assoc]
  exact Prog.Same.sample_map (unif Key) (spread ρ) _
theorem left_draws : (readied B (clean F C Λ c win out)).Same
    (draws fun k K ρ u => (keysAt ρ (spread ρ u)).via routing.up >>= leftRest B k K) := by
  refine (play_drawn (F := moving F C Λ c win out) (μ := drawing F C) (L.t 0) (L.n 0) (bad C 0) routing.up seeds (Ideal.Adversary.unover B)
    (clean F C Λ c win out)).trans ((Prog.Same.sample_map (keys L kem) (Board.first F C) _).trans ?_)
  refine (Prog.Same.sample_bind _ _ _).trans (.right _ fun k => (Prog.Same.sample_bind _ _ _).trans (.right _ fun hk =>
    (Prog.Same.sample_pure _ _).trans ?_))
  refine .trans (.of_eq ?_) (tied_draws fun κ K => leftRest B (ringsOf k hk K) K κ)
  exact (LawfulMonad.bind_assoc ..).trans (bind_congr fun κ => (LawfulMonad.bind_assoc ..).trans (bind_congr fun K =>
    congrArg (· >>= clean F C Λ c win out) ((serve_via ..).trans ((serve_via ..).trans
      (congrArg (Prog.serve · _ _) (funext₂ fun _ _ => (serve_via ..).symm))))))
theorem right_draws : (closed (rings L kem) >>= fun k => (dealing L).via (fun z => call (Sum.inl z)) >>= fun y =>
    (staged B (view _ (issued C k) y.1.table y.2)).serve (AfterKeygen.answer _ C c.ideal.test k y.2) (.dealt y.1) >>= fun r =>
      closing win r.1 r.2).Same (draws fun k _ ρ u => (keysAt ρ u).via routing.up >>= rightRest B k) := by
  simp only [closed, rings, via_bind, via_sample, via_pure, via_each, LawfulMonad.bind_assoc, pure_bind]
  refine (each_draws fun _ => each_draws fun _ => .refl _).bind fun k => .right _ fun hk => .right _ fun K => .of_eq ?_
  rw [dealing, show keyGen = sample (unif Key) >>= fun ρ => sample (unif Key) >>= keysAt ρ by unfold keysAt; rfl]
  simp only [via_bind, via_sample, via_pure, LawfulMonad.bind_assoc, pure_bind]
  refine bind_congr fun ρ => bind_congr fun u => bind_congr fun κ => bind_congr fun a => ?_
  have shown (k : Rings L kem) (t x) : ((view (rehashed F) (issued C k) t x).1.2, fun m => ((view (rehashed F) (issued C k) t x).2 m).map
      fun z => bare z.2.1) = issued C (bared k) := by
    refine Prod.ext rfl (funext fun m => ?_)
    simp only [view, issued]
    split_ifs <;> rfl
  simp only [staged]
  erw [shown, serve_map, serve_serve_pair, Functor.map_map, bind_map_left]
  rfl
theorem rest_below (blind : Blind E) (fit : c.Fits (L.t 0) (L.n 0) (bad C 0)) (blank : Blank win) {k K} (pair : Paired k K) {s κ}
    (e : Seeded s κ) : ((leftRest B k K (liftKeys s κ)).via (sound.τ s κ.table.seed)).Below (rightRest B k κ) := by
  have form : (leftRest B k K (liftKeys s κ)).via (sound.τ s κ.table.seed) = (B (IdealKeygen.seeded s (fill 0 κ.table))).serve
      (leftHost F C Λ c win out s κ.table.seed K (.first F C (bared k))) (.choosing (liftKeys s κ), .first F C (bared k)) >>=
        fun r => (clean F C Λ c win out r).via (sound.τ s κ.table.seed) := (via_bind ..).trans (congrArg (· >>= _) (via_serve ..))
  rw [form, rightRest, show spread κ.table.ρ κ.table.seed = s from e]
  refine below_of (Prog.Same.sample_const (unif (Fin (L.t 0 - 1) → RQ)) _).symm (.refl _) (Prog.Below.right _ fun a => ?_)
  exact (along blind fit pair _).serve _ (.choosing κ e) (φ := fun r => (clean F C Λ c win out r).via (sound.τ s κ.table.seed))
    (φ' := fun r => closing win (out r.1) r.2.2) fun v a b r => last_below blank v r
theorem clean_le (blind : Blind E) (fit : c.Fits (L.t 0) (L.n 0) (bad C 0)) (blank : Blank win) :
    (Env.random Oracles.dist).Pr (readied B (clean F C Λ c win out)) ≤ (Generated.course (rehashed F) C c.ideal.test).success win (staged B) := by
  rw [success_eq, (left_draws B).pr]
  refine le_trans ?_ ((right_draws B).pr _).ge
  refine pr_draw_le _ _ fun k => pr_draw_le _ _ fun hk => pr_draw_le _ _ fun K => pr_draw_le _ _ fun ρ => pr_draw_le _ _ fun u => ?_
  rw [← sound.turned (spread ρ u) u, via_bind, via_via, funext (sound.up _ u), ← via_via, keys_turn, via_map, bind_map_left]
  refine Prog.Below.pr (below_leaves (leaves_via (keys_seeds ρ u) _) ?_) _
  rintro κ ⟨rfl, rfl⟩
  exact rest_below B blind fit blank (fun _ _ => rfl) rfl
theorem counted {qH M} (b : Ideal.Counted B qH M) (y) :
    Law.Calls (AfterKeygen.isOracle _) (staged B y) qH ∧ Law.Calls (!AfterKeygen.isOracle _ ·) (staged B y) M := by
  refine ⟨Law.calls_map.2 (one_mul qH ▸ OnRequest.calls_serve (k := 1) ?_ (b _).1 _),
    Law.calls_map.2 (one_mul M ▸ OnRequest.calls_serve (k := 1) ?_ (b _).2 _)⟩
  all_goals
    rintro ((⟨m, run, x⟩ | z | _) | z | ch | d | i) ⟨k, l⟩
    · by_cases go : Runs l m
      · exact Law.calls_map.2 ((if_pos go).symm ▸ ⟨le_rfl, fun _ => trivial⟩)
      · exact Law.calls_map.2 ((if_neg go).symm ▸ trivial)
    · exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
    · cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · cases k <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
    · cases k <;> trivial
theorem steps (blind : Blind E) (fit : c.Fits (L.t 0) (L.n 0) (bad C 0)) (blank : Blank win) : Steps F C c win out := fun _ B =>
  ⟨(split_le B).trans (add_le_add (clash_le B) (clean_le B blind fit blank)), fun _ _ => counted B⟩
theorem staged_step : Staged := fun _ _ _ _ _ _ blind fit => ⟨steps blind fit blank_plain, fun _ => steps blind fit blank_points⟩

/-! ## The bounds -/
theorem secure_of (carries : Keygen.Links.Joins.Own.Carries) (step : Steps F C c win out) {b}
    (le : ∀ Λ (B : Ideal.Adversary (later F C Λ c win out)) qH M, (∀ y, Law.Calls (AfterKeygen.isOracle _) (staged B y) qH ∧
      Law.Calls (!AfterKeygen.isOracle _ ·) (staged B y) M) → (Generated.course (rehashed F) C c.ideal.test).success win (staged B) ≤
        b (staged B) qH M) : Secure F C c win out b := fun R J loads =>
  carries _ _ _ R J loads α _ _ fun B qH M w => (step _ B).1.trans (add_le_add_right (le _ B qH M ((step _ B).2 qH M w)) _)
attribute [local irreducible] collision Layer.run advantage Game.chance rungs prfs in
theorem unforgeable_of (carries : Keygen.Links.Joins.Own.Carries) : Unforgeable :=
  fun c E L kem F C blind fit x hx y hy z hz ε pos correct fits => by
  have step := staged_step c E L kem F C blind fit
  obtain ⟨same, one, many⟩ := hashes E L kem F C
  have sum {a a' b : ℝ} (h : a ≤ a') (q : ℕ → Prog (PrfAsk L kem.CT) PrfAsk.Ans Bool) :
      a + b + ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs (rehashed F)) (q level) ≤
        a' + b + ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) (q level) := by rw [same]; linarith
  refine ⟨secure_of carries step.1 fun _ B qH M w => ?_, fun n => secure_of carries (step.2 n) fun _ B qH M w => ?_⟩
  · have top : AfterKeygen.Solver.UnforgeableWith x y := hy.elim (fun h => ((ideal_keygen_from_standard x hx).1 y h).1)
      fun ⟨_, _, _, a, b, e⟩ => e ▸ (ideal_keygen_from_standard x hx).2 _ _ _ a b
    refine (same_real _ _).le.trans (le_trans ?_ ((top E L kem _ C ε _ qH M fits pos correct w).trans (bound_outer ?_)))
    · cases c
      exacts [answered_after_ideal_keygen .., le_rfl]
    have cca := ideal_keygen_from_cca E L kem (rehashed F) C (staged B)
    obtain rfl | ⟨ρ, rfl⟩ := hz
    · exact sum (one _) _
    · exact (cca.2 ρ _ cca.1).1.trans (sum (one _) _)
  · have top : Strong.Generated.UnforgeableWith x y := hy.elim (fun h => ((by_points_from_standard_after_ideal_keygen x hx).1 y h).1)
      fun ⟨_, _, _, a, b, e⟩ => e ▸ (by_points_from_standard_after_ideal_keygen x hx).2 _ _ _ a b
    refine le_trans ?_ ((top E L kem _ C ε (staged B) qH M n fits pos correct fun y =>
      ⟨(w y).1, (w y).2, leaves_seq (leaves_all _) fun _ _ => List.length_take_le ..⟩).trans (add_le_add_right ?_ _))
    · cases c
      exacts [by_points_readings_after_ideal_keygen.2 .., le_rfl]
    have cca := Strong.Generated.fromCca E L kem (rehashed F) C n (staged B)
    obtain rfl | ⟨ρ, rfl⟩ := hz
    · exact bound_outer (sum (many ..) _)
    · exact (cca.2.1 ρ _ cca.1 ..).1.trans (bound_outer (sum (many ..) _))

/-! ## The calls of the solver that clash names -/
theorem calls_both {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} {o o' : Q → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k n m : ℕ}
    (u : ∀ x s, Law.Calls (fun _ => true) (h x s) ((o x).toNat + k * (o' x).toNat)) {p : Prog Q R β} (a : Law.Calls o p n)
    (b : Law.Calls o' p m) (s : σ) : Law.Calls (fun _ => true) (p.serve h s) (n + k * m) := by
  induction p generalizing n m s with
  | ret _ => trivial
  | draw p f ih => exact fun v hv => ih v (a v hv) (b v hv) s
  | ask x f ih =>
    refine Hop.calls_le (p := h x s) (u x s) (fun y => ih y.1 (a.2 y.1) (b.2 y.1) y.2) ?_
    rw [add_add_add_comm, ← Nat.mul_add, Nat.add_sub_cancel' a.1, Nat.add_sub_cancel' b.1]
theorem clashCalls : ClashCalls := fun c E L kem F C Λ α win out B qH M b => by
  have moves := Later.counts _ _ _ _ _ _ ((movingLight c E L kem F C Λ).1 α win out)
  refine Hop.calls_le (n := 3) ?_ (fun κ K _ => calls_both (k := 8960) ?_ (b _).1 (b _).2 _) (add_comm ..).le
  · rw [via_self]
    exact fun _ _ _ _ => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
  rintro (x | z | ch | d | i) ⟨σ, g⟩
  · refine Law.calls_map.2 (Law.calls_mono (moves x g) ?_)
    simp only [Ideal.isOracle, Ideal.isMessage]
    cases (later F C Λ c win out).isOracle x <;> simp
  · exact ⟨le_rfl, fun _ => trivial⟩
  · cases σ
    exacts [fun _ _ => trivial, trivial, trivial]
  · cases σ <;> trivial
  · cases σ <;> trivial
end Graupel.Reshare.Joins
