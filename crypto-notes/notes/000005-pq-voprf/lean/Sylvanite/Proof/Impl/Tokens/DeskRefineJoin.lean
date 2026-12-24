import Sylvanite.Proof.Impl.Tokens.DeskRefineBase
import Sylvanite.Proof.Math.Oracle.Sim
/-! The steps make up the refinement. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

theorem Knit.after {N N' x y} (K : Knit Z N x y) (n : N ≤ N') : Knit Z N' x y :=
  { K with client := fun i c d e => let ⟨p, q, r, s⟩ := K.client i c d e; ⟨p, q, r.more (.refl _) n, s⟩ }

theorem stageOf_idle {p} : stageOf p = .idle ↔ p = .idle := by cases p <;> simp [stageOf]
theorem stageOf_list {p} : stageOf p = .list ↔ p = .list := by cases p <;> simp [stageOf]

/-- The object is given up. -/
theorem Knit.quit {N x y} (K : Knit Z N x y) {h j cl} (hj : y.1.1.jobs h = some j) (hc : x.1.clerks h = some cl) (b : j.phase ≠ .idle) :
    Knit Z N (x.1.set h { cl with stage := .idle }, x.2)
      (({ y.1.1 with jobs := Function.update y.1.1.jobs h (some { j with phase := .idle }) }, y.1.2), y.2) := by
  obtain ⟨j', c, lead, p, q, t⟩ := K.tab h cl hc
  cases hj.symm.trans p
  obtain ⟨-, -, r, m⟩ := K.client _ _ _ q
  have u : cl.op ≠ 0#u8 → j.used = false → False := fun o x => b ((t.once o).2 x).1
  refine K.move (j' := { j with phase := .idle }) (fun j => j.fresh) le_rfl hc rfl q { K.glob with } (.refl _) rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl⟩ rfl rfl
    (by simp) (fun _ _ => rfl) (fun _ _ => rfl) r ⟨m, rfl⟩
    ⟨t.same, rfl, t.shelf, ⟨fun _ x => (x rfl).elim, t.holds.2⟩, t.visit, fun o => ⟨(t.once o).1, fun x => (u o x).elim⟩,
      fun x => (x rfl).elim⟩ (fun _ _ => rfl) (fun _ _ _ _ _ => .refl) fun x => absurd (show Phase.unbar.ctorIdx ≤ Phase.idle.ctorIdx from x.1) (by decide)

theorem right_skip {s : Ideal Λ} {σ c' h r j c} (hj : s.jobs h = some j) (hc : s.clients j.owner = some c)
    (g : j.phase = .idle ∨ 300 < r.jitter ∨ j.phase = .list ∧ ¬ Z.F.Admits s.now r) :
    Z.right (.go h r) ((s, σ), c') = pure (none, (s, σ), c') := by
  simp only [Ctx.right, stack, ideal, hj, hc, Option.bind_some, Option.map_some, if_pos g]; rfl

theorem right_late {s : Ideal Λ} {σ c' h r j c} (hj : s.jobs h = some j) (hc : s.clients j.owner = some c)
    (g : ¬ (j.phase = .idle ∨ 300 < r.jitter ∨ j.phase = .list ∧ ¬ Z.F.Admits s.now r))
    (l : j.began + (if j.op = 1#u8 then 3600 else 300) < s.now.1 + r.jitter) : Z.right (.go h r) ((s, σ), c') =
      pure (some (.fail .store), ({ s with jobs := Function.update s.jobs h (some { j with phase := .idle }) }, σ), c') := by
  simp only [Ctx.right, stack, ideal, hj, hc, Option.bind_some, Option.map_some, if_neg g, if_pos l]; rfl

theorem tied_go (goes : ∀ p, p ≠ .idle → Goes p) {N x y} (hN : N < 2 ^ 63) (K : Knit Z N x y) (h r) : Tied Z (.go h r) N x y := by
  obtain ⟨w, z⟩ := x
  obtain ⟨⟨s, σ⟩, c'⟩ := y
  rcases e : w.clerks h with _ | cl
  · have := (K.free h e).1
    simp only [Tied, Ctx.left, Ctx.right, stack, hall, ideal, e, show s.jobs h = none from this, Option.bind_none]
    exact .pure ⟨rfl, K.after (Nat.le_add_right ..)⟩
  obtain ⟨j, c, lead, hj, q, t⟩ := K.tab h cl e
  obtain ⟨-, st, -, m⟩ := K.client _ _ _ q
  have o := t.same.1
  rw [← o] at m
  generalize Shelf.mem _ _ _ _ _ _ = μ at m
  have nw : s.now = w.now := K.glob.now.1
  dsimp only at hj m q
  by_cases g : j.phase = .idle ∨ 300 < r.jitter ∨ j.phase = .list ∧ ¬ Z.F.Admits w.now r
  · have g' : cl.stage = .idle ∨ 300 < r.jitter ∨ cl.stage = .list ∧ ¬ Z.F.Admits w.now r := by
      simpa only [t.stage, stageOf_idle, stageOf_list] using g
    unfold Tied
    rw [right_skip hj m (nw ▸ g)]
    simp only [Ctx.left, stack, hall, e, q, Option.bind_some, Option.map_some, if_pos g']
    exact .pure ⟨rfl, K.after (Nat.le_add_right ..)⟩
  have g' : ¬ (cl.stage = .idle ∨ 300 < r.jitter ∨ cl.stage = .list ∧ ¬ Z.F.Admits w.now r) := by
    simpa only [t.stage, stageOf_idle, stageOf_list] using g
  have b : j.phase ≠ .idle := fun x => g (.inl x)
  by_cases tm : w.now.1 + r.jitter ≤ j.began + life j.op
  · exact goes _ b Z N _ _ h r j _ hN K hj m rfl (by omega) (fun x => by_contra fun y => g (.inr (.inr ⟨x, y⟩))) tm
  have B := t.busy b
  have lt : w.now.1 < 2 ^ 62 := K.glob.now.2.2.1
  have late : cl.last < (reading w.now.1 lead r.jitter).val := by
    rw [reading_val (by have := lead.2; omega), B.last, B.began.1]
    split
    · have : j.op = 1#u8 := by have := B.op; rw [‹j.phase = _›] at this; exact (Option.some.inj this).symm
      simp only [life, this, if_true] at tm; omega
    · omega
  unfold Tied
  rw [left_go e q g', right_late hj m (nw ▸ g) (nw ▸ not_le.1 tm)]
  simp only [answer, if_pos late]
  exact .pure ⟨rfl, (K.quit hj e b).after (Nat.le_add_right ..)⟩

theorem tied (goes : ∀ p, p ≠ .idle → Goes p) (starts : ∀ op ∈ [0#u8, 1#u8, 3#u8], Starting op) (rest : Others) {N x y}
    (hN : N < 2 ^ 63) (K : Knit Z N x y) (q) : Tied Z q N x y := by
  obtain ⟨a, b, c, d⟩ := rest Z N x y K
  cases q
  case start h field jit =>
    rcases e : x.1.clerks h with _ | cl
    · obtain ⟨w, z⟩ := x
      obtain ⟨⟨s, σ⟩, c'⟩ := y
      have := (K.free h e).1
      simp only [Tied, Ctx.left, Ctx.right, stack, hall, ideal, show w.clerks h = none from e, show s.jobs h = none from this, Option.bind_none]
      exact .pure ⟨rfl, K.after (Nat.le_add_right ..)⟩
    · obtain ⟨j, _, _, hj, -, t⟩ := K.tab h cl e
      exact starts _ t.same.2.2.2.1 Z N x y h field jit j hN K hj t.same.2.1
  case go => exact tied_go goes hN K _ _
  exacts [a _ _ _, b _ _ _ _, c _, d _]

theorem Knit.init : Knit Z 0 ({ now := (0, Λ.init) }, (fun _ => {}, {}), {}) (({ now := (0, Λ.init) }, {}, fun _ => {}), {}) := by
  refine ⟨⟨⟨rfl, rfl, Nat.two_pow_pos _, .init⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ => by simp, ⟨rfl, rfl, fun _ => rfl⟩, fun _ _ x => ?_,
    fun _ _ => rfl, fun _ x => ?_⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ x => ?_, fun _ _ => ⟨rfl, rfl, fun _ _ _ => rfl⟩,
    fun _ _ x => ?_, fun _ _ _ _ x => ?_⟩ <;> cases x

section
variable {M : Model Q R} {Dev : Type}

theorem send_cl (n i) : send (M := M) n i = classical M (send n i) := by
  unfold send; erw [classical_map, classical_call]
theorem whole_cl (n) : whole (M := M) n = classical M (whole n) := (classical_call _).symm

theorem drive_cl (n i b now f a) : drive (M := M) n i b now f a = classical M (drive n i b now f a) := by
  induction f generalizing a with
  | zero => rfl
  | succ f ih =>
    cases a with
    | none => rfl
    | some a =>
      simp only [drive]; split
      · rw [classical_bind, ← send_cl]; exact congrArg _ (funext ih)
      · rfl

theorem give_cl (P) (w : Hall Λ) (h c ev f b now) : give (M := M) P w h c ev f b now = classical M (give P w h c ev f b now) := by
  simp only [give, classical_bind, ← whole_cl, ← send_cl, ← drive_cl, classical_pure']

theorem answer_cl (P) (w : Hall Λ) (h c s x now) : answer (M := M) P w h c s x now = classical M (answer P w h c s x now) := by
  simp only [answer]
  split
  · rfl
  split
  all_goals first | exact give_cl .. | rfl | (rw [apply_ite (classical M), ← give_cl]; rfl)

theorem hall_cl (F : Feed Λ) (l D P ok q s) : hall (M := M) F l D P ok q s = classical M (hall F l D P ok q s) := by
  cases q <;> simp only [hall]
  case setup => split; exacts [by rw [classical_map, ← send_cl], rfl]
  case make => rfl
  case start =>
    split
    · simp only [apply_ite (classical M), classical_bind, ← whole_cl, ← send_cl, classical_pure']
    · rfl
  case go => split; exacts [by rw [apply_ite (classical M), ← answer_cl]; rfl, rfl]
  case ask => erw [classical_map, classical_call]
  case look => rw [classical_map, ← whole_cl]

theorem blinds_cl (k c p e b n i rs z σ) : blinds (M := M) (Leak := Leak) (Dev := Dev) k c p e b n i rs z σ =
    classical M (blinds k c p e b n i rs z σ) := by
  induction n generalizing i rs z σ with
  | zero => rfl
  | succ n ih =>
    simp only [blinds]; split
    · rfl
    · rw [classical_bind, classical_call]; congr 1; funext r; split; exacts [rfl, ih ..]

theorem finals_cl (ys js) : finals (M := M) (Leak := Leak) (Dev := Dev) ys js = classical M (finals ys js) := by
  induction ys generalizing js with
  | nil => rfl
  | cons y ys ih =>
    cases js with
    | nil => rfl
    | cons j js => simp only [finals]; rw [classical_bind, classical_call]; congr 1; funext r; split; exacts [ih _, rfl]

theorem refill_cl (k short c cell b u x v z σ p) : refill (M := M) (Leak := Leak) (Dev := Dev) k short c cell b u x v z σ p =
    classical M (refill k short c cell b u x v z σ p) := by
  cases p <;> simp only [refill]
  case fetch =>
    split
    · rfl
    · rw [classical_bind, classical_call]; congr 1; funext r; split
      · rfl
      · rw [classical_bind, classical_hon]; rfl
  case raise => simp only [apply_ite (classical M), classical_map, ← blinds_cl, classical_pure']
  case post => split; exacts [rfl, by rw [classical_map, ← finals_cl]]
  case mark => split <;> rfl
  all_goals rfl

theorem ideal_cl' (F : Feed Λ) (l D P k ok code) (one : Dev) (short q s) :
    ideal F l D P k (simulation l D P k ok code one short M Leak) q s =
      classical M (ideal F l D P k (simulation l D P k ok code one short (rom Q R) Leak) q s) := by
  obtain ⟨s, σ⟩ := s
  cases q <;> try rfl
  simp only [ideal]
  split
  swap; · rfl
  split; · rfl
  generalize (if _ = 1#u8 then 3600 else 300) = z
  split; · rfl
  split
  case h_2 =>
    split
    · dsimp only [simulation]; erw [classical_map, classical_map, ← mint_cl]
    · rfl
  case h_6 => dsimp only [simulation]; erw [classical_map, classical_map, ← refill_cl]
  all_goals rfl
end

theorem refines_of (goes : ∀ p, p ≠ .idle → Goes p) (starts : ∀ op ∈ [0#u8, 1#u8, 3#u8], Starting op) (rest : Others) : Refines := by
  intro Q R _ _ _ M Leak S X good Λ F l D P k ok code short mac w o A m hM hK hc _ hA hm
  have one (sc : Secrets) : withCore X false (l.stores * l.failures * l.windows : ℕ)
      ((Ind.simulator l 300 (fun _ => True) code k X.one short (macOf mac) M Leak).play (coarse F l D P ok A)) =
      idealized F l D P k ok X code short A ∧
      Pr (let Y := Ind.simulator l 300 (fun _ => True) code k X.one short (macOf mac) M Leak
        withCore X false (l.stores * l.failures * l.windows : ℕ)
          ((·.2.2.chosen) <$> wrap Y.ideal (coarse F l D P ok A) (fun _ => abstract.blank, Y.init))) Split = 0 := by
    let Z (H) (x : good H) : Ctx S Λ := ⟨X, H, F, l, D, P, w, o, k, ok, code, short, macOf mac, (l.stores * l.failures * l.windows : ℕ),
      { hK H x with fine := { (hK H x).fine with mac := fun _ _ => (hK H x).fine.mac _ _ }, tag := fun _ _ => (hK H x).tag _ _ }, hc⟩
    have c {β : Type} := close_end hM (β := β) (A := A) (f := stack (Tok.Ind.right k (l.stores * l.failures * l.windows : ℕ) l 300 code (macOf mac) short
        (fun _ => True) X) (hall F l D P ok))
      (g := stack (core X false (l.stores * l.failures * l.windows : ℕ))
        (ideal F l D P k (simulation l D P k ok code X.one short (rom Q R) Leak)))
      (fun H n y z => ∀ x : good H, ∃ N, N + n < 2 ^ 63 ∧ Knit (Z H x) N y z) (fun _ => False) (fun _ _ _ _ x => x.elim)
      (fun H x q n y z p => by
        obtain ⟨N, b, K⟩ := p x
        exact (tied goes starts rest (by omega) K q).mono fun _ _ e => .inr ⟨e.1, fun _ => ⟨_, by omega, e.2⟩⟩) hA
      (s := ({ now := (0, Λ.init) }, (fun _ => {}, {}), {})) (t := (({ now := (0, Λ.init) }, {}, fun _ => {}), {}))
      fun H x => ⟨0, by omega, Knit.init⟩
    rw [pr_eq_zero (by simp)] at c
    constructor
    swap
    · have := close_zero (c (fun o => Split o.2.2.1.2.chosen) (fun _ => False) fun H x _ _ _ _ p =>
        let ⟨_, _, K⟩ := p x; eq_false K.glob.whole)
      have z := congrArg (Pr · id) this
      simp only [run_map', Privacy.Pr_map, id] at z
      rw [pr_eq_zero (E := fun _ => False) (by simp)] at z
      dsimp only
      rw [withCore, serve_map, coarse]
      erw [right_eq, serve_map, serve_wrap_of _ _ (stack _ (hall F l D P ok)) (fun q s => by rw [hall_cl, serve_classical, stack, hon_map])]
      erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map, run_map', Privacy.Pr_map]
      exact z
    replace c := c Prod.fst Prod.fst fun _ _ _ _ _ _ _ => rfl
    rw [idealized, withCore, withCore, Simulator.play, Simulation.play, serve_stack _ _ (simulator_cl (M := M) k l 300 code (macOf mac) short _ X.one),
      serve_stack _ _ (ideal_cl' (M := M) F l D P k ok code X.one short), coarse]
    erw [serve_stack _ _ (hall_cl (M := M) F l D P ok)]
    exact close_zero c
  exact ⟨by simp only [Ind.simulated, keying, (one _).1, PMF.bind_const],
    nonpos_iff_eq_zero.1 (Privacy.Pr_bind_le _ _ _ fun _ _ => (one _).2.le)⟩

end Sylvanite.Tok.Desk
