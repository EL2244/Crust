import Seed.Proof.EpochKept
import Seed.Statement.Epoch
import Seed.Proof.SessionTrue
import Seed.Witness.PhaseBatch
import Seed.Witness.SessionPlays
/-! # Runs of the session and of the phase inside an epoch -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Epoch.Frame
open Seed.Witness (Runs)
open Classical Finset Common Seed.Keys Seed.Phase
open scoped ENNReal
variable {S U V P Pr K G Col Y R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Kinds} {k k' f : ℕ}
  {p : Setup Zp S U V P} {w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C} [Fintype Pr] [Fintype R]
  [Fintype Col'] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype K'] [Fintype G'] [Nonempty G'] [Fintype I] [Fintype C] [Fintype Lb]
  {N B B' : ℕ} {ε η η' : ℝ}
variable {α : Type}

/-- The program draws nothing and makes only calls that o marks. -/
def Only {Q α : Type} {Rp : Q → Type} (o : Q → Prop) : Prog Q Rp α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask x k => o x ∧ ∀ r, Only o (k r)
theorem Runs.of_ask {Q α St : Type} {Rp : Q → Type} {h : (x : Q) → St → Rp x × St} {x : Q} {k : Rp x → Prog Q Rp α}
    {s : St} {r : α × St} (hr : Runs h (.ask x k) s r) : Runs h (k (h x s).1) (h x s).2 r := by
  unfold Runs at *
  rwa [lawWith, PMF.pure_bind] at hr
theorem Runs.of_ret {Q α St : Type} {Rp : Q → Type} {h : (x : Q) → St → Rp x × St} {a : α} {s : St} {r : α × St}
    (hr : Runs h (.ret a) s r) : r = (a, s) := by
  have := congrArg (fun q : PMF (α × St) => r ∈ q.support) hr
  simpa [lawWith] using this

/-- A program for the session, or for the phase, as a part of an adversary of the epoch. -/
def viaSeed : w.seed.Adversary Y α → (α → w.Adversary Y Lb) → w.Adversary Y Lb
  | .ret a, c => c a
  | .draw q k, c => .draw q fun b => viaSeed (k b) c
  | .ask x k, c => .ask (.seed x) fun r => r.elim (.ret false) fun r => viaSeed (k r) c
def viaKeys : Prog w.keys.Call Core.Call.Reply α → (α → w.Adversary Y Lb) → w.Adversary Y Lb
  | .ret a, c => c a
  | .draw q k, c => .draw q fun b => viaKeys (k b) c
  | .ask x k, c => .ask (.keys x) fun r => r.elim (.ret false) fun r => viaKeys (k r) c

variable {d : w.Draws Y Lb} {s : Bool}
/-- The host H answers as the game does, while no challenge is held. -/
def Like (s : Bool) (d : w.Draws Y Lb) (H : (x : w.Call Lb) → w.State Lb → x.Reply Y × w.State Lb) : Prop :=
  ∀ x σ, σ.held = none → H x σ = host true s d x σ
variable {H : (x : w.Call Lb) → w.State Lb → x.Reply Y × w.State Lb}
theorem not_barred {σ : w.State Lb} {x : w.seed.Call} (h1 : ∀ r v, x ≠ .testTail r v) (h2 : ∀ π, x ≠ .erase π true) :
    ¬ Barred σ x := by
  rintro (a | ⟨π, a, -⟩)
  · cases x <;> first | exact h1 _ _ rfl | cases a
  · exact h2 π a
open Session.Frame in
theorem viaSeed_runs (hH : Like s d H) {q : w.seed.Adversary Y α} (hq : Only (fun x => ∃ π y, x = .round π y) q) {xs a
    τ}
    (h : Runs ((Witness.Session.same Y w.seed).host Safe s d.1) q (after Safe d.1 xs) (a, τ)) :
    (∃ ys, τ = after Safe d.1 ys) ∧ ∀ (σ : w.State Lb) c r, σ.held = none → σ.seed = after Safe d.1 xs →
      Runs H (c a) { σ with seed := τ } r → Runs H (viaSeed q c) σ r := by
  induction q generalizing xs with
  | ret b =>
    cases Runs.of_ret h
    exact ⟨⟨xs, rfl⟩, fun σ c r _ e h => by rwa [← e] at h⟩
  | draw => exact hq.elim
  | ask x k ih =>
    obtain ⟨⟨π, y, rfl⟩, hk⟩ := hq
    have e : (Witness.Session.same Y w.seed).host Safe s d.1 (.round π y) (after Safe d.1 xs) =
        ((out d.1 (after Safe d.1 xs) π y).map (·.2), after Safe d.1 (.round π y :: xs)) := by
      refine Prod.ext rfl ?_
      have e0 : (Witness.Session.same Y w.seed).out d.1 (after Safe d.1 xs) π y = out d.1 (after Safe d.1 xs) π y := rfl
      change _ = step d.1 (after Safe d.1 xs) Safe (.round π y)
      simp only [Witness.Session.Variant.host, step, e0]
      cases out d.1 (after Safe d.1 xs) π y <;> rfl
    have h := Runs.of_ask h
    rw [e] at h
    obtain ⟨p1, p2⟩ := ih _ (hk _) h
    refine ⟨p1, fun σ c r e0 e' h' => Witness.Runs.ask ?_⟩
    rw [hH _ _ e0]
    obtain ⟨s0, nm, ks, hd⟩ := σ
    subst e'
    simp only [host, onSeed]
    rw [if_neg (not_barred nofun nofun)]
    exact p2 ⟨_, nm, ks, hd⟩ c r e0 rfl h'
theorem viaKeys_runs {r u θ} {q : Prog w.keys.Call Core.Call.Reply α} (hq : Only (fun x => ∃ j y, x = .round j y) q)
    {τ a τ'} (h : Runs (fun x τ => (Game.reply (w := w.game θ) d.2.1 τ true x, Game.step (w := w.game θ) d.2.1 τ true
        x))
      q τ (a, τ')) : (τ.secret ≠ none → τ'.secret = τ.secret) ∧ (τ'.secret ≠ some none → ∀ (σ : w.State Lb) c o,
      σ.named = some (r, u, θ) → σ.keys = τ → Runs (host true s d) (c a) { σ with keys := τ' } o →
        Runs (host true s d) (viaKeys q c) σ o) := by
  induction q generalizing τ with
  | ret b =>
    cases Runs.of_ret h
    exact ⟨fun _ => rfl, fun _ σ c o _ e h => by rwa [← e] at h⟩
  | draw => exact hq.elim
  | ask x k ih =>
    obtain ⟨⟨j, y, rfl⟩, hk⟩ := hq
    obtain ⟨p1, p2⟩ := ih _ (hk _) (Runs.of_ask h)
    have p0 : τ.secret ≠ none → τ'.secret = τ.secret := fun e => by
      have := Game.secret_step (w := w.game θ) (z := d.2.1) true (.round j y) e
      exact (p1 (this ▸ e)).trans this
    refine ⟨p0, fun e σ c o e1 e2 h' => Witness.Runs.ask ?_⟩
    have tk : Taken r σ θ (.round j y) := fun b => e ((p0 (by rw [← e2, b]; nofun)).trans (e2 ▸ b))
    obtain ⟨s0, nm, ks, hd⟩ := σ
    subst e1 e2
    simp only [host, if_pos tk]
    exact p2 e ⟨s0, _, _, hd⟩ c o rfl rfl h'

section Only
open Witness.Session
variable {o : w.seed.Call → Prop} (ho : ∀ π y, o (.round π y)) {proc : Zp → Pr}
include ho
theorem only_stage {k : Held w.seed → w.seed.Adversary Y α} (hk : ∀ a, Only o (k a)) (L T a) :
    Only o (stage proc L T k a) := by
  unfold stage
  generalize (fun j => deliver a (T j) j) = x
  induction L.toList generalizing a with
  | nil => exact hk a
  | cons j L ih => exact ⟨ho _ _, fun _ => ih _⟩
theorem only_session {k : Held w.seed → w.seed.Adversary Y α} (hk : ∀ a, Only o (k a)) (M s) :
    Only o (session proc M s k) := by
  have c : ∀ a, Only o (closing proc M k a) :=
    only_stage ho (only_stage ho (only_stage ho (only_stage ho hk _ _) _ _) _ _) _ _
  refine only_stage ho (only_stage ho (only_stage ho (only_stage ho (fun a => ?_) _ _) _ _) _ _) _ _ _
  split_ifs
  · exact c a
  · exact only_stage ho c _ _ a
end Only
theorem only_chain {θ : Left R} (n) {c : (w.game θ).Board → (w.game θ).Adversary α}
    (hc : ∀ P, Only (fun x => ∃ j y, x = .round j y) (c P)) (ss P) :
    Only (fun x => ∃ j y, x = .round j y) (Game.chain (w := w.game θ) n ss P c) := by
  induction ss generalizing P with
  | nil => exact hc P
  | cons s ss ih =>
    unfold Game.chain Game.relay
    generalize (fun _ => none : (w.game θ).Board) = P0
    induction ((w.game θ).act n).toList generalizing P0 with
    | nil => exact ih _
    | cons j L ih' => exact ⟨⟨_, _, rfl⟩, fun _ => ih' _⟩

/-- Calls of the phase that the epoch takes while the phase has not stopped. -/
def Plain (x : w.keys.Call) : Prop := x ≠ .secret ∧ ∀ j, x ≠ .corrupt j
theorem only_chain' {θ : Left R} (n) {o : w.keys.Call → Prop} (ho : ∀ j y, o (.round j y))
    {c : (w.game θ).Board → (w.game θ).Adversary α} (hc : ∀ P, Only o (c P)) (ss P) :
    Only o (Game.chain (w := w.game θ) n ss P c) := by
  induction ss generalizing P with
  | nil => exact hc P
  | cons s ss ih =>
    unfold Game.chain Game.relay
    generalize (fun _ => none : (w.game θ).Board) = P0
    induction ((w.game θ).act n).toList generalizing P0 with
    | nil => exact ih _
    | cons j L ih' => exact ⟨ho _ _, fun _ => ih' _⟩
theorem viaKeys_runs' (hH : Like s d H) {r u θ} {q : Prog w.keys.Call Core.Call.Reply α} (hq : Only Plain q)
    {τ a τ'} (h : Runs (fun x τ => (Game.reply (w := w.game θ) d.2.1 τ true x, Game.step (w := w.game θ) d.2.1 τ true
        x))
      q τ (a, τ')) : (τ.secret ≠ none → τ'.secret = τ.secret) ∧ (τ'.secret ≠ some none → ∀ (σ : w.State Lb) c o,
      σ.held = none → σ.named = some (r, u, θ) → σ.keys = τ → Runs H (c a) { σ with keys := τ' } o →
        Runs H (viaKeys q c) σ o) := by
  induction q generalizing τ with
  | ret b =>
    cases Runs.of_ret h
    exact ⟨fun _ => rfl, fun _ σ c o _ _ e h => by rwa [← e] at h⟩
  | draw => exact hq.elim
  | ask x k ih =>
    obtain ⟨⟨h1, h2⟩, hk⟩ := hq
    obtain ⟨p1, p2⟩ := ih _ (hk _) (Runs.of_ask h)
    have p0 : τ.secret ≠ none → τ'.secret = τ.secret := fun e => by
      have := Game.secret_step (w := w.game θ) (z := d.2.1) true x e
      exact (p1 (this ▸ e)).trans this
    refine ⟨p0, fun e σ c o e0 e1 e2 h' => Witness.Runs.ask ?_⟩
    rw [hH _ _ e0]
    have ns : σ.keys.secret ≠ some none := fun b => e ((p0 (by rw [← e2, b]; nofun)).trans (e2 ▸ b))
    have tk : Taken r σ θ x := by
      cases x
      case secret => exact absurd rfl h1
      case corrupt j => exact absurd rfl (h2 j)
      case erase j => trivial
      all_goals exact ns
    obtain ⟨s0, nm, ks, hd⟩ := σ
    subst e1 e2
    simp only [host, if_pos tk]
    exact p2 e ⟨s0, _, _, hd⟩ c o e0 rfl rfl h'

theorem chain_eq (θ θ' : Left R) (n) (c : (w.game θ).Board → (w.game θ).Adversary α) (ss P) :
    Game.chain (w := w.game θ') n ss P c = Game.chain (w := w.game θ) n ss P c := by
  have st : ∀ (x : Zp → Inbox Zp w.keys.τ) L P (c : (w.game θ).Board → (w.game θ).Adversary α),
      Game.stage (w := w.game θ') x L P c = Game.stage (w := w.game θ) x L P c := fun x L P c => by
    induction L generalizing P with
    | nil => rfl
    | cons j L ih => exact congrArg (Prog.ask _) (funext fun _ => ih _)
  induction ss generalizing P with
  | nil => rfl
  | cons s ss ih => exact (st _ _ _ _).trans (congrArg (Game.stage (w := w.game θ) _ _ _) (funext ih))

theorem low_trueTails (t : w.seed.State) (r : w.seed.τ.Run) (h : p.f r.1 = f) : Low f (trueTails t r) := by
  unfold trueTails
  cases t.record r with
  | none => exact low_const 0
  | some D =>
    refine low_pi fun q => ?_
    simp only [Option.map_some, Option.getD_some, tails, Setup.tail205]
    split_ifs with c
    · let φ : p.Row →ₗ[Zp] Zp := (LinearMap.proj (⟨q.2, c⟩ : Fin (p.t (w.row q.1)))) ∘ₗ LinearMap.snd Zp _ _ ∘ₗ
        LinearMap.fst Zp _ _ ∘ₗ LinearMap.proj (w.row q.1) ∘ₗ LinearMap.fst Zp _ _
      have : ∀ i, Uq.Poly (f + 1) (Session.Frame.truth t r D i) := fun i => by
        unfold Session.Frame.truth
        cases D.1 i with
        | none => exact low_const 0
        | some e => exact ⟨Session.Frame.family t r i e, fun x =>
            congrArg (fun n => Session.at' n (Session.Frame.family t r i e) x) h⟩
      have := Uq.Poly.sum (w.seed.base.low (p.T r.1) (Session.dom (p := p) r.1 D.1))
        fun i _ => ((this i).map φ).smul 
          (∏ l ∈ (w.seed.base.low (p.T r.1) (Session.dom (p := p) r.1 D.1)).erase i, (0 - l) / (i - l))
      obtain ⟨b, hb⟩ := this
      exact ⟨b, fun x => (hb x).symm ▸ by
        simp [Session.Frame.column, through, φ, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
        congr!⟩
    · exact low_const 0
open Session.Frame in
theorem left_tails (hw : w.seed.Ok N B ε η) {z : w.seed.Draws Y} {ys r} (hf : Fit (after Safe z ys))
    (hc : #(w.seed.exposedIn (after Safe z ys).book.exposed r) ≤ p.f r.1) :
    (left z (after Safe z ys) r).2.1 = trueTails (after Safe z ys) r := by
  funext j
  change ((kept z (after Safe z ys) r j).map w.tails).getD _ = _
  cases e : kept z (after Safe z ys) r j with
  | none => rfl
  | some y =>
    obtain ⟨π, h1, h2, h3, e⟩ := kept_some e
    have er : (w.seed.attempt π, ((after Safe z ys).mem π).joins) = r := Prod.ext h1 h3
    by_contra c
    refine not_falseCarry hw hf ⟨π, y, e, by rw [er, h1]; exact hc, fun ⟨D, a, b⟩ => c ?_⟩
    rw [er] at a b
    rw [h2] at b
    rw [trueTails, Option.mem_def.1 a, funext b]
    rfl
end Seed.Epoch.Frame
