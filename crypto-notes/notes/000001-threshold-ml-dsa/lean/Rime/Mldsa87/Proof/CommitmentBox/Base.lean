import Common.Hops.Proof.Basic
import Common.Hops.Proof.LawVal
import Common.Tools.Prog
import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.CommitmentBox.Spec
import Rime.Mldsa87.Proof.Lemmas.Part3TokBase
import Shared.Games.Base.MeanRime
open Common.Hop Rime.Lemmas.Binding Rime.Lemmas.GadgetBinding
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
open Rime.Lemmas.Binding (Ex Ex_bind Ex_map Ex_pure Ex_comm Ex_mono Ex_sum Ex_const Ex_mul_left Ex_le_const)
variable {ρ : Row} {n : ℕ} {α β X Y F D : Type}

theorem Ex_true (p : PMF Bool) : Lemmas.Binding.Ex p (fun b => if b then 1 else 0) = p true := by
  simp [Lemmas.Binding.Ex, tsum_fintype]
theorem lazy_cells [Fintype F] (ν : X → PMF Y) {e : F → X} (he : Injective e) (φ : α → ℝ≥0∞) (q : Prog F (fun _ => Y) α)
    (T : X → Option Y) : Lemmas.Binding.Ex (lazy (V := fun _ => Y) ν (q.via fun f => call (e f)) T) φ =
      Lemmas.Binding.Ex (piPMF fun f => ν (e f)) fun g => Lemmas.Binding.Ex (fixed (fun f => (T (e f)).getD (g f)) q) φ := by
  induction q generalizing T with
  | ret a => exact ((Ex_pure a φ).trans (Ex_const _ _).symm).trans (congrArg _ (funext fun _ => (Ex_pure a φ).symm))
  | draw p k ih =>
    refine (Ex_bind ..).trans (((congrArg _ (funext fun b => ih b T)).trans (Ex_comm ..)).trans (congrArg _ (funext fun g => ?_)))
    exact (Ex_bind ..).symm
  | ask f k ih =>
    have e₀ : (Prog.ask f k).via (fun f => (call (e f) : Prog X (fun _ => Y) Y)) =
      .ask (e f) fun r => (k r).via fun f => call (e f) := rfl
    rw [e₀]
    cases h : T (e f) with
    | some v =>
      rw [lazy_ask_some _ h, ih]
      exact congrArg _ (funext fun g => by simp only [fixed, h, Option.getD_some])
    | none =>
      rw [lazy_ask_none _ h, Ex_bind, Lemmas.Tokens.Ex_pi_self _ f]
      refine congrArg _ (funext fun v => (ih v _).trans (congrArg _ (funext fun g => ?_)))
      simp only [fixed, h, Option.getD_none, update_self]
      congr 2; funext f'
      by_cases c : f' = f
      · subst c; simp [h]
      · rw [update_of_ne (he.ne c), update_of_ne c]
theorem via_self {Q : Type} {R : Q → Type} (p : Prog Q R α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem lazy_whole [Fintype F] (ν : F → PMF Y) (φ : α → ℝ≥0∞) (q : Prog F (fun _ => Y) α) :
    Lemmas.Binding.Ex (lazy (V := fun _ => Y) ν q fun _ => none) φ = Lemmas.Binding.Ex (piPMF ν) fun g => Lemmas.Binding.Ex (fixed g q) φ := by
  have := lazy_cells ν (e := id) injective_id φ q fun _ => none
  rwa [show (fun f => (call (id f) : Prog F (fun _ => Y) Y)) = call from rfl, via_self] at this
theorem Ex_curry {A B : Type} [Fintype A] [Fintype B] (ν : A × B → PMF Y) (φ : (A × B → Y) → ℝ≥0∞) :
    Lemmas.Binding.Ex (piPMF ν) φ = Lemmas.Binding.Ex (piPMF fun a => piPMF fun b => ν (a, b)) fun g => φ (uncurry g) := by
  refine ((Equiv.curry A B Y).symm.tsum_eq fun g => piPMF ν g * φ g).symm.trans (tsum_congr fun g => ?_)
  simp only [piPMF_apply, Fintype.prod_prod_type]; rfl
theorem pi_ne_zero {A : Type} [Fintype A] {μ : A → PMF Y} {g : A → Y} (h : piPMF μ g ≠ 0) (a : A) : μ a (g a) ≠ 0 :=
  fun z => h (by rw [piPMF_apply]; exact prod_eq_zero (mem_univ a) z)
theorem Ex_congr_on (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a, p a ≠ 0 → f a = g a) : Lemmas.Binding.Ex p f = Lemmas.Binding.Ex p g :=
  le_antisymm (Ex_mono_support p fun a k => (h a k).le) (Ex_mono_support p fun a k => (h a k).ge)

abbrev Asked (n : ℕ) := Fin n → Option Dig
abbrev Entry (ρ : Row) := Lemmas.OneRound.Tok.Entry (Mldsa87.Mixes ρ) Dig (Cores ρ) (Cores ρ)
def step (ts : Fin n → Tape ρ) : (x : Call ρ n) → Asked n → x.Reply × Asked n
  | .show θ, s => (((ts θ).1, (ts θ).2.1), s)
  | .ct θ mu, s => (((ts θ).2.2 mu).1.2, s)
  | .digits θ mu k, s => (((ts θ).2.2 mu).1.1 k, s)
  | .ask θ mu, s => let e := (ts θ).2.2 mu
    if s θ = none ∧ Passes e.1.1 e.1.2 then (some e.2, update s θ (some mu)) else (none, s)
theorem step_pass {ts : Fin n → Tape ρ} {θ mu} {s : Asked n} (h : s θ = none ∧ Passes ((ts θ).2.2 mu).1.1 ((ts θ).2.2 mu).1.2) :
    step ts (.ask θ mu) s = (some ((ts θ).2.2 mu).2, update s θ (some mu)) := if_pos h
theorem step_fail {ts : Fin n → Tape ρ} {θ mu} {s : Asked n} (h : ¬ (s θ = none ∧ Passes ((ts θ).2.2 mu).1.1 ((ts θ).2.2 mu).1.2)) :
    step ts (.ask θ mu) s = (none, s) := if_neg h
def worth (ts : Fin n → Tape ρ) (φ : Asked n → ℝ≥0∞) : Prog (Call ρ n) Call.Reply Bool → Asked n → ℝ≥0∞
  | .ret b, s => if b then φ s else 0
  | .draw p k, s => Lemmas.Binding.Ex p fun c => worth ts φ (k c) s
  | .ask x k, s => worth ts φ (k (step ts x s).1) (step ts x s).2
theorem worth_le (ts : Fin n → Tape ρ) {φ : Asked n → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ s, φ s ≤ c) (p s) : worth ts φ p s ≤ c := by
  induction p generalizing s with
  | ret b => cases b; exacts [zero_le, h s]
  | draw p k ih => exact Ex_le_const _ fun c => ih c s
  | ask x k ih => exact ih ..
theorem worth_mul (ts : Fin n → Tape ρ) (c : ℝ≥0∞) (φ : Asked n → ℝ≥0∞) (p s) :
    worth ts (fun a => c * φ a) p s = c * worth ts φ p s := by
  induction p generalizing s with
  | ret b => cases b; exacts [(mul_zero c).symm, rfl]
  | draw p k ih => exact (congrArg _ (funext fun b => ih b s)).trans (Ex_mul_left ..)
  | ask x k ih => exact ih ..
theorem worth_sum (ts : Fin n → Tape ρ) (φ : Asked n → ℝ≥0∞) (p s) :
    ∑ a, worth ts (fun t => if t = a then 1 else 0) p s * φ a = worth ts φ p s := by
  induction p generalizing s with
  | ret b => cases b <;> simp [worth]
  | draw p k ih =>
    simp only [worth, ← ih, Ex_sum]
    exact sum_congr rfl fun a _ => by simp only [mul_comm _ (φ a), Ex_mul_left]
  | ask x k ih => exact ih ..
theorem table_eq (B : Caller ρ n) (A : Mat) (ts a) :
    table B A ts a = worth ts (fun t => if t = a then 1 else 0) (B A) fun _ => none := by
  rw [table, taped, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), play]
  change lazy _ ((B A).serve _ (fun _ => none) >>= _) _ true = _
  generalize (fun _ => none : Asked n) = s
  generalize B A = p
  induction p generalizing s with
  | ret b =>
    change (PMF.pure (b && decide (s = a))) true = _
    cases b <;> by_cases h : s = a <;> simp [worth, h]
  | draw p k ih => exact (bind_true ..).trans (congrArg (Lemmas.Binding.Ex p) (funext fun c => ih c s))
  | ask x k ih => cases x <;> exact ih ..
theorem table_sum (B : Caller ρ n) (A : Mat) (ts) (φ : Asked n → ℝ≥0∞) :
    ∑ a, table B A ts a * φ a = worth ts φ (B A) fun _ => none := by
  simp only [table_eq, worth_sum]
theorem table_all (B : Caller ρ n) (A : Mat) (ts) : ∑ a, table B A ts a = worth ts (fun _ => 1) (B A) fun _ => none := by
  simpa only [mul_one] using table_sum B A ts fun _ => 1

abbrev Noted (n : ℕ) (Y : Type) := Fin n → Option (Dig × Y)
variable (hd : Fin n → Cols ρ × Tops ρ) (loc : Fin n → Dig → X) (ent : Fin n → Dig → Y → Entry ρ)
def reads {Q : Type} {R : Q → Type} (get : X → Prog Q R Y) : (x : Call ρ n) → Noted n Y → Prog Q R (x.Reply × Noted n Y)
  | .show θ, s => pure (hd θ, s)
  | .ct θ mu, s => (fun y => ((ent θ mu y).1.2, s)) <$> get (loc θ mu)
  | .digits θ mu k, s => (fun y => ((ent θ mu y).1.1 k, s)) <$> get (loc θ mu)
  | .ask θ mu, s => (fun y => let e := ent θ mu y
      if s θ = none ∧ Passes e.1.1 e.1.2 then (some e.2, update s θ (some (mu, y))) else (none, s)) <$> get (loc θ mu)
def body (fin : Noted n Y → Prop) : Prog (Call ρ n) Call.Reply Bool → Noted n Y → Prog X (fun _ => Y) Bool
  | .ret b, s => pure (b && decide (fin s))
  | .draw p k, s => .draw p fun c => body fin (k c) s
  | .ask x k, s => reads hd loc ent call x s >>= fun r => body fin (k r.1) r.2
def tapes (g : X → Y) : Fin n → Tape ρ := fun θ => ((hd θ).1, (hd θ).2, fun mu => ent θ mu (g (loc θ mu)))
def noted (g : X → Y) (a : Asked n) : Noted n Y := fun θ => (a θ).map fun mu => (mu, g (loc θ mu))
theorem fixed_body (fin : Noted n Y → Prop) (g : X → Y) (p a) :
    fixed (V := fun _ => Y) g (body hd loc ent fin p (noted loc g a)) true =
      worth (tapes hd loc ent g) (fun a => if fin (noted loc g a) then 1 else 0) p a := by
  induction p generalizing a with
  | ret b =>
    change (PMF.pure (b && decide (fin _))) true = _
    cases b <;> by_cases h : fin (noted loc g a) <;> simp [worth, h]
  | draw p k ih => exact (bind_true ..).trans (congrArg (Lemmas.Binding.Ex p) (funext fun c => ih c a))
  | ask x k ih =>
    cases x with
    | ask θ mu =>
      have e : noted loc g a θ = none ↔ a θ = none := Option.map_eq_none_iff
      have u : update (noted loc g a) θ (some (mu, g (loc θ mu))) = noted loc g (update a θ (some mu)) := by
        funext θ'; by_cases c : θ' = θ
        · subst c; simp [noted]
        · simp [noted, c]
      change fixed g (body hd loc ent fin (k (ite _ _ _ : _ × _).1) (ite _ _ _ : _ × _).2) true =
        worth _ _ (k (ite _ _ _ : _ × _).1) (ite _ _ _ : _ × _).2
      by_cases c : a θ = none ∧ Passes ((tapes hd loc ent g θ).2.2 mu).1.1 ((tapes hd loc ent g θ).2.2 mu).1.2
      · rw [if_pos ⟨e.2 c.1, c.2⟩, if_pos c, u]; exact ih ..
      · rw [if_neg fun k => c ⟨e.1 k.1, k.2⟩, if_neg c]; exact ih ..
    | _ => exact ih ..
theorem body_via (e : F → X) (loc : Fin n → Dig → F) (fin : Noted n Y → Prop) (p s) :
    body hd (fun θ mu => e (loc θ mu)) ent fin p s = (body hd loc ent fin p s).via fun f => call (e f) := by
  induction p generalizing s with
  | ret b => rfl
  | draw p k ih => exact congrArg _ (funext fun c => ih c s)
  | ask x k ih =>
    cases x with
    | «show» θ => exact ih ..
    | _ => exact congrArg (Prog.ask _) (funext fun y => ih ..)
variable (pre : PMF D) (mat : D → Mat) (hd : D → Fin n → Cols ρ × Tops ρ) (loc : D → Fin n → Dig → X)
  (ent : D → Fin n → Dig → Y → Entry ρ) (fin : D → Noted n Y → Prop)
def above : Layer Mat (Call.Reply (ρ := ρ) (n := n)) Bool Unit (fun _ : X => Y) Bool where
  σ := D × Noted n Y
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first _ := (fun d => (mat d, d, fun _ => none)) <$> sample pre
  host x s := (fun r => (r.1, s.1, r.2)) <$> reads (hd s.1) (loc s.1) (ent s.1) (fun z => call (Sum.inl z)) x s.2
  last b s := pure (b && decide (fin s.1 s.2))
theorem over_run (B : Caller ρ n) : (above pre mat hd loc ent fin).run B () =
    .draw pre fun d => body (hd d) (loc d) (ent d) (fin d) (B (mat d)) fun _ => none := by
  refine congrArg (Prog.draw pre) (funext fun d => ?_)
  change Prod.fst <$> Prog.serve _ ((B (mat d)).serve (above pre mat hd loc ent fin).host (d, fun _ => none) >>= _) _ = _
  generalize (fun _ => none : Noted n Y) = s
  generalize B (mat d) = p
  induction p generalizing s with
  | ret b => rfl
  | draw p k ih => exact congrArg _ (funext fun c => ih c s)
  | ask x k ih =>
    cases x with
    | «show» θ => exact ih ..
    | _ => exact congrArg (Prog.ask _) (funext fun y => ih ..)
theorem over_profile : (above pre mat hd loc ent fin).Profile Call.isOra (fun _ => true) id := by
  rintro (θ | ⟨θ, mu⟩ | ⟨θ, mu, k⟩ | ⟨θ, mu⟩) s h
  · cases h
  · exact ⟨(fun y => (ent s.1 θ mu y).1.2) <$> call (Sum.inl (loc s.1 θ mu)), rfl, fun _ => weigh_map _ (weigh_below rfl le_rfl)⟩
  · exact ⟨(fun y => (ent s.1 θ mu y).1.1 k) <$> call (Sum.inl (loc s.1 θ mu)), rfl, fun _ => weigh_map _ (weigh_below rfl le_rfl)⟩
  · cases h
theorem over_steps : (above pre mat hd loc ent fin).Steps Call.isOra (onBelow fun _ => true) (fun _ => True) 1 := by
  refine ⟨fun _ _ _ => trivial, fun x s h _ => ?_, fun _ _ _ => trivial⟩
  cases x with
  | «show» θ => trivial
  | ask θ mu => exact ⟨le_rfl, fun _ => trivial⟩
  | _ => exact (h rfl).elim
theorem over_bounds (G : Given) {B : Caller ρ n} {v : Gains} {g : More} {N : ℕ} (hN : Sends Call.isOra B N) :
    (v.Bounds Call.isOra B → (v.under id (N + 2)).Bounds (fun _ => true) ((above pre mat hd loc ent fin).run B)) ∧
    g.Gives Call.isOra B id (g.under id (N + 2)) (fun _ => true) ((above pre mat hd loc ent fin).run B) := by
  have ne : Nonempty (above pre mat hd loc ent fin).σ := ⟨(pre.support_nonempty.some, fun _ => none)⟩
  have own := (G.tools.owns _ _ _ _ _ _ _ _ (above pre mat hd loc ent fin) _ _ B N hN).1 _ _ (over_steps pre mat hd loc ent fin)
  rw [one_mul] at own
  exact ⟨(G.tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (over_profile pre mat hd loc ent fin)).1 ne B v _ own,
    G.kit.passes _ _ _ _ _ _ _ _ _ _ _ _ B g _ (over_profile pre mat hd loc ent fin) ne own⟩
theorem chance_entries (ν : X → PMF Y) (B : Hop.Caller fun _ : X => Y) :
    (Kit.entries (Y := fun _ => Y) ν).chance B = (lazy (V := fun _ => Y) ν (B ()) (fun _ => none) true).toReal := by
  rw [Kit.entries, Hop.box, chance_on, play]
  change (lazy _ ((B ()).serve _ () >>= _) _ true).toReal = _
  congr 3
  generalize B () = p
  induction p with
  | ret b => cases b <;> simp <;> rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem chance_over [Fintype F] (ν : X → PMF Y) (e : D → F → X) (he : ∀ d, Injective (e d)) (loc : Fin n → Dig → F)
    (B : Caller ρ n) : (Kit.entries (Y := fun _ => Y) ν).chance ((above pre mat hd (fun d θ mu => e d (loc θ mu)) ent fin).run B) =
      (Lemmas.Binding.Ex pre fun d => Lemmas.Binding.Ex (piPMF fun f => ν (e d f)) fun g => worth (tapes (hd d) loc (ent d) g)
        (fun a => if fin d (noted loc g a) then 1 else 0) (B (mat d)) fun _ => none).toReal := by
  rw [chance_entries, over_run]
  refine congrArg _ ((bind_true ..).trans (congrArg (Lemmas.Binding.Ex pre) (funext fun d => ?_)))
  beta_reduce
  rw [body_via, ← Ex_true, lazy_cells ν (he d)]
  refine congrArg _ (funext fun g => ?_)
  rw [Ex_true]; exact fixed_body (hd d) loc (ent d) (fin d) g _ fun _ => none
end Rime.Mldsa87.Tokens
