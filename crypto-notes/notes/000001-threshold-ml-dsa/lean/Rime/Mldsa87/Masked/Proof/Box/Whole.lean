import Common.Hops.Proof.LawVia
import Rime.Mldsa87.Masked.Proof.Box.Base
import Rime.Proof.Tools.BoxSpec
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.MaskedForm.Constants (Table)
variable {β : Type}
def laid (g : Table) (T : Bytes → Option Out) : Bytes → Option Out :=
  fun y => if y.length = 64 then some (g fun i => y.getD i 0) else T y
theorem lazy_laid (g : Table) (p : P β) (T : Bytes → Option Out) :
    lazy (fun _ => unif Out) (p.via (base (some g))) T = lazy (fun _ => unif Out) p (laid g T) := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask y k ih =>
    by_cases h : y.length = 64
    · have o : laid g T y = some (g fun i => y.getD i 0) := if_pos h
      rw [lazy_ask_some k o, ← ih]
      simp only [Prog.via, base, h, if_true]; rfl
    · have e : (Prog.ask y k).via (base (some g)) = .ask y fun r => (k r).via (base (some g)) := by
        simp only [Prog.via, base, h, if_false]; rfl
      have o : laid g T y = T y := if_neg h
      rw [e]
      cases hT : T y with
      | some v => rw [lazy_ask_some _ hT, lazy_ask_some k (o.trans hT), ih]
      | none =>
        rw [lazy_ask_none _ hT, lazy_ask_none k (o.trans hT)]
        refine congrArg _ (funext fun v => (ih v _).trans (congrArg _ (funext fun x => ?_)))
        by_cases hx : x = y
        · subst hx; simp [laid, h]
        · simp [laid, Function.update, hx]
theorem unif_any (i i' : Fintype β) (n n' : Nonempty β) : @unif β i n = @unif β i' n' := by rw [Subsingleton.elim i i']
theorem whole (T : Tools) (p : P β) : lazy (fun _ => unif Out) p (fun _ => none) =
    (unif Table).bind fun g => lazy (fun _ => unif Out) (p.via (base (some g))) fun _ => none := by
  refine (T.tables.2.2.2 Bytes (B 64) Out β B.bytes p fun _ _ h => List.ofFn_injective h).trans ?_
  refine congrArg₂ PMF.bind (unif_any ..) (funext fun g => ?_)
  rw [lazy_laid]; refine congrArg (lazy _ p) (funext fun y => ?_)
  by_cases h : y.length = 64
  · have e : B.bytes (fun i : Fin 64 => y.getD i 0) = y := List.ext_getElem (by rw [length_bytes, h]) fun i h1 h2 => by
      simp only [B.bytes, List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h2
    have x : ∃ f : B 64, f.bytes = y := ⟨_, e⟩
    rw [dif_pos x, laid, if_pos h, List.ofFn_injective (x.choose_spec.trans e.symm)]
  · rw [dif_neg fun ⟨f, e⟩ => h (e ▸ length_bytes f), laid, if_neg h]
theorem via_call' {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (x : Q) :
    (call x : Prog Q R (R x)).via h = h x := bind_pure (h x)
theorem via_sample' {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (p : PMF β) :
    (sample p : Prog Q R β).via h = sample p := rfl
theorem via_each' {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) {n : ℕ} (f : Fin n → Prog Q R β) :
    (each n f).via h = each n fun i => (f i).via h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Hop.via_bind, Hop.via_pure, ih]
theorem via_if {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (c : Prop) [Decidable c]
    (p p' : Prog Q R β) : (if c then p else p').via h = if c then p.via h else p'.via h := by split_ifs <;> rfl
variable (g : Option Table)
theorem via_base (y : Bytes) : (base none y).via (base g) = base g y := via_call' _ _
theorem via_read (c : Cover) (y : Bytes) : (read none c y).via (base g) = read g c y := by
  unfold read; cases c y <;> simp only [Option.elim, via_base, Hop.via_pure]
theorem via_chals (o : Fin 8 → Out) : (chals none o).via (base g) = chals g o := by
  simp only [chals, via_each', Hop.via_map, via_base]
theorem via_values (how y J c) : (values none how y J c).via (base g) = values g how y J c := by
  cases how <;> simp only [values, Hop.via_map, via_sample', via_each', via_if, via_base, Hop.via_pure]
theorem via_again (F A star key a how n c) : (again F A none star key a how n c).via (base g) = again F A g star key a how n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [again, Hop.via_bind, via_sample', via_base, via_values, via_chals, via_if, Hop.via_pure, ih]
theorem via_attempt (F A star key a m ok c) :
    (attempt F A none star key a m ok c).via (base g) = attempt F A g star key a m ok c := by
  unfold attempt
  simp only [Hop.via_bind, via_sample', via_values, via_chals]
  refine congrArg _ (funext fun w => congrArg _ (funext fun o => congrArg _ (funext fun cs => ?_)))
  generalize Option.map _ (choose F.hidden key _ cs) = p
  cases p <;> cases ok <;> cases m <;> first | rfl | exact via_again ..
theorem via_recompute {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (H : Bytes → Prog Q R Out) (k m y) :
    (recompute H k m y).via h = recompute (fun x => (H x).via h) k m y := by
  simp only [recompute, digest, Hop.via_bind, Hop.via_pure]
theorem via_pointOf {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (H : Bytes → Prog Q R Out) (k m y) :
    (pointOf H k m y).via h = pointOf (fun x => (H x).via h) k m y := by
  unfold pointOf; cases Strong.sigDecode y <;>
    simp only [Option.elim, verify, via_recompute, Hop.via_bind, Hop.via_pure]
def State.on (s : State) (g : Option Table) : State := { s with g := g }
theorem answer_on (F m) (x : Call F.t) (s : State) :
    answer F m x (s.on g) = (fun r => (r.1, r.2.on g)) <$> (answer F m x (s.on none)).via (base g) := by
  obtain ⟨rho, A, g₀, star, dealt, lost, atts, set⟩ := s
  cases x with
  | f y => simp only [answer, State.on, Hop.via_map, via_read, Functor.map_map]
  | deal rest => cases dealt <;> rfl
  | draw a =>
    cases dealt with
    | none => rfl
    | some d =>
      by_cases h : ¬ lost ∧ atts.length < F.na ∧ a.V ∈ F.widths ∧ 1 ≤ a.h ∧ F.least ≤ a.M
      · simp only [answer, State.on]
        simp only [eq_true h, if_true, Hop.via_bind, via_sample', Hop.via_map, via_attempt, _root_.map_bind, Functor.map_map]
        congr 1; funext c; congr 1; funext k; cases k <;> rfl
      · simp only [answer, State.on]; simp only [eq_false h, if_false]; rfl
  | peek n i =>
    simp only [answer, State.on, Hop.via_pure, map_pure]
    cases atts[n]? with
    | none => rfl
    | some b =>
      dsimp only
      by_cases h : b.pick.isSome ∧ i < b.coins.length
      · simp only [eq_true h, if_true]
      · simp only [eq_false h, if_false]
def run (F : Frame) (m : Mode) (last : Bytes × Bytes → State → P β) (p : Prog (Call F.t) Call.Reply (Bytes × Bytes)) (s : State) : P β :=
  p.serve (answer F m) s >>= fun r => last r.1 r.2
theorem run_on (F m) (last : Bytes × Bytes → State → P β) (h : ∀ o (s : State) g, last o (s.on g) = (last o (s.on none)).via (base g))
    (p : Prog (Call F.t) Call.Reply (Bytes × Bytes)) (s : State) :
    run F m last p (s.on g) = (run F m last p (s.on none)).via (base g) := by
  induction p generalizing s with
  | ret a => exact h a s g
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    have e (s : State) : run F m last (.ask x k) s = answer F m x s >>= fun r => run F m last (k r.1) r.2 := LawfulMonad.bind_assoc ..
    have : (answer F m x (s.on none)).via (base none) = answer F m x (s.on none) := by
      generalize answer F m x (s.on none) = p
      induction p with
      | ret a => rfl
      | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
      | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
    have h0 := answer_on none F m x s
    rw [this] at h0
    rw [e, e, answer_on g, bind_map_left]
    conv_rhs => rw [h0, Hop.via_bind, Hop.via_map, bind_map_left]
    congr 1; funext r; exact ih r.1 r.2
theorem ending_on (w o) (s : State) : ending w o (s.on g) = (ending w o (s.on none)).via (base g) := by
  unfold ending
  cases h : s.dealt <;> simp only [State.on, h, Option.elim, Hop.via_pure, Hop.via_map, via_pointOf, via_read]
  cases w with
  | claim b => cases b <;> rfl
  | unset => rfl
end Rime.Mldsa87.MaskedForm.Core
