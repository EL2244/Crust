import Gyre.Async.Proof.Lemmas.OracleMean
import Gyre.Async.Quantum.Proof.Attackers.LazyAbove
import Gyre.Async.Quantum.Proof.Attackers.LazyRealHost
import Gyre.Async.Quantum.Proof.Attackers.Tools
open Common Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy.RealD
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Ctx Classical
open Gyre.Async.Hashed hiding Call Adv Inputs
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type}
section
variable (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out) (h h' g g' : In (V L) → Ans L) (τ τ' υ υ' : Place (V L) → V L)
  (ς ζ : SaltName (V L) → ℕ) (π ρ : PadName L → V L) (m m' : Rec L) (way : Way (V L))
def Asks (a : Act ℕ (V L)) : Prop :=
  ∃ pid s, a = .loc pid (.join s) ∨ ∃ st, a = .loc pid (.arith (.showPts s st)) ∨ a = .loc pid (.arith (.toKings s st))
theorem ahead_plain {a} (k : ¬ Asks a) : ahead p u H h h' τ τ' ς π m a way = pure m := by
  unfold ahead
  split
  · rfl
  · split
    · exact absurd ⟨_, _, .inl rfl⟩ k
    · exact absurd ⟨_, _, .inr ⟨_, .inl rfl⟩⟩ k
    · exact absurd ⟨_, _, .inr ⟨_, .inr rfl⟩⟩ k
    · rfl
theorem ahead_eq {a} (e : move p τ (p.open ς) (play p u H h h' τ τ' π m way) a m.σ =
    move p υ (p.open ζ) (play p u H g g' υ υ' ρ m way) a m.σ) :
    ahead p u H h h' τ τ' ς π m a way = ahead p u H g g' υ υ' ζ ρ m a way := by
  unfold ahead
  simp only [e, own_gate, before_eq p u H h τ τ' π, before_eq p u H g υ υ' ρ]
theorem move_some {σ a} (k : named p τ ς σ a = some a) (step) : move p τ ς step a σ = (step a σ).filter fun σ' => p.Capped σ' := by
  unfold move; rw [k]; rfl
theorem move_again {a} (k : Asks a) (hm : m'.σ = m.σ) (e : move p τ (p.open ς) (play p u H h h' τ τ' π m way) a m.σ =
    move p υ (p.open ζ) (play p u H g g' υ υ' ρ m way) a m.σ) :
    move p τ (p.open ς) (play p u H h h' τ τ' π m' way) a m'.σ = move p υ (p.open ζ) (play p u H g g' υ υ' ρ m' way) a m'.σ := by
  obtain ⟨pid, s, rfl | ⟨st, rfl | rfl⟩⟩ := k
  · rw [hm]
    rw [move_some p _ _ rfl, move_some p _ _ rfl, play_act, play_act] at e ⊢
    exact e
  · rw [move_some p _ _ rfl, move_some p _ _ rfl, play_act, play_act]
    refine congrArg (fun f => Option.filter _ (Option.bind _ f)) (funext fun x => congrArg (Option.map _) ?_)
    exact ((congrArg (·.actShowPts .none x s st) (own_tab ..)).trans (showPts_tab ..)).trans
      ((congrArg (·.actShowPts .none x s st) (own_tab ..)).trans (showPts_tab ..)).symm
  · rw [move_some p _ _ rfl, move_some p _ _ rfl, play_act, play_act]
    refine congrArg (fun f => Option.filter _ (Option.bind _ f)) (funext fun x => congrArg (Option.map _) ?_)
    exact ((congrArg (·.actToKings .none x s st) (own_tab ..)).trans (toKings_tab ..)).trans
      ((congrArg (·.actToKings .none x s st) (own_tab ..)).trans (toKings_tab ..)).symm
end
theorem table_flat {Y β : Type} [Zero β] (s : Finset Y) {f : ((i : ι) → X i) → s → β} (hf : ∀ z, Rd 1 fun t => f t z) :
    Flat fun t => table s (f t) := fun y => by
  by_cases m : y ∈ s
  · simpa only [table, dif_pos m] using hf ⟨y, m⟩
  · simpa only [table, dif_neg m] using Rd.const (0 : β)
theorem flat_inField {Y : Type} (sid : Y → Sd L) {τ : ((i : ι) → X i) → Y → V L} (h : Flat τ) : Flat fun t => inField sid (τ t) :=
  fun y => (h y).comp fun v => inField sid (fun _ => v) y
theorem present_of {σ σ' : State ℕ (V L)} {new : List (Tag L)} (h : ∀ x' ∈ σ'.procs, ∀ y ∈ x'.mem, ∀ s, sees y = some s →
    (y, x'.joinedAt s) ∈ new ∨ ∃ x ∈ σ.procs, y ∈ x.mem ∧ x.joinedAt s = x'.joinedAt s) (k) (hk : Present σ' k) :
    k ∈ new ∨ Present σ k := by
  obtain ⟨y, j⟩ := k
  obtain ⟨x, hx, hy, s, e, rfl⟩ := hk
  exact (h x hx y hy s e).imp id fun ⟨z, hz, m, v⟩ => ⟨z, hz, m, s, e, v.symm⟩
variable [Fintype L]
theorem aboveReal (hB : Dealing L) (hF : Fields L) (hE : Kept L) : AboveReal L := by
  intro p H S u a ℓ hp
  obtain ⟨I, i0, held, step⟩ := hE p hp
  have kept (σ σ' m a τ τ' ς π h h' way) : I σ → move p τ ς (play p u H h h' τ τ' π m way) a σ = some σ' →
      I σ' ∧ ∃ new : List (Tag L), new.length ≤ 129 ∧ new.countP (·.1 matches .dealt ..) ≤ 1 ∧
        (¬ a matches .loc _ (.deal _) → new = []) ∧ ∀ k, Present σ' k → k ∈ new ∨ Present σ k := fun hI e =>
    let ⟨v, new, n1, n2, n3, n4⟩ := step u H σ σ' m a τ τ' ς π hI (.inr ⟨h, h', way, e⟩); ⟨v, new, n1, n2, n3, present_of n4⟩
  have : Fintype (Real.kept S a).Z := inferInstanceAs (Fintype (Real.Cell S))
  let T := (z : Real.Cell S) → z.Value
  let h (g : T) := table S.2.1 fun z => g (.inr (.inr (.inl z)))
  let h' (g : T) := table S.2.1 fun z => g (.inr (.inr (.inr (.inl z))))
  let τ (g : T) := inField sidOf (table S.1 fun z => g (.inl z))
  let τ' (g : T) := inField sidOf (table S.1 fun z => g (.inr (.inl z)))
  let ς (g : T) := bytes S.2.2.1 fun z => g (.inr (.inr (.inr (.inr (.inl z)))))
  let π (g : T) := table S.2.2.2 fun z => g (.inr (.inr (.inr (.inr (.inr z)))))
  have hh : Flat h := table_flat _ fun _ => Rd.read _
  have hh' : Flat h' := table_flat _ fun _ => Rd.read _
  have hτ : Flat τ := flat_inField _ (table_flat _ fun _ => Rd.read _)
  have hτ' : Flat τ' := flat_inField _ (table_flat _ fun _ => Rd.read _)
  have hς : Flat ς := fun y => (table_flat S.2.2.1 (f := fun (g : T) z => g (.inr (.inr (.inr (.inr (.inl z))))))
    (fun _ => Rd.read _) y).comp Fin.val
  have hπ : Flat π := table_flat _ fun _ => Rd.read _
  refine above_lazily (K := Real.kept S a) (i := u) (s₀ := (Ideal.start, fun _ => none))
    (H := fun g x s => ofCoins (keeping p u H (h g) (h' g) (τ g) (τ' g) (ς g) (π g) x s)) (fin := fun f _ => f)
    (data := fun _ => ()) (Inv := fun s _ => I s.1.σ ∧ Full s.2 s.1.σ) (good := fun x => (realAct L x).all (short ℓ))
    (fun z => ((Real.kept S a).ν z).support_nonempty.some) (Real.whole S a) (fun g x s hx => ?_) (Real.plain_ans S a)
    (fun g x s _ hx hs => ?_) ⟨i0, fun _ ⟨_, hx, _⟩ => nomatch hx⟩ (fun _ _ _ _ => trivial) (fun x s _ hx gx hs => ?_)
    (fun c hc => ⟨calls_ofCoins (hc u).1, calls_marks (calls_ofCoins (hc u).2) fun x hx => by
      simp only [Bool.and_eq_true] at hx; exact hx.2⟩) fun c => (Real.sim_draws p H S u c).trans (.of_eq ?_)
  · have e : keeping p u H (h g) (h' g) (τ g) (τ' g) (ς g) (π g) x s = (fun r => (r.1, r.2, s.2)) <$> Real.answerOn p H S u g x s.1 := by
      cases x <;> first | rfl | cases hx
    rw [e, ofCoins_map, Real.answer_call p H S u a g x s.1 hx, Functor.map_map]
    rfl
  · rcases x with _ | x | x | ⟨b, way⟩ <;> try exact absurd rfl hx
    refine (cost_ahead_real p u H _ _ _ _ s.1 _ _ b way).bind (m := 0) fun m hm => Cost.pure ?_
    unfold next
    cases e : move p (τ g) (p.open (ς g)) (play p u H (h g) (h' g) (τ g) (τ' g) (π g) m way) b m.σ with
    | none => exact hm ▸ hs
    | some σ' => exact ⟨(kept _ _ _ _ _ _ _ _ _ _ _ (hm ▸ hs.1) e).1, full_fresh⟩
  · rcases x with _ | x | x | ⟨b, way⟩ <;> try exact absurd rfl hx
    refine ((rd_next p u H hB hF hp hh hh' hτ hτ' hπ hς held kept hs.1 hs.2 b way ℓ gx).factor fun t t' e => ?_).mono (by omega)
    refine congrArg ofCoins ?_
    show ahead _ _ _ _ _ _ _ _ _ _ _ _ >>= _ = ahead _ _ _ _ _ _ _ _ _ _ _ _ >>= _
    by_cases k : Asks b
    · have e' := congrArg (Option.map Prod.fst) e
      simp only [next, Option.map_map, Function.comp_def, Option.map_id'] at e'
      rw [← ahead_eq p u H _ _ _ _ _ _ _ _ _ _ _ _ s.1 way e']
      refine bind_on (fun m hm => congrArg (fun z => pure (close p u H s.2 m z)) ?_) (cost_ahead_real p u H _ _ _ _ s.1 _ _ b way)
      refine next_eq p u H kept (hm ▸ hs.1) (hm ▸ hs.2) ?_ way t t' (move_again p u H _ _ _ _ _ _ _ _ _ _ _ _ s.1 m way k hm e')
      obtain ⟨_, _, rfl | ⟨_, rfl | rfl⟩⟩ := k <;> simp
    · rw [ahead_plain p u H _ _ _ _ _ _ _ way k, ahead_plain p u H _ _ _ _ _ _ _ way k, pure_bind, pure_bind, e]
  · refine congrArg _ (funext fun g => ?_)
    rw [← ofCoins_serve, ← ofCoins_map]
    exact congrArg ofCoins (serve_keeping p u H _ _ _ _ _ _ (c u) _ _ fun _ _ e => by cases e).symm
end Gyre.Async.Quantum.Lazy.RealD
