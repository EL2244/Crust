import Moulin.Proof.Signer.U.Plan
import Moulin.Proof.Signer.U.SwapBase
import Moulin.Proof.Signer.U.SwapMark
import Moulin.Proof.Signer.U.SwapRound
open Common Shared.Games.Lifted Shared.Gauss
noncomputable section
namespace Moulin.Proof.Firm
namespace Swap
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Chain.Dither
open Common.Hop (val)
open Shared.Gauss (Key)
open Shared.Gauss.Numbers (coin)
open scoped ENNReal
attribute [local irreducible] least moved first
variable (C : Caps) (g : Bytes → Out)

def loopLaw (x : Chain.Ask) (σ : State × Marks) : PMF (x.Reply × State × Marks) := fixed g (looping C call draws x σ)
def loopWeight (t : Attempts) : ℝ≥0∞ := .ofReal looped ^ (C.opens - t.mus.length)
theorem via_self {α : Type} (p : Common.P α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem loop_quiet (x σ) (hx : ∀ no i m aw sh, x ≠ Ask.use (.commit no i m aw sh)) :
    loopLaw C g x σ = (fixed g (reply (early C) x σ.1)).map fun y => (y.1, y.2, σ.2) := by
  rw [← fixed_map', ← via_self (reply ..)]
  rcases x with y | _ | (_ | _ | _ | _) <;> first | rfl | exact (hx _ _ _ _ _ rfl).elim
theorem law_quiet (x σ) (hx : ∀ no i m aw sh, x ≠ Ask.use (.commit no i m aw sh)) :
    lawOf (early C) g x σ = (fixed g (reply (early C) x σ.1)).map fun y => (y.1, y.2, σ.2) := by
  rw [← fixed_map']
  rcases x with y | _ | (_ | _ | _ | _) <;> first | rfl | exact (hx _ _ _ _ _ rfl).elim
variable (A : Mat) (T : Vec 6 Fq) (cls : Class) (rho : Key) (t : Attempts) (set : Cover) (no : ℕ) (i : Fin 4) (m : Bytes)
  (aw : Fin 768 → Fp) (sh : Digits) (τ : Attempt)
def openTry (gv : Fp) (acc : Bool) (y : Kept) : Attempt := { τ with
  gn := acc.toNat, gr := gv, y := y.Z, stage := .opened (muOf g ⟨rho, A, high T⟩ m set) y.w
    ((first y.c).map fun j => ⟨least cls.row A (digits y.w aw sh) j, take 48 (y.o j), y.c j⟩) }
def cells (w : Vec 6 Fq) : Fin 16 → Bytes := points cls.row A (muOf g ⟨rho, A, high T⟩ m set) (digits w aw sh)
def openState (gv : Fp) (acc : Bool) (y : Kept) : State := ⟨A, T, some (cls, rho),
  { t.put no i (openTry g A T cls rho set m aw sh τ gv acc y) with mus := muOf g ⟨rho, A, high T⟩ m set :: t.mus },
  set.put (cells g A T cls rho set m aw sh y.w) y.o⟩
variable {t no i τ} (get : t.get no i = some τ) (made : τ.stage = .made) (room : t.mus.length < C.opens)
include get
theorem noted_open (gv acc y l) : noted (.use (.commit no i m aw sh)) (some y.w) (openState g A T cls rho t set no i m aw sh τ gv acc y) l =
    ((first y.c).map fun j => ((no, i), cells g A T cls rho set m aw sh y.w j)).toList ++ l := by
  simp only [noted, openState, get_self get, openTry]
  cases first y.c <;> rfl
theorem marked_open {l marks} (h : Marked t set l marks) (made : τ.stage = .made) (gv acc k k' w Z o) :
    let J := if acc then first (chals g set o) else none
    let s := openState g A T cls rho t set no i m aw sh τ gv acc (keep g set k J w Z o)
    Marked s.tries s.set (noted (.use (.commit no i m aw sh)) (some w) s l)
      (marks.put (cells g A T cls rho set m aw sh w) (keep g set k' J w Z o).marks) := by
  intro J s
  rw [show noted (.use (.commit no i m aw sh)) (some w) s l = _ from noted_open g A T cls rho set m aw sh get gv acc (keep g set k J w Z o) l]
  refine (h.grow (grown_put h.1 get (fun u => (u made).elim) (by nofun) _)).write (get_self get ..) (by nofun) _ _ _ _ fun j hj => ?_
  have e : J = some j := by_contra fun u => by simp only [keep, if_neg u] at hj; cases hj
  have yes : acc = true := by_contra fun u => by rw [show J = none from if_neg u] at e; cases e
  have pick : first (chals g set o) = some j := (if_pos yes : J = first (chals g set o)).symm.trans e
  refine ⟨?_, show acc.toNat = 1 from congrArg Bool.toNat yes⟩
  simp only [keep]
  exact pick
include made room
theorem law_open (l k) (F : _ → ℝ≥0∞) : mean (lawOf (early C) g (.use (.commit no i m aw sh)) (⟨A, T, some (cls, rho), t, set⟩, l)) F =
    mean (unif Fp) fun gv => mean (coin (rate cls.row gv)) fun acc => target g cls.row A T τ set acc fun J w Z o =>
      let s := openState g A T cls rho t set no i m aw sh τ gv acc (keep g set k J w Z o)
      F (some w, s, noted (.use (.commit no i m aw sh)) (some w) s l) := by
  obtain ⟨x, gn, gr, a, e, y, _⟩ := τ
  cases made
  simp only [lawOf, listing, reply, early, get, if_pos room, State.pk, fixed_map', fixed_bind', fixed_sample', fixed_pure',
    fixed_digest, fixed_balls, fixed_elim, mean_map, mean_bind, mean_pure, mean_pure', target, openState, openTry, cells, keep]
  unfold chals
  exact mean_congr _ fun _ _ => mean_congr _ fun _ _ => mean_congr _ fun _ _ => mean_congr _ fun _ _ => mean_congr _ fun _ _ => rfl
theorem loop_open (marks) (F : _ → ℝ≥0∞) : mean (loopLaw C g (.use (.commit no i m aw sh)) (⟨A, T, some (cls, rho), t, set⟩, marks)) F =
    mean (unif Fp) fun gv => mean (coin (rate cls.row gv)) fun acc =>
      mean (fixed g (again (round call draws cls.row A T τ aw sh set acc) 1024 (1024 * t.mus.length))) fun z =>
        F (z.elim (some 0, ⟨A, T, some (cls, rho), { t.put no i { τ with stage := .opened (muOf g ⟨rho, A, high T⟩ m set) 0 none } with
            mus := muOf g ⟨rho, A, high T⟩ m set :: t.mus }, set⟩, marks)
          fun y => (some y.w, openState g A T cls rho t set no i m aw sh τ gv acc y,
            marks.put (cells g A T cls rho set m aw sh y.w) y.marks)) := by
  obtain ⟨x, gn, gr, a, e, y, _⟩ := τ
  cases made
  simp only [loopLaw, looping, get, if_pos room, look_call, State.pk, fixed_bind', fixed_sample', fixed_pure', fixed_digest,
    mean_bind, mean_pure, mean_pure']
  rfl
omit get made room
theorem target_le {r τ acc} {c : ℝ≥0∞} {Ψ Ψ'} (h : ∀ w Z o, let J := if acc then first (chals g set o) else none
    Ψ J w Z o ≤ c * Ψ' J w Z o) : target g r A T τ set acc Ψ ≤ c * target g r A T τ set acc Ψ' := by
  simp only [target, ← mean_mul]
  exact mean_mono _ fun o _ => mean_mono _ fun Z _ => mean_mono _ fun w _ => h w Z o
theorem shut (n l marks) (h : ¬ ∃ τ, n ≠ none ∧ t.get no i = some τ ∧ τ.stage = .made ∧ t.mus.length < C.opens) :
    lawOf (early C) g (.use (.commit no i m aw sh)) (⟨A, T, n, t, set⟩, l) = PMF.pure (none, ⟨A, T, n, t, set⟩, l) ∧
    loopLaw C g (.use (.commit no i m aw sh)) (⟨A, T, n, t, set⟩, marks) = PMF.pure (none, ⟨A, T, n, t, set⟩, marks) := by
  rcases n with _ | ⟨cls, rho⟩
  · exact ⟨rfl, rfl⟩
  simp only [lawOf, loopLaw, listing, reply, early, looping]
  rcases e : t.get no i with _ | ⟨x, gn, gr, a, e', y, _ | _ | _ | _⟩
  case some.made => simp only [if_neg fun l => h ⟨_, nofun, e, rfl, l⟩]; exact ⟨rfl, rfl⟩
  all_goals exact ⟨rfl, rfl⟩
theorem loop_le (p : Prog Chain.Ask Chain.Ask.Reply Claim) :
    val (lawOf (early C) g) (fun o σ => fixed g (unseen o σ) true) p (State.start A T, []) ≤ .ofReal looped ^ C.opens *
      val (loopLaw C g) (fun o σ => fixed g (sampled call o σ) true) p (State.start A T, fun _ => none) := by
  have one : 1 ≤ ENNReal.ofReal looped := ENNReal.one_le_ofReal.2 one_le_looped
  have := val_fill (h := lawOf (early C) g) (h' := loopLaw C g) (fin := fun o σ => fixed g (unseen o σ) true)
    (fin' := fun o σ => fixed g (sampled call o σ) true) (fun j : State × Picks × Marks => PMF.pure (j.1, j.2.1))
    (fun j => PMF.pure (j.1, j.2.2)) (fun j => loopWeight C j.1.tries) (fun j => Marked j.1.tries j.1.set j.2.1 j.2.2)
    (fun _ => False) nofun nofun ?_ ?_ p (State.start A T, [], fun _ => none) ⟨List.nodup_nil, nofun, fun _ h => (h rfl).elim⟩
  · rwa [mean_pure, mean_pure] at this
  · rintro o ⟨⟨A, T, _ | n, t, set⟩, l, marks⟩ h <;> rw [mean_pure, mean_pure] <;>
      refine le_trans ?_ (le_mul_of_one_le_left' (one_le_pow₀ one))
    · exact le_rfl
    obtain ⟨x, hx⟩ := both_pure g set ⟨n.2, A, high T⟩ o
    have hx' : fixed g (o.1.elim (pure none) (spots (Chain.read set) ⟨n.2, A, high T⟩)) = PMF.pure x := hx
    simp only [unseen, sampled, Option.elim_some, State.pk, look_call, fixed_map', hx, hx', PMF.pure_map]
    refine Core.pure_le fun e => decide_eq_true ?_
    obtain ⟨y, hy, no⟩ := of_decide_eq_true e
    exact ⟨y, hy, by_contra fun c => no (h.2.2 _ (not_or.1 c).1 (not_not.1 (not_or.1 c).2))⟩
  rintro x F F' - H ⟨⟨A, T, n, t, set⟩, l, marks⟩ h
  simp only [mean_pure] at H ⊢
  by_cases hx : ∀ no i m aw sh, x ≠ Ask.use (.commit no i m aw sh)
  · rw [law_quiet C g x _ hx, loop_quiet C g x _ hx, mean_map, mean_map, ← mean_mul]
    refine mean_mono _ fun y hy => ?_
    obtain ⟨a, b, c⟩ := Core.support_fixed g (quiet C x _ h.1 hx) y hy
    exact (H y.1 (y.2, l, marks) (a ▸ h.grow c)).trans_eq (by simp only [loopWeight, b])
  simp only [not_forall, not_not] at hx
  obtain ⟨no, i, m, aw, sh, rfl⟩ := hx
  by_cases ok : ∃ τ, n ≠ none ∧ t.get no i = some τ ∧ τ.stage = .made ∧ t.mus.length < C.opens
  swap
  · rw [(shut C g A T set m aw sh n l marks ok).1, (shut C g A T set m aw sh n l marks ok).2, mean_pure, mean_pure]
    exact H none (_, l, marks) h
  obtain ⟨τ, named, get, made, room⟩ := ok
  obtain ⟨⟨cls, rho⟩, rfl⟩ := Option.ne_none_iff_exists'.1 named
  rw [law_open C g A T cls rho set m aw sh get made room l 0, loop_open C g A T cls rho set m aw sh get made room,
    loopWeight, show C.opens - t.mus.length = C.opens - (t.mus.length + 1) + 1 by omega, pow_succ, ← mean_mul]
  refine mean_mono _ fun gv _ => le_of_le_of_eq (mean_mono _ fun acc _ => ?_) (mean_mul ..)
  refine again_le aw sh (fun k => target_le g A T set fun w Z o => ?_) _
  exact H (some w) (_, _, _) (marked_open g A T cls rho set m aw sh get h made gv acc 0 k w Z o)
end Swap
open Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Chain.Dither Moulin.Proof.Firm.Swap in
theorem loops (T : Hop.Tools) : Loops := fun C B => by
  refine on_scaled T B (pow_nonneg (zero_le_one.trans one_le_looped) _) fun g => ?_
  simp only [fixed_bind', fixed_sample', fixed_pure', mean_bind, mean_pure', ← mean_mul]
  refine mean_mono _ fun A _ => mean_mono _ fun t _ => ?_
  rw [ENNReal.ofReal_pow (zero_le_one.trans one_le_looped)]
  exact loop_le C g A t (B A)
end Moulin.Proof.Firm
