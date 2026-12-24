import Graupel.Statement.Resharing.TrueShares
import Graupel.Witness.Resharing.Run
/-! # Graupel across resharing: a fork can happen

A corrupt old signer deals another value to one honest new party. On the path where all weights are 0 the lists pass, so
the claim on true shares bounds an event that has positive chance. -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly
def Forks : Prop := ∀ E : Evaluator, ∃ (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (A : Adversary F), Sized L ∧ 0 < fork F C A

abbrev line : Line := ⟨1, fun _ => 1, fun _ => 1⟩
abbrev toy : Kem := ⟨Unit, Unit, Key, .pure ((), ()), fun _ c => (c, c), fun _ c => c, fun _ => []⟩
def flat : (x : PrfIn Key) → x.Ans
  | .base x => x.dist.support_nonempty.some
  | .pair .. | .tag _ | .point .. | .capsule .. | .coinKey .. | .stored .. | .draw _ _ .nonce _ | .draw _ _ .blinds _
  | .draw _ _ .bytes _ => 0
variable {E : Evaluator}
abbrev prims (E : Evaluator) : Prims E line toy.CT := ⟨fun _ => 0, fun _ => flat⟩
def among (P : Number → Prop) : List Number := (univ.filter P).toList
/-- The messages to the new party, which gets the share x + 1. -/
def cheat (table : Table) (x : RQ) : Player (prims E) Unit := do
  let q := request (prims E) table {0} 1
  let send (y : Msg Key) := round (prims E) q (fun _ => .inr (.inr y)) (among (· = newNo 0))
  let _ ← round (prims E) q (fun _ => .inl (order (prims E) table {0} 1)) (among (· = newNo 0))
  let _ ← send (.greetings (marked (In q) fun _ => 0) (marked (q.Keyed (newNo 0)) fun _ => 0))
  let _ ← send (.points (marked (fun j => j ∈ q.signers ∧ ¬ (newNo 0).party ∈ low 1) fun _ => (x + 1, 0))
    (marked (fun k => q.Old k ∧ k ≠ newNo 0) fun _ => 0))
  let _ ← send (.bytes (marked (·.val < 1) fun _ => 0))
  let _ ← send (.tags (marked (fun k => q.New k ∧ k ≠ newNo 0) fun _ => 0))
  let _ ← send (.lists (marked (·.val < 1) fun _ => 0))
/-- All halves are 1, and all weights are 0. -/
def answers : (z : Oracles) → z.Ans
  | .inl (.halvesOk _) => 1 | .inl z => z.dist.support_nonempty.some | .inr _ => fun _ _ => 128
theorem list_zero (table x) : listOf table 0 (x, 0) = 0 := funext fun _ => by simp [listOf]
attribute [local irreducible] rings each whenever listOf shares
theorem plays_cheat (k κ a) : Plays answers (cheat κ.table (shares κ a 0)) (start (prims E) {(0, 0)} k κ a) fun y =>
    (∀ s, y.2.log.Corrupt s ↔ s = (0, 0)) ∧ y.2.log.pub.1 = κ.table ∧ share (prims E) y.2 (0, 0) = some (shares κ a 0) ∧
      share (prims E) y.2 (1, 0) = some (shares κ a 0 + 1) := by
  let q := request (prims E) κ.table {0} 1
  let c := cores (prims E) k.1 κ.table (shares κ a) (1, 0)
  have inj : Injective q.seat := seat_inj (show (0 : line.Place) ≠ 1 by decide)
  have seat : q.seat (newNo 0) = (1, 0) := seat_new 0
  have new : q.New (newNo 0) := new_iff.2 Nat.one_pos
  let At (w : Conf (prims E)) (x : Stage line) : Prop := (∃ ρ, w.state (1, 0) = (c.put 0 x, ρ, k.1)) ∧
    w.state (q.seat (oldNo 0)) = (start (prims E) {(0, 0)} k κ a).state (q.seat (oldNo 0))
  have good (b) (e : b = newNo 0) : q.seat b ∉ ({(0, 0)} : Finset (Seat line)) := by rw [e, seat]; decide
  have ne : ¬ oldNo 0 = newNo 0 := by decide
  have step {β : Type} {w : Conf (prims E)} {n x y} {f : _ → Player (prims E) β} {P} (Q : Core E line → Prop)
      (sh : Shape (κ.table, k.1) {(0, 0)} n (fun _ => True) w.log) (small : n ≤ 2 ^ 20) (h : At w x)
      (spec : ∀ ρ, Acts (prims E) answers k.1 0 (advance (c.put 0 x) 0 y) ρ fun z => Q z.1.2)
      (rest : ∀ r w', Shape (κ.table, k.1) {(0, 0)} (n + 256) (fun _ => True) (Config.log w') → (∃ c' ρ, w'.state (1, 0) = (c', ρ, k.1) ∧ Q c') →
        w'.state (q.seat (oldNo 0)) = (start (prims E) {(0, 0)} k κ a).state (q.seat (oldNo 0)) → Plays answers (f r) w' P) :
      Plays answers (round (prims E) q (fun _ => .inr (.inr y)) (among (· = newNo 0)) >>= f) w P := by
    refine Plays.bind (round_all (x := fun _ => .inr (.inr y)) (Q := fun _ z => z.2.2.2 = k.1 ∧ Q z.2.1) inj sh small good
      (fun _ u => by cases u) (fun _ => id) (fun _ _ _ => trivial) (fun _ _ u => by cases u) ?_) ?_
    · rintro _ rfl
      obtain ⟨ρ, e⟩ := h.1
      rw [seat, e]
      exact Acts.next (spec ρ) fun _ u => ⟨rfl, u⟩
    · rintro ⟨r, w'⟩ ⟨sh', yes, no, -⟩
      obtain ⟨_, -, ⟨e, u⟩, -⟩ := yes _ rfl
      rw [seat] at e u
      exact rest r w' sh' ⟨_, (w'.state (1, 0)).2.1, Prod.ext rfl (Prod.ext rfl e), u⟩ ((no _ ne).2.trans h.2)
  have put {x y} {p : Steps E line Key (Reply Key × Core E line)} {ρ o} (h : Gets (prims E) answers k.1 0 p ρ (o, (c.put 0 x).put 0 y)) :
      Acts (prims E) answers k.1 0 p ρ fun z => z.1.2 = c.put 0 y := Sure.mono h (by rintro _ rfl; exact Scene.put_put ..)
  unfold cheat
  refine Plays.bind (round_all (x := fun _ => .inl (order (prims E) κ.table {0} 1)) (cmd' := fun _ => True) (Q := fun _ z => ∃ u, z.2.2.2 = k.1 ∧
    z.2.1 = c.put 0 (.greeted ⟨q, newNo 0, u⟩ 0 0)) inj (shape_start k κ a) (by omega) good (fun _ _ _ => id) nofun
    (fun _ _ _ => trivial) (fun _ _ u => by cases u) ?_) ?_
  · rintro _ rfl
    rw [seat]
    have act : action (CT := Key) c (.inl (order (prims E) κ.table {0} 1)) = some (.start q) := if_pos ⟨rfl, rfl⟩
    show Acts (prims E) answers k.1 0 (c.step 0 _) _ _
    simp only [Core.step, act]
    rw [if_pos ⟨fun j m => mem_singleton.1 m ▸ Nat.one_pos, le_rfl, Nat.one_pos⟩, show c.role q = some (newNo 0) from
      (if_neg fun u => Fin.zero_ne_one u.1.symm).trans (if_pos ⟨rfl, Nat.one_pos, rfl⟩)]
    exact Acts.next (acts_greet q _) fun y ⟨u, e, _⟩ => ⟨u, rfl, congrArg Prod.snd e⟩
  rintro ⟨_, w⟩ ⟨sh, yes, no, -⟩
  obtain ⟨_, -, ⟨u, e, e'⟩, -⟩ := yes _ rfl
  rw [seat] at e e'
  let o : Role line := ⟨q, newNo 0, u⟩
  refine step (x := .greeted o 0 0) (· = c.put 0 (.joined o 0)) sh (by omega) ⟨⟨(w.state (1, 0)).2.1, Prod.ext e' (Prod.ext rfl e)⟩, (no _ ne).2⟩
    (fun ρ => ?_) ?_
  · simp only [advance, Scene.put_run]
    rw [if_pos ⟨on_marked, marked_pos (.inr new), on_marked⟩]
    exact (gets_hash _).next (Acts.next (P := fun _ => True) (sure_all _ fun _ => trivial) fun _ _ =>
      gets_tags.last (Scene.put_put ..))
  rintro - w sh ⟨_, ρ, e, rfl⟩ old
  refine step (· = c.put 0 (.added o 0 (shares κ a 0 + 1, 0) 0)) sh (by omega) ⟨⟨ρ, e⟩, old⟩
    (fun ρ => put (x := .joined o 0) (o := .bytes 0) ?_) ?_
  · have := acts_add (F := prims E) (g := answers) (ek := k.1) (i := 0) (ρ := ρ) (Scene.put_run c (.joined o 0)) new.1
      (x := marked (fun j => j ∈ q.signers ∧ ¬ (newNo 0).party ∈ low 1) fun _ => (shares κ a 0 + 1, 0)) on_marked
    have far : ¬ (newNo 0).party ∈ low 1 := by decide
    dsimp only at this
    rw [show o.q.signers = {0} from rfl, sum_singleton, if_neg far, marked_pos ⟨mem_singleton_self _, far⟩] at this
    have str (pad) : streamAt (prims E) ρ 0 o.me (oldNo 0) 0 pad = 0 := rfl
    rw [str, sub_zero, Option.getD_some] at this
    exact this
  rintro - w sh ⟨_, ρ, e, rfl⟩ old
  refine step (· = c.put 0 (.weighed o 0 0 (shares κ a 0 + 1, 0) 0)) sh (by omega) ⟨⟨ρ, e⟩, old⟩
    (fun ρ => Sure.mono (acts_weigh (Scene.put_run ..) on_marked (marked_pos new.2)) ?_) ?_
  · rintro _ rfl
    exact (Scene.put_put ..).trans (congrArg (fun y => c.put 0 (.weighed o 0 0 _ y)) (funext₂ fun _ _ => sub_self (128 : ℤ)))
  rintro - w sh ⟨_, ρ, e, rfl⟩ old
  have zero := list_zero κ.table (shares κ a 0 + 1)
  refine step (· = c.put 0 (.listed o 0 0 (shares κ a 0 + 1) 0)) sh (by omega) ⟨⟨ρ, e⟩, old⟩
    (fun ρ => Sure.mono (acts_list (Scene.put_run ..)) ?_) ?_
  · rintro _ rfl
    exact (Scene.put_put ..).trans (congrArg (fun y => c.put 0 (.listed o 0 0 _ y)) zero)
  rintro - w sh ⟨_, ρ, e, rfl⟩ old
  have none (j : Party) : (marked (·.val < 1) (fun _ => (0 : Values)) j).getD 0 = 0 := by unfold marked; split_ifs <;> rfl
  refine step (fun c' => c'.held.map (·.secrets.share) = some (shares κ a 0 + 1)) sh (by omega) ⟨⟨ρ, e⟩, old⟩
    (fun ρ => Sure.mono (acts_store (Scene.put_run ..) ⟨on_marked, marked_pos new.2, ?_, rfl⟩) fun _ v => v.2.1) ?_
  · rw [funext none]
    exact ((low_const (M := Values) Nat.one_pos 0).passes le_rfl (Nat.le_add_left 1 127) (fun _ _ => rfl) fun _ => by simp)
  rintro - w sh ⟨_, ρ, e, v⟩ old
  refine ⟨fun s => (sh.corrupt s).trans mem_singleton, congrArg (·.1) sh.pub, ?_, by unfold share; rw [e]; exact v⟩
  unfold share
  rw [show ((0, 0) : Seat line) = q.seat (oldNo 0) from (seat_old (q := q) 0).symm, old, seat_old]
  rfl
theorem forks : Forks := fun E => by
  refine ⟨line, toy, prims E, {(0, 0)}, fun y => (fun _ => ⟨⟨y.1.1.pk, committee 0⟩, [], ⟨[], 0, fun _ => false⟩⟩) <$>
    cheat y.1.1 (((y.2 (0, 0)).bind (Core.held ·.1)).elim 0 (·.secrets.share)), fun _ => ⟨Nat.one_pos, le_rfl, Nat.le_add_left 1 127⟩,
    chance_pos (g := answers) _ (fun z => ?_) (Sure.may ?_)⟩
  · rcases z with z | z
    exacts [law_full (fun z => answers (.inl z)) z, PMF.mem_support_uniformOfFintype _]
  rw [game_eq]
  refine sure_skip fun k => Sure.bind (P := fun κ : Keys => κ.table.halvesOk = 1) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
    fun κ one a _ => (sure_bind (p := Prog.serve _ _ _)).2 (Plays.map ?_)
  simp only [shown, mem_singleton, if_true]
  refine Sure.mono (plays_cheat k κ a) ?_
  rintro ⟨_, w⟩ ⟨bad, pub, old, new⟩
  obtain ⟨st, held, e⟩ := Option.map_eq_some_iff.1 new
  refine ⟨fun i φ => ⟨0, by rw [pub]; simp [zeroRow, one]⟩, 1, st.secrets.handle, fun i v _ => ?_, {0}, by decide, fun i m => ?_, ?_⟩
  · obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 v)
    exact ⟨st, held, rfl⟩
  · obtain rfl := mem_singleton.1 m
    exact ⟨Nat.one_pos, fun u => absurd ((bad _).1 u) (by decide)⟩
  · obtain ⟨st', held', e'⟩ := Option.map_eq_some_iff.1 old
    have first : ({j | j.val < line.t 0} : Finset Party) = {0} := by decide
    have one (r) {s : State E} (h : (Core.held (w.state (r, 0)).1) = some s) : opened (fun s => (w.state s).1) r {0} = s.secrets.share := by
      simp only [opened, sum_singleton, lagrange, erase_singleton, prod_empty]
      exact (one_smul ZQ _).trans (congrArg (Option.elim · 0 (·.secrets.share)) h)
    rw [first, one 1 held, one 0 held', e, e']
    intro u
    have := congrArg (coefficients · 0) (add_eq_left.1 u)
    have no : (1 : ZQ) ≠ 0 := by decide +kernel
    exact no (Proof.Actual.coef_one.symm.trans (this.trans (congrFun (map_zero coefficients) 0)))
end Graupel.Reshare.Control
