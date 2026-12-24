import Graupel.Moves.Proof.OuterTop
import Graupel.Moves.Proof.RareTurn
import Graupel.Moves.Proof.UntilDoors
import Graupel.Moves.Quantum.Proof.EdgeBase
/-! # Across resharing, with calls in superposition: from the real game to the players over stores that hide no name -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Edge
open Classical Finset Common Common.Threshold Common.Hop Graupel.Reshare.Moves.Outside
open Function hiding eval
open Common (Game avg avg_pure)
open Graupel.Falls.Mirror (pure_le)
open Graupel.Proof.Text (via_twice)
open Graupel.Tamper.Release (Opens)
variable {E : Evaluator} {L : Line} {kem : Kem} {Z Z' α : Type} {R : Z → Type} {R' : Z' → Type} (F : Prims E L kem.CT)
attribute [local irreducible] Tamper.Short rings

/-! ## Stores with real keys -/
/-- All keys read one table. -/
abbrev shared (rd : Key → (x : PrfIn kem.CT) → Prog Z R x.Ans) : Means L kem R := means rd fun _ _ => rd
/-- The parts of the state that the replies and the verdict read. -/
def gist (v : Vault L kem) := (v.keys, v.ring, v.start, v.fallen, records (E := E) v.log)
theorem gist_iff {v w : Vault L kem} : gist (E := E) v = gist w ↔ v.keys = w.keys ∧ v.ring = w.ring ∧ v.start = w.start ∧
    v.fallen = w.fallen ∧ records (E := E) v.log = records w.log := by simp only [gist, Prod.mk.injEq]
variable (g : (z : Z) → R z) (g' : (z : Z') → R' z) {rd : Key → (x : PrfIn kem.CT) → Prog Z R x.Ans}
  {rd' : Key → (x : PrfIn kem.CT) → Prog Z' R' x.Ans} {s : Seat L} {ek : Seat L → kem.EK}
theorem peek_eq (v : Vault L kem) (k x) : v.peek (shared rd) k x = rd k x := by unfold Vault.peek; cases v.shown k x <;> rfl
theorem ask_eq (v : Vault L kem) (k x) : v.ask (shared rd) k x = (·, v.note (.asked k x)) <$> rd k x := congrArg _ (peek_eq v k x)
theorem eval_read (v : Vault L kem) (u k x) : ∃ n, eval g (supply (shared rd) s ek (.prf u k x) v) = (eval g (rd k x), v.more n) ∧
    gist (E := E) (v.more n) = gist v := by
  simp only [supply, Vault.read, ask_eq]
  split
  · split_ifs <;> simp only [eval_map]
    exacts [⟨[], rfl, rfl⟩, ⟨[_], rfl, rfl⟩, ⟨[_, _], rfl, rfl⟩]
  · simp only [eval_map]; exact ⟨[_], rfl, rfl⟩
/-- Equal results, states with one gist, and a log on the right that has grown from l. -/
def Alike (l : List (Event L kem.CT)) (a b : α × Vault L kem) : Prop := a.1 = b.1 ∧ gist (E := E) a.2 = gist b.2 ∧ l <:+ b.2.log
variable (e : ∀ k x, eval g (rd k x) = eval g' (rd' k x))
include e
theorem needs_alike (p : Prog (Need L kem.CT) Need.Ans α) : ∀ v w : Vault L kem, gist (E := E) v = gist w →
    Alike (E := E) w.log (eval g (p.serve (supply (shared rd) s ek) v)) (eval g' (p.serve (supply (shared rd') s ek) w)) := by
  induction p with
  | ret a => exact fun _ _ h => ⟨rfl, h, List.suffix_rfl⟩
  | draw q k ih => exact ih _
  | ask x k ih =>
    intro v w h
    suffices Alike (E := E) w.log (eval g (supply (shared rd) s ek x v)) (eval g' (supply (shared rd') s ek x w)) by
      have u := ih (eval g' (supply (shared rd') s ek x w)).1 _ _ this.2.1
      refine (eval_bind g (supply _ s ek x v) _).symm ▸ (eval_bind g' (supply _ s ek x w) _).symm ▸ ?_
      rw [this.1]; exact ⟨u.1, u.2.1, this.2.2.trans u.2.2⟩
    obtain ⟨h1, h2, -, h4, -⟩ := gist_iff.1 h
    rcases x with ⟨u, κ, x⟩ | ⟨d, u⟩ | c
    · obtain ⟨n, a, b⟩ := eval_read (E := E) (rd := rd) (s := s) (ek := ek) g v u κ x
      obtain ⟨n', a', b'⟩ := eval_read (E := E) (rd := rd') (s := s) (ek := ek) g' w u κ x
      rw [a, a']; exact ⟨e κ x, b.trans (h.trans b'.symm), List.suffix_append ..⟩
    · exact ⟨by simp only [supply, eval_pure, means, h1, h4], h, List.suffix_cons ..⟩
    · exact ⟨congrArg (fun r : Seat L → Ring kem => kem.decaps (r s).dk c) h2, h, List.suffix_rfl⟩
theorem stores_alike (x) {v w : Vault L kem} (h : gist (E := E) v = gist w) :
    Alike (E := E) w.log (eval g (stores F (shared rd) x v)) (eval g' (stores F (shared rd') x w)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := gist_iff.1 h
  rcases x with ⟨s, ek, x⟩ | ⟨k, x⟩ | ⟨s, _⟩ | _ | _
  · have after (v v' : Vault L kem) (r) : gist (E := E) (v.after v' s r x) = (v'.keys, update v'.ring s r, v'.start, v'.fallen,
        records (((Vault.first v'.keys v'.ring).after (.first v'.keys v'.ring) s r x).log) ++ records v'.log) := by
      cases x <;> simp only [Vault.after] <;> (repeat' split) <;> rfl
    obtain ⟨a, b, c⟩ := needs_alike g g' e (s := s) (ek := ek) (store F s.2 x (w.ring s)) v w h
    obtain ⟨q, d⟩ := after_log (v := w) (w := (eval g' ((store F s.2 x (w.ring s)).serve (supply (shared rd') s ek) w)).2) (s := s) (x := x)
      (eval g' ((store F s.2 x (w.ring s)).serve (supply (shared rd') s ek) w)).1.2
    simp only [stores, eval_map, h2]
    exact ⟨(congrArg Prod.fst a :), by simp only [after, a, gist_iff.1 b], d ▸ c.trans (List.suffix_append ..)⟩
  · simp only [stores, ask_eq, eval_map]; exact ⟨e k x, h, List.suffix_cons ..⟩
  · simp only [stores, eval_pure, Alike, gist, h3, h4]
    cases v.origin s <;> cases w.origin s <;> simp [Vault.note, records, *] <;> exact h5
  · exact ⟨rfl, h, List.suffix_rfl⟩
  · exact ⟨rfl, by simp only [stores, eval_pure, gist, h1, h3, h4, h5], List.suffix_rfl⟩
omit e
theorem noDraw_stores (n : ∀ k x, NoDraw (rd k x)) (x) (v : Vault L kem) : NoDraw (stores F (shared rd) x v) := by
  cases x
  case key =>
    refine noDraw_map _ (noDraw_serve (noDraw_store ..) (fun x v => ?_) _)
    cases x
    case prf =>
      simp only [supply, Vault.read, ask_eq]
      split <;> (try split_ifs) <;> first | exact noDraw_map _ (n ..) | exact noDraw_map _ (noDraw_map _ (n ..))
    all_goals trivial
  case ask => rw [stores, ask_eq]; exact noDraw_map _ (n ..)
  all_goals trivial
/-- The events in a ledger. -/
def events (l : List (Mark L kem.CT)) : List (Event L kem.CT) := l.filterMap fun | .event y => some y | _ => none
theorem events_ledger {l} {v w : Vault L kem} {x y} (h : events l = v.log) (u : v.log <:+ w.log) : events (ledger F l v w x y) = w.log := by
  obtain ⟨n, u⟩ := u
  have none {n : List (Mark L kem.CT)} (h : ∀ z, .event z ∉ n) : events n = [] :=
    List.filterMap_eq_nil_iff.2 fun a m => by split; exacts [absurd m (h _), rfl]
  have a : events (noted F v w x y) = [] := none fun z m => by
    unfold noted at m; split at m <;> (try split_ifs at m) <;> simp at m
  have b : events (warned l v x) = [] := none fun z m => warned_quiet x _ m
  rw [ledger_eq F u.symm, ← u, ← h]
  simp only [events, List.filterMap_append] at a b ⊢
  simp [a, b, List.filterMap_map]
theorem upTo_zero : upTo (L := L) (kem := kem) (Shut 0) call = shared fun k x => call (Spot.own (.inl (.inl k, x))) := by
  have no (h : Label L kem.CT) : ¬ Shut 0 h := by unfold Shut; split <;> omega
  simp only [upTo, no, if_false]; rfl
/-- With no name hidden, these are the real stores. -/
theorem honest_le (B : Opener' L kem) :
    (honest F).chance (fun i => (B i).via down) ≤ (level F 0 fun b l => b ∧ Single F l).chance B := by
  let e (z : Key × PrfIn kem.CT) : Spot L kem.CT := .own (.inl (.inl z.1, z.2))
  let r (z : Key × PrfIn kem.CT) : Prog (Spot L kem.CT) Spot.Ans z.2.Ans := id <$> call (e z)
  have one : (honest F).chance (fun i => (B i).via down) = (Game.on (fun z : Key × PrfIn kem.CT => z.2.dist)
      (raise ((fun k => (k.1, Vault.first k.1 k.2)) <$> closed (rings L kem)))
      (fun x v => (down x).serve (fun x v => raise (stores F Outside.plain x v)) v)
      fun b v => pure (b && (twins F (records v.log)).isNone)).chance B := by
    rw [chance_eq, chance_on]
    simp only [Game.play, play, Graupel.Proof.Text.serve_via]; rfl
  rw [one, ← on_via (ν := fun z => z.2.dist) r
    (tables.1 _ _ _ _ _ _ Spot.law e (fun _ => id) · (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl) fun _ => PMF.map_id _), level, upTo_zero]
  refine on_le Spot.law (fun _ v s => gist (E := E) v = gist s.1 ∧ events s.2 = s.1.log) (fun G Φ Φ' le => ?_) (fun G x v s Φ Φ' h le => ?_)
    (fun G b v s h => ?_) B
  · have : (raise (closed (rings L kem))).via r = closed (rings L kem) := by
      simp only [raise, closed, via_twice]
      exact congrArg (Prog.via · _) (funext fun e => e.elim)
    rw [raise_map, Hop.via_map, this, fixed_map, fixed_map, avg_map, avg_map]
    exact avg_le_avg fun k _ => le _ _ _ ⟨rfl, rfl⟩
  · have left (x) : fixed G (((call x : Prog _ Door.Reply _).serve (fun x v => raise (stores F Outside.plain x v)) v).via r) =
        .pure (eval (fun | .inl z => z.elim | .inr z => G (e z)) (stores F Outside.plain x v)) := by
      rw [serve_call, raise, via_twice, fixed_eval G (noDraw_via ?_ ?_), eval_via]
      · congr 2; funext z; rcases z with z | z; exacts [z.elim, rfl]
      · exact noDraw_stores F (by exact fun _ _ _ => trivial) x v
      · rintro (z | z); exacts [z.elim, fun _ => trivial]
    have alike (x) := stores_alike F (fun | .inl z => z.elim | .inr z => G (e z)) G (rd := fun k x => call (R := Two Nothing (Cells kem.CT)) (.inr (k, x)))
      (rd' := fun k x => call (e (k, x))) (fun _ _ => rfl) x h.1
    rcases x with x | z <;> erw [left, avg_pure]
    · rw [fixed_map, fixed_eval G (noDraw_stores F (by exact fun _ _ _ => trivial) ..), PMF.pure_map, avg_pure]
      obtain ⟨a, b, c⟩ := alike x
      exact le_of_le_of_eq (le _ _ (_, _) ⟨b, events_ledger F h.2 c⟩) (congrArg (fun y => Φ' (y, _, ledger F _ _ _ x _)) a)
    · simp only [peek_eq]
      exact (le_of_eq_of_le (congrArg Φ (by rw [Outside.plain, stores, ask_eq]; rfl)) (le _ (v.note (.asked z.1 z.2)) s h)).trans_eq
        (avg_pure ..).symm
  · refine le_of_eq_of_le (congrArg (PMF.pure · true) (Bool.decide_eq_true.symm)) (pure_le (i := inferInstance) fun u => ?_)
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 u
    exact ⟨a, (congrArg (twins F) ((congrArg records h.2).trans (gist_iff.1 h.1).2.2.2.2.symm)).trans
      (Option.isNone_iff_eq_none.1 b)⟩

/-! ## The three rare events -/
set_option exponentiation.threshold 600 in
theorem outer : Outer := fun S _ _ _ F A v M rel _ gains b => by
  let pass (κ : Keys) := decide (Short κ)
  have s₁ := event_split F A Opens (P := Forged F (Outside.Unsigned F rel)) (P₁ := fun f s r => Forged F (Outside.Unsigned F rel) f s r ∧ r.2.1 ∉ r.2.2)
    (P₂ := fun _ _ r => r.2.1 ∈ r.2.2) fun _ _ _ h => by tauto
  have s₂ := result_split F Opens pass A (P := fun f t r => Good F pass (Outside.Unsigned F rel) f t r ∨ Outside.Won F t)
    (P₁ := fun f t r => Good F pass (Outside.Unsigned F rel) f t r ∧ ¬ Twinned F t) (P₂ := fun _ t _ => Twinned F t ∨ ¬ Unrepeated F t)
    fun _ _ _ h => h.elim (fun h => by tauto) fun h => .inr (won_cases F h)
  have s₃ := result_split F Opens pass A (P := fun _ t _ => Twinned F t ∨ ¬ Unrepeated F t) fun _ _ _ h => h
  have := forging_le F rel A
  have := sim_le F Opens pass A (Outside.Unsigned F rel)
  have := good_le F rel A
  have := collision_le F Opens pass A
  have := strings_le F Opens pass A
  have : (event F S Opens fun _ _ r => r.2.1 ∈ r.2.2).chance A ≤ v.collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 512) :=
    (twin_logged F Opens A).trans ((((collides _ _ _ _ (twin F S Opens) (isOracle F) watch A).2 v 1 (2 ^ 15 * (M + 2)) (profile F S Opens)
      gains).1 _ marks (1 / 2 ^ 512) (by positivity) (spread F S Opens)).1
      ((owns _ _ _ _ _ _ _ _ (twin F S Opens) (isOracle F) (onSide watch) A M b).2.1 _ _ (budget F S Opens M)))
  have : (honest F).chance ((Moves.checked F S rel).run A) ≤ _ :=
    le_of_eq_of_le (congrArg _ (funext fun i => (run_down F S _ _ _ _ A i).symm)) (honest_le F ((checked F S rel).run A))
  linarith
end Graupel.Reshare.Moves.Steady.Edge
