import Quantum.Witness.HideMore
import Common.OracleGames.Proof.WholeTop
import Common.Prog
import Common.Oracle
/-! # Controls for HideBy: relays with one call, with two calls and with a call of their own -/
noncomputable section
namespace Quantum.Hiding.Wit
open Classical Common Finset
variable {G X α β : Type} {RG : G → Type}

theorem fixed_map (g : (x : G) → RG x) (f : α → β) (p : Prog G RG α) : fixed g (f <$> p) = (fixed g p).map f :=
  fixed_bind' g p _
/-- The answers g, beside no side oracle. -/
def alone (g : (x : G) → RG x) : (c : G ⊕ Empty) → Two RG (fun _ : Empty => Unit) c | .inl x => g x | .inr e => e.elim
theorem fixed_keeps (g : (x : G) → RG x) (ν) (p : Prog (G ⊕ Empty) (Two RG fun _ => Unit) α) (T) :
    fixed g (Prod.fst <$> p.serve (keeps ν) T) = fixed (alone g) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask c k ih =>
    cases c with
    | inl x => exact ih _
    | inr e => exact e.elim
abbrev Game (X : Type) := Hide.Call.Reply (fun _ : Unit => Bool) fun _ : X => Bool
/-- The relay with no state that answers x by f x. -/
def relay (f : Option (Fin 4) → Prog (Hide.Call Unit X ⊕ Empty) (Two (Game X) fun _ => Unit) Bool) :
    Relay (fun _ : Option (Fin 4) => Bool) (Game X) :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun x s => (·, s) <$> f x⟩
variable {f : Option (Fin 4) → Prog (Hide.Call Unit X ⊕ Empty) (Two (Game X) fun _ => Unit) Bool}
theorem fixed_run (g : (c : Hide.Call Unit X) → Game X c) (v : Option (Fin 4) → Bool) (hv : ∀ x, fixed (alone g) (f x) = .pure (v x))
    (p : Prog (Option (Fin 4)) (fun _ => Bool) α) : fixed g ((relay f).run p) = fixed v p := by
  refine (fixed_keeps g _ (Prod.fst <$> p.serve (fun x (s : Unit) => (·, s) <$> f x) ()) _).trans ?_
  rw [fixed_map, fixed_serve, fixed_eq_lawWith v]
  congr 2
  funext x t
  exact (fixed_map _ _ _).trans (by rw [hv, PMF.pure_map])
theorem own_quiet {c} (h : f none = .ret false) (p : Prog (Option (Fin 4)) (fun _ => Bool) α) :
    Law.Own Option.isSome c (relay f).answer p () 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih =>
    cases x with
    | some x => exact (if_pos rfl).mpr ih
    | none =>
      refine (if_neg (by simp)).mpr ?_
      show Law.Spends _ ((·, ()) <$> f none) _ _
      rw [h]; exact ih _
/-- The adversary of four inputs. -/
def four : Attacker Unit (Option (Fin 4)) (fun _ => Bool) Bool := probe (M := 4) (fun x => single (some x)) (· = 1)
theorem four_value (v : Option (Fin 4) → Bool) (b : Bool) (s : Fin 4) (h : ∀ x, v (some x) = (b && decide (x = s))) :
    (fixed v (four.shadow ()) true).toReal = if b then 3 / 4 else 0 := by
  rw [four, probe_value v b s _ fun x => by rw [law_single, h]]
  cases b <;> norm_num
theorem chance_run {M : ℕ} [NeZero M] (mark : Bool → Fin M → X → Bool) (b : Bool) (v : Fin M → Option (Fin 4) → Bool)
    (hv : ∀ s x, fixed (alone (ans mark b s)) (f x) = .pure (v s x)) (p : Prog (Option (Fin 4)) (fun _ => Bool) Bool) :
    Hide.chance (host Unit mark) b ((relay f).run p) (fun r _ => pure r) = (∑ s, (fixed (v s) p true).toReal) / M := by
  have i (q : PMF Bool) : q.map (fun x => x) = q := PMF.map_id q
  refine (chance_host mark b (fun r _ => r) _).trans ?_
  simp only [i, fixed_run _ _ (hv _)]
def once : Option (Fin 4) → Prog (Hide.Call Unit (Fin 8) ⊕ Empty) (Two (Game (Fin 8)) fun _ => Unit) Bool
  | none => .ret false
  | some x => .ask (.inl (.ask (low x))) .ret
def both : Option (Fin 4) → Prog (Hide.Call Unit (Fin 8) ⊕ Empty) (Two (Game (Fin 8)) fun _ => Unit) Bool
  | none => .ret false
  | some x => .ask (.inl (.ask (low x))) fun r => .ask (.inl (.ask (high x))) fun r' => .ret (r != r')
def looks : Option (Fin 4) → Prog (Hide.Call Unit Unit ⊕ Empty) (Two (Game Unit) fun _ => Unit) Bool
  | none => .ask (.inl (.look ())) .ret
  | some _ => .ret false
theorem low_marks : ∀ (b : Bool) (s : Fin 8) (x : Fin 4),
    spot 8 b s (low x) = ((b && decide (s = low (half s))) && decide (x = half s)) := by unfold spot; decide
theorem once_chance (b : Bool) :
    Hide.chance (host Unit (spot 8)) b ((relay once).run (four.shadow ())) (fun r _ => pure r) = if b then 3 / 8 else 0 := by
  rw [chance_run (spot 8) b (fun s x => x.elim false fun x => spot 8 b s (low x)) fun s x => by cases x <;> rfl]
  have e (s : Fin 8) := four_value (fun x => x.elim false fun x => spot 8 b s (low x)) _ (half s) (low_marks b s)
  simp only [e]
  have l : ∀ s : Fin 8, s = low (half s) ↔ s.1 % 2 = 0 := by decide
  cases b <;> simp [l, Fin.sum_univ_eight]
  norm_num
theorem both_chance (b : Bool) :
    Hide.chance (host Unit (spot 8)) b ((relay both).run (four.shadow ())) (fun r _ => pure r) = if b then 3 / 4 else 0 := by
  rw [chance_run (spot 8) b (fun s x => x.elim false fun x => spot 8 b s (low x) != spot 8 b s (high x)) fun s x => by cases x <;> rfl]
  have e (s : Fin 8) := four_value (fun x => x.elim false fun x => spot 8 b s (low x) != spot 8 b s (high x)) _ (half s) (pair_marks b s)
  simp only [e]
  cases b <;> simp
/-- The adversary that sends one message and gives the answer. -/
def sender : Attacker Unit (Option (Fin 4)) (fun _ => Bool) Bool := ⟨regs 1, vec (flat 1), fun _ => .ask none .ret⟩
theorem looks_chance (b : Bool) :
    Hide.chance (host Unit (flag true)) b ((relay looks).run (sender.shadow ())) (fun r _ => pure r) = if b then 1 / 8 else 0 := by
  rw [chance_run (flag true) b (fun s x => x.elim (flag true b s ()) fun _ => false) fun s x => by cases x <;> rfl]
  exact (sum_flag true b).trans (by cases b <;> rfl)
theorem needsRelays : NeedsRelays := by
  have hid : Hide.Hidden (host Unit (spot 8)) (1 / 8) := by simpa using spot_hidden (M := 8) Unit
  refine ⟨_, _, four, Option.isSome, fun _ r => if r then (1 : ZMod 2) else 0, probe_meets fun x => ⟨some x, rfl, rfl⟩,
    fun r => ?_, fun r => ?_, sender, ⟨mass_flat, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun r => ?_⟩
  · have := r Unit (Fin 8) _ _ (relay once) (fits_of_own _ (fun
      | some x, _, _ => ⟨once (some x), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩) (own_quiet rfl _)) _ _ _ (fun r _ => pure r)
      (host_ok _) hid
    rw [once_chance, once_chance] at this
    refine not_near le_rfl ?_ this
    simp only [Bool.false_eq_true, if_false, if_true, zero_add, add_zero]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  · have := r Unit (Fin 8) _ _ (relay both) (fits_of_own _ (fun
      | some x, _, _ => ⟨both (some x), ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩, rfl⟩) (own_quiet rfl _)) _ _ _
      (fun r _ => pure r) (host_ok _) hid
    rw [both_chance, both_chance] at this
    refine not_near (by positivity) ?_ this
    simp only [Bool.false_eq_true, if_false, if_true, add_zero, Real.sqrt_zero, zero_add]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · have := r Unit Unit _ _ (relay looks) (fits_of_own _ (fun | some x, _, _ => ⟨.ret false, trivial, rfl⟩)
      ((if_neg (by simp)).mpr ⟨le_rfl, fun _ => trivial⟩)) _ _ _ (fun r _ => pure r) (host_ok _) (flag_hidden _ true)
    rw [looks_chance, looks_chance] at this
    exact not_near le_rfl (by norm_num) this
theorem witnesses : Gains ∧ GainsBack ∧ NeedsDepth ∧ NeedsTerm ∧ NeedsStems ∧ NeedsRelays ∧ SearchGains :=
  ⟨gains, gainsBack, needsDepth, needsTerm, needsStems, needsRelays, searchGains⟩
end Quantum.Hiding.Wit
