import Quantum.Witness.MoreFixed
import Quantum.Statement.Built
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The controls for Shadow and Unroll, and the witnesses with relays -/
noncomputable section
namespace Quantum.More
open Classical Common Matrix
variable {Q α β : Type} {R : Q → Type} {S : Regs}

theorem needsPointwise : NeedsPointwise := by
  refine ⟨fun h => ?_, ⟨mass_point _, fun _ => ⟨fun _ => plain_one _ rfl, (Finset.card_fin 1).le, le_rfl, le_rfl, fun _ => trivial⟩⟩,
    fun _ _ h => Bool.noConfusion h,
    ⟨mass_point _, fun _ => ⟨fun _ => trivial, (Finset.card_fin 1).le, le_rfl, le_rfl, fun _ => trivial⟩⟩,
    fun _ h => Bool.noConfusion ((h.2 ()).1 ()).1⟩
  have e := h Unit (fun x => x.elim) ()
  have l : noting.run (noted.shadow ()) = .ret true :=
    (congrArg noting.run (layer_unit _ _ _ _)).trans rfl
  have r : (noted.under noting).shadow () = .ret false := (layer_unit _ _ _ _).trans rfl
  rw [l, r] at e
  have := congrArg (· (true, ())) e
  simp [lawWith, aside, Prog.serve, Functor.map, Prog.bind] at this

/-- The host that answers b and adds c to its state at each call. -/
def counts (b : Bool) (c : ℕ) (_ : Unit) (n : ℕ) : PMF (Bool × ℕ) := .pure (b, n + c)
theorem counts_each (b c) {m : ℕ} {F : Fin m → Prog Unit (Bits _) β} {v : Bool → β}
    (hF : ∀ i, F i = .ask () fun r => .ret (v r)) (n : ℕ) :
    lawWith (counts b c) (each m F) n = .pure (fun _ => v b, n + m * c) := by
  induction m generalizing n with
  | zero => exact congrArg PMF.pure (Prod.ext (funext fun i => i.elim0) (by simp))
  | succ m ih =>
    show lawWith _ ((F 0).bind fun a => (each m fun i => F i.succ).bind fun w => .ret (Fin.cons a w : Fin (m + 1) → β)) n = _
    rw [hF 0]
    refine (PMF.pure_bind _ _).trans ((lawWith_bind (each m fun i => F i.succ) _ (n + c)).trans ?_)
    rw [ih (F := fun i => F i.succ) fun i => hF _, PMF.pure_bind]
    exact congrArg PMF.pure (Prod.ext (funext fun i => by cases i using Fin.cases <;> rfl) (by simp; ring))
/-- A tree of the usual model with no classical call cannot see b, if it has no slot or if its code forgets b. -/
theorem blind {t : Tree S Unit (Bits _) α} {v : Bool → S.V} {q d : ℕ} (c : ℕ) (ht : t.Caps all (Once all fun _ => v) q d 0)
    (h : q = 0 ∨ v true = v false) (ψ n) :
    lawWith (counts true c) (t.shadow ψ) n = lawWith (counts false c) (t.shadow ψ) n := by
  induction t generalizing q d ψ n with
  | ret a => rfl
  | draw p k ih => exact bind_congr_on fun b hb => ih b (ht b hb) h ψ n
  | ask x k ih => exact absurd ht.1 (Nat.not_succ_le_zero 0)
  | act m op k ih => exact congrArg _ (funext fun o => ih o (ht.2 o) h _ n)
  | layer l f k ih =>
    have hf (x) : f x = .ask () fun r => .ret (v r) := let ⟨_, _, e⟩ := ht.1 x; e
    have step (b) : lawWith (counts b c) ((Tree.layer l f k).shadow ψ) n =
        lawWith (counts b c) (k.shadow (shift l (fun _ => v b) ψ)) (n + Fintype.card S.X * c) := by
      rw [shadow_layer, lawWith_bind, every, lawWith_map, counts_each b c fun _ => hf _, PMF.pure_map, PMF.pure_bind]
    have same : shift l (fun _ => v true) ψ = shift l (fun _ => v false) ψ := by
      rcases h with h | h
      · have : l = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (h ▸ ht.2.1))
        subst this; funext z; simp [shift]
      · rw [h]
    rw [step, step, same]
    exact ih ht.2.2.2 (h.imp_left fun h => by omega) _ _
theorem needsStill : NeedsStill := by
  refine ⟨⟨mass_point _, fun _ => ⟨fun _ => ⟨rfl, two_pos, fun r => ?_⟩, le_rfl, le_rfl, trivial⟩⟩, bit_injective,
    fun ⟨B, e, _, caps, law⟩ => ?_⟩
  · cases r <;> [trivial; exact plain_one () rfl]
  · have a (b) : lawWith (counts b 1) (again.shadow ()) 0 = .pure (true, if b then 2 else 1) := by
      refine (congrArg (lawWith _ · 0) (layer_unit _ _ _ _)).trans ?_
      cases b <;> simp [lawWith, Prog.bind, counts, one]
    have := blind 1 (caps ()) (.inl rfl) B.start 0
    have := (law () _ _ _ False.elim).symm.trans (this.trans (law () _ _ _ False.elim))
    rw [a, a] at this
    simpa using congrArg (· (true, 2)) this
theorem needsCode : NeedsCode := by
  refine ⟨reads_meets unit (plain_one () rfl), fun ⟨B, e, _, caps, law⟩ => ?_⟩
  have a (b) : lawWith (counts b 0) ((reads (one ())).shadow ()) 0 = .pure (b, 0) := by
    rw [reads_shadow _ unit]
    refine (PMF.pure_bind _ _).trans ?_
    show lawWith _ (last 1 unit (bit b)) 0 = _
    rw [last_bit]; cases b <;> simp [lawWith]
  have := blind 0 (caps ()) (.inr rfl) B.start 0
  have still (b) (_ : True) : Still all (counts b 0) := fun _ _ _ => ⟨b, rfl⟩
  have := (law () _ _ _ (still true)).symm.trans (this.trans (law () _ _ _ (still false)))
  rw [a, a] at this
  simpa using congrArg (· (true, 0)) this

theorem picked : Picked := by
  have law (g : Bool → Bool) : fixed g (aside picking.ν (((reads (one ())).under picking).shadow ())) = (unif Bool).map g := by
    have e : ((reads (one ())).under picking).shadow () =
        .ask (.inr ()) fun z => .ask (.inl z) fun r => last 1 unit (bit r) :=
      layer_tilt (R := Two (Bits Bool) (Bits Unit)) (.ask (.inr ()) fun z => .ask (.inl z) fun r => .ret (bit r)) unit
    rw [e]
    refine congrArg (PMF.bind _) (funext fun z => ?_)
    show fixed g (Prod.fst <$> (last 1 unit (bit (g z))).serve _ _) = .pure (g z)
    rw [last_bit]; cases g z <;> simp [Prog.serve, Functor.map, Prog.bind, fixed]
  refine ⟨fun _ s _ => ⟨.ask (.inr ()) fun z => .ask (.inl z) .ret, ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩, rfl⟩,
    fun h => ?_, reads_meets unit (plain_one () rfl), ?_, ?_⟩
  · obtain ⟨f, hf, e⟩ := h () () rfl
    have := (Law.calls_map (f := fun x => (x, ()))).2 hf.calls
    have two : Law.Calls (Sum.elim all all) (picking.answer () ()) 1 := e ▸ this
    exact absurd (two.2 true).1 (Nat.not_succ_le_zero 0)
  · rw [law]; simp [PMF.map_id]
  · rw [law]; simp

theorem aside_setting (p : Prog (Bool ⊕ Bool × Bool) (Bits _) Bool) (s T) :
    Prod.fst <$> ((p.serve setting.host s).bind fun r => setting.last r.1 r.2).serve (keeps table.ν) T = Prod.fst <$> p.serve (fun
      | .inl p, s => if s.any (·.1 == p) then .ret (s.any (·.2), s) else .ask p fun r => .ret (r, s)
      | .inr y, _ => .ret (true, some y)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x k ih =>
    rcases x with x | y
    · rcases s with _ | ⟨_ | _, b⟩ <;> cases x <;>
        first | exact ih _ _ | exact congrArg (Prog.ask _) (funext fun r => ih r _)
    · exact ih _ _
theorem fits_setting (s) : table.fits (setting.data s) := by cases s <;> simp [setting, table]
theorem own_setting (p : Prog (Bool ⊕ Bool × Bool) (Bits _) Bool) (s) :
    setting.Own Sum.isLeft (Sum.elim all fun _ => true) p s 0 := by
  induction p generalizing s with
  | ret a => exact ⟨fits_setting s, trivial⟩
  | draw p k ih => exact fun b _ => ih b s
  | ask x k ih => rcases x with x | y <;> [exact ⟨fits_setting s, fun r => ih r s⟩; exact ih _ _]
theorem tabled : Tabled := by
  have ok : setting.Ok Sum.isLeft all 1 := fun s x hx => by
    rcases x with x | y
    · refine ⟨rfl, ?_⟩
      show Law.Plain _ (Option.elim (List.lookup x s.toList) _ _) 1
      cases List.lookup x (Option.toList s) <;> [exact ⟨rfl, one_pos, fun _ => trivial⟩; trivial]
    · cases hx
  refine ⟨ok, ⟨setting, ok, fun c => ⟨fun σ h s => congrArg (lawWith h · s) (aside_setting c none _).symm,
    fun _ => own_setting c _⟩⟩, fun x =>
    ⟨⟨mass_point _, fun _ => ⟨le_rfl, fun _ => (reads_meets unit (plain_one _ rfl)).2 ()⟩⟩, ?_⟩⟩
  cases x
  · refine (congrArg (fun p => fixed _ (aside table.ν p) false)
      (layer_tilt (R := Two (Bits Bool) (Bits Empty)) (.ask (.inl false) fun r => .ret (bit r)) unit)).trans ?_
    show fixed _ (Prod.fst <$> (last 1 unit (bit false)).serve _ _) false = 1
    rw [last_bit]; simp [Prog.serve, Functor.map, Prog.bind, fixed]
  · refine (congrArg (fun p => fixed _ (aside table.ν p) true)
      (layer_tilt (R := Two (Bits Bool) (Bits Empty)) (.ret (bit true)) unit)).trans ?_
    show fixed _ (Prod.fst <$> (last 1 unit (bit true)).serve _ _) true = 1
    rw [last_bit]; simp [Prog.serve, Functor.map, Prog.bind, fixed]
end Quantum.More
