import Quantum.Witness.BuiltClaims
import Quantum.Witness.MoreHost
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The controls for Built

Each control takes two adversaries that the reduction tells apart and that no code within the clause tells apart. -/
noncomputable section
namespace Quantum.Last
open Classical Common Matrix Quantum.More
variable {Q G Z α β σ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type}

/-- The law of a program on fixed answers g, whose side calls are drawn from the table T on. -/
def ev (g : (x : G) → RG x) (ν : (z : Z) → PMF (V z)) (p : Prog (G ⊕ Z) (Two RG V) α) (T : (z : Z) → Option (V z)) : PMF α :=
  fixed g (Prod.fst <$> p.serve (keeps ν) T)
variable {g : (x : G) → RG x} {ν : (z : Z) → PMF (V z)}
theorem ev_draw {γ : Type} (p : PMF γ) (k : γ → Prog (G ⊕ Z) (Two RG V) α) (T) :
    ev g ν (.draw p k) T = p.bind fun b => ev g ν (k b) T := rfl
theorem ev_some {z v} (k : Two RG V (.inr z) → Prog (G ⊕ Z) (Two RG V) α) {T} (hz : T z = some v) :
    ev g ν (.ask (.inr z) k) T = ev g ν (k v) T := by
  simp only [ev, Prog.serve, keeps, hz]; rfl
theorem ev_none {z} (k : Two RG V (.inr z) → Prog (G ⊕ Z) (Two RG V) α) {T} (hz : T z = none) :
    ev g ν (.ask (.inr z) k) T = (ν z).bind fun v => ev g ν (k v) (Function.update T z (some v)) := by
  simp only [ev, Prog.serve, keeps, hz]; rfl
theorem same_fixed {p p' : Prog G RG α} (h : Same p p') (g) : fixed g p = fixed g p' := by
  rw [fixed_eq_lawWith, fixed_eq_lawWith, h]
/-- Two rests with equal laws at each result that the count allows give equal laws after p. -/
theorem ev_spends {o} {p : Prog (G ⊕ Z) (Two RG V) β} {n P} (h : Law.Spends o p n P) {f f' : β → Prog (G ⊕ Z) (Two RG V) α}
    (e : ∀ b m, P b m → ∀ T, ev g ν (f b) T = ev g ν (f' b) T) (T) : ev g ν (p.bind f) T = ev g ν (p.bind f') T := by
  induction p generalizing n T with
  | ret b => exact e b n h T
  | draw q k ih => exact bind_congr_on fun b hb => ih b (h b hb) T
  | ask x k ih =>
    rcases x with x | z
    · exact ih _ (h.2 (g x)) T
    · cases hz : T z with
      | some v => exact (ev_some _ hz).trans ((ih v (h.2 v) T).trans (ev_some (fun r => (k r).bind f') hz).symm)
      | none => exact (ev_none _ hz).trans ((congrArg (PMF.bind _) (funext fun v => ih v (h.2 v) _)).trans
          (ev_none (fun r => (k r).bind f') hz).symm)
/-- With no call, the table stays as it is. -/
theorem ev_quiet {p : Prog (G ⊕ Z) (Two RG V) β} {P} (h : Law.Spends (Sum.elim all fun _ => true) p 0 P)
    {f f' : β → Prog (G ⊕ Z) (Two RG V) α} {T T'} (e : ∀ b, P b 0 → ev g ν (f b) T = ev g ν (f' b) T') :
    ev g ν (p.bind f) T = ev g ν (p.bind f') T' := by
  induction p with
  | ret b => exact e b h
  | draw q k ih => exact bind_congr_on fun b hb => ih b (h b hb)
  | ask x k ih => cases x <;> exact absurd h.1 (Nat.not_succ_le_zero 0)

/-! ## The count of own calls -/
def reading : Wrap secret Unit Bool Bool := ⟨Unit, .ret ((), ()), fun _ s => (·, s) <$> secret.ans () (),
  fun a _ => .ask (.inr ()) fun b : Bool => .ret (a == b), id⟩
theorem aside_reading (p : Prog Unit (Bits Unit) Bool) (T : Unit → Option Bool) (s₀) (hT : T () = s₀) :
    Prod.fst <$> ((p.serve reading.host ()).bind fun r => reading.last r.1 r.2).serve (keeps secret.ν) T =
      (p.serve (fun _ (s : Option Bool) => s.elim (.draw (unif Bool) fun b => .ret (b, some b)) fun b => .ret (b, s)) s₀).bind
        fun r => (r.2.elim (.draw (unif Bool) fun b => .ret (b, some b)) fun b => .ret (b, r.2) :
          Prog Empty (Bits Empty) (Bool × Option Bool)).bind fun y => .ret (r.1 == y.1) := by
  induction p generalizing T s₀ with
  | ret a =>
    subst hT
    obtain ⟨s, rfl⟩ : ∃ s, T = fun _ => s := ⟨T (), rfl⟩
    cases s <;> rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b T _ hT)
  | ask x k ih =>
    subst hT
    obtain ⟨s, rfl⟩ : ∃ s, T = fun _ => s := ⟨T (), rfl⟩
    cases s with
    | some v => exact ih v _ _ rfl
    | none => exact congrArg (Prog.draw _) (funext fun b => ih b _ (some b) (by unfold Function.update; exact dif_pos rfl))
theorem own_reading (p : Prog Unit (Bits Unit) Bool) : reading.Own all (Sum.elim all fun _ => true) p () 1 := by
  induction p with
  | ret a => exact ⟨trivial, le_rfl, fun _ => trivial⟩
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, ih⟩
theorem needsCounted : NeedsCounted := by
  refine ⟨⟨reading, fun _ _ _ => ⟨rfl, rfl, one_pos, fun _ => trivial⟩, fun c =>
    ⟨fun σ h s => congrArg (lawWith h · s) (aside_reading c (fun _ => none) none rfl).symm, fun _ => own_reading c⟩⟩, fun ⟨w, ok, h⟩ => ?_⟩
  let c (u : Bool → Bool) : Prog Unit (Bits Unit) Bool := .ask () fun r => .ret (u r)
  let g : (x : Empty) → Bits Empty x := fun x => x.elim
  have a : fixed g (logs (c id)) = .pure true := by simp [c, logs, Prog.serve, bind_eq, Prog.bind, fixed]
  have b : fixed g (logs (c not)) = .pure false := by simp [c, logs, Prog.serve, bind_eq, Prog.bind, fixed]
  have e : fixed g (w.run fun _ => c id) = fixed g (w.run fun _ => c not) := by
    refine ev_quiet ((h (c id)).2 trivial) fun y hy => ?_
    have quiet (r T T') : ev g secret.ν (w.last r y.2) T = ev g secret.ν (w.last r y.2) T' := by
      rw [← bind_ret (w.last r y.2)]
      exact ev_quiet (Law.calls_iff.1 (hy.2 r).2) fun _ _ => rfl
    have run (u) : ev g secret.ν (((c u).serve w.host y.2).bind fun r => w.last r.1 r.2) (fun _ => none) =
        (unif Bool).bind fun r => ev g secret.ν (w.last (u r) y.2) fun _ => none := by
      rw [show (c u).serve w.host y.2 = (w.host () y.2).bind fun r => .ret (u r.1, r.2) from rfl, (ok y.2 () rfl).1]
      exact congrArg (PMF.bind _) (funext fun r => quiet (u r) _ _)
    refine (run id).trans (Eq.trans ?_ (run not).symm)
    ext x; simp [tsum_fintype, add_comm]
  rw [← same_fixed (h _).1, ← same_fixed (h _).1, a, b] at e
  simpa using congrArg (· true) e

/-! ## The clause on data -/
def listing (cap : ℕ) : Wrap (capped cap) Unit Bool Bool := ⟨List (Bool × Bool), .ret ((), []),
  fun x l => (·, x.elim (fun _ => l) (· :: l)) <$> table.ans l x, fun a _ => .ret a, id⟩
theorem aside_listing (cap) (p : Prog (Bool ⊕ Bool × Bool) (Bits _) Bool) (l T) :
    Prod.fst <$> ((p.serve (listing cap).host l).bind fun r => (listing cap).last r.1 r.2).serve (keeps (capped cap).ν) T =
      Prod.fst <$> p.serve keepAll l := by
  induction p generalizing l with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b l)
  | ask x k ih =>
    rcases x with x | y
    · simp only [Prog.serve, listing, table, keepAll, Sum.elim_inl]
      cases List.lookup x l
      · exact congrArg (Prog.ask _) (funext fun r => ih r l)
      · exact ih _ l
    · exact ih _ _
theorem own_listing (p : Prog (Bool ⊕ Bool × Bool) (Bits _) Bool) {l : List (Bool × Bool)} {m} (hp : Law.Calls Sum.isRight p m)
    (hl : l.length + m ≤ 2) : (listing 2).Own Sum.isLeft (Sum.elim all fun _ => true) p l 0 := by
  induction p generalizing l m with
  | ret a => exact ⟨le_of_add_le_left hl, trivial⟩
  | draw p k ih => exact fun b hb => ih b (hp b hb) hl
  | ask x k ih =>
    rcases x with x | y
    · exact ⟨le_of_add_le_left hl, fun r => ih r (hp.2 r) hl⟩
    · have : 1 ≤ m := hp.1
      exact ih true (hp.2 true) (show l.length + 1 + (m - 1) ≤ 2 by omega)
/-- One entry cannot give true at both points when the oracle is false everywhere. -/
theorem one_misses (l : List (Bool × Bool)) (hl : l.length ≤ 1) :
    ((l.lookup true).getD false && (l.lookup false).getD false) = false := by
  rcases l with _ | ⟨⟨_ | _, _⟩, _ | _⟩ <;> simp_all [List.lookup]
theorem needsFits : NeedsFits := by
  refine ⟨⟨listing 2, fun l x hx => ?_, fun c => ⟨fun σ h s => congrArg (lawWith h · s) (aside_listing 2 c [] fun _ => none).symm,
    fun hc => own_listing c hc le_rfl⟩⟩, fun n ⟨w, ok, h⟩ => ?_⟩
  · rcases x with x | y
    · refine ⟨rfl, ?_⟩
      show Law.Plain _ (Option.elim (List.lookup x l) _ _) 1
      cases List.lookup x l <;> [exact ⟨rfl, one_pos, fun _ => trivial⟩; trivial]
    · cases hx
  let c (k : Prog (Bool ⊕ Bool × Bool) (Bits _) Bool) : Prog (Bool ⊕ Bool × Bool) (Bits _) Bool :=
    .ask (.inr (true, true)) fun _ => .ask (.inr (false, true)) fun _ => k
  let both : Prog (Bool ⊕ Bool × Bool) (Bits _) Bool := .ask (.inl true) fun a => .ask (.inl false) fun b => .ret (a && b)
  let g : (x : Bool) → Bits Bool x := fun _ => false
  have a : fixed g (lists (c both)) = .pure true := rfl
  have b : fixed g (lists (c (.ret false))) = .pure false := rfl
  have e : fixed g (w.run fun _ => c both) = fixed g (w.run fun _ => c (.ret false)) := by
    have two : Law.Calls Sum.isRight (c both) 2 :=
      ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
    refine ev_spends ((h _).2 two) (fun y m hy T => ?_) _
    simp only [c, Prog.serve, bind_eq, Law.bind_assoc]
    refine ev_spends hy (fun y m hy T => ev_spends hy (fun y m hy T => ?_) T) T
    have read (x : Bool) (f : Bool × w.σ → Prog (Bool ⊕ Empty) (Two (Bits Bool) (Bits Empty)) Bool) :
        ev g (capped 1).ν ((w.host (.inl x) y.2).bind f) T =
          ev g (capped 1).ν (f ((List.lookup x (w.data y.2)).getD false, y.2)) T := by
      rw [(ok y.2 (.inl x) rfl).1]
      show ev _ _ (Prog.bind (_ <$> Option.elim (List.lookup x (w.data y.2)) _ _) f) T = _
      cases List.lookup x (w.data y.2) <;> rfl
    simp only [both, Prog.serve, Law.bind_assoc]
    refine (read true _).trans ((read false _).trans ?_)
    show ev _ _ (w.last (_ && _) y.2) T = ev _ _ (w.last false y.2) T
    rw [one_misses _ hy.1]
  rw [← same_fixed (h _).1, ← same_fixed (h _).1, a, b] at e
  simpa using congrArg (· true) e
end Quantum.Last
