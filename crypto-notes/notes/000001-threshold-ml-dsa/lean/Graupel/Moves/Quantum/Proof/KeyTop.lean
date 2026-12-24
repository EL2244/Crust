import Common.Hops.Proof.HiddenRelay
import Graupel.Moves.Quantum.Proof.KeyTwin
/-! # A step on keys from its parts -/
noncomputable section
namespace Graupel.Reshare.Moves.Named
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type} (F : Prims E L kem.CT) (i : ℕ) (N : Naming L kem) (m : ℕ) (n : L.Place → ℕ) (u w : ℕ)

/-- The host of Hide for level w. -/
def host : Hide.Host (Sent L kem) (Asked kem) (Cell.Ans (L := L) (kem := kem)) where
  σ := State N
  ν := Cell.law
  start := .draw (pairsLaw L kem) fun κ => .draw (unif (Early L → Key)) fun e => .draw (unif (N.H → Key)) fun f => .ret (begin N m n u κ e f)
  send x := hosted F i w true (.send x)
  read b s p := reader i (looked i w b) s (s.γ, s.v.shown p.1 p.2, p)
  hit s p := pure (decide (¬ s.Stop i ∧ s.Hit p.1 p.2))
theorem host_ok : (host F i N m n u w).Ok := by
  refine ⟨fun _ _ _ => noDraw_reader .., fun _ _ => trivial, fun g s p e => ?_⟩
  have o : ¬ (¬ State.Stop i s ∧ State.Hit s p.1 p.2) := fun o => by
    have := congrArg (· true) e
    simp [host, fixed, o, pure] at this
  simp only [host, reader, looked]
  rw [if_neg fun z => z.1 trivial, if_neg fun z => o ⟨z.2.1, z.2.2.1⟩]
/-- The last test. -/
def test (out : α → State N → Prop) (a : α) (s : (host F i N m n u w).σ) : Prog (Cell L kem) Cell.Ans Bool := pure (decide (out a s))
theorem host_chance (b : Bool) (p : Guest L kem α) (out : α → State N → Prop) :
    Hide.chance (host F i N m n u w) b p (test F i N m n u w out) = (total N m n u (hosted F i w b) p fun a s => ind (out a s)).toReal := by
  have e : (host F i N m n u w).answer b = hosted F i w b := by funext c s; rcases c with (_ | _) | _ | _ <;> rfl
  have o (q : PMF Bool) : q true = mean q fun b => ind b := by simp [mean]
  unfold Hide.chance
  rw [e, o]
  refine congrArg _ ((mean_bind ..).trans (congrArg _ (funext fun κ => (mean_bind ..).trans (congrArg _ (funext fun e =>
    (mean_bind ..).trans (congrArg _ (funext fun f => ?_)))))))
  refine (congrArg (mean · _) (lazy_map (fun r : α × State N => decide (out r.1 r.2)) (p.serve (hosted F i w b) (begin N m n u κ e f)) _)).trans ?_
  simp only [mean_map, decide_eq_true_eq, runs]; rfl
theorem host_names (p : Guest L kem (Option (Key × PrfIn kem.CT))) : Hide.names (host F i N m n u w) p =
    (total N m n u (hosted F i w false) p fun o s => ind (∃ z ∈ o, ¬ s.Stop i ∧ s.Hit z.1 z.2)).toReal :=
  (congrArg (Hide.chance (host F i N m n u w) false p) (by funext o s; cases o <;> simp [host, test])).trans (host_chance ..)
theorem total_le_one {h} (p : Guest L kem α) (out : α → State N → Prop) : total N m n u h p (fun a s => ind (out a s)) ≤ 1 :=
  mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _
theorem total_ne {h} (p : Guest L kem α) (out : α → State N → Prop) : total N m n u h p (fun a s => ind (out a s)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (total_le_one ..)
theorem total_or {h} (p : Guest L kem α) {P P₁ P₂ : α → State N → Prop} (e : ∀ a s, P a s → P₁ a s ∨ P₂ a s) :
    total N m n u h p (fun a s => ind (P a s)) ≤ total N m n u h p (fun a s => ind (P₁ a s)) + total N m n u h p fun a s => ind (P₂ a s) := by
  simp only [total, runs, ← mean_add]
  exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => (ind_mono (e _ _)).trans (ind_or_le ..)

/-! ## The relay -/
variable (L kem) in
def relay : Relay (Frame.Reply (α := Bool) (Steady.Hatch.Reply (L := L) (kem := kem)) (Seat L → kem.EK)) (Visit.Ans (L := L) (kem := kem)) where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  start := ()
  answer
    | .start, s => .ask (.inl (.send (.inl ()))) fun y => .ret (y, s)
    | .call (.inl x), s => .ask (.inl (.send (.inr x))) fun y => .ret (y, s)
    | .call (.inr z), s => .ask (.inl (.ask z)) fun y => .ret (y, s)
    | .finish b, s => .ret (b, s)
theorem relay_run (B : Steady.Opener' L kem) : (relay L kem).run (framed B) = guest B := by
  rw [Relay.run_eq]
  refine congrArg (Prog.ask _) (funext fun ek => ?_)
  show (relay L kem).go (((B ek).serve (fun x _ => .ask (Frame.call x) fun r => .ret (r, ())) ()).bind
    fun a => .ask (.finish a.1) .ret) () (fun _ => none) = _
  induction B ek with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask c k ih => rcases c with _ | _ <;> exact congrArg _ (funext ih)
theorem relay_fits (B : Steady.Opener' L kem) {a c : Visit L kem → Bool} (ha : ∀ p, a (.ask p) = true) (hc : ∀ x, c (.send x) = false) :
    (relay L kem).Fits (Frame.mark Steady.looks) a c (framed B) 1 0 := by
  refine fits_of_own _ ?_ ?_
  · rintro (_ | (_ | z) | _) s o <;> simp only [Frame.mark, Sum.isRight, Bool.false_eq_true] at o
    exact ⟨.ask (.inl (.ask z)) .ret, ⟨ha _, one_pos, fun _ => trivial⟩, rfl⟩
  · induction framed B with
    | ret a => trivial
    | draw p k ih => exact fun b _ => ih b
    | ask x k ih =>
      unfold Law.Own
      rcases x with _ | (_ | _) | _ <;> simp only [Frame.mark, Sum.isRight, Bool.false_eq_true, if_true, if_false]
      exacts [⟨(congrArg Bool.toNat (hc _)).le, fun r => by rw [Nat.zero_sub]; exact ih r⟩,
        ⟨(congrArg Bool.toNat (hc _)).le, fun r => by rw [Nat.zero_sub]; exact ih r⟩, ih, ih _]
theorem meek_of {p : Prog (Steady.Hatch L kem) Steady.Hatch.Reply Bool} {ρ : Turns L} (o : Steady.Ordered ρ.room.C ρ.room.b p)
    (a : ∃ k ≤ min ρ.room.q ρ.room.m, Law.Calls (!Steady.looks ·) p k) (b : Law.Calls (onBelow Door.sends) p ρ.room.n)
    (c : ∀ s, Law.Calls (onBelow (Door.toward s)) p (ρ.room.cap s)) (d : ∀ a b, Law.Calls (onBelow (Steady.Door.joins a b)) p (ρ.joins a b))
    (e : ∀ j, Law.Calls (onBelow (Steady.Door.keeps j)) p (ρ.keeps j)) : Meek ρ (p.via visit) := by
  obtain ⟨k, le, a⟩ := a
  induction p generalizing ρ k with
  | ret => trivial
  | draw q f ih => exact fun y z => ih y (o y) (b y z) (fun s => c s y z) (fun s t => d s t y z) (fun j => e j y z) k le (a y z)
  | ask x f ih =>
    rcases x with x | z
    swap; · exact fun y => ih y (o y) (b.2 y) (fun s => (c s).2 y) (fun s t => (d s t).2 y) (fun j => (e j).2 y) k le (a.2 y)
    have one : 1 ≤ k := a.1
    have t (b : Bool) : b.toNat ≤ 1 := by cases b <;> simp
    refine ⟨⟨⟨?_, by have := t x.asks; omega, by have := t (!x.asks); omega, b.1, fun s => (c s).1⟩, ?_, fun s t => (d s t).1, fun j => (e j).1⟩,
      fun y => ih y ?_ (b.2 y) (fun s => (c s).2 y) (fun s t => (d s t).2 y) (fun j => (e j).2 y) (k - 1) ?_ (a.2 y)⟩
    · cases x <;> first | trivial | exact o.1
    · rintro _ _ _ rfl; exact o.2.1
    · cases x <;> first | exact o.2.2 y | exact o.2 y | exact o y
    · have := t x.asks; have := t (!x.asks); simp only [Turns.next, Room.next]; omega
theorem meek_guest {B : Steady.Opener' L kem} (t : Steady.Tame B m n u) : Meek (.first L m n u) (guest B) := fun ek =>
  meek_of (t ek).1 ⟨m, (min_self m).ge, (t ek).2.1⟩ (t ek).2.2.1 (t ek).2.2.2.1 (t ek).2.2.2.2.1 (t ek).2.2.2.2.2

/-! ## The verdict is fixed at the first mark that ends the comparison -/
theorem won_settled {t l l' : List (Mark L kem.CT)} {blind b b'} (j : t <:+ l) (j' : t <:+ l') (o : Ever t fun t e => Steady.Bad t e blind)
    (z : Steady.Won F blind b l) : Steady.Won F blind b' l' := by
  have less {t l : List (Mark L kem.CT)} (j : t <:+ l) (z : Steady.Single F l) : Steady.Single F t :=
    twins_none F ((j.sublist.filterMap _).filterMap _).subset z
  obtain ⟨e, t', k, o⟩ := o
  rcases z with z | ⟨e', t'', k', z⟩
  · exact .inr ⟨e, t', k.trans j', o, less (k.trans j) z.2⟩
  · rcases List.suffix_or_suffix_of_suffix (k.trans j) k' with y | y
    · exact .inr ⟨e, t', k.trans j', o, less y z.2⟩
    · exact .inr ⟨e', t'', (y.trans k).trans j', z⟩
theorem near_twice {a b b' c x e d : ℝ} (h : Near a b x e) (le : b ≤ b' + d) (h' : Near b' c x e) (x0 : 0 ≤ x) (e0 : 0 ≤ e) (d0 : 0 ≤ d)
    (c0 : 0 ≤ c) : Near a c (2 * x) (2 * e + d) := by
  unfold Near at *
  have r := Real.sqrt_nonneg (c + e)
  have s := Real.sqrt_nonneg (c + (2 * e + d))
  have s₁ := Real.sq_sqrt (show 0 ≤ c + e by linarith)
  have s₂ := Real.sq_sqrt (show 0 ≤ c + (2 * e + d) by linarith)
  have s₃ : √(c + e) ≤ √(c + (2 * e + d)) := Real.sqrt_le_sqrt (by linarith)
  have s₄ : b' ≤ (√(c + e) + x) ^ 2 := (Real.sqrt_le_left (by linarith)).1 h'
  have : √(b + e) ≤ √(c + (2 * e + d)) + x := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith
theorem step_of (falses : Falses) (frees : Frees) (trues : Trues) {i b b'} (one : 1 ≤ i) (three : i ≠ 3) (named : Exists' i b)
    (cast : ∀ L u, b' L u = (b L u : ℝ)) : Steady.Step i b' := by
  intro E L kem F B v m n u tame there back pos μ blind
  obtain ⟨N, laws⟩ := named E L kem F u
  have fa := falses E L kem F i N m n u _ one three laws
  have fr := frees E L kem F i N m n u _ one three laws
  have tr := trues E L kem F i N m n u _ one three laws
  have μ0 : 0 ≤ μ := by simp only [μ, cast]; positivity
  have μe : (b L u * (2 ^ 256 : ℝ≥0∞)⁻¹).toReal = μ := by simp [μ, cast, div_eq_mul_inv]
  have top : b L u * (2 ^ 256 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
  beta_reduce at fr
  generalize b L u * (2 ^ 256 : ℝ≥0∞)⁻¹ = ε at fr μe top
  clear_value μ
  have hidden (w) (o : w = i - 1 ∨ w = i) : Hide.Hidden (host F i N m n u w) μ := fun P => by
    rw [host_names, ← μe]
    refine ENNReal.toReal_mono top ((fa w o _ P _ _ (fun _ _ => ind_le_one _) (fun _ _ => le_rfl) fun a _ s s' z => ?_).1.trans (fr.1 P))
    refine (ind_neg fun ⟨_, _, y, _⟩ => y (z.2.imp id fun ⟨t, j, _, e, t', k, y⟩ => ⟨e, t', k.trans j, y⟩)).trans_le zero_le
  have h₁ := ((there 1 0).1 μ μ0).1 _ _ _ _ (relay L kem) (relay_fits B (fun _ => rfl) fun _ => rfl) _ _ (host F i N m n u (i - 1))
    (test F i N m n u _ fun a s => Steady.Won F blind a s.l ∨ s.Lost) (host_ok ..) (hidden _ (.inl rfl))
  have h₂ := back 1 0 μ μ0 _ _ _ _ (relay L kem) (relay_fits B (fun _ => rfl) fun _ => rfl) _ _ (host F i N m n u i)
    (test F i N m n u _ fun a s => Steady.Won F blind a s.l) (host_ok ..) (fun _ _ => rfl) (hidden _ (.inr rfl))
  rw [relay_run, host_chance, host_chance] at h₁ h₂
  rw [← tr i (.inr rfl), ENNReal.toReal_ofReal (chance_nonneg ..)] at h₂
  refine near_twice (b := _) ((Real.sqrt_le_sqrt ?_).trans h₁) ?_ h₂ (pos μ μ0).1 (pos μ μ0).2 (by positivity) (chance_nonneg ..)
  · rw [← ENNReal.toReal_ofReal (chance_nonneg (Steady.level F (i - 1) _) B), tr _ (.inl rfl)]
    exact ENNReal.toReal_mono (total_ne _ _ _ _ _ _) (mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => runs_mono (fun _ _ => ind_mono .inl) _ _)
  · have e : 256 * m * μ = (256 * m * ε).toReal := by rw [ENNReal.toReal_mul, μe]; simp
    have top' : 256 * m * ε ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) top
    rw [e, ← ENNReal.toReal_add (total_ne _ _ _ _ _ _) top']
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨total_ne _ _ _ _ _ _, top'⟩) ?_
    refine (fa _ (.inl rfl) _ _ _ _ (fun _ _ => ind_le_one _) (fun _ _ => le_rfl) fun a a' s s' z => ind_mono ?_).1.trans
      ((total_or N m n u (guest B) (P₁ := fun a s => Steady.Won F blind a s.l ∧ ¬ s.Lost) (P₂ := fun _ s => s.Lost) fun _ s z => (Classical.em s.Lost).symm.imp_left fun y => ⟨z.resolve_right y, y⟩).trans
        (add_le_add (fa _ (.inr rfl) _ _ _ _ (fun _ _ => ind_le_one _) (fun _ _ => ind_mono (·.1)) fun a a' s s' z => ind_mono ?_).2
          (fr.2 _ (meek_guest m n u tame))))
    · rcases z with ⟨z, y | ⟨t, j, j', y⟩⟩
      exacts [fun _ => .inr (z.1 y), .imp (won_settled F j j' y) z.1]
    · exact fun ⟨y, y'⟩ => let ⟨t, j, j', o⟩ := z.2.resolve_left y'; won_settled F j j' o y
theorem steps_of (falses : Falses) (frees : Frees) (trues : Trues) (named : Namings) : Steady.Steps :=
  ⟨step_of falses frees trues le_rfl (by omega) named.1 fun _ _ => by simp [Steady.meets],
    step_of falses frees trues (by omega) (by omega) named.2.1 fun _ _ => by simp [Steady.meets],
    step_of falses frees trues (by omega) (by omega) named.2.2.1 fun _ _ => by simp [Steady.meets],
    step_of falses frees trues (by omega) (by omega) named.2.2.2 fun _ _ => by simp [Steady.meets]⟩
end Graupel.Reshare.Moves.Named
