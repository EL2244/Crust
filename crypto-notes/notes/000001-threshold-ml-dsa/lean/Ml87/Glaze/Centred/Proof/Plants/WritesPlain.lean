import Ml87.Glaze.Centred.Proof.Plants.WritesDefs
-- A copy of `Glaze.Centred.Proof.Plants.WritesPlain` at the constants of ML-DSA-87.
/-! # Writing a deal into the oracles: the calls that are answered alike at both levels -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β ι σ : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}
  {n : Numbers} {Qr Q q : ℕ} {μ : Deals' Γ R} {ν : Noises Γ R} {xs : Fin R → Drawn Γ.ρ} {m m₁ m' : Mach π D R} {b b₁ : Notes π Γ.ρ} {T T₁ T' T₁' : Cells π Γ R₀}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X X₀ : Fin R → Full Γ} {i : Party Γ.ρ} {r : Run π Γ.ρ}

theorem q_pub (y : Ora₅ π Γ.ρ) : (pub y : Code π D R _).Calls loud 0 := .call_zero rfl _
theorem q_stopIf (P v) : (stopIf P v : Code π D R _).Calls loud 0 := .ite (.map (.call_zero rfl _)) trivial
theorem q_fetch (cm) {y : Use Γ.ρ} (h : Disjoint y.group C → drop y = false) : (fetch C i cm y : Code π D R _).Calls loud 0 := by
  unfold fetch; split
  · next d => exact Prog.Calls.call_zero (x := Sub.safe (.use i cm y)) (h d) _
  · exact q_bind (.call_zero rfl _) fun _ => by cases y <;> exact q_pub _
theorem q_write (y : Ora₅ π Γ.ρ) (h : y matches .coin .. | .commit ..) (v) : (write y v : Code π D R _).Calls loud 0 :=
  Prog.Calls.call_zero (x := Sub.safe (.put ..)) (decide_eq_false fun ⟨w, k, l⟩ => l (by
    by_cases c : w = y <;> [(subst c; exact h); simp [update_of_ne c] at k])) _
theorem q_register {Q : Type} {V : Q → Type} {o} (bad c) (x : Ask₅ Γ π) (g) : (register bad c x g : Prog Q V _).Calls o 0 := by
  cases x <;> first | trivial | exact .map (.sample _ _)
theorem asking_low {j} (hj : j ≤ 5) (c x) (m : Mach π D R) :
    asking C j c x m = (fun r => (r.1, { m with register := r.2 })) <$> register (· ∈ C) c x m.register := by
  cases x <;> simp only [asking, if_neg (show ¬ 6 ≤ j by omega), Option.elim_none]
/-- The host of a session. -/
def sessionHost (j : ℕ) (i : Party Γ.ρ) (kid : Dig) : (x : Hash₇ Γ ⊕ Ask₃ Γ) → Mach π D R → Code π D R (Two (Hashes₇ Γ) (fun x : Ask₃ Γ => x.1.Ans) x × Mach π D R)
  | .inl h, m => (·, m) <$> offer (.inl h) | .inr x, m => asking C j (some i) (.coins kid x) m
theorem Alike.refl (m : Mach π D R) : Alike m m := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Alike.note (h : Alike m m₁) (y) : Alike m (m₁.note y) := by cases y <;> exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
def Plain : Inner π Γ → Bool
  | .act _ _ (.draw ..) | .act _ _ (.commit _) | .act _ _ (.agree ..) | .act _ _ (.check ..) | .act _ _ (.coin _) | .act _ _ (.store ..) => false | _ => true
theorem fixing_low {j} (hj : j ≤ 3) (r : Run π Γ.ρ) (m : Mach π D R) : fixing C U j X r m = (fun T => { m with
    echo := update m.echo r.sid (some (r.coms, fun l => if l ∈ C then (anyOf fun x => T (.commit r.sid l x) = some (r.coms l)).getD 0 else 0))
    parts := update m.parts r.sid (some fun l => ((m.secrets (l, (m.owner (r.sid, l)).getD 0)).op.1, (m.secrets (l, (m.owner (r.sid, l)).getD 0)).op.2.1)) }) <$>
      safe .peek := by
  simp only [fixing, if_neg (show ¬ 4 ≤ j by omega)]; rfl
theorem plain_alt {y : Inner π Γ} (hy : Plain y) {sec : Party Γ.ρ × Dig → Secrets Γ.ρ} (ag) (op : ∀ p, (sec p).op = (m.secrets p).op) :
    answer test C U 3 z X y (alt m sec ag) = (fun r => (r.1, alt r.2 sec ag)) <$> answer test C U 2 z X₀ y m := by
  have ask (c x) (m : Mach π D R) : asking C 3 c x (alt m sec ag) = (fun r => (r.1, alt r.2 sec ag)) <$> asking C 2 c x m := by
    rw [asking_low (by norm_num), asking_low (by norm_num), Functor.map_map]; rfl
  rcases y with _ | _ | _ | ⟨i, run, x⟩ | _ | _
  case act =>
    cases x <;> (try cases hy) <;> simp only [answer, acting]
    case describe => exact ask ..
    case «open» r =>
      simp only [fixing_low (le_refl 3), fixing_low (show 2 ≤ 3 by norm_num), show (alt m sec ag).echo = m.echo from rfl, show (alt m sec ag).secrets = sec from rfl, op]
      split <;> simp <;> rfl
    case session kid y =>
      simp only [show (alt m sec ag).stored = m.stored from rfl, Nat.reduceLeDiff, if_true]
      rcases m.stored i kid with _ | s
      · rfl
      · have := serve_abs (alt · sec ag) (h := sessionHost (C := C) 2 i kid) (h' := sessionHost (C := C) 3 i kid)
          (fun x m => by cases x <;> [(simp [sessionHost]); exact (ask (some i) (.coins kid _) m).symm]) ((scheme₇ D).step i run y () s) m
        simp only [Option.elim_some, Functor.map_map]
        refine .trans (congrArg _ this.symm) ?_
        rw [Functor.map_map]; rfl
    all_goals simp <;> rfl
  case ask => exact ask ..
  all_goals simp [answer] <;> rfl
theorem q_asking {j} (hj : j ≤ 5) (c x) (m : Mach π D R) {o} : (asking C j c x m).Calls o 0 := by rw [asking_low hj]; exact .map (q_register ..)
theorem plain_quiet {y : Inner π Γ} (hy : Plain y) : (answer test C U 2 z X y m).Calls loud 0 := by
  rcases y with _ | _ | _ | ⟨i, run, x⟩ | _ | _
  case act =>
    cases x <;> (try cases hy) <;> simp only [answer, acting, fixing_low (show 2 ≤ 3 by norm_num), Nat.reduceLeDiff, if_true, if_false]
    all_goals repeat' first
      | exact Prog.Calls.pure .. | exact Prog.Calls.sample _ _ | exact q_closed _ | exact q_pub _ | exact q_stopIf .. | exact q_asking (by norm_num) ..
      | exact q_write _ rfl _ | exact Prog.Calls.call_zero rfl _ | refine q_bind ?_ fun _ => ?_ | refine q_elim ?_ fun _ => ?_ | refine q_serve (fun _ _ => ?_) _ _
      | refine Prog.Calls.map ?_ | split
  case ask => exact q_asking (by norm_num) ..
  case certified => trivial
  case close => exact .map (.ite (Prog.Calls.accepts (k := 0) (fun _ => .call_zero rfl _) ..) (q_elim trivial fun _ => .call_zero rfl _))
  all_goals exact .map (.call_zero rfl _)
theorem l_asking {j} (hj : j ≤ 5) (c x) (h : Alike m m₁) : Leaves (fun r => Alike m r.2) (asking C j c x m₁) := by
  rw [asking_low hj]; exact leaves_map _ fun _ => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
theorem plain_alike {y : Inner π Γ} (hy : Plain y) : Leaves (fun r => Alike m (r.2.after C y r.1)) (answer test C U 2 z X y m) := by
  have own : Alike m m := .refl m
  rcases y with _ | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  case act =>
    cases x <;> (try cases hy) <;> simp only [answer, acting, fixing_low (show 2 ≤ 3 by norm_num), Nat.reduceLeDiff, if_true, if_false]
    case ora => exact leaves_map _ fun _ => own.note _
    case describe => exact l_asking (j := 2) (by norm_num) (some i) .describe own
    case deal | greet => exact leaves_seq _ fun _ => leaves_map _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    case meet => exact leaves_map _ fun _ => by simp only [Mach.after]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    case «open» =>
      split
      · rw [_root_.bind_map_left]; exact leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_map _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [pure_bind]; exact leaves_seq _ fun _ => leaves_map _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    case verify | load => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    case session kid y =>
      rcases m.stored i kid with _ | s
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact leaves_bind (leaves_serve (I := Alike m) (k := sessionHost (C := C) 2 i kid)
          (fun x _ h => by cases x <;> [exact leaves_map _ fun _ => h; exact l_asking (j := 2) (by norm_num) (some i) (.coins kid _) h]) _ own) fun _ h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
    all_goals exact leaves_map _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  case ask => rw [answer, asking_low (by norm_num)]; exact leaves_map _ fun _ => by cases x <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  case ora => exact leaves_map _ fun _ => own.note _
  case certified => exact own
  all_goals exact leaves_map _ fun _ => own
/-- A call whose two programs differ only in the tied parts of their results. -/
theorem alike_le {y : Inner π Γ} {F F'} {s} (N : Next (D := D) C Q q F F') (I : Core C μ ν xs m b T m' T') (f : b.Fine C 5) (a : m.Allows C n Qr y)
    (same : ∀ x ∈ μ.support, ∀ ψ, answer test C U 3 z (build C x ψ) y m' = (fun r => (r.1, alt r.2 m'.secrets m'.agreed)) <$> answer test C U 2 z X₀ y m)
    (calm : (answer test C U 2 z X₀ y m).Calls loud 0) (keeps : Leaves (fun r => Alike m (r.2.after C y r.1)) (answer test C U 2 z X₀ y m)) :
    val (under test C n Qr 5 z u X₀) early₁ (machine test C U n Qr 2 z X₀ y m) F ((b, T), s) ≤
      both C μ ν (fun X => val (under test C n Qr 5 z u X₀) early₁ (machine test C U n Qr 3 z X y m') (F' X) ((b, T'), s)) + left Q (q + cost y) m := by
  have a' : m'.Allows C n Qr y := I.alt ▸ (allows_alt ..).2 a
  refine close (fun x hx ψ _ => by rw [machine_of a', same x hx ψ]) ?_
  rw [machine_of a, val_map, val_map, val_map]
  refine (val_mono_on (F' := fun r => if Alike m (r.1.2.after C y r.1.1) then F ((r.1.1, r.1.2.after C y r.1.1), r.2) else 0) _
    fun r hr => (if_pos (ends_leaves keeps _ r hr)).ge).trans (quiet calm f I.tie fun r b₁ T₁ T₁' s₁ t mv st _ => ?_)
  dsimp only; split
  · next k => rw [after_alt]; exact (N.le _ _ _ _ _ _ _ _ _ _ (I.move k t mv st)).trans (add_le_add_right (left_mono (Nat.le_add_right ..) k.count) _)
  · exact zero_le
theorem step_plain {y : Inner π Γ} (hy : Plain y) : Step (D := D) test C U n Qr y := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N I _ f _ a =>
  alike_le N I f a (fun _ _ _ => by rw [← plain_alt hy _ I.op, ← I.alt]) (plain_quiet hy) (plain_alike hy)

/-! ## The key of a run -/
/-- A run that drew holds its part of the deal. -/
theorem Core.run (I : Core C μ ν xs m b T m' T') (t : Tidy C m b) (f : b.Fine C 5) (o : m.Mine i r) (d : (r.sid, i) ∈ m.drawn) :
    ∃ k, m.number r.sid = some k ∧ k < m.count ∧ Holds C (xs k) r.sid r.salt m b T m'.agreed ∧ (m.secrets (i, r.cm)).key = held (xs k).2.1 i ∧
      (b.sec (i, r.cm)).sid = some r.sid ∧ (b.sec (i, r.cm)).stage = 4 := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 (t.seed r.sid (by simp [o.2]))
  obtain ⟨salt, h⟩ := I.fits _ k e
  obtain rfl : r.salt = salt := congrArg Prod.fst (h.seed _ o.2)
  obtain ⟨cm, p, w⟩ := h.key i d
  obtain rfl : cm = r.cm := Option.some.inj (((f.owner ..).2 p).symm.trans (t.owner ▸ o.1))
  obtain ⟨cm, c, g⟩ := (t.drawn _ _ d).2
  obtain rfl : cm = r.cm := Option.some.inj (c.symm.trans o.1)
  exact ⟨k, e, (t.number _ _ e).1, h, w, p, t.met _ _ g⟩
theorem keyOf_three {x ψ k} (e : m.number r.sid = some k) : keyOf 3 (build C x ψ) m i r = held (x k).2.1 i := by
  simp only [keyOf, e, Option.elim_some, Nat.reduceLeDiff, if_false, held, build, Deal.heldBy]
  refine congrArg _ (funext fun G => ?_)
  by_cases c : G = ∅ <;> simp [c]
theorem step_store (run lst kid w t) : Step (D := D) test C U n Qr (.act i run (.store r lst kid w t)) := by
  intro R R₀ z u X₀ Q q F F' m b T s m' T' μ ν xs N I t f _ a
  obtain ⟨k, e, lt, -, key, -⟩ := I.run t f a.2.2.1 (t.passed (t.made _ ((t.echo _).2 (t.showed _ a.2.2.2.1).1 |>.2 i a.2.1)))
  refine alike_le N I f a (fun x hx ψ => ?_) ?_ ?_
  · have : keyOf 3 (build C x ψ) m' i r = keyOf 2 X₀ m i r := by rw [keyOf_three (show m'.number r.sid = some k by rw [I.alt]; exact e), I.pin x hx k lt, ← key]; rfl
    simp only [answer, acting, this, Nat.reduceLeDiff, if_true, map_bind, Functor.map_map]
    rw [I.alt]; rfl
  · simp only [answer, acting, Nat.reduceLeDiff, if_true]
    exact q_bind (q_pub _) fun _ => q_bind (q_pub _) fun _ => q_bind (q_stopIf ..) fun _ => .map (q_each fun _ => q_fetch _ fun _ => rfl)
  · simp only [answer, acting, Nat.reduceLeDiff, if_true]
    exact leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_map _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Glaze.Game.Generated.Plants.Writing
