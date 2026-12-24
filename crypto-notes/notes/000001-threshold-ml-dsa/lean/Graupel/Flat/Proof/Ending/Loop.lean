import Graupel.Flat.Proof.Ending.Parts
/-! # Flat Graupel: an input of the hash whose answer begins as the input does -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover values)
open Graupel.Proof.Sign.SetAt (calls_digest)
open Graupel.Proof.Hops.Core (avg_add)
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood bestOffset
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} (C : Caps)

/-! ## Counts of the forger's calls -/
theorem calls_served {o : Q → Bool} {c : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (left : σ → ℕ)
    (step : ∀ x s m d, left s + (o x).toNat + d ≤ m → Law.Spends c (h x s) m fun r j => left r.2 + d ≤ j)
    {p : Prog Q R α} : ∀ {n s m}, Law.Calls o p n → left s + n ≤ m → Law.Calls c (p.serve h s) m := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q f ih => exact fun u l b hb => ih b (u b hb) l
  | ask x f ih =>
    intro n s m u l
    have := u.1
    exact Law.calls_bind.2 ((step x s m (n - (o x).toNat) (by omega)).imp fun r j e => ih r.1 (u.2 r.1) e)
section
variable {c : Q → Bool} {up : (z : Inner) → Prog Q R z.Ans} {hash : Bytes → Prog Q R Out}
theorem calls_first (h : ∀ y, Law.Calls c (hash y) 1) (o) : Law.Calls c (firstPick hash o) 16 :=
  calls_add (n := 16 * 1) (m := 0) (calls_each fun _ => Law.calls_map.2 (h _)) fun _ => trivial
theorem calls_telling (h : ∀ y, Law.Calls c (hash y) 1) (P d r) : Law.Calls c (telling (blind P hash) d r) 32 := by
  refine calls_ite trivial (calls_add (n := 32) (m := 0) (calls_add (n := 16 * 1) (m := 16) (calls_each fun _ => h _)
    (calls_first h)) fun y => ?_)
  cases y; exacts [trivial, fun _ _ => trivial]
theorem calls_unlocked (M shut x d) (s : σ) : Law.Calls c (unlocked C M shut x d s : Prog Q R _) 0 := by
  have e {lock masks} (l : ∀ h, Law.Calls c (lock h) 0) : Law.Calls c (closing C x d lock masks s : Prog Q R _) 0 := by
    unfold closing
    cases d.held
    · trivial
    · dsimp only [Option.elim]
      split_ifs
      · exact calls_add (n := 0) (m := 0) (l _) fun _ _ _ => trivial
      · exact fun _ _ => trivial
  exact calls_ite (fun _ _ => e fun _ _ _ => trivial) (e fun _ _ _ => trivial)
variable (h : ∀ z, Law.Calls c (up z) 1)
include h
theorem calls_read (set y) : Law.Calls c (read up set y) 1 := by unfold read; cases set y; exacts [h _, trivial]
theorem calls_reading (z set) : Law.Calls c (reading up z set) 1 := by
  rcases z with (y | _) | _
  exacts [calls_read h set y, h _, h _]
theorem calls_fixes (P r x b set) : Law.Calls c ((sparing C P up r).fixes x b set) 16 := by
  rintro (_ | _) -
  · exact fun _ _ => trivial
  · refine fun gk _ o _ => calls_add (p := firstPick _ o) (n := 16) (m := 0) (calls_first (calls_read h set) o) fun y => ?_
    cases y; exacts [fun _ _ => trivial, fun _ _ _ _ => trivial]
theorem calls_unmarked (k d μ W set gk) : Law.Calls c (unmarked k up d μ W set gk) 32 := by
  refine calls_add (n := 16 * 1) (m := 16) (calls_each fun _ => h _) fun o =>
    calls_add (n := 16) (m := 0) (calls_first (calls_read h set) o) fun y => calls_add (n := 0) (m := 0) ?_ fun _ => trivial
  cases y; exacts [trivial, fun _ _ => trivial]
end
def owing : Stage Try → ℕ | .fixed _ => 66 | .opened .. => 32 | _ => 0
/-- The calls that the steps of all attempts may still make. -/
def left (t : Tries PlainBlock Try) : ℕ := (C.tries - t.used.length) * 82 + load owing t
theorem left_start : left C .start ≤ 82 * C.tries := by
  rw [left, load_start _ rfl]; show (C.tries - 0) * 82 + 0 ≤ _; omega
theorem spare_spends {c : Q → Bool} {up : (z : Inner) → Prog Q R z.Ans} (h : ∀ z, Law.Calls c (up z) 1) {gate}
    (h' : ∀ μ W, Law.Calls c (gate μ W) 0) (k : Plain) (pk x) (s : Board) (m d : ℕ) (l : left C s.1 + x.isOra.toNat + d ≤ m) :
    Law.Spends c ((spare C k up gate).serve C pk x s) m fun r j => left C r.2.1 + d ≤ j := by
  obtain ⟨t, s⟩ := s
  have calm {β ρ : Type} {p : Prog Q R β} {n} (u : Law.Calls c p n) {f : β → ρ × Board}
      (e : ∀ b, left C (f b).2.1 + n + d ≤ m) (e' : n ≤ m) : Law.Spends c (f <$> p) m fun r j => left C r.2.1 + d ≤ j :=
    Law.spends_map.2 (Law.spends_of_calls u e' fun b _ l => by have := e b; omega)
  cases view C t x with
  | ora z =>
    rw [serve_ora]
    exact calm (n := 1) (Law.calls_map.2 (calls_reading h z s)) (fun _ => l) (le_trans (Nat.le_add_right_of_le (Nat.le_add_left 1 _)) l)
  | more nb =>
    rw [serve_more]
    refine calm (n := 0) ?_ (fun b => by cases b <;> exact l) (Nat.zero_le _)
    show Law.Calls c (fresh C (fun _ => Rejection.idealBlock) nb _ s) 0
    unfold fresh; split_ifs; exacts [fun _ _ _ _ => trivial, trivial]
  | fix x b r =>
    have room := r.2.2.2
    rw [serve_fix _ _ _ _ r]
    refine calm (calls_fixes C h k.1 k.2 x b s) (fun y => ?_) (by simp only [left] at l; omega)
    have := load_put owing t x.τ (.fixed y.2)
    rw [r.2.1] at this
    simp only [left, owing, Call.isOra, Bool.toNat_false] at l this
    show (C.tries - (t.used.length + 1)) * 82 + load owing (t.put x.τ (.fixed y.2)) + 16 + d ≤ m
    omega
  | opens τ msg W y r =>
    have w (μ a) := load_put owing t τ (.opened μ a)
    simp only [r, left, owing, Call.isOra, Bool.toNat_false] at l w
    have := w [] y
    rw [serve_opens _ _ _ _ r]
    refine Law.spends_bind.2 (Law.spends_of_calls (calls_digest (calls_read h s) pk msg) (by omega) fun μ j u => ?_)
    refine Law.spends_map.2 (Law.spends_of_calls (k := 32) (calls_ite trivial
      (calls_add (n := 0) (m := 32) (h' _ _) (calls_unmarked h k y μ W s))) (by omega) fun a i u' => ?_)
    have := w μ a.2.1
    show (C.tries - t.used.length) * 82 + load owing (t.put τ (.opened μ a.2.1)) + d ≤ i
    omega
  | tell τ y μ a r f =>
    have w (b) := load_put owing t τ (toldOf μ b)
    have z (b : Option (Fin P4 × Try)) : owing (toldOf μ b) = 0 := by cases b <;> rfl
    simp only [r, z, left, Call.isOra, Bool.toNat_false] at l w
    have := w none
    rw [serve_tell _ _ _ _ r f]
    refine calm (calls_telling (calls_read h s) k.1 a y) (fun b => ?_) (by simp only [owing] at this; omega)
    have := w b
    show (C.tries - t.used.length) * 82 + load owing (t.put τ (toldOf μ b)) + 32 + d ≤ m
    simp only [owing] at this; omega
  | close x μ a r =>
    have := load_put owing t x.τ .over
    simp only [r, left, owing, Call.isOra, Bool.toNat_false] at l this
    rw [serve_close _ _ _ _ r]
    refine calm (calls_unlocked C k.1.zMatrix (unif _) x a s) (fun b => ?_) (Nat.zero_le _)
    show (C.tries - t.used.length) * 82 + load owing (t.put x.τ .over) + 0 + d ≤ m
    omega
  | refused u r => rw [serve_refused _ _ _ _ r]; exact le_trans (Nat.add_le_add_right (Nat.le_add_right ..) _) l

/-! ## A flag on rare answers -/
def rare : (z : Inner) → z.Ans → Prop | .inl (.H y), o => take 64 o = y.take 64 | _, _ => _root_.False
def flagger (z : Inner) (b : Bool) : Prog Inner Inner.Ans (z.Ans × Bool) := .ask z fun y => .ret (y, b || decide (rare z y))
theorem rare_few (z) : avg (Inner.dist z) (fun v => if rare z v then 1 else 0) ≤ .ofReal (1 / 2 ^ 512) := by
  rcases z with (y | _) | _
  · exact (Proof.Sign.SetAt.chance_avg (unif Out) fun o => take 64 o = y.take 64).ge.trans (Key.few (.inl y) rfl)
  all_goals exact ((avg_le_avg fun _ _ => (if_neg id).le).trans (avg_const ..).le).trans zero_le
theorem flag_few (p : Prog Inner Inner.Ans α) : ∀ (n : ℕ) T, Law.Calls (fun _ => true) p n →
    (∀ z v, T z = some v → ¬ rare z v) →
    lazy Inner.dist (Prod.snd <$> p.serve flagger false) T true ≤ n * .ofReal (1 / 2 ^ 512) := by
  induction p with
  | ret a => exact fun _ _ _ _ => le_of_eq_of_le (PMF.pure_apply_of_ne false true (by decide)) zero_le
  | draw q f ih =>
    exact fun n T u h => (bind_true ..).trans_le ((avg_le_avg fun b hb => ih b n T (u b hb) h).trans (avg_const ..).le)
  | ask z f ih =>
    intro n T u h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := u.1; simp only [Bool.toNat_true] at this; omega⟩
    show lazy _ (.ask z fun y => Prod.snd <$> (f y).serve flagger (false || decide (rare z y))) T true ≤ _
    cases e : T z with
    | some v =>
      rw [lazy_ask_some _ e, decide_eq_false (h z v e)]
      exact (ih v m T (u.2 v) h).trans (mul_le_mul_left (by exact_mod_cast Nat.le_succ m) _)
    | none =>
      rw [lazy_ask_none _ e, bind_true, Nat.cast_succ, add_mul, one_mul]
      refine (avg_le_avg (F' := fun v => m * .ofReal (1 / 2 ^ 512) + if rare z v then 1 else 0) fun v _ => ?_).trans
        ((avg_add ..).trans_le (add_le_add (avg_const ..).le (rare_few z)))
      by_cases r : rare z v
      · rw [if_pos r]; exact le_add_left (PMF.coe_le_one ..)
      · rw [decide_eq_false r]
        refine le_add_right (ih v m _ (u.2 v) fun z' v' e' => ?_)
        by_cases n : z' = z
        · subst n; rw [update_self] at e'; cases e'; exact r
        · rw [update_of_ne n] at e'; exact h z' v' e'
theorem leaves_flag {P : α → Prop} {p : Prog Inner Inner.Ans α} (l : Leaves P p) (b : Bool) :
    Leaves (fun r => P r.1 ∧ (b = true → r.2 = true)) (p.serve flagger b) := by
  induction p generalizing b with
  | ret a => exact ⟨l, id⟩
  | draw q f ih => exact fun a => ih a (l a) b
  | ask z f ih =>
    exact fun v => Proof.Hops.Keygen.leaves_mono (ih v (l v) _) fun r h => ⟨h.1, fun e => h.2 (by rw [e]; rfl)⟩
theorem fixed_flag (G : Answers) (p : Prog Inner Inner.Ans α) (b : Bool) :
    (fixed G (p.serve flagger b)).map Prod.fst = fixed G p := by
  induction p generalizing b with
  | ret a => exact PMF.pure_map ..
  | draw q f ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun a => ih a b))
  | ask z f ih => exact ih _ _
end Graupel.Flat.Signer.End
