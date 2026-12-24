import HelpedWhiteout.Proof.Boxes
import ShortLived.Proof.VeiledTop
/-! # An adapter from labels to handles, and a simulation that pays for a rare draw -/
noncomputable section
namespace HelpedWhiteout.Seal
open Common Common.Hop Classical Function ShortLived
open scoped ENNReal

section General
variable {Q Q' Z α σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V V' : Z → Type}
theorem val_le_one {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (one : ∀ a s, fin a s ≤ 1) (p : Prog Q R α) (s : σ) :
    val h fin p s ≤ 1 := val_le_falls (fun _ => 1) one (fun _ _ => (avg_const ..).le) p s
/-- A simulation with a count of calls, in which each counted call may cost `ε`. -/
theorem val_le_rare {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    {o : Q → Bool} (Rel : ℕ → σ → τ → Prop) (ε : ℝ≥0∞) (one : ∀ a s, fin a s ≤ 1) (last : ∀ n a s t, Rel n s t → fin a s ≤ fin' a t)
    (step : ∀ n x s t F F' c, Rel (n + (o x).toNat) s t → (∀ y, F y ≤ 1) →
      (∀ r s' t', Rel n s' t' → F (r, s') ≤ F' (r, t') + c) → mean (h x s) F ≤ mean (h' x t) F' + c + (o x).toNat * ε)
    (p : Prog Q R α) : ∀ n s t, Law.Calls o p n → Rel n s t → val h fin p s ≤ val h' fin' p t + n * ε := by
  induction p with
  | ret a => intro n s t _ r; rw [val_ret, val_ret]; exact (last n a s t r).trans le_self_add
  | draw q k ih =>
    intro n s t c r; rw [val_draw, val_draw]
    exact (mean_mono q fun b hb => ih b n s t (c b hb) r).trans_eq ((mean_add ..).trans (congrArg _ (mean_const ..)))
  | ask x k ih =>
    intro n s t c r; rw [val_ask, val_ask]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' c.1
    refine (step n x s t _ (fun r => val h' fin' (k r.1) r.2) (n * ε) r (fun y => val_le_one one ..) fun y s' t' r' =>
      ih y n s' t' (by simpa using c.2 y) r').trans_eq ?_
    rw [Nat.cast_add, add_mul, add_assoc]; rfl
theorem fixed_route (m : (z : Z) → V z → V' z) (g : (z : Z) → V z) (p : Prog Z V' α) :
    fixed g (p.via fun z => m z <$> call z) = fixed (fun z => m z (g z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact ih _
/-- A bound at each fixed table, between games whose tables differ by a map of each value. -/
theorem chance_le_add [∀ z, Countable (V z)] {ν : (z : Z) → PMF (V z)} {ν' : (z : Z) → PMF (V' z)} (m : (z : Z) → V z → V' z)
    (hm : ∀ z, (ν z).map (m z) = ν' z) {s : σ} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Bool} {t : τ}
    {h' : (x : Q) → τ → Prog Z V' (R x × τ)} {l' : α → τ → Bool} {A : Unit → Prog Q R α} {d : ℝ≥0∞} (hd : d ≠ ⊤)
    (e : ∀ g, val (fun x s => fixed g (h x s)) (fun a s => PMF.pure (l a s) true) (A ()) s ≤
      val (fun x t => fixed (fun z => m z (g z)) (h' x t)) (fun a t => PMF.pure (l' a t) true) (A ()) t + d) :
    (Game.on ν (pure ((), s)) h fun a s => pure (l a s)).chance A ≤
      (Game.on ν' (pure ((), t)) h' fun a t => pure (l' a t)).chance A + d.toReal := by
  rw [chance_on, chance_on, ← tables.1 _ _ _ _ _ ν' ν id m _ injective_id hm,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) hd]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, hd⟩) ?_
  refine le_trans (lazy_le ν _ _ (pure false) 1 d fun g => ?_) (by simp [lazy_pure]; rfl)
  rw [one_mul, fixed_pure]
  refine (fixed_run g h (fun a s => pure (l a s)) (A ()) s).trans_le ((e g).trans (add_le_add (le_trans (le_of_eq ?_) le_self_add) le_rfl))
  exact (fixed_run _ h' (fun a t => pure (l' a t)) (A ()) t).symm.trans (congrArg (· true) (fixed_route m g _).symm)
/-- A host that makes two marked calls for a call of one class and one for a call of another. -/
theorem calls_two {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {o o' : Q → Bool} {c : Q' → Bool}
    (e : ∀ x s, Law.Calls c (h x s) (2 * (o x).toNat + (o' x).toNat)) {p : Prog Q R α} {l n : ℕ} (s : σ)
    (a : Law.Calls o p l) (b : Law.Calls o' p n) : Law.Calls c (p.serve h s) (2 * l + n) := by
  induction p generalizing s l n with
  | ret a => trivial
  | draw q k ih => exact fun y hy => ih y s (a y hy) (b y hy)
  | ask x k ih =>
    exact calls_le (p := h x s) (e x s) (fun r => ih r.1 r.2 (a.2 r.1) (b.2 r.1)) (by have := a.1; have := b.1; omega)
end General

variable {St Sd D W P : Type} {n : ℕ}
/-- The used labels; the handle and digest of each commitment that is not shown; and whether a look found such a digest. -/
structure Desk (St D : Type) (n : ℕ) where (used : List St) (live : St → Option (Fin n × D)) (hit : Prop)
abbrev Below (St Sd D W P : Type) (n : ℕ) := Veiled.Call (Fin n) Sd D W fun _ : St => P
/-- A label gets the next handle at its commitment, and a look also notes the digest that it found. -/
def adapt : (c : Sealed.Call St Sd W P) → Desk St D n → Prog (Below St Sd D W P n) Veiled.Call.Reply (c.Reply D × Desk St D n)
  | .ask x o, a => .ask (.ask x o) fun v => .ret (v, a)
  | .look x o, a => .ask (.look x o) fun v => .ask (.note x v.1) fun _ =>
      .ret (v, { a with hit := a.hit ∨ ∃ e ∈ a.live x, e.2 = v.1 })
  | .commit x p f, a => if h : x ∉ a.used ∧ a.used.length < n then .ask (.commit ⟨_, h.2⟩ x p f) fun r =>
      .ret (r, ⟨x :: a.used, update a.live x (r.map fun v => (⟨_, h.2⟩, v.1)), a.hit⟩) else .ret (none, a)
  | .show x, a => (a.live x).elim (.ret (none, a)) fun e => .ask (.show e.1) fun r => .ret (r, { a with live := update a.live x none })
/-- If `strict` holds, the adapter also asks that no look found the digest of a commitment that was not shown. -/
def layer (St Sd D W P : Type) (n : ℕ) (strict : Prop) :=
  Sealed.plain (R := Sealed.Call.Reply (St := St) (Sd := Sd) (W := W) (P := P) D) (⟨[], fun _ => none, False⟩ : Desk St D n) adapt
    fun (b : Bool) a => b && decide (strict → ¬ a.hit)
variable {B : Caller (Sealed.Call.Reply (St := St) (Sd := Sd) (W := W) (P := P) D)} {strict : Prop}
theorem layer_counts {l m : ℕ} (a : Law.Calls Sealed.Call.isLook (B ()) l) (b : Law.Calls Sealed.Call.isCommit (B ()) m) :
    Law.Calls Veiled.Call.counts ((layer St Sd D W P n strict).run B ()) (2 * l + m) := by
  rw [layer, Sealed.run_plain]
  refine Law.calls_map.2 (calls_two (fun c s => ?_) _ a b)
  rcases c with ⟨x, o⟩ | ⟨x, o⟩ | ⟨x, p, f⟩ | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · simp only [adapt]; split_ifs
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · simp only [adapt]; cases s.live x
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
theorem layer_bounds {m : ℕ} {v : Gains} (b : Law.Calls Sealed.Call.isCommit (B ()) m) (hv : v.Bounds Sealed.Call.isAsk B) :
    (v.under id 0).Bounds Veiled.Call.isAsk ((layer St Sd D W P n strict).run B) := by
  refine (passes _ _ _ _ _ _ _ _ (layer St Sd D W P n strict) Sealed.Call.isAsk _ id fun c s hc => ?_).1
    ⟨⟨[], fun _ => none, False⟩⟩ B v 0 (Veiled.own_counted _ _ _ (w := 0) b (fun c s hc => ?_) (by simp)) hv
  · cases c with
    | ask x o => exact ⟨call (Sum.inl (Veiled.Call.ask x o)), rfl, fun k => weigh_below rfl le_rfl⟩
    | _ => cases hc
  · rcases c with ⟨x, o⟩ | ⟨x, o⟩ | ⟨x, p, f⟩ | x
    · exact absurd rfl hc
    · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
    · simp only [adapt]; split_ifs
      exacts [⟨Nat.zero_le _, fun _ => trivial⟩, trivial]
    · simp only [adapt]; cases s.live x
      exacts [trivial, ⟨Nat.zero_le _, fun _ => trivial⟩]
end HelpedWhiteout.Seal
