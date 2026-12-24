import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftCorePhase
import Ml87.Glaze.Common.Tools.OracleTable
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftCoreHash` at the constants of ML-DSA-87.
/-! # The two steps on the hash, with calls before the shift -/
noncomputable section
namespace Glaze.Game.Generated.Phases
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest JointTest.Proof
open Common.Hop (play)
open scoped ENNReal
variable {T : JointTest.Test} {α β S : Type} {pub : Pair → Public}

/-! ## Fresh values at the points of attempts -/
def onBox (X : Prog (Below S) (Below.Ans S) α) : Prog (Hop.Redraw.Call Bytes (List High × S)) (Hop.Redraw.Call.Reply Out) α :=
  X.via fun | .inl x => call x | .inr e => e.elim
theorem calls_onBox {X : Prog (Below S) (Below.Ans S) α} {n : ℕ} (h : Law.Calls (onBelow asks) X n) : Law.Calls asks (onBox X) n := by
  induction X generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | e
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact e.elim
theorem law_onBox (C : Caps) (g : Bytes → Out) (new : Bool) (X : Prog (Below S) (Below.Ans S) α) (s) :
    lawWith (fun x s => fixed (V := fun _ => Out) g (boxHost C new x s)) (onBox X) s = lawWith (redraw C g new) X s := by
  rw [← law_aside C g new (fun e => e.elim) (fun _ => none)]
  refine congrArg (lawWith _ · s) ?_
  induction X with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih =>
    rcases x with x | e
    · exact congrArg (Prog.ask x) (funext ih)
    · exact e.elim
/-- The chance that a player of the game on redrawn points wins under the function `g`. -/
def winning (C : Caps) (g : Bytes → Out) (new : Bool) (X : Prog (Below S) (Below.Ans S) Bool) : ℝ≥0∞ :=
  mean (lawWith (redraw C g new) X (0, fun _ => none)) fun r => ind (r.1 = true)
theorem chance_onBox (C : Caps) (new : Bool) (X : Prog (Below S) (Below.Ans S) Bool) {p : P Prop}
    (h : ∀ g, winning C g new X = fixed (V := fun _ => Out) g p True) :
    (Hop.Redraw.game Out new C.Q C.ε).chance (fun _ => onBox X) = Pr p := by
  have e : Hop.Redraw.game (X := Bytes) (S := List High × S) Out new C.Q C.ε = Game.on (fun _ => Common.unif Out)
      (pure ((), 0, fun _ => none)) (boxHost C new) fun b _ => pure (b && decide True) := by
    unfold Hop.Redraw.game Hop.box; congr 1
    · funext x s; cases x <;> rfl
    · funext b s; simp
  rw [e, (Hop.fixes ..).2.1]
  refine lazy_same fun g => Eq.trans ?_ (h g)
  rw [play, pure_bind, fixed_bind, fixed_lawWith, law_onBox]
  exact mean_congr _ fun r _ => by rcases r with ⟨_ | _, _⟩ <;> simp [fixed_pure, ind]
theorem odds_phase {C : Caps} {g : Bytes → Out} {new : Bool} {X : Pair → After T α → Prog (Below S) (Below.Ans S) Bool}
    {p : Pair → After T α → P Prop} (h : ∀ w B, winning C g new (X w B) = fixed (V := fun _ => Out) g (p w B) True) (A : OnLate T α) :
    winning C g new (phase KeyOnly.look pub (pure false) X A) = fixed (V := fun _ => Out) g (phase call pub (pure False) p A) True := by
  induction A with
  | ret a => exact ((mean_lawWith_pure ..).trans (ind_neg Bool.false_ne_true)).trans (fixed_false g).symm
  | draw l k ih => exact (mean_bind ..).trans (mean_congr l fun b _ => ih b)
  | ask x k ih =>
    rcases x with x | c | w
    · refine Eq.trans ?_ (ih (g x))
      rw [winning, phase, lawWith_seq, law_look, PMF.pure_bind]; rfl
    · exact ih _
    · exact h w _
/-- **Writing fresh values**, for a run in two phases. -/
theorem fresh_phase (C : Caps) (hε : 0 ≤ C.ε) {X : Pair → After T α → Prog (Below S) (Below.Ans S) Bool}
    {p : Bool → Pair → After T α → P Prop} (h : ∀ b g w B, winning C g b (X w B) = fixed (V := fun _ => Out) g (p b w B) True) {j e : ℕ}
    (hX : ∀ w B q m, Law.Calls Sum.isLeft B q → Law.Calls Sum.isRight B m → Law.Calls (onBelow asks) (X w B) (q + m * j + e))
    {A : OnLate T α} {q m : ℕ} (hq : Law.Calls Sum.isLeft A q) (hm : Law.Calls Sum.isRight A m) :
    law (phase call pub (pure False) (p false) A) (fun _ => none) True ≤
      law (phase call pub (pure False) (p true) A) (fun _ => none) True + .ofReal ((q + m * j + e : ℕ) * C.Q * C.ε) := by
  have near := Hop.Rule.redraws Hop.fixes _ _ Out (fun _ => onBox (phase KeyOnly.look pub (pure false) X A)) (.counted (q + m * j + e))
    C.Q C.ε false hε (Hop.Pass.meetsCounted _ _ fun _ => by
      convert calls_onBox (calls_phase (pub := pub) (idle := false) calls_look hX hq hm) using 1; funext x; cases x <;> rfl)
  rw [chance_onBox C _ _ fun g => odds_phase (h _ g) A, chance_onBox C _ _ fun g => odds_phase (h _ g) A] at near
  simp only [Near, Gains.counted, add_zero, Nat.cast_one, one_mul, Nat.cast_zero] at near
  have pos : 0 ≤ ((q + m * j + e : ℕ) : ℝ) * C.Q * C.ε := by positivity
  have le := (Real.sqrt_le_sqrt_iff (add_nonneg ENNReal.toReal_nonneg pos)).1 near
  refine (ENNReal.ofReal_toReal (law_top _)).ge.trans ((ENNReal.ofReal_le_ofReal le).trans ?_)
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg pos, ENNReal.ofReal_toReal (law_top _)]
  rfl
/-- The calls of the relay. -/
theorem calls_relaying (F : Signer) (C : Caps) {w : ℕ} (step : ∀ k x s, (F.step k x s).Calls (fun _ => true) w)
    {B : Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) α} {q m e : ℕ} (hq : Law.Calls Sum.isLeft B q) (hm : Law.Calls Sum.isRight B m)
    (s) {last : α × Key × F.State × List Bytes → Prog (Below F.Side) (Below.Ans F.Side) β} (hl : ∀ r, (last r).Calls (onBelow asks) e) :
    Law.Calls (onBelow asks) (B.serve (relaying F C) s >>= last) (q + m * ((C.m + 2) * w) + e) := by
  have := spends_two (c := onBelow asks) (h := relaying F C) (Φ := fun _ => 0) (j := (C.m + 2) * w)
    (fun x s n => spends_mono (spends_of (calls_look x).map (leaves_true _) n) (by omega) fun _ _ _ e y => by have := y.1; omega)
    (fun x s n => spends_mono (spends_of (Prog.Calls.serve (calls_relay C _) (step ..) _).map (leaves_true _) n) (by omega)
      fun _ _ _ e y => by have := y.1; omega) hq hm s 0
  exact law_calls_bind (spends_mono this (by omega) fun _ _ _ _ _ => trivial) fun r => (hl r).law

/-! ## Values that meet -/
/-- A value of the table agrees in 64 bytes with another value or with its own point. -/
def Meet (U : Table) : Prop := ∃ x v, U x = some v ∧ (take 64 v = x.take 64 ∨ ∃ y u, x ≠ y ∧ U y = some u ∧ take 64 v = take 64 u)
/-- The sum of `n` numbers from `s + 1` on. -/
def steps : ℕ → ℕ → ℕ | _, 0 => 0 | s, n + 1 => s + 1 + steps (s + 1) n
theorem steps_eq (s n : ℕ) : 2 * steps s n = 2 * s * n + n * (n + 1) := by
  induction n generalizing s with
  | zero => simp [steps]
  | succ n ih => rw [steps, Nat.mul_add, ih]; ring
theorem meet_step (x : Bytes) (U : Table) {s : ℕ} (hU : Tab.size (V := fun _ => Out) U ≤ s) :
    mean (ro (fun _ => Common.unif Out) x U) (fun r => ind (Meet r.2)) ≤ ind (Meet U) + (s + 1 : ℕ) / 2 ^ 512 := by
  rcases h : U x with _ | w
  on_goal 2 => rw [ro_some _ h, mean_pure]; exact le_self_add
  let M : Set Bytes := insert (x.take 64) ((fun y => take 64 ((U y).getD 0)) '' Tab.dom (V := fun _ => Out) U)
  have card : M.encard ≤ (s + 1 : ℕ) :=
    (Set.encard_insert_le ..).trans (by push_cast; gcongr; exact (Set.encard_image_le ..).trans hU)
  rw [ro_none _ h, mean_map]
  refine (mean_mono _ (g' := fun v => ind (Meet U) + ind (take 64 v ∈ M)) fun v _ => ?_).trans ?_
  · refine (ind_mono ?_).trans (ind_or_le ..)
    rintro ⟨z, a, e, l⟩
    dsimp only at e l
    have old {I : DecidableEq Bytes} {y u} (ne : y ≠ x) (e : @update _ (fun _ => Option Out) I U x (some v) y = some u) : U y = some u :=
      (update_of_ne ne ..).symm.trans e
    have mem {y u} (e : U y = some u) : take 64 u ∈ M := .inr ⟨y, by simp [Tab.dom, e], by simp [e]⟩
    by_cases hz : z = x
    · subst hz
      obtain rfl : v = a := by simpa using e
      rcases l with l | ⟨y, u, ne, e', l⟩
      · exact .inr (.inl l)
      · exact .inr (l ▸ mem (old ne.symm e'))
    · rcases l with l | ⟨y, u, ne, e', l⟩
      · exact .inl ⟨z, a, old hz e, .inl l⟩
      · by_cases hy : y = x
        · subst hy
          obtain rfl : v = u := by simpa using e'
          exact .inr (l ▸ mem (old hz e))
        · exact .inl ⟨z, a, old hz e, .inr ⟨y, u, ne, old hy e', l⟩⟩
  · rw [mean_add, mean_const]
    exact add_le_add_right (mean_take_set 64 (by norm_num) M _ card) _
theorem meet_le {p : P α} {n : ℕ} (hp : Law.Calls (fun _ => true) p n) (U : Table) {s : ℕ} (hU : Tab.size (V := fun _ => Out) U ≤ s) :
    mean (lawWith (ro fun _ => Common.unif Out) p U) (fun r => ind (Meet r.2)) ≤ ind (Meet U) + (steps s n : ℕ) / 2 ^ 512 := by
  induction p generalizing n U s with
  | ret a => exact (mean_pure ..).le.trans le_self_add
  | draw l k ih => exact (mean_bind ..).le.trans (mean_le _ fun b hb => ih b (hp b hb) U hU)
  | ask x k ih =>
    obtain ⟨n, rfl⟩ : ∃ v, n = v + 1 := ⟨n - 1, by have : 1 ≤ n := hp.1; omega⟩
    refine (mean_bind ..).le.trans ((mean_mono _ fun r hr => ih r.1 (n := n) (s := s + 1) (hp.2 r.1) r.2
      ((ro_size _ hr).trans (by push_cast; gcongr))).trans ?_)
    rw [mean_add_const, steps, Nat.cast_add (s + 1), ENNReal.add_div, ← add_assoc]
    exact add_le_add_left (meet_step x U hU) _
/-- A true result shows values that meet. -/
def Shows (p : P Prop) : Prop := ∀ U, ∀ r ∈ (lawWith (ro fun _ => Common.unif Out) p U).support, r.1 → Meet r.2
theorem Shows.after (p : P α) {f : α → P Prop} (h : ∀ a, Shows (f a)) : Shows (p >>= f) := fun _ r hr =>
  let ⟨x, _, hx⟩ := mem_lawWith_seq.1 hr; h x.1 x.2 r hx
theorem shows_phase {go : Pair → After T α → P Prop} (h : ∀ w B, Shows (go w B)) (A : OnLate T α) :
    Shows (phase call pub (pure False) go A) := by
  induction A with
  | ret a => intro U r hr e; obtain rfl := mem_lawWith_pure.1 hr; exact e.elim
  | draw l k ih => exact .after (sample l) ih
  | ask x k ih =>
    rcases x with x | c | w
    · exact .after (call x) ih
    · exact ih _
    · exact h w _
theorem Shows.le {p : P Prop} (h : Shows p) {n : ℕ} (hp : Law.Calls (fun _ => true) p n) :
    law p (fun _ => none) True ≤ .ofReal ((n + 1) ^ 2 / 2 ^ 513) := by
  have := meet_le hp (fun _ => none) (s := 0) (by simp [Tab.size, Tab.dom])
  rw [ind_neg (by simp [Meet]), zero_add] at this
  rw [law_eq_lazy, lazy_eq_lawWith, ← mean_ind_true, mean_map]
  refine (mean_ind_mono _ (h _)).trans (this.trans ?_)
  have e : (steps 0 n : ℝ) * 2 ≤ (n + 1) ^ 2 := by
    have : steps 0 n * 2 ≤ (n + 1) ^ 2 := by have := steps_eq 0 n; nlinarith
    exact_mod_cast this
  rw [← ENNReal.ofReal_natCast, show (2 : ℝ≥0∞) ^ 512 = .ofReal (2 ^ 512) by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [pow_succ (2 : ℝ) 512, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 512 = u at *
  nlinarith
theorem seen_kept (l : List Bytes) (U : Table) : ∀ r ∈ (lawWith (ro fun _ => Common.unif Out) (KeyOnly.seen l) U).support,
    (∀ e ∈ r.1, r.2 e.1 = some e.2) ∧ ∀ x v, U x = some v → r.2 x = some v := by
  unfold KeyOnly.seen
  induction l generalizing U with
  | nil => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ _ h => h⟩
  | cons x l ih =>
    intro r hr
    rw [List.mapM_cons, bind_map_left, mem_lawWith_seq] at hr
    obtain ⟨y, hy, hr⟩ := hr
    obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    rw [lawWith_call] at hy
    obtain ⟨e1, e2⟩ := mem_ro _ hy
    obtain ⟨i1, i2⟩ := ih _ z hz
    refine ⟨List.forall_mem_cons.2 ⟨i2 _ _ (by simp [e1]), i1⟩, fun x' v h => i2 _ _ ?_⟩
    by_cases e : x' = x
    · subst e; simp [e1, e2 v h]
    · simp [e1, e, h]

variable (F : Signer) (B : KeyOnly.Forger F) (k : Public)
/-- The run beside the simulator, won if the values that give `tr` and the `μ` of the messages meet. -/
def meeting : P Prop := do
  let o ← call k.pk.encode
  let r ← B.serve (simHost F k) (F.simStart, [], fun _ => none)
  let l ← KeyOnly.seen (points k.pk (take 64 o) (r.1.1 :: r.2.2.1))
  pure (∃ a ∈ l, take 64 a.2 = a.1.take 64 ∨ ∃ b ∈ l, a.1 ≠ b.1 ∧ take 64 a.2 = take 64 b.2)
theorem shows_meeting : Shows (meeting F B k) := by
  refine .after _ fun o => .after _ fun r U y hy e => ?_
  obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
  obtain rfl := mem_lawWith_pure.1 hy
  obtain ⟨a, ha, e⟩ := e
  have kept := (seen_kept _ U z hz).1
  exact ⟨a.1, a.2, kept a ha, e.imp_right fun ⟨b, hb, ne, e⟩ => ⟨b.1, b.2, ne, kept b hb, e⟩⟩
variable {F B}
theorem calls_meeting {w q m : ℕ} (sim : ∀ k x s, (F.sim k x s).Calls (fun _ => true) w ∧ Leaves (·.1.2.length ≤ w) (F.sim k x s))
    (hq : Law.Calls Sum.isLeft B q) (hm : Law.Calls Sum.isRight B m) :
    Law.Calls (fun _ => true) (meeting F B k) (q + m * (4 * w) + 3) := by
  have := spends_two (c := fun _ => true) (h := simHost F k) (Φ := fun s => s.2.1.length) (j := 4 * w)
    (fun x s n => spends_bind (spends_mono (spends_of (calls_read s.2.2 x) (leaves_true _) (s.2.1.length + n)) (by omega)
      fun _ _ _ e y => y.1.trans e)) (spends_simHost sim k) hq hm (F.simStart, [], fun _ => none) 2
  refine ⟨by show 1 ≤ _; omega, fun o => calls_of_spends (P := fun _ _ => True) (KeyOnly.spends_bind
    (p := B.serve (simHost F k) (F.simStart, [], fun _ => none)) (spends_mono this (le_of_eq rfl) fun r a b e y => ?_))⟩
  refine spends_mono (spends_true ((calls_mapM (fun _ => (Prog.Calls.call_one _).map) _).bind fun _ => Prog.Calls.pure _ 0)) ?_
    fun _ _ _ _ _ => trivial
  simp only [points, List.length_cons, List.length_map]; omega
variable (B)
/-- A win beside the simulator is a key-only forgery, or values meet. -/
theorem wins_le (g : Bytes → Out) : mean (simRun F B g k) (fun r => ind (wins g k.pk r.1 r.2.2)) ≤
    fixed (V := fun _ => Out) g (toNma F B k >>= fun a => accepts call 75 k.pk a.1 a.2) True +
      fixed (V := fun _ => Out) g (meeting F B k) True := by
  have e : fixed (V := fun _ => Out) g (meeting F B k) True = mean (simRun F B g k) fun r =>
      ind (∃ x ∈ points k.pk (tr g k.pk) (r.1.1 :: r.2.2.1), take 64 (g x) = x.take 64 ∨
        ∃ y ∈ points k.pk (tr g k.pk) (r.1.1 :: r.2.2.1), x ≠ y ∧ take 64 (g x) = take 64 (g y)) := by
    simp only [meeting, fixed_bind, fixed_call, fixed_seen, PMF.pure_bind, fixed_pure, bind_true, pure_true,
      simRun, tr, List.mem_map, exists_exists_and_eq_and]
  have e' : fixed (V := fun _ => Out) g (toNma F B k >>= fun a => accepts call 75 k.pk a.1 a.2) True =
      mean (simRun F B g k) fun r => ind (acc g k.pk r.1.1 r.1.2) := by
    simp only [toNma, fixed_bind, fixed_map, fixed_accepts (fixed_call g), bind_true, pure_true, KeyOnly.mean_map', simRun]
  rw [e, e', ← mean_add]
  refine mean_mono _ fun r hr => ?_
  have tidy : Tidy g k.pk r.2.2 := by
    refine fixed_keeps g (simHost F k) (fun s => Tidy g k.pk s.2) (fun x s hs r hr => ?_) B _ tidy_start r hr
    rcases x with x | c
    · rw [simHost, fixed_map, fixed_read, PMF.pure_map, PMF.mem_support_pure_iff] at hr; exact hr ▸ hs
    · simp only [simHost, fixed_bind, fixed_record, PMF.pure_bind, fixed_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hr
      obtain ⟨y, -, rfl⟩ := hr; exact hs.recorded _
  refine (ind_mono fun w => (forward tidy w).imp_right ?_).trans (ind_or_le ..)
  rintro (⟨x, hx, y, hy, e, ne⟩ | e)
  · exact ⟨x, hx, .inr ⟨y, hy, ne, e⟩⟩
  · exact ⟨_, List.mem_cons_self, .inl e⟩
end Glaze.Game.Generated.Phases
