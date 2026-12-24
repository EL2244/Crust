import Glaze.Game.Quantum.Proof.Argument.Agreed.TalliedTools
/-! # The board rarely differs: the counts of the player -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open Game.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
open Common.Hop (calls_add calls_le calls_call calls_ite calls_via)
open Game.Argument (Sized eight_le)
variable {Γ : Setting} {α β : Type} {c : Ask Γ → Bool} {a e k s d o : ℕ}

/-! ## An honest opening -/
/-- From each state that meets `P`, the program makes at most `n` marked calls. -/
def Pays (c : Ask Γ → Bool) (P : Bench Γ → Prop) (p : Pen Γ α) (n : ℕ) : Prop := ∀ g, P g → Law.Calls c (up (g.pen true p)) n
theorem Pays.bind {P} {p : Pen Γ α} {f : α → Pen Γ β} {n m} (h : Pays c P p n) (h' : ∀ x, Pays c (fun _ => True) (f x) m) :
    Pays c P (p >>= f) (n + m) := fun g hg => by
  rw [Bench.pen, serve_seq, up_bind]; exact calls_add (h g hg) fun r => h' r.1 r.2 trivial
theorem Pays.each {n} {f : Fin n → Pen Γ α} (h : ∀ i, Pays c (fun _ => True) (f i) 0) : Pays c (fun _ => True) (each n f) 0 := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih => exact (h 0).bind (m := 0) fun _ => (ih fun i => h i.succ).bind (m := 0) fun _ _ _ => trivial
theorem Pays.draw {P} {l : PMF α} {f : α → Pen Γ β} {n} (h : ∀ x, Pays c P (f x) n) : Pays c P (sample l >>= f) n := fun g hg x _ => h x g hg
theorem Pays.entries {b₀ b j x salt v} {f : Unit → Pen Γ β} {n} (h : Pays c (·.toil b₀ = none) (f ()) n) :
    Pays c (·.toil b₀ = none) (writing (.entries b j x salt) v >>= f) n :=
  fun g hg => h { g with entries := update g.entries (b, j) (some (salt, x, v)) } hg
/-- The state after a try. -/
def started (g : Bench Γ) (t : Start Γ) (q : Quotients) (v : Values) (n : ℕ) : Bench Γ :=
  if true = true ∧ g.toil t.1 = none then { g with toil := update g.toil t.1 (some (t, q, v, n)) } else g
theorem pen_finish_seq (g : Bench Γ) (t q v n) (f : _ → Code₃ Γ α) : g.pen true (reading (ora₃ (.finish t q v n) >>= f)) =
    (started g t q v n).read (.finish t q v n) >>= fun w => (started g t q v n).pen true (reading (f w)) :=
  Law.map_bind (fun w => (w, started g t q v n)) ((started g t q v n).read (.finish t q v n)) fun r => r.2.pen true (reading (f r.1))
variable (h : Weighs c a e k s d o)
include h
theorem Weighs.work (t : Start Γ) (q v tries n) : Pays c (fun g => g.toil t.1 = none ∧ tries ≤ 2 ^ 20 ∨
    ∃ n₀, g.toil t.1 = some (t, q, v, n₀) ∧ n₀ ≤ n ∧ n + tries ≤ n₀ + 2 ^ 20) (reading (work t q v tries n)) 0 := by
  induction tries generalizing n with
  | zero => exact fun _ _ => trivial
  | succ j ih =>
    intro g hg
    obtain ⟨n₀, e, l, l'⟩ : ∃ n₀, (started g t q v n).toil t.1 = some (t, q, v, n₀) ∧ n₀ ≤ n ∧ n + (j + 1) ≤ n₀ + 2 ^ 20 := by
      unfold started
      rcases hg with ⟨e, l⟩ | ⟨n₀, e, l⟩
      · rw [if_pos ⟨rfl, e⟩]; exact ⟨n, update_self .., le_rfl, by omega⟩
      · rw [if_neg (by simp [e])]; exact ⟨n₀, e, l⟩
    rw [Game.work, pen_finish_seq]
    generalize started g t q v n = g' at e
    have : g'.read (.finish t q v n) = Quantum.apart (.inr (t.1, n - n₀)) := by
      simp only [Bench.read, e]
      rw [Option.filter_some, if_pos (decide_eq_true ⟨rfl, l, show n < n₀ + 2 ^ 20 by omega⟩)]; rfl
    rw [this]
    refine ⟨by simp [h.tries], fun w => Law.calls_mono (n := 0) ?_ (Nat.zero_le _)⟩
    show Law.Calls c (up (g'.pen true (reading (if w.1.1 = 0 then _ else _)))) 0
    split
    · trivial
    · exact ih _ g' (.inr ⟨n₀, e, by omega, by omega⟩)
theorem Weighs.ask {P} {z : Ora₃ Γ} (hz : z matches .mix _ | .points .. | .degree ..) {f : z.Ans → Pen Γ α} {n} (h' : ∀ x, Pays c P (f x) n) :
    Pays c P (reading (ora₃ z) >>= f) (k + n) := fun g hg => by
  have one (z : Ora₃ Γ) (f : z.Ans → Deep Γ (α × Bench Γ)) (l : ∀ x, Law.Calls c (up (f x)) n) :
      Law.Calls c (up (Quantum.apart (.inl z) >>= f)) (k + n) := by rw [up_bind]; exact calls_add (h.apart z) l
  cases z <;> first
    | exact one _ (fun x => g.pen true (f x)) fun x => h' x g hg
    | cases hz
theorem Weighs.prove (m : Faked) (id i) (x : Shown) :
    Pays c (·.toil (id, i, x.1 / Γ.ρ.K) = none) (m.prove id i x) (k + (k + (0 + (k + (0 + 0))))) := by
  unfold Faked.prove
  dsimp only
  rcases m.block (x.1 / Γ.ρ.K) with _ | ⟨leaves, f⟩
  · exact fun _ _ => trivial
  refine .draw fun ⟨y, salt⟩ => .entries ?_
  refine .draw fun later => h.ask (z := .mix _) rfl fun γ => .draw fun q => h.ask (z := .points _ _) rfl fun e => .draw fun v => .draw fun more => .draw fun n => ?_
  refine .bind (fun g hg => h.work _ q (v, more) _ n g (.inl ⟨hg, le_rfl⟩)) fun ⟨nonce, places⟩ => h.ask (z := .degree _ _) rfl fun γ' => ?_
  refine .bind (.each fun p => ?_) fun _ _ _ => trivial
  split
  · exact .draw fun ⟨top, salt⟩ _ _ => trivial
  · exact fun _ _ => trivial

/-! ## The uses -/
attribute [local irreducible] HashTree.grow HashTree.climb each front labels plants measure Opening.check
omit h in
theorem depth_le {B : ℕ} (K : 8 ≤ Γ.ρ.K) (l : B * Γ.ρ.K < 2 ^ 16) : depth Γ B ≤ 17 := by
  have := Nat.mul_le_mul_left B K
  exact Nat.clog_le_of_le_pow (by omega)
omit h in
theorem calls_draw {l : PMF α} {f : α → Ahead Γ β} {n} (h : ∀ x, Law.Calls c (f x) n) : Law.Calls c (sample l >>= f) n := fun x _ => h x
omit h in
theorem sum_makes {B N j P : ℕ} (l₁ : B * 8 ≤ N) (l₂ : N < 2 ^ 16) (l₃ : j ≤ 17) (l₄ : P ≤ 2 * (B + N)) :
    B * (8192 * s + (a * (8191 + 2) + k * 1)) + (N * s + (j * d + a * P + 0)) ≤ 17 * d + 2 ^ 13 * k + (a + s) * (2048 * N) := by
  have h₁ := Nat.mul_le_mul_right d l₃
  have h₂ := Nat.mul_le_mul_right k (show B ≤ 2 ^ 13 by omega)
  have h₃ := Nat.mul_le_mul_left a (show 8193 * B + P ≤ 2048 * N by omega)
  have h₄ := Nat.mul_le_mul_left s (show 8192 * B + N ≤ 2048 * N by omega)
  calc _ = j * d + B * k + (a * (8193 * B + P) + s * (8192 * B + N)) := by ring
    _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add (Nat.add_le_add h₁ h₂) (Nat.add_le_add h₃ h₄)
theorem Weighs.makes (K : 8 ≤ Γ.ρ.K) (g : Bench Γ) (r) {B} (pos : 0 < B) (l : B * Γ.ρ.K < 2 ^ 16) :
    Law.Calls c (makes g r B) (17 * d + 2 ^ 13 * k + (a + s) * (2048 * (B * Γ.ρ.K))) := by
  unfold Agree.makes
  refine calls_le (Hop.calls_each fun b => calls_add (h.labels _) fun _ => calls_draw fun _ => Law.calls_map.2
    (h.reads g (Game.Argument.costs_front ..) (chal_front ..))) (fun _ => calls_add (h.labels _) fun _ =>
      calls_add (m := 0) (h.plants ..) fun _ => trivial) ?_
  have l₁ := Nat.mul_le_mul_left B K
  have l₂ : 2 ^ (depth Γ B - 1) < B + B * Γ.ρ.K := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have l₃ : 2 ^ depth Γ B - 1 ≤ 2 * (B + B * Γ.ρ.K) := by
    rcases e : depth Γ B with _ | j
    · simp
    · rw [e] at l₂; simp only [Nat.add_sub_cancel] at l₂; omega
  exact sum_makes l₁ l (depth_le K l) l₃
theorem Weighs.pull (K : 8 ≤ Γ.ρ.K) (r : Root Γ) {B} (l : B * Γ.ρ.K < 2 ^ 16) : Law.Calls c (up (pull r B)) (2 ^ 13 * k + 2 ^ 28 * e) := by
  unfold Quantum.pull
  rw [up_bind, up_each]
  refine calls_le (m := 0) (Hop.calls_each (n := e * (depth Γ B + (1 + (8191 + 8192)) + (Γ.ρ.K * (depth Γ B + 1) + 0)) + k) fun b => ?_) (fun _ => trivial) ?_
  · rw [up_bind]
    refine calls_add (h.plan (calls_measure ..)) fun y => ?_
    rw [up_map, Law.calls_map]
    cases y.1
    · trivial
    · rw [Option.elim_some, up_map, Law.calls_map]; exact h.apart _
  have l₁ := Nat.mul_le_mul_left B K
  have l₂ := depth_le K l
  have l₅ := Nat.mul_le_mul_right k (show B ≤ 2 ^ 13 by omega)
  have l₆ : B * (depth Γ B + (1 + (8191 + 8192)) + (Γ.ρ.K * (depth Γ B + 1) + 0)) ≤ 2 ^ 28 := by
    calc _ = B * (depth Γ B + 16384) + B * Γ.ρ.K * (depth Γ B + 1) := by ring
      _ ≤ B * 16401 + B * Γ.ρ.K * 18 := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ _ := by omega
  generalize depth Γ B + (1 + (8191 + 8192)) + (Γ.ρ.K * (depth Γ B + 1) + 0) = X at *
  calc _ = B * k + B * X * e := by ring
    _ ≤ _ := Nat.add_le_add l₅ (Nat.mul_le_mul_right e l₆)
omit h
/-- Pools are small, and work has been done for proved blocks alone. -/
def Tidied (n : Noted Γ) (g : Bench Γ) : Prop := Sized n ∧ ∀ b, g.toil b ≠ none → b ∈ n.proved
/-- The attempts that a use commits. -/
def attempts : Use Γ → ℕ | .commit _ _ B _ => B * Γ.ρ.K | _ => 0
variable {C : Finset (Party Γ.ρ)} {cap : ℕ} {n : Noted Γ} {u : Bench Γ × Ghost Γ}
theorem look_toil {V : Trail Γ} {g : Bench Γ} {r B y} (w : Walks V.deep (g.look C r B) y) : y.2.toil = g.toil := by
  unfold Bench.look at w
  cases e : g.found r <;> rw [e] at w
  · obtain ⟨_, -, rfl⟩ := (walks_map ..).1 w; rfl
  · obtain rfl := (walks_pure ..).1 w; rfl
theorem Tidied.step (hO : Opens) (t : Tidied n u.1) {x : Use Γ} (may : n.Allows C cap x) {y}
    (w : Walks (fun _ _ => True) (runAhead C n x u) y) : Tidied (n.after x) y.2.1 := by
  obtain ⟨g, u⟩ := u
  cases x with
  | commit id i B v =>
    simp only [runAhead, Agree.makes, walks_bind, walks_pure] at w
    obtain ⟨_, -, _, ⟨_, -, _, -, _, -, rfl⟩, rfl⟩ := w
    exact ⟨t.1.update may.2.2.2.1, t.2⟩
  | accept r B =>
    replace w := (walks_bind ..).1 w
    obtain ⟨_, -, w⟩ := w
    replace w := walks_up w
    simp only [runFive, walks_bind, walks_pure] at w
    obtain ⟨_, w, _, -, rfl⟩ := w
    exact ⟨t.1.update may.1, look_toil w ▸ t.2⟩
  | prove id i x r =>
    replace w := walks_up w
    have old : Tidied (n.after (.prove id i x r)) g := ⟨t.1, fun b l => .inr (t.2 b l)⟩
    simp only [runFive, Bench.opening] at w
    cases e : g.faked (id, i) <;> rw [e] at w
    · obtain rfl := (walks_pure ..).1 w; exact old
    simp only [Option.elim_some, walks_bind] at w
    obtain ⟨_, -, w⟩ := w
    split at w
    · simp only [walks_bind, walks_pure] at w
      obtain ⟨⟨o, g'⟩, w, rfl⟩ := w
      have := (hO Γ _ g g' _ id i x.shown o (by_contra fun l => may.2.1 (t.2 _ l)) w).2.2.2.1
      exact ⟨t.1, fun b l => by_contra fun no => no (by
        by_cases same : b = (id, i, x.n / Γ.ρ.K)
        · exact .inl same
        · exact .inr (t.2 b (this b same ▸ l)))⟩
    · simp only [walks_bind, walks_pure] at w
      obtain ⟨_, rfl, rfl⟩ := w; exact old
  | verify r x v =>
    replace w := walks_up w
    simp only [runFive, walks_bind] at w
    obtain ⟨_, -, w⟩ := w
    split at w
    · simp only [walks_bind, walks_pure] at w
      obtain ⟨_, -, _, -, rfl⟩ := w; exact t
    · obtain rfl := (walks_pure ..).1 w; exact t
/-- An oracle call costs `v`, a use `w`, and a committed attempt `z`. -/
structure Rates (a e k s d o v w z : ℕ) : Prop where
  read : a + k ≤ v
  commit : ∀ N, 8 ≤ N → 18 * d + 2 ^ 13 * k + (a + s) * (2048 * N) ≤ w + z * N
  accept : o + (2 ^ 13 * k + 2 ^ 28 * e) ≤ w
  verify : 418 * a + 4 * k ≤ w
variable {v w z : ℕ}
theorem Weighs.use (h : Weighs c a e k s d o) (ρ : Rates a e k s d o v w z) (K : 8 ≤ Γ.ρ.K) (t : Tidied n u.1) {x : Use Γ}
    (may : n.Allows C cap x) : Law.Calls c (runAhead C n x u) (w + z * attempts x) := by
  obtain ⟨g, u⟩ := u
  cases x with
  | commit id i B y =>
    refine calls_le (calls_call _ h.node) (fun _ => calls_add (m := 0) (h.makes K g _ may.2.2.1 may.2.2.2.1) fun _ => trivial) ?_
    have := ρ.commit (B * Γ.ρ.K) (by have := Nat.mul_le_mul may.2.2.1 K; omega)
    simp only [attempts]; omega
  | accept r B =>
    refine calls_le (m := 2 ^ 13 * k + 2 ^ 28 * e + 0) (calls_call _ (h.note _)) (fun _ => ?_) (ρ.accept.trans (Nat.le_add_right ..))
    simp only [runFive]
    rw [up_bind]
    refine calls_add ?_ fun _ _ _ => trivial
    unfold Bench.look
    cases g.found r
    · rw [Option.elim_none, up_map, Law.calls_map]
      split; exacts [h.pull K r may.1, trivial]
    · trivial
  | prove id i x r =>
    simp only [runAhead, runFive, Bench.opening]
    cases g.faked (id, i)
    · trivial
    refine fun _ _ => ?_
    simp only [Option.elim_some]
    show Law.Calls c (up (ite _ _ _)) _
    split
    · rw [up_bind]
      exact calls_le (m := 0) (h.prove _ id i x.shown g (by_contra fun l => may.2.1 (t.2 _ l))) (fun _ => trivial) (by have := ρ.verify; omega)
    · trivial
  | verify r x y =>
    simp only [runAhead, runFive, checks]
    rw [up_bind]
    refine calls_le (m := 0) (h.reads g (Game.Argument.costs_check ..) (chal_check ..)) (fun _ => ?_) ?_
    · split
      · exact fun _ _ _ _ => trivial
      · trivial
    · have lt : (n.size r.1).getD 0 * Γ.ρ.K < 2 ^ 16 := by
        cases e : n.size r.1
        · simp
        · exact t.1 _ _ e
      have := Nat.mul_le_mul_left a (show depth Γ ((n.size r.1).getD 0) + (depth Γ ((n.size r.1).getD 0) + 383) + 1 ≤ 418 by
        have := depth_le K lt; omega)
      refine le_trans ?_ (ρ.verify.trans (Nat.le_add_right ..))
      rw [Nat.mul_comm 418, Nat.mul_comm 4]; exact (Nat.add_zero _).trans_le (Nat.add_le_add_right this _)
theorem Weighs.run (h : Weighs c a e k s d o) (ρ : Rates a e k s d o v w z) (hO : Opens) (K : 8 ≤ Γ.ρ.K) (D : Plays Γ) {q m : ℕ}
    (hq : Law.Calls Sum.isLeft D q) (hm : Law.Calls (!·.isLeft) D m) (t : Tidied n u.1) :
    Law.Calls c ((D.serve (ahead C cap).host (n, u)).bind fun r => (ahead C cap).last r.1 r.2) (v * q + w * m + z * (cap - n.count)) := by
  induction D generalizing q m n u with
  | ret => trivial
  | draw p f ih => exact fun x hx => ih x (hq x hx) (hm x hx) t
  | ask x f ih =>
    show Law.Calls c ((((ahead C cap).host x (n, u)).bind _).bind _) _
    rw [Prog.bind_assoc]
    obtain y | x := x
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q from hq.1)
      simp only [ahead, serving, Functor.map_map, Law.map_bind]
      refine calls_le (h.read u.1 y) (fun r => ih r (q := q) (m := m) (by simpa using hq.2 r) (hm.2 r) t) ?_
      have := Nat.mul_le_mul_left k (Bool.toNat_le (isChal y))
      have := ρ.read; rw [Nat.mul_add v]; omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m from hm.1)
      simp only [ahead, serving]
      split
      · next may =>
        rw [Law.map_bind]
        refine Law.calls_mono (calls_walks (h.use ρ K t may) fun r l => ih r.1 (q := q) (m := m) (hq.2 _) (by simpa using hm.2 _) (t.step hO may l)) ?_
        have : attempts x + (cap - (n.after x).count) ≤ cap - n.count := by
          cases x <;> simp only [attempts, Noted.after] <;> first | omega | (have := may.2.2.2.2.1; omega)
        have := Nat.mul_le_mul_left z this
        rw [Nat.mul_add] at this; rw [Nat.mul_add w]; omega
      · exact Law.calls_mono (ih _ (q := q) (m := m) (hq.2 _) (by simpa using hm.2 _) t) (by rw [Nat.mul_add w]; omega)

theorem tallied_of (hO : Opens) : Tallied := by
  intro Γ C cap q d h m 𝒟 row hA hN
  have all {c : Ask Γ → Bool} {a e k s j o v w z n} (l : Weighs c a e k s j o) (ρ : Rates a e k s j o v w z) (le : v * h + w * m + z * cap ≤ n) :
      ((ahead C cap).player 𝒟 ()).Caps c (Slot Want.isApart 1) q d n := by
    refine caps_of_skel (caps_serve _ (hA.2 ()) (fun f s hf => Extract.slot_front (ahead_answers C cap) hf s) _) ?_
    rw [Extract.Front.player, skel_served]
    exact Law.calls_mono (l.run ρ hO (eight_le row) _ (hA.2 ()).skel hN ⟨fun _ _ h => (nomatch h), fun _ h => (h rfl).elim⟩) le
  refine ⟨all (a := 1) (e := 0) (k := 0) (s := 0) (j := 0) (o := 0) (v := 1) (w := 2 ^ 9) (z := 2 ^ 12) ?_ ?_ ?_,
    all (a := 0) (e := 1) (k := 0) (s := 0) (j := 0) (o := 0) (v := 0) (w := 2 ^ 28) (z := 0) ?_ ?_ ?_,
    all (a := 0) (e := 0) (k := 1) (s := 0) (j := 0) (o := 0) (v := 1) (w := 2 ^ 14) (z := 0) ?_ ?_ ?_,
    all (a := 0) (e := 0) (k := 0) (s := 1) (j := 1) (o := 0) (v := 0) (w := 0) (z := 2 ^ 12) ?_ ?_ ?_,
    all (a := 0) (e := 0) (k := 0) (s := 0) (j := 1) (o := 1) (v := 0) (w := 18) (z := 0) ?_ ?_ ?_⟩
  all_goals first
    | exact ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => Bool.toNat_le _, fun _ => decide_eq_false, fun _ => rfl, le_rfl, le_rfl, fun _ => le_rfl⟩
    | exact ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl, fun _ => rfl, le_rfl, le_rfl, fun _ => le_rfl⟩
    | exact ⟨by omega, fun _ _ => by omega, by omega, by omega⟩
    | (simp only [digestReads, argumentCalls, extractions, challengeReads]; omega)
    | omega

end Glaze.Game.Quantum.Argument.Agree
