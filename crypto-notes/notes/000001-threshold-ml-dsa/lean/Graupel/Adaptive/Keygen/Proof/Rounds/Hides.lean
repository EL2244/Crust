import Graupel.Adaptive.Keygen.Proof.Rounds.Plan
import Graupel.Adaptive.Keygen.Proof.Costs
import MoulinUnaided.Proof.EngineWire.Toss
import Common.Channels.Proof.LayerBase
/-! # All rounds on real messages: the tosses become ideal for one party -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Finset Function Common Common.Threshold Common.Hop MoulinUnaided.EngineWire
open Common.Channels (win)
open Graupel.Keygen.Links (both inLeft win_inLeft Hosting)
open Graupel.Keygen.Whole.Counting (serve_one)
open Net (Seat)
open Counting
open scoped ENNReal
set_option exponentiation.threshold 600

/-! ## Counts -/
section
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem calls_none (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem law_inLeft (g : Hosting R σ) {o : Q ⊕ Q' → Bool} {p : Prog (Q ⊕ Q') (Two R R') α} {n : ℕ} (e : Law.Calls o p n) (s : σ) :
    Law.Calls (fun x => o (.inr x)) (inLeft g p s) n := by
  induction p generalizing s n with
  | ret a => trivial
  | draw p k ih => exact fun b m => ih b (e b m) s
  | ask x k ih =>
    cases x
    exacts [fun r _ => Law.calls_mono (ih r.1 (e.2 _) _) (Nat.sub_le ..), ⟨e.1, fun r => ih r (e.2 r) s⟩]
/-- Draws outside the supports can be cut off, for two counts at once. -/
theorem prune₂ {o o' : Q → Bool} {p : Prog Q R α} {n n' : ℕ} (e : Law.Calls o p n) (e' : Law.Calls o' p n') :
    ∃ p' : Prog Q R α, p'.Calls o n ∧ p'.Calls o' n' ∧ p.Same p' := by
  induction p generalizing n n' with
  | ret a => exact ⟨.ret a, trivial, trivial, .refl _⟩
  | draw l k ih =>
    choose f hf using fun b (hb : b ∈ l.support) => ih b (e b hb) (e' b hb)
    obtain ⟨b₀, h₀⟩ := l.support_nonempty
    refine ⟨.draw l fun b => if hb : b ∈ l.support then f b hb else f b₀ h₀, fun b => ?_, fun b => ?_,
      .sample_right l (f' := fun b => if hb : b ∈ l.support then f b hb else f b₀ h₀) fun b hb => ?_⟩
    · dsimp only; split; exacts [(hf ..).1, (hf ..).1]
    · dsimp only; split; exacts [(hf ..).2.1, (hf ..).2.1]
    · rw [dif_pos hb]; exact (hf b hb).2.2
  | ask x k ih =>
    choose f hf using fun r => ih r (e.2 r) (e'.2 r)
    exact ⟨.ask x f, ⟨e.1, fun r => (hf r).1⟩, ⟨e'.1, fun r => (hf r).2.1⟩, .call_right x fun r => (hf r).2.2⟩
end
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N}
section
variable {Q : Type} {R : Q → Type} {P : Parts T J F R} {o : Q → Bool} {a b : ℕ} (later : ∀ x, Law.Calls o (P.later x) 0)
  (tag : ∀ z, Law.Calls o (P.tag z) 0) (begin : ∀ j i w, Law.Calls o (P.begin j i w) 0) (goes : ∀ j i r x y w, Law.Calls o (P.goes j i r x y w) 0)
  (enter : ∀ j i k, Law.Calls o (P.enter j i k) 0) (toss : ∀ x, Law.Calls o (P.toss x) (match x with | .G _ => a | _ => b))
include tag in
theorem tags_calls (l i e d x) : Law.Calls o (tags P.tag l i e d x) 0 :=
  calls_each (n := 0) fun _ => calls_ite (tag _) trivial
include tag in
theorem tested_calls (C l i e d x t) : Law.Calls o (tested P.tag C l i e d x t) 0 :=
  Law.calls_map.2 (calls_each (n := 0) fun _ => calls_ite (Law.calls_map.2 (tag _)) trivial)
include tag toss in
theorem emit_calls (u j i l ns d y) : Law.Calls o (emit P u j i l ns d y) b := by
  refine calls_add (m := 0) ?_ fun x => calls_add (n := 0) (m := 0) ?_ fun _ => trivial
  · generalize Option.filter _ _ = e
    cases e; exacts [trivial, Law.calls_map.2 (toss _)]
  · generalize Option.bind _ _ = e
    cases e; exacts [trivial, tags_calls tag ..]
def isHash : Move T J F → Bool | .late (.hash _) | .hash _ => true | _ => false
def isEarly : Move T J F → Bool | .begin .. | .reply .. | .opening .. => true | _ => false
include later tag begin goes enter toss in
theorem moves_steps (C x u) : Law.Calls o (moves n P C x u) (a * (isHash x).toNat + 3 * b * (isEarly x).toNat) := by
  have zero {α : Type} {p : Prog Q R α} {k} (e : Law.Calls o p 0) : Law.Calls o p k := Law.calls_mono e (Nat.zero_le _)
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨s, j⟩
  · refine zero ?_
    rcases x with x | z | x | ⟨i, _ | _⟩ | i | z | _ <;> try exact Law.calls_map.2 (later _)
    · show Law.Calls o ((u.went i).elim _ _) 0; cases u.went i; exacts [trivial, Law.calls_map.2 (later _)]
    · trivial
  · exact zero (calls_ite trivial (Law.calls_map.2 (begin ..)))
  · exact calls_ite trivial (calls_le (toss (.commit ..)) (fun _ => calls_add (toss (.commit ..)) fun _ =>
      calls_add (m := 0) (toss (.commit ..)) fun _ => trivial) (by simp only [isHash, isEarly, Bool.toNat_true, Bool.toNat_false]; omega))
  · show Law.Calls o (Option.elim _ _ _) _
    generalize Option.bind _ _ = y
    rcases y with _ | ⟨y, e, ns⟩
    · trivial
    refine calls_ite trivial (calls_le (n := 0) (m := b + b) ?_ (fun ok => calls_ite trivial (calls_add ?_ ?_))
      (by simp only [isHash, isEarly, Bool.toNat_true, Bool.toNat_false]; omega))
    · cases e; exacts [trivial, tested_calls tag ..]
    · generalize Option.filter _ _ = e
      cases e; exacts [trivial, toss _]
    · rintro (_ | x)
      exacts [trivial, calls_le (goes ..) (fun _ => emit_calls tag toss ..) (zero_add _).le]
  · show Law.Calls o (Option.elim _ _ _) _
    generalize Option.bind _ _ = y
    rcases y with _ | ⟨y, k⟩
    · trivial
    exact zero (calls_ite trivial (calls_add (n := 0) (m := 0) (tested_calls tag ..) fun _ => calls_ite trivial (Law.calls_map.2 (enter ..))))
  · exact Law.calls_map.2 (Law.calls_mono (toss (.G x)) (by simp [isHash, isEarly]))
  · exact zero (calls_ite (Law.calls_map.2 (tag _)) trivial)
  · trivial
  · exact calls_ite (Law.calls_map.2 (Law.calls_mono (toss (.reveal ..))
      (by simp only [isHash, isEarly, Bool.toNat_true, Bool.toNat_false]; omega))) trivial
end
theorem cells_calls {α : Type} (o : Toss J → Bool) (p : Wire.Code J.late α) : Law.Calls (Sum.elim (fun _ => false) o) (cells J p) 0 :=
  calls_via (k := 0) (calls_none p) fun _ => ⟨le_rfl, fun _ => trivial⟩
attribute [local irreducible] Moulin.Engine.crs in
theorem near_calls {A : Adversary T J F} {qH q M m a b : ℕ} (u : Counted T J F A qH q M m) (o : Toss J → Bool)
    (e : ∀ x, (o x).toNat ≤ match x with | .G _ => a | _ => b) :
    Law.Calls (Sum.elim (fun _ => false) o) (near T J loads F c n h A) (a * q + 3 * b * m) := by
  have draws {β : Type} (p : Moulin.Engine.M β) : Law.Calls (Sum.elim (fun _ => false) o)
      (Moulin.Engine.draws p : Prog (Below J) (Below.Ans J) β) 0 := by
    induction p with
    | ret a => trivial
    | coin n k ih => exact fun i _ => ih i
    | ask x k ih => cases x; exacts [ih _, fun i _ => ih i, fun i _ => ih i]
  have step (s x w) : Law.Calls (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) o)) (tracked n (own T J F s) x w)
      (a * (isHash x).toNat + 3 * b * (isEarly x).toNat) := Law.calls_map.2 (moves_steps (P := own T J F s) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩)
    (fun x => ⟨e x, fun _ => trivial⟩) ..)
  refine calls_le (draws _) (fun s => calls_add (m := 0) (serve_one (fun x v => ?_) (serve_pair (step s) (u.hashes s) (u.early s) _) _)
    fun _ => cells_calls o _) (by simp)
  rcases x with x | z
  · cases x <;> first | exact cells_calls o _ | exact calls_ite (Law.calls_map.2 (cells_calls o _)) (cells_calls o _)
  · exact Law.calls_map.2 (calls_call _ le_rfl)

/-! ## The two plans -/
variable (J h) in
def carried (z : Tosses.State (J.plan ∅)) : Tosses.State (J.plan {h}) := ⟨z.com, z.toss, z.crs, z.vowed, z.opened, z.done⟩
theorem total_carried (s k r l m) (z : Tosses.State (J.plan ∅)) : (Tosses.total (P := J.plan ∅) s k r l m z).map (fun y => (y.1, carried J h y.2)) =
    Tosses.total (P := J.plan {h}) s k r l m (carried J h z) := by
  induction l generalizing m z with
  | nil => exact PMF.pure_map ..
  | cons j l ih =>
    simp only [Tosses.total, Tosses.hash, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    simp only [comp_apply]
    split_ifs
    exacts [ih .., PMF.pure_map ..]
theorem expand_carried (s m) (z : Tosses.State (J.plan ∅)) : (Tosses.expand (P := J.plan ∅) s m z).map (fun y => (y.1, carried J h y.2)) =
    Tosses.expand (P := J.plan {h}) s m (carried J h z) := by
  simp only [Tosses.expand, Tosses.hash, PMF.map_bind, PMF.bind_map, if_false]
  exact congrArg (PMF.bind _) (funext fun y => PMF.pure_map ..)
/-- Each commitment has its opening. -/
def Firm {P : Tosses.Plan} (z : Tosses.State P) : Prop := ∀ y x, z.vowed y ≠ some (x, none)
theorem hash_vowed {P : Tosses.Plan} (x : Tosses.Hash P) (z) : ∀ r ∈ (Tosses.hash x z).support, r.2.vowed = z.vowed := fun r m => by
  cases x <;> (obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; rfl)
theorem total_vowed {P : Tosses.Plan} (s k o l m) (z : Tosses.State P) : ∀ r ∈ (Tosses.total s k o l m z).support, r.2.vowed = z.vowed := by
  induction l generalizing m z with
  | nil => intro r e; rw [(PMF.mem_support_pure_iff ..).1 e]
  | cons j l ih =>
    intro r e
    obtain ⟨y, e₁, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    dsimp only at e
    split_ifs at e
    · exact (ih _ _ r e).trans (hash_vowed _ z y e₁)
    · rw [(PMF.mem_support_pure_iff ..).1 e]; exact hash_vowed _ z y e₁
theorem expand_vowed {P : Tosses.Plan} (s m) (z : Tosses.State P) : ∀ r ∈ (Tosses.expand s m z).support, r.2.vowed = z.vowed := fun r e => by
  obtain ⟨y, e₁, e⟩ := (PMF.mem_support_bind_iff ..).1 e
  split_ifs at e
  · obtain ⟨u, e₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
    exact (hash_vowed _ _ u e₂).trans (hash_vowed _ z y e₁)
  · rw [(PMF.mem_support_pure_iff ..).1 e]; exact hash_vowed _ z y e₁
theorem host_firm {P : Tosses.Plan} (x : Tosses.Call P) {z} (f : Firm z) : ∀ r ∈ (Tosses.host true x z).support, Firm r.2 := fun r e => by
  have same {z' : Tosses.State P} (q : z'.vowed = z.vowed) : Firm z' := fun y x => q ▸ f y x
  rcases x with x | ⟨s, j⟩ | ⟨s, j, d⟩ | ⟨s, d, o⟩
  · exact same (hash_vowed x z r e)
  · rw [Tosses.host] at e
    split at e
    · rw [(PMF.mem_support_pure_iff ..).1 e]; exact f
    rw [if_pos (.inl rfl)] at e
    obtain ⟨_, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    obtain ⟨_, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
    intro y x
    dsimp only
    rw [update_apply]; split_ifs; exacts [nofun, f y x]
  · rw [Tosses.host] at e
    split at e
    · rw [(PMF.mem_support_pure_iff ..).1 e]; exact f
    · exact absurd ‹_› (f _ _)
    · rw [(PMF.mem_support_pure_iff ..).1 e]; exact f
  · obtain ⟨y, e₁, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    have one := total_vowed _ _ _ _ _ z y e₁
    split at e
    · rw [(PMF.mem_support_pure_iff ..).1 e]; exact same one
    · split_ifs at e
      · rw [(PMF.mem_support_pure_iff ..).1 e]; exact same one
      · exact same ((expand_vowed _ _ _ r e).trans one)
    · exact same ((expand_vowed _ _ _ r e).trans one)
theorem host_carried (x : Toss J) (z) (f : Firm z) : (Tosses.host true x z).map (fun y => (y.1, carried J h y.2)) = tossed J h true x (carried J h z) := by
  rcases x with (⟨s, j, r⟩ | ⟨s, m⟩ | m) | ⟨s, j⟩ | ⟨s, j, d⟩ | ⟨s, d, r⟩
  iterate 3 exact PMF.map_comp ..
  · simp only [tossed, Tosses.host, show (carried J h z).vowed = z.vowed from rfl]
    cases z.vowed (s, j)
    · simp only [true_or, if_true, Tosses.vow, Tosses.hash, PMF.map_bind, PMF.map_comp]; rfl
    · exact PMF.pure_map ..
  · simp only [tossed, Tosses.host, show (carried J h z).vowed = z.vowed from rfl]
    rcases e : z.vowed (s, j) with _ | ⟨y, _ | r⟩
    · exact PMF.pure_map ..
    · exact absurd e (f _ _)
    · exact PMF.pure_map ..
  · simp only [tossed, Tosses.host]
    rw [← total_carried, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext ?_)
    rintro ⟨_ | m, z⟩
    · exact PMF.pure_map ..
    simp only [comp_apply, show (carried J h z).done = z.done from rfl]
    rcases z.done s with _ | ⟨k, v⟩
    · exact expand_carried ..
    · dsimp only; split_ifs; exacts [PMF.pure_map .., expand_carried ..]
theorem win_abs {Q σ τ : Type} {R : Q → Type} {g : (x : Q) → σ → PMF (R x × σ)} {g' : (x : Q) → τ → PMF (R x × τ)} (f : σ → τ) (I : σ → Prop)
    (e : ∀ x s, I s → (g x s).map (fun y => (y.1, f y.2)) = g' x (f s)) (keeps : ∀ x s, I s → ∀ r ∈ (g x s).support, I r.2)
    (p : Prog Q R Prop) {s} (i : I s) : win g p s ≤ win g' p (f s) :=
  Channels.win_le_of_cp (I := fun z z' => z' = f z ∧ I z) (fun x z z' q G G' _ le => by
    rw [q.1, ← e x z q.2, one_mul, add_zero, mean_map]
    exact mean_mono _ fun r m => le _ _ ⟨rfl, rfl, keeps x z q.2 r m⟩) p ⟨rfl, i⟩
theorem win_carried (p : Prog (Toss J) (Tosses.Call.Ans _) Prop) : win (Tosses.host true) p (.init _) ≤ win (tossed J h true) p (.init _) :=
  win_abs (carried J h) Firm host_carried (fun x _ => host_firm x) p (s := .init _) fun _ _ e => nomatch e
variable (J h) in
/-- A call, in the plan where h may commit late. -/
def recast : (x : Toss J) → Prog (Tosses.Call (J.plan {h})) (Tosses.Call.Ans _) x.Ans :=
  let ask (x : Tosses.Call (J.plan {h})) : Prog _ (Tosses.Call.Ans _) x.Ans := call x
  fun | .G (.commit s j r) => ask (.G (.commit s j r)) | .G (.toss s m) => ask (.G (.toss s m)) | .G (.crs m) => ask (.G (.crs m))
      | .commit s j => ask (.commit s j) | .reveal s j d => ask (.reveal s j d) | .read s d r => ask (.read s d r)
theorem win_recast (b : Bool) (p : Prog (Toss J) (Tosses.Call.Ans _) Prop) (z) :
    win (tossed J h b) p z = win (Tosses.host b) (p.via (recast J h)) z := by
  rw [win, win, lawWith_via]
  refine congrArg (fun g => mean (lawWith g p z) _) (funext fun x => funext fun z => ?_)
  rcases x with (_ | _ | _) | _ | _ | _ <;> exact (PMF.bind_pure _).symm

/-! ## The claim -/
attribute [local irreducible] near in
theorem hides : Hides := fun T N J loads E F c n A qH q M m _ _ most u h => by
  rw [win_inLeft, win_inLeft]
  refine (win_carried (h := h) _).trans ?_
  rw [win_recast, win_recast]
  have count {a b} (o : Tosses.Call (J.plan {h}) → Bool) (o' : Toss J → Bool) (e : ∀ x, (o' x).toNat ≤ match x with | .G _ => a | _ => b)
      (e' : ∀ x, Law.Calls o (recast J h x) (1 * (o' x).toNat)) := calls_via (law_inLeft (ground J)
        (near_calls (loads := loads) (c := c) (n := n) (h := h) u o' e) fun _ => none) e'
  obtain ⟨p, one, two, same⟩ := prune₂
    (count (a := 1) (b := 0) (· matches .G _) (· matches .G _) (fun x => by cases x <;> exact le_rfl) fun x => by
      rcases x with (_ | _ | _) | _ | _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
    (count (a := 0) (b := 1) (fun x => !(x matches .G _)) (fun x => !(x matches .G _)) (fun x => by cases x <;> exact le_rfl) fun x => by
      rcases x with (_ | _ | _) | _ | _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
  rw [win, win, same, same]
  have := Tosses.claim (J.plan {h}) p (1 * (1 * q + 3 * 0 * m)) (1 * (0 * q + 3 * 1 * m))
    (by convert one using 2 with x; cases x <;> rfl) (by convert two using 2 with x; cases x <;> rfl)
  rw [wins_eq_t, wins_eq_t] at this
  refine this.trans (add_le_add_right ?_ _)
  have card : (Fintype.card Moulin.Engine.Piece : ℝ≥0∞) = 2 ^ 512 := by
    rw [ZMod.card]; unfold Moulin.Engine.pieces; exact Nat.cast_pow ..
  have le : 1 * (1 * q + 3 * 0 * m) + 1 * (0 * q + 3 * 1 * m) * (N + 2) ≤ q + 390 * m := by nlinarith
  have e : ENNReal.ofReal (tosses q m) = 6 * ((q + 390 * m : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 512 := by
    rw [tosses, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), show (q + 390 * m : ℝ) = (q + 390 * m : ℕ) by push_cast; rfl, ENNReal.ofReal_natCast]
    simp only [ENNReal.ofReal_ofNat]
  rw [e, Tosses.guesses]
  erw [card]
  rw [← ENNReal.add_div, ← ENNReal.add_div, ← add_mul, ← add_mul, show (2 + 2 + 2 : ℝ≥0∞) = 6 by norm_num]
  gcongr
end Graupel.Adaptive.Keygen.Rounds
