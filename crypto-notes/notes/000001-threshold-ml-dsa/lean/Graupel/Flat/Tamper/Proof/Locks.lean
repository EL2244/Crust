import Graupel.Flat.Proof.Locks.All
import Graupel.Flat.Tamper.Proof.Plan
import Graupel.Proof.IdealKeygen.Draws
/-! # Flat Graupel after a change: the secrets g₃ to g₀ leave the lock -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Function Common Common.Hop
open Graupel.Lock (Attempts)
open Graupel.Proof.Sign (Caps Cover Fine placed)
open Graupel.Tamper (Named any lastL profile_late own_late)
open Graupel.IdealKeygen (drawOn hostD bare_late late_on)
open Graupel.Flat.Signer hiding drawn Named Rows Blocks Last Keyed Fresh Locks Unlock False Early Rejects Ending Few
open Graupel.Flat.Signer.Locks
namespace Locking

/-- A projection of states that holds on an invariant, between games whose change draws a value. -/
theorem draw_drop {I Q α D Z σ τ β β' : Type} {R : Q → Type} {V : Z → Type} [∀ z, Countable (V z)] {ν : (z : Z) → PMF (V z)}
    {H : (x : Q) → τ → Prog Z V (R x × τ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {L : α → τ → Prog Z V Bool}
    {l : α → σ → Prog Z V Bool} {F : Prog Z V (I × τ)} {f : Prog Z V (I × σ)} {o no} {μ' : D → τ → PMF β'} {put' : D → β' → τ → τ}
    {μ : D → σ → PMF β} {put : D → β → σ → σ} (π : τ → σ) (J : τ → Prop)
    (first : ∀ g, (fixed g F).map (fun y => (y.1, π y.2)) = fixed g f) (start : ∀ g, ∀ y ∈ (fixed g F).support, J y.2)
    (step : ∀ g x t, J t → (fixed g (H x t)).map (fun r => (r.1, π r.2)) = fixed g (h x (π t)) ∧
      ∀ r ∈ (fixed g (H x t)).support, J r.2)
    (last : ∀ g a t, J t → fixed g (L a t) = fixed g (l a (π t)))
    (moved : ∀ d t, J t → (μ' d t).map (fun b => π (put' d b t)) = (μ d (π t)).map (put d · (π t)) ∧ ∀ b, J (put' d b t)) (A) :
    (drawOn ν F H L o no μ' put').chance A = (drawOn ν f h l o no μ put).chance A := by
  refine on_drop (fun t => (t.1, π t.2)) (fun t => J t.2) (fun g => ?_) (fun g y hy => ?_) (fun g x t j => ?_) (fun g a t j => ?_) A
  · rw [fixed_map, fixed_map, ← first, PMF.map_comp, PMF.map_comp]; rfl
  · rw [fixed_map] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact start g z hz
  · rcases x with x | d <;> simp only [hostD] <;> split_ifs
    · refine ⟨by rw [fixed_map, fixed_map, ← (step g x _ j).1, PMF.map_comp, PMF.map_comp]; rfl, fun r hr => ?_⟩
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map .. ▸ hr :); exact (step g x _ j).2 y hy
    · exact ⟨PMF.pure_map .., fun r hr => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact j⟩
    · exact ⟨PMF.pure_map .., fun r hr => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact j⟩
    · refine ⟨?_, fun r hr => ?_⟩
      · have := congrArg (PMF.map fun u => (((), some true, u) : Unit × Option Bool × σ)) (moved d _ j).1
        rw [PMF.map_comp, PMF.map_comp] at this
        rw [fixed_map, fixed_map, fixed_sample, fixed_sample, PMF.map_comp]; exact this
      · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map .. ▸ hr :); exact (moved d _ j).2 y
  · obtain ⟨_ | b, t⟩ := t
    exacts [rfl, (fixed_map ..).trans ((congrArg _ (last g a t j)).trans (fixed_map ..).symm)]

variable {β σ : Type} {C : Caps}
abbrev law (d : Turn) (s : Holder × σ) : PMF Holder := d.move s.1
abbrev take (_ : Turn) (b : Holder) (s : Holder × σ) : Holder × σ := (b, s.2)
theorem tried_eq (code : Holder → InCode β σ) (s : σ) (B) : (tried C code s).chance B = (drawOn Inner.dist
    ((fun k => (k.toGiven, k, Tries.start, s)) <$> sample Signer.holders) (Signer.hosting C code (·.pk))
    (fun o s => (code s.1).forges s.1.pk o s.2) Signer.Call.isOra any law take).chance B := late_on
/-- fix puts what the game holds into the holder, before and after the change. -/
theorem boxed_eq (start : PMF σ) (answer : Answer C σ) (fix : Holder → σ → Holder)
    (code : Holder → InCode PlainBlock (Cover × Unit))
    (closes : Holder → σ → (x : Close) → Try → Unit → Prog Inner Inner.Ans ((x.Symbols × Fine) × Unit))
    (key : ∀ k s, (fix k s).toGiven = k.toGiven)
    (same : ∀ k s, code (fix k s) = late C k call (Signer.drawn k call) (fun set => repicked k (read call set)) (closes k s))
    (hc : ∀ g k s j x d, fixed g (boxed answer k s j x d) = fixed g (closes k s x d ()))
    (anew : (start.bind fun s => Signer.holders.map (fix · s)) = Signer.holders)
    (turn : ∀ (d : Turn) k s, (d.move k).map (fix · s) = d.move (fix k s)) (B) :
    (Lock.game (setting C) start answer).chance ((toLock C).run B) = (tried C code (fun _ => none, ())).chance B := by
  rw [tried_eq]
  refine (bare_late (σ := Holder × Tries PlainBlock Try × Cover × Unit) (μ := law) (put := take) (Signer.toLock C).ν
    (Signer.toLock C).first (Signer.hosting C (locking C) (·.pk)) (fun o s => (locking C s.1).forges s.1.pk o s.2) _
    (low answer).serve).trans ?_
  refine draw_drop (ν := Inner.dist) (τ := (Holder × Tries PlainBlock Try × Cover × Unit) × Attempts (setting C) Unit × σ)
    (μ' := fun d s => law d s.1) (put' := fun d b s => (take d b s.1, s.2)) (fun s => (fix s.1.1 s.2.2, s.1.2))
    (fun s => Ties s.1.2.1 s.2.1) (fun g => ?_) (fun g => ?_) (fun g x s j => ?_) (fun g o s _ => ?_) (fun d s j => ?_) B
  · show PMF.map _ (start.bind fun s => Signer.holders.map fun k => (k.toGiven, (k, Tries.start, fun _ => none, ()),
      (Attempts.start : Attempts (setting C) Unit), s)) = Signer.holders.map fun k => (k.toGiven, k, Tries.start, fun _ => none, ())
    conv_rhs => rw [← anew]
    simp only [PMF.map_bind, PMF.map_comp, comp_def, key]
  · refine support_leaves g fun s k => ⟨?_, Nat.zero_le _, fun _ => rfl⟩
    exact (congrArg (0 + ·) (count_start nofun)).le
  · obtain ⟨⟨k, t, w⟩, a, s⟩ := s
    obtain ⟨e, l⟩ := follows g k answer s (hc g k s) k.pk x w j
    have : fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (Signer.hosting C (locking C) (·.pk) x (k, t, w)).serve (served answer) (a, s)) =
        (fixed g (((locking C k).serve C k.pk x (t, w)).serve (served answer) (a, s))).map
          fun r => (r.1.1, (k, r.1.2), r.2) := by
      rw [Signer.hosting, serve_map, fixed_map, fixed_map, PMF.map_comp]; rfl
    refine this ▸ ⟨?_, fun r hr => ?_⟩
    · simp only [Signer.hosting, fixed_map, same, key, ← e, PMF.map_comp]
      exact map_congr fun r hr => congrArg (fun s => (r.1.1, fix k s, r.1.2)) (l r hr).2
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact (l y hy).1
  · have e : (locking C s.1.1).forges s.1.1.pk o s.1.2 =
        (forges s.1.1.pk (read call s.1.2.2.1) s.1.2.1.freed o).via upLock := by
      rw [forges_via, ← read_eq]; rfl
    simp only [same, key, e]
    exact congrArg (fixed g) ((congrArg (· >>= _) (Locks.kept ..)).trans ((bind_map_left ..).trans (bind_pure _)))
  · exact ⟨(PMF.map_comp ..).symm.trans (congrArg (PMF.map (·, s.1.2)) (turn d s.1.1 s.2.2)), fun _ => j⟩
theorem set_eq (B) : (Lock.real (setting C)).chance ((toLock C).run B) = (lateGame C .set).chance B := by
  refine boxed_eq _ _ (fun k D => { k with g := D }) _ (fun k D => digits C { k with g := D }) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun g k D j x d => ?_) holders_anew (fun _ _ _ => PMF.map_comp ..) B
  refine congrArg unlockKeys.bind (funext fun uk => closing_congr (fun h => ?_) _ _)
  rw [fixed_map, fixed_map, digitsLock]
  split
  · rfl
  rw [fixed_bind, fixed_bind, fixed_each g fun _ => rfl, fixed_each g fun _ => rfl, PMF.pure_bind, PMF.pure_bind]
  refine congrArg (fun M => PMF.map _ (fixed g (sample (placed C (x.ask uk) M)))) (funext fun π => ?_)
  simp [digitsMask, Lock.mask, Lock.Picked.rejected, Lock.Picked.delta]
theorem ideal_eq (B) : (Lock.ideal (setting C)).chance ((toLock C).run B) = (lateGame C .ideal).chance B := by
  refine boxed_eq _ _ (fun k _ => k) _ (fun k _ => unlocked C k.zMatrix (unlockKeys.bind (unlockMasks C.bits k.zMatrix)))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun g k _ j x d => ?_) ((PMF.pure_bind ..).trans (PMF.map_id _)) (fun _ _ _ => PMF.map_id _) B
  have acc (v) : (⟨j, v, fun _ => true⟩ : Lock.Picked).rejected x.value = 0 := rfl
  unfold boxed unlocked closing Released
  cases d.held with
  | none =>
    rw [if_neg (by simp)]
    exact PMF.bind_const ..
  | some h =>
    have del : (⟨j, h.2.1.v, fun _ => true⟩ : Lock.Picked).delta x.value = h.2.1.delta x.value := rfl
    simp only [Option.elim, acc, del, and_true, Option.mem_def, Option.some.injEq, exists_eq_left']
    by_cases n : x.agreed
    swap; · simp [n, PMF.map_bind]
    by_cases m : ¬ Shut x d h ∧ h.2.1.delta x.value = 0
    · simp only [n, m, if_true, if_false, and_self, not_false_eq_true]; rfl
    have u (uk) : (if Shut x d h then (sample (unif _) : Prog Inner Inner.Ans x.Symbols) else sample
        (if h.2.1.delta x.value = 0 then Lock.masked (setting C) (x.ask uk) 0 else unif _)) = sample (unif _) := by
      split_ifs with a b
      exacts [rfl, (m ⟨a, b⟩).elim, rfl]
    simp only [n, m, if_true, if_false, and_false, u, fixed_bind, fixed_sample, fixed_map, PMF.bind_bind, PMF.map_bind]
    exact PMF.bind_comm ..
theorem lock_own (B) : (toLock C).Own (onBelow Signer.Call.isOra) (onBelow Lock.Call.isOracle) B (C.tries * 50 + 6) := by
  have u (z) : Law.Calls (onBelow Lock.Call.isOracle) (upLock (C := C) z) 1 := calls_one _
  refine own_late (L := Signer.toLock C) (move := fun (d : Turn) s => (true, ·, s.2) <$> sample (d.move s.1)) (fun s => left C s.2.1) (fun _ _ _ => ?_) (fun x s k hx l => Law.spends_map.2
    (serve_left (c := locking C s.1) (fun s => calls_read u _) (fun x n s => ?_) (fun _ _ _ _ _ _ _ => trivial)
      (fun d μ W s => Law.calls_map.2 ⟨Nat.zero_le _, fun _ => Law.calls_map.2 ?_⟩) (fun d r s => calls_telling u ..)
      (fun x d s => Law.calls_map.2 (calls_shutting _ x d s.2)) x s.2 k hx l)) (fun _ _ _ l _ _ => l)
    (fun o s => Law.calls_mono (calls_forges (calls_read u _) ..) (Nat.le_add_left ..)) B
  · have a : count IsFixed (fun _ : Name => (.new : Stage Try)) = 0 := count_start nofun
    have b : count Untold (fun _ : Name => (.new : Stage Try)) = 0 := count_start (by rintro (⟨_, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩))
    show left C _ ≤ _
    simp [left, Tries.start, a, b]
  · show Law.Calls _ (fresh C (fun _ => Rejection.idealBlock) x n s) 0
    unfold fresh; split
    exacts [fun _ _ _ _ => trivial, trivial]
  · exact calls_picked u ..
end Locking
open Locking
theorem locks_holds : Locks := fun C B n h few => by
  have pass := (Pass.passes _ _ _ _ _ _ _ _ (toLock C) _ _ _ (profile_late lock_profile)).1
    ⟨(none, Signer.holders.support_nonempty.some, .start, fun _ => none, ())⟩ B _ _ (Locking.lock_own B)
    ((Pass.meets _ _ _ _ _).1 B n few)
  have m : 0 ≤ Lock.mass := by unfold Lock.mass; positivity
  have := four (fits (by rw [h.bits]; decide)) accepts ((toLock C).run B) _ pass rfl
    (by simp only [Gains.under, Gains.counted]; positivity)
  rw [Locking.set_eq, Locking.ideal_eq] at this
  refine this.trans (add_le_add_right ?_ _)
  have := price (n := n) (t := C.tries) n.cast_nonneg C.tries.cast_nonneg (by exact_mod_cast h.tries)
  simpa [Gains.under, Gains.counted] using this
end Graupel.Flat.Tamper
