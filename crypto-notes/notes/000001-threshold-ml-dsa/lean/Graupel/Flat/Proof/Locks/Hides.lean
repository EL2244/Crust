import Graupel.Flat.Proof.Locks.Boxed
/-! # Flat Graupel: the real and the ideal game of the lock, under toLock -/
noncomputable section
namespace Graupel.Flat.Signer.Locks
open Classical Function Common Common.Hop
open Graupel.Lock (Picked Request Attempts Rules GameCode)
open Graupel.Proof.Sign (Caps Held Cover Fine placed)
open Graupel.Proof.Sign.Boxed (down bare_on)
variable {σ : Type} {C : Caps}

theorem map_congr {α β : Type} {p : PMF α} {f f' : α → β} (h : ∀ a ∈ p.support, f a = f' a) : p.map f = p.map f' := by
  ext b
  refine tsum_congr fun a => ?_
  by_cases m : a ∈ p.support
  · rw [comp_apply, comp_apply, h a m]
  · rw [not_not.1 m, zero_mul, zero_mul]
/-- fix puts what the game holds into the holder. -/
theorem boxed_eq (start : PMF σ) (answer : Answer C σ) (fix : Holder → σ → Holder)
    (code : Holder → InCode PlainBlock (Cover × Unit))
    (closes : Holder → σ → (x : Close) → Try → Unit → Prog Inner Inner.Ans ((x.Symbols × Fine) × Unit))
    (key : ∀ k s, (fix k s).toGiven = k.toGiven)
    (same : ∀ k s, code (fix k s) = late C k call (drawn k call) (fun set => repicked k (read call set)) (closes k s))
    (hc : ∀ g k s j x d, fixed g (boxed answer k s j x d) = fixed g (closes k s x d ()))
    (law : (start.bind fun s => holders.map (fix · s)) = holders) (B) :
    (Lock.game (setting C) start answer).chance ((toLock C).run B) = (tried C code (fun _ => none, ())).chance B := by
  refine (bare_on _ _ (hosting C (locking C) (·.pk)) (fun o s => (locking C s.1).forges s.1.pk o s.2) ..).trans ?_
  refine on_drop (ν := Inner.dist) (fun s => (fix s.1.1 s.2.2, s.1.2)) (fun s => Ties s.1.2.1 s.2.1) (fun g => ?_) (fun g => ?_)
    (fun g x s j => ?_) (fun g o s _ => ?_) B
  · show PMF.map _ (start.bind fun s => holders.map fun k => (k.toGiven, (k, Tries.start, fun _ => none, ()),
      (Attempts.start : Attempts (setting C) Unit), s)) = holders.map fun k => (k.toGiven, k, Tries.start, fun _ => none, ())
    conv_rhs => rw [← law]
    simp only [PMF.map_bind, PMF.map_comp, comp_def, key]
  · refine support_leaves g fun s k => ⟨?_, Nat.zero_le _, fun _ => rfl⟩
    exact (congrArg (0 + ·) (count_start nofun)).le
  · obtain ⟨⟨k, t, w⟩, a, s⟩ := s
    obtain ⟨e, l⟩ := follows g k answer s (hc g k s) k.pk x w j
    have : fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (hosting C (locking C) (·.pk) x (k, t, w)).serve (served answer) (a, s)) =
        (fixed g (((locking C k).serve C k.pk x (t, w)).serve (served answer) (a, s))).map
          fun r => (r.1.1, (k, r.1.2), r.2) := by
      rw [hosting, serve_map, fixed_map, fixed_map, PMF.map_comp]; rfl
    refine this ▸ ⟨?_, fun r hr => ?_⟩
    · simp only [hosting, fixed_map, same, key, ← e, PMF.map_comp]
      exact map_congr fun r hr => congrArg (fun s => (r.1.1, fix k s, r.1.2)) (l r hr).2
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact (l y hy).1
  · have e : (locking C s.1.1).forges s.1.1.pk o s.1.2 =
        (forges s.1.1.pk (read call s.1.2.2.1) s.1.2.1.freed o).via upLock := by
      rw [forges_via, ← read_eq]; rfl
    simp only [same, key, e]
    exact congrArg (fixed g) ((congrArg (· >>= _) (kept ..)).trans ((bind_map_left ..).trans (bind_pure _)))

variable {g : (z : Inner) → z.Ans}
theorem closing_congr {x : Close} {d : Try} {lock lock' : Held → Prog Inner Inner.Ans (x.Symbols × σ)}
    (h : ∀ y, fixed g (lock y) = fixed g (lock' y)) (m s) :
    fixed g (closing C x d lock m s) = fixed g (closing C x d lock' m s) := by
  unfold closing
  cases d.held with
  | none => rfl
  | some y =>
    simp only [Option.elim]
    split
    · rw [fixed_bind, fixed_bind, h]
    · rfl
theorem holders_anew : (Lock.secrets.bind fun D => holders.map fun k => { k with g := D }) = holders := by
  simp only [holders, holder, PMF.map_bind, PMF.map_comp]
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun M => (PMF.bind_comm ..).trans (congrArg _ (funext fun x =>
    (PMF.bind_comm ..).trans (congrArg _ (funext fun s => (PMF.bind_comm ..).trans (congrArg _ (funext fun Γ =>
      congrArg _ (funext fun D => PMF.bind_const Lock.secrets
        (PMF.pure (⟨⟨x.1, x.2.1, Common.image x.2.1 s, x.2.2, M⟩, s, Γ, D⟩ : Holder)))))))))))
theorem set_eq (B) : (Lock.real (setting C)).chance ((toLock C).run B) = (lateGame C .set).chance B := by
  refine boxed_eq _ _ (fun k D => { k with g := D }) _ (fun k D => digits C { k with g := D }) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun g k D j x d => ?_) holders_anew B
  refine congrArg unlockKeys.bind (funext fun uk => closing_congr (fun h => ?_) _ _)
  rw [fixed_map, fixed_map, digitsLock]
  split
  · rfl
  rw [fixed_bind, fixed_bind, fixed_each g fun _ => rfl, fixed_each g fun _ => rfl, PMF.pure_bind, PMF.pure_bind]
  refine congrArg (fun M => PMF.map _ (fixed g (sample (placed C (x.ask uk) M)))) (funext fun π => ?_)
  simp [digitsMask, Lock.mask, Picked.rejected, Picked.delta]
theorem ideal_eq (B) : (Lock.ideal (setting C)).chance ((toLock C).run B) = (lateGame C .ideal).chance B := by
  refine boxed_eq _ _ (fun k _ => k) _ (fun k _ => unlocked C k.zMatrix (unlockKeys.bind (unlockMasks C.bits k.zMatrix)))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun g k _ j x d => ?_) ((PMF.pure_bind ..).trans (PMF.map_id _)) B
  have acc (v) : (⟨j, v, fun _ => true⟩ : Picked).rejected x.value = 0 := rfl
  unfold boxed unlocked closing Released
  cases d.held with
  | none =>
    rw [if_neg (by simp)]
    exact PMF.bind_const ..
  | some h =>
    have del : (⟨j, h.2.1.v, fun _ => true⟩ : Picked).delta x.value = h.2.1.delta x.value := rfl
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
end Graupel.Flat.Signer.Locks
