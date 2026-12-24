import Graupel.Flat.Proof.Locks.Four
/-! # Flat Graupel: a game of the lock under toLock is a game on attempts -/
noncomputable section
namespace Graupel.Flat.Signer.Locks
open Classical Function Common Common.Hop
open Graupel.Lock (Picked Request Attempts Rules GameCode)
open Graupel.Proof.Sign (Caps Held Cover Fine values short)
open Graupel.Proof.Sign.Boxed (down bare_on serve_kept)
open Graupel.Proof.Hops.Keygen (leaves_fmap leaves_mono)
variable {σ : Type} {C : Caps}

section Fixed
variable {Z β : Type} {V : Z → Type} (g : (z : Z) → V z)
theorem fixed_sample (p : PMF β) : fixed g (sample p : Prog Z V β) = p := PMF.bind_pure p
theorem fixed_each {n : ℕ} {f : Fin n → Prog Z V β} {v : Fin n → β} (h : ∀ i, fixed g (f i) = .pure (v i)) :
    fixed g (each n f) = .pure v := by
  rw [Lock.fixed_told, Lock.told_each]; simp only [← Lock.fixed_told, h]; exact Lock.each_pmf_pure v
end Fixed

abbrev Answer (C : Caps) (σ : Type) :=
  Lock.Label (setting C) → Picked → (q : Request) → σ → GameCode (setting C) (Fin q.n → Lock.Symbol)
/-- The host of a game of the lock. -/
def low (answer : Answer C σ) : Rules (setting C) (GameCode (setting C)) σ Unit :=
  { read _ := call, opens _ s := (·, s) <$> sample (Lock.values (setting C))
    select x w := ((setting C).select x w).via fun z => call (Sum.inl z), picked _ _ s := pure ((), s)
    answer k a _ := answer k a }
abbrev LockReply (C : Caps) := Two (Lock.Call.Reply (setting C)) Nothing
abbrev upLock (z : Inner) : Prog _ (LockReply C) z.Ans := call (Sum.inl (Lock.Call.oracle (S := setting C) z))
def served (answer : Answer C σ) : (y : Lock.Call (setting C) ⊕ Empty) → Attempts (setting C) Unit × σ →
    Prog Inner Inner.Ans (LockReply C y × Attempts (setting C) Unit × σ) := down (low answer).serve
theorem read_eq (set : Cover) : read (upLock (C := C)) set = fun y => (read call set y).via upLock :=
  funext fun y => (read_via upLock set y).symm
/-- The opening and the close of locking. -/
def asked (k : Holder) (d : Try) (set : Cover) : Prog _ (LockReply C) ((Fin 16 → Out) × Option Held) :=
  call (Sum.inl (Lock.Call.challenge (S := setting C) d.τ (set, k, d))) >>= fun r =>
    ((r.getD (0, none)).1, ·) <$> picked k (read upLock set) d (r.getD (0, none)).1
def shutting (k : Holder) (x : Close) (d : Try) (s : Unit) : Prog _ (LockReply C) ((x.Symbols × Fine) × Unit) :=
  sample unlockKeys >>= fun uk => closing C x d (fun h => (·, s) <$> if Shut x d h then sample (unif _) else
    (·.getD 0) <$> call (Sum.inl (Lock.Call.lock (S := setting C) d.τ (x.ask uk)))) (unlockMasks C.bits k.zMatrix uk) s
theorem locking_eq (k : Holder) :
    locking C k = late C k upLock (asked k) (fun set => repicked k (read upLock set)) (shutting k) := rfl
/-- The close of locking once the game's answer is put in, for a pick at the candidate j. -/
def boxed (answer : Answer C σ) (k : Holder) (s : σ) (j : Fin 16) (x : Close) (d : Try) :
    Prog Inner Inner.Ans ((x.Symbols × Fine) × Unit) :=
  sample unlockKeys >>= fun uk => closing C x d (fun h => (·, ()) <$> if Shut x d h then sample (unif _) else
    answer (d.τ, h.1) ⟨j, h.2.1.v, fun _ => true⟩ (x.ask uk) s) (unlockMasks C.bits k.zMatrix uk) ()

/-! ## The pick at a fixed table -/
variable (g : (z : Inner) → z.Ans) (set : Cover) (k : Holder) (d : Try) (o : Fin 16 → Out)
def seen (y : Bytes) : Out := (set y).getD (g (.inl (.H y)))
theorem fixed_read (y) : fixed g (read call set y) = .pure (seen g set y) := by
  unfold read seen; cases set y <;> rfl
def balls (j : Fin 16) : Challenge := sampleInBall (seen g set (take 48 (o j)))
def heldAt : Option Held := (firstGood (balls g set o)).map fun j =>
  let v := rejectionTest d.block d.k (balls g set o j) k.s k.Γ
  (short (o j), ⟨0, v.1, v.2⟩, modq (d.y.1 + scale (balls g set o j) k.s.1))
def pickAt : Option Picked := (firstGood (balls g set o)).map fun j =>
  ⟨j, (rejectionTest d.block d.k (balls g set o j) k.s k.Γ).1, fun _ => true⟩
theorem fixed_picked : fixed g (picked k (read call set) d o) = .pure (heldAt g set k d o) := by
  rw [picked, firstPick, fixed_map, fixed_bind, fixed_each g (v := balls g set o) fun j => by
    rw [fixed_map, fixed_read, PMF.pure_map]; rfl, PMF.pure_bind, fixed_pure, PMF.pure_map, heldAt]
  simp only [Option.map_map, comp_def]
  unfold short
  with_reducible rfl
theorem fixed_select (answer : Answer C σ) : fixed g ((low answer).select (set, k, d) o) = .pure (pickAt g set k d o) := by
  refine (congrArg (fixed g) ((Hop.via_map ..).trans (congrArg _ (via_each ..)))).trans ((fixed_map ..).trans ?_)
  rw [fixed_each g (v := balls g set o) fun j => ?_, PMF.pure_map]
  · rfl
  · rw [Hop.via_map, fixed_map]
    unfold balls seen
    dsimp only
    cases set (take 48 (o j)) <;> exact PMF.pure_map ..
variable (answer : Answer C σ)
theorem kept {β : Type} (p : Prog Inner Inner.Ans β) (u) :
    (p.via upLock).serve (served answer) u = (·, u) <$> p :=
  (serve_kept (r' := call) (fun _ => rfl) p).trans (congrArg _ (via_self p))
theorem asked_law {a : Attempts (setting C) Unit} (h : a.Opens d.τ) (s : σ) :
    fixed g ((asked k d set).serve (served answer) (a, s)) = values.map fun o => ((o, heldAt g set k d o),
      a.mark d.τ ((pickAt g set k d o).elim .over fun y => .ready (short (o y.pick)) y ()), s) := by
  have e (o u) : fixed g (((o, ·) <$> picked k (read (upLock (C := C)) set) d o).serve (served answer) u) =
      .pure ((o, heldAt g set k d o), u) := by
    rw [read_eq, ← picked_via, ← Hop.via_map, kept, fixed_map, fixed_map, fixed_picked, PMF.pure_map, PMF.pure_map]
  show fixed g ((low answer).serve (.challenge d.τ (set, k, d)) (a, s) >>= _) = _
  rw [Lock.serve_opens _ h, fixed_bind, fixed_bind, PMF.bind_bind]
  refine (PMF.bind_bind ..).trans (congrArg values.bind (funext fun o => (PMF.pure_bind ..).trans ?_))
  rw [fixed_bind, fixed_select, PMF.pure_bind, comp_apply]
  cases pickAt g set k d o <;> exact (PMF.pure_bind ..).trans (e o _)
theorem drawn_law : fixed g (drawn k call d set) = values.map fun o => (o, heldAt g set k d o) := by
  refine congrArg values.bind (funext fun o => (fixed_map ..).trans ?_)
  rw [fixed_picked, PMF.pure_map]; rfl

/-! ## The invariant -/
section Marks
variable {S : Lock.Setting} {E : Type} {a : Attempts S E} {τ b : S.Attempt} {y : Lock.Stage E}
theorem mark_self : (a.mark τ y).stage τ = y := by simp only [Attempts.mark, update_self]
theorem mark_ne (h : b ≠ τ) : (a.mark τ y).stage b = a.stage b := by simp only [Attempts.mark, update_of_ne h]
theorem close_ne (h : b ≠ τ) : (a.close τ).stage b = a.stage b := by simp only [Attempts.close, update_of_ne h]
end Marks
def Ready (y : Lock.Stage Unit) (d : Try) : Prop := ∀ h ∈ d.held, ∃ j, y = .ready h.1 ⟨j, h.2.1.v, fun _ => true⟩ ()
def Fits (τ : Name) (y : Lock.Stage Unit) : Stage Try → Prop
  | .new => y = .new
  | .fixed d => d.τ = τ ∧ y = .new
  | .opened _ d => d.τ = τ ∧ Ready y d
  | .told _ d => d.τ = τ ∧ (d.report.Names d.gk → Ready y d)
  | .over => True
def IsFixed {δ : Type} (y : Stage δ) : Prop := ∃ d, y = .fixed d
def Ties (t : Tries PlainBlock Try) (a : Attempts (setting C) Unit) : Prop :=
  a.count + count IsFixed t.stage ≤ t.used.length ∧ t.used.length ≤ C.tries ∧ ∀ τ, Fits τ (a.stage τ) (t.stage τ)
variable {t t' : Tries PlainBlock Try} {a a' : Attempts (setting C) Unit}
theorem ties_put (j : Ties t a) {τ y} (ht : t'.stage = update t.stage τ y) (ha : ∀ b, b ≠ τ → a'.stage b = a.stage b)
    (f : Fits τ (a'.stage τ) y) (n : a'.count + count IsFixed (update t.stage τ y) ≤ t'.used.length)
    (m : t'.used.length ≤ C.tries) : Ties t' a' := by
  refine ⟨ht ▸ n, m, fun b => ?_⟩
  rw [ht]
  by_cases e : b = τ
  · subst e; rwa [update_self]
  · rw [update_of_ne e, ha b e]; exact j.2.2 b
theorem shutting_eq {x : Close} {μ} (j : Ties t a) (h : t.stage x.τ = .told μ d) (s : σ) : ∃ i a',
    (shutting k x d ()).serve (served answer) (a, s) = (·, a', s) <$> boxed answer k s i x d ∧
      a'.count = a.count ∧ ∀ b, b ≠ x.τ → a'.stage b = a.stage b := by
  have f := j.2.2 x.τ
  rw [h] at f
  unfold shutting boxed closing
  cases e : d.held with
  | none => exact ⟨0, a, rfl, rfl, fun _ _ => rfl⟩
  | some y =>
    simp only [Option.elim]
    by_cases n : x.agreed
    swap; · simp only [if_neg n]; exact ⟨0, a, rfl, rfl, fun _ _ => rfl⟩
    by_cases m : Shut x d y
    · simp only [if_pos n, if_pos m]; exact ⟨0, a, rfl, rfl, fun _ _ => rfl⟩
    obtain ⟨i, r⟩ := f.2 (not_not.1 fun c => m (.inl c)) y e
    simp only [if_pos n, if_neg m]
    refine ⟨i, a.close d.τ, congrArg (Prog.draw unlockKeys) (funext fun uk => ?_), rfl,
      fun b hb => close_ne (f.1 ▸ hb)⟩
    show (low answer).serve (.lock d.τ (x.ask uk)) (a, s) >>= _ =
      _ <$> (((·, ()) <$> answer (d.τ, y.1) ⟨i, y.2.1.v, fun _ => true⟩ (x.ask uk) s) >>= _)
    rw [Lock.serve_ready _ (f.1 ▸ r :), bind_map_left, _root_.map_bind, bind_map_left]
    rfl

variable {closes : (x : Close) → Try → Unit → Prog Inner Inner.Ans ((x.Symbols × Fine) × Unit)}
/-- One step of locking over the game is one step of the code on attempts. -/
theorem follows (s : σ) (hc : ∀ j x d, fixed g (boxed answer k s j x d) = fixed g (closes x d ())) (pk x w) (j : Ties t a) :
    (fixed g (((locking C k).serve C pk x (t, w)).serve (served answer) (a, s))).map Prod.fst =
      fixed g ((late C k call (drawn k call) (fun set => repicked k (read call set)) closes).serve C pk x (t, w)) ∧
    ∀ r ∈ (fixed g (((locking C k).serve C pk x (t, w)).serve (served answer) (a, s))).support,
      Ties r.1.2.1 r.2.1 ∧ r.2.2 = s := by
  have quiet {β : Type} {p : Prog _ (LockReply C) (β × Tries PlainBlock Try × Cover × Unit)} {p'} (e : Prog.via upLock p' = p)
      (l : Leaves (fun y => Ties y.2.1 a) p') : (fixed g (p.serve (served answer) (a, s))).map Prod.fst = fixed g p' ∧
      ∀ r ∈ (fixed g (p.serve (served answer) (a, s))).support, Ties r.1.2.1 r.2.1 ∧ r.2.2 = s := by
    rw [← e, kept]
    exact ⟨by rw [fixed_map, PMF.map_comp]; exact PMF.map_id _, support_leaves g (leaves_fmap (leaves_mono l fun _ h => ⟨h, rfl⟩))⟩
  rw [locking_eq]
  rcases x with z | x | x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x
  · exact quiet ((Hop.via_map ..).trans (congrArg _ ((Hop.via_map ..).trans (congrArg _ (reading_via ..)))))
      (leaves_map _ fun _ => j)
  · exact quiet ((Hop.via_map ..).trans (congrArg _ (fresh_via upLock (fun _ => Rejection.idealBlock) x _ w)))
      (leaves_map _ fun r => by cases r <;> exact j)
  · by_cases h : ∃ b, Room C t x b
    swap; · rw [serve_full _ _ h, serve_full _ _ h]; exact quiet rfl j
    obtain ⟨b, h⟩ := h
    rw [serve_fix _ _ h, serve_fix _ _ h]
    refine quiet rfl fun gk y => ties_put j rfl (fun _ _ => rfl) ⟨rfl, ?_⟩ ?_ h.2.2.2
    · have := j.2.2 x.τ; rwa [h.2.1] at this
    · exact (Nat.add_le_add_left (count_add ..) _).trans (Nat.succ_le_succ j.1)
  · by_cases h : ∃ d, t.stage τ = .fixed d
    swap; · rw [serve_unfixed _ _ h, serve_unfixed _ _ h]; exact quiet rfl j
    obtain ⟨d, h⟩ := h
    have f := j.2.2 τ
    rw [h] at f
    obtain ⟨rfl, f⟩ := f
    have n (y) (hy : ¬ IsFixed y) := count_ends (g := t.stage) (a := d.τ) ⟨d, h⟩ hy
    have room : a.Opens d.τ := ⟨f, by have := n .over nofun; have := j.1; have := j.2.1; dsimp only; omega⟩
    have law (μ) := asked_law g w.1 k { d with μ := μ, W := W } answer room s
    have e : digest (read (upLock (C := C)) w.1) pk msg = (digest (read call w.1) pk msg).via upLock := by
      simp only [digest_via, read_via]
    rw [serve_opens _ _ h, serve_opens _ _ h]
    simp only [late, serve_seq, serve_map, e, kept, bind_map_left, fixed_bind, fixed_map, law, drawn_law, PMF.map_bind,
      PMF.map_comp]
    refine ⟨rfl, fun r hr => ?_⟩
    obtain ⟨μ, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine ⟨ties_put j rfl (fun b hb => mark_ne hb) ⟨rfl, fun y hy => ?_⟩ ?_ j.2.1, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := Option.mem_map.1 hy
      refine ⟨i, mark_self.trans ?_⟩
      rw [pickAt, Option.mem_def.1 hi]; rfl
    · exact le_trans ((Nat.add_right_comm ..).trans_le (Nat.add_le_add_left (n (.opened ..) nofun) _)) j.1
  · by_cases h : ∃ μ d, t.stage τ = .opened μ d ∧ r.Formed
    swap; · rw [serve_untold _ _ h, serve_untold _ _ h]; exact quiet rfl j
    obtain ⟨μ, d, h, m⟩ := h
    have f := j.2.2 τ
    rw [h] at f
    rw [serve_tell _ _ h m, serve_tell _ _ h m]
    refine quiet ((Hop.via_map ..).trans (congrArg _ ?_)) (leaves_fmap (leaves_mono (telling_keeps k _ d r) fun y hy => ?_))
    · simp only [late, telling_via, repicked_via, read_via]
    · refine ties_put j rfl (fun _ _ => rfl) ?_ ((Nat.add_le_add_left (count_le ?_) _).trans j.1) j.2.1
      · cases y with
        | none => trivial
        | some y => exact ⟨(hy y rfl).1.trans f.1, fun c u hu => f.2 u ((hy y rfl).2 c ▸ hu)⟩
      · cases y <;> exact nofun
  · by_cases h : ∃ μ d, t.stage x.τ = .told μ d
    swap; · rw [serve_idle _ _ h, serve_idle _ _ h]; exact quiet rfl j
    obtain ⟨μ, d, h⟩ := h
    obtain ⟨i, a', e, n, m⟩ := shutting_eq k d answer j h s
    rw [serve_close _ _ h, serve_close _ _ h]
    simp only [late, serve_map, e, fixed_map, hc, PMF.map_comp]
    refine ⟨rfl, fun r hr => ?_⟩
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨ties_put j rfl m trivial (n ▸ (Nat.add_le_add_left (count_le nofun) _).trans j.1) j.2.1, rfl⟩
end Graupel.Flat.Signer.Locks
