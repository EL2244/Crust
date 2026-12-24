import Graupel.Flat.Proof.Locks.Serve
/-! # Flat Graupel: attempts with a count of shut attempts -/
noncomputable section
namespace Graupel.Flat.Signer.Locks.Hybrid
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover)
open Graupel.Proof.Hops.Keygen (leaves_mono leaves_fmap)
open scoped ENNReal

/-- A value that a run uses at most once may be drawn at its use. -/
theorem val_once {Q α β σ : Type} {R : Q → Type} {h : β → (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ → PMF (R x × σ)}
    {fin : α → σ → ℝ≥0∞} (μ : PMF β) (gone : σ → Prop)
    (after : ∀ b x s, gone s → h b x s = h' x s ∧ ∀ r ∈ (h b x s).support, gone r.2)
    (before : ∀ x s, ¬ gone s → (∀ b, h b x s = h' x s) ∨
      (h' x s = μ.bind (h · x s) ∧ ∀ b, ∀ r ∈ (h b x s).support, gone r.2)) (p : Prog Q R α) (s : σ) :
    avg μ (fun b => val (h b) fin p s) = val h' fin p s := by
  have done (b) (p : Prog Q R α) (s) (j : gone s) : val (h b) fin p s = val h' fin p s :=
    val_drop id gone (fun x t j => ⟨(PMF.map_id _).trans (after b x t j).1, (after b x t j).2⟩) (fun _ _ _ => rfl) p s j
  induction p generalizing s with
  | ret a => simp only [val_ret, avg_const]
  | draw q k ih => simp only [val_draw]; exact (Lock.avg_comm ..).trans (congrArg _ (funext fun y => ih y s))
  | ask x k ih =>
    by_cases j : gone s
    · simp only [done _ _ s j, avg_const]
    simp only [val_ask]
    rcases before x s j with e | ⟨e, w⟩
    · simp only [e]; exact (Lock.avg_comm ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
    · rw [e, Lock.avg_then]
      exact congrArg _ (funext fun b => Lock.avg_congr fun r hr => done b _ _ (w b r hr))

variable {Q Q' Z β γ ρ δ σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {C : Caps} {pk : PK}
/-- Code with its calls sent along r. -/
def routed (c : Code R V β γ ρ δ σ) (r : (x : Q) → Prog Q' R' (R x)) : Code R' V β γ ρ δ σ :=
  ⟨fun z s => (c.ora z s).via r, fun s y => (c.hash s y).via r, fun x n s => (c.more x n s).via r,
    fun x b s => (c.fixes x b s).via r, fun d μ W s => (c.opens d μ W s).via r, fun d m s => (c.tells d m s).via r,
    fun x d s => (c.closes x d s).via r, c.frees⟩
theorem serve_routed (c : Code R V β γ ρ δ σ) (r : (x : Q) → Prog Q' R' (R x)) (x s) :
    (routed c r).serve C pk x s = (c.serve C pk x s).via r := by
  obtain ⟨t, s⟩ := s
  rcases x with z | x | x | ⟨τ, msg, W⟩ | ⟨τ, m⟩ | x
  · exact (Hop.via_map ..).symm
  · exact (Hop.via_map ..).symm
  · by_cases h : ∃ b, Room C t x b
    · obtain ⟨b, h⟩ := h; rw [serve_fix _ _ h, serve_fix _ _ h, Hop.via_map]; rfl
    · rw [serve_full _ _ h, serve_full _ _ h]; rfl
  · by_cases h : ∃ d, t.stage τ = .fixed d
    · obtain ⟨d, h⟩ := h
      rw [serve_opens _ _ h, serve_opens _ _ h, Hop.via_bind, digest_via]
      exact congrArg _ (funext fun μ => (Hop.via_map ..).symm)
    · rw [serve_unfixed _ _ h, serve_unfixed _ _ h]; rfl
  · by_cases h : ∃ μ d, t.stage τ = .opened μ d ∧ m.Formed
    · obtain ⟨μ, d, h, f⟩ := h; rw [serve_tell _ _ h f, serve_tell _ _ h f, Hop.via_map]; rfl
    · rw [serve_untold _ _ h, serve_untold _ _ h]; rfl
  · by_cases h : ∃ μ d, t.stage x.τ = .told μ d
    · obtain ⟨μ, d, h⟩ := h; rw [serve_close _ _ h, serve_close _ _ h, Hop.via_map]; rfl
    · rw [serve_idle _ _ h, serve_idle _ _ h]; rfl

theorem fixed_drawn (g : (z : Z) → V z) (p : PMF β) : fixed g (sample p) = p := PMF.bind_pure p
variable (M : ZMatrix) (shut : PMF (Masks C.bits)) (x : Close) (d : Try)
theorem unlocked_via (r : (x : Q) → Prog Q' R' (R x)) (s : σ) :
    (unlocked C M shut x d s).via r = unlocked C M shut x d s := by
  unfold unlocked closing
  by_cases a : x.agreed <;> cases d.held <;> simp only [a, if_true, if_false] <;> split <;> rfl
theorem unlocked_state (s : σ) :
    (unlocked C M shut x d s : Prog Q R _) = (fun y => (y.1, s)) <$> unlocked C M shut x d () := by
  unfold unlocked closing
  by_cases a : x.agreed <;> cases d.held <;> simp only [a, if_true, if_false] <;> split <;> rfl
theorem unlocked_free (h : Released x d) (shut' : PMF (Masks C.bits)) (s : σ) :
    (unlocked C M shut x d s : Prog Q R _) = unlocked C M shut' x d s := (if_pos h).trans (if_pos h).symm
theorem unlocked_bind (g : (z : Z) → V z) (h : ¬ Released x d) (s : σ) :
    fixed g (unlocked C M shut x d s) = shut.bind fun b => fixed g (unlocked C M (pure b) x d s) := by
  simp only [unlocked, if_neg h, closing]
  cases d.held with
  | none => exact (PMF.bind_const ..).symm
  | some y =>
    by_cases a : x.agreed <;> simp only [a, if_true, if_false, Option.elim, fixed_bind, fixed_map, fixed_drawn, Lock.pmf_pure,
      PMF.pure_bind, PMF.map_bind] <;> exact PMF.bind_comm ..

variable (C) (k : Holder) (up : (z : Inner) → Prog Q R z.Ans)
/-- The steps in which the state counts shut attempts, and number n takes its masks from mask n. -/
def counted (mask : ℕ → PMF (Masks C.bits)) : Code R Inner.Ans PlainBlock (Fin 8) (Fin 8 → Seed) Try (Cover × ℕ) :=
  late C k up (drawn k up) (fun set => repicked k (read up set)) fun x d n =>
    unlocked C k.zMatrix (mask n) x d (if Released x d then n else n + 1)
variable {C} (mask : ℕ → PMF (Masks C.bits))
theorem routed_counted : routed (counted C k call mask) up = counted C k up mask := by
  simp only [routed, counted, late, drawn, Hop.via_map, Hop.via_bind, reading_via, read_via, fresh_via, telling_via,
    repicked_via, picked_via, unlocked_via]
  rfl
/-- The attempt has begun and is not over. -/
def Live : Stage δ → Prop | .new | .over => _root_.False | _ => True
theorem live_new : ¬ Live (δ := δ) .new := fun h => h
theorem live_over : ¬ Live (δ := δ) .over := fun h => h
/-- The count and the live attempts fit under the number of attempts begun. -/
def Tight (C : Caps) (t : Tries β δ) (n : ℕ) : Prop := n + count Live t.stage ≤ t.used.length ∧ t.used.length ≤ C.tries
theorem tight_room {t : Tries β δ} {n a μ d} (j : Tight C t n) (h : t.stage a = .told μ d) : n < C.tries := by
  have := count_ends (P := Live) (g := t.stage) (a := a) (y := .over) (by rw [h]; trivial) live_over
  have := j.1; have := j.2; omega
theorem counted_next (x t set n) : Leaves (fun r => n ≤ r.2.2.2 ∧ (Tight C t n → Tight C r.2.1 r.2.2.2))
    ((counted C k up mask).serve C pk x (t, set, n)) := by
  rcases x with z | x | x | ⟨τ, msg, W⟩ | ⟨τ, m⟩ | x
  · exact leaves_fmap (leaves_map _ fun _ => ⟨le_rfl, id⟩)
  · refine leaves_fmap ?_
    simp only [counted, late, fresh]; split
    exacts [fun _ _ => ⟨le_rfl, id⟩, ⟨le_rfl, id⟩]
  · by_cases h : ∃ b, Room C t x b
    swap; · rw [serve_full _ _ h]; exact ⟨le_rfl, id⟩
    obtain ⟨b, h⟩ := h
    rw [serve_fix _ _ h]
    refine leaves_map _ fun r => ⟨le_rfl, fun j => ⟨?_, h.2.2.2⟩⟩
    exact (Nat.add_le_add_left (count_add ..) n).trans (Nat.succ_le_succ j.1)
  · by_cases h : ∃ d, t.stage τ = .fixed d
    swap; · rw [serve_unfixed _ _ h]; exact ⟨le_rfl, id⟩
    obtain ⟨d, h⟩ := h
    rw [serve_opens _ _ h]
    refine leaves_bind (leaves_true _) fun μ _ => leaves_fmap (leaves_map _ fun r => ⟨le_rfl, fun j => ⟨?_, j.2⟩⟩)
    exact (Nat.add_le_add_left (count_le fun _ => by rw [h]; trivial) n).trans j.1
  · by_cases h : ∃ μ d, t.stage τ = .opened μ d ∧ m.Formed
    swap; · rw [serve_untold _ _ h]; exact ⟨le_rfl, id⟩
    obtain ⟨μ, d, h, f⟩ := h
    rw [serve_tell _ _ h f]
    refine leaves_map _ fun r => ⟨le_rfl, fun j => ⟨?_, j.2⟩⟩
    exact (Nat.add_le_add_left (count_le fun _ => by rw [h]; trivial) n).trans j.1
  · by_cases h : ∃ μ d, t.stage x.τ = .told μ d
    swap; · rw [serve_idle _ _ h]; exact ⟨le_rfl, id⟩
    obtain ⟨μ, d, h⟩ := h
    rw [serve_close _ _ h]
    refine leaves_fmap (leaves_fmap ?_)
    show Leaves _ (unlocked ..)
    rw [unlocked_state]
    have e := count_ends (P := Live) (g := t.stage) (a := x.τ) (y := .over) (by rw [h]; trivial) live_over
    refine leaves_map _ fun r => ⟨by dsimp only; split <;> omega, fun j => ⟨?_, j.2⟩⟩
    have := j.1
    show _ + count Live (update t.stage x.τ .over) ≤ t.used.length
    dsimp only; split <;> omega
/-- The count may be dropped where all numbers below the cap take one law of masks. -/
theorem counted_drop (masks : Holder → ℕ → PMF (Masks C.bits)) (shut : Holder → PMF (Masks C.bits))
    (e : ∀ k n, n < C.tries → masks k n = shut k) (B) :
    (tried C (fun k => counted C k call (masks k)) (fun _ => none, 0)).chance B =
    (tried C (fun k => late C k call (drawn k call) (fun set => repicked k (read call set)) (unlocked C k.zMatrix (shut k)))
      (fun _ => none, ())).chance B := by
  unfold tried
  refine on_drop (ν := Inner.dist) (fun s : Holder × Tries PlainBlock Try × Cover × ℕ => (s.1, s.2.1, s.2.2.1, ())) (fun s => Tight C s.2.1 s.2.2.2)
    (fun g => ?_) (fun g => ?_) (fun g x s j => ⟨?_, ?_⟩) (fun g o s _ => ?_) B
  · simp only [fixed_map, PMF.map_comp]; rfl
  · exact support_leaves g fun _ => ⟨by simp [Tries.start, count_start live_new], Nat.zero_le _⟩
  · obtain ⟨k, t, set, n⟩ := s
    rw [← fixed_map]
    refine congrArg _ ?_
    rcases x with z | x | x | ⟨τ, msg, W⟩ | ⟨τ, m⟩ | x
    · simp only [hosting, serve_ora, counted, late, Functor.map_map]
    · simp only [hosting, serve_more, counted, late, fresh, Functor.map_map]
      split <;> rfl
    · by_cases h : ∃ b, Room C t x b
      · obtain ⟨b, h⟩ := h; simp only [hosting, serve_fix _ _ h, Functor.map_map]; rfl
      · simp only [hosting, serve_full _ _ h]; rfl
    · by_cases h : ∃ d, t.stage τ = .fixed d
      · obtain ⟨d, h⟩ := h; simp only [hosting, serve_opens _ _ h, counted, late, Functor.map_map, _root_.map_bind]
      · simp only [hosting, serve_unfixed _ _ h]; rfl
    · by_cases h : ∃ μ d, t.stage τ = .opened μ d ∧ m.Formed
      · obtain ⟨μ, d, h, f⟩ := h; simp only [hosting, serve_tell _ _ h f, Functor.map_map]; rfl
      · simp only [hosting, serve_untold _ _ h]; rfl
    · by_cases h : ∃ μ d, t.stage x.τ = .told μ d
      · obtain ⟨μ, d, h⟩ := h
        simp only [hosting, serve_close _ _ h, counted, late, e k n (tight_room j h), Functor.map_map]
        rw [unlocked_state, Functor.map_map]
      · simp only [hosting, serve_idle _ _ h]; rfl
  · exact support_leaves g (leaves_fmap (leaves_mono (counted_next s.1 call (masks s.1) x s.2.1 s.2.2.1 s.2.2.2) fun _ h => h.2 j))
  · simp only [Code.forges, counted, late]
end Graupel.Flat.Signer.Locks.Hybrid
