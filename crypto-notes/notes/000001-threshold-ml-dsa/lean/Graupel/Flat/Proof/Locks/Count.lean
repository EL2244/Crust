import Graupel.Flat.Proof.Locks.Boxed
/-! # Flat Graupel: the oracle calls that toLock makes of its own -/
noncomputable section
namespace Graupel.Flat.Signer.Locks
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover)
open Graupel.Proof.Sign.Boxed (calls_digest)
variable {Q Z β γ ρ δ σ : Type} {R : Q → Type} {V : Z → Type} {c : Code R V β γ ρ δ σ} {C : Caps} {pk : PK} {mark : Q → Bool}

def Untold (y : Stage δ) : Prop := IsFixed y ∨ ∃ μ d, y = .opened μ d
/-- The calls that are still to come: 18 at each opening, 32 at each tell, and 6 at the end. -/
def left (C : Caps) (t : Tries β δ) : ℕ :=
  (C.tries - t.used.length) * 50 + count IsFixed t.stage * 18 + count Untold t.stage * 32 + 6
theorem calls_forges {hash : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls mark (hash y) 1) (l o) :
    Law.Calls mark (forges pk hash l o) 6 := by
  cases o with
  | none => trivial
  | some f =>
    refine calls_le (n := 4) (m := 2) ?_ (fun _ => calls_add (calls_digest h _) fun _ => calls_pure (n := 0) _) le_rfl
    exact calls_le (calls_add (calls_digest h _) fun _ => calls_add (h _) fun _ => calls_pure (n := 0) _)
      (fun _ => calls_add (h _) fun _ => calls_pure (n := 0) _) le_rfl
theorem spends_left {α : Type} {p : Prog Q R α} {f : α → ℕ} {n k : ℕ} (h : Law.Calls mark p n)
    (l : Leaves (fun r => f r + n ≤ k) p) (u : n ≤ k) : Law.Spends mark p k fun r j => f r ≤ j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le u
  exact ((spends_of h l).add j).imp fun r i ⟨_, u, v⟩ => by omega
theorem serve_left (hh : ∀ s y, Law.Calls mark (c.hash s y) 1) (hm : ∀ x n s, Law.Calls mark (c.more x n s) 0)
    (hf : ∀ x b s, Law.Calls mark (c.fixes x b s) 0) (ho : ∀ d μ W s, Law.Calls mark (c.opens d μ W s) 16)
    (ht : ∀ d r s, Law.Calls mark (c.tells d r s) 32) (hc : ∀ x d s, Law.Calls mark (c.closes x d s) 0)
    (x : Call Z γ) (s : Tries β δ × σ) (k : ℕ) (hx : ¬ x.isOra) (l : left C s.1 ≤ k) :
    Law.Spends mark (c.serve C pk x s) k fun r j => left C r.2.1 ≤ j := by
  obtain ⟨t, s⟩ := s
  rcases x with z | x | x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x
  · exact (hx rfl).elim
  · exact spends_left (Law.calls_map.2 (hm ..)) (leaves_map _ fun r => by cases r <;> exact l) (Nat.zero_le _)
  · by_cases h : ∃ b, Room C t x b
    swap; · rw [serve_full _ _ h]; exact l
    obtain ⟨b, h⟩ := h
    rw [serve_fix _ _ h]
    refine spends_left (Law.calls_map.2 (hf ..)) (leaves_map _ fun r => ?_) (Nat.zero_le _)
    have := count_add IsFixed t.stage x.τ (.fixed r.2)
    have := count_add Untold t.stage x.τ (.fixed r.2)
    have := h.2.2.2
    simp only [left, Tries.put, List.length_cons] at l ⊢
    omega
  · by_cases h : ∃ d, t.stage τ = .fixed d
    swap; · rw [serve_unfixed _ _ h]; exact l
    obtain ⟨d, h⟩ := h
    have e (μ d') := count_ends (P := IsFixed) (g := t.stage) (a := τ) (y := .opened μ d') ⟨d, h⟩ nofun
    have e' (y) := count_le (P := Untold) (g := t.stage) (a := τ) (y := y) fun _ => .inl ⟨d, h⟩
    rw [serve_opens _ _ h]
    refine spends_left (calls_add (calls_digest (hh s) _) fun _ => Law.calls_map.2 (ho ..))
      (leaves_bind (leaves_true _) fun μ _ => leaves_map _ fun r => ?_) ?_
    · have := e μ r.2.1; have := e' (.opened μ r.2.1)
      simp only [left, Tries.put] at l ⊢
      omega
    · have := e [] d
      simp only [left] at l
      omega
  · by_cases h : ∃ μ d, t.stage τ = .opened μ d ∧ r.Formed
    swap; · rw [serve_untold _ _ h]; exact l
    obtain ⟨μ, d, h, m⟩ := h
    have e (y : Option (Fin P4 × δ)) := count_ends (P := Untold) (g := t.stage) (a := τ)
      (y := y.elim .over fun y => .told μ y.2) (.inr ⟨μ, d, h⟩) (by cases y <;> rintro (⟨_, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩))
    have e' (y : Option (Fin P4 × δ)) := count_le (P := IsFixed) (g := t.stage) (a := τ)
      (y := y.elim .over fun y => .told μ y.2) (by cases y <;> exact nofun)
    rw [serve_tell _ _ h m]
    refine spends_left (Law.calls_map.2 (ht ..)) (leaves_map _ fun y => ?_) ?_
    · have := e y; have := e' y
      simp only [left, Tries.put] at l ⊢
      omega
    · have := e none
      simp only [left] at l
      omega
  · by_cases h : ∃ μ d, t.stage x.τ = .told μ d
    swap; · rw [serve_idle _ _ h]; exact l
    obtain ⟨μ, d, h⟩ := h
    rw [serve_close _ _ h]
    refine spends_left (Law.calls_map.2 (hc ..)) (leaves_map _ fun r => ?_) (Nat.zero_le _)
    have := count_le (P := IsFixed) (g := t.stage) (a := x.τ) (y := .over) nofun
    have := count_le (P := Untold) (g := t.stage) (a := x.τ) (y := .over) (by rintro (⟨_, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩))
    simp only [left, Tries.put] at l ⊢
    omega

section Parts
variable {up : (z : Inner) → Prog Q R z.Ans} (u : ∀ z, Law.Calls mark (up z) 1) (set : Cover) (k : Holder)
include u
theorem calls_read (y) : Law.Calls mark (read up set y) 1 := by
  unfold read; cases set y
  exacts [u _, trivial]
theorem calls_picked (d o) : Law.Calls mark (picked k (read up set) d o) 16 :=
  Law.calls_map.2 (calls_add (m := 0) (calls_each fun _ => Law.calls_map.2 (calls_read u set _)) fun _ => trivial)
theorem calls_telling (d r) : Law.Calls mark (telling (repicked k (read up set)) d r) 32 := by
  unfold telling; dsimp only; split
  · trivial
  · exact calls_add (m := 0) (calls_add (calls_each fun _ => calls_read u set _) fun _ => calls_picked u set k ..)
      fun _ => trivial
end Parts
theorem calls_shutting (k x d s) : Law.Calls (onBelow Lock.Call.isOracle) (shutting (C := C) k x d s) 0 := fun uk _ => by
  show Law.Calls _ (closing ..) 0
  unfold closing
  cases d.held with
  | none => trivial
  | some h =>
    refine calls_ite (calls_add (n := 0) (m := 0) (Law.calls_map.2 (calls_ite (calls_sample _) ?_)) fun _ _ _ => trivial)
      fun _ _ => trivial
    exact ⟨le_rfl, fun _ => trivial⟩
theorem lock_own (B) : (toLock C).Own Call.isOra (onBelow Lock.Call.isOracle) B (C.tries * 50 + 6) := by
  have u (z) : Law.Calls (onBelow Lock.Call.isOracle) (upLock (C := C) z) 1 := calls_one _
  have mine (p : Prog (Call Inner (Fin 8)) InReply Output) : ∀ s k, left C s.2.1 ≤ k →
      (toLock C).Mine Call.isOra (onBelow Lock.Call.isOracle) p s k := by
    induction p with
    | ret o => exact fun s k l => Law.calls_mono (calls_forges (calls_read u _) ..) ((Nat.le_add_left ..).trans l)
    | draw q f ih => exact fun s k l b _ => ih b s k l
    | ask x f ih =>
      intro s k l; by_cases hx : x.isOra = true
      · exact (if_pos hx).mpr fun r => ih r s k l
      refine (if_neg hx).mpr (Law.spends_map.2 ((serve_left (c := locking C s.1) (fun s => calls_read u _) (fun x n s => ?_)
        (fun _ _ _ _ _ _ _ => trivial) (fun d μ W s => Law.calls_map.2 ⟨Nat.zero_le _, fun _ => Law.calls_map.2 ?_⟩)
        (fun d r s => calls_telling u ..) (fun x d s => Law.calls_map.2 (calls_shutting _ x d s.2)) x s.2 k hx l).imp
          fun r j l => ih r.1 _ j l))
      · show Law.Calls _ (fresh C (fun _ => Rejection.idealBlock) x n s) 0
        unfold fresh; split
        exacts [fun _ _ _ _ => trivial, trivial]
      · exact calls_picked u ..
  refine fun _ _ _ => mine _ _ _ ?_
  have a : count IsFixed (fun _ : Name => (.new : Stage Try)) = 0 := count_start nofun
  have b : count Untold (fun _ : Name => (.new : Stage Try)) = 0 := count_start (by rintro (⟨_, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩))
  simp [left, Tries.start, a, b]
theorem lock_profile : (toLock C).Profile Call.isOra Lock.Call.isOracle id := fun x s hx => by
  rcases x with z | _ | _
  · refine ⟨reading upLock z s.2.2.1, ?_, fun k => ?_⟩
    · show _ <$> _ <$> _ <$> reading upLock z s.2.2.1 = _
      rw [Functor.map_map, Functor.map_map]; rfl
    · rcases z with (y | _) | _
      · show Weigh _ k (read upLock s.2.2.1 y) k
        unfold read; cases s.2.2.1 y
        exacts [weigh_below rfl le_rfl, trivial]
      all_goals exact weigh_below rfl le_rfl
  all_goals cases hx
end Graupel.Flat.Signer.Locks
