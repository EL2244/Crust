import Glaze.Game.Quantum.Proof.Sessions.CutBase
import Glaze.Game.Quantum.Proof.Sessions.CutTracks
/-! # Sessions against quantum calls: the caller of the desk is orderly -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Cutting
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (Runs)
open Duty
variable {Γ : Setting} {α : Type}

abbrev Sites (Γ : Setting) := Set (Site Γ)
/-! ## The discipline at each level -/
def deskDuty : Duty (Desk.Ans (Γ := Γ)) (Sites Γ) where
  pre | .seal a, S => a ∉ S ∧ a.2.1 < 2 ^ 16 | .open a, S => a ∈ S | _, _ => True
  next | .seal a, S => insert a S | _, S => S
  fair _ _ := True
def overDuty : Duty (Two (Desk.Ans (Γ := Γ)) fun _ : Bytes => Out) (Sites Γ) where
  pre | .inl x, S => deskDuty.pre x S | .inr _, _ => True
  next | .inl x, S => deskDuty.next x S | .inr _, S => S
  fair _ _ := True
/-- A pool that a party joins has at most `2¹⁶` blocks. -/
def opDuty (i : Party Γ.ρ) : Duty (Op.Ans (Γ := Γ)) (Sites Γ) where
  pre | .commit id _ b, S => (id, b, i) ∉ S ∧ b < 2 ^ 16 | .open id b _, S => (id, b, i) ∈ S | _, _ => True
  next | .commit id _ b, S => insert (id, b, i) S | _, S => S
  fair | .join _ _ B, r => r = true → B ≤ 2 ^ 16 | _, _ => True
def innerDuty : Duty (Sess.Inner.Ans (Γ := Γ)) (Sites Γ) where
  pre | .act i x, S => (opDuty i).pre x S | _, _ => True
  next | .act i x, S => (opDuty i).next x S | _, S => S
  fair | .act i x, r => (opDuty i).fair x r | _, _ => True
theorem orderly_of {p : Prog (Desk Γ) Desk.Ans α} {S : Sites Γ} (h : deskDuty.Tracks p S fun _ _ => True) : Orderly p S := by
  induction p generalizing S with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have e (r) := ih r (h.2 r trivial)
    cases x with
    | «seal» a => exact ⟨h.1.1, h.1.2, e⟩
    | «open» a => exact ⟨h.1, e⟩
    | _ => exact e

/-! ## The ledgers -/
/-- A sealed site of party `i` is past the stage fresh, and a block at the stage committed is sealed. -/
def Led (i : Party Γ.ρ) (l : Ledger Γ) (S : Sites Γ) : Prop := ∀ id,
  (∀ b, (id, b, i) ∈ S → ∃ p, l.pools id = some p ∧ p.stage b ≠ .fresh) ∧
  ∀ p, l.pools id = some p → p.blocks ≤ 2 ^ 16 ∧ ∀ b cm, p.stage b = .committed cm → (id, b, i) ∈ S
variable {i : Party Γ.ρ} {l : Ledger Γ} {S : Sites Γ} {id : B32} {p : Held Γ} {b : ℕ}
theorem Led.put (h : Led i l S) {S' : Sites Γ} (same : ∀ id' b, id' ≠ id → ((id', b, i) ∈ S' ↔ (id', b, i) ∈ S))
    (a : ∀ b, (id, b, i) ∈ S' → p.stage b ≠ .fresh) (c : p.blocks ≤ 2 ^ 16) (e : ∀ b cm, p.stage b = .committed cm → (id, b, i) ∈ S') :
    Led i { l with pools := update l.pools id (some p) } S' := fun id' => by
  by_cases n : id' = id
  · subst n; simp only [update_self]
    exact ⟨fun b m => ⟨p, rfl, a b m⟩, fun q eq => by cases eq; exact ⟨c, e⟩⟩
  · simp only [update_of_ne n, same id' _ n]; exact h id'
theorem Led.used (h : Led i l S) (hp : l.pools id = some p) (m : (id, b, i) ∈ S) : p.stage b ≠ .fresh := by
  obtain ⟨q, e, n⟩ := (h id).1 b m; cases hp.symm.trans e; exact n
theorem Led.staged (h : Led i l S) (hp : l.pools id = some p) {t : Stage Γ} (n : t ≠ .fresh) (c : ∀ cm, t ≠ .committed cm) :
    Led i (l.staged id p b t) S := by
  refine h.put (fun _ _ _ => .rfl) (fun b' m => ?_) ((h id).2 p hp).1 fun b' cm e => ?_
  · by_cases e : b' = b
    · subst e; simpa only [update_self]
    · simpa only [update_of_ne e] using h.used hp m
  · by_cases e' : b' = b
    · subst e'; simp only [update_self] at e; exact absurd e (c cm)
    · simp only [update_of_ne e'] at e; exact ((h id).2 p hp).2 b' cm e
theorem Led.sealed (h : Led i l S) (hp : l.pools id = some p) (cm : Dig) :
    Led i (l.staged id p b (.committed cm)) (insert (id, b, i) S) := by
  refine h.put (fun _ _ n => by simp [n]) (fun b' m => ?_) ((h id).2 p hp).1 fun b' cm e => ?_
  · by_cases e : b' = b
    · subst e; simp
    · simpa only [update_of_ne e] using h.used hp (by simpa [e] using m)
  · by_cases e' : b' = b
    · subst e'; exact .inl rfl
    · simp only [update_of_ne e'] at e; exact .inr (((h id).2 p hp).2 b' cm e)
/-- The ledger of `i` fits the new sites, and so do the ledgers of the others. -/
def Fits (i : Party Γ.ρ) (S : Sites Γ) (r : Said Γ × Ledger Γ) (S' : Sites Γ) : Prop :=
  Led i r.2 S' ∧ ∀ j ≠ i, ∀ l, Led j l S → Led j l S'
theorem Led.fits (h : Led i l S) {y : Said Γ} : (opDuty i).Tracks (pure (y, l)) S (Fits i S) := ⟨h, fun _ _ _ h => h⟩
theorem tracks_control (h : Led i l S) (k : Public) (run : ℕ) (x) : (opDuty i).Tracks (control k i run x l) S (Fits i S) := by
  have idle {x : Op Γ} (d : Direct x) : Runs (opDuty i).Idle (fun _ => True) (op x) :=
    Runs.call fun _ => by cases x <;> first | exact d.elim | exact ⟨trivial, rfl⟩
  have many {β : Type} {n} {f : Fin n → Code Γ β} (e : ∀ j, Runs (opDuty i).Idle (fun _ => True) (f j)) :
      Runs (opDuty i).Idle (fun _ => True) (each n f) := (Runs.each e).mono (fun _ => id) fun _ _ => trivial
  have members {β : Type} {T : Finset (Party Γ.ρ)} {d : β} {f} (e : ∀ j, Runs (opDuty i).Idle (fun _ => True) (f j)) :
      Runs (opDuty i).Idle (fun _ => True) (forMembers (M := Code Γ) T d f) := many fun j => Runs.ite (fun _ => e j) fun _ => trivial
  have dig (m) : Runs (opDuty i).Idle (fun _ => True) (digest (fun x => op (.hash x)) k.pk m) :=
    (idle (by trivial)).bind fun _ _ => (idle (by trivial)).bind fun _ _ => trivial
  rcases x with x | x
  · cases x <;> simp only [control] <;> first | exact h.fits | (split_ifs <;> exact ⟨h, fun _ _ _ h => h⟩)
  cases x <;> simp only [control]
  · refine Tracks.ite (fun c => ⟨trivial, fun r hr => Tracks.ite (fun e => Led.fits ?_) fun _ => h.fits⟩) fun _ => h.fits
    refine h.put (fun _ _ _ => .rfl) (fun b m => ?_) (hr e) fun _ _ e => by cases e
    obtain ⟨q, e, -⟩ := (h _).1 b m; cases c.1.symm.trans e
  · split
    · rename_i p hp
      refine Tracks.idle_bind (idle (by trivial)) fun _ _ => ?_
      split_ifs
      · refine Led.fits (h.put (fun _ _ _ => .rfl) (fun b m => ?_) ?_ ?_)
        exacts [h.used (p := p) hp m, ((h _).2 p hp).1, ((h _).2 p hp).2]
      · exact h.fits
    · exact h.fits
  · split
    · rename_i p hp
      refine Tracks.ite (fun c => ⟨⟨fun m => h.used hp m c.2.2, c.2.1.trans_le ((h _).2 p hp).1⟩, fun r _ =>
        ⟨h.sealed hp _, fun j n l e id => ?_⟩⟩) fun _ => h.fits
      simpa [opDuty, n] using e id
    · exact h.fits
  · split
    · rename_i p M hp _
      exact Tracks.ite (fun c => Tracks.idle_bind (dig _) fun _ _ => Tracks.idle_bind (idle (by trivial)) fun _ _ =>
        ⟨((h _).2 p hp).2 _ _ c, fun _ _ => (h.staged hp (by nofun) (by nofun)).fits⟩) fun _ => h.fits
    · exact h.fits
  · split
    · rename_i p hp
      split
      · refine Tracks.idle_bind (members fun _ => idle (by trivial)) fun _ _ => Tracks.ite (fun _ => Tracks.idle_bind (dig _) fun _ _ =>
          Tracks.idle_bind (many fun _ => ?_) fun _ _ => (h.staged hp (by nofun) (by nofun)).fits) fun _ => h.fits
        refine Runs.bind (members fun _ => idle (by trivial)) fun _ _ => Runs.bind (P := fun _ => True) ?_ fun c _ => ?_
        · refine Runs.bind (P := fun _ => True) (many fun _ => idle (by trivial)) fun _ _ => Runs.bind (P := fun _ => True) ?_ fun _ _ => trivial
          exact many fun _ => Runs.map (idle (by trivial))
        · cases c; exacts [trivial, Runs.map (idle (by trivial))]
      · exact h.fits
    · exact h.fits
  · split
    · rename_i p hp
      split
      · split
        · exact Tracks.ite (fun _ => Tracks.idle_bind (idle (by trivial)) fun _ _ =>
            Tracks.ite (fun _ => (h.staged hp (by nofun) (by nofun)).fits) fun _ => (h.staged hp (by nofun) (by nofun)).fits) fun _ => (h.staged hp (by nofun) (by nofun)).fits
        · exact (h.staged hp (by nofun) (by nofun)).fits
      · exact h.fits
    · exact h.fits
  · split
    · rename_i p hp
      split
      · exact Tracks.idle_bind (members fun _ => idle (by trivial)) fun _ _ =>
          Tracks.ite (fun _ => ⟨trivial, fun _ _ => (h.staged hp (by nofun) (by nofun)).fits⟩) fun _ => (h.staged hp (by nofun) (by nofun)).fits
      · exact h.fits
    · exact h.fits
theorem tracks_act {p : Code Γ α} {P} (h : (opDuty i).Tracks p S P) :
    innerDuty.Tracks (p.via fun y => call (R := Sess.Inner.Ans) (.act i y)) S P := by
  induction p generalizing S with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩
theorem tracks_ruling (U : PieceSet Γ.ρ) (Qa Qs : ℕ) (k : Public) (x) (g : Sess.Top Γ) (h : ∀ i, Led i (g.2 i) S) :
    innerDuty.Tracks (Sess.ruling U Qa Qs k x g) S fun r S' => ∀ i, Led i (r.2.2 i) S' := by
  rcases x with (x | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact ⟨trivial, fun _ _ => h⟩
  · exact ⟨trivial, fun _ _ => h⟩
  · refine Tracks.ite (fun _ => Tracks.map (tracks_act ((tracks_control (h i) k run x).mono fun r S' e j => ?_))) fun _ => h
    by_cases n : j = i
    · subst n; simpa only [update_self] using e.1
    · simpa only [update_of_ne n] using e.2 j n _ (h j)
  · exact h
  · exact Tracks.ite (fun _ => ⟨trivial, fun _ _ => h⟩) fun _ => h

/-! ## The pools of the check -/
def Small (z : Sess.Pools Γ) : Prop := ∀ id p, z id = some p → p.blocks * Γ.ρ.K < 2 ^ 16
/-- What a call to join tells. -/
def Joined : (x : Ask Γ) → x.Ans → Prop | .join _ _ B, r => r = true → B * Γ.ρ.K < 2 ^ 16 | _, _ => True
theorem runs_check {z : Sess.Pools Γ} (h : Small z) (c) (x : Ask Γ) :
    Runs (fun _ => False) (fun r => Joined x r.1 ∧ Small r.2) (check c x z) := by
  refine Runs.elim (fun _ => ⟨by cases x <;> first | trivial | exact nofun, h⟩) fun p hp => ?_
  have small : p.blocks * Γ.ρ.K < 2 ^ 16 := by
    cases x with
    | join id S B =>
      rcases Option.or_eq_some_iff.1 hp with e | ⟨-, e⟩
      · exact h _ _ e
      · split_ifs at e with c; cases e; exact c.2
    | _ => exact h _ _ hp
  have cel {ι β : Type} (t : ι → Option β) (n : ι) (q : PMF β) :
      Runs (fun _ => False) (fun _ => True) (cell t n (sample q : Sess.OnHashes Γ β)) :=
    Runs.elim (fun _ => Runs.map (Runs.sample q)) fun _ _ => trivial
  refine Runs.map (Runs.mono (ok := fun _ => False) (P := fun r => Joined x r.1 ∧ r.2.blocks = p.blocks) ?_ (fun _ => id)
    fun r e => ⟨e.1, fun id q eq => ?_⟩)
  · cases c <;> cases x <;> simp only [Pool.serve] <;> first
      | exact ⟨trivial, rfl⟩
      | exact ⟨nofun, rfl⟩
      | exact Runs.ite (fun _ _ => ⟨trivial, rfl⟩) fun _ => ⟨trivial, rfl⟩
      | exact Runs.ite (fun _ => Runs.map ((cel ..).mono (fun _ => id) fun _ _ => ⟨trivial, rfl⟩)) fun _ => ⟨trivial, rfl⟩
      | exact Runs.ite (fun _ => (cel ..).bind fun _ _ => (cel ..).bind fun _ _ => ⟨trivial, rfl⟩) fun _ => ⟨trivial, rfl⟩
      | (refine Runs.pure ?_; split_ifs with c
         exacts [⟨fun _ => c.2.1 ▸ small, rfl⟩, ⟨nofun, rfl⟩])
      | (refine Runs.pure ⟨trivial, ?_⟩; split_ifs <;> rfl)
  · by_cases n : id = x.pool
    · subst n; simp only [update_self] at eq; cases eq; exact e.2 ▸ small
    · simp only [update_of_ne n] at eq; exact h _ _ eq
theorem runs_checked {z : Sess.Pools Γ} (h : Small z) (c) (x : Ask Γ) :
    Runs overDuty.Idle (fun r => Joined x r.1 ∧ Small r.2) (checked c x z) := Runs.via (fun _ => False.elim) (runs_check h c x)
theorem runs_hand (i : Party Γ.ρ) (p : Calls Γ α) {z : Sess.Pools Γ} (h : Small z) :
    Runs overDuty.Idle (fun r => Small r.2) (p.serve (hand i) z) := by
  refine (Runs.serve (fun x z _ h => ?_) (Runs.all p) h).mono (fun _ => id) fun _ e => e.2
  rcases x with (x | x) | x
  exacts [⟨fun _ => ⟨trivial, rfl⟩, fun _ => h⟩, ⟨fun _ => ⟨trivial, rfl⟩, fun _ => h⟩,
    (runs_checked h _ x).mono (fun _ => id) fun _ e => e.2]
theorem tracks_parties (hK : 0 < Γ.ρ.K) (U : Finset (Party Γ.ρ)) (k : Public) (y) (s : Sess.Real Γ) (S) (h : Small s.pools)
    (pre : innerDuty.pre y S) : overDuty.Tracks (parties U k y s) S fun r S' =>
      innerDuty.fair y r.1 ∧ S' = innerDuty.next y S ∧ Small r.2.pools := by
  rcases y with y | y | ⟨c, x⟩ | ⟨i, x⟩
  · exact ⟨trivial, fun _ _ => ⟨trivial, rfl, h⟩⟩
  · exact ⟨trivial, fun _ _ => ⟨trivial, rfl, h⟩⟩
  · exact Tracks.map ((Tracks.idle (runs_checked h c x)).mono fun _ _ e => ⟨trivial, e.2, e.1.2⟩)
  cases x with
  | commit id T b =>
    rw [parties_commit]
    exact Tracks.bind (P := fun _ S' => S' = insert (id, b, i) S) ⟨pre, fun _ _ => rfl⟩ fun _ _ e =>
      Tracks.idle_bind (runs_hand i _ h) fun _ e' => ⟨trivial, e, e'⟩
  | «open» id b v =>
    exact Tracks.idle_bind (Runs.each (P := fun _ _ => True) fun _ => Runs.call fun _ => ⟨trivial, rfl⟩) fun _ _ =>
      ⟨pre, fun _ _ => ⟨trivial, rfl, h⟩⟩
  | respond =>
    refine Tracks.idle_bind (T := fun _ => True) (Runs.bind (Runs.each (P := fun _ _ => True) fun _ => Runs.ite (fun _ => Runs.ite
      (fun _ => ?_) fun _ => ?_) fun _ => trivial) fun _ _ => trivial) fun _ _ => ⟨trivial, rfl, h⟩ <;> exact Runs.call fun _ => ⟨trivial, rfl⟩
  | join id T B =>
    rw [parties_direct _ _ _ _ (by trivial), operate, serve_seq, ask, serve_call]
    refine Tracks.map (Tracks.idle_bind (runs_checked h _ _) fun r e => ?_)
    by_cases ok : r.1 = true
    · exact (Tracks.idle (runs_hand i _ e.2)).mono fun _ _ e' => ⟨fun _ => (Nat.le_mul_of_pos_right _ hK).trans (e.1 ok).le, e'.2, e'.1⟩
    · rw [if_neg ok]; exact ⟨nofun, rfl, e.2⟩
  | _ => rw [parties_direct _ _ _ _ (by trivial)]; exact Tracks.map ((Tracks.idle (runs_hand i _ h)).mono fun _ _ e => ⟨trivial, e.2, e.1⟩)

theorem orderly (n : Numbers) (U : PieceSet Γ.ρ) (B) (row : Γ.ρ ∈ rows) : Orderly ((above n U).run B ()) ∅ := by
  have hK : 0 < Γ.ρ.K := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> simp
  refine orderly_of (Tracks.map ((Tracks.serve (d := overDuty) (J := fun _ => True) (P := fun _ _ => True) (fun y T S _ pre => ?_) ?_
    trivial).mono fun _ _ _ => trivial))
  · rcases y with y | y
    · exact ⟨pre, fun _ _ => ⟨trivial, rfl, trivial⟩⟩
    · simp only [keeps]; split; exacts [⟨trivial, rfl, trivial⟩, fun _ _ => ⟨trivial, rfl, trivial⟩]
  · refine fun a _ d _ K _ => (Tracks.around (J := fun s S => (∀ i, Led i (s.2.1.2 i) S) ∧ Small s.2.2.pools)
      (fun x s S h => Tracks.map (Tracks.serve (tracks_parties hK U.1 s.1) (tracks_ruling U _ _ _ x _ h.1) h.2)) _
      ⟨fun i id => ⟨fun _ => False.elim, fun _ e => (Option.some_ne_none _ e.symm).elim⟩, fun _ _ e => (Option.some_ne_none _ e.symm).elim⟩).bind fun r S _ => ?_
    have h (x) : Runs (overDuty (Γ := Γ)).Idle (fun _ => True) (hash x) := Runs.call fun _ => ⟨trivial, rfl⟩
    refine (Tracks.idle (T := fun _ => True) (Runs.map ?_)).mono fun _ _ _ => trivial
    exact Runs.bind (P := fun _ => True) (Runs.bind (P := fun _ => True) (Runs.bind (P := fun _ => True)
      ((h _).bind fun _ _ => (h _).bind fun _ _ => trivial) fun _ _ => (h _).bind fun _ _ => trivial) fun _ _ => (h _).bind fun _ _ => trivial)
      fun _ _ => trivial

end Glaze.Game.Quantum.Sessions.Cutting
