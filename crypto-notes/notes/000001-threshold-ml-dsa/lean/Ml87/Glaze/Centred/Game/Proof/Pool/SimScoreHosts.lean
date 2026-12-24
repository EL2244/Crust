import Ml87.Glaze.Centred.Game.Proof.Pool.SimScoreCode
import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameStep
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimScoreHosts` at the constants of ML-DSA-87.
/-! # The step Score: what each host answers -/
noncomputable section
namespace Glaze.Game.Hybrid.Scoring
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (k : Public) (i : Party Γ.ρ)

/-- What the step changes: the table of the oracles and the shares. -/
abbrev Cells (Γ : Setting) := Tab (Hashes Γ) × (B32 × ℕ → Option (Party Γ.ρ → Score))
/-- The cells in the last hybrid. -/
def fill (s : Below Γ) (a : Cells Γ) : Below Γ :=
  (fun x => a.1 (.inl x), s.2.1, { s.2.2.1 with real := a.2 }, { s.2.2.2.1 with ora := fun z => a.1 (.inr z) }, s.2.2.2.2)
/-- The cells in the check, where the shares are moved by `m`. -/
def place (z : B32 → Option (Pool Γ)) (id : B32) (q : Pool Γ) (m : ℕ → Party Γ.ρ → Score) (a : Cells Γ) : Under Γ :=
  (update z id (some { q with shares := fun n => (a.2 (id, n)).map (· + m n) }), a.1)

/-- The shares of an attempt, drawn at the first read. -/
def dealt (S : Finset (Party Γ.ρ)) (B : Order Γ) := ro (Z := B32 × ℕ) (V := fun _ => Party Γ.ρ → Score) fun _ => sharing S B.row

theorem law_cell {Q ι α σ : Type} {R : Q → Type} [d : DecidableEq ι] (h : (x : Q) → σ → PMF (R x × σ)) (t : ι → Option α) (n : ι)
    (ν : PMF α) (s : σ) : lawWith h (cell t n (sample ν)) s = (peek (t n) ν).map fun u => ((u, update t n (some u)), s) := by
  obtain rfl : d = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  unfold cell peek
  rcases e : t n with _ | v
  · simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [Option.elim_some, lawWith_pure, PMF.pure_map]; rw [← e, update_eq_self]
theorem fill_congr {s : Below Γ} {T : Tab (Hashes Γ)} {u H O} (h : ∀ x, T (.inl x) = H x) (o : ∀ z, T (.inr z) = O z) :
    fill s (T, u) = (H, s.2.1, { s.2.2.1 with real := u }, { s.2.2.2.1 with ora := O }, s.2.2.2.2) := by
  rw [← funext h, ← funext o]; rfl

/-! ## Reads -/
theorem left_read (sent) (v : Vault Γ) (s : Below Γ) (u) (y : Bytes ⊕ Ora Γ) (T : Tab (Hashes Γ)) :
    (ro laws y T).map (fun r => (r.1, v, fill s (r.2, u))) = lawWith (opL C Qa Qr k i sent) (asOp y) (v, fill s (T, u)) := by
  rcases y with x | z
  · simp only [asOp, op, lawWith_call, opL, under, operating, operate, via_map, via_call, hash, lawWith_map, topHost, ro_peek,
      PMF.map_comp]
    refine congrArg₂ _ (funext fun o => ?_) rfl
    refine congrArg (fun w => (o, v, w)) (fill_congr (fun y => ?_) fun z => by simp [update_of_ne])
    by_cases e : y = x
    · subst e; simp
    · simp [update_of_ne, e, fill]
  · simp only [asOp, op, lawWith_call, opL, under, operating, operate, ora, via_map, via_call, mid, lawWith_map, topHost, flat, upper]
    erw [lowL_keyed]
    simp only [keyHost, KeySt.readOra, ro_peek, PMF.map_comp]
    refine congrArg₂ _ (funext fun o => ?_) rfl
    refine congrArg (fun w => (o, v, w)) (fill_congr (fun z => by simp [update_of_ne, fill]) fun y => ?_)
    by_cases e : y = z
    · subst e; simp
    · simp [update_of_ne, e, fill]
theorem party_read (v : Vault Γ) (z) (y : Bytes ⊕ Ora Γ) (T : Tab (Hashes Γ)) :
    (ro laws y T).map (fun r => (r.1, v, z, r.2)) = lawWith (opG k i) (asOp y) (v, z, T) := by
  rcases y with x | x <;>
    simp only [asOp, op, lawWith_call, opG, callG, under, operate, ora, Scheme.link, lawWith_map, envHost, PMF.map_comp] <;> rfl
theorem relay_read (run pair sent x) (w : Rounds Γ × Stand Γ) (g) (y : Bytes ⊕ Ora Γ) (T : Tab (Hashes Γ)) :
    (ro laws y T).map (fun r => (r.1, w, g, r.2)) = lawWith (opR C Qa Qs i run pair sent x) (asOp y) (w, g, T) := by
  rcases y with y | y <;>
    simp only [asOp, op, lawWith_call, opR, under, relay, move, lawWith_map, check_oracle, envHost, PMF.map_comp] <;> rfl
section
variable {α : Type} (p : Reads Γ α) (T : Tab (Hashes Γ))
theorem left_reads (sent) (v : Vault Γ) (s : Below Γ) (u) : lawWith (opL C Qa Qr k i sent) (p.via asOp) (v, fill s (T, u)) =
    (lawWith (ro laws) p T).map fun r => (r.1, v, fill s (r.2, u)) := by
  rw [lawWith_via]
  exact (lawWith_abs (fun T => (v, fill s (T, u))) (left_read C Qa Qr k i sent v s u) p T).symm
theorem party_reads (v : Vault Γ) (z) : lawWith (opG k i) (p.via asOp) (v, z, T) = (lawWith (ro laws) p T).map fun r => (r.1, v, z, r.2) := by
  rw [lawWith_via]
  exact (lawWith_abs (fun T => (v, z, T)) (party_read k i v z) p T).symm
theorem relay_reads (run pair sent x) (w : Rounds Γ × Stand Γ) (g) : lawWith (opR C Qa Qs i run pair sent x) (p.via asOp) (w, g, T) =
    (lawWith (ro laws) p T).map fun r => (r.1, w, g, r.2) := by
  rw [lawWith_via]
  exact (lawWith_abs (fun T => (w, g, T)) (relay_read C Qa Qs i run pair sent x w g) p T).symm
end

/-! ## Scores -/
variable {C i} {id : B32} {n : ℕ} {v : Vault Γ} {e d} (S : Finset (Party Γ.ρ)) {B : Order Γ} (ch : Chal) (a : Cells Γ)
theorem left_score (sent) {s : Below Γ} {p c} (hi : i ∉ C) (hp : s.2.1.seats i id = some p) (seven : p.step = 7)
    (hc : s.2.2.1.coins id = some c) (taken : i ∈ c.taken) (hn : n < c.order.size) (he : v.listed (id, n) = some e)
    (hd : v.drawn (id, n) = some d) : lawWith (opL C Qa Qr k i sent) (op (.score id S B n ch)) (v, fill s a) =
      (dealt c.set c.order (id, n) a.2).bind fun u => (scored (Γ.row B.row) (Γ.Δ.rest v.key S i) e.1.κ d.1.2 ch).map fun x : ℤ =>
        (u.1 i - (if (c.set \ C).min = i then (c.named n c.last).1 + ∑ l ∈ c.set ∩ C, ((c.named n l).1 - u.1 l) else 0) + (p.known n).1 + x,
          v, fill s (a.1, u.2)) := by
  simp only [op, lawWith_call, opL, under, operating, operate, ask, via_bind, via_call, mid, lawWith_seq, topHost, flat, upper, fill,
    if_pos hi, asking, Ask.pool, hp, if_pos seven, lawWith_map]
  erw [lowL_coin]
  simp only [coinLayer, hc, Option.elim_some, if_pos (And.intro hi (And.intro taken hn)), if_true, lawWith_map, law_cell, dealt, ro_peek,
    PMF.map_comp, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  simp only [Function.comp, he, hd, via_map, via_sample, lawWith_map, lawWith_sample, PMF.map_comp]
  rfl
theorem party_score {z} {q : Pool Γ} {m} (joined : i ∈ q.joined) (hn : n < q.order.size) (he : v.listed (id, n) = some e)
    (hd : v.drawn (id, n) = some d) (zero : ∑ l ∈ q.set, m n l = 0) :
    lawWith (opG k i) (op (.score id S B n ch)) (v, place z id q m a) =
      (dealt q.set q.order (id, n) a.2).bind fun u => (scored (Γ.row B.row) (Γ.Δ.rest v.key S i) e.1.κ d.1.2 ch).map fun x : ℤ =>
        (u.1 i + m n i + x, v, place z id q m (a.1, u.2)) := by
  have shift : peek ((a.2 (id, n)).map (· + m n)) (sharing q.set q.order.row) = (peek (a.2 (id, n)) (sharing q.set q.order.row)).map (· + m n) := by
    cases a.2 (id, n)
    · exact (sharing_shift _ zero).symm
    · exact (PMF.pure_map (· + m n) _).symm
  simp only [op, lawWith_call, opG, callG, under, operate, ask, lawWith_seq, Scheme.link, check, poolFor, Ask.pool, place, update_self,
    Option.elim_some, Pool.serve, if_pos (And.intro joined hn), lawWith_map, law_cell, shift, dealt, ro_peek, PMF.map_comp,
    PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  simp only [Function.comp, he, hd, lawWith_map, lawWith_sample, PMF.map_comp, update_idem]
  refine congrArg₂ _ (funext fun x => ?_) rfl
  simp only [Function.comp, Pi.add_apply]
  congr 6
  funext j
  by_cases c : j = n
  · subst c; simp
  · simp [update_of_ne, c]
theorem relay_score (run pair sent) {b : ℕ} (j : ℕ) (seeds) (w : Rounds Γ × Stand Γ) {g : Game₁ Γ} {q u}
    (hq : g.1.shared id = some q) (hu : q.shares (B.number b j) = some u) (hn : B.number b j < q.order.size)
    (bad : ∀ l ∈ S ∩ C, l ∈ q.joined ∧ g.1.log.Corrupt l) :
    lawWith (opR C Qa Qs i run pair sent (.inr (.score id b seeds))) (op (.score id S B (B.number b j) ch)) (w, g) =
      .pure ((w.2.scores (id, b, i)).elim 0 (· j) - shiftOf C id S (B.number b j) w.2 (fun l => if l ∈ S ∩ C then u l else 0) i, w, g) := by
  have read : lawWith (checkHost Qa Qs) (forMembers (S ∩ C) 0 fun l => (·.join.getD 0) <$> move (.ideal (some l) (.share id (B.number b j)))) g =
      .pure (fun l => if l ∈ S ∩ C then u l else 0, g) := lawWith_each_pure fun l => by
    split_ifs with c
    · rw [lawWith_map, move, lawWith_call, check_ideal _ _ (fun i hi => by cases hi; exact (bad l c).2)]
      simp only [check, poolFor, Ask.pool, hq, Option.elim_some, Pool.serve, if_pos (And.intro (bad l c).1 hn), cell, hu, map_pure,
        lawWith_pure, PMF.pure_map]
      rw [← hq, update_eq_self]; rfl
    · rfl
  have pos : B.number b j - B.number b 0 = j := by simp only [Order.number]; omega
  simp only [op, lawWith_call, opR, under, relay, offsets, lawWith_seq, read, PMF.pure_bind, lawWith_pure, PMF.pure_map, pos]
  rfl

end Glaze.Game.Hybrid.Scoring
