import Ml87.Glaze.Joined.Proof.Pool.SimScoreCode
-- A copy of `Glaze.Joined.Proof.Pool.SimScoreHosts` at the constants of ML-DSA-87.
/-! # Reads and scores: what each host answers -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ) (k : Public) (i : Party Γ.ρ)

/-- What the steps change: the table of the oracles and the shares. -/
abbrev Cells (Γ : Setting) := Tab (Hashes Γ) × (Sid × ℕ → Option (Party Γ.ρ → Score))
/-- The cells in the last hybrid. -/
def fill (s : Below Γ) (a : Cells Γ) : Below Γ :=
  (fun x => a.1 (.inl x), s.2.1, { s.2.2.1 with real := a.2 }, { s.2.2.2.1 with ora := fun z => a.1 (.inr z) }, s.2.2.2.2)
/-- The cells in the check, where the shares are moved by `m`. -/
def place (z : Sid → Option (Pool Γ)) (id : Sid) (q : Pool Γ) (m : ℕ → Party Γ.ρ → Score) (a : Cells Γ) : Under Γ :=
  (update z id (some { q with shares := fun n => (a.2 (id, n)).map (· + m n) }), a.1)
/-- The shares of an attempt, drawn at the first read. -/
def dealt (c : Late Γ) := ro (Z := Sid × ℕ) (V := fun _ => Party Γ.ρ → Score) fun x => sharing C c x.2
theorem fill_congr {s : Below Γ} {T : Tab (Hashes Γ)} {u H O} (h : ∀ x, T (.inl x) = H x) (o : ∀ z, T (.inr z) = O z) :
    fill s (T, u) = (H, s.2.1, { s.2.2.1 with real := u }, { s.2.2.2.1 with ora := O }, s.2.2.2.2) := by
  rw [← funext h, ← funext o]; rfl

/-! ## Reads -/
theorem left_read (sent) (v : Vault Γ) (s : Below Γ) (u) (y : Bytes ⊕ Ora Γ) (T : Tab (Hashes Γ)) :
    (ro laws y T).map (fun r => (r.1, v, fill s (r.2, u))) = lawWith (opL ν C Qa k i sent) (asOp y) (v, fill s (T, u)) := by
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
    (ro laws y T).map (fun r => (r.1, w, g, r.2)) = lawWith (opR ν C Qa Qs i run pair sent x) (asOp y) (w, g, T) := by
  rcases y with y | y <;>
    simp only [asOp, op, lawWith_call, opR, under, relay, move, lawWith_map, check_oracle, envHost, PMF.map_comp] <;> rfl
section
variable {α : Type} (p : Reads Γ α) (T : Tab (Hashes Γ))
theorem left_reads (sent) (v : Vault Γ) (s : Below Γ) (u) : lawWith (opL ν C Qa k i sent) (p.via asOp) (v, fill s (T, u)) =
    (lawWith (ro laws) p T).map fun r => (r.1, v, fill s (r.2, u)) := by
  rw [lawWith_via]
  exact (lawWith_abs (fun T => (v, fill s (T, u))) (left_read ν C Qa k i sent v s u) p T).symm
theorem party_reads (v : Vault Γ) (z) : lawWith (opG k i) (p.via asOp) (v, z, T) = (lawWith (ro laws) p T).map fun r => (r.1, v, z, r.2) := by
  rw [lawWith_via]
  exact (lawWith_abs (fun T => (v, z, T)) (party_read k i v z) p T).symm
theorem relay_reads (run pair sent x) (w : Rounds Γ × Stand Γ) (g) : lawWith (opR ν C Qa Qs i run pair sent x) (p.via asOp) (w, g, T) =
    (lawWith (ro laws) p T).map fun r => (r.1, w, g, r.2) := by
  rw [lawWith_via]
  exact (lawWith_abs (fun T => (w, g, T)) (relay_read ν C Qa Qs i run pair sent x w g) p T).symm
/-- The table holds all that the program reads on its way to `x`. -/
def Fixed (x : α) (T : Tab (Hashes Γ)) : Prop := ∀ T', Grows T T' → lawWith (ro laws) p T' = .pure (x, T')
variable {p T}
theorem Fixed.mono {x T'} (h : Fixed p x T) (g : Grows T T') : Fixed p x T' := fun _ g' => h _ (grows_trans g g')
theorem Fixed.party {x} (h : Fixed p x T) (v : Vault Γ) (z) : lawWith (opG k i) (p.via asOp) (v, z, T) = .pure (x, v, z, T) := by
  rw [party_reads, h T (.refl _), PMF.pure_map]
end

/-! ## Scores -/
/-- The shares of the check are the split shares, moved by `m`. -/
theorem sharing_shift {c : Late Γ} {q : Pool Γ} {τ n} {m : Party Γ.ρ → Score} (order : q.order.bare = c.order) (joined : q.joined = c.set \ C)
    (due : τ.due n = (c.due.getD 0 (n / 4)).1 (Fin.ofNat _ n) - ∑ l ∈ c.set \ C, m l) : q.sharing τ n = (sharing C c n).map (· + m) := by
  show q.order.line.coin.bind _ = (c.order.line.coin.bind _).map _
  rw [PMF.map_bind, ← order]
  refine congrArg _ (funext fun E => ?_)
  have := given_map (Common.unif (Party Γ.ρ → Score)) (· + m) fun u => ∑ l ∈ q.joined, u l = E.1 - τ.due n
  rw [show (Common.unif (Party Γ.ρ → Score)).map (· + m) = _ from unif_map_equiv (Equiv.addRight m)] at this
  rw [this]
  refine congrArg (PMF.map _ <| given _ ·) (funext fun u => propext ?_)
  simp only [Pi.add_apply, sum_add_distrib, joined, due]
  exact ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩
variable {C i} {id : Sid} {n : ℕ} {v : Vault Γ} {e d} (S : Finset (Party Γ.ρ)) {B : Order Γ} (ch : Chal) (a : Cells Γ)
theorem lower_share {c w} {u : LowSt Γ} (hc : u.1.coins id = some c) (hw : c.shares = some w) (hi : i ∈ c.set \ C) (hn : n < c.order.size) :
    lawWith (lowL C) (coin (.share i id n)) u = (peek (u.1.real (id, n)) (sharing C c n)).map fun a =>
      (a i, { u.1 with real := update u.1.real (id, n) (some a) }, u.2) := by
  rw [lowL_coin]
  simp only [coinLayer, hc, hw, Option.elim_some, hi, hn, and_self, if_true, lawWith_map, law_cell, PMF.map_comp]; rfl
theorem left_score (sent) {s : Below Γ} {p c w} (hp : s.2.1.seats i id = some p) (five : p.step = 5)
    (hc : s.2.2.1.coins id = some c) (hw : c.shares = some w) (hi : i ∈ c.set \ C) (hn : n < c.order.size) (he : v.listed (id, n) = some e)
    (hd : v.drawn (id, n) = some d) : lawWith (opL ν C Qa k i sent) (op (.score id S B n ch)) (v, fill s a) =
      (dealt C c (id, n) a.2).bind fun u => (scored B.line (Γ.Δ.rest v.key S i) e.1.κ d.1.2 ch).map fun x : ℤ =>
        (u.1 i + (p.known (n / 4)).1 (Fin.ofNat _ n) + x, v, fill s (a.1, u.2)) := by
  simp only [op, lawWith_call, opL, under, operating, operate, ask, via_bind, via_call, mid, lawWith_seq, topHost, flat, upper, fill,
    if_pos (mem_sdiff.1 hi).2, asking, Ask.pool, hp, if_pos five, lawWith_map]
  erw [lower_share (c := c) (by exact hc) hw hi hn]
  simp only [dealt, ro_peek, PMF.map_comp, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  simp only [Function.comp, he, hd, via_map, via_sample, lawWith_map, lawWith_sample, PMF.map_comp]
  rfl
theorem party_score {z} {q : Pool Γ} {c τ m} (tossed : q.tossed = some τ) (joined : i ∈ q.joined) (hn : n < q.order.size) (he : v.listed (id, n) = some e)
    (hd : v.drawn (id, n) = some d) (law : q.sharing τ n = (sharing C c n).map (· + m n)) :
    lawWith (opG k i) (op (.score id S B n ch)) (v, place z id q m a) =
      (dealt C c (id, n) a.2).bind fun u => (scored B.line (Γ.Δ.rest v.key S i) e.1.κ d.1.2 ch).map fun x : ℤ =>
        (u.1 i + m n i + x, v, place z id q m (a.1, u.2)) := by
  have shift : peek ((a.2 (id, n)).map (· + m n)) (Pool.sharing { q with tossed := some τ, shares := fun n => (a.2 (id, n)).map (· + m n) } τ n) =
      (peek (a.2 (id, n)) (sharing C c n)).map (· + m n) := by
    cases a.2 (id, n)
    · exact law
    · exact (PMF.pure_map (· + m n) _).symm
  simp only [op, lawWith_call, opG, callG, under, operate, ask, lawWith_seq, Scheme.link, check, poolFor, Ask.pool, place, update_self,
    Option.elim_some, Pool.serve, tossed, if_pos (And.intro joined hn), lawWith_map, law_cell, shift, dealt, ro_peek, PMF.map_comp,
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
theorem relay_score (run pair sent) {b : ℕ} (j : ℕ) (picks) (w : (Rounds Γ × Stand Γ) × Game₁ Γ) :
    lawWith (opR ν C Qa Qs i run pair sent (.inr (.score id b picks))) (op (.score id S B (B.number b j) ch)) w =
      .pure ((w.1.2.scores (id, b, i)).elim 0 (· j), w) := by
  have pos : B.number b j - B.number b 0 = j := by simp only [Order.number]; omega
  simp only [op, lawWith_call, opR, under, relay, lawWith_pure, PMF.pure_map, pos]

end Glaze.Game.Joined.Hybrid
