import MoulinTables.Proof.Wire.Ends.Relay.Twins

/-! # What the translator knows of each complete list -/
noncomputable section
namespace MoulinTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C : Finset p.Party) (key : Key)

/-- The true number, and the verdict on a number. -/
def number (V : Vault p) (x : Position) (c : Chal) : Fp := statistic key.2 (V.nonces x.attempt) c + (V.kits x.kit).mask
def Pass (V : Vault p) (x : Position) (D : Fp) : Prop := (V.kits x.kit).Passes .three (index p.seeds D)
/-- The record `r` of a complete list with its last complete view `w`, where `t` positions were asked for if no report was false and none passed. -/
structure Rec (B : Book p) (V : Vault p) (M : Notes R) (r : Record p) (w : View p) (t : ℕ) : Prop where
  made : ∀ y, Names r.list y → y ∈ B.made
  toss : r.toss = V.coins r.list.coin ∧ M.toss r.list.coin = r.toss
  top : B.Agreed C w ∧ w.list = r.list ∧ ∀ v, B.Agreed C v → v.list = r.list → v.steps.length ≤ w.steps.length
  truth : r.true ↔ w.steps = [] ∨ w.toss = r.toss ∧ ∀ k < done w, ∀ y, r.masks[k]? = some y → reported w k = y.2
  ready : (r.true → r.ready = done w ∧ (r.passed = none → r.asked = t)) ∧ (¬ r.true → r.passed = none → r.asked = r.ready)
  masks : ∀ (i : ℕ) x y, r.list.positions[i]? = some x → r.masks[i]? = some y →
    y.2 = number key V x y.1 ∧ M.mask x.kit = y.2 ∧ PickAt g key V r.list w.toss i (some y.1)
  asked : ∀ k < r.asked, ∀ x y, r.list.positions[k]? = some x → r.masks[k]? = some y → (Pass V x y.2 ↔ r.passed = some k)
  passed : ∀ i, (r.list, i) ∈ M.passed ↔ r.passed = some i
  under : r.true → r.asked ≤ t
  total : r.masks.length = w.total
/-- All records. -/
structure Known (B : Book p) (V : Vault p) (M : Notes R) (e : Name → View p → ℕ) : Prop where
  recs : ∀ n r, B.records n = some r → ∃ w, Rec g C key B V M r w (e n w)
  passed : ∀ l i, (l, i) ∈ M.passed → ∃ r, B.records l.coin = some r ∧ r.list = l
/-- The vault keeps the values of the items that were made, and its shifts. -/
structure Keeps' (B : Book p) (V V' : Vault p) : Prop where
  coins : ∀ n, .coin n ∈ B.made → V'.coins n = V.coins n
  nonces : ∀ a, .attempt a ∈ B.made → V'.nonces a = V.nonces a
  kits : ∀ κ, .kit κ ∈ B.made → V'.kits κ = V.kits κ
  shifts : ∀ z y, V.shifts z = some y → V'.shifts z = some y
theorem Keeps'.grown {B : Book p} {V V' : Vault p} (h : Grown V V') : Keeps' B V V' :=
  ⟨fun _ _ => by rw [h.1], fun _ _ => by rw [h.1], fun _ _ => by rw [h.1], h.2⟩
theorem names_at {l : Listing p} {i : ℕ} {x : Position} (h : l.positions[i]? = some x) : Names l (.attempt x.attempt) ∧ Names l (.kit x.kit) :=
  ⟨.inr (Listing.mem_items.2 ⟨i, Listing.at_attempt h⟩), .inr (Listing.mem_items.2 ⟨i, Listing.at_kit h⟩)⟩

variable {g C key} {B B' : Book p} {V V' : Vault p} {M M' : Notes R} {r : Record p} {w : View p} {t : ℕ}
theorem Rec.frame (h : Rec g C key B V M r w t) (made : B.made ⊆ B'.made) (ag : ∀ v, v.list = r.list → (B'.Agreed C v ↔ B.Agreed C v))
    (k : Keeps' B V V') (toss : M'.toss r.list.coin = M.toss r.list.coin)
    (mask : ∀ (i : ℕ) x, r.list.positions[i]? = some x → i < r.masks.length → M'.mask x.kit = M.mask x.kit)
    (passed : ∀ i, (r.list, i) ∈ M'.passed ↔ (r.list, i) ∈ M.passed) : Rec g C key B' V' M' r w t := by
  have at' {i : ℕ} {x : Position} (e : r.list.positions[i]? = some x) := And.intro (k.nonces _ (h.made _ (names_at e).1)) (k.kits _ (h.made _ (names_at e).2))
  refine ⟨fun y e => made (h.made y e), ⟨by rw [k.coins _ (h.made _ (.inl rfl))]; exact h.toss.1, toss.trans h.toss.2⟩,
    ⟨(ag _ h.top.2.1).2 h.top.1, h.top.2.1, fun v a b => h.top.2.2 v ((ag v b).1 a) b⟩, h.truth, h.ready, fun i x y a b => ?_,
    fun i hi x y a b => ?_, fun i => (passed i).trans (h.passed i), h.under, h.total⟩
  · obtain ⟨c, d, e⟩ := h.masks i x y a b
    exact ⟨by rw [number, (at' a).1, (at' a).2]; exact c, (mask i x a (List.getElem?_eq_some_iff.1 b).1).trans d,
      fun x hx => (e x hx).imp fun _ u => ⟨k.shifts _ _ u.1, u.2⟩⟩
  · rw [Pass, (at' a).2]; exact h.asked i hi x y a b
/-- A call that completes nothing. -/
theorem Known.quiet {e} (h : Known g C key B V M e) (rc : B'.records = B.records) (made : B.made ⊆ B'.made)
    (ag : ∀ n r, B.records n = some r → ∀ v, v.list = r.list → (B'.Agreed C v ↔ B.Agreed C v)) (k : Keeps' B V V') (n : Knows M M')
    (passed : M'.passed = M.passed) : Known g C key B' V' M' e :=
  ⟨fun m r a => (h.recs m r (rc ▸ a)).imp fun _ b => b.frame made (ag m r (rc ▸ a)) k (by rw [n.toss]) (fun _ _ _ _ => by rw [n.mask])
    fun _ => by rw [passed], fun l i a => rc ▸ h.passed l i (passed ▸ a)⟩

/-! ## Views -/
theorem done_next (o : Open p) (toss reply more) : done (next o toss reply more) = o.view.total := by simp [done, View.total]
theorem sent_next (o : Open p) (toss reply more) : sent (next o toss reply more) = done o.view := by simp [done, sent]
theorem sent_le (v : View p) : sent v ≤ done v := done_total { v with steps := v.steps.dropLast }
theorem position_at {v : View p} {i : ℕ} {x : Position} (h : v.list.positions[i]? = some x) : position v i = x := by simp [position, List.getD_eq_getElem?_getD, h]
theorem passes_cell (κ : Kit p.seeds) (D : Fp) : κ.Passes .three (cellOf p D).val ↔ κ.Passes .three (index p.seeds D) := by
  have : ((cellOf p D).val : ℤ) = index p.seeds D % 128 := by simp only [cellOf, Fin.val_ofNat]; omega
  simp only [Kit.Passes, this, Row.cells, Row.k₀]
  omega
variable {W : Desk R} {v : View p} {chals : List Chal} {i : ℕ} {x : Position}
theorem job_number (h : v.list.positions[i]? = some x) : (listJob key W V v.list chals).number v i = number key V x (chals.getD i 0) := by
  simp only [Job.number, listJob, position_at h, if_pos (names_at h).1, if_pos (names_at h).2, values, number, statistic]
  push_cast
  simp only [mul_sum, mul_left_comm]
theorem job_passes (h : v.list.positions[i]? = some x) : (listJob key W V v.list chals).Passes v i ↔ Pass V x (reported v i) := by
  simp only [Job.Passes, listJob, position_at h, if_pos (names_at h).2, values, Pass, passes_cell]
  split_ifs with e <;> simp [e]
theorem job_answer (h : v.list.positions[i]? = some x) : (listJob key W V v.list chals).answer v i =
    if Pass V x (reported v i) then some ((V.nonces x.attempt).mask + modq (scale (chals.getD i 0) key.2.1)) else none := by
  rw [Job.answer, modq_scale]
  refine if_congr (job_passes h) ?_ rfl
  simp only [listJob, position_at h, if_pos (names_at h).1, values]
theorem job_agree (h : (v.steps.map (·.2)).sum ≤ v.list.positions.length) : Agree v (listJob key W V v.list chals).setting (W.setting chals) := by
  have n (i) (hi : i < v.list.positions.length) := names_at (List.getElem?_eq_getElem hi)
  have q (i) (hi : i < v.list.positions.length) := position_at (List.getElem?_eq_getElem hi)
  exact ⟨rfl, rfl, if_pos (.inl rfl), fun i hi => if_pos (q i hi ▸ (n i hi).2), fun i hi => if_pos (q i hi ▸ (n i hi).1), h⟩

end MoulinTables.Wire.Ends.Relay
