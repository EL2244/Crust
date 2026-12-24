import Graupel.Moves.Proof.DealtFuture
import Graupel.Moves.Proof.DealtHost
/-! # How the real values of one run differ from the simulated ones -/
noncomputable section
namespace Graupel.Reshare.Moves.Deal
open Classical Finset Function Common
open Graupel.Tamper (away)
variable {L : Line}

/-- The request of a run and the string of a dealer in the last record. -/
def ask (e : Record L) (n : Digest) : Request L := (e.runs n).elim ⟨0, 0, ∅, 0⟩ (·.q)
def string (e : Record L) (n : Digest) (j : Party) : Option Seed := (e.runs n).bind (·.dealt j)
/-- The place of a dealer in the pool of its run. -/
def slot (o : List Party) (j : Party) : Fin 128 := .ofNat 128 (o.idxOf j)
/-- Where the real bytes of a dealer lie among the simulator's. O lists the dealers that are honest at the first list. -/
def source (e : Record L) (O : Digest → List Party) (z : Dealer L) : Dealer L ⊕ Digest × Fin 128 :=
  if z.1.1 = (ask e z.2.1).old ∧ string e z.2.1 z.1.2 = some z.2.2 ∧ z.1.2 ∈ O z.2.1 then .inr (z.2.1, slot (O z.2.1) z.1.2) else .inl z
theorem slot_val {o : List Party} (once : o.Nodup) {j} (h : j ∈ o) : (slot o j).val = o.idxOf j :=
  Nat.mod_eq_of_lt ((List.idxOf_lt_length_of_mem h).trans_le (by simpa using once.length_le_card))
theorem source_inj {e : Record L} {O} (once : ∀ n, (O n).Nodup) : Injective (source e O) := by
  rintro ⟨⟨c, j⟩, n, f⟩ ⟨⟨c', j'⟩, n', f'⟩ h
  unfold source at h
  split_ifs at h with a b b
  · obtain ⟨rfl, u⟩ := Prod.ext_iff.1 (Sum.inr.inj h)
    have := congrArg Fin.val u
    rw [slot_val (once _) a.2.2, slot_val (once _) b.2.2, List.idxOf_inj a.2.2] at this
    obtain rfl : j = j' := this
    obtain rfl : c = c' := a.1.trans b.1.symm
    obtain rfl : f = f' := Option.some.inj (a.2.1.symm.trans b.2.1)
    rfl
  · exact Sum.inl.inj h
theorem slots {X : Type} {o : List Party} (once : o.Nodup) (V : Fin 128 → X) :
    o.map (fun j => V (slot o j)) = (List.range o.length).map fun k => V (.ofNat 128 k) :=
  List.ext_getElem (by simp) fun k _ _ => by simp [slot, once.idxOf_getElem]

/-- The multiples of the secret. -/
def scale (x : RQ) : ZQ →ₗ[ZQ] RQ := LinearMap.toSpanSingleton ZQ RQ x

/-- The secret, the last record, the dealers that are honest at each first list, and the coins of both boxes. -/
structure Ends (L : Line) where
  (x : RQ) (e : Record L) (O : Digest → List Party) (W : Bytes' L) (P P' : Digest × Party × Party → Point)
namespace Ends
variable (E : Ends L) (l : List (Sums.Box.Call L)) (p : Pub L) (n : Digest)
abbrev U (z : Dealer L) : Blinds := E.W (.inl z)
abbrev U' (z : Dealer L) : Blinds := E.W (source E.e E.O z)
abbrev V : Pools := fun n k => E.W (.inr (n, k))
abbrev ρ : Request L := ask E.e n
/-- The real blind of dealer j. -/
def blind (j : Party) : Values := if j ∈ E.O n then worth (E.V n (slot (E.O n) j))
  else (string E.e n j).elim 0 fun f => worth (E.U (((E.ρ n).old, j), n, f))
/-- What the simulated polynomial of dealer j lacks at party k. -/
def lack (j k : Party) : Point :=
  (scale E.x (away (E.e.fallen (E.ρ n).new) k * (lagrange (E.ρ n).signers j * away (E.e.fallen (E.ρ n).old) j)), owed E.x n (E.ρ n) (E.blind n) l p j k)
/-- The calls l lead from p to the last record. -/
structure Ahead : Prop where
  (sized : Sums.Sized L) (sound : Sound p) (ends : (run l p).2 = E.e) (once : ∀ n, (E.O n).Nodup)
  (sub : ∀ n, ∀ j ∈ E.O n, j ∈ (E.ρ n).signers)
/-- The real sums σ against the simulated values a of the run n. -/
structure Local (σ : Party → Point) (a : Part L) : Prop where
  stream : ∀ j k, E.P' (n, j, k) = E.P (n, j, k) + a.moved j k + signed (L.t (E.ρ n).new) k (E.lack l p n j k)
  sum : ∀ y, p.2.runs n = some y → ∀ k ∈ y.added \ p.2.fallen (E.ρ n).new, σ k = a.sum k + ∑ j ∈ (E.ρ n).signers, E.lack l p n j k
  early : weighed p n = none → a.lists = none ∧ heads n (E.ρ n) l p = E.O n
  late : ∀ v, weighed p n = some v → (∀ j ∈ honest p.2 (E.ρ n), j ∈ E.O n) ∧
    a.pool = ((order (E.ρ n) l p).map fun j => E.V n (slot (E.O n) j)).dropLast ∧ ∃ f, a.lists = some f ∧
      ∀ k, f k = listOf v.1 v.2 (a.sum k) + away (p.2.fallen (E.ρ n).new) k • rest E.x (E.ρ n) (E.blind n) p v
  bytes : ∀ m f, m.2 ∈ p.2.fallen m.1 → E.U' (m, n, f) = (a.written m f).getD (E.U (m, n, f))
  clean : ∀ m f, m.2 ∉ p.2.fallen m.1 → a.written m f = none
variable {E l p n} {y : Sums.Box.Call L} {m : Seat L} {j k : Party} {z : Run L} {σ σ' : Party → Point} {a a' : Part L}

theorem Ahead.next (h : E.Ahead (y :: l) p) : E.Ahead l (next y p) := ⟨h.sized, h.sound.next y, h.ends, h.once, h.sub⟩
theorem Ahead.fallen (h : E.Ahead l p) (c) : p.2.fallen c ⊆ E.e.fallen c := h.ends ▸ (grows_run l p).fallen c
theorem Ahead.few (h : E.Ahead l p) (c) : #(E.e.fallen c) < L.t c := h.ends ▸ (h.sound.run l).few c
theorem Ahead.runs (h : E.Ahead l p) (u : p.2.runs n = some z) : E.ρ n = z.q ∧
    ∀ j, z.dealt j ≠ none ∨ j ∈ p.2.fallen z.q.old → string E.e n j = z.dealt j := by
  obtain ⟨z', a, b, -, c⟩ := (grows_run l p).runs n z u
  rw [h.ends] at a
  exact ⟨by simp [ask, a, b], fun j v => by simp [string, a, c j v]⟩
theorem Ahead.admits (h : E.Ahead l p) (u : p.2.runs n ≠ none) : (E.ρ n).Admits := by
  obtain ⟨z, u⟩ := Option.ne_none_iff_exists'.1 u
  exact (h.runs u).1 ▸ h.sound.admits n z u
theorem Ahead.lack_new (h : E.Ahead l p) (u : k ∈ p.2.fallen (E.ρ n).new) : E.lack l p n j k = 0 := by
  simp [lack, owed_new u, away_mem (h.fallen _ u)]
theorem Ahead.lack_old (h : E.Ahead l p) (live : p.2.runs n ≠ none) (u : j ∈ p.2.fallen (E.ρ n).old) : E.lack l p n j k = 0 := by
  simp [lack, owed_old h.sound (h.admits live) u, away_mem (h.fallen _ u)]
theorem Ahead.lack_fits (h : E.Ahead l p) (live : p.2.runs n ≠ none) (u : j ∈ honest p.2 (E.ρ n)) : Fits (L.t (E.ρ n).new)
    (scale E.x (lagrange (E.ρ n).signers j * away (E.e.fallen (E.ρ n).old) j), E.blind n j) fun k => E.lack l p n j k := by
  have := (((fits_away (h.few (E.ρ n).new) ((h.sized _).2.1.trans (h.sized _).2.2)
    (lagrange (E.ρ n).signers j * away (E.e.fallen (E.ρ n).old) j)).map (scale E.x)).map (.inl ZQ RQ Values)).add
    ((owed_fits (x := E.x) (β := E.blind n) (l := l) h.sized h.sound (h.admits live) live u).map (.inr ZQ RQ Values))
  simpa only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add, lack, smul_eq_mul] using this
theorem Ahead.lack_sum (h : E.Ahead l p) (live : p.2.runs n ≠ none) (k) : ∑ j ∈ (E.ρ n).signers, E.lack l p n j k =
    (scale E.x (away (E.e.fallen (E.ρ n).new) k), ∑ j ∈ (E.ρ n).signers, owed E.x n (E.ρ n) (E.blind n) l p j k) := by
  refine Prod.ext ?_ Prod.snd_sum
  simp only [Prod.fst_sum, lack, ← map_sum, ← mul_sum, lagrange_away ((h.few _).trans_le (h.admits live).2.1), mul_one]
theorem listOf_add (T w) (u : Point) (c : ZQ) (x : RQ) (b : Values) :
    listOf T w (u + (scale x c, b)) = listOf T w u + (b + c • slope T w (x, 0)) := by
  have : slope T w (0, b) = b := by funext i; simp [slope]
  rw [listOf_eq, listOf_eq T w u, show (scale x c, b) = (0, b) + c • ((x, 0) : Point) from Prod.ext (zero_add _).symm (by simp),
    map_add, map_add, map_smul, this, add_assoc]
theorem Ahead.lack_list (h : E.Ahead l p) {v} (u : weighed p n = some v) (s : Point) (k) :
    listOf v.1 v.2 (s + ∑ j ∈ (E.ρ n).signers, E.lack l p n j k) =
      listOf v.1 v.2 s + away (p.2.fallen (E.ρ n).new) k • rest E.x (E.ρ n) (E.blind n) p v := by
  rw [h.lack_sum (weighed_on u), listOf_add, ← owed_sum (l := l) h.sound (h.admits (weighed_on u)) u, h.ends]
theorem lack_still (h : fell y p = none) : E.lack (y :: l) p n = E.lack l (next y p) n := by
  funext j k; rw [lack, lack, owed_still h]
theorem lack_fell (h : fell y p = some m) (j k) : E.lack (y :: l) p n j k =
    E.lack l (p.1, p.2.fall m) n j k + (0, gift E.x n (E.ρ n) (E.blind n) p m j k) := by
  simp only [lack, owed_fell h, Prod.mk_add_mk, add_zero]

/-- A call that corrupts nobody and gives the run no first list. It may change the sums before that list. -/
theorem Local.still (h : E.Local (y :: l) p n σ a) (f : fell y p = none) (w : weighed (next y p) n = weighed p n) (s : Party → Point)
    (sum : ∀ z, (next y p).2.runs n = some z → ∀ k ∈ z.added \ p.2.fallen (E.ρ n).new,
      σ' k = s k + ∑ j ∈ (E.ρ n).signers, E.lack (y :: l) p n j k) (same : weighed p n ≠ none → s = a.sum) :
    E.Local l (next y p) n σ' { a with sum := s } := by
  have g := fell_none f
  refine ⟨lack_still f ▸ h.stream, g ▸ lack_still f ▸ sum, fun u => ?_, fun v u => ?_, g ▸ h.bytes, g ▸ h.clean⟩
  · simpa only [heads, if_pos u] using h.early (w ▸ u)
  · obtain rfl := same (by simp [← w, u])
    simpa only [order_still f, honest, rest, g] using h.late v (w ▸ u)
/-- The call leaves the weights and the added parties of the run as they are. -/
def Quiet (p p' : Pub L) (n : Digest) : Prop := weighed p' n = weighed p n ∧
  ∀ z', p'.2.runs n = some z' → ∀ k ∈ z'.added, ∃ z, p.2.runs n = some z ∧ k ∈ z.added
theorem Local.quiet (h : E.Local (y :: l) p n σ a) (f : fell y p = none) (q : Quiet p (next y p) n) : E.Local l (next y p) n σ a :=
  h.still f q.1 a.sum (fun z' u k v => by
    obtain ⟨z, b, c⟩ := q.2 z' u k (mem_sdiff.1 v).1
    exact h.sum z b k (mem_sdiff.2 ⟨c, (mem_sdiff.1 v).2⟩)) fun _ => rfl
/-- The first list of the run. -/
theorem Local.first (h : E.Local (y :: l) p n σ a) (H : E.Ahead (y :: l) p) (f : fell y p = none) (u : weighed p n = none) {T w}
    (u' : weighed (next y p) n = some (T, w)) (q : ∀ z', (next y p).2.runs n = some z' → ∃ z, p.2.runs n = some z ∧ z'.added = z.added) :
    E.Local l (next y p) n σ { a with
      lists := some fun k => listOf T w (a.sum k) + away (p.2.fallen (E.ρ n).new) k •
        (∑ k : Fin (#(honest p.2 (E.ρ n)) - 1), worth (E.V n (.ofNat 128 k)) +
          (worth (E.V n (.ofNat 128 (#(honest p.2 (E.ρ n)) - 1))) + listOf T w (E.x, 0)) - listOf T w 0)
      pool := List.ofFn fun k : Fin (#(honest p.2 (E.ρ n)) - 1) => E.V n (.ofNat 128 k) } := by
  have g := fell_none f
  have o : order (E.ρ n) l (next y p) = E.O n := by simpa [heads, u'] using (h.early u).2
  have mem (j) : j ∈ E.O n ↔ j ∈ honest p.2 (E.ρ n) := by rw [← o, mem_order, honest, g]
  obtain ⟨c, len⟩ : ∃ c, #(honest p.2 (E.ρ n)) = c + 1 := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.2
    ⟨_, by simpa only [honest, least, g] using H.next.sound.least (H.next.admits (weighed_on u'))⟩)
  have len' : (E.O n).length = c + 1 := by rw [← o, order_length, honest, g, len]
  refine ⟨lack_still f ▸ h.stream, fun z' b k v => ?_, fun b => by simp [b] at u', fun v b => ?_, g ▸ h.bytes, g ▸ h.clean⟩
  · obtain ⟨z, d, e⟩ := q z' b
    exact lack_still f ▸ h.sum z d k (e ▸ g ▸ v)
  cases u'.symm.trans b
  refine ⟨fun j b => (mem j).2 (by rwa [honest, g] at b), ?_, _, rfl, fun k => ?_⟩
  · rw [o, slots (H.once n), len', List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat]
    exact List.ext_getElem (by simp [len]) fun k _ _ => by simp
  have : ∑ j ∈ honest p.2 (E.ρ n), E.blind n j = ∑ k ∈ range (c + 1), worth (E.V n (.ofNat 128 k)) := by
    rw [sum_congr (show _ = (E.O n).toFinset by ext j; simp only [List.mem_toFinset, mem]) fun j b =>
      show E.blind n j = worth (E.V n (slot (E.O n) j)) from if_pos (List.mem_toFinset.1 b), List.sum_toFinset _ (H.once n),
      slots (H.once n) fun k => worth (E.V n k), len', ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  rw [rest, show honest (next y p).2 (E.ρ n) = honest p.2 (E.ρ n) by rw [honest, g], this, sum_range_succ,
    Fin.sum_univ_eq_sum_range fun k => worth (E.V n (.ofNat 128 k)), len, listOf_eq T w (E.x, 0)]
  simp only [add_tsub_cancel_right, g, show ∀ a b c d : Values, a + (b + (c + d)) - c = d + (a + b) from fun _ _ _ _ => by abel]
end Ends
end Graupel.Reshare.Moves.Deal
