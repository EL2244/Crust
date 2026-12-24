import Refine.Pingo.Proof.Engine.Circuit.New
import Refine.Pingo.Proof.Engine.Circuit.Rows
import Pingo.Engine.Proof.CircuitReads
/-! # The circuit -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Refine.Pingo.Rig (sentIn fairAt)
variable {Γ : Family} (τ : Tower)

/-- The points of the drawn bits and masks, and the replies, for each attempt. -/
structure Points (Γ : Family) (τ : Tower) where
  x : ℕ → Engine.In (Rig.circuit Γ).Fair Γ.row.active → τ.E
  μ : ℕ → (Rig.circuit Γ).P → τ.E
  e : ℕ → (Rig.circuit Γ).P → Bit
variable {τ}
def Points.wire (I : Points Γ τ) (w : Engine.Wire (Engine.In (Rig.circuit Γ).Fair Γ.row.active) (Rig.circuit Γ).P) (k : ℕ) : τ.E := (Rig.circuit Γ).wire (I.x k) (I.μ k) (I.e k) w
open Cc
/-- The number of the wire that takes the shown value of a masked place. -/
def wireNo (Γ : Family) (p : (Rig.circuit Γ).P) : Option ℕ := Cc.number Γ.row.active Γ.row.nE p
theorem wireNo_none (p : (Rig.circuit Γ).P) : wireNo Γ p = none ↔ (Rig.circuit Γ).Open p := by
  cases p with
  | d l => exact ⟨fun _ => ⟨l, rfl⟩, fun _ => rfl⟩
  | _ => exact ⟨nofun, fun ⟨_, e⟩ => nomatch e⟩
def IsOutput (W n : ℕ) (I : Points Γ τ) (o : circuit.Output) (p : (Rig.circuit Γ).P) : Prop :=
  IsPairs τ W n o.products.val (((Rig.circuit Γ).prods p).map fun t => (I.wire t.1, I.wire t.2)) ∧
  IsWire τ W n o.linear (fun k => (Rig.circuit Γ).linear (I.x k) (I.μ k) (I.e k) p) ∧ o.out.map (·.val) = wireNo Γ p
/-- A wire of the model, on its own types. -/
def wv (I : Points Γ τ) (w : Engine.Global Γ.row.active Γ.row.nE) : ℕ → τ.E := I.wire w
theorem wv_append (I : Points Γ τ) (u v) : wv I (u ++ v) = wv I u + wv I v :=
  funext fun _ => (congrArg List.sum List.map_append).trans List.sum_append
theorem wv_one (I : Points Γ τ) (s k) : wv I [s] k = (Rig.circuit Γ).src (I.x k) (I.μ k) (I.e k) s := add_zero _
/-- The wires that ok names hold their wires of the model, and s bits are opened. -/
structure Good (W n : ℕ) (I : Points Γ τ) (c : circuit.Circuit) (ok : ℕ → Prop) (s : ℕ) : Prop where
  fine : Fine Γ.row.active Γ.row.nE Γ.row.far
  shape : Shape W n c
  row : c.row.active.val = Γ.row.active ∧ c.row.chain.val = Γ.row.nE ∧ c.far.val = Γ.row.far / 256
  count : c.wires.val.length = total Γ.row.active Γ.row.nE
  wires : ∀ i < total Γ.row.active Γ.row.nE, ok i → ∀ k < n, wireAt τ (c.wires.val[i]!).val W k = wv I (meaning _ _ Γ.row.far i) k
  shown : c.shown.val.length = s ∧ s ≤ 13 ∧ ∀ l < s, IsBits W n (c.shown.val[l]!).val fun k => I.e k (.d (.ofNat _ l))
/-- The circuit has listed the outputs of round r, and holds the shown values of the first j of them. -/
def Filled (W n : ℕ) (I : Points Γ τ) (c : circuit.Circuit) (r j : ℕ) : Prop := (1 ≤ r ∧ r ≤ 25) ∧
  Good W n I c (fun i => since Γ.row.active Γ.row.nE Γ.row.far i ≤ r ∨ made r i ∨ some i ∈ ((sentIn Γ r).take j).map (wireNo Γ))
    (if 13 ≤ r ∧ j = (sentIn Γ r).length then r - 12 else r - 13)
def Ready (W n : ℕ) (I : Points Γ τ) (c : circuit.Circuit) (r : ℕ) : Prop :=
  Good W n I c (fun i => since Γ.row.active Γ.row.nE Γ.row.far i ≤ r) (r - 13)
variable {W n : ℕ} {I I' : Points Γ τ} {c : circuit.Circuit} {r j : ℕ}

theorem sent_eq (r : ℕ) : sentIn Γ r = sent Γ.row.active Γ.row.nE Γ.row.far r := rfl
theorem Good.mono {ok ok' : ℕ → Prop} {s} (h : Good W n I c ok s) (hk : ∀ i < total Γ.row.active Γ.row.nE, ok' i → ok i) : Good W n I c ok' s :=
  { h with wires := fun i hi q => h.wires i hi (hk i hi q) }
theorem Good.val {ok : ℕ → Prop} {s} (h : Good W n I c ok s) (l : List ℕ) (hl : ∀ i ∈ l, i < total Γ.row.active Γ.row.nE ∧ ok i) :
    ∀ k < n, val τ W c.wires.val l k = wv I (mean _ _ Γ.row.far l) k := by
  intro k hk
  induction l with
  | nil => rfl
  | cons i l ih =>
    have := h.wires i (hl i (by simp)).1 (hl i (by simp)).2 k hk
    rw [mean, List.flatMap_cons, wv_append, Pi.add_apply, ← this, ← mean, ← ih fun x hx => hl x (by simp [hx])]
    simp [Cc.val]
theorem wire_to {u x y} (h : IsWire τ W n u x) (e : ∀ k < n, x k = y k) : IsWire τ W n u y := ⟨h.1, fun k hk => (h.2 k hk).trans (e k hk)⟩
theorem Good.get {ok : ℕ → Prop} {s} (h : Good W n I c ok s) (i : ℕ) (hi : i < c.wires.val.length) (q : ok i) :
    IsWire τ W n c.wires.val[i] (wv I (meaning _ _ Γ.row.far i)) :=
  ⟨h.shape.each _ (List.getElem_mem hi), fun k hk => by rw [← h.wires i (h.count ▸ hi) q k hk, getElem!_pos c.wires.val i hi]⟩
theorem Good.put {ok ok' : ℕ → Prop} {s} (h : Good W n I c ok s) (i : ℕ) (u) (hu : IsWire τ W n u (wv I (meaning _ _ Γ.row.far i)))
    (y) (hy : y.val = c.wires.val.set i u) (hk : ∀ x, ok' x → ok x ∨ x = i) : Good W n I { c with wires := y } ok' s := by
  have := h.shape.count
  refine ⟨h.fine, ⟨h.shape.words, h.shape.small, h.shape.room, by simpa [hy] using this, fun v hv => ?_⟩, h.row, by simpa [hy] using h.count,
    fun x hx q k hk' => ?_, h.shown⟩
  · rcases List.mem_or_eq_of_mem_set (hy ▸ hv) with e | e
    exacts [h.shape.each _ e, e ▸ hu.1]
  · have hx' : x < c.wires.val.length := h.count ▸ hx
    show wireAt τ (y.val[x]!).val W k = _
    rw [hy, getElem!_pos _ x (by simpa using hx'), List.getElem_set]
    split
    · subst_vars; exact hu.2 k hk'
    · rw [← getElem!_pos c.wires.val x hx']; exact h.wires x hx ((hk x q).resolve_right fun e => by omega) k hk'
theorem points_congr (hx : I'.x = I.x) (hμ : I'.μ = I.μ) (w) (k : ℕ) (he : ∀ q, .shown q ∈ w → I'.e k q = I.e k q) : I'.wire w k = I.wire w k := by
  simp only [Points.wire, Engine.Circuit.wire, hx, hμ]
  refine congrArg _ (List.map_congr_left fun s hs => ?_)
  cases s with
  | shown q => simp only [Engine.Circuit.src, he q hs]
  | _ => rfl
theorem plan_of {ok s} (h : Good W n I c ok s) (hr : 1 ≤ r ∧ r ≤ 25) : Planned Γ.row.active Γ.row.nE Γ.row.far r := h.fine.1 r (by omega) hr.1
theorem sent_split {a m f : ℕ} (h : Planned a m f r) : (sent a m f r).length = (plan a m r).length + (Cc.opened a m r).length ∧
    ∀ j p, (sent a m f r)[j]? = some p → if j < (plan a m r).length then (Cc.number a m p).isSome else
      13 ≤ r ∧ j = (plan a m r).length ∧ p = .d (.ofNat _ (r - 13)) := by
  have len : (sent a m f r).length = (plan a m r).length + (Cc.opened a m r).length := by simpa using congrArg List.length h.1
  refine ⟨len, fun j p hp => ?_⟩
  split
  · rename_i c
    have := congrArg (·[j]?) h.1
    simp only [List.getElem?_map, hp, Option.map_some] at this
    rw [List.getElem?_append_left (by simpa using c), List.getElem?_map, List.getElem?_eq_getElem c, Option.map_some] at this
    have e := congrArg (·.2.2) (Option.some.inj this)
    dsimp only at e
    rw [e]; exact (h.2.2.2.2.1 _ (List.getElem_mem c)).1
  · rename_i c
    have : (Cc.opened a m r)[j - (plan a m r).length]? = some p := by rw [← h.2.1, List.getElem?_drop, ← hp]; congr 1; omega
    unfold Cc.opened at this
    split at this
    · rename_i q
      obtain ⟨e1, e2⟩ := List.getElem?_eq_some_iff.1 this
      simp only [List.length_singleton] at e1
      exact ⟨q, by omega, by simpa using e2.symm⟩
    · simp at this

theorem Filled.done (h : Filled W n I c r (sentIn Γ r).length) : Ready W n I c (r + 1) := by
  obtain ⟨hr, h⟩ := h
  have p := plan_of h hr
  have : (if 13 ≤ r ∧ (sentIn Γ r).length = (sentIn Γ r).length then r - 12 else r - 13) = r + 1 - 13 := by split <;> omega
  rw [this, List.take_length] at h
  exact h.mono fun i hi q => (Nat.le_succ_iff.1 q).imp_right fun e => p.2.2.2.2.2.2 i hi e
/-- Both read replies of earlier rounds only. -/
theorem Filled.congr (h : Filled W n I c r 0) (hx : I'.x = I.x) (hμ : I'.μ = I.μ)
    (he : ∀ k p, (Rig.circuit Γ).round p < r → I'.e k p = I.e k p) : Filled W n I' c r 0 := by
  obtain ⟨hr, h⟩ := h
  have p := plan_of h hr
  refine ⟨hr, h.fine, h.shape, h.row, h.count, fun i hi q k hk => ?_, h.shown.1, h.shown.2.1, fun l hl => ?_⟩
  · rw [h.wires i hi q k hk]
    refine (points_congr hx hμ _ k fun x hs => he k x ?_).symm
    refine (fun z (this : z < since Γ.row.active Γ.row.nE Γ.row.far i - if (239 ≤ i ∧ i < 252) ∨ (234 ≤ i ∧ i < 239) then 1 else 0) => show z < r from ?_) _
      (h.fine.2.1.2.1 i hi _ hs)
    rcases q with q | q | q
    · omega
    · unfold made at q; unfold since at this; split_ifs at this <;> omega
    · simp at q
  · have z : ¬ (13 ≤ r ∧ 0 = (sentIn Γ r).length) := fun e => p.2.2.2.1.ne e.2
    have := h.shown.2.2 l hl
    have b := h.shown.2.1
    rw [if_neg z] at hl b
    refine ⟨this.1, fun k hk => (this.2 k hk).trans (he k _ ?_).symm⟩
    show 13 + l % 13 < r
    omega
theorem Ready.shown (h : Ready W n I c 26) : c.shown.length = 13 ∧
    ∀ l : Fin 13, ∀ v ∈ c.shown.val[l.val]?, IsBits W n v.val fun k => I.e k ((Rig.circuit Γ).out l) := by
  refine ⟨(Good.shown h).1, fun l v hv => ?_⟩
  have := (Good.shown h).2.2 l.val l.2
  obtain ⟨q, rfl⟩ := List.getElem?_eq_some_iff.1 hv
  rw [getElem!_pos c.shown.val l.val q, Fin.ofNat_val_eq_self] at this
  exact this
theorem take_step {α : Type} {l : List α} {p} (hp : l[j]? = some p) : l.take (j + 1) = l.take j ++ [p] := by rw [List.take_add_one, hp]; rfl
theorem set_spec (h : Filled W n I c r j) {p} (hp : (sentIn Γ r)[j]? = some p) (w : Usize) (hw : wireNo Γ p = some w.val) (s : small.Wire)
    (hs : IsWire τ W n s fun k => I.μ k p + up τ.E (I.e k p)) : circuit.Circuit.set c w s ⦃ c' => Filled W n I c' r (j + 1) ⦄ := by
  obtain ⟨hr, h⟩ := h
  have pl := plan_of h hr
  obtain ⟨t1, t2⟩ := pl.2.2.2.2.2.1 p (List.mem_of_getElem? hp) w.val hw
  obtain ⟨len, sp⟩ := sent_split pl
  have lt := (List.getElem?_eq_some_iff.1 hp).1
  have cj : j < (plan Γ.row.active Γ.row.nE r).length := by
    by_contra q
    have := sp j p hp
    rw [if_neg q] at this
    rw [this.2.2] at hw; cases hw
  have := h.count
  unfold circuit.Circuit.set
  step as ⟨_, back, _, hb⟩
  replace len : (sentIn Γ r).length = (plan Γ.row.active Γ.row.nE r).length + (Cc.opened Γ.row.active Γ.row.nE r).length := len
  have e : (if 13 ≤ r ∧ j + 1 = (sentIn Γ r).length then r - 12 else r - 13) = if 13 ≤ r ∧ j = (sentIn Γ r).length then r - 12 else r - 13 := by
    rw [if_neg, if_neg (by omega)]
    rintro ⟨q, q'⟩; rw [Cc.opened, if_pos q, List.length_singleton] at len; omega
  refine ⟨hr, e ▸ h.put w.val s (wire_to hs fun k _ => ?_) _ (by rw [hb, alloc.vec.Vec.set_val_eq]) fun x q => ?_⟩
  · have o : ¬ (Rig.circuit Γ).Open p := fun o => by rw [← wireNo_none, hw] at o; cases o
    rw [t2]
    rw [wv_one]
    show _ = up τ.E (I.e k p) + (Rig.circuit Γ).mask (I.μ k) p
    rw [Engine.Circuit.mask, if_neg o, add_comm]
  · rw [take_step hp, List.map_append, List.mem_append] at q
    rcases q with q | q | q | q
    exacts [.inl (.inl q), .inl (.inr (.inl q)), .inl (.inr (.inr q)), .inr (by simpa [hw] using q)]
theorem push_spec (h : Filled W n I c r j) {p} (hp : (sentIn Γ r)[j]? = some p) (hw : wireNo Γ p = none) (v : alloc.vec.Vec U64)
    (hv : IsBits W n v.val fun k => I.e k p) : alloc.vec.Vec.push c.shown v ⦃ u => Filled W n I { c with shown := u } r (j + 1) ⦄ := by
  obtain ⟨hr, h⟩ := h
  obtain ⟨len, sp⟩ := sent_split (plan_of h hr)
  have t := sp j p hp
  split at t
  · rw [show Cc.number _ _ p = none from hw] at t; cases t
  obtain ⟨t1, t2, rfl⟩ := t
  replace len : (sentIn Γ r).length = (plan Γ.row.active Γ.row.nE r).length + (Cc.opened Γ.row.active Γ.row.nE r).length := len
  rw [Cc.opened, if_pos t1, List.length_singleton] at len
  obtain ⟨s1, s2, s3⟩ := h.shown
  rw [if_neg (by omega)] at s1 s2 s3
  have big := @usize_big
  step as ⟨u, hu⟩
  refine ⟨hr, h.fine, ⟨h.shape.words, h.shape.small, h.shape.room, h.shape.count, h.shape.each⟩, h.row, h.count, fun i hi q => h.wires i hi ?_, ?_⟩
  · rw [take_step hp, List.map_append, List.mem_append] at q
    rcases q with q | q | q | q
    exacts [.inl q, .inr (.inl q), .inr (.inr q), nomatch (List.mem_singleton.1 q).trans hw]
  · rw [if_pos ⟨t1, by omega⟩]
    refine ⟨by simp [hu, s1]; omega, by omega, fun l hl => ?_⟩
    dsimp only
    rw [hu, getElem!_pos _ l (by simp [s1]; omega)]
    by_cases q : l < r - 13
    · rw [List.getElem_append_left (by omega), ← getElem!_pos c.shown.val l (by omega)]; exact s3 l q
    · rw [List.getElem_append_right (by omega)]
      obtain rfl : l = r - 13 := by omega
      simpa using hv
variable {d : params.Derived} (hd : OnRow d Γ.row)
include hd
theorem IsOutput.congr {o p} (h : IsOutput W n I o p) (hx : I'.x = I.x) (hμ : I'.μ = I.μ)
    (he : ∀ k q, (Rig.circuit Γ).round q < (Rig.circuit Γ).round p → I'.e k q = I.e k q) : IsOutput W n I' o p := by
  have R := (Engine.Proof.Wires.coin_reads (T' := Γ.row.active) (far := Γ.row.far) (fine hd).2.1.2.2.2.2.2.1).2.2.2.2 p
  have w (u) (hu : ∀ q, .shown q ∈ u → (Rig.circuit Γ).Uses p q) : I'.wire u = I.wire u :=
    funext fun k => points_congr hx hμ u k fun q hq => he k q (R q (hu q hq))
  refine ⟨?_, wire_to h.2.1 fun k _ => ?_, h.2.2⟩
  · rw [List.map_congr_left (g := fun t => (I.wire t.1, I.wire t.2)) fun t ht =>
      congrArg₂ Prod.mk (w t.1 fun q hq => .inl ⟨t, ht, .inl hq⟩) (w t.2 fun q hq => .inl ⟨t, ht, .inr hq⟩)]
    exact h.1
  · have e1 := congrFun (w ((Rig.circuit Γ).lin p) fun q hq => .inr (.inl hq)) k
    simp only [Engine.Circuit.linear]
    refine congrArg₂ _ e1.symm (congrArg _ (List.map_congr_left fun s hs => ?_))
    rw [he k s.1 (R _ (.inr (.inr ⟨s, hs, .inl rfl⟩)))]
    exact congrArg _ (congrFun (w s.2 fun q hq => .inr (.inr ⟨s, hs, .inr hq⟩)) k).symm
theorem fair_spec : circuit.fair d.row ⦃ x => x.val = 94 + Γ.row.nE ⦄ := by
  have := (fine hd).2.1.2.2.2.2.2.1; have := hd.1.nE
  unfold circuit.fair; step*
theorem outputs_spec (r : Usize) (h : 1 ≤ r.val ∧ r.val ≤ 25) : circuit.outputs d.row r ⦃ x => x.val = (sentIn Γ r.val).length ⦄ :=
  spec_mono (outputs_val d.row (hd.1.active ▸ (fine hd).2.1.2.2.2.1) r h.2) fun _ e => by
    rw [e, hd.1.active, hd.1.nE]; exact (fine hd).2.2.2.1 _ (by omega) h.1
theorem products_spec : circuit.products d.row ⦃ x => x.val = (Rig.circuit Γ).products.length ⦄ :=
  spec_mono (products_val d.row (hd.1.active ▸ (fine hd).2.1.2.2.2.1) (hd.1.nE ▸ (fine hd).2.1.2.2.2.2.2.1)) fun _ e => by
    rw [e, hd.1.active, hd.1.nE]; exact (fine hd).2.2.2.2.1.symm
theorem counts : 64 < (Rig.circuit Γ).products.length ∧ (Rig.circuit Γ).products.length ≤ 2 ^ 10 ∧ (Rig.circuit Γ).order.length ≤ 2 ^ 10 ∧
    (Rig.maskedPlaces Γ).length + 13 = (Rig.circuit Γ).order.length := by
  obtain ⟨-, ⟨-, -, -, a, -, m, -⟩, -, -, h1, h2, h3⟩ := fine hd
  have := below_small a (le_refl 13)
  refine ⟨by rw [h1]; omega, by rw [h1]; omega, h2, ?_⟩
  rw [← h3, Rig.maskedPlaces]
  congr 2
  refine List.filter_congr fun p _ => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← wireNo_none, wireNo, Option.isSome_iff_ne_none]
omit hd in
theorem col_mean {a m f : ℕ} (l : ℕ) (h : l < 13) : meaning a m f (239 + l) = Engine.column (.ofNat _ l) := by
  rw [meaning, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
omit hd in
theorem first_bit {o u} (hu : IsWire τ W n u (wv I (Engine.column 0) + wv I (Engine.eWire Γ.row.far 0))) (ho : o.val = []) :
    IsOutput W n I ⟨o, u, none⟩ (.d (.ofNat _ 0)) := by
  refine ⟨by rw [ho]; exact .nil, wire_to hu fun k _ => ?_, rfl⟩
  rw [← wv_append, ← List.append_nil (_ ++ _)]
  exact (add_zero _).symm
omit hd in
theorem later_bit (l : ℕ) (h0 : 0 < l) (hl : l < 13) {o u a b} (ha : IsWire τ W n a (wv I (Engine.column (.ofNat _ (l - 1)))))
    (hb : IsWire τ W n b (wv I (Engine.eWire Γ.row.far (l - 1)))) (ho : o.val = [(a, b)])
    (hu : IsWire τ W n u fun k => (wv I (Engine.column (.ofNat _ l)) + wv I (Engine.eWire Γ.row.far l)) k +
      (wv I (Engine.column (.ofNat _ (l - 1))) + wv I (Engine.eWire Γ.row.far (l - 1))) k + up τ.E (I.e k (.d (.ofNat _ (l - 1)))) *
      (wv I (Engine.column (.ofNat _ (l - 1))) + wv I (Engine.eWire Γ.row.far (l - 1))) k) : IsOutput W n I ⟨o, u, none⟩ (.d (.ofNat _ l)) := by
  have f : ∀ l < 13, 0 < l → Fin.ofNat 13 l ≠ 0 ∧ Fin.ofNat 13 l - 1 = Fin.ofNat 13 (l - 1) ∧ (Fin.ofNat 13 l).val = l := by decide
  obtain ⟨f1, f2, f3⟩ := f l hl h0
  refine ⟨?_, wire_to hu fun k _ => ?_, rfl⟩
  · have : Engine.Place.prods Γ.row.far (.d (.ofNat _ l) : Engine.Place Γ.row.active Γ.row.nE) =
        [(Engine.column (.ofNat _ (l - 1)), Engine.eWire Γ.row.far (l - 1))] := by rw [Engine.Place.prods, if_neg f1, f2, f3]
    show IsPairs τ W n o.val ((Engine.Place.prods Γ.row.far (.d (.ofNat _ l))).map fun t => (wv I t.1, wv I t.2))
    rw [ho, this]
    exact .cons ⟨ha, hb⟩ .nil
  · have e1 : Engine.Place.lin Γ.row.far (.d (.ofNat _ l) : Engine.Place Γ.row.active Γ.row.nE) = Engine.column (.ofNat _ l) ++ Engine.eWire Γ.row.far l ++
        (Engine.column (.ofNat _ (l - 1)) ++ Engine.eWire Γ.row.far (l - 1)) := by rw [Engine.Place.lin, if_neg f1, f2, f3]
    have e2 : Engine.Place.scaled Γ.row.far (.d (.ofNat _ l) : Engine.Place Γ.row.active Γ.row.nE) =
        [(.d (.ofNat _ (l - 1)), Engine.column (.ofNat _ (l - 1)) ++ Engine.eWire Γ.row.far (l - 1))] := by rw [Engine.Place.scaled, if_neg f1, f2, f3]
    show _ = wv I (Engine.Place.lin Γ.row.far (.d (.ofNat _ l))) k +
      ((Engine.Place.scaled Γ.row.far (.d (.ofNat _ l))).map fun s => up τ.E (I.e k s.1) * wv I s.2 k).sum
    rw [e1, e2]
    simp only [wv_append, Pi.add_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
omit hd in
set_option maxHeartbeats 1600000 in
theorem open_spec (l : Usize) (hl : l.val < 13) (h : Good W n I c (fun i => since Γ.row.active Γ.row.nE Γ.row.far i ≤ l.val + 13 ∨ (l.val = 0 ∧ i = 251)) l.val) :
    circuit.Circuit.open c l ⦃ o c' => IsOutput W n I o (.d (.ofNat _ l.val)) ∧
      Good W n I c' (fun i => since Γ.row.active Γ.row.nE Γ.row.far i ≤ l.val + 13 ∨ made (l.val + 13) i) l.val ⦄ := by
  obtain ⟨sm, -, -, -, n1, n2, tt, -⟩ := h.fine.2.1
  have cnt := h.shape.count; have big := @usize_big
  have tail {c' : circuit.Circuit} {ok} (g : Good W n I c' ok l.val) (k1 : ∀ i, since Γ.row.active Γ.row.nE Γ.row.far i ≤ l.val + 13 → ok i) (k2 : ok (226 + l.val)) :
      (∀ hi, IsWire τ W n (c'.wires.val[239 + l.val]'hi) (wv I (Engine.column (.ofNat _ l.val)))) ∧
      (∀ hi, IsWire τ W n (c'.wires.val[226 + l.val]'hi) (wv I (Engine.eWire Γ.row.far l.val))) ∧ (0 < l.val →
      (∀ hi, IsWire τ W n (c'.wires.val[239 + l.val - 1]'hi) (wv I (Engine.column (.ofNat _ (l.val - 1))))) ∧
      (∀ hi, IsWire τ W n (c'.wires.val[226 + l.val - 1]'hi) (wv I (Engine.eWire Γ.row.far (l.val - 1)))) ∧
      ∃ hi, IsBits W n (c'.shown.val[l.val - 1]'hi).val fun k => I.e k (.d (.ofNat _ (l.val - 1)))) := by
    have col (j) (hj : j ≤ l.val) : since Γ.row.active Γ.row.nE Γ.row.far (239 + j) ≤ l.val + 13 ∨ j = 12 ∧ l.val = 0 := by
      unfold since; rw [if_pos (by omega)]; omega
    refine ⟨fun hi => col_mean _ hl ▸ g.get _ hi (k1 _ ((col _ le_rfl).resolve_right (by omega))), fun hi => (sm _ hl).2.2.1 ▸ g.get _ hi k2,
      fun p => ⟨fun hi => ?_, fun hi => ?_, by rw [g.shown.1]; omega, ?_⟩⟩
    · have := g.get (239 + (l.val - 1)) (by omega) (k1 _ ((col _ (by omega)).resolve_right (by omega)))
      rw [col_mean _ (by omega)] at this
      simpa only [show 239 + l.val - 1 = 239 + (l.val - 1) by omega] using this
    · have q := sm (l.val - 1) (by omega)
      have := g.get (226 + (l.val - 1)) (by omega) (k1 _ (by have := q.2.2.2.1; omega))
      rw [q.2.2.1] at this
      simpa only [show 226 + l.val - 1 = 226 + (l.val - 1) by omega] using this
    · have := g.shown.2.2 (l.val - 1) (by omega)
      rwa [getElem!_pos c'.shown.val _ (by rw [g.shown.1]; omega)] at this
  obtain ⟨r1, r2, r3⟩ := h.row
  have tot := h.count
  unfold circuit.Circuit.open
  simp only [chain_eq, w_eq, e_eq, bind_tc_ok, lift]
  split
  · have l8 : 8 ≤ l.val := by scalar_tac
    obtain ⟨t1, t2⟩ := (sm _ hl).2.2.2.2.2 l8
    have room : 252 + Γ.row.nE + Γ.row.nE < c.wires.val.length := by rw [tot, total, carryAt, maskAt]; omega
    step as ⟨q, eq⟩
    step with zero_wire h.shape as ⟨z, hz⟩
    have lp : circuit.Circuit.open_loop ⟨0#usize, c.row.chain⟩ c.wires l q z ⦃ u => IsWire τ W n u (val τ W c.wires.val (qSum Γ.row.nE l.val Γ.row.nE)) ⦄ := by
      unfold circuit.Circuit.open_loop
      refine index_loop _ (fun k u => IsWire τ W n u (val τ W c.wires.val (qSum Γ.row.nE l.val k))) _ _ _ _ (by simp) hz ?_ ?_
      · intro s it it' u hs e hu
        simp only [circuit.Circuit.open_loop.body, e, bind_tc_ok, lift]
        step as ⟨i, ei⟩
        step with Usize.ShiftRight_spec s i (by cases System.Platform.numBits_eq <;> omega) as ⟨i1, e1, _⟩
        have bit : (i1 &&& 1#usize = 1#usize) ↔ s.val.testBit (l.val - 8) = true := by
          rw [UScalar.eq_equiv, UScalar.val_and, e1, ei, Nat.testBit, Nat.and_comm]; simp
        split
        · rename_i cb
          step as ⟨i3, e3⟩; step with get_wire h.shape i3 (by scalar_tac) as ⟨x, hx⟩
          step with add_spec τ h.shape.room hu hx as ⟨u1, g1⟩
          step as ⟨i4, e4⟩; step as ⟨i5, e5⟩; step with get_wire h.shape i5 (by scalar_tac) as ⟨y, hy⟩
          step with add_spec τ h.shape.room g1 hy as ⟨u2, g2⟩
          refine ⟨_, rfl, ?_⟩
          rw [← val_append, ← val_append] at g2
          simpa [qSum, List.range_succ, List.filter_append, bit.1 cb, e3, e5, e4, eq, r2] using g2
        · rename_i cb
          refine (spec_ok _).2 ⟨_, rfl, ?_⟩
          have : s.val.testBit (l.val - 8) = false := by simpa [bit] using cb
          simpa [qSum, List.range_succ, List.filter_append, this] using hu
      · intro it it' u e hu
        simp only [circuit.Circuit.open_loop.body, e, bind_tc_ok]; exact ⟨_, rfl, r2 ▸ hu⟩
    step with lp as ⟨u1, g1⟩
    step as ⟨i1, e1⟩
    step with Usize.ShiftRight_spec c.far i1 (by cases System.Platform.numBits_eq <;> omega) as ⟨i2, e2, _⟩
    have bit : (i2 &&& 1#usize = 1#usize) ↔ (Γ.row.far / 256).testBit (l.val - 8) = true := by
      rw [UScalar.eq_equiv, UScalar.val_and, e2, e1, r3, Nat.testBit, Nat.and_comm]; simp
    refine spec_bind (Pₘ := fun u => IsWire τ W n u (val τ W c.wires.val (Cc.top Γ.row.nE Γ.row.far l.val))) (by
      split
      · rename_i cb
        step as ⟨i4, e4⟩; step with get_wire h.shape i4 (by scalar_tac) as ⟨x, hx⟩
        refine spec_mono (add_spec τ h.shape.room g1 hx) fun y hy => ?_
        rw [Cc.top, if_pos (bit.1 cb), val_append, ← r2, ← eq, ← e4, r2]; exact hy
      · rename_i cb
        rw [Cc.top, if_neg (fun x => cb (bit.2 x)), List.append_nil]; exact (spec_ok _).2 g1) fun u2 g2 => ?_
    step as ⟨i5, e5⟩
    step as ⟨_, back, _, hb⟩
    have g : Good W n I { c with wires := back u2 } (fun i => since Γ.row.active Γ.row.nE Γ.row.far i ≤ l.val + 13 ∨ made (l.val + 13) i) l.val :=
      h.put (226 + l.val) u2 (t1 ▸ wire_to g2 (h.val _ fun i hi => ⟨(t2 i hi).1, .inl (t2 i hi).2⟩)) _ (by rw [hb, alloc.vec.Vec.set_val_eq, e5])
        fun x q => by unfold made at q; omega
    clear hb lp hz g1 g2 bit
    generalize back u2 = yy at g ⊢
    obtain ⟨a1, a2, a3⟩ := tail g (fun _ q => .inl q) (.inr (.inr (by omega)))
    obtain ⟨a3, a4, a5, a6⟩ := a3 (by omega)
    have cn : 252 ≤ yy.val.length := g.shape.count
    dsimp only at a1 a2 a3 a4 a5 a6
    step as ⟨i7, e7⟩; step as ⟨x, ex⟩; step as ⟨i9, e9⟩; step as ⟨y, ey⟩
    step with plus_spec τ h.shape.room (a := x) (b := y) (by simpa only [ex, e7] using a1 _) (by simpa only [ey, e9] using a2 _) as ⟨li, hli⟩
    rw [if_pos (by scalar_tac)]
    step as ⟨j1, f1⟩; step as ⟨j2, f2⟩; step as ⟨w2, ew⟩; step as ⟨j4, f4⟩; step as ⟨j5, f5⟩; step as ⟨e', ee⟩
    have b1 : IsWire τ W n w2 (wv I (Engine.column (.ofNat _ (l.val - 1)))) := by simpa only [ew, f2, f1] using a3 _
    have b2 : IsWire τ W n e' (wv I (Engine.eWire Γ.row.far (l.val - 1))) := by simpa only [ee, f5, f4] using a4 _
    step with plus_spec τ h.shape.room b1 b2 as ⟨w3, h3⟩
    step as ⟨j6, f6⟩; step as ⟨v, ev⟩
    step with add_unless_spec τ h.shape.room hli h3 v.deref (by simpa only [deref_val, ev, f6] using a6) as ⟨l1, hl1⟩
    step with copy_spec as ⟨w4, c4⟩; step with copy_spec as ⟨w5, c5⟩
    step as ⟨ps, hps⟩
    exact ⟨later_bit _ (by omega) hl b1 b2 (by rw [hps, c4, c5]; rfl) hl1, g⟩
  · have l8 : l.val < 8 := by scalar_tac
    have g : Good W n I c (fun i => since Γ.row.active Γ.row.nE Γ.row.far i ≤ l.val + 13 ∨ made (l.val + 13) i) l.val :=
      h.mono fun i _ q => by unfold made at q; omega
    obtain ⟨a1, a2, a3⟩ := tail h (fun _ q => .inl q) (.inl (by have := (sm _ hl).2.2.2.2.1 l8; omega))
    step as ⟨i7, e7⟩; step as ⟨x, ex⟩; step as ⟨i9, e9⟩; step as ⟨y, ey⟩
    step with plus_spec τ h.shape.room (a := x) (b := y) (by simpa only [ex, e7] using a1 _) (by simpa only [ey, e9] using a2 _) as ⟨li, hli⟩
    split
    · obtain ⟨a3, a4, a5, a6⟩ := a3 (by scalar_tac)
      step as ⟨j1, f1⟩; step as ⟨j2, f2⟩; step as ⟨w2, ew⟩; step as ⟨j4, f4⟩; step as ⟨j5, f5⟩; step as ⟨e', ee⟩
      have b1 : IsWire τ W n w2 (wv I (Engine.column (.ofNat _ (l.val - 1)))) := by simpa only [ew, f2, f1] using a3 _
      have b2 : IsWire τ W n e' (wv I (Engine.eWire Γ.row.far (l.val - 1))) := by simpa only [ee, f5, f4] using a4 _
      step with plus_spec τ h.shape.room b1 b2 as ⟨w3, h3⟩
      step as ⟨j6, f6⟩; step as ⟨v, ev⟩
      step with add_unless_spec τ h.shape.room hli h3 v.deref (by simpa only [deref_val, ev, f6] using a6) as ⟨l1, hl1⟩
      step with copy_spec as ⟨w4, c4⟩; step with copy_spec as ⟨w5, c5⟩
      step as ⟨ps, hps⟩
      exact ⟨later_bit _ (by scalar_tac) hl b1 b2 (by rw [hps, c4, c5]; rfl) hl1, g⟩
    · have z : l.val = 0 := by scalar_tac
      refine (spec_ok _).2 ⟨?_, g⟩
      rw [z] at hli ⊢
      exact first_bit hli rfl
omit hd in
theorem outs_of {α β γ δ : Type} {R : α → β → Prop} {Q : α → γ → Prop} {F : γ → δ} {G : β → δ} {a b c} (h : List.Forall₂ R a b) (e : c.map F = b.map G)
    (q : ∀ o x p, x ∈ b → R o x → F p = G x → Q o p) : List.Forall₂ Q a c := by
  induction h generalizing c with
  | nil => rw [List.map_eq_nil_iff.1 e]; exact .nil
  | cons r _ ih =>
    obtain _ | ⟨p, c⟩ := c
    · cases e
    · simp only [List.map_cons, List.cons.injEq] at e
      exact .cons (q _ _ _ (by simp) r e.1) (ih e.2 fun o x p hx => q o x p (by simp [hx]))
omit hd in
theorem masked_outs (hr : 1 ≤ r ∧ r ≤ 25) (h : Ready W n I c r) {v} (hv : List.Forall₂ (IsOut τ W n c.wires.val) v (plan Γ.row.active Γ.row.nE r)) :
    List.Forall₂ (IsOutput W n I) v ((sentIn Γ r).take (plan Γ.row.active Γ.row.nE r).length) := by
  have pl := plan_of h hr
  have e := congrArg (List.take (plan Γ.row.active Γ.row.nE r).length) pl.1
  rw [List.take_left' (by simp), ← List.map_take] at e
  refine outs_of hv e ?_
  rintro o x p hx ⟨o1, o2, o3⟩ ep
  obtain ⟨s1, s2⟩ := pl.2.2.2.2.1 x hx
  simp only [Prod.mk.injEq] at ep
  obtain ⟨p1, p2, p3⟩ := ep
  refine ⟨?_, wire_to o2 fun k hk => ?_, o3.trans p3.symm⟩
  · show IsPairs τ W n o.products.val ((Engine.Place.prods Γ.row.far p).map fun t => (wv I t.1, wv I t.2))
    rw [p1, List.map_map]
    refine List.forall₂_map_right_iff.2 (outs_of (G := id) (F := id) (List.forall₂_map_right_iff.1 o1) rfl ?_)
    · rintro a t t' ht ⟨q1, q2⟩ (et : t' = t)
      rw [et]
      have rd (i) (hi : i ∈ t.1 ++ t.2) := s2 i (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, hi⟩))
      exact ⟨wire_to q1 (h.val _ fun i hi => rd i (List.mem_append_left _ hi)), wire_to q2 (h.val _ fun i hi => rd i (List.mem_append_right _ hi))⟩
  · rw [h.val _ (fun i hi => s2 i (List.mem_append_right _ hi)) k hk, ← p2]
    have : (Rig.circuit Γ).scaled p = [] := by
      cases p with
      | d l => rw [← p3] at s1; cases s1
      | _ => rfl
    simp only [Engine.Circuit.linear, this, List.map_nil, List.sum_nil, add_zero]; rfl
theorem new_spec (far w : Usize) (hf : far.val = Γ.row.far / 256) (hw : w.val = W) (hW : W ≤ 2 ^ 10) (hn : n ≤ 64 * W) (fair masks : alloc.vec.Vec small.Wire)
    (h1 : fair.length = 94 + Γ.row.nE ∧ ∀ i, ∀ u ∈ fair.val[fairAt i]?, IsWire τ W n u fun k => I.x k (.inl i))
    (h2 : masks.length = 13 * Γ.row.active ∧ ∀ (a : Fin Γ.row.active) (l : Fin 13), ∀ u ∈ masks.val[13 * a.val + l.val]?,
      IsWire τ W n u fun k => I.x k (.inr (a, l))) : circuit.Circuit.new d.row far w fair masks ⦃ c => Ready W n I c 1 ⦄ := by
  have F := fine hd
  obtain ⟨-, -, -, a2, n1, n2, -⟩ := F.2.1
  have l1 : fair.val.length = 94 + Γ.row.nE := h1.1
  have l2 : masks.val.length = 13 * Γ.row.active := h2.1
  have onto (j) (hj : j < 94 + Γ.row.nE) : ∃ i : (Rig.circuit Γ).Fair, fairAt i = j := by
    by_cases q : j < 94
    · have : ∀ j < 94, ∃ x : Fin 2 × (Fin 4 ⊕ Fin 43), fairAt' 0 (.inl x) = j := by decide +kernel
      obtain ⟨⟨t, b | s⟩, e⟩ := this j q
      exacts [⟨.inl (t, .inl b), e⟩, ⟨.inl (t, .inr s), e⟩]
    · exact ⟨.inr ⟨j - 94, by omega⟩, by show 94 + (j - 94) = j; omega⟩
  have f8 : ∀ u ∈ fair.val, u.val.length = 8 * W := fun u hu => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨i, rfl⟩ := onto j (l1 ▸ hj)
    exact (h1.2 i _ (List.getElem?_eq_getElem hj)).1
  have mk (j) (hj : j < masks.val.length) : IsWire τ W n masks.val[j] fun k => I.x k (.inr (⟨j / 13, by omega⟩, .ofNat _ j)) :=
    h2.2 _ _ _ (by rw [Option.mem_def, ← List.getElem?_eq_getElem hj]; congr 1; simp; omega)
  refine spec_mono (new_wires (τ := τ) (m := n) f8 h1.1 d.row (hd.1.active ▸ a2) ⟨hd.1.nE, n1, n2⟩ far w hw hW hn masks (hd.1.active ▸ h2.1)) ?_
  rintro c ⟨c1, c2, c3, c4, ws, l, c5, ⟨u1, u2⟩, c6, c7⟩
  rw [hd.1.active] at c6
  have len : c.wires.val.length = total Γ.row.active Γ.row.nE := by rw [c5, total, carryAt]; simp [u1, l2, c6, add_assoc]
  refine ⟨F, ⟨c3 ▸ hw, hW, hn, by show 252 ≤ c.wires.val.length; rw [len, total, carryAt, maskAt]; omega, fun u hu => ?_⟩,
    ⟨c1 ▸ hd.1.active, c1 ▸ hd.1.nE, c2 ▸ hf⟩, len, fun i hi q k hk => ?_, by simp [c4]⟩
  · rw [c5, List.mem_append, List.mem_append] at hu
    rcases hu with (hu | hu) | hu
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu; exact (u2 j hj).1
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu; exact (mk j hj).1
    · exact (c7 u hu).1
  · rw [getElem!_pos c.wires.val i (len ▸ hi)]
    simp only [c5]
    have st := F.2.2.1 i hi q
    by_cases q1 : i < maskAt Γ.row.nE
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega), ((u2 i (by omega)).2 (.inr trivial)).2 k hk, init]
      have st := st (.inl q1)
      split at st
      · rename_i e1 e2; rw [e1, e2]; rfl
      · rename_i e1 e2; rw [e1, e2, wv_one]; rfl
      · rename_i j x e1 e2
        have ej : fairAt (Γ := Γ) x = j := by rw [← st]; rcases x with ⟨t, b | s⟩ | s <;> rfl
        have hj : j < fair.val.length := by
          rw [l1, ← ej]; rcases x with ⟨t, b | s⟩ | s <;> simp only [fairAt] <;> omega
        have := (h1.2 x _ (by rw [ej]; exact List.getElem?_eq_getElem hj)).2 k hk
        rw [e1, e2, wv_one]
        simp only [Cc.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [getElem!_pos fair.val j hj]; exact this
      · exact st.elim
    · by_cases q2 : i < carryAt Γ.row.active Γ.row.nE
      · rw [carryAt] at q2
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega), (mk _ _).2 k hk, meaning]
        rw [maskAt] at q1 q2
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by rw [maskAt]; omega), dif_pos (by rw [maskAt]; omega)]
        simp only [u1, wv_one]; rfl
      · have st := st (.inr (by omega))
        rw [carryAt] at q2
        rw [List.getElem_append_right (by simp; omega), (c7 _ (List.getElem_mem _)).2 k hk]
        have f0 : first Γ.row.nE i = none := by
          rw [maskAt] at q1; rw [first, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        split at st
        · rename_i e1 e2; rw [e2]; rfl
        · rename_i e1 e2; rw [f0] at e1; cases e1
        · rename_i e1 e2; rw [f0] at e1; cases e1
        · exact st.elim
theorem round_spec (q : Usize) (hq : 1 ≤ q.val ∧ q.val ≤ 25) (h : Ready W n I c q.val) :
    circuit.Circuit.round c q ⦃ o c' => List.Forall₂ (IsOutput W n I) o.val (sentIn Γ q.val) ∧ Filled W n I c' q.val 0 ⦄ := by
  have pl := plan_of h hq
  obtain ⟨sm, -, a1, a2, n1, n2, -⟩ := h.fine.2.1
  obtain ⟨r1, r2, r3⟩ := h.row
  have tot := h.count; have big := @usize_big
  have room : 252 + Γ.row.nE + Γ.row.nE < c.wires.val.length := by rw [tot, total, carryAt, maskAt]; omega
  have small := pl.2.2.1
  simp only [plan, List.length_append] at small
  have z : (if 13 ≤ q.val ∧ 0 = (sentIn Γ q.val).length then q.val - 12 else q.val - 13) = q.val - 13 :=
    if_neg fun e => pl.2.2.2.1.ne e.2
  unfold circuit.Circuit.round
  simp only [chain_eq, score_bits, bind_tc_ok]
  step with table_spec (τ := τ) h.shape 0#usize q (by simp) hq (alloc.vec.Vec.new _) [] .nil (by simp) as ⟨o1, g1⟩
  step with table_spec (τ := τ) h.shape 1#usize q (by simp) hq o1 _ g1 (by simp; omega) as ⟨o2, g2⟩
  have ll := g2.length_eq
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec circuit.Output => List.Forall₂ (IsOut τ W n c.wires.val) v.val (table 0 q.val ++ table 1 q.val ++
      if q.val < Γ.row.nE then [one (252 + Γ.row.nE + q.val) (252 + q.val) (252 + Γ.row.nE + q.val + 1)] else [])) (by
    split
    · have lt : q.val < c.row.chain.val := by scalar_tac
      step as ⟨i0, e0⟩; step as ⟨i1, e1⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩; step as ⟨i5, e5⟩
      step with product_spec (τ := τ) h.shape i1 i3 i5 (by show _ < c.wires.val.length; omega) (by show _ < c.wires.val.length; omega) as ⟨o, ho⟩
      have : o2.val.length ≤ 90 := by simp at ll; omega
      step as ⟨v, hv⟩
      rw [hv, if_pos (by scalar_tac)]
      exact forall₂_snoc g2 (by rwa [e1, e3, e5, e4, e0, r2] at ho)
    · rw [if_neg (by scalar_tac), List.append_nil]; exact (spec_ok _).2 g2) fun o3 g3 => ?_
  refine spec_bind (Pₘ := fun x : circuit.Circuit × alloc.vec.Vec circuit.Output => List.Forall₂ (IsOut τ W n c.wires.val) x.2.val (plan Γ.row.active Γ.row.nE q.val) ∧
      Good W n I x.1 (fun i => since Γ.row.active Γ.row.nE Γ.row.far i ≤ q.val ∨ (q.val ≤ 13 ∧ i + 1 = 239 + q.val)) (q.val - 13)) (by
    split
    · step as ⟨l, el⟩
      have l13 : l.val < 13 := by scalar_tac
      obtain ⟨s1, s2, -⟩ := sm _ l13
      refine spec_mono (column_spec h.shape ⟨r1, a1, a2⟩ ⟨r2, n2⟩ l l13 (fun i hi => (s2 i hi).1.trans_eq tot.symm) o3 _ g3 (by simp only [List.length_append]; omega)) ?_
      rintro ⟨c', v⟩ ⟨k1, u, y, rfl, k2, k3⟩
      refine ⟨by rw [plan, if_pos (show q.val ≤ 13 by omega), ← el]; exact k1,
        Good.put h _ u (s1 ▸ wire_to k3 (h.val _ fun i hi => ⟨(s2 i hi).1, by have := (s2 i hi).2; omega⟩)) y k2 fun x k => by omega⟩
    · refine (spec_ok _).2 ⟨by rw [plan, if_neg (show ¬ q.val ≤ 13 by scalar_tac), List.append_nil]; exact g3, h.mono fun i _ k => ?_⟩
      have : ¬ q.val ≤ 13 := by scalar_tac
      exact k.resolve_right fun e => this e.1) ?_
  rintro ⟨c1, o4⟩ ⟨g4, k4⟩
  have mo := masked_outs hq h g4
  have sp : sentIn Γ q.val = List.append ((sentIn Γ q.val).take (plan Γ.row.active Γ.row.nE q.val).length) (Cc.opened Γ.row.active Γ.row.nE q.val) := by
    rw [← pl.2.1]; exact (List.take_append_drop _ _).symm
  have fo : circuit.FIRST_OPEN.val = 13 := by simp [circuit.FIRST_OPEN]
  dsimp only at g4 k4 mo ⊢
  split
  · rename_i ge
    have ge : 13 ≤ q.val := fo ▸ (show circuit.FIRST_OPEN.val ≤ q.val from ge)
    step with Usize.sub_spec (x := q) (y := circuit.FIRST_OPEN) (by omega) as ⟨l, el, _⟩
    have e13 : q.val = l.val + 13 := by omega
    step with open_spec l (by omega) (c := c1) (I := I) (by
      rw [show l.val = q.val - 13 by omega]; exact k4.mono fun i _ k => by omega) as ⟨o, c2, b1, b2⟩
    have := g4.length_eq; have := pl.2.2.1
    step as ⟨v, hv⟩
    refine ⟨by rw [sp, hv, Cc.opened, if_pos (by omega), show q.val - 13 = l.val by omega]; exact forall₂_snoc mo b1, hq, ?_⟩
    rw [z, show q.val - 13 = l.val by omega]
    exact b2.mono fun i _ k => by rw [← e13]; simpa using k
  · rename_i ge
    have lt : q.val < 13 := fo ▸ Nat.lt_of_not_le (show ¬ circuit.FIRST_OPEN.val ≤ q.val from ge)
    refine (spec_ok _).2 ⟨by rw [sp, Cc.opened, if_neg (by omega)]; exact List.rel_append mo .nil |> fun x => (List.append_nil o4.val) ▸ x, hq, ?_⟩
    rw [z]
    exact k4.mono fun i _ k => by
      simp only [List.take_zero, List.map_nil, List.not_mem_nil, or_false, made] at k; omega

end Refine.Pingo.Eng
