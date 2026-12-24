import RobustTables.Proof.Ends.Hosts

/-! # Beside the last board the caller reads only what the base game shows -/
noncomputable section
namespace RobustTables.Ends
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinTables.Wire.Ends (State post Keeps)
open MoulinTables.Wire.Ends.Real (low)
open MoulinTables.Wire.Ends.Relay (Tied Twin twin_secrets bind_rel)
open MoulinCores.Wire.Relay (both byG spent_zero)
open Firm Boards
namespace Relay
variable {p : Profile} {X : Firm p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key)

abbrev Left (X : Firm p) := (Spare × Seen p × State X.R) × Board X.R × Cells X
abbrev Right (X : Firm p) := (Spare × X.Core × Notes X.R) × Tab (Table.Val (R := X.R)) × (Spare × Told) × Book p × Vault p
/-- The caller and the translator keep one desk, one record of lists and one record of revealed items. -/
def Rel (a : Left X) (b : Right X) : Prop :=
  b.1.1 = a.1.1 ∧ b.2.2.1.1 = a.1.1 ∧ b.1.2.1 = ⟨a.1.2.2.desk, a.1.2.1⟩ ∧ b.2.1 = a.2.2.1 ∧ b.2.2.2.2 = a.1.2.2.vault ∧
    Tied g C C' key a.1.2.2 a.2.1 b.1.2.2 b.2.2.2.1 ∧ Side key g a.1.1 a.1.2.1 a.1.2.2 ∧ Said key b.2.2.1.2 b.2.2.2.1 b.2.2.2.2
theorem law_base (x : Bytes ⊕ Base p) (T u) : lawWith (both (Table.law (R := X.R)) (baseHost C C' Q key g)) (base x) (T, u) =
    (baseHost C C' Q key g x u).map fun r => (r.1, T, r.2) := by
  simp only [base, lift, via_call, lawWith_call, both]

variable {g C C' Q key} {U : Spare} {S : Seen p} {s : State X.R} {Bd : Board X.R} {M : Notes X.R} {B : Book p} {said : Told}
/-- What the base game has released at a position that passed is the response there. -/
theorem said_at (t : Tied g C C' key s Bd M B) (h : Side key g U S s) (d : Said key said B s.vault) {j n o} {i : ℕ} (ho : S j n = some o)
    (hi : i < o.sent) (hj : j ∈ o.view.list.signers \ C) (ps : (o.view.list, i) ∈ M.passed) : said n = some (answerAt key s.vault o i) := by
  obtain ⟨oi, oc, mx, pk, os, -⟩ := h.seen j n o ho
  obtain ⟨r, hr, rl⟩ := t.known.passed _ _ ps
  obtain ⟨w, b⟩ := t.known.recs _ r hr
  obtain ⟨x, y, hx, hy, -, e⟩ := d _ r i hr ((b.passed i).1 (rl ▸ ps))
  obtain ⟨ρ, e₀, -⟩ := t.book
  have wl : w.list = o.view.list := b.top.2.1.trans rl
  have wj : w ∈ s.desk.book.called j := by rw [e₀]; exact b.top.1 j (wl ▸ hj)
  have ne : w.steps ≠ [] := fun z => by
    have := (List.getElem?_eq_some_iff.1 hy).1
    rw [b.total, View.total, z] at this; cases this
  have ts : w.toss = o.view.toss := ((t.inv.1.chain j w o.view wj oc (by rw [wl])).2 (mx w wj (by rw [wl, oi]))).2 ne
  obtain ⟨u, a, c⟩ := (b.masks i x y hx hy).2.2 x hx
  have lt : i < o.chals.length := by rw [pk.1]; exact (os ▸ hi).trans_le (Wire.Ends.Relay.done_total _)
  obtain ⟨u', a', c'⟩ := pk.2 i lt
  rw [rl] at hx a c
  have px := Wire.Ends.Relay.position_at hx
  rw [ts] at a
  rw [px, ← Option.some.inj (a.symm.trans a'), c] at c'
  rw [← oi, e, answerAt, px, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.some.inj c']; rfl
theorem reveal_eq (U : Spare) (made y v) :
    (if (U.reveal made y v).1.isSome then { U with shown := insert y U.shown } else U) = (U.reveal made y v).2 := by
  unfold Spare.reveal; split_ifs <;> simp_all

variable (ps : PartSide) (pk : PartPeek) (pb : PartBase) (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (K : Keeps (R := X.R) C C' Q g key)
  (t : Tied g C C' key s Bd M B) (h : Side key g U S s) (d : Said key said B s.vault) (T : Tab (Table.Val (R := X.R)))
/-- A move on both sides. -/
abbrev Moves (x : X.Low) (U : Spare) (S : Seen p) (s : State X.R) (Bd : Board X.R) (M : Notes X.R) (B : Book p) (said : Told)
    (T : Tab (Table.Val (R := X.R))) : Prop :=
  Coupled (fun a b => a.1.1 = b.1.1 ∧ Rel g C C' key (a.1.2, a.2) (b.1.2, b.2)) 1 0
    (lawWith (belowOf g (truthful C' (lockBoard C C'))) (outerLow (exact C') C C' Q key x (U, S, s)) (Bd, T, ()))
    (lawWith (both Table.law (baseHost C C' Q key g)) (lowerMove C C' Q x (U, ⟨s.desk, S⟩, M)) (T, (U, said), B, s.vault))
include t h d

include ps pb ok hC hf K in
theorem move_wire (x) : Moves (g := g) (C := C) (C' := C') (Q := Q) (key := key) (.wire x) U S s Bd M B said T := by
  rw [Moves, lowerMove_wire, outerLow]
  by_cases hx : Lets U s.desk x
  swap
  · simp only [if_neg hx, lawWith_pure]; exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, t, h, d⟩
  simp only [if_pos hx, lawWith_map, truthful, below_raise, ← relay_below]
  have one : Wire.Ends.Relay.Moves (g := g) (C := C) (C' := C') (Q := Q) (key := key) x s Bd M B T := by
    cases x with
    | hash z => exact Wire.Ends.Relay.move_hash t T z
    | commit j a => exact Wire.Ends.Relay.move_commit ok hC hf K t T j a
    | «show» j n i k => exact Wire.Ends.Relay.move_show ok hC hf K t T j n i k
    | call x named => exact Wire.Ends.Relay.move_call ok hC hf K t T x named
  have side := ps p X (exact C') C C' Q key g _ (Wire.Ends.Relay.below g C C') (Wire.Ends.Relay.below_post g C C') x U S s (Bd, T, ()) t.inv.1 h hx
  rw [outerBy_exact] at side ⊢
  refine Coupled.map (((and_left one side).trans (pb p X C C' Q key g x s.desk M U said T B s.vault ok hC hf hx h.used h.apart t.keyed t.sound d)).mono
    ?_ (by simp) (by simp))
  rintro ⟨⟨r, s'⟩, Bd', T', ⟨⟩⟩ ⟨_, _, ⟨_, said'⟩, _⟩ ⟨⟨⟨_, W', M'⟩, _, B', V'⟩, ⟨⟨e₁, e₂, e₃, e₄, t'⟩, h'⟩, f₁, f₂, f₃, f₄, d'⟩
  dsimp only at e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ t' h' d'
  subst e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, t', h' t'.inv.1, d'⟩

theorem move_probe (v i j k) : Moves (g := g) (C := C) (C' := C') (Q := Q) (key := key) (.probe v i j k) U S s Bd M B said T := by
  simp only [Moves, outerLow, lowerMove, lawWith_map, truthful, probed_eq]
  erw [below_probe]
  rw [PMF.map_comp]
  have tw : Twin (R := X.R) (A := fun _ : Bytes => Out) (A' := Two (fun _ : Bytes => Out) (Base.Reply (p := p))) Eq
      (Probe.truth C' ⟨v, i, j, k⟩) (Probe.truth C' ⟨v, i, j, k⟩) := (twin_secrets _).map fun _ _ e => e ▸ rfl
  refine Coupled.map ((tw.coupled (byG g) (baseHost C C' Q key g) T () ((U, said), B, s.vault)).mono ?_ le_rfl le_rfl)
  rintro ⟨w, T₁, ⟨⟩⟩ ⟨_, _, _⟩ ⟨rfl, rfl, -, rfl⟩
  exact ⟨and_true _, rfl, rfl, rfl, rfl, rfl, t, h, d⟩

include pk in
theorem move_peek (j n i k) : Moves (g := g) (C := C) (C' := C') (Q := Q) (key := key) (.peek j n i k) U S s Bd M B said T := by
  have same (T : Tab (Table.Val (R := X.R))) : Rel g C C' key ((U, S, s), Bd, T, ()) ((U, ⟨s.desk, S⟩, M), T, (U, said), B, s.vault) :=
    ⟨rfl, rfl, rfl, rfl, rfl, t, h, d⟩
  simp only [Moves, outerLow, lowerMove, peeked, lawWith_map]
  refine Coupled.map ?_
  cases ho : S j n with
  | none => exact .pure ⟨rfl, same T⟩
  | some o =>
    simp only [Option.elim]
    by_cases c : j ∉ C' ∧ i.val < o.sent
    swap
    · simp only [if_neg c]; exact .pure ⟨rfl, same T⟩
    obtain ⟨v, hv, vl, hj, al, J, hJ, jk⟩ := pk p X C key g U S s Bd j n o i t.inv h ho c.2
    have sh : lawWith (belowOf g (truthful C' (lockBoard C C'))) (post' (.inr (.inl (.show j v i k)))) (Bd, T, ()) =
        (lawWith (both Table.law (byG g)) (look (.kitKeys (position o.view i).kit)) (T, ())).map fun r =>
          (k = (s.desk.at' (some (.kit (position o.view i).kit))).accept C' r.1 j ∧ (j ∈ C' ∨ (v.list, i.val) ∈ Bd.passed), Bd, r.2) := by
      rw [← jk, ← Wire.Ends.position_list vl, truthful, below_post]
      simp only [lockBoard, board, if_pos (al k), hJ, Option.elim, lawWith_map, PMF.map_comp]
      rfl
    simp only [if_pos c, hv, lawWith_map, lawWith_seq]
    erw [sh]
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    refine bind_rel ((Twin.look (R := X.R) (.kitKeys (position o.view i).kit)).coupled (byG g) (baseHost C C' Q key g) T () ((U, said), B, s.vault)) ?_
    rintro ⟨w, T₁, ⟨⟩⟩ ⟨_, _, _⟩ ⟨rfl, rfl, -, rfl⟩
    have gate : (j ∈ C' ∨ (v.list, i.val) ∈ Bd.passed) ↔ (o.view.list, i.val) ∈ M.passed := by rw [or_iff_right c.1, vl, t.alike.passed]
    simp only [comp_apply, gate]
    by_cases a : k = (s.desk.at' (some (.kit (position o.view i).kit))).accept C' w j
    swap
    · rw [if_neg a, if_neg fun e => a e.1]; exact .pure ⟨rfl, same _⟩
    by_cases b : (o.view.list, i.val) ∈ M.passed
    · rw [if_pos a, if_pos b, if_pos ⟨a, b⟩]
      erw [law_base]
      simp only [baseHost, baseMove, fixed_pure, PMF.pure_map]
      exact .pure ⟨(said_at t h d ho c.2 (vl ▸ hj) b).symm, same _⟩
    · rw [if_pos a, if_neg b, if_neg fun e => b e.2]; exact .pure ⟨rfl, same _⟩

theorem move_reveal (y) : Moves (g := g) (C := C) (C' := C') (Q := Q) (key := key) (.reveal y) U S s Bd M B said T := by
  obtain ⟨ρ, e, -⟩ := t.book
  have m : s.desk.book.made = B.made := by rw [e]; rfl
  simp only [Moves, outerLow, lowerMove, lawWith_map, lawWith_pure, m]
  erw [law_base]
  simp only [baseHost, baseMove, fixed_pure, PMF.pure_map]
  exact .pure ⟨rfl, reveal_eq .., rfl, rfl, rfl, rfl, t, h.reveal .., d⟩

omit t h d
include ps pk pb ok hC hf K in
/-- Each move keeps the relation. -/
theorem step (z : Bytes ⊕ X.Low) (a : Left X) (b : Right X) (r : Rel g C C' key a b) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel g C C' key r.2 r'.2) 1 0
      (aboveOf g (exact C') C C' Q key (truthful C' (lockBoard C C')) z a) (lowerBy g C C' Q key z b) := by
  obtain ⟨⟨U, S, s⟩, Bd, T, ⟨⟩⟩ := a
  obtain ⟨⟨_, _, M⟩, _, ⟨_, said⟩, B, _⟩ := b
  obtain ⟨e₁, e₂, e₃, e₄, e₅, t, h, d⟩ := r
  dsimp only at e₁ e₂ e₃ e₄ e₅ t h d
  subst e₁ e₂ e₃ e₄ e₅
  rcases z with z | x
  · simp only [aboveOf, lowerBy, under, outerHost, lowerHost, lawWith_map]
    erw [below_hash, law_base]
    simp only [baseHost, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, t, h, d⟩
  · refine Coupled.map ?_
    cases x with
    | wire x => exact move_wire ps pb ok hC hf K t h d _ x
    | probe v i j k => exact move_probe t h d _ v i j k
    | core => exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, t, h, d⟩
    | peek j n i k => exact move_peek pk t h d _ j n i k
    | reveal y => exact move_reveal t h d _ y
end Relay

theorem partRelay (s : PartSide) (k : PartPeek) (b : PartBase) : PartRelay := fun p X C C' Q key g A ok hC hf => by
  have K := Wire.Ends.partKeeps p X.R C C' Q g key
  rw [run_outer, base_game g C C' Q key A fun y B => forged key B y]
  have c := Coupled.run (Inv := fun _ => Relay.Rel g C C' key) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
    (fun x u w n _ r => (Relay.step s k b ok hC hf.le K x u w r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A) (n := 0) (spent_zero A)
    (s := (({}, fun _ _ => none, {}), {}, fun _ => none, ())) (t := (({}, {}, {}), fun _ => none, ({}, fun _ => none), {}, {}))
    ⟨rfl, rfl, rfl, rfl, rfl, ⟨K.first, ⟨_, rfl, fun _ => Iff.rfl⟩, .first ok hC hf.le, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨nofun, nofun⟩, nofun⟩,
      Side.first g key, nofun⟩
  have := c (fun r => under' g (forged key r.2.1.2.2.desk.book r.1)) (fun r => under' g (forged key r.2.2.2.2.1 r.1)) (fun _ => PMF.coe_le_one _ _)
    fun r r' ⟨e, _, i⟩ => by
      obtain ⟨ρ, e₀, -⟩ := i.2.2.2.2.2.1.book
      rw [e₀, e]; exact le_rfl
  rwa [pow_zero, one_mul, mul_zero, add_zero] at this

end RobustTables.Ends
