import Refine.SeedEngineFirm.Proof.SearchEnds.Forms
import Refine.SeedEngineFirm.Proof.SearchEnds.Levels
/-! # Step 3 at one row -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A n : ℕ} {log : ℕ → ℕ → Bytes} {W : Walk R}
variable {U i k : ℕ} {y : List Bytes} {c : List (List R)}

/-- Times the shift, the parts of a row lie on the curves g with the values γ. -/
structure Traced (E : Tame C v.P) (L : Line) (i : ℕ) (c : List (List R)) (g : ℕ → ℕ → R) (γ : ℕ → R) : Prop where
  on : ∀ s, On C v.P s (degreeAt v.P L i) (g s) (γ s)
  under : ∀ s, ∀ j ∈ members (preparers v.P), C.shift L.ring * partOf v.P L i (c.getD (rank v.P j) []) s = C.shift L.ring * g s j
  number : ∀ hr : C.narrow L.ring, ∀ s, γ s ∈ numbers E hr ∧ ∀ j ∈ members (preparers v.P), partOf v.P L i (c.getD (rank v.P j) []) s ∈ E.J
  idle : ∀ s, ¬ PartIn v.P L s → γ s = 0
theorem degree_le (P : Plan) (L : Line) (i : ℕ) : degreeAt P L i ≤ 2 * P.terms.f.val := by unfold degreeAt; split <;> omega
theorem multiplies {P : Plan} {L : Line} (h : pairs P L i ≠ []) : L.dot.isSome ∨ L.form.products.val ≠ [] := by
  by_contra c
  simp only [not_or, not_not, Option.isSome_iff_ne_none] at c
  simp [pairs, c.1, c.2] at h
variable (h : Setting C I v len log A) (E : Tame C v.P)
include h
theorem traced (hk : k < v.P.lines.val.length) {u} (e : (line v.P k).slot = some u) (hi : i < (line v.P k).count.val)
    (cls : classOf (line v.P k).ring = C.cls) (hy : ByRank v.P y) (lc : c.length = y.length)
    (hc : ∀ j < y.length, C.takeAll ((reads v.P (line v.P k) i).map fun _ => IsWhole (line v.P k).ring) y[j]! = some (c.getD j []))
    (fit : ∀ a ∈ (reads v.P (line v.P k) i).zipIdx, FitsAt C v (.lane a.1.1 a.1.2) (column c a.2))
    (s : ¬ IsWhole (line v.P k).ring → ∀ a ∈ (reads v.P (line v.P k) i).zipIdx, ∃ x : ℕ,
      Share C v A (node v.P a.1.1).slot.val (C.shift (line v.P k).ring) (claimAt C v (y.map some) False a.2) x) :
    ∃ g γ, Traced E (line v.P k) i c g γ := by
  have ok := (h.facts.lines k hk).1
  generalize eL : line v.P k = L at *
  have rc : ByRank v.P c := lc.trans hy
  have mem {m} (hm : m < (reads v.P L i).length) : ((reads v.P L i)[m]!, m) ∈ (reads v.P L i).zipIdx := by
    rw [getElem!_pos (reads v.P L i) m hm]; exact List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hm)
  have under {m} (hm : m < (reads v.P L i).length) {j} (hj : j ∈ members (preparers v.P)) :
      C.shift L.ring * fn v.P (column c m) j = C.shift L.ring * curve C v (column c m) j := by
    obtain ⟨a, b, -⟩ := reads_mem h.framed ok hi _ (bang_mem hm)
    exact b ▸ lane_under h a (b ▸ cls) (byRank_column rc m) (fit _ (mem hm)) hj
  refine ⟨fun s j => partFn v.P L i (fun m => curve C v (column c m) j) s, partFn v.P L i fun m => valueAt C v (column c m) (slotOf v.P L i m),
    partFn_on h.ordered.slotted (eL ▸ line_mem hk) e fun m _ => curve_on h.alg h.staffed _ _, fun s j hj => ?_, fun hr u => ?_, fun s no => ?_⟩
  · rw [partOf_eq]
    exact partFn_congr (fun m hm => (congrArg _ (fn_column ..).symm).trans (under hm hj)) s
  · have w := (h.alg.narrow _ hr).1
    rw [List.map_const', eq_false w] at hc
    refine ⟨partFn_mem _ (fun m hm => ?_) u, fun j hj => partOf_eq (R := R) _ _ ▸ partFn_mem _ (fun m hm => (E.small _).1 ?_) u⟩
    · obtain ⟨x, sh⟩ := s w _ (mem hm)
      exact ⟨x, share_value h.alg h.staffed h.among.1 h.among.2 sh (curve_on h.alg h.staffed _ _) fun j hj =>
        (congrArg _ (claimAt_eq hy hc hm (sub_of_and h.among.1 hj))).trans (under hm (sub_of_and h.among.1 hj))⟩
    · exact (takeAll_facts (hc _ (hy ▸ rank_lt hj))).2 m (by simpa using hm) (by simp)
  · refine partFn_zero (fun c => no (.inl c)) fun a m c => no ?_
    rcases linear_at e m with ⟨b, -⟩ | ⟨w, mw, -, b⟩
    exacts [.inl (by rw [e, ← c, b]; rfl), .inr (.inl ⟨w, mw, b ▸ c⟩)]
/-- What a place sends from forms that do not give its reply. -/
theorem off_row (hk : k < v.P.lines.val.length) {p} (hp : placeOf v.P k = some p) (hi : i < (line v.P k).count.val)
    (cls : classOf (line v.P k).ring = C.cls) {g γ} (t : Traced E (line v.P k) i c g γ)
    (ne : C.shift (line v.P k).ring * ∑ s ∈ range v.P.terms.slots.val, γ s ≠
      C.shift (line v.P k).ring * (line v.P k).public.elim 0 fun u => C.lane (line v.P k).ring (v.x.publics u.val) i) :
    Off C v p i (fn v.P ((listed (preparers v.P)).mapIdx fun j a =>
      sent C v p a ((line v.P k).slot.elim 0 (·.val)) (formOf C v (line v.P k) i (c.getD j [])))) := by
  obtain ⟨ef, ed, ep, ⟨r, ec, es, row⟩, -⟩ := h.ordered.built.2.1.same k hk p hp
  have lt := placeOf_lt hp
  have pad : Padded v.P p i := ⟨lt, ec ▸ hi, row.imp (·.1) fun c => .inl c.1⟩
  have reply := row_reply (i := i) h hk hp
  dsimp only at reply
  have st := h.framed.steps p lt
  have hs := st.2.2.2.2.2.2.2.1
  have sub := fun j => Honest.Round.sender_mem h.framed lt (j := j)
  generalize line v.P k = L at *
  set x := (L.wire.bind fun a => shownOf v.P a.val).elim 0 fun a => C.lane L.ring (v.x.publics a.2) i with ex
  set z := C.lane (step v.P p).ring (Check.shownAt v.P v.x p) i with ez
  let G (s j : ℕ) := g s j + if (step v.P p).slot.val = s then x else 0
  let Γ (s : ℕ) := γ s + if (step v.P p).slot.val = s then x else 0
  have on (s) : On C v.P s (degreeAt v.P L i) (G s) (Γ s) := (t.on s).add (.const ..)
  have under (s j) (hj : j ∈ members (preparers v.P)) : C.shift L.ring * formOf C v L i (c.getD (rank v.P j) []) s = C.shift L.ring * G s j := by
    simp only [formOf, G, mul_add, t.under s j hj, es, Option.elim_some, ex]
  have off : C.shift L.ring * ∑ s ∈ range v.P.terms.slots.val, Γ s ≠ C.shift L.ring * z := fun e => ne (by
    simp only [Γ, sum_add_distrib, sum_ite_eq, mem_range, hs, if_true, mul_add] at e
    rcases reply with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, mul_zero]; rw [b] at e; simpa using e
    · rw [a]; rw [b] at e; simpa using e)
  have small (hr : C.narrow L.ring) : (∀ s, Γ s ∈ numbers E hr) ∧
      ∀ s, ∀ j ∈ members (preparers v.P), formOf C v L i (c.getD (rank v.P j) []) s ∈ E.J := by
    obtain ⟨z1, z2⟩ := reply_number h pad E (r ▸ cls) (r ▸ (h.alg.narrow _ hr).1)
    have : x ∈ numbers E hr ∧ x ∈ E.J := by
      rcases reply with ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b]
      exacts [⟨by rw [← ez, ← r] at z2; exact z2, z1⟩, ⟨zero_mem _, zero_mem _⟩]
    refine ⟨fun s => add_mem (t.number hr s).1 ?_, fun s j hj => add_mem ((t.number hr s).2 j hj) ?_⟩ <;> split
    exacts [this.1, zero_mem _, this.2, zero_mem _]
  have kind := h.ring (r ▸ h.facts.rings p lt) cls
  have narrow (w : ¬ IsWhole L.ring) := kind.resolve_left fun e => w (e ▸ h.whole.1)
  simp only [Off, ← ez]
  simp only [← r]
  cases pk : (step v.P p).packed with
  | some u =>
    obtain ⟨rfl, -, all, -, rg, -⟩ := st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u pk
    have hr := narrow (by rw [r]; rcases rg with e | e | ⟨_, e⟩ | e <;> rw [e] <;> exact id)
    have val (j) (hj : j ∈ members (preparers v.P)) := fn_listed (fun j a => sent C v p a (L.slot.elim 0 (·.val)) (formOf C v L i (c.getD j []))) hj
    simp only [sent, pk, Option.isSome_some, if_true, es, Option.elim_some] at val ⊢
    obtain ⟨a, ea⟩ := (small hr).1 (step v.P p).slot.val
    refine ⟨fun _ j hj => val j (sub j hj) ▸ (E.small _).2 ((small hr).2 _ j (sub j hj)), a,
      ⟨_, _, (on _).mono (degree_le ..), ea, fun j hj => val j hj ▸ under _ j hj⟩, fun e => off ?_⟩
    rw [← e, ← ea, sum_eq_single_of_mem _ (mem_range.2 hs) fun s _ ne => ?_]
    simp only [Γ, if_neg ne.symm, add_zero]
    refine t.idle s ?_
    rintro (c | ⟨w, m, -⟩ | ⟨c, -⟩)
    · exact ne (by rw [← c, es]; rfl)
    · simpa [pk] using (st.2.2.2.2.2.2.2.2.2.2.1.2 w (ep ▸ m)).2.1
    · simp [es] at c
  | none =>
    let Y (j : ℕ) := ∑ s ∈ range v.P.terms.slots.val, C.weight v.P.terms (step v.P p).senders.val j s * formOf C v L i (c.getD (rank v.P j) []) s
    have val (j) (hj : j ∈ members (step v.P p).senders.val) : fn v.P ((listed (preparers v.P)).mapIdx fun j a =>
        sent C v p a (L.slot.elim 0 (·.val)) (formOf C v L i (c.getD j []))) j =
        if L.ring = .Bit ∨ ∃ n, L.ring = .Z n then Dispute.small C (C.coordinate (Y j) 0 (bitsOf L.ring)) else Y j := by
      simp only [fn_listed _ (sub j hj), sent, pk, Option.isSome_none, Bool.false_eq_true, if_false, r, Y]
    have deg : degreeAt v.P L i < (members (step v.P p).senders.val).card := by
      have a := (h.ordered.slotted.places _ (step_mem lt) _ ef).2
      have := Honest.Round.decoded_lt h.framed lt pk
      rw [degreeAt]
      split
      · split at a <;> omega
      · rw [ed, if_pos (multiplies ‹_›)] at a; omega
    have total : C.shift L.ring * ∑ j ∈ members (step v.P p).senders.val, Y j = C.shift L.ring * ∑ s ∈ range v.P.terms.slots.val, Γ s := by
      rw [sum_comm, mul_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [← interp h.alg h.staffed sub (on s) deg, mul_sum, mul_sum]
      exact sum_congr rfl fun j hj => by rw [mul_left_comm, under s j (sub j hj), mul_left_comm]
    have mem (hr : C.narrow L.ring) (j) (hj : j ∈ members (step v.P p).senders.val) : Y j ∈ E.J :=
      sum_mem fun s _ => mul_mem (E.weight_mem h.alg ..) ((small hr).2 s j (sub j hj))
    rw [sum_congr rfl val]
    by_cases flat : L.ring = .Bit ∨ ∃ n, L.ring = .Z n
    · have hr := narrow (by rcases flat with e | ⟨_, e⟩ <;> rw [e] <;> exact id)
      have pos : 0 < eachOf v.P L.ring := by rw [eachOf, if_pos flat]; exact degree_pos h.framed.degree
      simp only [if_pos flat] at val ⊢
      refine ⟨fun _ j hj => val j hj ▸ (E.small _).2 (E.coords _), fun e => off ?_⟩
      obtain ⟨a, ea⟩ := sum_mem (t := range v.P.terms.slots.val) fun s _ => (small hr).1 s
      rw [← e, ea, mul_sum, sum_congr rfl fun j hj => by rw [E.cast _ hr _ ((E.span _ hr _ (mem hr j hj)).1 0)], ← Wide.sum_listed]
      have := E.part_one hr (sum_mem (mem hr)) pos (total.trans (ea.trans (by rw [pow_zero, one_mul]))) pos
      rw [← Wide.sum_listed, E.part_sum hr (fun j m => mem hr j (mem_iff.1 m)) pos, if_pos rfl] at this
      exact this.symm
    · simp only [if_neg flat] at val ⊢
      exact ⟨fun w j hj => val j hj ▸ (E.small _).2 (mem (narrow w) j hj), total ▸ off⟩
omit E in
theorem good_term (inv : Inv C v n W) {before} (hw : W.wait = .term before) (hy : ByRank v.P y)
    (s : Sound C v A W U (y.map some)) : Good C v n (onRow C v W True before y) := by
  simp only [Inv, hw] at inv
  simp only [Sound, hw] at s
  obtain ⟨hn, all, ⟨len, β, weighs⟩, rb, ne, hm, ek, hi⟩ := inv
  obtain ⟨E⟩ := h.tame
  have mo := ek ▸ Slots.order_mem hm
  have ok := h.ht.lines _ mo
  obtain ⟨hk, cls⟩ : W.ask.n[0]! < v.P.lines.val.length ∧ classOf (line v.P W.ask.n[0]!).ring = C.cls := (List.mem_append.1 mo).elim
    (fun m => ⟨(h.ht.small _ m).1, (h.alg.narrow _ (h.ht.small _ m).2.1).2⟩) fun m => ⟨(h.ht.whole _ m).1, by rw [(h.ht.whole _ m).2.1]; rfl⟩
  refine good_reading (all ▸ hy) fun c lc hc => good_names fun same => ?_
  split
  · next a e =>
    obtain ⟨a1, a2, a3⟩ := reads_mem h.framed ok hi _ (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some e))
    exact good_descend h ⟨a1, a3, a2 ▸ cls⟩ (byRank_column (lc.trans hy) _) (by simpa using List.find?_some e)
      (by have := cost_le v.P (.lane a.1.1 a.1.2); omega)
  next e =>
  refine good_naming fun free => ?_
  obtain ⟨p, hp⟩ := place_there h hk (by
    cases f : (v.P.firm.elim [] (·.owners.val)).find? (·.1.val = W.ask.n[0]!) <;> simp_all)
  obtain ⟨-, -, -, ⟨r, ec, es, row⟩, -⟩ := h.ordered.built.2.1.same _ hk p hp
  obtain ⟨g, γ, t⟩ := traced h E hk es hi cls hy lc hc (by simpa using e) s
  simp only [hp, if_true]
  refine good_pads h (by omega) ⟨placeOf_lt hp, ec ▸ hi, row.imp (·.1) fun c => .inl c.1⟩ (r ▸ cls) (off_row h E hk hp hi cls t fun z => ne ?_)
  obtain ⟨φ, eφ⟩ := factor_shift h hm (ek ▸ hi)
  obtain ⟨T, mT, mt, T'⟩ := h.testIn
  rw [← ek] at eφ
  simp only [if_true, not_not, eφ] at same
  generalize eL : line v.P W.ask.n[0]! = L at *
  set x := L.public.elim 0 fun u => C.lane L.ring (v.x.publics u.val) W.ask.n[1]! with ex
  have hs := (line_sizes h.framed ok).2.2.1
  have := weighs (degreeAt v.P L W.ask.n[1]!) (fun s j => g s j - if L.slot.elim 0 (·.val) = s then x else 0)
    (fun s => γ s - if L.slot.elim 0 (·.val) = s then x else 0) ?_ fun u hu => ⟨(t.on u).sub (.const ..), fun l id => ?_⟩
  · rw [sum_rank rb, sum_congr rfl fun j hj => show fn v.P before j = _ from (same _ (rank_lt hj)).symm]
    have each (j) (hj : j ∈ members (preparers v.P)) : C.shift L.ring * φ * rowTerm C v L W.ask.n[1]! (c.getD (rank v.P j) []) (W.factors.getD (rank v.P j) []) =
        φ * (C.shift L.ring * ∑ s ∈ range v.P.terms.slots.val, cell W.factors (rank v.P j) s * (g s j - if L.slot.elim 0 (·.val) = s then x else 0)) := by
      rw [rowTerm, Slots.sum_mapIdx, len j hj, mul_comm _ φ, mul_assoc]
      congr 1
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun s hs => ?_
      have lt : s < (W.factors.getD (rank v.P j) []).length := by rw [len j hj]; exact mem_range.1 hs
      rw [List.getElem?_eq_getElem lt, Option.elim_some, cell, List.getD_eq_getElem _ 0 lt, mul_left_comm, mul_sub, t.under s j hj, ← mul_sub, mul_left_comm]
    rw [sum_congr rfl each, ← mul_sum, ← mul_sum, this, sum_sub_distrib, sum_ite_eq, if_pos (mem_range.2 hs), mul_left_comm (C.shift _), mul_sub, z,
      sub_self, mul_zero, mul_zero]
  · have := h.staffed.2.2.2.2
    have := degree_le v.P L W.ask.n[1]!
    split
    swap; · omega
    next l =>
    rw [degreeAt]
    split
    · omega
    have fold := h.firm.senders.2.2.2.2.2
    have : ¬ v.P.parties.folds := fun f => T'.flat (List.eq_nil_of_length_eq_zero (by rw [← h.ht.levels.1, l]; rfl)) f _ mo (by
      rw [eL]
      exact (multiplies ‹_›).imp Option.isSome_iff_ne_none.1 .inl)
    rw [fold, Build.card] at this
    exact lt_of_le_of_lt (by omega) (not_le.1 this)
  · have no : ¬ PartIn v.P L u := fun c => by
      have r0 : v.t.rows.val ≠ [] := fun e => T'.blinds.1.1.1 e u ⟨_, mo, .inl (eL ▸ c)⟩
      have lt : u < v.t.rows.val.length := by rw [((h.ht.blinds _ (.head _)).1.resolve_left r0)]; exact hu
      have := (T'.blinds.1.2 u lt).1.2 ⟨_, mo, .inl (eL ▸ c)⟩
      rw [Idle, List.getD_eq_getElem _ _ lt] at id
      simp [id] at this
    rw [t.idle u no, if_neg fun c => no (.inl c), sub_zero]
omit E in
theorem good_part (inv : Inv C v n W) {before} (hw : W.wait = .part before) (hy : ByRank v.P y)
    (s : Sound C v A W U (y.map some)) : Good C v n (onRow C v W False before y) := by
  simp only [Inv, hw] at inv
  simp only [Sound, hw] at s
  obtain ⟨hn, all, hk, hi, hr, ⟨p, hp, pk⟩, small, no⟩ := inv
  obtain ⟨E⟩ := h.tame
  have ok := (h.facts.lines _ hk).1
  obtain ⟨w, cls⟩ := h.alg.narrow _ hr
  refine good_reading (all ▸ hy) fun c lc hc => good_names fun same => ?_
  split
  · next a e =>
    obtain ⟨a1, a2, a3⟩ := reads_mem h.framed ok hi _ (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some e))
    exact good_descend h ⟨a1, a3, a2 ▸ cls⟩ (byRank_column (lc.trans hy) _) (by simpa using List.find?_some e)
      (by have := cost_narrow (i := a.1.2) h a1 (a2 ▸ w); omega)
  next e =>
  obtain ⟨-, -, -, ⟨r, ec, es, row⟩, -⟩ := h.ordered.built.2.1.same _ hk p hp
  obtain ⟨g, γ, t⟩ := traced h E hk es hi cls hy lc hc (by simpa using e) s
  obtain ⟨z1, z2⟩ := reply_number h ⟨placeOf_lt hp, ec ▸ hi, row.imp (·.1) fun c => .inl c.1⟩ E (r ▸ cls) (r ▸ w)
  have reply := row_reply (i := W.ask.n[1]!) h hk hp
  simp only [if_false, not_not, formOf, if_true] at same reply
  generalize line v.P W.ask.n[0]! = L at *
  generalize (L.wire.bind fun a => shownOf v.P a.val).elim 0 (fun a => C.lane L.ring (v.x.publics a.2) W.ask.n[1]!) = x at *
  have mem : x ∈ numbers E hr ∧ x ∈ E.J := by
    rcases reply with ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b]
    exacts [⟨r ▸ z2, z1⟩, ⟨zero_mem _, zero_mem _⟩]
  obtain ⟨a, ea⟩ := add_mem (t.number hr (L.slot.elim 0 (·.val))).1 mem.1
  refine (no ⟨a, _, _, ((t.on _).add (.const _ _ _ _ x)).mono (degree_le ..), ea, fun j hj => ?_⟩).elim
  rw [mul_add, ← t.under _ j hj, ← mul_add]
  exact (E.agree _ hr _ _ (sub_mem (add_mem ((t.number hr _).2 j hj) mem.2) ((E.small _).1 (small j hj))) (same _ (rank_lt hj))).symm

end Refine.SeedEngineFirm.Dispute.Ends
