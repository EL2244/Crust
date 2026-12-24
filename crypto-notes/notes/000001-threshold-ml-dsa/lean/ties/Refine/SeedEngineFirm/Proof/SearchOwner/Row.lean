import Refine.SeedEngineFirm.Proof.SearchOwner.Walk
import Refine.SeedEngineFirm.Proof.Safe.Flow
import Refine.SeedEngine.Proof.Run.SafeReply
/-! # The owner of a true row is not named -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Owner
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open Refine.SeedEngineFirm.Proof.Fit (mem_listed' sum_listed)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A : ℕ} {x : ℕ → Mem} {o : ℕ → Own R}
  {log : ℕ → ℕ → Bytes} {setup : Bytes} {W : Walk R} {board : Board}
variable {P : Plan}

theorem flat_two {α β : Type} (g : α → List β) (hg : ∀ a, (g a).length = 2) : ∀ (l : List α) (n : ℕ) (h : n < l.length) (r : ℕ), r < 2 →
    (l.flatMap g)[2 * n + r]? = (g l[n])[r]?
  | a :: l, 0, _, r, hr => by rw [List.flatMap_cons, List.getElem?_append_left (by rw [hg]; omega)]; simp
  | a :: l, n + 1, h, r, hr => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hg]; omega), hg, show 2 * (n + 1) + r - 2 = 2 * n + r by omega,
      flat_two g hg l n (by simpa using h) r hr]; rfl
/-- An owned line is an own claim or a row of its owner's link. -/
theorem owned_line (B : BatchOk P) (l : LinkLast P) {k j} (m : (k, j) ∈ owned P) :
    IsClaim (line P k) ∨ ∃ d ∈ dealers P, d.owner.val = j ∧ line P k ∈ Builder.dealerRows d := by
  obtain ⟨u, e, c, -⟩ := B.owners
  obtain ⟨w, el⟩ := l
  rw [e] at m
  rcases List.mem_append.1 m with m | m
  · have := List.mem_map_of_mem (f := (·.1)) m
    rw [c] at this
    exact .inl (by simpa using (List.mem_filter.1 this).2)
  obtain ⟨⟨d, n⟩, hd, m⟩ := List.mem_flatMap.1 m
  obtain ⟨lt, ed⟩ := List.mem_zipIdx' hd
  have len : P.lines.val.length - 2 * (dealers P).length = w.length := by
    rw [el, List.length_append, List.length_flatMap]; simp [Builder.dealerRows, List.map_const', mul_comm]
  have at' (r) (hr : r < 2) : line P (w.length + 2 * n + r) ∈ Builder.dealerRows d := by
    have := flat_two Builder.dealerRows (fun _ => rfl) _ n lt r hr
    rw [← ed, List.getElem?_eq_getElem (show r < (Builder.dealerRows d).length from hr)] at this
    rw [line, List.getElem!_eq_getElem?_getD, el, add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, this]
    exact List.getElem_mem _
  simp only [len, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
  rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [.inr ⟨d, List.fst_mem_of_mem_zipIdx hd, rfl, at' 0 (by omega)⟩, .inr ⟨d, List.fst_mem_of_mem_zipIdx hd, rfl, at' 1 (by omega)⟩]
theorem dealt_link (G : FirmOk P) {d} (hd : d ∈ dealers P) : LinkOk P := by
  cases e : P.link with
  | none => simp [dealers, e] at hd
  | some l => exact link_ok G e
theorem owned_facts (G : FirmOk P) (b : P.run = false) (l : LinkLast P) {k j} (m : (k, j) ∈ owned P) :
    (line P k).public = none ∧ ((line P k).ring = .Bit ∨ (line P k).ring = .K) ∧ placeOf P k = none := by
  obtain ⟨c1, c2, c3⟩ | ⟨d, hd, -, m⟩ := owned_line (batch_of G b) l m
  · exact ⟨c3, .inl c1, by rw [placeOf_eq, c2, c3]⟩
  simp only [Builder.dealerRows, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with e | e <;> refine ⟨by rw [e], .inr (by rw [e]), ?_⟩ <;> rw [placeOf_eq, e]
  cases c : byWire P P.steps.val.length d.claims.val with
  | none => exact c
  | some p =>
    obtain ⟨lt, a, ha, ea⟩ := lastWith_mem c
    simp only [masked, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
    obtain ⟨_, -, w, hw, _, -, rfl⟩ := ha
    have := (Batch.Proof.Safe.out_facts (G.steps p lt) hw).2.2.1
    rw [show w.val = d.claims.val from ea, ((dealt_link G hd).dealers d hd).rows.2.2.1.2] at this
    cases this
theorem test_in (G : FirmOk v.P) (b : v.P.run = false) (t : v.test < (tallies v.P)[0]!.tests.val.length) : ∃ c, TestIn v.P c v.t := by
  obtain ⟨c, e, -⟩ := (batch_of G b).tally
  refine ⟨c, (G.tallies.2 c (by simp [e])).tests _ ?_⟩
  simp only [View.t, e, List.getElem!_cons_zero] at t ⊢
  exact bang_mem t
theorem sum_rank {U : ℕ} {y : List R} (h : y.length = #(members U)) : y.sum = ∑ j ∈ members U, y.getD ((listed U).idxOf j) 0 := by
  rw [← sum_listed]
  refine congrArg _ (List.ext_getElem (by simp [h, listed_length]) fun i h1 h2 => ?_)
  simp [(listed_nodup U).idxOf_getElem, h1]
theorem part_on {z : ℕ → R} {a : R} {U f : ℕ} {L : Line} {i s : ℕ} {c : ℕ → List R} {e : List R}
    (h : ∀ k < (reads P L i).length, Batch.OnCurve z a U f (fun j => (c j).getD k 0) (e.getD k 0)) :
    Batch.OnCurve z a U (if pairs P L i = [] then f else 2 * f) (fun j => partOf P L i (c j) s) (partOf P L i e s) := by
  rw [reads, List.length_append, both_length, List.length_map] at h
  unfold partOf
  refine .add ?_ ?_
  · by_cases q : L.slot.elim 0 (·.val) = s <;> simp only [q, if_true, if_false]
    · refine .sum _ fun k hk => ?_
      have := mem_range.1 hk
      rw [if_neg (by rintro z; simp [z] at this), two_mul f]
      exact (h (2 * k) (by omega)).mul (h (2 * k + 1) (by omega))
    · exact .zero ..
  · simp only [Slots.sum_mapIdx]
    refine .sum _ fun k hk => ?_
    have := mem_range.1 hk
    simp only [List.getElem?_eq_getElem this, Option.elim_some]
    by_cases q : (linear P L i)[k].2.2 = s <;> simp only [q, if_true, if_false]
    · exact ((h (2 * (pairs P L i).length + k) (by omega)).mul_left _).mono (show f ≤ _ by split <;> omega)
    · exact .zero ..

variable (h : Jointly C I v len A x o log) (t : TestFacts C v len)
include h t
/-- Claims on a true row that fit give terms that cancel. -/
theorem row_cancels {k i : ℕ} (hk : k ∈ Slots.order v.t) (pub : (line v.P k).public = none) (ok : W.Ok C v) (S : Scaled C v W) {c : List (List R)}
    (fit : ∀ a ∈ (reads v.P (line v.P k) i).zipIdx, Fits C v (column c a.2))
    (own : ∀ j ∈ members A, c.getD ((listed (preparers v.P)).idxOf j) [] = lanesOn C (v.of x j) (line v.P k) i) (tr : RowTrue C v A x k i) :
    ∑ j ∈ members (preparers v.P), rowTerm C v (line v.P k) i (c.getD ((listed (preparers v.P)).idxOf j) [])
      (W.factors.getD ((listed (preparers v.P)).idxOf j) []) = 0 := by
  obtain ⟨β, S⟩ := S
  obtain ⟨-, b0, st, -, -, G⟩ := h.facts.plan
  obtain ⟨_, T⟩ := test_in G b0 t.test.1
  let part (s : ℕ) := partOf v.P (line v.P k) i ((reads v.P (line v.P k) i).map fun a => worth C v A x a.1 a.2 s) s
  have each : ∀ s ∈ range v.P.terms.slots.val, ∑ j ∈ members (preparers v.P), cell W.factors ((listed (preparers v.P)).idxOf j) s *
      partOf v.P (line v.P k) i (c.getD ((listed (preparers v.P)).idxOf j) []) s = β * part s := fun s hs => by
    obtain ⟨b, on, eb⟩ := S s (mem_range.1 hs)
    have p := part_on (P := v.P) (L := line v.P k) (i := i) (s := s) (c := fun j => c.getD ((listed (preparers v.P)).idxOf j) [])
      (e := (reads v.P (line v.P k) i).map fun a => worth C v A x a.1 a.2 s) fun n hn => by
        have := h.fits (g := fun j => point C (v.of x j).toSeen (reads v.P (line v.P k) i)[n].1 (reads v.P (line v.P k) i)[n].2)
          (fit (_, n) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hn))) (fun j hj => by
            rw [column_at, own j hj, lanesOn, of_P, List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map]) (C.slot v.P.terms s)
        rw [List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map]
        exact this.congr (fun j _ => column_at _) rfl
    have many := st.2.2.2.2
    have := (on.mul p).interp h.apart (by
      by_cases nl : v.t.levels.val = []
      · rw [if_pos nl]
        by_cases fo : v.P.parties.folds
        · have := T.flat (List.eq_nil_of_length_eq_zero (by rw [← t.test.2.1.levels.1, nl]; rfl)) fo k hk
          simp only [Slots.Multiplies, not_or, not_not] at this
          rw [if_pos (by simp [pairs_eq, this.1, this.2.1])]; omega
        · have := mt G.senders.2.2.2.2.2.2 fo
          have : Build.card v.P.parties.preparers = #(members (preparers v.P)) := rfl
          split <;> omega
      · rw [if_neg nl]; split <;> omega)
    rw [sum_congr rfl fun j hj => by rw [eb j hj, h.laws.weight, mul_assoc]]
    refine Eq.trans this ?_
    split
    · next z =>
      rw [zero_mul, show part s = 0 from tr.2 s ?_, mul_zero]
      intro q
      have ne : v.t.rows.val ≠ [] := fun e => T.blinds.1.1.1 e s ⟨k, hk, .inl q⟩
      have ls : s < v.t.rows.val.length := ((t.test.2.1.blinds _ (by simp)).1.resolve_left ne).symm ▸ mem_range.1 hs
      have := (T.blinds.1.2 s ls).1.2 ⟨k, hk, .inl q⟩
      rw [← List.getD_eq_getElem _ none ls, z.2] at this
      cases this
    · rfl
  rw [← mul_zero β, ← tr.1, mul_sum, ← sum_congr rfl each, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have lt : (listed (preparers v.P)).idxOf j < W.factors.length :=
    (List.idxOf_lt_length_of_mem (mem_listed'.2 hj)).trans_eq ((listed_length _).trans ok.factors.1.symm)
  have l2 : (W.factors.getD ((listed (preparers v.P)).idxOf j) []).length = v.P.terms.slots.val := by
    rw [List.getD_eq_getElem _ _ lt]; exact ok.factors.2 _ (List.getElem_mem lt)
  rw [rowTerm, Slots.sum_mapIdx, l2]
  refine sum_congr rfl fun s hs => ?_
  rw [cell, List.getD_eq_getElem (W.factors.getD _ []) _ (l2 ▸ mem_range.1 hs), List.getElem?_eq_getElem (l2 ▸ mem_range.1 hs), pub]
  simp
/-- At a row a member of A is named as the owner of a false row alone. -/
theorem row_named (ll : LinkLast v.P) (ok : W.Ok C v) {before} (hw : W.wait = .term before) (L : Lasting C v W)
    (tr : ∀ j ∈ members A, Truthful C (v.of x j) (o j) log W) {y} (hy : ∀ j ∈ members A, Among C (v.of x j) (o j) W y) {V j} (hj : j ∈ members A)
    (e : (onRow C v W True before y).1 = .named V) (b : V.testBit j) :
    (W.ask.n[0]!, j) ∈ owned v.P ∧ ¬ RowTrue C v A x W.ask.n[0]! W.ask.n[1]! := by
  have w := ok.wait
  simp only [Lasting, hw] at L w
  obtain ⟨all, rk, hk, hi⟩ := w
  replace hk := List.mem_of_getElem? hk
  obtain ⟨-, b0, -, -, -, G⟩ := h.facts.plan
  have tj := tr j hj
  simp only [Truthful, hw] at tj
  obtain ⟨p, me, -⟩ := h.each j hj
  have sp := (row_spared (h.one t hj) all tj.1 hk hi (term := True) (before := before) (hy j hj) (by simpa using tj.2)).2.2.1 V
    (by rw [of_other p, row_other]; exact e) (by rwa [me])
  obtain ⟨rfl, F, hF, a, ha, e1, e2⟩ := sp
  have ow : (W.ask.n[0]!, j) ∈ owned v.P := by
    rw [owned, show v.P.firm = some F from hF, ← e1, ← me, ← e2]; exact List.mem_map_of_mem ha
  refine ⟨ow, fun rt => ?_⟩
  obtain ⟨pub, ring, -⟩ := owned_facts G b0 ll ow
  have got {l} (hl : l ∈ members A) : C.takeAll ((reads v.P (line v.P W.ask.n[0]!) W.ask.n[1]!).map fun _ => IsWhole (line v.P W.ask.n[0]!).ring)
      y[(listed (preparers v.P)).idxOf l]! = some (lanesOn C (v.of x l) (line v.P W.ask.n[0]!) W.ask.n[1]!) := by
    have one := h.one t hl
    have ea := (hy l hl).2 (all ▸ one.faithful.keys.1)
    simp only [answer, tj.1, all, (h.each l hl).2.1, of_P, of_t, hk, hi, and_self, if_true, Option.some.injEq] at ea
    have := takeAll_same one _ (one.faithful.values.2 _ hk _ hi)
    rwa [lanesOn, of_P, List.flatMap_map, ea, List.length_map, ← List.map_const'] at this
  have ly : y.length = #(members (preparers v.P)) := all ▸ (hy j hj).1
  have idx {l} (hl : l ∈ members (preparers v.P)) : (listed (preparers v.P)).idxOf l < (listed (preparers v.P)).length :=
    List.idxOf_lt_length_of_mem (mem_listed'.2 hl)
  have sp (z : Out R) (k : Spares C (v.of x j) (o j) log (fun _ => False) z) (e : z.1 = .named (2 ^ (o j).me)) : False := k.2.2.1 _ e (by simp)
  obtain ⟨-, e⟩ | e := naming_cases e
  swap
  · obtain ⟨-, z⟩ := names_bit (e ▸ b)
    rw [all, got hj] at z; cases z
  generalize hc : y.map (fun b => (C.takeAll _ b).getD []) = c at e
  have own {l} (hl : l ∈ members A) : c.getD ((listed (preparers v.P)).idxOf l) [] = lanesOn C (v.of x l) (line v.P W.ask.n[0]!) W.ask.n[1]! := by
    rw [← hc]; exact read_at (by rw [ly, ← listed_length]; exact idx (h.most.1 hl)) (got hl)
  obtain ⟨zero, e⟩ | e := naming_cases e
  swap
  · obtain ⟨-, z⟩ := names_bit (e ▸ b)
    rw [if_pos trivial, own hj, ← h.place hj] at z
    rw [of_other p] at z tj
    exact z tj.2.symm
  split at e
  · next a ea =>
    obtain ⟨la, ea⟩ := List.mem_zipIdx' (List.mem_of_find?_eq_some ea)
    refine sp _ (spares_descend (W := W) (a := .lane a.1.1 a.1.2) (y := column c a.2) (h.one t hj)
      ((column_length ..).trans (by rw [← hc, List.length_map, ly]; rfl)) (congrArg some ?_)) (by rw [of_other p, descend_other]; exact e)
    rw [column_at, h.place hj, own hj, lanesOn, of_P, List.getD_eq_getElem _ _ (by simpa using la), List.getElem_map, ea]
  next fit =>
  refine L.2 ?_
  refine (sum_rank rk).trans (Eq.trans ?_ ((congrArg ((lines C v)[W.ask.n[2]!]?.elim 0 (factor C · W.ask.n[1]!) * ·)
    (row_cancels h t hk pub ok L.1 (c := c) (fun a ha => ?_) (fun _ => own) rt)).trans (mul_zero _)))
  · rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    by_contra k
    exact names_pos (idx hl) (by rw [if_pos trivial]; exact Ne.symm k) zero
  · have := List.find?_eq_none.1 fit a ha
    have r := (reads_mem G.toFramed (t.test.2.1.lines _ hk) hi _ (List.fst_mem_of_mem_zipIdx ha)).2.1
    simp only [decide_eq_true_eq, not_not, FitsAt, r] at this
    rcases ring with k | k <;> simpa only [k] using this

end Refine.SeedEngineFirm.Dispute.Owner
