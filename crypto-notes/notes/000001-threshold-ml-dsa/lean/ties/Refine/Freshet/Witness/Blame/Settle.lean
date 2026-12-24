import Refine.Freshet.Witness.Blame.Hear
import Refine.Freshet.Proof.Prepare.Judges.Settle
/-! # The hearing of showings, the catch on spares and the plan -/
noncomputable section
namespace Refine.Freshet.Prepare.Blame
open Common Rust Spec Classical Honest
open Refine.RangeKeys.Spec (cut seedBytes)
open Check (set_get)
open Judges (turn settle_eq)
variable {O : Oracles} {g : Group} {j : Judging} {es : List Examined} {l : ℕ} {D : List ℕ} {w : Bytes}

theorem last_place (h : D.Nodup) {m : ℕ} (hm : m < D.length) : D.length - 1 - D.reverse.idxOf D[m]! = m := by
  have lt : D.length - 1 - m < D.reverse.length := by rw [List.length_reverse]; omega
  have := (List.nodup_reverse.2 h).idxOf_getElem _ lt
  rw [List.getElem_reverse] at this
  simp only [show D.length - 1 - (D.length - 1 - m) = m by omega] at this
  rw [getElem!_pos D m hm, this]
  omega
theorem dealer_inj (nd : (es.map (·.dealer)).Nodup) {a b : ℕ} (ha : a < es.length) (hb : b < es.length)
    (e : es[a]!.dealer = es[b]!.dealer) : a = b := by
  rw [getElem!_pos es a ha, getElem!_pos es b hb] at e
  exact (nd.getElem_inj_iff (hi := by simpa using ha) (hj := by simpa using hb)).1 (by simpa using e)

theorem mem_blamed {e : Examined} {p : ℕ} : p ∈ j.blamed g e ↔ j.Fixed g e ∧ e.dealer = p := by
  unfold Judging.blamed
  split <;> simp [*, eq_comm]
theorem examine_passes {k : ℕ} : let e := j.examine O g k; e.passes = true ↔ e.caught = false ∧ j.Fixed g e :=
  decide_eq_true_iff.trans (and_congr_left fun _ => (decide_eq_false_iff_not.trans not_not).symm)
/-- All showings that are heard stand. -/
theorem settle_true (hl : l ∈ g.s.parties) (nd : D.Nodup) (len : w.length = j.counted.dealt.shape.showingLen g * D.length)
    (h : ∀ k < es.length, ∀ m < D.length, es[k]!.dealer = D[m]! →
      j.Stands O g k l (cut w (j.counted.dealt.shape.showingLen g * m) (j.counted.dealt.shape.showingLen g))) :
    let r := j.settle O g es l D w; let Hit (e : Examined) := e.dealer ∈ D ∧ l ∈ e.misfits
    r.2 = es.map (fun e => if Hit e then { e with passes := false } else e) ∧
      ∀ p, p ∈ r.1.counted.dealt.named ↔ p ∈ j.counted.dealt.named ∨ ∃ e ∈ es, (Hit e ∧ j.Fixed g e) ∧ e.dealer = p := by
  intro r Hit
  have main : ∀ n ≤ es.length, let F := (List.range n).foldl (turn O g j l D w) (true, [], es)
      F.1 = true ∧ (∀ p, p ∈ F.2.1 ↔ ∃ k < n, (Hit es[k]! ∧ j.Fixed g es[k]!) ∧ es[k]!.dealer = p) ∧ F.2.2.length = es.length ∧
        ∀ k : ℕ, F.2.2[k]! = if k < n ∧ Hit es[k]! then { es[k]! with passes := false } else es[k]! := fun n hn => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨a, b, c, d⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range n).foldl (turn O g j l D w) (true, [], es) = F at a b c d
      have here : F.2.2[n]! = es[n]! := (d n).trans (if_neg fun e => Nat.lt_irrefl _ e.1)
      unfold turn
      dsimp only
      rw [here]
      by_cases hit : Hit es[n]!
      · obtain ⟨m, hm, e⟩ := List.getElem_of_mem hit.1
        rw [← getElem!_pos D m hm] at e
        rw [if_pos ⟨a, hit⟩, if_pos (by rw [← e, last_place nd hm]; exact h n hn m hm e.symm)]
        refine ⟨rfl, fun p => ?_, by rw [List.length_set, c], fun k => ?_⟩
        · rw [List.mem_append, b, mem_blamed, Nat.exists_lt_succ_right]
          exact or_congr_right ⟨fun e => ⟨⟨hit, e.1⟩, e.2⟩, fun e => ⟨e.1.2, e.2⟩⟩
        · rw [set_get _ _ _ (by omega), d]
          split
          · subst k; exact (if_pos ⟨Nat.lt_succ_self _, hit⟩).symm
          · exact if_congr (and_congr_left fun _ => by omega) rfl rfl
      · rw [if_neg fun e => hit e.2]
        refine ⟨a, fun p => ?_, c, fun k => (d k).trans (if_congr (and_congr_left fun e => ?_) rfl rfl)⟩
        · rw [b, Nat.exists_lt_succ_right, or_iff_left fun e => hit e.1.1]
        · have : k ≠ n := fun c => hit (c ▸ e)
          omega
  obtain ⟨-, b, c, d⟩ := main _ le_rfl
  simp only [r, settle_eq, if_neg (not_or.2 ⟨not_not.2 hl, not_not.2 len⟩)]
  refine ⟨Refine.RangeKeys.list_ext! (by rw [c, List.length_map]) fun k hk => ?_, fun p => mem_notes.trans (or_congr_right ((b p).trans ?_))⟩
  · rw [d, Refine.RangeKeys.Honest.map_at _ (c ▸ hk)]
    exact if_congr (and_iff_right (c ▸ hk)) rfl rfl
  · refine ⟨fun ⟨k, hk, e⟩ => ⟨_, by rw [getElem!_pos es k hk]; exact List.getElem_mem hk, e⟩, fun ⟨e, he, a⟩ => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    exact ⟨k, hk, getElem!_pos es k hk ▸ a⟩

/-- The part that is heard for the dealer at place k does not stand. -/
theorem turns_false (ne : (es.map (·.dealer)).Nodup) {k : ℕ} (hk : k < es.length) (h : let n := j.counted.dealt.shape.showingLen g
    l ∈ es[k]!.misfits → ¬ j.Stands O g k l (cut w (n * (D.length - 1 - D.reverse.idxOf es[k]!.dealer)) n)) :
    let F := (List.range es.length).foldl (turn O g j l D w) (true, [], es)
    F.2.2[k]! = es[k]! ∧ (es[k]!.dealer ∈ D → l ∈ es[k]!.misfits → l ∈ F.2.1) ∧ (es[k]!.dealer ∈ F.2.1 → es[k]!.dealer = l) := by
  have main : ∀ n ≤ es.length, let F := (List.range n).foldl (turn O g j l D w) (true, [], es)
      F.2.2.length = es.length ∧ (∀ a, n ≤ a ∨ a = k → F.2.2[a]! = es[a]!) ∧ (F.1 = false → l ∈ F.2.1) ∧
        (es[k]!.dealer ∈ D → l ∈ es[k]!.misfits → k < n → F.1 = false) ∧ (es[k]!.dealer ∈ F.2.1 → es[k]!.dealer = l) := fun n hn => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨a, b, c, d, f⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range n).foldl (turn O g j l D w) (true, [], es) = F at a b c d f
      unfold turn
      dsimp only
      rw [b n (.inl le_rfl)]
      split_ifs with c1 c2
      · have nk : n ≠ k := fun e => h (e ▸ c1.2.2) (e ▸ c2)
        refine ⟨by rw [List.length_set, a], fun p hp => ?_, nofun, fun e m lt => absurd (c1.1.symm.trans (d e m (by omega))) nofun,
          fun mem => ?_⟩
        · rw [set_get _ _ _ (by omega), if_neg (by omega), b p (by omega)]
        · exact (List.mem_append.1 mem).elim f fun s => absurd (dealer_inj ne hk hn (mem_blamed.1 s).2.symm) nk.symm
      · exact ⟨a, fun p hp => b p (by omega), fun _ => List.mem_append_right _ List.mem_cons_self, fun _ _ _ => rfl,
          fun mem => (List.mem_append.1 mem).elim f List.mem_singleton.1⟩
      · refine ⟨a, fun p hp => b p (by omega), c, fun e m lt => ?_, f⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
        · exact d e m lt
        · exact Bool.eq_false_iff.2 fun t => c1 ⟨t, e, m⟩
  obtain ⟨-, b, c, d, f⟩ := main _ le_rfl
  exact ⟨b k (.inr rfl), fun e m => c (d e m hk), f⟩
theorem settle_false (ne : (es.map (·.dealer)).Nodup) (hl : l ∈ g.s.parties) (nd : D.Nodup)
    (len : w.length = j.counted.dealt.shape.showingLen g * D.length) {k m : ℕ} (hk : k < es.length) (hm : m < D.length)
    (e : es[k]!.dealer = D[m]!) (mis : l ∈ es[k]!.misfits)
    (h : ¬ j.Stands O g k l (cut w (j.counted.dealt.shape.showingLen g * m) (j.counted.dealt.shape.showingLen g))) :
    let r := j.settle O g es l D w
    l ∈ r.1.counted.dealt.named ∧ r.2[k]! = es[k]! ∧ (D[m]! ∈ r.1.counted.dealt.named → D[m]! ∈ j.counted.dealt.named ∨ D[m]! = l) := by
  obtain ⟨a, b, c⟩ := turns_false (O := O) (g := g) (j := j) (l := l) (D := D) (w := w) ne hk fun _ => by rwa [e, last_place nd hm]
  simp only [settle_eq, if_neg (not_or.2 ⟨not_not.2 hl, not_not.2 len⟩)]
  exact ⟨mem_notes.2 (.inr (b (e ▸ Laying.pick_mem hm) mis)), a, fun s => (mem_notes.1 s).imp_right fun s => e ▸ c (e ▸ s)⟩
theorem settle_keeps (ne : (es.map (·.dealer)).Nodup) {k : ℕ} (hk : k < es.length)
    (h : l ∈ es[k]!.misfits → ∀ part, part <:+: w → ¬ j.Stands O g k l part) : let r := j.settle O g es l D w
    r.2[k]! = es[k]! ∧ (es[k]!.dealer ∈ r.1.counted.dealt.named → es[k]!.dealer ∈ j.counted.dealt.named ∨ es[k]!.dealer = l) := by
  obtain ⟨a, -, c⟩ := turns_false (O := O) (g := g) (j := j) (l := l) (D := D) (w := w) ne hk fun m =>
    h m _ ((List.take_prefix ..).isInfix.trans (List.drop_suffix ..).isInfix)
  rw [settle_eq]
  split
  · exact ⟨rfl, .inl⟩
  · exact ⟨a, fun s => (mem_notes.1 s).imp_right c⟩

/-- The showing of l is heard for the dealer at place k, and stands. -/
def Hit (O : Oracles) (g : Group) (j : Judging) (es : List Examined) (l : ℕ) (D : List ℕ) (w : Bytes) (k : ℕ) : Prop :=
  let n := j.counted.dealt.shape.showingLen g
  es[k]!.dealer ∈ D ∧ l ∈ es[k]!.misfits ∧ j.Stands O g k l (cut w (n * (D.length - 1 - D.reverse.idxOf es[k]!.dealer)) n)
theorem settle_any (j : Judging) (es : List Examined) (l : ℕ) (D : List ℕ) (w : Bytes) : let r := j.settle O g es l D w
    ∃ more, r.1 = { j with counted := j.counted.noted more } ∧ r.2.length = es.length ∧
      (∀ p ∈ more, (p = l ∧ ∃ k < es.length, l ∈ es[k]!.misfits) ∨ ∃ k < es.length, w.length = j.counted.dealt.shape.showingLen g * D.length ∧ Hit O g j es l D w k ∧
        j.Fixed g es[k]! ∧ es[k]!.dealer = p) ∧
      ∀ k : ℕ, r.2[k]! = es[k]! ∨ (w.length = j.counted.dealt.shape.showingLen g * D.length ∧ Hit O g j es l D w k) ∧
        r.2[k]! = { es[k]! with passes := false } := by
  have main : ∀ n ≤ es.length, let F := (List.range n).foldl (turn O g j l D w) (true, [], es)
      F.2.2.length = es.length ∧ (∀ p ∈ F.2.1, (p = l ∧ ∃ k < es.length, l ∈ es[k]!.misfits) ∨ ∃ k < n, Hit O g j es l D w k ∧ j.Fixed g es[k]! ∧ es[k]!.dealer = p) ∧
        ∀ k : ℕ, F.2.2[k]! = es[k]! ∨ k < n ∧ Hit O g j es l D w k ∧ F.2.2[k]! = { es[k]! with passes := false } := fun n hn => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨a, b, d⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range n).foldl (turn O g j l D w) (true, [], es) = F at a b d
      have here : F.2.2[n]! = es[n]! := (d n).resolve_right fun e => Nat.lt_irrefl _ e.1
      have b' : ∀ p ∈ F.2.1, (p = l ∧ ∃ k < es.length, l ∈ es[k]!.misfits) ∨ ∃ k < n + 1, Hit O g j es l D w k ∧ j.Fixed g es[k]! ∧ es[k]!.dealer = p := fun p hp =>
        (b p hp).imp_right fun ⟨k, hk, e⟩ => ⟨k, by omega, e⟩
      have d' : ∀ k : ℕ, F.2.2[k]! = es[k]! ∨ k < n + 1 ∧ Hit O g j es l D w k ∧ F.2.2[k]! = { es[k]! with passes := false } := fun k =>
        (d k).imp_right fun e => ⟨by omega, e.2⟩
      unfold turn
      dsimp only
      rw [here]
      split_ifs with c1 c2
      · have hit : Hit O g j es l D w n := ⟨c1.2.1, c1.2.2, c2⟩
        refine ⟨by rw [List.length_set, a], fun p hp => (List.mem_append.1 hp).elim (b' p) fun s =>
          .inr ⟨n, Nat.lt_succ_self _, hit, mem_blamed.1 s⟩, fun k => ?_⟩
        rw [set_get _ _ _ (by omega)]
        split
        · subst k; exact .inr ⟨Nat.lt_succ_self _, hit, rfl⟩
        · exact d' k
      · exact ⟨a, fun p hp => (List.mem_append.1 hp).elim (b' p) fun s => .inl ⟨List.mem_singleton.1 s, n, hn, c1.2.2⟩, d'⟩
      · exact ⟨a, b', d'⟩
  obtain ⟨a, b, d⟩ := main _ le_rfl
  intro r
  simp only [r, settle_eq]
  split
  · exact ⟨[], rfl, rfl, nofun, fun _ => .inl rfl⟩
  · have len := not_not.1 (not_or.1 ‹_›).2
    exact ⟨_, rfl, a, fun p hp => (b p hp).imp_right fun ⟨k, hk, e⟩ => ⟨k, hk, len, e⟩, fun k => (d k).imp_right fun e => ⟨⟨len, e.2.1⟩, e.2.2⟩⟩
theorem settle_spares (ne : (es.map (·.dealer)).Nodup) {k : ℕ} (hk : k < es.length) (h : ¬ j.Fixed g es[k]!)
    (m : es[k]!.dealer ∈ (j.settle O g es l D w).1.counted.dealt.named) : es[k]!.dealer ∈ j.counted.dealt.named ∨ es[k]!.dealer = l := by
  obtain ⟨T, e₁, -, e₃, -⟩ := settle_any (O := O) (g := g) j es l D w
  rw [e₁] at m
  exact (mem_notes.1 m).imp_right fun m => (e₃ _ m).elim (·.1) fun ⟨a, ha, _, _, firm, ed⟩ => absurd (dealer_inj ne ha hk ed ▸ firm) h
theorem misfit_sends {k : ℕ} (h : l ∈ (j.examine O g k).misfits) : l ∈ j.senders := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  exact Laying.pick_mem (List.mem_range.1 (List.mem_of_mem_filter ha))

theorem catches {k m : ℕ} : let c := j.counted; let sh := c.dealt.shape; let i := c.dealers[k]!; let spare := c.sorted[i - 1]!.spare
    m < spare.length → let a := spare[m]!; let lot := form O g sh c.dealt.sid i a (seedBytes (cut j.seeds (sh.opened * k + 17 * m) 17))
      lot.body ≠ c.body g i a ∨ a < sh.keyLots ∧ cut (c.digests g i) (64 * a) 64 ≠ lot.digest → let e := j.examine O g k
        e.caught = true ∧ e.passes = false ∧ ∀ es, e ∈ es → i ∈ j.named es := by
  intro c sh i spare hm a lot bad e
  have caught : e.caught = true := decide_eq_true fun good =>
    have := good m (List.mem_range.2 hm); bad.elim (· this.1) fun b => b.2 (this.2 b.1).1
  refine ⟨caught, decide_eq_false fun p => of_decide_eq_true caught p.1, fun es he => mem_notes.2 (.inr ?_)⟩
  exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, caught⟩, rfl⟩
theorem planned {seed : Bytes} {p} (e : j.plan O g es seed = .ok p) : Planned j es p.1 := by
  unfold Judging.plan at e
  dsimp only at e
  split at e <;> cases e
  exact ⟨Refine.RangeKeys.shuffled_perm _ _ le_rfl, rfl⟩

end Refine.Freshet.Prepare.Blame
