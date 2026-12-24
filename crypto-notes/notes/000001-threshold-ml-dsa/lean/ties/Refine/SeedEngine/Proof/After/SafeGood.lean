import Refine.SeedEngine.Proof.After.SafeReply
/-! # A run after the message: the invariant, and the needs that it meets -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.SafeRun
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {m m' : Mem}

/-- What is there after d replies, c tests and s messages. -/
structure Mems (P : Plan) (m : Mem) (d c s : ℕ) : Prop where
  wires : ∀ w, Stays P w → (node P w).op = .Given ∧ (node P w).ready.val < c ∨ (node P w).op = .Shown ∧ (node P w).ready.val ≤ d →
    (m.points w).There
  masks : ∀ w, IsMask P w → Lives P w s → (∀ t ∈ P.steps.val, t.mask.map (·.val) = some w → d < t.round.val) →
    Shape (node P w).ring (m.points w)
  publics : ∀ p < P.steps.val.length, (step P p).round.val ≤ d → Stored (step P p) → ∀ u ∈ (step P p).public, (m.publics u.val).There
  bits : Bits P m
  stars : m.stars = []
/-- The sums of bits are formed, or wait for a round from c on. -/
def Waits (P : Plan) (m : Mem) (wait : List (List ℕ)) (d c : ℕ) : Prop :=
  (∀ l ∈ wait, ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op) ∧ ∀ w, Stays P w → Local (node P w).op →
    (m.points w).There ∨ c ≤ max (node P w).ready.val d ∧ w ∈ wait[max (node P w).ready.val d]!
def key (a : Pending) : ℕ × ℕ := (a.check, a.ring)
def Lex (u v : ℕ × ℕ) : Prop := u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)
def IsRing (P : Plan) (z : ℕ × ℕ) : Prop := z.1 < P.checks.val.length ∧ z.2 < (checkOf P z.1).folds.val.length
/-- The claims that are due are those in In, in order, and have passed the levels up to round d. -/
structure Due (P : Plan) (l : List Pending) (d : ℕ) (In : ℕ × ℕ → Prop) : Prop where
  sorted : (l.map key).Pairwise Lex
  keys : ∀ z, z ∈ l.map key ↔ IsRing P z ∧ In z
  level : ∀ a ∈ l, a.level = min (d - (a.folds P).weighed.val) (a.folds P).blocks.val.length
/-- Weighed in one of c tests, and not judged in one of s messages. -/
def Open (P : Plan) (c s : ℕ) (z : ℕ × ℕ) : Prop := (foldsAt P z.1 z.2).weighed.val < c ∧ s < (checkOf P z.1).verdict.val
def Core (x : Online) : Prop := Running x.plan ∧ FlowRun x.plan ∧ x.Prepares ∧ x.done ≤ rounds x.plan
structure At (x : Online) (c s : ℕ) : Prop where
  mems : Mems x.plan x.mem x.done c s
  waits : Waits x.plan x.mem x.waiting x.done c
  due : Due x.plan x.pending x.done (Open x.plan c s)
  names : ∀ r < x.plan.regions.val.length, (region x.plan r).«name».1.val < x.names.length
  coins : 1 ≤ x.done → x.coins.isSome
/-- The invariant. -/
def Good (x : Online) : Prop := Core x ∧ match x.stage with
  | .Ready => At x x.done x.done
  | .Sent => x.done < rounds x.plan ∧ At x (x.done + 1) (x.done + 1)
  | .Stopped => True
  | _ => False
theorem good_stop {x : Online} (h : Core x) : Good x.stop := ⟨h, trivial⟩
theorem good_ready {x : Online} (h : Core x) (s : x.stage = .Ready) (A : At x x.done x.done) : Good x := ⟨h, by rw [s]; exact A⟩
theorem good_ends {α : Type} {a : Online.Move α} (h : Core a.2) (g : ∀ u, a.1 = .ok u → Good a.2) : Good (Online.ends a).2 := by
  obtain ⟨_ | u, x⟩ := a
  · exact good_stop h
  · exact g u rfl

theorem Mems.grows {d c s : ℕ} (h : Mems P m d c s) (g : Grows P m m') : Mems P m' d c s :=
  ⟨fun w a b => g.points w (h.wires w a b), fun w a b c => g.masks w a (h.masks w a b c),
    fun p a b c u hu => g.publics _ (h.publics p a b c u hu), g.bits h.bits, g.stars.trans h.stars⟩
theorem Waits.more {wait d c} (h : Waits P m wait d c) (g : ∀ w, Stays P w → (m.points w).There → (m'.points w).There) :
    Waits P m' wait d c := ⟨h.1, fun w a b => (h.2 w a b).imp_left (g w a)⟩
theorem At.grows {x : Online} {c s} (h : At x c s) (g : Grows x.plan x.mem m) : At { x with mem := m } c s :=
  ⟨h.mems.grows g, h.waits.more fun w _ => g.points w, h.due, h.names, h.coins⟩
theorem Due.congr {l d In In'} (h : Due P l d In) (e : ∀ z, IsRing P z → (In z ↔ In' z)) : Due P l d In' :=
  ⟨h.sorted, fun z => (h.keys z).trans (and_congr_right (e z)), h.level⟩
theorem Due.has {l d In} (h : Due P l d In) {a} (ha : a ∈ l) : IsRing P (key a) ∧ In (key a) := (h.keys _).1 (List.mem_map_of_mem ha)
/-- After the tests of round d, all that stands by then is there. -/
theorem there {wait d s w} (M : Mems P m d (d + 1) s) (A : Waits P m wait d (d + 1)) (h : Stays P w) (r : (node P w).ready.val ≤ d) :
    (m.points w).There := by
  rcases h.2.1 with e | e | e
  · exact M.wires w h (.inl ⟨e, by omega⟩)
  · exact M.wires w h (.inr ⟨e, r⟩)
  · exact (A.2 w h e).resolve_right fun c => by omega

/-! ## Facts on checks -/
theorem check_mem {c : ℕ} (h : c < P.checks.val.length) : checkOf P c ∈ P.checks.val := by
  rw [checkOf, bang h]; exact List.getElem_mem h
theorem folds_mem {z} (h : IsRing P z) : foldsAt P z.1 z.2 ∈ (checkOf P z.1).folds.val := by
  rw [foldsAt, bang h.2]; exact List.getElem_mem h.2
theorem IsRing.inTime {z} (h : IsRing P z) (F : FlowRun P) : InTime P (checkOf P z.1) (foldsAt P z.1 z.2) :=
  (F.checks.2.2 _ (check_mem h.1)).2 _ (folds_mem h)
/-- The places of the levels and of Open. -/
structure Placed (P : Plan) (f : Folds) : Prop where
  count : f.levels.val.length = f.blocks.val.length
  level : ∀ l < f.blocks.val.length, let p := (nats f.levels.val)[l]!
    p < P.steps.val.length ∧ (step P p).kind = .Kept ∧ (step P p).round.val = f.weighed.val + 1 + l
  last : ∀ a ∈ f.last, a.2.val < P.steps.val.length ∧ (step P a.2.val).kind = .Open ∧
    f.weighed.val + f.blocks.val.length < (step P a.2.val).round.val
theorem placed_of {R : Type} [CommRing R] {C : Check.Checks R} {f} (h : Check.FoldsOk C P f) : Placed P f := by
  refine ⟨h.levels.1, fun l hl => let ⟨a, b⟩ := h.levels.2.2 l hl; ⟨a.1, a.2.1, b⟩, fun a ha => ?_⟩
  have := h.last
  rw [show f.last = some a from ha] at this
  exact ⟨this.2.2.1.1, this.2.2.1.2.1, this.2.2.2⟩
theorem IsRing.placed {z} (h : IsRing P z) (R : Running P) : Placed P (foldsAt P z.1 z.2) := by
  have m := folds_mem h
  have := R.check.2 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, check_mem h.1, m⟩))
  have r := (R.plain.1.rings.1 _ (check_mem h.1)).subset (List.mem_map_of_mem m)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at r
  rcases r with r | r | r <;> rw [r] at this <;> exact placed_of this
theorem Due.short {l d In} (h : Due P l d In) (R : Running P) (F : FlowRun P) : l.length + 1 < cap := by
  have small {z} (hz : z ∈ l.map key) : z.1 < P.checks.val.length ∧ z.2 < 3 :=
    let a := ((h.keys z).1 hz).1; ⟨a.1, a.2.trans_le (R.checks _ (check_mem a.1)).1⟩
  have nd : ((l.map key).map fun z => 3 * z.1 + z.2).Pairwise (· < ·) :=
    List.pairwise_map.2 (h.sorted.imp_of_mem fun a b c => by have := small a; have := small b; rcases c with c | c <;> omega)
  have := (List.subperm_of_subset (nd.imp Nat.ne_of_lt) (l₂ := List.range (3 * P.checks.val.length)) fun n hn => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hn
    have := small hz
    simp; omega).length_le
  have := F.checks.1
  simp only [List.length_map, List.length_range] at *
  rw [cap_eq]; omega
theorem verdict_none {r : ℕ} (h : verdictIn P r = none) {c} (hc : c < P.checks.val.length) : (checkOf P c).verdict.val ≠ r := by
  rw [verdictIn, List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at h
  simpa using h c (List.mem_range.2 hc)
theorem verdict_some (F : FlowRun P) {r c : ℕ} (h : verdictIn P r = some c) : c < P.checks.val.length ∧ (checkOf P c).verdict.val = r ∧
    ∀ c' < P.checks.val.length, (checkOf P c').verdict.val = r → c' = c := by
  have := List.mem_of_getLast? h
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at this
  refine ⟨this.1, this.2, fun c' hc e => ?_⟩
  have := (List.Nodup.getElem_inj_iff F.checks.2.1 (i := c') (j := c) (hi := by simpa using hc) (hj := by simpa using this.1)).1 (by
    simp only [List.getElem_map]
    refine UScalar.eq_of_val_eq ?_
    rw [← bang hc, ← bang this.1]
    exact e.trans this.2.symm)
  exact this

/-! ## What the rows and levels read -/
section
variable {wait d s} (M : Mems P m d (d + 1) s) (A : Waits P m wait d (d + 1)) (R : Running P) (F : FlowRun P) {z} (h : IsRing P z)
include M A F h
theorem row_there (t : (foldsAt P z.1 z.2).weighed.val ≤ d) {i} (hi : i ∈ Check.order (foldsAt P z.1 z.2)) {w} (hw : w ∈ rowWires (line P i)) :
    (m.points w).There :=
  let a := ((h.inTime F).rows i hi).1 w hw; there M A a.1 (a.2.trans t)
theorem groups_there (t : (foldsAt P z.1 z.2).weighed.val ≤ d) (l : ℕ) : Check.GroupsThere P (foldsAt P z.1 z.2) m l := by
  rintro - w ⟨i, hi, p, hp, e⟩
  refine row_there M A F h t (List.mem_append_left _ hi) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨p, hp, ?_⟩))))
  rcases e with rfl | rfl <;> simp
end
theorem open_there {d c s} (M : Mems P m d c s) (hp : Framed P) {p} (hp' : p < P.steps.val.length) (k : (step P p).kind = .Open)
    (r : (step P p).round.val ≤ d) : ∃ u ∈ (step P p).public, (m.publics u.val).There := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S⟩ := hp.steps p hp'
  rw [k] at S
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 S.1.2.2
  exact ⟨u, hu, M.publics p hp' r (fun c => by simp [S.1.1] at c) u hu⟩
theorem rows_there {wait d} (M : Mems P m d (d + 1) d) (A : Waits P m wait d (d + 1)) (R : Running P) (F : FlowRun P) {z} (h : IsRing P z)
    (t : (foldsAt P z.1 z.2).weighed.val = d) : Check.RowsThere P (foldsAt P z.1 z.2) m := by
  have T := h.inTime F
  have row {i} (hi) {w} (hw) := row_there M A F h t.le (i := i) hi (w := w) hw
  refine ⟨fun i hi => ⟨fun w hw => row hi (List.mem_append_left _ hw), fun a ha => row hi ?_, fun u hu => ?_⟩, fun a ha => ?_,
    fun i _ e he => by simp [M.stars] at he, fun i hi => ⟨fun a ha => row hi ?_, fun d hd => ⟨row hi ?_, row hi ?_⟩⟩⟩
  · exact List.mem_append_right _ (List.mem_map_of_mem (by simp [show _ = some a from ha]))
  · obtain ⟨s, hs, k, e, r⟩ := (T.rows i hi).2 u hu
    obtain ⟨p, hp, rfl⟩ := exists_step hs
    obtain ⟨u', e', th⟩ := open_there M R.plain.1 hp k (t ▸ r)
    rwa [Option.mem_unique e' e] at th
  · obtain ⟨a1, a2, a3, -⟩ := T.last a ha
    refine (M.masks _ a1 (t ▸ a2) fun s hs e => absurd ?_ (a3 s hs)).there
    obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 e
    exact UScalar.eq_of_val_eq e ▸ hb
  · exact List.mem_append_right _ (List.mem_map_of_mem (by simp [ha]))
  all_goals exact List.mem_append_right _ (List.mem_map_of_mem (by simp [show _ = some d from hd]))

end Refine.SeedEngine.Batch.Proof.SafeRun
