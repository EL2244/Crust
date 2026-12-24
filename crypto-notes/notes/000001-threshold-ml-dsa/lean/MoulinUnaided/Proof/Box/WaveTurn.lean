import MoulinUnaided.Proof.Box.WaveRows
import MoulinUnaided.Proof.Box.WaveStep
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Waves
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal)
variable {G : Setup} {O : Table} {K : Known} {v : Noise} {u : Run G} {a : Request G} {ω : Tn → Local}

def digitErr (K : Known) (a : Request G) (y : Tn → Fin 256 → F) (i : Tn) : Fin 256 → F :=
  fun g => elem (unflat (a.dw i + (K.note i).mw + K.packed a.A i) g) - y i g
def Summed (old new : Local) (e : Fin 256 → F) : Prop := new.gate = old.gate ∧ new.cell = old.cell ∧
  new.cover = old.cover ∧ new.veil = old.veil ∧ (if e = 0 then 0 else new.spare) = ∑ g, old.digit g * e g
theorem base_tie {ι : Type} [Fintype ι] (x : Row ι Fp) (co : ι → F) (c0 : F) :
    (x.line co c0).base = ((⟨x.tie, 0, 0, 0⟩ : Row ι Fp).line co c0).base :=
  (line_base ..).trans (line_base ⟨x.tie, 0, 0, 0⟩ ..).symm
theorem next_lift (hg : Gates) (row : u.row = K.row) (hd : a.d.v = K.t.d.v) {ts : Tn → Option Ready} {y} {b : Request G}
    (hW : b.W = y) (hw : b.dw = a.dw) (hA : b.A = a.A) (i : Tn)
    (hω : (ts i).isSome → Summed (v.try i) (ω i) (digitErr K a y i)) :
    nextOf u (K.wave v a) y (fun i => (ts i).map (K.ready v a.A i)) b.picks i =
      (nextOf u a y ts b.picks i).map (K.gated (v.setTry ω) i b) := by
  simp only [nextOf]
  cases ht : ts i with
  | none => rfl
  | some t => cases hp : b.picks i with
    | none => rfl
    | some ch =>
      obtain ⟨e1, e2, e3, e4, e5⟩ := hω (ht ▸ rfl)
      have gv : K.gvOn i b = K.gv i ch := by rw [Known.gvOn, hp]; rfl
      have tw : K.TrueW i b ↔ digitErr K a y i = 0 := by rw [Known.TrueW, hW, hw, hA]; exact flat_iff ..
      simp only [Option.map_some, Option.bind_some, Known.gated, gv, tw, row]
      refine congrArg some (congr (congr (congr (congr (congrArg Tested.mk ?_) ?_) ?_) ?_) rfl)
      · refine Eq.trans (sum_congr rfl fun g _ => sigma_digit _ _ _ (a.dw i) _ _ g) ?_
        rw [sum_add_distrib, add_comm (K.packed a.A i), ← add_assoc]
        exact congrArg _ e5.symm
      · exact (gate_plus hg K (row ▸ (G.cls u.home).divides) _ i ch _ hd).trans (congrArg _ e1.symm)
      · exact congrArg (t.rows.cell.plus _) e2.symm
      · exact congrArg₂ (covers t.rows.cover) e4.symm e3.symm
theorem sent_lift (row : u.row = K.row) {ts : Tn → Option Ready} {y} {b : Request G} (hd : b.d = a.d) (i : Tn)
    (tie : ∀ t ∈ ts i, (K.note i).tie = t.rows.test.tie) (least : Prop) :
    ((nextOf u a y ts b.picks i).map (K.gated v i b)).map (·.test.sent least) =
      ((nextOf u a y ts b.picks i).map (·.test.sent least)).map
        (· + inF3 (K.gvOn i b) - (testLine ⟨(K.note i).tie, 0, 0, 0⟩ K.row ((b.picks i).getD 0) b.d.v).base) := by
  simp only [nextOf]
  cases ht : ts i with
  | none => rfl
  | some t => cases hp : b.picks i with
    | none => rfl
    | some ch =>
      simp only [Option.map_some, Option.bind_some, Option.getD_some, Known.gated, tie t ht, row, hd, testLine, Line.put,
        Line.sent, ← base_tie]
      exact congrArg some (by ring)
theorem two_lift (hg : Gates) (row : u.row = K.row) (hd : a.d.v = K.t.d.v) {ts : Tn → Option Ready} (h3 : a.out3 = none)
    (h4 : a.out4 = none) (tie : ∀ i, ∀ t ∈ ts i, (K.note i).tie = t.rows.test.tie) {y}
    (hω : ∀ i, (ts i).isSome → Summed (v.try i) (ω i) (digitErr K a y i)) :
    afterTwo O u (K.wave v a) y (fun i => (ts i).map (K.ready v a.A i)) = lift K (v.setTry ω) (afterTwo O u a y ts) := by
  have picks : picksOf O u (K.wave v a) y (fun i => (ts i).map (K.ready v a.A i)) = picksOf O u a y ts := funext fun i => by
    simp only [picksOf]; cases ts i <;> rfl
  have next (b : Request G) (hp : b.picks = picksOf O u a y ts) (hW : b.W = y) (hw : b.dw = a.dw) (hA : b.A = a.A) :
      nextOf u (K.wave v a) y (fun i => (ts i).map (K.ready v a.A i)) (picksOf O u a y ts) =
        fun i => (nextOf u a y ts (picksOf O u a y ts) i).map (K.gated (v.setTry ω) i b) :=
    hp ▸ funext fun i => next_lift hg row hd hW hw hA i (hω i)
  have none_iff : (∀ i, nextOf u (K.wave v a) y (fun i => (ts i).map (K.ready v a.A i)) (picksOf O u a y ts) i = none) ↔
      ∀ i, nextOf u a y ts (picksOf O u a y ts) i = none := by
    simp only [next { a with picks := picksOf O u a y ts, W := y } rfl rfl rfl rfl, Option.map_eq_none_iff]
  simp only [afterTwo, picks, none_iff]
  split_ifs with h
  · refine congrArg (fun x => (Msg.quiet, x, false)) (wave_ext rfl rfl rfl rfl ?_ ?_ (out4_none K v _ h4 h4))
    · simp only [Known.wave]
    · simp only [Known.wave, h3, Option.map_none]
  · refine congrArg (fun x => (Msg.quiet, x, true)) (wave_ext rfl rfl rfl ?_ ?_ ?_ (out4_none K v _ h4 h4))
    · exact congrArg Attempts.three (next _ rfl rfl rfl rfl)
    · simp only [Known.wave]
    · refine congrArg (fun x => some (Item.two y :: a.seen, x)) (funext fun i => ?_)
      let x := nextOf u a y ts (picksOf O u a y ts)
      let b : Request G := { a with
        seen := .two y :: a.seen, picks := picksOf O u a y ts, W := y, attempts := .three x
        out3 := (.two y :: a.seen, fun i => (x i).map (·.test.sent (Least u.parties a.party))) }
      exact (congrArg (Option.map _) (congrFun (next b rfl rfl rfl rfl) i)).trans (sent_lift (b := b) row rfl i (tie i) _)

def Joined (K : Known) (a : Request G) (y : Tn → F) (i : Tn) (old new : Local) : Prop := new.cover = old.cover ∧
  new.veil = old.veil ∧ (if K.Clean i { a with testVal := y } then 0 else new.spare) = (if K.TrueW i a then 0 else old.spare) +
    old.gate * (inF3 (K.gvOn i a) - y i) + old.cell * if Accepts K.row (coords (y i) 0) (K.τ i).gr then 0 else -1
theorem clean_gv (y : Tn → F) (i : Tn) : K.Clean i { a with testVal := y } ↔
    K.TrueW i a ∧ y i = inF3 (K.gvOn i a) ∧ Accepts K.row (K.gvOn i a) (K.τ i).gr := by
  have same : Same a { a with testVal := y } := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [Known.Clean, same.trueW, same.gvOn]
theorem plus_unmasked {ι : Type} (x : Row ι Fp) (z : ι → Fp) (k : F) :
    (x.unmasked.plus z k).unmasked = (x.plus z k).unmasked := rfl
theorem covers_unmasked (x : Fin 429 → Row Unit Fp) (vl : F) (k : Fin 429 → F) (g : Fin 429) :
    (covers (fun g => (x g).unmasked) vl k g).unmasked = (covers x vl k g).unmasked := plus_unmasked ..
theorem covered_three {b : Request G} (hb : b.out4 ≠ none) {i : Tn} (e1 : (ω i).cover = Local.cover (v.try i))
    (e2 : (ω i).veil = Local.veil (v.try i)) (t : Tested) :
    (⟨fun g => ((K.gated v i a t).cover g).unmasked, (K.gated v i a t).y1⟩ : Covered) =
      K.covered (v.setTry ω) i b ⟨fun g => (t.cover g).unmasked, t.y1⟩ := by
  simp only [Known.gated, Known.covered, hb, false_and, if_false, covers_unmasked]
  exact congrArg₂ (fun vl k => Covered.mk (fun g => (covers t.cover vl k g).unmasked) _) e2.symm e1.symm
theorem out4_three (hc : Cells) (hv : Covers) {y : Tn → F} {i : Tn} (h : Joined K a y i (v.try i) (ω i)) {t : Tested}
    (untie : Untie t.cover) : let t' := K.gated v i a t
    t'.σ + t'.test.sigma (y i) + (cellLine t'.cell K.row (coords (y i) 0)).sigma 0 - phi t'.cover =
      t.σ + t.test.sigma (y i) + (cellLine t.cell K.row (coords (y i) 0)).sigma 0 - phi t.cover +
        (if K.Clean i { a with testVal := y } then 0 else (ω i).spare) - (ω i).veil := by
  simp only [Known.gated, sigma_line, sigma_cell hc, veil_covers hv untie, h.2.1, h.2.2]
  ring
theorem three_lift (hc : Cells) (hv : Covers) (row : u.row = K.row) {ts : Tn → Option Tested}
    (untie : ∀ i, ∀ t ∈ ts i, Untie t.cover) {y} (hω : ∀ i, (ts i).isSome → Joined K a y i (v.try i) (ω i)) :
    afterThree u (K.wave v a) y (fun i => (ts i).map (K.gated v i a)) = lift K (v.setTry ω) (afterThree u a y ts) := by
  have same : Same a (afterThree u a y ts).2.1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine congrArg (fun x => (Msg.quiet, x, true))
    (wave_ext rfl rfl rfl ?_ (same.out2 K v _ rfl) (same.out3 K v _ rfl) ?_)
  · refine congrArg Attempts.four (funext fun i => ?_)
    cases ht : ts i with
    | none => simp only [ht, Option.map_none]
    | some t =>
      simp only [ht, Option.map_some]
      exact congrArg some (covered_three (Option.some_ne_none _) (hω i (ht ▸ rfl)).1 (hω i (ht ▸ rfl)).2.1 t)
  · have clean (i) : K.Clean i (afterThree u a y ts).2.1 = K.Clean i { a with testVal := y } :=
      Same.clean (a := { a with testVal := y }) ⟨rfl, rfl, rfl, rfl, rfl⟩ K i rfl
    refine congrArg (fun x => some (Item.three y :: a.seen, x)) (funext fun i => ?_)
    rw [clean]
    cases ht : ts i with
    | none => simp only [ht, Option.map_none]
    | some t =>
      simp only [ht, Option.map_some, row]
      refine congrArg some ((out4_three hc hv (hω i (ht ▸ rfl)) (untie i t ht)).trans ?_)
      simp only [afterThree, true_and]
      rfl

variable {D : Duo G} {c : ℕ} {P : Finset (Party G)} {key : StoredShare}
theorem judged_play (h : Led D c a P key) {x : Item G} (hx : ¬ ∃ y ts, x = .four y ∧ a.attempts = .four ts) :
    Sim.judged D.Valid (.turn c x) D.1 = D.1.play (.turn c x) := by
  simp only [Sim.judged, h.led]
  split
  · next e => cases e; exact (hx ⟨_, _, rfl, rfl⟩).elim
  · rfl
theorem couples_two (hg : Gates) (f : D.Facts O) (h : Led D c a P key) {ts} (ht : a.attempts = .two ts) (y) :
    Couples O D (.turn c (.two y)) := by
  let e := digitErr (D.known O 0 a.run (.batch P key)) a y
  refine couples_turn f h (judged_play h (by simp)) (o := afterTwo O (.batch P key) a y ts) (by simp only [turnAt, ht])
    (φ := fun i => if i ∈ a.took ∧ e i ≠ 0 then onDigits (e i) else keep) (fun i => ?_)
    (fun i hi => if_neg fun h => hi h.1) fun n w => ?_
  · split_ifs with hi
    exacts [carries_onDigits hi.2, carries_keep]
  · have w := h.waved f n
    obtain ⟨h3, h4, hs⟩ := w.two ts ht
    intro K v
    simp only [turnAt, show (K.wave v a).attempts = .two fun i => (ts i).map (K.ready v a.A i) by simp only [Known.wave, ht]]
    refine congrArg some (two_lift hg rfl w.d h3 h4 (fun i t hi => ((hs i).2 t hi).1) fun i hi => ?_)
    show Summed _ _ (e i)
    by_cases he : e i = 0
    · simp only [moved, he, ne_eq, not_true, and_false, if_false]
      exact ⟨rfl, rfl, rfl, rfl, by simp⟩
    · simp only [moved, he, ne_eq, not_false_iff, (hs i).1.1 hi, and_self, if_true]
      exact ⟨rfl, rfl, rfl, rfl, if_neg he⟩
theorem couples_three (hc : Cells) (hv : Covers) (f : D.Facts O) (h : Led D c a P key) {ts} (ht : a.attempts = .three ts) (y) :
    Couples O D (.turn c (.three y)) := by
  let K := D.known O 0 a.run (.batch P key)
  refine couples_turn f h (judged_play h (by simp)) (o := afterThree (.batch P key) a y ts) (by simp only [turnAt, ht])
    (φ := fun i => if i ∈ a.took ∧ ¬ K.Clean i { a with testVal := y } then onGate (if K.TrueW i a then 0 else 1)
      (inF3 (K.gvOn i a) - y i) (if Accepts K.row (coords (y i) 0) (K.τ i).gr then 0 else -1) else keep) (fun i => ?_)
    (fun i hi => if_neg fun h => hi h.1) fun n w => ?_
  · by_cases hi : i ∈ a.took ∧ ¬ K.Clean i { a with testVal := y }
    · rw [if_pos hi]
      refine carries_onGate ?_
      by_contra hn
      simp only [not_or, not_not, ite_eq_left_iff, one_ne_zero, imp_false, sub_eq_zero, neg_eq_zero] at hn
      exact hi.2 ((clean_gv y i).2 ⟨hn.1, hn.2.1.symm, by simpa only [← hn.2.1, vals_inF3] using hn.2.2⟩)
    · rw [if_neg hi]; exact carries_keep
  · have w := h.waved f n
    obtain ⟨-, hs⟩ := w.three ts ht
    intro K' v
    simp only [turnAt, show (K'.wave v a).attempts = .three fun i => (ts i).map (K'.gated v i a) by simp only [Known.wave, ht]]
    refine congrArg some (three_lift hc hv rfl (fun i t hi => (hs i t hi).1) fun i hi => ?_)
    show Joined K a y i _ _
    by_cases he : K.Clean i { a with testVal := y }
    · simp only [moved, he, not_true, and_false, if_false]
      refine ⟨rfl, rfl, ?_⟩
      obtain ⟨e1, e2, e3⟩ := (clean_gv y i).1 he
      rw [if_pos he, if_pos e1, e2, vals_inF3, if_pos e3]
      simp
    · simp only [moved, he, not_false_iff, (w.late i (ht ▸ hi)).1, and_self, if_true]
      refine ⟨rfl, rfl, (if_neg he).trans ?_⟩
      simp only [onGate, mul_ite, mul_zero, mul_one]
end MoulinUnaided.Box.Waves
