-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.Delta`.
import MoulinHelped.Adaptive.Static.Proof.Redraw.Slide
open Common MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}

theorem flat_high (v : Pair) {k : ℕ} (h : 2816 ≤ k) : flat v k = 0 := by
  rw [flat, if_neg (by omega), nth_eq, dif_neg (by omega)]
def Task.spares (t : Task G) : ℕ := if t.attempts = 0 then 2741 else t.macCount.2
theorem spares_le (hG : G.Ok) {t : Task G} (ht : t.Ok) : t.spares ≤ 2 ^ 16 := by
  have h1 := Task.keepers_le hG ht
  have h2 := tries_le ht
  have h3 : (8 + 8 * #t.signers) * t.attempts ≤ (8 + 8 * 128) * 32 := Nat.mul_le_mul (by omega) h2
  unfold Task.spares Task.macCount
  split_ifs <;> omega
theorem Plan.Fits.spares {P : Plan} {t : Task G} (h : P.Fits t) : 5632 * t.attempts + t.spares ≤ P.keptModQ := by
  have p := h.parts
  unfold Task.spares
  split_ifs with K
  · have := p.2.2.2.1 K; omega
  · exact p.2.2.2.2 K
namespace Scene
section
variable (X : Scene G) (y : Course) (ω : Draw G) (x : Fresh) (u : Spare) (e : Party G → Fin 32 → Pair)
def newY (c : ℕ) : Pair := rounded X.d.task (fun g => X.P.additiveShare X.d.task X.h (X.holds ω X.h) (2816 * c + g) +
  (X.merge ω x true (2816 * c + g) - X.tot ω true (2816 * c + g))) (X.lone ω e c)
def plainMove : Vals := ofP fun n => if n < X.P.signs + X.P.masks then X.merge ω x false n - X.tot ω false n else
  flatten (X.P.change (X.tot ω) y.seen y.r₀.1 y.r₁ y.r₂ (X.merge ω x)) (n - (X.P.signs + X.P.masks))
def keptMove : Vals := fun n => (X.merge ω x true n - X.tot ω true n,
  if n < 5632 * X.d.task.attempts then (flat (X.newY ω x e (n / 2816)) (n % 2816) : ℤ) -
    (flat (X.P.roundedShare X.d.task X.h (X.holds ω X.h) (n / 2816)) (n % 2816) : ℤ)
  else if n < 5632 * X.d.task.attempts + X.d.task.spares then nth u (n - 5632 * X.d.task.attempts) - (X.dealt ω true n).2 else 0)
def move (b : Bool) : Vals := blinded (X.body b) y.r₀ (if b then X.keptMove ω x u e else X.plainMove y ω x)
def backX : Fresh := fun b n => if X.P.Free X.d b n then X.tot ω b n else x b n
def backU : Spare := fun k => if k.val < X.d.task.spares then (X.dealt ω true (5632 * X.d.task.attempts + k)).2 else u k
end
variable {X : Scene G} {y : Course} {ω ω' : Draw G} {x : Fresh} {u : Spare} {e : Party G → Fin 32 → Pair} {π : Table G}
variable (hG : G.Ok) (hX : X.Ended) (hn : X.d.task.receivers = ∅) (hy : X.Ran y)
include hX hn in
theorem count_eq : X.P.count X.d.task true = (X.P.kept + 8, X.P.keptModQ + 16) ∧
    X.P.count X.d.task false = (X.P.signs + X.P.masks + 8 * X.P.quads + 8, 16) := by
  have := (new_eq_empty hX.ok).1 hn
  revert this
  cases X.d.task with
  | reshare S k ρ => exact fun h => absurd rfl (h S k ρ)
  | _ => exact fun _ => ⟨rfl, Prod.ext (by simp only [Plan.count, Plan.quads, Bool.false_eq_true, if_false]; ring) rfl⟩
include hX hn in
theorem body_false : X.body false = (X.P.signs + X.P.masks + 8 * X.P.quads, 0) := by
  simp [body, (count_eq hX hn).2]
include hX hn in
theorem step_move (b : Bool) : X.step (X.move y ω x u e) b = X.move y ω x u e b := by
  have : X.P.count X.d.task b = ((X.body b).1 + 8, (X.body b).2 + 16) := by
    cases b
    · rw [body_false hX hn, (count_eq hX hn).2]
    · exact (count_eq hX hn).1
  rw [step, this, move, cut_blinded]
include hX hy in
theorem audited_plain : #(X.d.reply 3).audited = X.d.task.audits ∧ (X.d.reply 3).audited ⊆ range X.d.task.candidates := by
  rw [Task.audits_plain hX.fits.plain, Task.cands_plain hX.fits.plain]; exact hy.audited
include hX hy in
theorem live_ok : X.live.Nodup ∧ X.live.length ≤ 32 ∧ ∀ c ∈ X.live, c < 64 :=
  have := tries_le hX.ok
  ⟨lives_nodup _ _, (lives_length (audited_plain hX hy)).trans_le this, fun c hc => by
    have := (mem_lives.1 hc).1; rw [Task.cands_plain hX.fits.plain] at this; omega⟩
theorem free_top {b n} (h : X.P.Free X.d b n) : n < X.P.top b := by
  cases b
  · exact h
  · exact h.1
include hX hn in
theorem top_lt {b n} (h : n < X.P.top b) : n < 2 ^ 22 := by
  have := hX.fits.counts
  rw [(count_eq hX hn).2] at this
  cases b <;> simp only [Plan.top, Bool.false_eq_true, if_false, if_true] at h <;> omega
include hX hn in
theorem merge_backX (h : ∀ b n, n < X.P.top b → ¬ X.P.Free X.d b n → X.tot ω' b n = X.tot ω b n) :
    Agrees X.P.top (X.tot ω) (X.merge ω' (X.backX ω x)) := fun b n lt => by
  simp only [merge]
  split_ifs with f
  · rw [nth_eq, dif_pos (top_lt hX hn lt), backX, if_pos f]
  · exact h b n lt f
variable (hM : X.Moved y (X.move y ω x u e) π (X.slide ω e) ω.1 ω'.1) (hd : ω'.2 = X.newDith ω e)
include hG hX hn hM in
theorem kept_fst {n : ℕ} (h : n < X.P.kept) : (X.move y ω x u e true n).1 = X.merge ω x true n - X.tot ω true n ∧
    X.tot ω' true n = X.merge ω x true n := by
  have e : (X.move y ω x u e true n).1 = X.merge ω x true n - X.tot ω true n := blinded_fst _ _ _ h
  exact ⟨e, by rw [tot_move hG hX hn hM, step_move hX hn, e, add_sub_cancel]⟩
include hG hX hn hM in
theorem tot_top : Agrees X.P.top (X.merge ω x) (X.tot ω') := fun b n lt => by
  cases b
  · have lt' : n < X.P.signs + X.P.masks := lt
    rw [tot_move hG hX hn hM, step_move hX hn, move, blinded_fst _ _ _ (by rw [body_false hX hn]; omega)]
    simp [plainMove, ofP, lt']
  · exact (kept_fst hG hX hn hM lt).2
include hG hX hn hM in
theorem tot_fixed (b n) (lt : n < X.P.top b) (f : ¬ X.P.Free X.d b n) : X.tot ω' b n = X.tot ω b n :=
  (tot_top hG hX hn hM b n lt).trans (if_neg f)
include hG hX hn hM in
theorem merge_same (x' : Fresh) : Agrees X.P.top (X.merge ω x') (X.merge ω' x') := fun b n lt => by
  simp only [merge]
  split_ifs with f
  exacts [rfl, tot_fixed hG hX hn hM b n lt f]
include hG hX hn hy hM in
theorem changed : X.P.Changed (X.tot ω) y.seen y.r₀.1 y.r₁ y.r₂ (X.tot ω') (X.tot ω') := ⟨fun _ _ _ => rfl, fun i hi => by
  rw [(tot_top hG hX hn hM).change hy.below]
  have one (c : Fin 8) : X.tot ω' false (X.P.signs + X.P.masks + 8 * i + c) = X.tot ω false (X.P.signs + X.P.masks + 8 * i + c) +
      coords (X.P.change (X.tot ω) y.seen y.r₀.1 y.r₁ y.r₂ (X.merge ω x) i) c := by
    rw [tot_move hG hX hn hM, step_move hX hn, move, blinded_fst _ _ _ (by rw [body_false hX hn]; omega)]
    simp only [plainMove, ofP, Bool.false_eq_true, if_false, if_neg (by omega : ¬ X.P.signs + X.P.masks + 8 * i + c < X.P.signs + X.P.masks),
      flatten, show (X.P.signs + X.P.masks + 8 * i + c - (X.P.signs + X.P.masks)) / 8 = i by omega]
    rw [show Fin.ofNat 8 (X.P.signs + X.P.masks + 8 * i + c - (X.P.signs + X.P.masks)) = c from
      Fin.ext (by simp only [Fin.val_ofNat]; omega)]
  show ofCoords (fun c => X.tot ω' false _) = ofCoords (fun c => X.tot ω false _) + _
  simp only [one]
  exact (ofCoords.map_add _ _).trans (congrArg _ (coords.symm_apply_apply _))⟩
include hG hX hn in
theorem h_round : X.h ∈ X.d.task.rounders \ G.corrupt ∧ X.h ∈ X.d.task.honest :=
  have := leads_mem hG hX.ok hX.leads
  ⟨mem_sdiff.2 ⟨this.2.1, (mem_sdiff.1 this.1).2⟩, honest_eq hn ▸ this.1⟩
include hG hX hn in
theorem dith_h (ω : Draw G) (K : X.d.task.attempts ≠ 0) : (X.holds ω X.h).dither = nth (ω.2 X.h) :=
  dith_round (h_round hG hX hn).2 (mem_sdiff.1 (h_round hG hX hn).1).1 K ω
include hG hX hn hM in
theorem share_move {j : Party G} (hj : j ∈ X.d.task.rounders \ G.corrupt) {n : ℕ} (lt : n < 5632 * X.d.task.attempts) : X.P.additiveShare X.d.task j (X.holds ω' j) n =
    X.P.additiveShare X.d.task j (X.holds ω j) n + (if j = X.h then X.merge ω x true n - X.tot ω true n else 0) + (X.lean (X.slide ω e) j n).1 := by
  have p := hX.fits.parts; have c := hX.fits.counts
  rw [(round_move hG hX hn hM hj (by omega)).1, step_move hX hn, (kept_fst hG hX hn hM (by omega)).1]
include hG hX hn hM in
theorem share_h {c g : ℕ} (lt : c < 2 * X.d.task.attempts) (hg : g < 2816) : X.P.additiveShare X.d.task X.h (X.holds ω' X.h) (2816 * c + g) =
    X.P.additiveShare X.d.task X.h (X.holds ω X.h) (2816 * c + g) + (X.merge ω x true (2816 * c + g) - X.tot ω true (2816 * c + g)) +
      flat (unlift X.d.task.row (X.rise ω e c)) g := by
  rw [share_move hG hX hn hM (h_round hG hX hn).1 (by omega), if_pos rfl, lean_slide, (slid_at _ _ c hg).1, drift, if_pos rfl,
    Pi.neg_apply, neg_neg]
include hG hX hn hM hd in
theorem y_move {j : Party G} (hj : j ∈ X.d.task.rounders \ G.corrupt) {c : ℕ} (lt : c < 2 * X.d.task.attempts) : X.P.roundedShare X.d.task j (X.holds ω' j) c =
    (if j = X.h then X.newY ω x e c else X.P.roundedShare X.d.task j (X.holds ω j) c) + X.drift ω e j c := by
  have hh : j ∈ X.d.task.honest := honest_eq hn ▸ sdiff_subset_sdiff rounders_old subset_rfl hj
  rw [y_slide (cls_home hG hX.ok) hd hh (mem_sdiff.1 hj).1 (by omega) c _ fun g hg => share_move hG hX hn hM hj (by omega)]
  split_ifs with h
  · subst h; simp only [newY]
  · rw [Plan.roundedShare, dith_round hh (mem_sdiff.1 hj).1 (by omega)]; simp only [add_zero]; rfl
include hX in
theorem kept_snd {n : ℕ} (lt : n < 5632 * X.d.task.attempts) : (X.move y ω x u e true n).2 =
    (flat (X.newY ω x e (n / 2816)) (n % 2816) : ℤ) - (flat (X.P.roundedShare X.d.task X.h (X.holds ω X.h) (n / 2816)) (n % 2816) : ℤ) := by
  rw [move, blinded_snd _ _ _ (lt.trans_le hX.fits.parts.2.2.1)]
  simp only [keptMove, if_true, if_pos lt]
include hX in
theorem kept_key {n : ℕ} (lt : n < X.d.task.spares) : (X.move y ω x u e true (5632 * X.d.task.attempts + n)).2 =
    nth u n - (X.dealt ω true (5632 * X.d.task.attempts + n)).2 := by
  rw [move, blinded_snd _ _ _ ((Nat.add_lt_add_left lt _).trans_le hX.fits.spares)]
  simp only [keptMove, if_true, if_neg (by omega : ¬ 5632 * X.d.task.attempts + n < 5632 * X.d.task.attempts), if_pos (Nat.add_lt_add_left lt _),
    Nat.add_sub_cancel_left]
include hG hX hn hy hM hd in
theorem fair (met : Met (X.merge ω x) y.seen) : X.Fair y ω ω' (X.move y ω x u e) (X.slide ω e) where
  changed := changed hG hX hn hy hM
  met := ((tot_top hG hX hn hM).met hy.below).2 met
  blind b := by rw [step_move hX hn, move, fit_blinded]
  plain n := by rw [step_move hX hn, move, body_false hX hn, blinded_plain]
  audited c hc := by
    have lt : c < 2 * X.d.task.attempts := mem_range.1 (hy.audited.2 hc)
    have p := hX.fits.parts
    have off : c ∉ X.live := fun h => (mem_lives.1 h).2 hc
    have fix (g) (hg : g < 2816) : X.merge ω x true (2816 * c + g) - X.tot ω true (2816 * c + g) = 0 :=
      sub_eq_zero.2 (if_neg fun f => f.2 ⟨by omega, by rwa [show (2816 * c + g) / 2816 = c by omega]⟩)
    have same : X.newY ω x e c = X.P.roundedShare X.d.task X.h (X.holds ω X.h) c := by
      rw [Plan.roundedShare, dith_h hG hX hn ω (by omega), newY, lone_off off]
      exact rounded_congr _ (fun g hg => by rw [fix g hg, add_zero]; rfl) _
    refine ⟨fun g hg => ?_, fun j => ?_⟩
    · rw [step_move hX hn]
      refine Prod.ext ((kept_fst hG hX hn hM (by omega)).1.trans (fix g hg)) ?_
      rw [kept_snd hX (by omega), show (2816 * c + g) / 2816 = c by omega, same, sub_self]; rfl
    · rw [Draw.dith, hd]; exact sub_eq_zero.1 (gain_off off j)
  field j hj n lt := by
    have s := (slid_at X.d.task.row (X.drift ω e j) (n / 2816) (Nat.mod_lt n (by omega))).2
    rw [Nat.div_add_mod] at s
    rw [step_move hX hn, kept_snd hX lt, y_move hG hX hn hM hd hj (by omega), lean_slide, s, flat_add']
    split_ifs with h
    · subst h; push_cast; ring
    · push_cast; ring
end Scene
end MoulinHelped.Adaptive
