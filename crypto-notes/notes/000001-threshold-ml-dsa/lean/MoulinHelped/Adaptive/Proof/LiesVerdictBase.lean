import MoulinHelped.Adaptive.Proof.LiesBase
/-! # Hidden places of the verdicts: a box moved by noise at the places that each signer keeps to itself -/
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Liar.Veil
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief (Call Trail Hosts honest back stage ideal Flat Good Sent Whole Marked Ok)
open scoped ENNReal
variable {G : Setup} {b : Brief.Box G} {c x : Call G} {t : Truth G} {l : Trail G} {τ : ℕ}
  {s : Transcript G → Party G → Vals} {n : Transcript G → Vals}

/-- Each message moves by s, and each noted sum by n. -/
def shift (s : Transcript G → Party G → Vals) (n : Transcript G → Vals) (b : Brief.Box G) : Brief.Box G := { b with
  pads := fun d => (b.pads d).map (· + s d), marks := fun j d => (b.marks j d).map (· + s d j), notes := b.notes + n }
theorem shift_zero : shift 0 0 b = b := by simp [shift]
theorem shift_Last : (shift s n b).Last c ↔ b.Last c := by simp [Brief.Box.Last, shift]
theorem shift_err (k : ℕ) : (shift s n b).err c k = b.err c k - n (back c.dg (k + 1)) := by
  simp only [Brief.Box.err, shift, Pi.add_apply]; abel
theorem shift_sent (hs : b.pads c.dg = none → s c.dg = 0) : ((shift s n b).pads c.dg).getD 0 = (b.pads c.dg).getD 0 + s c.dg := by
  rcases hp : b.pads c.dg with _ | f
  · simp [shift, hp, hs hp]
  · simp [shift, hp]
/-- The sum of the moves of all honest messages on the transcript of c, where w is that of c. -/
def spread (s : Transcript G → Party G → Vals) (c : Call G) (w : Vals) : Vals := w + ∑ j ∈ (honest c.dg).erase c.seat, s c.dg j
theorem sends_shift {u v w : Vals} (hs : b.pads c.dg = none → s c.dg = 0) (hv : ∀ y, c.shown (y + w) = c.shown y) :
    (shift s n b).sends c (u + if b.Last c then spread s c w else w) (v + spread s c w) = ((b.sends c u v).1,
      shift (update s c.dg (update (s c.dg) c.seat w)) (if b.Last c then update n c.dg (spread s c w) else n) (b.sends c u v).2) := by
  have hy : Brief.Hid.msg c (shift s n b) (u + if b.Last c then spread s c w else w) (v + spread s c w) = Brief.Hid.msg c b u v + w := by
    unfold Brief.Hid.msg
    rw [shift_Last, shift_sent hs]
    split_ifs
    · simp only [Pi.add_apply, sum_add_distrib, spread]; abel
    · rfl
  refine Prod.ext (congrArg some ?_) ?_
  · show c.shown (Brief.Hid.msg c (shift s n b) _ _ + c.named) = c.shown (Brief.Hid.msg c b u v + c.named)
    rw [hy, add_right_comm, hv]
  show Brief.Box.mk (update (shift s n b).pads c.dg (some (update (((shift s n b).pads c.dg).getD 0) c.seat (Brief.Hid.msg c (shift s n b) _ _))))
    (update (shift s n b).marks c.seat (update ((shift s n b).marks c.seat) c.dg (some (Brief.Hid.msg c (shift s n b) _ _ + c.named))))
    (if (shift s n b).Last c then update (shift s n b).notes c.dg (c.true' + (v + spread s c w)) else (shift s n b).notes) b.guards =
    shift _ _ (Brief.Box.mk (update b.pads c.dg (some (update ((b.pads c.dg).getD 0) c.seat (Brief.Hid.msg c b u v))))
      (update b.marks c.seat (update (b.marks c.seat) c.dg (some (Brief.Hid.msg c b u v + c.named))))
      (if b.Last c then update b.notes c.dg (c.true' + v) else b.notes) b.guards)
  rw [hy, shift_Last, shift_sent hs]
  simp only [shift, Brief.Box.mk.injEq, and_true]
  refine ⟨funext fun d => ?_, funext₂ fun j d => ?_, funext fun d => ?_⟩
  · by_cases e : d = c.dg
    · subst e
      simp only [update_self, Option.map_some, Option.some.injEq]
      funext j
      by_cases ej : j = c.seat
      · subst ej; simp only [update_self, Pi.add_apply]
      · simp only [update_of_ne ej, Pi.add_apply]
    · simp only [update_of_ne e]
  · by_cases e : d = c.dg
    · subst e
      by_cases ej : j = c.seat
      · subst ej; simp only [update_self, Option.map_some]; congr 1; abel
      · simp only [update_of_ne ej, update_self]
    · by_cases ej : j = c.seat
      · subst ej; simp only [update_self, update_of_ne e]
      · simp only [update_of_ne ej, update_of_ne e]
  · by_cases e : d = c.dg
    · subst e; split_ifs <;> simp [add_assoc]
    · split_ifs <;> simp [update_of_ne e]

abbrev Noise (G : Setup) := Fin G.maxRuns → Fin 128 → Fin 32 → Fin 8 → Fq
/-- The number of the signer among the signers. -/
def place (c : Call G) : ℕ := (c.dg.task.signers.sort (· ≤ ·)).idxOf c.seat
def row (δ : Noise G) (i : ℕ) : Brief.Hid.Noise G := fun no => nth (δ no) i
/-- The noise on the message of round 3, at the signer's own places for the attempts with a false w. -/
def hide (c : Call G) (t : Truth G) (δ : Noise G) : Vals := if stage c.step = 2 then Brief.Hid.vec c (FalseW t c) (row δ (place c)) else 0
theorem hide_fst (δ : Noise G) (k : ℕ) : (hide c t δ k).1 = 0 := by unfold hide; split_ifs <;> rfl
theorem place_lt (F : c.Formed) : place c < #c.dg.task.signers := by
  have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 (mem_sdiff.1 F.seat.1).1)
  rwa [length_sort] at this
omit [Bad] in
theorem false_congr {t' : Truth G} (e : t' c.first = t c.first) : FalseW t' c = FalseW t c := by unfold FalseW; rw [e]
omit [Bad] in
theorem false_same (e : x.dg = c.dg) (e' : x.step = c.step) : FalseW t x = FalseW t c := by
  unfold FalseW Call.ts Call.first; rw [e, e']
theorem false_follows (F : c.Follows x) (k : 2 ≤ stage c.step) : FalseW t x = FalseW t c := by
  have st := F.2.2.2.1
  have e : x.dg.past.getD (stage x.step - 1) {} = c.dg.past.getD (stage c.step - 1) {} := by
    rw [F.2.2.1, show stage c.step - 1 = 1 + (stage x.step - 1) by omega]
    simp [back, List.getD_eq_getElem?_getD, add_comm]
  unfold FalseW; rw [e, F.ts, F.first]
/-- The value X can be added to the uniform draw, and the mask of the round takes it up. -/
def Absorbs (c : Call G) (b : Brief.Box G) (X : Vals) : Prop :=
  (∀ u : Flat, nth (u + Brief.Hid.flat X) = nth u + X) ∧ (b.Last c → ∀ u, ideal c b (u + X) = ideal c b u + X)
theorem absorbs_zero : Absorbs c b 0 := ⟨Brief.Hid.flat_zero, fun _ u => by rw [add_zero, add_zero]⟩
theorem Absorbs.add {X Y : Vals} (h : Absorbs c b X) (h' : Absorbs c b Y) : Absorbs c b (X + Y) :=
  ⟨fun u => by rw [show u + Brief.Hid.flat (X + Y) = u + Brief.Hid.flat X + Brief.Hid.flat Y from (add_assoc ..).symm, h'.1, h.1, add_assoc],
    fun la u => by rw [← add_assoc, h'.2 la, h.2 la, add_assoc]⟩
theorem absorbs_hide (F : x.Formed) (e : x.dg = c.dg) (e' : x.step = c.step)
    (h : stage c.step = 2 → b.Last c → ∀ τ, FalseW t c τ → ¬ b.True c τ) (δ : Noise G) : Absorbs c b (hide x t δ) := by
  unfold hide
  split_ifs with k
  · exact ⟨fun u => Brief.Hid.nth_add_flat F u _ _, fun la u => Brief.Hid.ideal_add (e' ▸ k) ⟨e, e'⟩
      (fun τ hτ => h (e' ▸ k) la τ (false_same e e' ▸ hτ)) u⟩
  · exact absorbs_zero
theorem shown_hide (F : c.Formed) (δ : Noise G) (y : Vals) : c.shown (y + hide c t δ) = c.shown y := by
  unfold hide
  split_ifs with k
  · exact F.shown k _ _ fun n => ⟨add_zero _, fun h => by
      rw [Pi.add_apply, Prod.snd_add, Brief.Hid.vec_off fun h' => h h'.1, add_zero]⟩
  · rw [add_zero]
theorem guess (no : Fin G.maxRuns) (i : Fin 128) (τ : Fin 32) (v : Fin 8 → Fq) :
    avg (unif (Noise G)) (fun δ => if δ no i τ = v then 1 else 0) = rateQ := by
  have := Up.mean_unif_onto ((Pi.evalAddMonoidHom (fun _ : Fin 32 => Fin 8 → Fq) τ).comp
    ((Pi.evalAddMonoidHom (fun _ : Fin 128 => Fin 32 → Fin 8 → Fq) i).comp
    (Pi.evalAddMonoidHom (fun _ : Fin G.maxRuns => Fin 128 → Fin 32 → Fin 8 → Fq) no))) (fun x => ⟨fun _ _ _ => x, rfl⟩)
    fun x => if x = v then 1 else 0
  rw [rateQ, Fintype.card_congr MacField.coordsq.toEquiv, ← Up.mean_unif_point v]
  convert this using 3 <;> first | rfl | congr
/-- A verdict on a false w passes for one value of the noise alone. -/
theorem pins (F : c.Formed) (k : stage c.step = 3) (fo : c.Follows x) (hn : c.no < G.maxRuns) (hτ : τ ∈ c.live) (lie : FalseW t c τ) (m : Vals) :
    avg (unif (Noise G)) (fun δ => if c.holds (m + hide x t δ) then 1 else 0) ≤ rateQ := by
  have kx : stage x.step = 2 := by have := fo.2.2.2.1; omega
  have lv : x.live = c.live := fo.2.2.2.2.1 (by omega)
  have h32 : τ < 32 := F.ts.2 τ (Brief.live_ts hτ)
  have ty : x.dg.task = c.dg.task := by rw [fo.2.2.1]; rfl
  have pl : place x = place c := by rw [place, place, ty, fo.1]
  have hi := place_lt F
  have h128 : place c < 128 := hi.trans_le F.seat.2
  set n := #c.dg.task.signers with hn'
  set i := place c with hi'
  let β := c.live.idxOf τ
  have hβ : β < c.live.length := List.idxOf_lt_length_of_mem hτ
  let spot (a : Fin 8) : ℕ := 8 * n * β + (n * a + i)
  have lt (a : Fin 8) : n * a + i < 8 * n := by have := Nat.mul_le_mul_left n (show a.val ≤ 7 by omega); omega
  have own (a : Fin 8) : c.Own (spot a) := ⟨by
      have := Nat.mul_le_mul_left (8 * n) (show β + 1 ≤ c.live.length from hβ)
      have := lt a; show 8 * n * β + _ < 8 * n * _; rw [Nat.mul_succ] at *; omega,
    by show (8 * n * β + (n * a + i)) % n = i
       rw [show 8 * n * β + (n * a + i) = i + n * (8 * β + a) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]⟩
  refine le_trans (Up.mean_mono _ fun δ _ => ?_) (guess ⟨c.no, hn⟩ ⟨i, h128⟩ ⟨τ, h32⟩
    fun a => -(((c.dg.past.headD {}).sum (spot a)).2 + (m (spot a)).2)).le
  split_ifs with h e
  exacts [le_rfl, absurd (funext fun a => by
    rw [F.holds, if_neg (by omega)] at h
    have h := h _ (own a)
    have tA : Brief.Hid.tryAt x (spot a) = τ := by
      rw [Brief.Hid.tryAt, lv, ty, ← hn', show spot a / (8 * n) = β by
        show (8 * n * β + _) / _ = β
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (lt a), add_zero], List.getD_eq_getElem _ _ hβ, List.getElem_idxOf]
    have oy : x.Own (spot a) := by have := own a; unfold Call.Own at this ⊢; rwa [ty, lv, fo.1]
    have vv : (hide x t δ (spot a)).2 = δ ⟨c.no, hn⟩ ⟨i, h128⟩ ⟨τ, h32⟩ a := by
      simp only [hide, if_pos kx, Brief.Hid.vec, ofQ, tA, oy, false_follows fo (by omega), lie, and_self, if_true, ty, ← hn', fo.2.1, pl]
      rw [show spot a % (8 * n) / n = a by
        show (8 * n * β + _) % _ / n = a
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt a), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero]]
      simp only [Brief.Hid.Noise.at, row, nth_eq, dif_pos hn, dif_pos h32, dif_pos a.2, dif_pos h128]
    rw [Pi.add_apply, Prod.snd_add, vv, ← add_assoc] at h
    exact eq_neg_of_add_eq_zero_right h) e, zero_le, le_rfl]
end MoulinHelped.Adaptive.Liar.Veil
