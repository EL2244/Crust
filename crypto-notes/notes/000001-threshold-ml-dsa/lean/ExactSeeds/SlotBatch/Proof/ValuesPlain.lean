import ExactSeeds.SlotBatch.Proof.ValuesBase
import ExactSeeds.Proof.LinesDigit
/-! # What a batch computes, as functions of the residues alone -/
noncomputable section
namespace ExactSeeds.SlotBatch.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.SlotBatch.Batch
open Common hiding shown
open ExactSeeds.Sorter (Layout Row)
open ExactSeeds.Proof
open scoped BigOperators

variable {N : ℕ} (G : Program N)

/-- The tops of the residues of nonce lines. -/
def topOf (r : BatchReq N) (y : ℕ → Fq) (l : ℕ) : ℕ := if l < G.lines r then window G.k (y l) else 0
/-- A function of the coefficient at each place of a new part, and 0 where the part is short. -/
def partOf {α : Type} [Zero α] (r : BatchReq N) (y : ℕ → Fq) (v : ℤ → α) (P : Part) (i t : ℕ) : α :=
  (lineAt G r (topOf G r y) P i t).elim 0 fun l => v (nonceOf G.k (y l))
def keptBy (r : BatchReq N) (y : ℕ → Fq) (i : ℕ) : Vec 3 ℤ := fun t => partOf G r y id .kept i t
def freshBy (r : BatchReq N) (y : ℕ → Fq) (i : ℕ) : Vec 2 ℤ := fun t => partOf G r y id .fresh i t
/-- What opens of the residues of digit lines. -/
def shownOf (r : BatchReq N) (d : Use → ℕ → Fp) : Use → ℕ → Option ℕ := digitTops G r fun u l => (d u l).val + 3
variable {G}
/-- The nonce of attempt `a`. -/
def nonceBy (s : Start G) (y : ℕ → Fq) (a : ℕ) : Vec 5 ℤ := fun t =>
  let p := s.r.attempts.getD a default
  if t.val < 768 then (if p.1.1 = s.b then partOf G s.r y id .kept p.1.2 t else s.old a t)
  else if p.2.1 = s.b then partOf G s.r y id .fresh p.2.2 (t - 768) else s.old a t
/-- The flags of a part. -/
def flagBy (s : Start G) (y : ℕ → Fq) : Part → ℕ → Row
  | .low, a => fun t => if h : t < 6 * 256 then (if kindW (s.A.app (modq (nonceBy s y a)) ⟨t, h⟩) ≠ .far then 1 else 0) else 0
  | P, i => partOf G s.r y (fun v => if kindY v ≠ .far then 1 else 0) P i
def diffBy (s : Start G) (y : ℕ → Fq) (x : ℕ → Vec 6 Fq) (a : ℕ) : Vec 6 Fq :=
  if a < s.r.attempts.length then fun k => 4190208 - 16 * s.A.app (modq (nonceBy s y a)) k - x a k else 0
def thetaBy (s : Start G) (y : ℕ → Fq) (d : Use → ℕ → Fp) (u : Use) (i j : ℕ) : Option ℕ :=
  (digitAt G s.r (shownOf G s.r d) u i j).map fun l =>
    num u.bits fun e => (G.lay u.1).place (flagBy s y u.1 i) j (u.shift + e) + bit (((d l.1 l.2).val + 3) % 2 ^ u.bits) e
def sumBy (s : Start G) (μ : ℕ → Vec 6 Fq) (g : ℕ → Gate) (i : ℕ) : Vec 6 Fq :=
  if i < s.r.gates then fun k =>
    ∑ d, ((Function.update (s.known.summand i k) (s.known.lacks i k) (g i k) (some d)).val : Fq) - μ i k else 0
/-- All that opens. -/
def openedBy (s : Start G) (ξ : Residues) : Opened :=
  ⟨topOf G s.r ξ.nonce, diffBy s ξ.nonce ξ.round, shownOf G s.r ξ.digit, thetaBy s ξ.nonce ξ.digit, sumBy s ξ.drawn ξ.hidden⟩
/-- The new parts and hidden summands. -/
def partsBy (s : Start G) (ξ : Residues) : Parts :=
  (openedBy s ξ).parts G s.r (keptBy G s.r ξ.nonce) (freshBy G s.r ξ.nonce) ξ.hidden

/-! ## Kept lines -/

theorem lineAt_some {r : BatchReq N} {top : ℕ → ℕ} {P : Part} {i t l : ℕ} (h : lineAt G r top P i t = some l) :
    i < made r P ∧ t < P.width * P.height ∧ l < G.lines r ∧ top l ≠ 0 := by
  unfold lineAt at h
  split_ifs at h with c
  exact ⟨c.1, c.2, (G.fill r).kept _ _ _ _ h⟩
theorem digitAt_some {r : BatchReq N} {sh : Use → ℕ → Option ℕ} {u : Use} {i j : ℕ} {l : Use × ℕ} (h : digitAt G r sh u i j = some l) :
    i < made r u.1 ∧ j < (G.lay u.1).slots ∧ l.2 < G.digits r l.1 ∧ sh l.1 l.2 ≠ none := by
  unfold digitAt at h
  split_ifs at h with c
  obtain ⟨m, e, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨c.1, c.2, ((G.seat r).kept _ _ _ _ e).2⟩
theorem digitAt_once {r : BatchReq N} {sh : Use → ℕ → Option ℕ} {u u' : Use} {i j i' j' : ℕ} {l : Use × ℕ}
    (h : digitAt G r sh u i j = some l) (h' : digitAt G r sh u' i' j' = some l) : (u, i, j) = (u', i', j') := by
  unfold digitAt at h h'
  split_ifs at h h'
  obtain ⟨m, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨m', e', z⟩ := Option.map_eq_some_iff.1 h'
  exact (G.seat r).once _ _ _ _ _ e (joint.injective z ▸ e')
/-- Places read only which lines are kept. -/
theorem digitAt_congr {r : BatchReq N} {sh sh' : Use → ℕ → Option ℕ} (h : ∀ u, ∀ l < G.digits r u, sh u l ≠ none ↔ sh' u l ≠ none) :
    digitAt G r sh = digitAt G r sh' := by
  funext u i j
  unfold digitAt
  rw [show (fun m => (joint m).2 < G.digits r (joint m).1 ∧ sh (joint m).1 (joint m).2 ≠ none) =
    fun m => (joint m).2 < G.digits r (joint m).1 ∧ sh' (joint m).1 (joint m).2 ≠ none from
    funext fun m => propext (and_congr_right (h _ _))]
theorem shown_ne (b m : ℕ) : shown b m ≠ none ↔ m / 64 ≠ 0 := by unfold shown; split_ifs with c <;> simp [c]
theorem hiddenBits_le (r : BatchReq N) (high x) : hiddenBits G r high x ≤ 6 := by
  unfold hiddenBits
  split_ifs
  exacts [bits_le _, le_rfl]
theorem hiddenBits_at {r : BatchReq N} {high u i j x} (h : digitAt G r high u i j = some x) : hiddenBits G r high x = u.bits := by
  have e : ∃ y : Use × ℕ × ℕ, digitAt G r high y.1 y.2.1 y.2.2 = some x := ⟨(u, i, j), h⟩
  rw [hiddenBits, dif_pos e, show e.choose = (u, i, j) from digitAt_once e.choose_spec h]
/-- The top four digits of the lines in use. -/
def highOf (G : Program N) (r : BatchReq N) (n : Use → ℕ → ℕ) (u : Use) (l : ℕ) : Option ℕ :=
  if l < G.digits r u then shown 6 (n u l) else none
theorem digitAt_tops (r : BatchReq N) (n) : digitAt G r (digitTops G r n) = digitAt G r (highOf G r n) :=
  digitAt_congr fun u l h => by rw [digitTops, highOf, if_pos h, if_pos h, shown_ne, shown_ne]
/-- A line that a place takes shows all but the digits of its use. -/
theorem tops_at {r : BatchReq N} {n u i j l} (h : digitAt G r (digitTops G r n) u i j = some l) :
    digitTops G r n l.1 l.2 = shown u.bits (n l.1 l.2) := by
  rw [digitTops, if_pos (digitAt_some h).2.2.1]
  exact congrArg (shown · _) (hiddenBits_at ((congrFun₃ (digitAt_tops r n) ..).symm.trans h))
theorem tops_congr {r : BatchReq N} {n n' : Use → ℕ → ℕ} (h : ∀ u, ∀ l < G.digits r u, ∀ b ≤ 6, shown b (n u l) = shown b (n' u l)) :
    digitTops G r n = digitTops G r n' := by
  have e : highOf G r n = highOf G r n' := funext₂ fun u l => if_ctx_congr Iff.rfl (fun c => h u l c 6 le_rfl) fun _ => rfl
  funext u l
  show (if _ then shown (hiddenBits G r (highOf G r n) _) _ else _) = if _ then shown (hiddenBits G r (highOf G r n') _) _ else _
  rw [e]
  exact if_ctx_congr Iff.rfl (fun c => h u l c _ (hiddenBits_le ..)) fun _ => rfl

/-! ## Nonces -/

section Nonce
variable {x : Run G} (hG : G.Sound) (hn : x.True .nonce)
include hG hn
theorem fits {l : ℕ} (hl : l < G.lines x.r) : NonceFits G.k (x.ξ.nonce l) (x.top l) (x.digits l) := by
  have := hG.1.2.2.2 _ _ (hn l hl)
  rwa [Run.top, if_pos hl]
theorem top_eq : x.top = topOf G x.r x.ξ.nonce := funext fun l => by
  unfold topOf
  split_ifs with hl
  exacts [(fits hG hn hl).1, if_neg hl]
theorem part_eq {α : Type} [Zero α] {v : ℕ → α} {v' : ℤ → α}
    (h : ∀ l < G.lines x.r, x.top l ≠ 0 → v l = v' (nonceOf G.k (x.ξ.nonce l))) (P : Part) (i t : ℕ) :
    x.part v P i t = partOf G x.r x.ξ.nonce v' P i t := by
  unfold Run.part partOf
  rw [← top_eq hG hn]
  cases e : lineAt G x.r x.top P i t with
  | none => rfl
  | some l => exact h l (lineAt_some e).2.2.1 (lineAt_some e).2.2.2
theorem value_eq (P : Part) (i t : ℕ) : x.part x.value P i t = partOf G x.r x.ξ.nonce id P i t :=
  part_eq hG hn (fun _ hl h => (((fits hG hn hl).2 h).2.1).symm) P i t
theorem wire_eq (P : Part) (i t : ℕ) : x.part x.wire P i t = (x.part x.value P i t : ℤ) := by
  rw [value_eq hG hn, part_eq hG hn (v' := (↑)) (fun _ hl h => ((fits hG hn hl).2 h).2.2.1)]
  unfold partOf
  cases lineAt G x.r (topOf G x.r x.ξ.nonce) P i t <;> simp
theorem kept_eq : x.kept = keptBy G x.r x.ξ.nonce := funext fun _ => funext fun _ => value_eq hG hn ..
theorem fresh_eq : x.fresh = freshBy G x.r x.ξ.nonce := funext fun _ => funext fun _ => value_eq hG hn ..
theorem nonce_eq : x.nonce = nonceBy x.toStart x.ξ.nonce := funext fun a => funext fun t => by
  simp only [Run.nonce, Run.whole, nonceBy, value_eq hG hn]
theorem wires_eq (a : ℕ) : x.wires a = modq (x.nonce a) := funext fun t => by
  simp only [Run.wires, Run.nonce, Run.whole, modq, wire_eq hG hn]
  split_ifs <;> rfl
theorem diff_eq : x.diff = diffBy x.toStart x.ξ.nonce x.ξ.round := funext fun a => by
  simp only [Run.diff, diffBy, wires_eq hG hn, nonce_eq hG hn]
theorem mid_fits (hr : x.True .round) {a : ℕ} (ha : a < x.r.attempts.length) (k : Fin (6 * 256)) :
    (x.mid a k).Fits (x.mid a k).z (x.A.app (modq (x.nonce a)) k) := by
  refine hG.2.1.2 _ _ ?_
  have := hr a ha k
  rwa [Run.diff, if_pos ha, add_sub_cancel, wires_eq hG hn] at this
theorem flag_eq (hr : x.True .round) {P : Part} {i : ℕ} (hi : i < made x.r P) :
    x.flag P i = flagBy x.toStart x.ξ.nonce P i := by
  have near {a : Bit} {p : Prop} [Decidable p] (h : a = 1 ↔ p) : a = if p then 1 else 0 := bit_ext (by simpa using h)
  funext t
  cases P with
  | low =>
    simp only [Run.flag, flagBy]
    split_ifs with h h'
    all_goals first | rfl | skip
    all_goals rw [near (mid_fits hG hn hr hi ⟨t, h⟩).2.1, nonce_eq hG hn]
    exacts [if_pos h', if_neg h']
  | kept | fresh =>
    exact part_eq hG hn (v := fun l => agree (x.digits l) 9 19) (v' := fun v => if kindY v ≠ .far then 1 else 0)
      (fun _ hl h => near ((fits hG hn hl).2 h).2.2.2.2.2.1) ..
end Nonce

/-! ## Digits -/

section Digit
variable {x : Run G} (hd : x.True .digit)
include hd
theorem residue_eq {u : Use} {l : ℕ} (hl : l < G.digits x.r u) : x.T.digit u l % 1021 = (x.ξ.digit u l).val := by
  rw [← (hd u l hl).2, ZMod.val_natCast]
theorem shown_eq : x.shown = shownOf G x.r x.ξ.digit :=
  tops_congr fun u l hl b hb => residue_eq hd hl ▸ (digit b _ hb (hd u l hl).1).2.1
theorem ten_eq {u : Use} {l : ℕ} (hl : l < G.digits x.r u) (h : x.shown u l ≠ none) : x.ten u l = (x.ξ.digit u l).val + 3 := by
  rw [Run.shown, digitTops, if_pos hl] at h
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
  have e := ((digit _ _ (hiddenBits_le ..) (hd u l hl).1).2.2 v hv).1
  have := ZMod.val_lt (x.ξ.digit u l)
  rw [Run.ten, e, residue_eq hd hl, Nat.mod_eq_of_lt (by omega)]
end Digit

theorem theta_eq {x : Run G} (hG : G.Sound) (hn : x.True .nonce) (hr : x.True .round) (hd : x.True .digit) :
    x.opened.theta = thetaBy x.toStart x.ξ.nonce x.ξ.digit := by
  funext u i j
  show (digitAt G x.r x.shown u i j).map (x.link u i j) = _
  unfold thetaBy
  rw [← shown_eq hd]
  cases e : digitAt G x.r x.shown u i j with
  | none => simp only [Option.map_none]
  | some l =>
    obtain ⟨hi, -, hl, h⟩ := digitAt_some e
    simp only [Option.map_some, Run.link, flag_eq hG hn hr hi, ten_eq hd hl h]
    exact congrArg _ (num_congr fun e he => by rw [bit_mod_of_lt _ he])
theorem upTo_eq {x : Run G} (hG : G.Sound) {has : Family → Prop} (h : ∀ F, has F → x.True F) :
    x.opened.upTo has = (openedBy x.toStart x.ξ).upTo has := by
  unfold Opened.upTo
  rw [Opened.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;> split_ifs with c
  exacts [top_eq hG (h _ c), rfl, diff_eq hG (h _ c), rfl, shown_eq (h _ c), rfl,
    theta_eq hG (h _ c.1) (h _ c.2.1) (h _ c.2.2), rfl]
theorem upTo_all (o : Opened) {has : Family → Prop} (h : ∀ F, has F) : o.upTo has = o := by simp [Opened.upTo, h]
theorem opened_eq {x : Run G} (hG : G.Sound) (h : ∀ F, x.True F) : x.opened = openedBy x.toStart x.ξ := by
  have := upTo_eq hG (has := fun _ => True) fun F _ => h F
  rwa [upTo_all _ fun _ => trivial, upTo_all _ fun _ => trivial] at this
theorem fills_congr {o o' : Opened} (r : BatchReq N) (h : o.top = o'.top) (h' : o.digit = o'.digit) :
    o.Fills G r = o'.Fills G r := by
  funext P i
  unfold Opened.Fills
  rw [h, h']
theorem parts_congr {o o' : Opened} (r : BatchReq N) (h : o.top = o'.top) (h' : o.digit = o'.digit) :
    o.parts G r = o'.parts G r := by
  funext k f g
  unfold Opened.parts
  rw [fills_congr r h h']
theorem parts_eq {x : Run G} (hG : G.Sound) (hn : x.True .nonce) (hd : x.True .digit) : x.parts = partsBy x.toStart x.ξ := by
  rw [Run.parts, partsBy, kept_eq hG hn, fresh_eq hG hn,
    parts_congr (o' := openedBy x.toStart x.ξ) x.r (top_eq hG hn) (shown_eq hd)]
/-- Each choice of residues has entries with true ties. -/
theorem exists_true (hG : G.Sound) (s : Start G) (ξ : Residues) : ∃ T, ∀ F, Run.True ⟨s, ξ, T⟩ F := by
  choose y hy using hG.1.2.2.1
  choose z hz using hG.2.1.1
  let T₀ : Entries G := ⟨fun l => y (ξ.nonce l), fun _ _ => z 0, fun u l => (ξ.digit u l).val,
    fun i P j => (-ξ.mask i P j - if P = .low then 516 else 514).val⟩
  refine ⟨{ T₀ with round := fun a k => z (ξ.round a k + Run.diff ⟨s, ξ, T₀⟩ a k) }, fun F => ?_⟩
  cases F with
  | nonce => exact fun l _ => hy _
  | round => exact fun a _ k => hz _
  | digit => exact fun u l _ => ⟨by have := ZMod.val_lt (ξ.digit u l); simp only [T₀]; omega,
      ZMod.natCast_zmod_val (ξ.digit u l)⟩
  | mask =>
    refine fun P i _ j _ => ⟨?_, ZMod.natCast_zmod_val (-ξ.mask i P j - if P = .low then 516 else 514)⟩
    have := ZMod.val_lt (-ξ.mask i P j - if P = .low then 516 else 514)
    simp only [T₀]; omega
end ExactSeeds.SlotBatch.Proof.Batch
