import ExactSeeds.Statement.Batch
import ExactSeeds.Proof.LinesDigit
/-! # What a batch computes, as functions of the residues alone -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown
open ExactSeeds.Sorter (Layout Row)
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
def shownOf (r : BatchReq N) (d : Use → ℕ → Fp) (u : Use) (l : ℕ) : Option ℕ :=
  if l < G.digits r u then shown u.bits ((d u l).val + 3) else none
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
    num u.bits fun e => (G.lay u.1).place (flagBy s y u.1 i) j (u.shift + e) + bit (((d u l).val + 3) % 2 ^ u.bits) e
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

theorem pick_some {n t l : ℕ} {keep : ℕ → Prop} (h : pick n keep t = some l) : l < n ∧ keep l := by
  have := List.mem_of_getElem? h
  simpa using this
theorem lineAt_some {r : BatchReq N} {top : ℕ → ℕ} {P : Part} {i t l : ℕ} (h : lineAt G r top P i t = some l) :
    i < made r P ∧ t < P.width * P.height ∧ l < G.lines r ∧ top l ≠ 0 := by
  unfold lineAt at h
  split_ifs at h with c
  exact ⟨c.1, c.2, pick_some h⟩
theorem digitAt_some {r : BatchReq N} {sh : Use → ℕ → Option ℕ} {u : Use} {i j l : ℕ} (h : digitAt G r sh u i j = some l) :
    i < made r u.1 ∧ j < (G.lay u.1).slots ∧ l < G.digits r u ∧ sh u l ≠ none := by
  unfold digitAt at h
  split_ifs at h with c
  exact ⟨c.1, c.2, pick_some h⟩
theorem bits_le (u : Use) : u.bits ≤ 6 := by rcases u with ⟨_ | _ | _, _ | _⟩ <;> decide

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
theorem shown_eq : x.shown = shownOf G x.r x.ξ.digit := funext fun u => funext fun l => by
  unfold Run.shown shownOf
  split_ifs with hl
  exacts [residue_eq hd hl ▸ (digit u.bits _ (bits_le u) (hd u l hl).1).2.1, rfl]
theorem ten_eq {u : Use} {l : ℕ} (hl : l < G.digits x.r u) (h : x.shown u l ≠ none) : x.ten u l = (x.ξ.digit u l).val + 3 := by
  rw [Run.shown, if_pos hl] at h
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
  have e := ((digit u.bits _ (bits_le u) (hd u l hl).1).2.2 v hv).1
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
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open ExactSeeds.Batch Batch
theorem opens : Opens := fun _ _ _ _ _ _ _ hG h =>
  ⟨(upTo_eq hG fun F c => (h F c).1).trans (upTo_eq hG fun F c => (h F c).2).symm,
    fun a b => (parts_eq hG (h _ a).1 (h _ b).1).trans (parts_eq hG (h _ a).2 (h _ b).2).symm⟩
end ExactSeeds.Proof
