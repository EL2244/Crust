import OutsideTables.Proof.Wire.Ends.Defs
import MoulinCores.Proof.Counts
import MoulinCores.Proof.Join.Figures

/-! # Counts of calls: the book, the translator and the caller of the board, and the added terms in numbers -/
noncomputable section
namespace OutsideTables.Wire
open Common Common.KeyOnly Function Classical
open MoulinCores (Costs costs_iff bits)

namespace Tally
variable {Q α β : Type} {A : Q → Type} {c : Q → ℕ}
theorem each {n a : ℕ} {f : Fin n → Prog Q A α} (hf : ∀ i, Costs c (f i) a) : Costs c (Common.each n f) (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (hf 0).bind (fun _ => (ih fun i => hf i.succ).bind (fun _ => Costs.pure _ 0) le_rfl) (by rw [Nat.succ_mul]; omega)
theorem each0 {n : ℕ} {f : Fin n → Prog Q A α} (h : ∀ i, Costs c (f i) 0) : Costs c (Common.each n f) 0 := (each h).le (by simp)
theorem mapM0 {f : α → Prog Q A β} (hf : ∀ x, Costs c (f x) 0) (l : List α) : Costs c (l.mapM f) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (hf x).bind (b := 0) (fun _ => ih.bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
theorem foldlM {f : β → α → Prog Q A β} {a : ℕ} (hf : ∀ b x, Costs c (f b x) a) (l : List α) (b : β) : Costs c (l.foldlM f b) (l.length * a) := by
  induction l generalizing b with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact (hf b x).bind ih (by rw [List.length_cons, Nat.succ_mul]; omega)
/-- A free first part. -/
theorem first {d : Prog Q A α} {f : α → Prog Q A β} {n : ℕ} (h : Costs c d 0) (hf : ∀ x, Costs c (f x) n) : Costs c (d >>= f) n :=
  h.bind hf (by omega)
/-- A free last part. -/
theorem last {d : Prog Q A α} {f : α → Prog Q A β} {n : ℕ} (h : Costs c d n) (hf : ∀ x, Costs c (f x) 0) : Costs c (d >>= f) n := h.bind hf le_rfl
theorem elim {o : Option α} {x : Prog Q A β} {f : α → Prog Q A β} {n : ℕ} (hx : Costs c x n) (hf : ∀ a, Costs c (f a) n) : Costs c (o.elim x f) n := by
  cases o; exacts [hx, hf _]
theorem aside {Y : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {d : Prog (Q ⊕ Y) (Two A U) β} {n}
    (h : Costs (Sum.elim c fun _ => 0) d n) : Costs c (Common.aside ν d) n := by
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | z) T
  · exact (Costs.call le_rfl).map
  · simp only [keeps]; split
    · trivial
    · exact (Costs.sample _ _).map
end Tally
open Tally

variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)

/-! ## The book -/
/-- The price of a call, with the weight `j` for the hash and `u` for `H₊`. Only Mask runs Pick. -/
def price (j u : ℕ) : Call p → ℕ | .mask .. => 34 * j + u | .plus .. => u | _ => 0
theorem price_le (j u : ℕ) (x : Call p) : price j u x ≤ 34 * j + u := by cases x <;> simp [price]
section Book
variable {c : Bytes ⊕ Ask p → ℕ} {j u : ℕ} (hash : ∀ x, c (.inl x) ≤ j) (plus : ∀ e l i, c (.inr (.plus e l i)) ≤ u)
  (rest : ∀ x, (∀ e l i, x ≠ .plus e l i) → c (.inr x) = 0)
include hash plus
theorem costs_pick (k : Public) (l : Listing p) (e i) : Costs c (pick k l e i) (34 * j + u) := by
  have H (x) : Costs c (OutsideTables.hash (p := p) x) j := Costs.call (hash x)
  unfold pick
  refine Costs.bind (a := u) (b := 34 * j) (Costs.call (plus ..)) (fun y => ?_) (by omega)
  refine Costs.bind (a := j + j) (b := 16 * (j + j)) ((H _).bind (fun _ => (H _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl)
    (fun mu => last (Tally.each fun i => ?_) fun _ => trivial) (by omega)
  exact (H _).bind (fun _ => (H _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
include rest
theorem costs_act (B : Book p) (gate : Prop) (k : Public) (x : Call p) : Costs c (B.act C Cs cap gate k x) (price j u x) := by
  have v (y : Ask p) (hy) (n) : Costs c (vault y) n := Costs.call ((rest y hy).trans_le (Nat.zero_le _))
  cases x with
  | nonce | kit => exact Costs.ite trivial (v _ (fun _ _ _ e => by cases e) _).map
  | commit => exact Costs.ite (v _ (fun _ _ _ e => by cases e) _).map trivial
  | plus => exact (Costs.call (plus ..)).map
  | list => exact Costs.ite (Costs.ite (v _ (fun _ _ _ e => by cases e) _).map trivial) trivial
  | mask i n m =>
    refine elim trivial fun o => ?_
    split
    · refine Costs.ite (last (costs_pick hash plus ..) fun π => ?_) trivial
      split
      · trivial
      · exact elim trivial fun _ => Costs.ite (v _ (fun _ _ _ e => by cases e) _).map trivial
    · trivial
  | ask => exact elim trivial fun _ => elim trivial fun _ => Costs.ite (v _ (fun _ _ _ e => by cases e) _).map trivial
  | _ => trivial
theorem costs_step (gate : Prop) (x : Call p) (B : Book p) : Costs c (Book.step C Cs cap gate x B) (price j u x) := by
  simp only [Book.step]
  split
  · exact costs_act C Cs cap hash plus rest ..
  · split
    · exact Costs.ite trivial (Costs.call ((rest _ fun _ _ _ e => by cases e).trans_le (Nat.zero_le _))).map
    · trivial
end Book

/-! ## The translator -/
section Own
variable {X : Type} {Y : X → Type} {c : X → ℕ} (W : Desk R) (M : Notes R)
theorem costs_mine (z : Own R) : Costs (Sum.elim c fun _ => 0) (mine (A := Y) z) 0 := Costs.call le_rfl
theorem costs_read (z : Oracle R) : Costs (Sum.elim c fun _ => 0) (M.read (A := Y) z) 0 := elim (costs_mine _) fun _ => trivial
theorem costs_rowsOf (z : Home p) (a) : Costs (Sum.elim c fun _ => 0) (rowsOf (R := R) (A := Y) z a) 0 := (costs_mine _).map
theorem costs_rest (l : Label R) : Costs (Sum.elim c fun _ => 0) (rest (A := Y) C W l) 0 :=
  first (each0 fun _ => costs_mine _) fun _ => trivial
theorem costs_reads {β : Type} (z n) (g : _ → β) : Costs (Sum.elim c fun _ => 0) (M.reads (A := Y) z n g) 0 :=
  Costs.map (each0 fun _ => by exact costs_read ..)
theorem costs_handing (a b x) : Costs (Sum.elim c fun _ => 0) (handing (A := Y) C Cs W M a b x) 0 :=
  first (each0 fun _ => Costs.ite (first (costs_rowsOf ..) fun _ => first (costs_mine _) fun _ => first (Costs.sample _ 0) fun _ => trivial) trivial)
    fun _ => first (each0 fun _ => Costs.ite (costs_rowsOf ..) trivial) fun _ => first (each0 fun _ => Costs.ite (costs_mine _).map trivial)
    fun _ => first (each0 fun _ => Costs.ite (costs_mine _) trivial) fun _ => trivial
variable {σ : Type} {release : σ → Making R X Y (Option (Vec 5 Fq) × σ)} {n : ℕ} (hr : ∀ s, Costs (Sum.elim c fun _ => 0) (release s) n)
include hr
theorem costs_closing (l i π v v' e u s) : Costs (Sum.elim c fun _ => 0) (closing C Cs W M l i π v v' e u release s) n := by
  refine first (costs_rest ..) fun _ => first (costs_rest ..) fun _ => Costs.ite trivial (Costs.ite trivial (last (hr s) fun r => ?_))
  refine first (costs_mine _) fun _ => first (each0 fun _ => Costs.ite (costs_read ..) trivial) fun _ => ?_
  dsimp only
  split
  · exact first (mapM0 (fun _ => by exact costs_read ..) _) fun _ => first (costs_rest ..) fun _ => first (costs_mine _) fun _ => trivial
  · trivial
theorem costs_fake (j l e v s) : Costs (Sum.elim c fun _ => 0) (fake C Cs W M j l e v release s) n := by
  refine Costs.ite trivial (first (Costs.sample _ 0) fun u => ?_)
  refine Costs.ite (last (Costs.map ?_) fun _ => trivial) trivial
  cases l with
  | list => exact first (costs_mine _) fun _ => trivial
  | mask => exact ((costs_rest ..).le (Nat.zero_le _)).map
  | «open» => trivial
  | answer => exact costs_closing C Cs W M hr ..
  | respond => exact ((costs_mine _).le (Nat.zero_le _)).map
end Own

section Relay
variable {c : Bytes ⊕ Call p → ℕ} {u w : ℕ} (hu : ∀ z, c (.inl z) ≤ u) (hw : ∀ x, c (.inr x) ≤ w)
include hu hw
/-- A call of the game with the step of the copy. -/
theorem costs_both (x : Call p) (W : Desk R) : Costs (Sum.elim c fun _ => 0) (both C Cs cap x W) (w + price u w x) := by
  refine Costs.bind (Costs.call (hw x)) (fun r => Costs.map (Costs.via ?_ (costs_step C Cs cap (c := fun | .inl _ => u | .inr (.plus ..) => w | _ => 0)
    (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun y hy => by cases y <;> first | rfl | exact (hy _ _ _ rfl).elim) _ x _))) le_rfl
  rintro (z | z)
  · exact Costs.call (hu z)
  · cases z <;> cases x <;> first | trivial | exact Costs.call (hw _)
theorem costs_tested (ok : Prop) (x no : Call p) (g) (W : Desk R) (hx : price u w x = 0) (hn : price u w no = 0) :
    Costs (Sum.elim c fun _ => 0) (tested C Cs cap ok x no g W) w :=
  Costs.ite ((costs_both C Cs cap hu hw x W).le (by omega)).map ((costs_both C Cs cap hu hw no W).le (by omega)).map
theorem costs_relaying (x : Call p) (e) (W : Desk R) (M : Notes R) : Costs (Sum.elim c fun _ => 0) (relaying C Cs cap x e W M) (34 * u + 3 * w) := by
  refine Costs.bind (b := w) (costs_both C Cs cap hu hw x W) (fun r => elim trivial fun y => last (costs_fake C Cs _ _ (fun W => ?_) ..) fun _ => trivial)
    (by have := price_le u w x; omega)
  exact (costs_both C Cs cap hu hw _ W).map
/-- The price of a move: a hand-off also commits up to `most` attempts. -/
theorem costs_relay (x : Move R) (s : Desk R × Notes R) : Costs (Sum.elim c fun _ => 0) (relay C C' Cs cap x s)
    (match x with | .oracle _ => 0 | .hand .. => p.most * w | _ => 34 * u + 3 * w) := by
  obtain ⟨W, M⟩ := s
  have t (ok x no g hx hn) := (costs_tested (R := R) C Cs cap hu hw ok x no g W hx hn).le (b := 34 * u + 3 * w) (by omega)
  cases x with
  | oracle z => exact (costs_read ..).map
  | key => exact ((costs_both C Cs cap hu hw .key W).le (by simp only [price]; omega)).map
  | enrol => exact Costs.ite ((costs_rowsOf ..).le (Nat.zero_le _)).map trivial
  | hand a b ν =>
    refine elim trivial fun x => ?_
    split
    · rename_i h
      refine last ((foldlM (a := w) (fun s i => (costs_both C Cs cap hu hw _ _).map) _ _).le ?_) fun _ => Costs.ite (costs_handing ..).map trivial
      rw [List.length_range]; exact Nat.mul_le_mul_right _ h.2.2.1.2.1
    · trivial
  | take => exact first (elim trivial fun _ => Costs.map (each0 fun _ => by exact Costs.ite trivial (costs_mine _))) fun _ => (t _ _ _ _ rfl rfl).map
  | seeds => exact first (elim trivial fun _ => costs_reads ..) fun _ => (t _ _ _ _ rfl rfl).map
  | answer => exact (costs_relaying C Cs cap hu hw ..).map
  | «show» => exact first (elim trivial fun _ => Costs.map (each0 fun _ => by exact costs_read ..)) fun _ => (t _ _ _ _ rfl rfl).map
  | call x => cases x <;> first | exact costs_relaying C Cs cap hu hw .. | exact Costs.ite (costs_relaying C Cs cap hu hw ..) trivial
theorem costs_translate {c' : Bytes ⊕ Move R → ℕ} (h₁ : ∀ z, u ≤ c' (.inl z))
    (h₂ : ∀ x : Move R, (match x with | .oracle _ => 0 | .hand .. => p.most * w | _ => 34 * u + 3 * w) ≤ c' (.inr x))
    {P' : Player R α} {n} (hP : Costs c' P' n) : Costs c (translate C C' Cs cap P') n := by
  refine Costs.map (Tally.aside _ (Costs.serve ?_ hP _))
  rintro (z | x) s
  · exact Costs.map (Costs.call ((hu z).trans (h₁ z)))
  · exact (costs_relay C C' Cs cap hu hw x s).le (h₂ x)
end Relay
theorem translatorCalls : TranslatorCalls := fun p _ C C' Cs cap _ P' h g m u hP => by
  refine ⟨costs_iff.1 (costs_translate C C' Cs cap (u := 1) (w := 0) (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_
      ((costs_iff.2 hP.1).add ((costs_iff.2 hP.2.2.1).times 34))),
    costs_iff.1 (costs_translate C C' Cs cap (u := 0) (w := 1) (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_
      (((costs_iff.2 hP.2.2.1).times 3).add ((costs_iff.2 hP.2.2.2).times p.most)))⟩
  · intros; simp
  · intro x; cases x <;> simp
  · intros; simp
  · intro x; cases x <;> simp

/-! ## The caller of the board -/
namespace Ends
section Outer
variable {c : Bytes ⊕ Post R → ℕ} (h₀ : ∀ z, c (.inl z) = 0) (key : Key)
include h₀
theorem costs_booked (gate : Prop) (x : Call p) (s : State R) : Costs c (booked C Cs cap key gate x s) 0 := by
  refine Costs.map (Costs.serve (c := fun _ => 0) ?_ (Costs.zero _ 0) _)
  rintro (z | z) V
  · exact (Costs.call (h₀ z).le).map
  · exact Costs.ite (Costs.sample _ _) trivial
variable (h₁ : ∀ x : Post R, (match x with | .oracle _ | .seeds .. | .show .. => False | _ => True) → c (.inr x) = 0)
include h₁
theorem costs_sending (x : Call p) (e) (s : State R) : Costs c (sending C Cs cap key x e s) 0 :=
  first (costs_booked C Cs cap h₀ key ..) fun _ => elim trivial fun _ => (Costs.call (h₁ _ trivial).le).map
theorem costs_move {c' : Move R → ℕ} (h₂ : ∀ z, c (.inr (.oracle z)) ≤ c' (.oracle z)) (h₃ : ∀ j l e n, c (.inr (.seeds j l e)) ≤ c' (.seeds j n e))
    (h₄ : ∀ j l i b κ d n, c (.inr (.show j l i b κ d)) ≤ c' (.show j n i b κ)) (x : Move R) (s : State R) :
    Costs c (outerMove C C' Cs cap key x s) (c' x) := by
  have bk (gate x s) := costs_booked (R := R) C Cs cap h₀ key gate x s
  have free (x : Post R) (h) : Costs c (post (.inr x)) 0 := Costs.call (h₁ x h).le
  cases x with
  | oracle z => exact (Costs.call (h₂ z)).map
  | key =>
    refine Costs.le (a := 0) (first (bk ..) fun _ => ?_) (Nat.zero_le _)
    dsimp only
    split
    · exact first (free _ trivial) fun _ => trivial
    · trivial
  | enrol => exact Costs.le (a := 0) (Costs.ite (free _ trivial).map trivial) (Nat.zero_le _)
  | hand a b ν =>
    refine Costs.le (a := 0) (elim trivial fun x => Costs.ite (first ((foldlM (a := 0) (fun s i => ?_) _ _).le (by simp)) fun _ =>
      Costs.ite (free _ trivial).map trivial) trivial) (Nat.zero_le _)
    exact first (bk ..) fun _ => Costs.ite trivial (Costs.sample _ 0).map
  | take =>
    refine Costs.le (a := 0) (first (elim trivial fun _ => Costs.map (each0 fun _ => ?_)) fun _ => bk ..) (Nat.zero_le _)
    exact Costs.ite trivial (free _ trivial)
  | seeds j n e => exact last (elim trivial fun _ => Costs.call (h₃ _ _ _ n)) fun _ => bk ..
  | answer => exact (costs_sending C Cs cap h₀ key h₁ ..).map.le (Nat.zero_le _)
  | «show» j n i b κ =>
    simp only [outerMove]
    split
    · exact Costs.ite (last (Costs.call (h₄ _ _ _ _ _ _ n)) fun _ => bk ..) ((bk ..).le (Nat.zero_le _))
    · exact (bk ..).le (Nat.zero_le _)
  | call => exact Costs.le (a := 0) (Costs.ite (costs_sending C Cs cap h₀ key h₁ ..) trivial) (Nat.zero_le _)
end Outer
theorem costs_outer {c : Post R → ℕ} {c' : Bytes ⊕ Move R → ℕ}
    (h₁ : ∀ x : Post R, (match x with | .oracle _ | .seeds .. | .show .. => False | _ => True) → c x = 0)
    (h₂ : ∀ z, c (.oracle z) ≤ c' (.inr (.oracle z))) (h₃ : ∀ j l e n, c (.seeds j l e) ≤ c' (.inr (.seeds j n e)))
    (h₄ : ∀ j l i b κ d n, c (.show j l i b κ d) ≤ c' (.inr (.show j n i b κ))) (E : Event p α) {P' : Player R α} {n} (hP : Costs c' P' n) :
    Costs c (absorb (outer C C' Cs cap E P')) n := by
  have hz (z : Bytes) : Costs (Sum.elim (fun _ => 0) c) (post (R := R) (.inl z)) 0 := Costs.call le_rfl
  refine Costs.map (Costs.serve (c := Sum.elim (fun _ => 0) c) ?_ (first (Costs.sample _ 0) fun key => last (Costs.serve ?_ hP _) fun r =>
    Costs.via (c := fun _ => 0) hz (Costs.zero _ 0)) _)
  · rintro (z | x) T
    · exact Costs.sample _ _
    · exact (Costs.call le_rfl).map
  · rintro (z | x) s
    · exact (hz z).map.le (Nat.zero_le _)
    · exact costs_move C C' Cs cap (fun _ => rfl) key h₁ (c' := fun x => c' (.inr x)) h₂ h₃ h₄ x s
theorem partCounts : PartCounts := fun _ _ C C' Cs cap _ E P' h g m u hP => by
  refine ⟨costs_iff.1 (costs_outer C C' Cs cap ?_ ?_ ?_ ?_ E (costs_iff.2 hP.2.1)), costs_iff.1 (costs_outer C C' Cs cap ?_ ?_ ?_ ?_ E (costs_iff.2 hP.2.2.2))⟩
  all_goals first
    | (intro x hx; cases x <;> first | rfl | exact hx.elim)
    | (intros; first | exact le_rfl | exact Nat.zero_le _)
end Ends

/-! ## Numbers -/
set_option exponentiation.threshold 600 in
theorem layerNumbers : LayerNumbers := fun p cap g m u hh hm hc hg hn hu => by
  have n : (g : ℝ) + (p.h + 1) * u ≤ 2 ^ 128 + 13 * 2 ^ 100 := by
    have : g + (p.h + 1) * u ≤ 2 ^ 128 + 13 * 2 ^ 100 := Nat.add_le_add hg (Nat.mul_le_mul (by omega) hu)
    exact_mod_cast this
  have t : ((3 * m + p.most * u : ℕ) : ℝ) ≤ 3 * 2 ^ 128 + 2 ^ 19 * 2 ^ 100 := by
    have : 3 * m + p.most * u ≤ 3 * 2 ^ 128 + 2 ^ 19 * 2 ^ 100 := Nat.add_le_add (Nat.mul_le_mul_left _ hn) (Nat.mul_le_mul hm hu)
    exact_mod_cast this
  have c : (cap : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hc
  have v : (u : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hu
  have n₀ : 0 ≤ (g : ℝ) + (p.h + 1) * u := by positivity
  have e : (MoulinTables.prime : ℝ) = 506115506930881 := by norm_num [show Common.q = 8380417 from rfl]
  simp only [layer]
  rw [e, MoulinCores.Join.bits_ofNat 256, MoulinCores.Join.bits_ofNat 511, MoulinCores.Join.bits_ofNat 125]
  generalize (g : ℝ) + (p.h + 1) * u = k at n n₀
  generalize ((3 * m + p.most * u : ℕ) : ℝ) = s at t
  refine le_trans (b := (2 * (2 ^ 128 + 13 * 2 ^ 100) + 2 ^ 100 + 2 ^ 65 + 1) * (1 / 2 ^ 256) + 2 ^ 65 * (1 / 506115506930881 ^ 4) +
    (2 ^ 128 + 13 * 2 ^ 100 + 1) ^ 2 * (1 / 2 ^ 511) + (3 * 2 ^ 128 + 2 ^ 19 * 2 ^ 100) * (1 / 2 ^ 256)) ?_ (by norm_num)
  gcongr

end OutsideTables.Wire
