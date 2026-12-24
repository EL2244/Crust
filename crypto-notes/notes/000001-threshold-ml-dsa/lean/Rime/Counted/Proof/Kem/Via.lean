import Cost.Proof.EachServe
import Rime.Counted.Proof.Kem.Rand
import Rime.Counted.Proof.Samplers.Sets
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option maxRecDepth 100000
namespace Rime.Counted.Kem
open Classical Common Cost.Val Rime Rime.Keygen
open Common (Prog call)
open Cost.Data (code)
open Rime.Counted.Library.Programs (asking)
open Rime.Counted.Library.Programs.Safe
open scoped ENNReal
variable {x : Caps} {Q α : Type} {R : Q → Type} {U : Port Q R} {E : Library} {δ : ℝ≥0∞} {θ : Ghost x} {φ : Fees} {t v : Val} {e n : ℕ} {c : Code}

def inner (φ : Fees) (e : ℕ) : Fees :=
  { φ with call := φ.call + 32900, big := φ.big + 32900, cell := φ.cell + e + 900, bit := φ.bit + 1, long := φ.long + φ.β }
theorem lends_inner (h : Lends E x φ) (e : ℕ) : Lends E x (inner φ e) :=
  { h with long := ⟨by have := h.long.1; simp only [inner]; nlinarith, h.long.2⟩ }
def outer (p : Price) (k : ℕ) : Price :=
  { p with a := p.a + 32900 * (p.call + p.big) + 900 * p.cell + p.bit, β := p.β + p.long, op := p.op + k * p.cell }
theorem outer_at (p : Price) (k : ℕ) : p.at (inner φ (k * φ.op)) = (outer p k).at φ := by simp only [Price.at, inner, outer]; ring
theorem one_block (u : Use) : 1 ≤ blocks u := by cases u <;> simp [blocks]
theorem cell_size {a : Party x.G} {w : Val} [Fair x] (h : w.size ≤ 559) (k : ℕ) (hk : k < 32 := by decide) :
    (pair (num 1) (pair (num k) (pair (code a) w))).size ≤ 575 := by
  have := party_size a; have : k.size ≤ 5 := Nat.size_le.2 hk
  simp only [Val.size, Nat.size_one]; omega
theorem low_fee [Fair x] {z : Ora x.T ⊕ Cell x.G} {u : Val} (h : (lowPort θ (inner φ e)).call z (.inl u)) :
    (lowPort θ φ).call z (.inl u) ∧ u.size + (lowPort θ φ).fee z + 100 ≤ (lowPort θ (inner φ e)).fee z := by
  refine ⟨by cases z <;> exact h, ?_⟩
  rcases z with z | c
  · obtain ⟨_, ⟨⟩, ⟨rfl, -⟩, -⟩ := h
    simp only [lowPort, oraFee, inner, Val.size, Nat.size_zero, Nat.succ_mul]; split_ifs <;> omega
  obtain ⟨⟨⟩, h, h'⟩ := h
  have s : (pair (num 1) (code c)).size = (code c).size + 3 := by simp only [Val.size, Nat.size_one]; omega
  cases c with
  | own a y =>
    have := cell_size (a := a) ((use_size h').trans (by decide)) 16; have := Nat.mul_le_mul_right (e + 900) (one_block y)
    change (pair (num 1) (pair (num 16) (pair (code a) (code y)))).size + blocks y * φ.cell + 100 ≤ blocks y * (φ.cell + e + 900)
    rw [add_assoc φ.cell, Nat.mul_add]; omega
  | both a j y =>
    have p : (pair (code j) (code y)).size ≤ 559 := by have := use_size h'; have := party_size j; simp only [Val.size]; omega
    have := cell_size (a := a) p 17; have := Nat.mul_le_mul_right (e + 900) (one_block y)
    change (pair (num 1) (pair (num 17) (pair (code a) (pair (code j) (code y))))).size + blocks y * φ.cell + 100 ≤ blocks y * (φ.cell + e + 900)
    rw [add_assoc φ.cell, Nat.mul_add]; omega
  | _ => rw [s]; simp only [lowPort, cellFee, Shown, inner, if_true, Bool.false_eq_true, if_false]; omega
abbrev sendOn : Code := .comp .ask (.pair (.num 1) .snd)
theorem send_on [Fair x] {z : Ora x.T ⊕ Cell x.G} {u : Val} (h : (lowPort θ (inner φ e)).call z (.inl u)) :
    _root_.Cost.Ex E δ (asking U (lowPort θ φ)) (pair t u) (call (Sum.inr z)) ((lowPort θ (inner φ e)).reply z) sendOn (u.size + (lowPort θ φ).fee z + 8) :=
  (beside (W := lowPort θ φ) (s := u.size) (f := (lowPort θ φ).fee z) (y := ()) (r := fun _ w => w = u) (ev_snd rfl)
    fun _ g => by subst g; exact ⟨(low_fee h).1, le_rfl, le_rfl⟩).mono
    (by cases z <;> exact fun _ _ => id) (by omega)
theorem low_asks {z : Ora x.T ⊕ Cell x.G} {y} : ¬ (lowPort θ φ).call z (.inr y) := by
  rcases z with z | z
  · rintro ⟨_, ⟨⟩, -⟩
  · rintro ⟨⟨⟩, -⟩
theorem side_vias [Fair x] : Vias E δ (lowPort θ (inner φ e)) (asking U (lowPort θ φ)) t (fun z => call (Sum.inr z)) sendOn :=
  Vias.of (fun _ _ => low_asks) fun _ _ h => ⟨_, send_on h, by have := (low_fee h).2; omega⟩
theorem ex_side [Fair x] {p : Keygen.Low x.T α} {r : _root_.Cost.Rep α} (h : _root_.Cost.Ex E δ (lowPort θ (inner φ e)) v p r c n) :
    _root_.Cost.Ex E δ (asking U (lowPort θ φ)) v (kemSide p) r (viaCode c .id sendOn) (n + 7) :=
  Ex.via (H := ⟨v, 1, rfl, le_rfl, side_vias⟩) (h := h)

abbrev tagIs (k : ℕ) : Code := .comp (.op .eq) (.pair (.comp .fst (.comp .snd .snd)) (.num k))
theorem tag_is (k j : ℕ) (w : Val) (hk : k < 32 := by decide) (hj : j < 32 := by decide) :
    Ev E (pair t (pair (num 1) (pair (num j) w))) (j = k) (sized 2) (tagIs k) 26 := by
  have : k.size ≤ 5 := Nat.size_le.2 hk
  have : j.size ≤ 5 := Nat.size_le.2 hj
  exact ⟨_, _, rfl, ⟨by simp [code, fst, snd], by split_ifs <;> decide⟩, by simp only [fst, snd, Val.size]; omega⟩
theorem own_made (x : Caps) : Made 100 fun c => ∀ E φ [Lends E x φ] θ δ t (a : Party x.G) y, UseFits y →
    _root_.Cost.Ex E δ (asking (hiddenPort x φ) (lowPort θ φ)) (pair t (pair (num 1) (code (Cell.own a y)))) (toRandom (.inr (.own a y))) exact c
                  (blocks y * (φ.cell + φ.op) + 700) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ t a y hy => ?_, ?_⟩
  · have F := Lends.fair L
    have A : Ev E (pair t (pair (num 1) (code (Cell.own a y)))) a (sized 4) (.comp .fst (.comp .snd (.comp .snd .snd))) 7 :=
      ⟨_, _, rfl, ⟨rfl, party_size a⟩, le_rfl⟩
    have Y : Ev E (pair t (pair (num 1) (code (Cell.own a y)))) y exact (.comp .snd (.comp .snd (.comp .snd .snd))) 7 := ⟨_, _, rfl, rfl, le_rfl⟩
    have := use_size hy
    dsimp only [toRandom]
    apply exLe
    · apply exDite inferInstance
      · intro h
        exact below (U := hiddenPort x φ) (s := 570) (f := blocks y * φ.op) (((A.tag 0 (y := ()) (r' := fun _ w => w = pair (num 0) (code a))
          fun _ u => by rw [u.1]).two Y).tag 1 (y := ()) (r' := fun _ w => w = code (1, (Sum.inl ⟨a, h⟩ : HiddenKey x.G), y))
          fun _ ⟨_, _, e, p, p'⟩ => by rw [e, p, p']; rfl) fun _ g => ⟨⟨_, rfl, ⟨g, hy⟩, by rw [g]; simp [code, fst]⟩, by
            have := Small.out (Sum.inl ⟨a, h⟩ : HiddenKey x.G); rw [g]
            change (pair (num 1) (pair (code (Sum.inl ⟨a, h⟩ : HiddenKey x.G)) (code y))).size ≤ _; simp only [Val.size, Nat.size_one]; omega, le_rfl⟩
      · have s := cell_size (a := a) (this.trans (by decide)) 16
        exact fun _ => beside (W := lowPort θ φ) (s := 575) (f := blocks y * φ.cell) (y := ()) (r := fun _ w => w = pair (num 1) (code (Cell.own a y)))
          (ev_snd rfl) fun _ g => g ▸ ⟨⟨rfl, (le_pair s).2.trans (by norm_num), hy⟩, s, le_rfl⟩
    · simp only [Nat.size_zero, Nat.size_one, Nat.mul_add]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem both_made (x : Caps) : Made 200 fun c => ∀ E φ [Lends E x φ] θ δ t (a j : Party x.G) y, UseFits y →
    _root_.Cost.Ex E δ (asking (hiddenPort x φ) (lowPort θ φ)) (pair t (pair (num 1) (code (Cell.both a j y)))) (toRandom (.inr (.both a j y))) exact c
                  (blocks y * (φ.cell + φ.op) + 760) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ t a j y hy => ?_, ?_⟩
  · have F := Lends.fair L
    have A : Ev E (pair t (pair (num 1) (code (Cell.both a j y)))) a (sized 4) (.comp .fst (.comp .snd (.comp .snd .snd))) 7 :=
      ⟨_, _, rfl, ⟨rfl, party_size a⟩, le_rfl⟩
    have J : Ev E (pair t (pair (num 1) (code (Cell.both a j y)))) j (sized 4) (.comp .fst (.comp .snd (.comp .snd (.comp .snd .snd)))) 9 :=
      ⟨_, _, rfl, ⟨rfl, party_size j⟩, le_rfl⟩
    have Y : Ev E (pair t (pair (num 1) (code (Cell.both a j y)))) y exact (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))) 9 :=
      ⟨_, _, rfl, rfl, le_rfl⟩
    have := use_size hy
    dsimp only [toRandom]
    apply exLe
    · apply exDite (Ev.test (p := Honest a ∧ Honest j ∧ a < j) inferInstance (by simp))
      · intro h
        exact below (U := hiddenPort x φ) (s := 570) (f := blocks y * φ.op) ((((A.two J).tag 1 (y := ())
          (r' := fun _ w => w = pair (num 1) (pair (code a) (code j))) fun _ ⟨_, _, e, p, p'⟩ => by rw [e, p.1, p'.1]).two Y).tag 1 (y := ())
          (r' := fun _ w => w = code (1, (Sum.inr (Sum.inl ⟨(⟨a, h.1⟩, ⟨j, h.2.1⟩), h.2.2⟩) : HiddenKey x.G), y))
          fun _ ⟨_, _, e, p, p'⟩ => by rw [e, p, p']; rfl) fun _ g => ⟨⟨_, rfl, ⟨g, hy⟩, by rw [g]; simp [code, fst]⟩, by
            have := Small.out (Sum.inr (Sum.inl ⟨(⟨a, h.1⟩, ⟨j, h.2.1⟩), h.2.2⟩) : HiddenKey x.G); rw [g]
            change (pair (num 1) (pair (code (Sum.inr (Sum.inl ⟨(⟨a, h.1⟩, ⟨j, h.2.1⟩), h.2.2⟩) : HiddenKey x.G)) (code y))).size ≤ _
            simp only [Val.size, Nat.size_one]; omega, le_rfl⟩
      · have s := cell_size (a := a) (w := pair (code j) (code y)) (by have := party_size j; simp only [Val.size]; omega) 17
        exact fun _ => beside (W := lowPort θ φ) (s := 575) (f := blocks y * φ.cell) (y := ())
          (r := fun _ w => w = pair (num 1) (code (Cell.both a j y))) (ev_snd rfl) fun _ g => g ▸ ⟨⟨rfl, (le_pair s).2.trans (by norm_num), hy⟩, s, le_rfl⟩
    · simp only [Nat.size_zero, Nat.size_one, Nat.mul_add]; omega
  · exact Sized.out.trans (by decide +kernel)
abbrev randomCode (x : Caps) : Code :=
  .ite (.comp .fst .snd) (.ite (tagIs 16) (own_made x).code (.ite (tagIs 17) (both_made x).code sendOn)) sendOn
theorem ex_branch {P : Prop} {b m m' : ℕ} {c' c'' : Code} {J : Port Q R} {p : Prog Q R α} {r : _root_.Cost.Rep α} (h : Ev E v P (sized b) c n)
    (h' : P → _root_.Cost.Ex E δ J v p r c' m) (h'' : ¬ P → _root_.Cost.Ex E δ J v p r c'' m') : _root_.Cost.Ex E δ J v p r (.ite c c' c'') (n + max m m' + 1) :=
  exAs (if P then p else p) (ite_self _).symm (exIte h h' h'')
theorem random_vias [L : Lends E x φ] :
    Vias E δ (lowPort θ (inner φ φ.op)) (asking (hiddenPort x φ) (lowPort θ φ)) t toRandom (randomCode x) := by
  have F := Lends.fair L
  refine Vias.of (fun _ _ => low_asks) fun z u h => ?_
  have f := (low_fee h).2
  rcases z with z | c
  · have S := send_on (E := E) (δ := δ) (t := t) (U := hiddenPort x φ) h
    obtain ⟨_, ⟨⟩, -⟩ := h
    exact ⟨_, ex_branch (P := False) (m := 0) ⟨num 0, 3, rfl, ⟨by simp [code], one_le_two⟩, le_rfl⟩ False.elim fun _ => S, by omega⟩
  have S := send_on (E := E) (δ := δ) (t := t) (U := hiddenPort x φ) h
  have T : Ev E (pair t u) True (sized 2) (.comp .fst .snd) 3 := ⟨_, _, rfl, by rw [Sum.inl.inj h.1]; exact ⟨congrArg Val.num (if_pos trivial).symm, le_rfl⟩, le_rfl⟩
  obtain ⟨⟨⟩, -, g⟩ := h
  cases c with
  | own a y =>
    refine ⟨_, ex_branch (m' := 0) T (fun _ => ex_branch (m' := 0) (tag_is 16 16 _) (fun _ => (own_made x).spec E φ θ δ t a y g) fun n => (n rfl).elim)
      fun n => (n trivial).elim, ?_⟩
    have := Nat.mul_le_mul_right 900 (one_block y)
    simp only [lowPort, cellFee, inner, Nat.mul_add]; omega
  | both a j y =>
    refine ⟨_, ex_branch (m' := 0) T (fun _ => ex_branch (m := 0) (tag_is 16 17 _) nofun fun _ => ex_branch (m' := 0) (tag_is 17 17 _)
      (fun _ => (both_made x).spec E φ θ δ t a j y g) fun n => (n rfl).elim) fun n => (n trivial).elim, ?_⟩
    have := Nat.mul_le_mul_right 900 (one_block y)
    simp only [lowPort, cellFee, inner, Nat.mul_add]; omega
  | _ =>
    refine ⟨_, ex_branch (m' := 0) T (fun _ => ex_branch (m := 0) (tag_is 16 _ _ (by decide) (by simp)) nofun fun _ =>
      ex_branch (m := 0) (tag_is 17 _ _ (by decide) (by simp)) nofun fun _ => S) fun n => (n trivial).elim, ?_⟩
    omega
end Rime.Counted.Kem
