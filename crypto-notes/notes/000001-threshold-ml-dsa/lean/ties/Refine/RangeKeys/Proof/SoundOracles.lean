import Refine.RangeKeys.Proof.SoundHost
/-! # The oracles of every call in the run -/
noncomputable section
namespace Refine.RangeKeys.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Code Bridge Classical
open Refine.Nilas (label first drawn drawnVec used word128)

/-- The oracles of a call in the session with the name sid, once the guards are seen to change nothing. -/
def Q (sid : Bytes) : Oracles := tabled (based trio a0) T0 κ0 sid
def digOf (s : String) (x : Bytes) : Bytes :=
  markOf (label s) :: (if label s = label "range-keys/header" then x[64]! else 0) :: zeros 62
variable {sid : Bytes}

theorem first_succ (f : ℕ → Fin 256) (n : ℕ) : first f (n + 1) = f 0 :: first (fun i => f (i + 1)) n := List.ofFn_succ
theorem loud_first (l x : Bytes) (n : ℕ) : first (loud.g l x) (n + 2) =
    markOf l :: (if l = label "range-keys/header" then x[64]! else 0) :: zeros n := by
  rw [first_succ, first_succ]
  by_cases h : l = label "range-keys/header" <;> simp [loud, h, ← first_zero]
/-- Each entry is zero. -/
def Nil {α : Type} [Zero α] (l : List α) : Prop := ∀ x ∈ l, x = 0
theorem Nil.get {α : Type} [Zero α] [Inhabited α] (d : (default : α) = 0 := by rfl) {l : List α} (h : Nil l) (i : ℕ) : l[i]! = 0 := by
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg l i c]; exact d
theorem nil_nil {α : Type} [Zero α] : Nil ([] : List α) := fun _ h => nomatch h
theorem n0 : g0.n = 4 := rfl
theorem nil_zeros (n : ℕ) : Nil (zeros n) := fun _ h => List.eq_of_mem_replicate h
theorem nil_ofFn {α : Type} [Zero α] {n : ℕ} {f : Fin n → α} (h : ∀ i, f i = 0) : Nil (List.ofFn f) := fun _ hx => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact h i
theorem Nil.append {α : Type} [Zero α] {a b : List α} (h : Nil a) (h' : Nil b) : Nil (a ++ b) := fun x hx =>
  (List.mem_append.1 hx).elim (h x) (h' x)
theorem Nil.cut {α : Type} [Zero α] {l : List α} (h : Nil l) (a n : ℕ) : Nil (cut l a n) := fun x hx =>
  h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
theorem nil_flatten {α : Type} [Zero α] {n : ℕ} {f : Fin n → List α} (h : ∀ i, Nil (f i)) : Nil (List.ofFn f).flatten := fun x hx => by
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl; exact h i x hx

theorem Q_g {l : Bytes} (h1 : l ≠ label "range-keys/commit") (h2 : l ≠ label "range-keys/draw") (h3 : l ≠ label "range-keys/rho")
    (x : Bytes) : (Q sid).g l x = loud.g l x := by
  simp only [Q, tabled, based, if_neg h1, if_neg h2, if_neg h3]
theorem loud_zero {l : Bytes} (h : markOf l = 0) (h' : l ≠ label "range-keys/header") (x : Bytes) : loud.g l x = fun _ => 0 :=
  funext fun i => by simp [loud, h, h']
theorem dig_Q (s : String) (x : Bytes) (h : label s ≠ label "range-keys/commit" ∧ label s ≠ label "range-keys/draw" ∧
    label s ≠ label "range-keys/rho" := by decide) : dig (Q sid) s x = digOf s x := by
  rw [dig, Q_g h.1 h.2.1 h.2.2]; exact loud_first _ _ 62
theorem dig_Q0 (s : String) (x : Bytes) (h : (label s ≠ label "range-keys/commit" ∧ label s ≠ label "range-keys/draw" ∧
    label s ≠ label "range-keys/rho") ∧ markOf (label s) = 0 ∧ label s ≠ label "range-keys/header" := by decide) :
    dig (Q sid) s x = zeros 64 := by
  rw [dig, Q_g h.1.1 h.1.2.1 h.1.2.2, loud_zero h.2.1 h.2.2]; exact first_zero 64
theorem short_Q (s : String) (x : Bytes) (h : (label s ≠ label "range-keys/commit" ∧ label s ≠ label "range-keys/draw" ∧
    label s ≠ label "range-keys/rho") ∧ markOf (label s) = 0 ∧ label s ≠ label "range-keys/header" := by decide) :
    short (Q sid) s x = zeros 32 := by
  rw [short, Q_g h.1.1 h.1.2.1 h.1.2.2, loud_zero h.2.1 h.2.2]; exact first_zero 32
theorem Q_values (l x : Bytes) (n : ℕ) : (Q sid).values l x n = fun _ => 0 := by
  simp only [Q, tabled]
  split
  · cases named (Y := trio) sid x with
    | none => rfl
    | some e =>
      simp only [Option.elim_some]
      split
      · exact funext fun i => (nil_ofFn fun _ => rfl).get rfl i
      · rfl
  · rfl
theorem Q_gq (l x : Bytes) : (Q sid).gq l x = 0 := by
  simp only [Q, tabled]
  split
  · cases named (Y := trio) sid x <;> rfl
  · rfl
theorem Q_commit (x : Bytes) : first ((Q sid).g (label "range-keys/commit") x) 64 = zeros 64 := by
  simp only [Q, tabled, if_true]
  cases named (Y := trio) sid x with
  | none =>
    have e : (based trio a0).g (label "range-keys/commit") x = fun _ => 0 := by
      simp only [based, if_neg (show label "range-keys/commit" ≠ label "range-keys/rho" by decide)]
      exact loud_zero (by decide) (by decide) x
    exact (congrArg (first · 64) e).trans (first_zero 64)
  | some e => exact (first_append _ _ List.length_ofFn).trans (List.ofFn_const 64 0)

/-! ## The guards change nothing -/

theorem then_nil {x s : Bytes} (hx : Nil x) (hs : Nil s) : thenOn x s = fun _ => 0 := funext fun i => by
  unfold thenOn; split
  · exact hx.get rfl _
  · exact hs.get rfl _
theorem guarded_Q {mark : Bytes → Bytes → Option (Bytes × Bytes × Vals)} (h : ∀ l x, ∀ e ∈ mark l x,
    (l = label "range-keys/dealer" ∨ l = label "range-keys/stream") ∧ Nil e.1 ∧ Nil e.2.1 ∧ Nil e.2.2) :
    guarded (Q sid) mark = Q sid := by
  have e1 : (guarded (Q sid) mark).g = (Q sid).g := funext fun l => funext fun x => by
    simp only [guarded]
    cases e : mark l x with
    | none => rfl
    | some y =>
      obtain ⟨a, b, c, -⟩ := h l x y e
      rw [Option.elim_some, then_nil b c]
      rcases a with rfl | rfl <;> rw [Q_g (by decide) (by decide) (by decide), loud_zero (by decide) (by decide)]
  have e2 : (guarded (Q sid) mark).gq = (Q sid).gq := funext fun l => funext fun x => by
    simp only [guarded]
    cases e : mark l x with
    | none => rfl
    | some y =>
      obtain ⟨-, -, c, -⟩ := h l x y e
      rw [Option.elim_some, then_nil nil_nil c, Q_gq]
      refine Prod.ext (funext fun i => ?_) (funext fun i => by simp)
      simpa [fix] using c.get rfl i.val
  have e3 : (guarded (Q sid) mark).values = (Q sid).values := funext fun l => funext fun x => funext fun n => by
    simp only [guarded]
    cases e : mark l x with
    | none => rfl
    | some y =>
      obtain ⟨-, -, c, d⟩ := h l x y e
      rw [Option.elim_some, then_nil nil_nil c, Q_values]
      split
      · exact funext fun i => d.get rfl i
      · exact funext fun i => by simp
  have : guarded (Q sid) mark = { Q sid with
    g := (guarded (Q sid) mark).g, gq := (guarded (Q sid) mark).gq, values := (guarded (Q sid) mark).values } := rfl
  rw [this, e1, e2, e3]

theorem drawn_full (w : Fin 6 → ℤ) {N a k : ℕ} (h : a + 4096 * used w ≤ N) (hk : k < 256) :
    drawn w (.replicate N 255) a k = 0 := Finset.sum_eq_zero fun m hm => by
  have := Finset.mem_range.1 hm
  rw [word128, List.drop_replicate, List.take_replicate, min_eq_left (by omega),
    show Refine.Nilas.base (number (List.replicate 16 255)) = 0 by decide +kernel, mul_zero]
theorem sam_zero (b : Fin trio.G.Λ) : (trio.sam b fun _ => 255).1 = 0 := by
  have u : ∀ w, used w ≤ 6 := fun w => (List.takeWhile_sublist _).length_le.trans (by simp)
  have all : ∀ N n : ℕ, n ≤ N → first ((List.ofFn fun _ : Fin N => (255 : Fin 256))[·]!) n = .replicate n 255 := fun N n h =>
    List.ext_getElem (by simp [first]) fun i hi _ => by
      have hi : i < n := by simpa [first] using hi
      simp [first, show i < N by omega]
  have e := all 270336 (trio.reads b.val) (by
    have := u (trio.scales b.val).1; have := u (trio.scales b.val).2
    rw [Setting.reads]; omega)
  funext i
  simp only [Setting.sam, e, drawnVec]
  refine drawn_full _ ?_ (Nat.mod_lt _ (by norm_num))
  have : i.val / 256 + 1 ≤ 5 := by have := i.isLt; omega
  have := Nat.mul_le_mul_left (4096 * used (trio.scales b.val).1) this
  rw [Setting.reads]; rw [Nat.mul_succ] at this; omega
theorem holding_nil (i l : Fin 4) : Nil (holding T0 κ0 i l) := by
  refine (nil_flatten fun b => ((nil_ofFn fun j => ?_).append (nil_ofFn fun j => ?_)).append (nil_ofFn fun j => ?_)).append
    (nil_ofFn fun j => ?_)
  · simp [_root_.RangeKeys.Full.poly, seedOf, T0]
  · simp [_root_.RangeKeys.Coins.share, coins, T0]
  · simp [_root_.RangeKeys.Coins.share, coins, T0, sam_zero, modq]
  · simp [_root_.RangeKeys.Full.poly, T0]
theorem streams_nil (l : Fin 4) (m : ℕ) : Nil (streamsOf T0 a0 κ0 l R0 m) := by
  unfold streamsOf; split
  · split
    · exact holding_nil _ _
    · exact nil_ofFn fun _ => rfl
  · exact nil_nil
theorem sealed_nil {O : Oracles} (h : O.encaps = quiet.encaps) {P parts coins keys} (hc : Nil coins)
    (e : sealAll O g0 P parts coins = .ok keys) (m : ℕ) : Nil keys[m]!.2 := by
  unfold sealAll at e; split at e <;> cases e
  by_cases c : m < 4
  · rw [show m = m + 1 - 1 from rfl, Group.parties, upto_get _ (Nat.succ_pos m) (show m + 1 ≤ g0.n from c), sealFor]
    split
    · rw [h]; exact nil_zeros _
    · exact hc.cut _ _
  · rw [getElem!_neg _ m (by simpa [Group.parties, n0] using c)]; exact nil_nil
/-- All links of the notes have zero secrets and streams. -/
def Calm (t : Notes) : Prop := ∀ m, ∀ k ∈ t.links m, Nil k.secret ∧ Nil k.stream
theorem for_Q {s : State trio} (h : ∀ j, Calm (s.notes κ0 j)) (l : Fin 4) (x : Local) (c : Ask) :
    oraclesFor T0 a0 k0 s κ0 l R0 x c = Q x.sid := by
  unfold oraclesFor; split
  · refine guarded_Q fun l' z e he => ?_
    split at he
    · cases he; exact ⟨.inl (And.left ‹_›), nil_ofFn fun _ => rfl, nil_ofFn fun _ => rfl,
        (nil_flatten fun _ => nil_ofFn fun _ => rfl).append (nil_ofFn fun _ => rfl)⟩
    split at he <;> cases he
    refine ⟨.inr (And.left ‹_›), nil_nil, ?_, streams_nil _ _⟩
    unfold secretsOf; dsimp only
    cases e : (_ >>= _ : Except range_keys.Abort _) with
    | error => exact nil_nil
    | ok keys => obtain ⟨P, -, e⟩ := bind_ok e; exact sealed_nil (O := based trio a0) (coins := R0.coins) rfl (nil_ofFn fun _ => rfl) e _
  · refine guarded_Q fun l' z e he => ?_
    obtain ⟨k, hk, he⟩ := Option.mem_bind_iff.1 he
    split at he <;> cases he
    dsimp only at hk
    split at hk
    · exact ⟨.inr (And.left ‹_›), nil_nil, h _ _ k hk⟩
    · cases hk
  · rfl

end Refine.RangeKeys.Witness
