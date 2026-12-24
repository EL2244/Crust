import Stateless.Steps.Proof.Realizes.Lock.Sem
import Stateless.Steps.Proof.Realizes.Reads
import Stateless.Steps.Proof.Completes.Last
import Stateless.Steps.Proof.Adder.Computes
/-! # Two runs in step: facts on the adder

Sums of shares and of dealt halves over the rounds, the opened values of a run in which each share is the honest one, the masks of
the top bits, and the rounding that the game of sessions shows. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Adder (Bit bit)
open Stateless.Sessions (Index Item Pieces label)
open Honest (at_lt at_add output_congr κ_le_opens)

variable {P : Setup} {s : Sess} {k : Fin 64} {i : Fin 1536}

/-! ## Sums over the rounds -/
theorem at_sum (t : Finset ℕ) (f : ℕ → Planes) (k : Fin 64) (i : Fin 1536) (j : ℕ) :
    (∑ m ∈ t, f m).at k i j = ∑ m ∈ t, (f m).at k i j := by
  unfold Planes.at; split_ifs
  · simp only [Finset.sum_apply]
  · simp
theorem opens_lt {j : ℕ} {o : Opening} (e : s.C.opens[j]? = some o) : j < 256 :=
  (List.getElem?_eq_some_iff.1 e).1.trans_le s.order.opens_le
/-- The shares of all rounds add up, at an opening, to its share. -/
theorem sum_sharesAt (hu : s.Uses k i) (y : Place) (h : Fin 64 → Fin 1536 → List Bit) (r : Fin 64 → Fin 1536 → ℕ) (x : Planes)
    {j : ℕ} {o : Opening} (e : s.C.opens[j]? = some o) :
    (∑ m ∈ Icc 1 (s.C.E + 1), sharesAt s y m h r x).at k i j = s.C.share (one y) (h k i) (r k i) (x.at k i) o := by
  have ho := s.order.opens e
  rw [at_sum, sum_eq_single o.round]
  · rw [at_lt _ _ _ (opens_lt e), sharesAt, if_pos ⟨hu, Circuit.opensIn_iff.2 ⟨o, e, rfl⟩⟩]
    simp only [e, Option.elim_some]
  · intro m _ ne
    rw [at_lt _ _ _ (opens_lt e), sharesAt, if_neg]
    rintro ⟨-, c⟩
    obtain ⟨o', e', rfl⟩ := Circuit.opensIn_iff.1 c
    exact ne (by rw [Option.some.inj (e'.symm.trans e)])
  · exact fun c => absurd (mem_Icc.2 ⟨ho.1, ho.2.1⟩) c
/-- The dealt halves of all rounds add up, at a dealt wire, to its half. -/
theorem sum_dealtAt (hu : s.Uses k i) (h : Fin 64 → Fin 1536 → List Bit) {m w : ℕ} (e : s.C.dealtIn m w) :
    (∑ m ∈ range (s.C.E + 1), dealtAt s m h).at k i w = (h k i).getD w 0 := by
  obtain ⟨y, z, l, e'⟩ := Circuit.dealtIn_iff.1 e
  have lt : w < 256 := (Circuit.lt_of_gate e').trans_le s.order.gates_le
  rw [at_sum, sum_eq_single m]
  · rw [at_lt _ _ _ lt, dealtAt, if_pos ⟨hu, e⟩]
  · intro m' _ ne
    rw [at_lt _ _ _ lt, dealtAt, if_neg]
    rintro ⟨-, c⟩
    obtain ⟨y', z', l', c⟩ := Circuit.dealtIn_iff.1 c
    exact ne (Prod.mk.inj (Option.some.inj (c.symm.trans e'))).1
  · exact fun c => absurd (mem_range.2 (Nat.lt_succ_of_le (s.order.deal e').1)) c
/-- On the halves that the dealer's steps give, `E₂` forms the same halves. -/
theorem half₂_dealt (hu : s.Uses k i) (F : Pieces) (A : Mat) (l : Dig) (stA stB : ℕ → Planes) :
    half₂ F A s l stB (∑ m ∈ range (s.C.E + 1), dealtAt s m (dealt₂ F A s l stA stB)) k i = dealt₂ F A s l stA stB k i :=
  s.order.second_eq_dealt _ _ fun _ _ e => sum_dealtAt hu _ e
/-- Values that are the sums of the honest shares on them are the opened values. -/
theorem opened_of_shares {C : Circuit} (hO : C.Order) {h₁ h₂ : List Bit} {r : ℕ} {e : ℕ → Bit}
    (H : ∀ j o, C.opens[j]? = some o → e j = C.share 1 h₁ r e o + C.share 0 h₂ r e o) :
    ∀ j < C.opens.length, e j = C.opened h₁ h₂ r (C.E + 1) j := by
  have key (n : ℕ) : ∀ j o, C.opens[j]? = some o → o.round < n → e j = C.opened h₁ h₂ r (C.E + 1) j := by
    induction n with
    | zero => exact fun _ _ _ c => nomatch c
    | succ n ih =>
      intro j o c hr
      have b := Circuit.before_congr (n := o.round) fun j' o' c' hr' => ih j' o' c' (by omega)
      rw [H j o c, hO.opened_eq _ _ _ c, Circuit.share_congr b (fun _ _ => rfl) rfl, Circuit.share_congr b (fun _ _ => rfl) rfl]
  exact fun j hj => key _ j _ (List.getElem?_eq_getElem hj) (Nat.lt_succ_self _)
/-- A message in its shape has no bit at an opening of another round. -/
theorem shape_at_opening {m : ℕ} {x y : Place} (hx : x ≠ 0) (hm : m ≠ s.C.E + 3) (b : Body P) {j : ℕ} {o : Opening}
    (e : s.C.opens[j]? = some o) (ne : o.round ≠ m) : (shape s m x y b).1.at k i j = 0 := by
  rw [at_lt _ _ _ (opens_lt e)]
  simp only [shape, if_neg hx, decide_eq_true_eq]
  refine if_neg ?_
  rintro ⟨-, -, c | c⟩
  · obtain ⟨o', e', c⟩ := Circuit.opensIn_iff.1 c
    exact ne (by rw [← Option.some.inj (e'.symm.trans e), c])
  · exact hm c.1

/-! ## The masks of the top bits -/
theorem eta_eq {C : Circuit} (hO : C.Order) {h h' : List Bit} (H : ∀ w n, C.gates[w]? = some (n, .mask) → h.getD w 0 = h'.getD w 0)
    (t : ℕ) : C.eta h t = C.eta h' t := by
  unfold Circuit.eta
  rcases e : C.opens[C.topAt t]? with _ | o
  · rfl
  · exact H _ _ (hO.opens e).2.2.2.1
theorem eta_half₁ (F F' : Pieces) (A : Mat) (l : Dig) (st : ℕ → Planes) (t : ℕ) :
    s.C.eta (half₁ F A s l st k i) t = s.C.eta (half₁ F' A s l st k i) t :=
  eta_eq s.order (fun _ _ e => (s.order.first _ _ e).trans (s.order.first _ _ e).symm) t
theorem eta_half₂ (F F' : Pieces) (A : Mat) (l : Dig) (st : ℕ → Planes) (got got' : Planes) (t : ℕ) :
    s.C.eta (half₂ F A s l st got k i) t = s.C.eta (half₂ F' A s l st got' k i) t :=
  eta_eq s.order (fun _ _ e => (s.order.second _ _ _ e).trans (s.order.second _ _ _ e).symm) t
theorem eta_dealt₂ (F F' : Pieces) (A : Mat) (l : Dig) (stA stA' st : ℕ → Planes) (t : ℕ) :
    s.C.eta (dealt₂ F A s l stA st k i) t = s.C.eta (dealt₂ F' A s l stA' st k i) t :=
  eta_eq s.order (fun _ _ e => (s.order.dealt _ _ _ e).trans (s.order.dealt _ _ _ e).symm) t
theorem topsOf_congr {h h' : Fin 64 → Fin 1536 → List Bit} (H : ∀ k i, s.Uses k i → ∀ t, s.C.eta (h k i) t = s.C.eta (h' k i) t) :
    topsOf s h = topsOf s h' := by
  funext k i t
  simp only [topsOf]
  split_ifs with c
  · exact H k i c.1 t
  · rfl
theorem topAt_lt {t : ℕ} (ht : t < s.C.κ) : s.C.topAt t < s.C.opens.length := by
  have : s.C.κ ≤ s.C.opens.length := κ_le_opens _ _
  unfold Circuit.topAt; omega
/-- The top bits can be read back from the output. -/
theorem bit_lessTop {κ b r v t : ℕ} (hκ : κ ≤ 4) (x : ℕ → Bit) (ht : t < κ)
    (h : (((List.range κ).map fun j => (x j).val * 2 ^ j).sum + r / 2 ^ b) % 2 ^ κ = v % 2 ^ κ) :
    bit ((v + 2 ^ κ * r - r / 2 ^ b) % 2 ^ κ) t = x t := by
  have le : r / 2 ^ b ≤ r := Nat.div_le_self _ _
  have lt (j : ℕ) : (x j).val < 2 := ZMod.val_lt _
  have e : (v + 2 ^ κ * r - r / 2 ^ b) % 2 ^ κ = ((List.range κ).map fun j => (x j).val * 2 ^ j).sum := by
    generalize r / 2 ^ b = u at *
    have := lt 0; have := lt 1; have := lt 2; have := lt 3
    interval_cases κ <;> simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, List.nil_append] at h ⊢ <;> omega
  rw [e]
  interval_cases κ <;> interval_cases t <;> simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, List.nil_append] <;> generalize x 0 = a <;> (try generalize x 1 = c) <;>
    (try generalize x 2 = d) <;> (try generalize x 3 = f) <;> decide +revert

/-! ## Pieces and roundings -/
namespace Fix
variable {X : Fix P} {F : Pieces} {l : Dig}
variable (X) in
/-- The pieces are the true ones but for those of `J`. -/
def OffJ (F : Pieces) : Prop := ∀ l ν j, j ≠ X.J → (F l ν).1 j = (X.F l ν).1 j ∧ ∀ a, (F l ν).2 a j = (X.F l ν).2 a j
theorem offJ_one : X.OffJ X.one.F := fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩
theorem offJ_two (hX : X.Ok) : X.OffJ X.two.F := fun l ν j hj =>
  ⟨(update_of_ne hj _ _).trans (hX.nonce l ν j hj).symm, fun a => (update_of_ne hj _ _).trans (hX.attempt l ν a j hj).symm⟩
theorem OffJ.index (h : X.OffJ F) {j : Party} (hj : j ≠ X.J) : pieceIndex X.A s l F j = pieceIndex X.A s l X.F j := by
  funext k i
  simp only [pieceIndex, (h l _ j hj).1, (h l _ j hj).2]
theorem OffJ.half₁ (h : X.OffJ F) (hj : s.S.E₂ ≠ X.J) : half₁ F X.A s l = half₁ X.F X.A s l := by
  funext st k i; rw [Ops.half₁, h.index hj]; rfl
theorem OffJ.half₂ (h : X.OffJ F) (hj : s.S.E₁ ≠ X.J) : half₂ F X.A s l = half₂ X.F X.A s l := by
  funext st got k i; rw [Ops.half₂, h.index hj]; rfl
theorem OffJ.r (h : X.OffJ F) (hj : s.S.E₁ = X.J ∨ s.S.E₂ = X.J) : X.r F s l = X.r X.F s l := by
  funext k i
  refine congrArg (· + _) (sum_congr rfl fun j m => congrFun₂ (h.index ?_) k i)
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at m
  rintro rfl
  exact hj.elim (fun e => m.2.1 e.symm) fun e => m.2.2 e.symm
/-- The number `r` reads the roundings of listed nonces alone. -/
theorem publicPart_true {g : Index → Vec 5 (ZMod 8)} (hg : s.kind = .attempts → ∀ x ∈ s.list, g x.1 = X.g l x.1) (hu : s.Uses k i) :
    publicPart X.A s l F g k i = X.r F s l k i := by
  unfold r publicPart
  split
  · rfl
  · rename_i hk
    rw [hg hk (s.item k) (by rw [Sess.item, List.getD_eq_getElem _ _ hu.1]; exact List.getElem_mem _)]
/-- **What the game of sessions shows** is the rounding of the true inputs. -/
theorem shown_at (hv : s.Valid) (mu : Bytes) (hu : s.Uses k i) : (X.shown s mu).1 (s.item k) i =
    (pieceIndex X.A s (label mu) X.F s.S.E₂ k i + pieceIndex X.A s (label mu) X.F s.S.E₁ k i + X.r X.F s (label mu) k i) /
      2 ^ s.C.b % 2 ^ s.C.κ := by
  have hx : s.item k ∈ s.list := by rw [Sess.item, List.getD_eq_getElem _ _ hu.1]; exact List.getElem_mem _
  have sum (c : ℕ) : pieceIndex X.A s (label mu) X.F s.S.E₂ k i + pieceIndex X.A s (label mu) X.F s.S.E₁ k i +
      (∑ j ∈ univ \ {s.S.E₁, s.S.E₂}, pieceIndex X.A s (label mu) X.F j k i + c) = ∑ j, pieceIndex X.A s (label mu) X.F j k i + c := by
    rw [← sum_sdiff (subset_univ {s.S.E₁, s.S.E₂}), sum_pair hv.1.2.2]
    omega
  have hl := Sess.mem_list.1 hx
  have hi := hu.2
  rw [r, publicPart, sum]
  rcases hk : s.kind with _ | _
  · have ⟨_, hr, _⟩ := hl
    simp only [Sess.width, hk] at hi
    simp only [shown, hk, pieceIndex, Sess.C, dif_pos (show (i : ℕ) < 5 * 256 from hi), Option.mem_def.1 hr, Option.isSome_some,
      if_true]
    rw [show (circuitOf .nonces s.plan).b = 17 by cases s.plan <;> rfl,
      show 2 ^ (circuitOf .nonces s.plan).κ = 8 by cases s.plan <;> rfl, ← ZMod.val_natCast]
    rfl
  · simp only [shown, hk, pieceIndex, Sess.C, if_pos hl]
    rw [show (circuitOf .attempts s.plan).b = 15 by cases s.plan <;> rfl,
      show 2 ^ (circuitOf .attempts s.plan).κ = 16 by cases s.plan <;> rfl, ← ZMod.val_natCast]
    exact congrArg (fun n : ℕ => ((n / 2 ^ 15 : ℕ) : ZMod 16).val) (by simp only [Fix.g]; ring)
end Fix
end Stateless.Steps.Ops
