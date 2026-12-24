import Gyre.Records.Quantum.Proof.SplitHops
import Gyre.Records.Quantum.Proof.Count
/-! # An honest read at an address that has not dealt meets a drawn key by chance alone -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Function Prog Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open Gyre.Keyed.Typed.Lifted (Route split_off spot)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β X : Type} {Y : X → Type}

/-- The batch and the two numbers of a read under a key. -/
def readEnds : In p π → Digest × ℕ × ℕ
  | .kappa _ sid i l | .stream _ sid i l | .half _ sid i l | .tagKey _ sid i l | .tag _ sid i l _ | .pad _ sid i l .. => (sid, i, l)
  | _ => (0, 0, 0)
/-- The key of the read is the drawn key `a`, the key of tags `t` or the key of pads `s`, at an address outside `D`. -/
def judge (D : List Address) (a t s : Key) : In p π → Prop
  | .kappa k sid i l | .stream k sid i l | .half k sid i l | .tagKey k sid i l => l ≤ p.T ∧ (sid, i) ∉ D ∧ a = k
  | .tag k sid i l _ => l ≤ p.T ∧ (sid, i) ∉ D ∧ k = t
  | .pad k sid i l .. => i ≠ l ∧ l ≤ p.T ∧ i ≤ p.T ∧ ((sid, i) ∉ D ∨ (sid, l) ∉ D) ∧ k = s
  | _ => False
/-- The test on given rows `K` and given keys `G` of tags and pads. -/
def Hits (K : Site → Row p) (G : Bool → Key → Digest → ℕ → ℕ → Key) (e : List Address × In p π) : Prop :=
  let (sid, i, l) := readEnds e.2
  let a := nth (K (sid, i)) l
  q ≤ i ∨ q ≤ l ∨ judge e.1 a (G false a sid i l) (G true a sid i l + G true (nth (K (sid, l)) i) sid l i) e.2
/-- The same test, which reads the tables. -/
def aims (e : List Address × In p π) : One p π Prop :=
  let (sid, i, l) := readEnds e.2
  let row (a : Site) : One p π (Row p) := call (R := Two In.Out fun _ => Row p) (.inr a)
  let read (x : In p π) : One p π x.Out := call (R := Two In.Out fun _ => Row p) (.inl x)
  if q ≤ i ∨ q ≤ l then pure True else do
    let a := nth (← row (sid, i)) l
    let a' := nth (← row (sid, l)) i
    let t : Key ← read (.tagKey a sid i l)
    let s : Key ← read (.half a sid i l)
    let s' : Key ← read (.half a' sid l i)
    pure (judge e.1 a t (s + s') e.2)
def anyAim : List (List Address × In p π) → One p π Prop
  | [] => pure False
  | e :: R => do let a ← aims e; let b ← anyAim R; pure (a ∨ b)
theorem anyAim_via (f : (y : In p π ⊕ Site) → Prog X Y (Two In.Out (fun _ => Row p) y)) (K G) (hK : ∀ a, f (.inr a) = pure (K a))
    (ht : ∀ k sid i l, i < q → l < q → f (.inl (.tagKey k sid i l)) = pure (G false k sid i l))
    (hs : ∀ k sid i l, i < q → l < q → f (.inl (.half k sid i l)) = pure (G true k sid i l)) (R) :
    (anyAim R).via f = pure (∃ e ∈ R, Hits K G e) := by
  have one (e : List Address × In p π) : (aims e).via f = pure (Hits K G e) := by
    unfold aims Hits
    generalize readEnds e.2 = y
    obtain ⟨sid, i, l⟩ := y
    dsimp only
    split
    · rename_i c; rw [eq_true (or_assoc.1 (.inl c))]; rfl
    · rename_i c
      have ⟨c₁, c₂⟩ := not_or.1 c
      simp only [via_bind, via_call, via_pure, hK, pure_bind, ht _ _ _ _ (not_le.1 c₁) (not_le.1 c₂), hs _ _ _ _ (not_le.1 c₁) (not_le.1 c₂),
        hs _ _ _ _ (not_le.1 c₂) (not_le.1 c₁), c₁, c₂, false_or]
  induction R with
  | nil => simp [anyAim]
  | cons e R ih => simp [anyAim, one, ih]
theorem card_key : (Fintype.card Key : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
theorem whole_set (K : Type) [Fintype K] [Nonempty K] : ∃ n : ℕ, 1 ≤ n ∧ (∀ S : Set K, S.encard ≤ n) ∧ (n : ℝ≥0∞) = Fintype.card K :=
  ⟨_, Fintype.card_pos, fun _ => Set.encard_le_card.trans_eq ENat.card_eq_coe_fintype_card, rfl⟩
theorem site_address {sid : Digest} {i : ℕ} (h : ¬ q ≤ i) : Site.address (sid, i) = (sid, i) :=
  congrArg _ (ZMod.val_cast_of_lt (not_le.1 h))
theorem hit_one (G) (m : ℕ) (hm : 1 ≤ m) (hG : ∀ b sid i l v, ¬ q ≤ i → ¬ q ≤ l → {k | G b k sid i l = v}.encard ≤ m) (D : List Address) (x : In p π)
    (hx : (odd none (.inr x) && !isNonce (.inr x)) = false) {i₀ : Fintype (Site → Row p)} (S : Set Site) (hS : ∀ s, s ∈ S ↔ s.address ∈ D) (a : Site → Row p) :
    mean (@unif (Site → Row p) i₀ _) (fun b => Common.ind (Hits (S.piecewise a b) G (D, x))) ≤ m / 2 ^ 256 := by
  have none' {P : (Site → Row p) → Prop} (h : ∀ K, ¬ P K) : mean (@unif (Site → Row p) i₀ _) (fun b => Common.ind (P b)) ≤ m / 2 ^ 256 :=
    mean_le _ fun b _ => (ind_neg (h b)).trans_le zero_le
  have at' {l : ℕ} (hl : l ≤ p.T) {i : DecidableEq _} (v : Row p) (k) : nth (@update _ _ i v ⟨l, Nat.lt_succ_of_le hl⟩ k) l = k := by
    simp [nth, Nat.lt_succ_of_le hl]
  have out {sid : Digest} {i : ℕ} (hi : ¬ q ≤ i) (h : (sid, i) ∉ D) : ((sid, (i : Fq)) : Site) ∉ S := by rwa [hS, site_address hi]
  cases x
  case kappa k sid i l | stream k sid i l | half k sid i l | tagKey k sid i l =>
    obtain ⟨hi, hl⟩ : ¬ q ≤ i ∧ ¬ q ≤ l := by simpa [odd, isNonce] using hx
    simp only [Hits, readEnds, judge, hi, hl, false_or]
    by_cases c : l ≤ p.T ∧ (sid, i) ∉ D
    · rw [← card_key]
      refine site_le S a (out hi c.2) ⟨l, Nat.lt_succ_of_le c.1⟩ (fun K => l ≤ p.T ∧ (sid, i) ∉ D ∧ nth (K (sid, i)) l = k) m fun K => ?_
      refine le_trans (Set.encard_le_encard (t := {k}) fun k' h => ?_) (by simpa using hm)
      simpa only [update_self, at' c.1, Set.mem_singleton_iff] using h.2.2
    · exact none' fun K h => c ⟨h.1, h.2.1⟩
  case tag k sid i l y =>
    obtain ⟨hi, hl⟩ : ¬ q ≤ i ∧ ¬ q ≤ l := by simpa [odd, isNonce] using hx
    simp only [Hits, readEnds, judge, hi, hl, false_or]
    by_cases c : l ≤ p.T ∧ (sid, i) ∉ D
    · rw [← card_key]
      refine site_le S a (out hi c.2) ⟨l, Nat.lt_succ_of_le c.1⟩
        (fun K => l ≤ p.T ∧ (sid, i) ∉ D ∧ k = G false (nth (K (sid, i)) l) sid i l) m fun K => ?_
      refine le_trans (Set.encard_le_encard fun k' h => ?_) (hG false sid i l k hi hl)
      simpa only [update_self, at' c.1, Set.mem_setOf] using h.2.2.symm
    · exact none' fun K h => c ⟨h.1, h.2.1⟩
  case pad k sid i l d b =>
    obtain ⟨hi, hl⟩ : ¬ q ≤ i ∧ ¬ q ≤ l := by simpa [odd, isNonce] using hx
    simp only [Hits, readEnds, judge, hi, hl, false_or]
    by_cases c : i ≠ l ∧ l ≤ p.T ∧ i ≤ p.T ∧ ((sid, i) ∉ D ∨ (sid, l) ∉ D)
    swap; · exact none' fun K h => c ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    have ne : ((sid, (i : Fq)) : Site) ≠ (sid, (l : Fq)) := fun e => c.1 (Prod.mk.inj
      ((site_address hi).symm.trans ((congrArg Site.address e).trans (site_address hl)))).2
    let P (K : Site → Row p) := i ≠ l ∧ l ≤ p.T ∧ i ≤ p.T ∧ ((sid, i) ∉ D ∨ (sid, l) ∉ D) ∧
      k = G true (nth (K (sid, i)) l) sid i l + G true (nth (K (sid, l)) i) sid l i
    rw [← card_key]
    rcases c.2.2.2 with e | e
    · refine site_le S a (out hi e) ⟨l, Nat.lt_succ_of_le c.2.1⟩ P m fun K => ?_
      refine le_trans (Set.encard_le_encard fun k' h => ?_) (hG true sid i l (k - G true (nth (K (sid, l)) i) sid l i) hi hl)
      simpa only [update_self, at' c.2.1, ne_eq, ne.symm, not_false_eq_true, update_of_ne, Set.mem_setOf, eq_sub_iff_add_eq] using h.2.2.2.2.symm
    · refine site_le S a (out hl e) ⟨i, Nat.lt_succ_of_le c.2.2.1⟩ P m fun K => ?_
      refine le_trans (Set.encard_le_encard fun k' h => ?_) (hG true sid l i (k - G true (nth (K (sid, i)) l) sid i l) hl hi)
      simpa only [update_self, at' c.2.2.1, ne_eq, ne, not_false_eq_true, update_of_ne, Set.mem_setOf, eq_sub_iff_add_eq'] using h.2.2.2.2.symm
  all_goals exact none' fun K h => by simp [Hits, readEnds, judge, q] at h
theorem traced_leaves {o : Service p.N π ⊕ In p π → Bool} {c : Code p π α} {n : ℕ} (hn : c.Calls Sum.isRight n) (ho : c.Calls o 0) (r) :
    Leaves (fun y => ∃ w, y.2 = w ++ r ∧ w.length ≤ n ∧ ∀ x ∈ w, o (.inr x) = false) (traced c r) := by
  induction c generalizing n r with
  | ret a => exact ⟨[], rfl, Nat.zero_le _, by simp⟩
  | draw l k ih => exact fun b => ih b (hn b) (ho b) r
  | ask x k ih =>
    have e : o x = false := by simpa using ho.1
    have ho' (v) : (k v).Calls o 0 := by simpa using ho.2 v
    rcases x with x | x
    · exact fun v => ih v (hn.2 v) (ho' v) r
    · refine fun v => Gyre.Engine.leaves_mono ?_ (ih v (hn.2 v) (ho' v) (x :: r))
      rintro y ⟨w, e₁, e₂, e₃⟩
      have := hn.1
      refine ⟨w ++ [x], by simp [e₁], by simp at this e₂ ⊢; omega, fun a ha => ?_⟩
      rcases List.mem_append.1 ha with h | h
      exacts [e₃ a h, by rw [List.mem_singleton.1 h, e]]
theorem leaves_served {Q σ : Type} {R : Q → Type} {P : α → Prop} {c : Prog Q R α} (hc : Leaves P c) (h : (x : Q) → σ → Prog X Y (R x × σ)) (s) :
    Leaves (fun y => P y.1) (c.serve h s) := by
  induction c generalizing s with
  | ret a => exact hc
  | draw l k ih => exact fun b => ih b (hc b) s
  | ask x k ih => exact Gyre.Engine.leaves_bind_all _ fun r => ih r.1 (hc r.1) r.2
variable (z : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
variable [Inhabited π.kem.EK]
theorem open_adds (rd non key) (x) (u : Real p π × Trace p π) : Leaves (fun r => ∃ w : List (In p π), r.2.2.2 = w.map (r.2.2.1, ·) ++ u.2.2 ∧
      w.length ≤ x.isRight.toNat * busy p ∧ ∀ y ∈ w, (odd none (.inr y) && !isNonce (.inr y)) = false)
    (hostOpen (X := X) (Y := Y) z enc mat Γ H E rd non key x u) := by
  rcases x with x | mv
  · cases x <;> first | exact ⟨[], rfl, Nat.zero_le _, by simp⟩ | exact Gyre.Engine.leaves_bind_all _ fun _ => ⟨[], rfl, Nat.zero_le _, by simp⟩
  rcases deal_cases mv u.1.1.toState with ⟨n, M, a, o, x, rfl, hx⟩ | hd
  · simp only [hostOpen, moveG_deal _ _ _ _ _ _ _ _ _ hx]
    refine Gyre.Engine.leaves_bind_all _ fun r => ?_
    cases r.1 with
    | none => exact ⟨[], rfl, Nat.zero_le _, by simp⟩
    | some y => exact Gyre.Engine.leaves_bind_all _ fun _ => Gyre.Engine.leaves_bind_all _ fun _ => ⟨[], rfl, Nat.zero_le _, by simp⟩
  · simp only [hostOpen, moveG_other _ _ _ _ _ _ _ _ _ hd]
    refine Gyre.Late.leaves_seq (leaves_served (traced_leaves (busy_driveM enc mat Γ H E z.public mv u.1.1)
      (fresh_driveM enc mat Γ H E z.public mv u.1.1 hd).small []) _ _) ?_
    rintro y ⟨w, e₁, e₂, e₃⟩
    exact ⟨w, by simp [e₁], by simpa using e₂, e₃⟩
variable (𝒜 : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) (a : ℕ) (ha : Law.Calls Sum.isRight 𝒜 a)
include ha
theorem hit_rowed (rd non G) (m : ℕ) (hm : 1 ≤ m) (hG : ∀ b sid i l v, ¬ q ≤ i → ¬ q ≤ l → {k | G b k sid i l = v}.encard ≤ m) :
    (mean (unif (Site → Row p)) fun K => mean (lawWith (rowed z enc mat Γ H E rd non K) 𝒜 ((.start, [], []), fun _ => none)) fun r =>
      Common.ind (∃ e ∈ r.2.1.2.2, Hits K G e)) ≤ a * (busy p * (m / 2 ^ 256)) := by
  have := guess_le (rowed z enc mat Γ H E rd non) SpentSites (fun u K => (u.1.2.2.map fun e => Common.ind (Hits K G e)).sum) Sum.isRight
    (busy p * (m / 2 ^ 256)) (fun K x u r hr => ⟨rowed_keeps z enc mat Γ H E rd non K x u r hr, fun b => ?_⟩) (rowed_reads z enc mat Γ H E rd non)
    𝒜 a ha ((.start, [], []), fun _ => none) 0
  · have e (K : Site → Row p) : (SpentSites (p := p) (π := π) ((.start, [], []), fun _ => none)).piecewise 0 K = K :=
      funext fun s => Set.piecewise_eq_of_notMem _ _ _ List.not_mem_nil
    simp only [e, List.map_nil, List.sum_nil, mean_const, zero_add] at this
    refine le_trans (mean_mono _ fun K _ => mean_mono _ fun r _ => ?_) this
    by_cases c : ∃ e ∈ r.2.1.2.2, Hits K G e
    · obtain ⟨e, he, c⟩ := c
      exact (ind_le_one _).trans ((ind_pos c).ge.trans (List.single_le_sum (by simp) _ (List.mem_map_of_mem he)))
    · exact (ind_neg c).trans_le zero_le
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨w, e₁, e₂, e₃⟩ := lawWith_leaves (open_adds z enc mat Γ H E rd non _ x u.1) _ y hy
    simp only [e₁, List.map_append, List.sum_append, mean_add]
    rw [add_comm]
    refine add_le_add le_rfl (le_trans ?_ (show (w.length : ℝ≥0∞) * (m / 2 ^ 256) ≤ _ by rw [← mul_assoc]; gcongr; exact_mod_cast e₂))
    clear e₁ e₂
    induction w with
    | nil => simp
    | cons v w ih =>
      simp only [List.map_cons, List.sum_cons, mean_add, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [add_comm]
      exact add_le_add (ih fun y hy => e₃ y (.tail _ hy)) (hit_one G m hm hG _ v (e₃ v (.head _)) _ (fun _ => .rfl) b)
omit ha
/-- The keys of tags and pads at points, as a finite family. -/
abbrev Bin := Bool × Digest × Fin q × Fin q
def aux₀ : Route (In.Out (p := p) (π := π)) (In.Out (p := p) (π := π)) fun _ : Bin × Key => Key
  | .half k sid i l => if h : i < q ∧ l < q then ⟨.inr ((true, sid, ⟨i, h.1⟩, ⟨l, h.2⟩), k), id⟩ else ⟨.inl (.half k sid i l), id⟩
  | .tagKey k sid i l => if h : i < q ∧ l < q then ⟨.inr ((false, sid, ⟨i, h.1⟩, ⟨l, h.2⟩), k), id⟩ else ⟨.inl (.tagKey k sid i l), id⟩
  | y => ⟨.inl y, id⟩
omit [Inhabited π.kem.EK] in
theorem aux₀_inj : Injective fun y : In p π => (aux₀ y).1 := by
  intro a b e
  cases a <;> cases b <;> simp only [aux₀] at e <;> (try split_ifs at e) <;> simp_all
def binned (g : Bin × Key → Key) (b : Bool) (k : Key) (sid : Digest) (i l : ℕ) : Key :=
  if h : i < q ∧ l < q then g ((b, sid, ⟨i, h.1⟩, ⟨l, h.2⟩), k) else 0
theorem load_small {i₀ : Fintype (Bin × Key → Key)} :
    mean (@unif (Bin × Key → Key) i₀ _) (fun g => Common.ind (∃ b v, ((256 : ℕ) : ℕ∞) ≤ {k | g (b, k) = v}.encard)) ≤ 1 / 2 ^ 256 := by
  have num (c f : ℕ) (hf : f ≠ 0) (h : c * 2 ^ 256 * 2 ^ 256 ≤ f) : (c : ℝ≥0∞) * 2 ^ 256 / f ≤ 1 / 2 ^ 256 := by
    rw [ENNReal.div_le_iff (Nat.cast_ne_zero.2 hf) (ENNReal.natCast_ne_top _), one_div, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by finiteness))]
    have := (Nat.cast_le (α := ℝ≥0∞)).2 h
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have c (n : ℕ) : Fintype.card (Bool × Digest × Fin n × Fin n) = 2 * (256 ^ 64 * (n * n)) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine (load_le 256).trans ?_
  rw [card_key, c q]
  exact num _ _ (Nat.factorial_ne_zero _) (by decide +kernel)
include ha
theorem hit_le (ν) : mean (lazy law₁ (onRows z enc mat Γ H E 𝒜 ν >>= fun r => (r, ·) <$> anyAim r.2.2.2) fun _ => none) (fun r => Common.ind r.2) ≤
    busy p * a / 2 ^ 248 := by
  rw [split_off law₁ In.law keys₀ (fun _ _ e => e) fun _ => PMF.map_id _]
  rw [mean_congr _ fun K _ => split_off In.law In.law aux₀ aux₀_inj (fun y => by
    cases y <;> first | exact PMF.map_id _ | (simp only [aux₀]; split <;> exact PMF.map_id _)) _ _, mean_comm]
  have each (g : Bin × Key → Key) (m : ℕ) (hm : 1 ≤ m) (hG : ∀ b v, {k | g (b, k) = v}.encard ≤ m) {i₀ : Fintype (Site → Row p)} :
      (mean (@unif (Site → Row p) i₀ _) fun K => mean (lazy In.law (((onRows z enc mat Γ H E 𝒜 ν >>= fun r => (r, ·) <$> anyAim r.2.2.2).via
        (keys₀.read K)).via (aux₀.read g)) fun _ => none) fun r => Common.ind r.2) ≤ a * (busy p * (m / 2 ^ 256)) := by
    refine le_trans (le_of_eq (unif_any fun K => ?_)) (hit_rowed z enc mat Γ H E 𝒜 a ha (aux₀.read g) (given ν) (binned g) m hm
      fun b sid i l v hi hl => by simpa only [binned, not_le.1 hi, not_le.1 hl, and_self, dif_pos] using hG _ v)
    have rd (x : In p π) : (keys₀.read K (.inl x)).via (aux₀.read g) = aux₀.read g x := bind_pure (aux₀.read g x)
    rw [via_via, via_bind, onRows_via]
    simp only [via_map, anyAim_via (fun y => (keys₀.read K y).via (aux₀.read g)) K (binned g) (fun _ => rfl)
      (fun k sid i l hi hl => by rw [rd]; simp only [Route.read, aux₀, binned, hi, hl, and_self, dif_pos]; rfl)
      (fun k sid i l hi hl => by rw [rd]; simp only [Route.read, aux₀, binned, hi, hl, and_self, dif_pos]; rfl), map_pure, rd]
    rw [Gyre.Late.Chain.lazy_ro, mean_map, bind_pure_comp, mean_lawWith_map, mean_lawWith_serve]
    rfl
  refine le_trans (mean_mono _ (g' := fun g => a * (busy p * (255 / 2 ^ 256 + Common.ind (∃ b v, ((256 : ℕ) : ℕ∞) ≤ {k | g (b, k) = v}.encard)))) fun g _ => ?_) ?_
  · by_cases c : ∃ b v, ((256 : ℕ) : ℕ∞) ≤ {k | g (b, k) = v}.encard
    · obtain ⟨n, h₁, h₂, h₃⟩ : ∃ n : ℕ, 1 ≤ n ∧ (∀ S : Set Key, S.encard ≤ n) ∧ (n : ℝ≥0∞) = 2 ^ 256 := whole_set Key |>.imp fun _ h =>
        ⟨h.1, h.2.1, h.2.2.trans card_key⟩
      refine (each g n h₁ fun b v => h₂ _).trans ?_
      rw [ind_pos c, h₃, ENNReal.div_self (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
      gcongr; exact le_add_self
    · refine (each g 255 (by omega) fun b v => ?_).trans (by gcongr; exact le_self_add)
      exact Order.le_of_lt_add_one (not_le.1 fun h => c ⟨b, v, le_of_eq_of_le (by norm_num) h⟩)
  · rw [mean_mul, mean_mul, mean_add, mean_const, ← mul_assoc, mul_comm (a : ℝ≥0∞), div_eq_mul_inv (_ * _)]
    gcongr
    refine (add_le_add le_rfl load_small).trans (le_of_eq ?_)
    rw [← ENNReal.add_div, show (255 + 1 : ℝ≥0∞) = 2 ^ 8 * 1 by norm_num, show (2 : ℝ≥0∞) ^ 256 = 2 ^ 8 * 2 ^ 248 by rw [← pow_add],
      ENNReal.mul_div_mul_left _ _ (by simp) (by finiteness), one_div]
end Gyre.Records.Typed.Lifted
