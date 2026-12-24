import RobustTables.Proof.Rate.RoughMoves
import RobustTables.Proof.Sound.Keeps

/-! # Few attempts with wide noise are given for lists -/
noncomputable section
namespace RobustTables.Rate
namespace Rough
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Luck (fore filled cellLaw Tabs tries)
open RobustTables.Luck.Frame (Walks)
open RobustTables.Rate.Ledgers (bk)
open scoped ENNReal
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key) (H : Bytes → Out) (ν : Shares → PMF Pair) (τ : Pair → ℝ≥0∞) (t e : ℝ≥0∞)

/-- The host of `flagged`. -/
def flagHost (x : Bytes ⊕ X.Move) (s : X.State × Prop) : X.Whole (Two (fun _ => Out) Firm.Move.Reply x × X.State × Prop) :=
  (fun r => (r.1, r.2, s.2 ∧ KeysLate s.1.1 x)) <$> host C C' Q key x s.1
theorem flagged_eq {α : Type} (A : X.Player α) : flagged C C' Q key A = A.serve (flagHost C C' Q key) (({}, {}, {}), True) := by
  unfold flagged; congr 1; funext x s; cases x <;> rfl
theorem played_flagged {α : Type} (A : X.Player α) : played C C' Q key A = (fun r => (r.1, r.2.1)) <$> flagged C C' Q key A := by
  rw [Luck.played_eq, flagged_eq]
  exact (serve_abs Prod.fst (h := flagHost C C' Q key) (h' := host C C' Q key) (fun x s => by simp [flagHost]) A (({}, {}, {}), True)).symm
/-- The attempts that are made. -/
def made (s : X.State) : Set Name := {a | .attempt a ∈ (bk s).made}
/-- The chance of wide noise on one attempt. -/
def one (s : X.State) (T : Tabs X) (a : Name) : ℝ≥0∞ :=
  if Named s.1 a then val C' H ν (s.1.at' (some (.attempt a))) a (s.2.2.nonces a).x T else if a ∈ made s then τ (s.2.2.nonces a).x else 0
def sum (s : X.State) (T : Tabs X) : ℝ≥0∞ := ∑' a, one C' H ν τ s T a + e * filled (Noisy (¬ Named s.1 ·)) T + t * ((Q : ℕ∞) - (made s).encard : ℕ∞)
/-- The potential. -/
def cost (u : (X.State × Prop) × Tabs X) : ℝ≥0∞ := if u.1.2 ∧ (made u.1.1).encard ≤ Q then sum C' Q H ν τ t e u.1.1 u.2 else 0
def Inv (u : (X.State × Prop) × Tabs X) : Prop := Sane C key u.1.1 ∧ (u.1.2 → ∀ a, u.2 (keyCell a) ≠ none → Named u.1.1.1 a)

variable {C C' Q key H ν τ t e} {ε : ℝ} (fine : X.Fine C C' ε) {x : Bytes ⊕ X.Move} {s : X.State} {T : Tabs X}
include fine
theorem kept (hs : Sane C key s) {r} (hr : r ∈ (lawWith (ro (cellLaw H ν)) (host C C' Q key x s) T).support) : Sane C key r.1.2 ∧ Later s r.1.2 := by
  obtain ⟨g, -, -, h⟩ := fixed_of_lazy (ν := cellLaw H ν) (T := T) (r := r.1) (by rw [lazy_eq_lawWith]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  exact (Sound.keeps p X C C' Q ε key g fine).2 x s r.1.1 r.1.2 h hs
omit fine in
theorem named_later {s' : X.State} (l : Later s s') {a} (h : Named s.1 a) : s'.1.names (some (.attempt a)) = s.1.names (some (.attempt a)) := by
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 h
  rw [hm, l.names _ _ hm]
theorem inv_step (x : Bytes ⊕ X.Move) (u : (X.State × Prop) × Tabs X) (hu : Inv C key u) :
    ∀ r ∈ (under (ro (cellLaw H ν)) (flagHost C C' Q key) x u).support, Inv C key r.2 := by
  intro r hr
  obtain ⟨_, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
  have k := kept fine hu.1 hy
  refine ⟨k.1, fun f a ha => ?_⟩
  have n : Named u.1.1.1 a := ((walks_mem _ (host_fair C C' Q key x _ fine.ok hu.1 f.2) hy).2 _ ha).elim (hu.2 f.1 a) fun z => z.1 a rfl
  exact (named_later k.2 n).trans_ne n

/-- A move that makes no attempt and names none. -/
theorem calm (hs : Sane C key s) (ht : KeysLate s.1 x) (same : ∀ r ∈ (lawWith (ro (cellLaw H ν)) (host C C' Q key x s) T).support,
    made r.1.2 ⊆ made s ∧ ∀ a, Named r.1.2.1 a → Named s.1 a) :
    mean (lawWith (ro (cellLaw H ν)) (host C C' Q key x s) T) (fun r => sum C' Q H ν τ t e r.1.2 r.2) ≤ sum C' Q H ν τ t e s T + (tries x).toNat * e := by
  refine (mean_mono (g' := fun r => ∑' a, one C' H ν τ s r.2 a + (e * filled (Noisy (¬ Named s.1 ·)) T + t * ((Q : ℕ∞) - (made s).encard : ℕ∞) +
    (tries x).toNat * e)) _ fun r hr => ?_).trans (le_of_eq ?_)
  · obtain ⟨-, l⟩ := kept fine hs hr
    obtain ⟨m, n⟩ := same r hr
    have em : made r.1.2 = made s := m.antisymm fun a h => l.made h
    have en (a) : Named r.1.2.1 a ↔ Named s.1 a := ⟨n a, fun h => (named_later l h).trans_ne h⟩
    have e₁ (a) : one C' H ν τ r.1.2 r.2 a = one C' H ν τ s r.2 a := by
      simp only [one, en, em]
      split_ifs with u v
      · rw [l.nonces a (hs.named _ u), Front.at', Front.at', named_later l u]
      · rw [l.nonces a v]
      · rfl
    have e₂ : filled (Noisy (¬ Named s.1 ·)) r.2 ≤ filled (Noisy (¬ Named s.1 ·)) T + ((tries x).toNat : ℕ) := by
      refine (Set.encard_le_encard (t := {z | Noisy (¬ Named s.1 ·) z ∧ T z ≠ none} ∪ {z | ∃ y, x = .inr (.ask y) ∧ z = fore y}) fun z hz =>
        ((walks_mem _ (host_fair C C' Q key x s fine.ok hs ht) hr).2 z hz.2).imp (And.intro hz.1) (·.2 hz.1)).trans ((Set.encard_union_le ..).trans (add_le_add_right ?_ _))
      by_cases a : ∃ y, x = .inr (.ask y)
      · obtain ⟨y, rfl⟩ := a
        exact (Set.encard_le_encard (t := {fore y}) fun _ h => by obtain ⟨_, ⟨⟩, rfl⟩ := h; rfl).trans (Set.encard_singleton _).le
      · exact (Set.encard_le_encard (t := ∅) fun _ h => by obtain ⟨y, h, -⟩ := h; exact (a ⟨y, h⟩).elim).trans (Set.encard_empty.trans_le zero_le)
    simp only [sum, e₁, em, en]
    rw [add_assoc, add_right_comm _ (t * _), mul_comm _ e, ← mul_add]
    gcongr
    exact_mod_cast ENat.toENNReal_le.2 e₂
  · rw [mean_add_const, mean_tsum, sum, add_assoc, add_assoc, add_assoc]
    refine congrArg (· + _) (tsum_congr fun a => ?_)
    unfold one
    split_ifs
    exacts [touch .., mean_const .., mean_const ..]

variable (hτ : ∀ (m : Wire.Named X.R) (a : Name) (x : Pair),
  mean (each p.N fun j => ν (fun i => some (m.share₁ C' a x.1 j i).val, fun i => some (m.share₂ C' a x.2 j i).val)) (bad a x) ≤ τ x)
include hτ in
/-- The points of an attempt are named. -/
theorem naming {F : X.Front} {W : X.Held} {V : Vault p} (hT : ∀ a, T (keyCell a) ≠ none → Named F a) {a m} (new : ¬ Named F a) (ma : a ∈ made (F, W, V))
    {F' : X.Front} (hF : F'.names = update F.names (some (.attempt a)) (some m)) :
    sum C' Q H ν τ t (.ofReal ε) (F', W, V) T ≤ sum C' Q H ν τ t (.ofReal ε) (F, W, V) T := by
  have off {b} (h : b ≠ a) : F'.names (some (.attempt b)) = F.names (some (.attempt b)) := by rw [hF, update_of_ne (by simpa using h)]
  have now : Named F' a := by rw [Named, hF, update_self]; nofun
  have split : filled (Noisy (· = a)) T + filled (Noisy (¬ Named F' ·)) T ≤ filled (Noisy (¬ Named F ·)) T := by
    rw [filled, filled, ← Set.encard_union_eq (Set.disjoint_left.2 ?_)]
    · refine Set.encard_le_encard ?_
      rintro z (⟨⟨b, j, η, c, u, rfl⟩, v⟩ | ⟨⟨b, j, η, c, u, w⟩, v⟩)
      · exact ⟨⟨b, j, η, c, u, new⟩, v⟩
      · exact ⟨⟨b, j, η, c, u, fun n => w ((off (by rintro rfl; exact new n)).trans_ne n)⟩, v⟩
    · rintro z ⟨⟨b, j, η, c, rfl, rfl⟩, -⟩ ⟨⟨_, _, _, _, u, w⟩, -⟩
      cases u; exact w now
  have each (b) : one C' H ν τ (F', W, V) T b ≤ one C' H ν τ (F, W, V) T b + if b = a then ENNReal.ofReal ε * (filled (Noisy (· = a)) T : ℝ≥0∞) else 0 := by
    by_cases h : b = a
    · subst h
      rw [one, one, if_pos now, if_neg new, if_pos ma, if_pos rfl]
      exact val_le C' H ν fine.ok (hτ ..) (by_contra fun n => new (hT _ n))
    · simp only [one, Named, Front.at', off h, if_neg h, add_zero]; rfl
  refine add_le_add_left ((add_le_add_left (ENNReal.tsum_le_tsum each) _).trans ?_) _
  rw [ENNReal.tsum_add, tsum_ite_eq, add_assoc, ← mul_add]
  gcongr
  exact_mod_cast ENat.toENNReal_le.2 split
omit fine in
/-- A nonce is drawn. -/
theorem making (ht : mean Row.three.table τ ≤ t) (hs : Sane C key s) {a k} (new : a ∉ made s) (cap : (made s).encard ≤ Q) (f : Prop) :
    mean (Vault.answer key (.nonce a k) s.2.2) (fun o => cost C' Q H ν τ t e (((s.1,
      { s.2.1 with desk := { s.2.1.desk with book := { bk s with made := insert (.attempt a) (bk s).made } } }, o.2), f), T)) ≤ sum C' Q H ν τ t e s T := by
  set W' : X.Held := { s.2.1 with desk := { s.2.1.desk with book := { bk s with made := insert (.attempt a) (bk s).made } } }
  have m (V) : made (s.1, W', V) = insert a (made s) := by ext b; simp [made, W', bk]
  by_cases c : (made s).encard + 1 ≤ Q
  swap
  · exact (mean_le _ fun o _ => (if_neg fun h => c (by rw [← Set.encard_insert_of_notMem new, ← m o.2]; exact h.2)).le).trans zero_le
  have left : t * (((Q : ℕ∞) - ((made s).encard + 1) : ℕ∞) : ℝ≥0∞) + t = t * ((Q : ℕ∞) - (made s).encard : ℕ∞) := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top Q) cap)
    rw [← hn] at c ⊢
    have c : n + 1 ≤ Q := by exact_mod_cast c
    rw [← mul_add_one]
    congr 1
    exact_mod_cast (by omega : Q - (n + 1) + 1 = Q - n)
  have un : ¬ Named s.1 a := fun n => new (hs.named _ n)
  simp only [Vault.answer, mean_bind', mean_pure']
  refine (mean_mono (g' := fun y => τ y + (∑' b, one C' H ν τ s T b + e * filled (Noisy (¬ Named s.1 ·)) T +
    t * ((Q : ℕ∞) - ((made s).encard + 1) : ℕ∞))) _ fun y _ => mean_le _ fun r _ => mean_le _ fun μ _ => ?_).trans ?_
  · refine le_trans (by unfold cost; split_ifs; exacts [le_rfl, zero_le]) ?_
    rw [sum, m, Set.encard_insert_of_notMem new, ← add_assoc, ← add_assoc]
    gcongr
    rw [← tsum_ite_eq a (fun _ => τ y), ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun b => ?_
    by_cases h : b = a
    · subst h
      simp only [one, if_neg un, m, Set.mem_insert_iff, true_or, if_true, update_self]
      exact le_self_add
    · simp only [one, m, Set.mem_insert_iff, h, false_or, update_of_ne h, if_false, zero_add]; rfl
  · rw [mean_add_const, sum, ← left, add_comm, ← add_assoc]
    exact add_le_add_right ht _
include hτ in
theorem cost_step (ht : mean Row.three.table τ ≤ t) (x : Bytes ⊕ X.Move) (u : (X.State × Prop) × Tabs X) (hu : Inv C key u) :
    mean (under (ro (cellLaw H ν)) (flagHost C C' Q key) x u) (fun r => cost C' Q H ν τ t (.ofReal ε) r.2) ≤
      cost C' Q H ν τ t (.ofReal ε) u + (tries x).toNat * .ofReal ε + (tries x).toNat * 0 := by
  obtain ⟨⟨s, f⟩, T⟩ := u
  rw [under, mean_map, flagHost, mean_lawWith_map, mul_zero, add_zero]
  dsimp only
  by_cases g : (f ∧ (made s).encard ≤ Q) ∧ KeysLate s.1 x
  swap
  · exact (mean_le _ fun r hr => (if_neg fun h => g ⟨⟨h.1.1, (Set.encard_le_encard (t := made r.1.2) fun _ z => (kept fine hu.1 hr).2.made z).trans h.2⟩, h.1.2⟩).le).trans zero_le
  rw [show cost C' Q H ν τ t (.ofReal ε) ((s, f), T) = sum C' Q H ν τ t (.ofReal ε) s T from if_pos g.1]
  have top (s' : X.State) (f' T') : cost C' Q H ν τ t (.ofReal ε) ((s', f'), T') ≤ sum C' Q H ν τ t (.ofReal ε) s' T' := by unfold cost; split_ifs; exacts [le_rfl, zero_le]
  by_cases h₁ : ∃ a k n, x = .inr (.late (.call (.nonce a k) n))
  · obtain ⟨a, k, n, rfl⟩ := h₁
    refine le_add_right ?_
    rw [host_nonce]
    split_ifs with c
    · rw [mean_lawWith_map, mean_lawWith_sample]
      exact making ht hu.1 c.2 g.1.2 _
    · exact (mean_pure ..).trans_le (top ..)
  by_cases h₂ : ∃ a m n, x = .inr (.name (some (.attempt a)) m n) ∧ ¬ Named s.1 a ∧ a ∈ made s
  · obtain ⟨a, m, n, rfl, new, ma⟩ := h₂
    refine le_add_right ((mean_pure ..).trans_le ((top ..).trans (naming fine hτ (hu.2 g.1.1) new ma (m := m) ?_)))
    simp only [Front.note]
    rw [if_pos ⟨not_not.1 new, by rintro _ ⟨⟩; exact ma⟩]
  refine (mean_mono _ fun r _ => top ..).trans (calm fine hu.1 g.2 fun r hr => ⟨?_, fun a ha => by_contra fun n => ?_⟩)
  · exact (host_same C C' Q key x (fun a k n e => h₁ ⟨a, k, n, e⟩) s).ends T r hr
  · by_cases y : ∃ m k, x = .inr (.name (some (.attempt a)) m k)
    · obtain ⟨m, k, rfl⟩ := y
      have ma : a ∈ made s := by_contra fun z => by
        rw [mem_lawWith_pure.1 hr] at ha
        simp only [Named, Front.note] at ha
        rw [if_neg fun c => z (c.2 _ rfl)] at ha
        exact n ha
      exact h₂ ⟨a, m, k, rfl, n, ma⟩
    · have w := (Luck.Frame.walks_move (C := C) C' Q key (n := fun y => ∃ m k, x = .inr (.name y m k)) (c := fun _ _ => True) (e := fun _ => True) x s
        (by rcases x with _ | x; trivial; cases x <;> first | trivial | exact ⟨_, _, rfl⟩ | exact fun _ => trivial)).ends T r hr
      exact n ((w.1 _ y).symm.trans_ne ha)
end Rough
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm Rough
open RobustTables.Luck (cellLaw flat)
open scoped ENNReal

theorem fewRough_of (tails : NoiseTails) (good : InGoodTime) : FewRough := by
  intro p X C C' Z Q ε F H ν key next n h h' m fine calls narrow μ
  obtain ⟨τ, ht, hτ⟩ := tails p X ε F C' ν fine.ok fine.card narrow
  set t := ENNReal.ofReal (wideLoss p * F ^ p.N)
  let L := lawWith (ro (cellLaw H ν)) (flagged C C' Q key (together C Z Q next n)) fun _ => none
  have via (φ : (Books p × X.Net Z.σ) × X.State × (Name → p.Party → Sent) → ℝ≥0∞) : mean μ φ = mean L fun r =>
      mean (lazy (cellLaw H ν) (honestly C' key r.1.2.1.1 r.1.2.1.2.2 (r.1.1.1.given.map (·.attempt))) r.2) fun z => φ (r.1.1, r.1.2.1, z) := by
    simp only [μ, L]
    rw [ends, flat, played_flagged, mean_lazy_seq, mean_lawWith_map]
    refine mean_congr _ fun ⟨⟨r, s, f⟩, T⟩ _ => ?_
    dsimp only
    rw [bind_pure_comp, mean_lazy_map]
  have ok (r) (hr : r ∈ L.support) := good p X C C' Z Q ε H ν key next n fine r.1 (by
    rw [flat, lazy_eq_lawWith]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  rw [via, via]
  simp only [mean_const]
  rw [add_min]
  refine le_min (le_add_left (mean_le _ fun r hr => mean_le _ fun z _ => Nat.cast_le.2 (List.countP_le_length.trans ?_))) ?_
  · obtain ⟨-, a, b, c, d⟩ := ok r hr
    have sane : Sane C key r.1.2.1 := by
      have := lawWith_inv (Inv := Rough.Inv C key) (inv_step (Q := Q) (H := H) (ν := ν) fine) (together C Z Q next n)
        (s := ((({}, {}, {}), True), fun _ => none)) ⟨(Sound.keeps p X C C' Q ε key (fun z => (cellLaw H ν z).support_nonempty.some) fine).1, fun _ _ e => (e rfl).elim⟩
        (r.1.1, r.1.2, r.2) (Luck.mem_under.2 (flagged_eq C C' Q key _ ▸ hr))
      exact this.1
    have : ((r.1.1.1.given.map (·.attempt)).toFinset : Set Name).encard ≤ Q := (Set.encard_le_encard fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact sane.named _ (a y hy)).trans (c.trans (by exact_mod_cast d))
    rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup b, List.length_map] at this
    exact_mod_cast this
  let W (r : ((Books p × X.Net Z.σ) × X.State × Prop) × Luck.Tabs X) : ℝ≥0∞ := t * ((Q : ℕ∞) - (made r.1.2.1).encard : ℕ∞)
  have fin : mean L W ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top Q))
    (mean_le _ fun r _ => mul_le_mul_right (by exact_mod_cast ENat.toENNReal_le.2 (tsub_le_self (a := (Q : ℕ∞)))) _)
  refine ENNReal.le_of_add_le_add_right fin ?_
  have run : mean L (fun r => cost C' Q H ν τ t (.ofReal ε) (r.1.2, r.2)) ≤ t * Q + .ofReal (h' * ε) := by
    simp only [L]
    rw [flagged_eq, mean_lawWith_serve]
    refine (Luck.mean_le_two (Ψ := cost C' Q H ν τ t (.ofReal ε)) (inv_step fine) (cost_step fine hτ ht) (Luck.calls_tries calls) (Luck.calls_tries calls)
      ⟨(Sound.keeps p X C C' Q ε key (fun z => (cellLaw H ν z).support_nonempty.some) fine).1, fun _ _ e => (e rfl).elim⟩).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_zero, add_zero]
    simp [cost, Rough.sum, one, made, Rough.Named, Luck.filled]
  calc _ ≤ mean L fun r => cost C' Q H ν τ t (.ofReal ε) (r.1.2, r.2) := by
        rw [← mean_add]
        refine mean_mono _ fun r hr => ?_
        obtain ⟨f, a, b, c, d⟩ := ok r hr
        rw [cost, if_pos ⟨f, c.trans (by exact_mod_cast d)⟩]
        refine add_le_add_left ((rough_le C' H ν fine.ok fine.card key _ _ _ _).trans (le_add_right ?_)) _
        rw [← List.sum_toFinset _ b]
        refine le_trans (sum_le_sum fun x hx => ?_) (ENNReal.sum_le_tsum _)
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
        exact (if_pos (a y hy)).ge
    _ ≤ t * Q + .ofReal (h' * ε) := run
    _ ≤ _ := by
        rw [add_right_comm, ← mean_mul, ← mean_add]
        refine add_le_add_left (le_mean _ fun r hr => ?_) _
        obtain ⟨-, -, -, c, -⟩ := ok r hr
        rw [← mul_add]
        refine mul_le_mul_right ?_ _
        exact_mod_cast ENat.toENNReal_le.2 ((le_add_tsub (a := (Q : ℕ∞)) (b := (made r.1.2.1).encard)).trans (add_le_add_left c _))

end RobustTables.Rate
