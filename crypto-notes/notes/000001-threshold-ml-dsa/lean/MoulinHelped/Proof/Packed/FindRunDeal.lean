import MoulinHelped.Proof.Packed.AlgCurves
import MoulinHelped.Proof.Packed.FindPlan
import MoulinHelped.Proof.Packed.SizeForms
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Tru
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {o : Party G → PartyState G} {N : ℕ}

theorem mem_seats {b : Bool} {j : Party G} : j ∈ dealtTo t b ↔ j ∈ (if b then t.holders else t.parties) := Finset.mem_sort _
theorem seats_old {b : Bool} {j : Party G} (h : j ∈ dealtTo t b) : j ∈ t.parties := seats_sub b (List.mem_toFinset.2 h)
theorem div_lt_per {a n c : ℕ} (hc : 0 < c) (h : a < n) : a / c < Check.ceilDiv n c := by
  have h1 : a / c * c ≤ a := Nat.div_mul_le_self a c
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le hc).2 (by rw [Nat.succ_mul]; omega))
theorem width_pos (ht : Ok t) : 0 < width t := by have := seat_counts ht; unfold width deg at *; omega
theorem deg_pi {F : ℕ} {g : ℕ → Vals} (h : ∀ n, Deg F fun e => g e n) : Deg F g := by
  choose c hc using h
  exact ⟨fun k n => c n k, fun e => funext fun n => by simp [hc, curve, Finset.sum_apply]⟩
theorem deg_at {F : ℕ} {g : ℕ → Vals} (h : Deg F g) (n : ℕ) : Deg F fun e => g e n :=
  h.map (LinearMap.proj n : Vals →ₗ[Twin] Twin)
theorem deg_fst {F : ℕ} {g : ℕ → Twin} (h : Deg F g) : Deg F fun e => (((g e).1, 0) : Twin) :=
  (h.smul (1, 0)).of_eq fun e => by simp [Prod.ext_iff]

theorem _root_.MoulinHelped.Packed.readsAlike : ReadsAlike := by
  intro G t h h' n b b' hn h2 h3 hb
  have rd (h3' : 3 ≤ n) : h.read t n b = h'.read t n b' := by
    funext j s
    have e : coverOf t (h.rounds[2]?.elim {} (·.2.broadcast)) n j = coverOf t (h'.rounds[2]?.elim {} (·.2.broadcast)) n j := by
      by_cases h4 : 4 ≤ n
      · rw [h3 h4]
      · obtain rfl : n = 3 := by omega
        simp [coverOf, ahead]
    have told (x : RoundLog G) (i : Party G) (g : ℕ) : (x.rounds[1]?.elim 0 fun y => (y.1 i).toCoordinator g) =
        (x.rounds[1]?.elim (0 : Vals) fun y => (y.1 i).toCoordinator) g := by cases x.rounds[1]? <;> rfl
    have a : through G.point t.parties (fun i => (b i).covered) (slotAt s) = through G.point t.parties (fun i => (b' i).covered) (slotAt s) :=
      sum_congr rfl fun i hi => by simp only [(hb i hi).1]
    simp only [RoundLog.read, e, a, outputs, told]
    rw [sum_congr rfl fun i hi => by rw [h2 h3' i hi]]
  refine ⟨rd, ?_⟩
  funext d j
  unfold RoundLog.gives
  split_ifs with e
  · funext x; exact sum_congr rfl fun i hi => by simp only [(hb i hi).2]
  all_goals rw [rd (by omega)]

variable (t o) in
def dealtAt (b : Bool) (e : ℕ) : Vals := outputs t fun i => poly t i (o i) b e
theorem poly_deg (ht : Ok t) (i : Party G) (x : PartyState G) (b : Bool) : Deg (degree t b) (poly t i x b) :=
  deg_pi fun g => by
    have := deg_through (x := G.point) (s := (dealtTo t b).toFinset.erase i \ (toldParties t b i g).toFinset)
      fun j => nth ((x.streams j).1 (.point b)) g
    rwa [(fixers ht b i g).2, Nat.add_sub_cancel] at this
theorem outputs_deg {F : ℕ} {x : Party G → ℕ → Vals} (h : ∀ i ∈ t.parties, Deg F (x i)) : Deg F fun e => outputs t fun i => x i e :=
  deg_pi fun n => (Deg.sum t.parties (g := fun i e => (G.point i : Twin) ^ (n % width t) * x i e (n / width t))
    fun i hi => (deg_at (h i hi) _).smul _).of_eq fun e => by simp [outputs, Finset.sum_apply]
theorem dealtAt_deg (ht : Ok t) (b : Bool) : Deg (degree t b) (dealtAt t o b) := outputs_deg fun i _ => poly_deg ht i _ b
theorem said_two (i : Party G) : said t γ o 2 i = { deal := fun b => entry t i (o i) b, toCoordinator := toldCovers t i (o i) } := rfl
theorem dealer_point (ht : Ok t) (T : TrueUpTo t γ o N) {b : Bool} {i j : Party G} (hi : i ∈ t.parties) (hj : j ∈ dealtTo t b) (g : ℕ) :
    (if j ∈ toldParties t b i g then poly t i (o i) b (G.point j) g - nth (((o i).streams j).1 (.point b)) g else 0) +
      (if i = j then poly t j (o j) b (G.point j) else nth (((o j).streams i).2 (.point b))) g = poly t i (o i) b (G.point j) g := by
  have F := fixers ht b i g
  by_cases e : i = j
  · subst e
    rw [if_neg fun h => (mem_erase.1 (F.1 (List.mem_toFinset.2 h))).1 rfl, if_pos rfl, zero_add]
  have key : ((o j).streams i).2 = ((o i).streams j).1 := by rw [T.keys j (seats_old hj) i hi (Ne.symm e)]; rfl
  rw [if_neg e, key]
  split_ifs with h
  · exact sub_add_cancel _ _
  · rw [zero_add, poly]
    exact (through_at ((point_injOn_old ht).mono fun a ha => seats_sub b (mem_erase.1 (mem_sdiff.1 ha).1).2)
      (fun a _ => (ht.setup.1 a).2) (fun j => nth (((o i).streams j).1 (.point b)) g) (mem_sdiff.2 ⟨mem_erase.2 ⟨Ne.symm e, List.mem_toFinset.2 hj⟩,
        fun h' => h (List.mem_toFinset.1 h')⟩)).symm
theorem count_le (b : Bool) {n : ℕ} (h : 3 ≤ n) : (count t b).1 ≤ place t b n := by
  have := place_mono t b h
  rwa [place_succ, show gives t b 2 = (count t b).1 from if_pos rfl, show place t b 2 = 0 by cases b <;> simp, zero_add] at this
theorem dealt_fst (ht : Ok t) (T : TrueUpTo t γ o N) (hN : 2 ≤ N) {b : Bool} {j : Party G} (hj : j ∈ dealtTo t b) {n : ℕ}
    (hn : n < (count t b).1) : (pointsOf t o b j n).1 = (dealtAt t o b (G.point j) n).1 := by
  have h := T.handed 2 le_rfl hN b j hj n hn
  rw [show place t b 2 = 0 by cases b <;> simp, zero_add] at h
  have lt := div_lt_per (width_pos ht) hn
  have := hn.trans_le (count_le b (n := 11) (by omega))
  simp only [pointsOf, points, if_pos hj, cut, if_pos this, if_pos hn, Pi.add_apply, Prod.fst_add, h, due, RoundLog.gives,
    if_true, said_two, outputs, dealtAt, Prod.fst_sum, ← sum_add_distrib, entry, Prod.fst_mul, if_pos lt, ← mul_add]
  exact sum_congr rfl fun i hi => by rw [← Prod.fst_add, dealer_point ht T hi hj]
theorem dealt_snd (ht : Ok t) (T : TrueUpTo t γ o N) {b : Bool} {j : Party G} (hj : j ∈ dealtTo t b) {n : ℕ}
    (hn : n < (count t b).2) : (pointsOf t o b j n).2 = (dealtAt t o b (G.point j) n).2 := by
  obtain rfl : b = true := by cases b; exacts [absurd hn (Nat.not_lt_zero _), rfl]
  have h := T.handedQ j hj n hn
  have lt := div_lt_per (width_pos ht) hn
  simp only [pointsOf, points, if_pos hj, cut, if_pos hn, Pi.add_apply, Prod.snd_add, h, due, RoundLog.gives,
    if_true, said_two, outputs, dealtAt, Prod.snd_sum, ← sum_add_distrib, entry, Prod.snd_mul, if_pos lt, ← mul_add]
  exact sum_congr rfl fun i hi => by rw [← Prod.snd_add, dealer_point ht T hi hj]

variable (t γ o) in
def readAt (n : ℕ) : ℕ → ℕ → Fp := (past t γ o).read t n (said t γ o n)
variable (t γ o) in
def putAt (b : Bool) (n g s : ℕ) : Fp := let v := readAt t γ o n
  if b then v (g / t.slots) (g % t.slots) else match n with
    | 3 => if g < roots t then sqrtLow (v g s) else (sqrtLow (v (g - roots t) s))⁻¹
    | 5 => if g < polysPerVector t then mix (fun p => v (g - g % polysPerUnit t + p % polysPerUnit t) (p / polysPerUnit t)) (polysPerUnit t * s + g % polysPerUnit t) else v g s
    | 6 => v (polysPerVector t + g) s | _ => v g s
theorem given_fst (T : TrueUpTo t γ o N) {b : Bool} {j : Party G} (hj : j ∈ dealtTo t b) {n g : ℕ} (h3 : 3 ≤ n) (hN : n ≤ N)
    (hg : g < gives t b n) : (pointsOf t o b j (place t b n + g)).1 =
      (givenAt t b (if b then 1 else t.slots) (putAt t γ o b n g) g (G.point j)).1 := by
  have h := T.handed n (by omega) hN b j hj g hg
  have lo := count_le (t := t) b h3
  have hi : place t b n + g < place t b 11 := by
    have : n < 11 := by
      by_contra e
      have := place_late t b (n := n + 1) (by omega)
      rw [place_succ, place_late t b (n := n) (by omega)] at this
      omega
    have := place_mono t b (show n + 1 ≤ 11 by omega)
    rw [place_succ] at this; omega
  simp only [pointsOf, points, if_pos hj, cut, if_pos hi, if_neg (show ¬ place t b n + g < (count t b).1 by omega), Pi.add_apply,
    Prod.fst_add, h, add_zero, due, RoundLog.gives, if_neg (show n ≠ 2 by omega), ofP]
  cases b <;> rfl
theorem place_cases (b : Bool) {m x : ℕ} (h : x < place t b m) :
    x < (count t b).1 ∨ ∃ n g, 3 ≤ n ∧ n < m ∧ g < gives t b n ∧ x = place t b n + g := by
  induction m with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    rw [place_succ] at h
    by_cases lo : x < place t b m
    · exact (ih lo).imp_right fun ⟨n, g, a, b', c, e⟩ => ⟨n, g, a, by omega, c, e⟩
    by_cases h3 : 3 ≤ m
    · exact .inr ⟨m, x - place t b m, h3, by omega, by omega, by omega⟩
    · have := place_mono t b (show m + 1 ≤ 3 by omega)
      rw [place_succ, place_succ, show gives t b 2 = (count t b).1 from if_pos rfl, show place t b 2 = 0 by cases b <;> simp] at this
      exact .inl (by omega)
theorem place_deg (ht : Ok t) (T : TrueUpTo t γ o N) (hN : 2 ≤ N) (b : Bool) {x : ℕ} (h : x < place t b (N + 1)) :
    ∃ φ : ℕ → Twin, Deg (degree t b) φ ∧ ∀ j ∈ dealtTo t b, (pointsOf t o b j x).1 = (φ (G.point j)).1 := by
  rcases place_cases b h with lo | ⟨n, g, h3, hn, hg, rfl⟩
  · exact ⟨_, deg_at (dealtAt_deg ht b) x, fun j hj => dealt_fst ht T hN hj lo⟩
  · exact ⟨_, givenAt_deg ht b _ g, fun j hj => given_fst T hj h3 (by omega) hg⟩
theorem _root_.MoulinHelped.Packed.trueFit : TrueFit := by
  intro G t ht γ o N hN T b
  have key (x : ℕ) : ∃ φ : ℕ → Twin, Deg (degree t b) φ ∧ ∀ j ∈ dealtTo t b,
      cut (place t b (min N 10 + 1), (count t b).2) (pointsOf t o b j) x = φ (G.point j) := by
    obtain ⟨φ, h1, h2⟩ : ∃ φ : ℕ → Twin, Deg (degree t b) φ ∧ ∀ j ∈ dealtTo t b,
        (cut (place t b (min N 10 + 1), (count t b).2) (pointsOf t o b j) x).1 = (φ (G.point j)).1 := by
      by_cases lo : x < place t b (min N 10 + 1)
      · simp only [cut, if_pos lo]
        exact place_deg ht T hN b (lo.trans_le (place_mono t b (by omega)))
      · exact ⟨0, Deg.zero _, fun j _ => if_neg lo⟩
    by_cases lq : x < (count t b).2
    · refine ⟨_, (h1.smul (1, 0)).add ((deg_at (dealtAt_deg (o := o) ht b) x).smul (0, 1)), fun j hj => Prod.ext ?_ ?_⟩
      · simpa using h2 j hj
      · simpa [cut, lq] using dealt_snd ht T hj lq
    · exact ⟨_, deg_fst h1, fun j hj => Prod.ext (h2 j hj) (if_neg lq)⟩
  choose φ h1 h2 using key
  obtain ⟨c, hc⟩ := deg_pi (g := fun e x => φ x e) h1
  exact ⟨c, fun j hj => (funext fun x => h2 x j hj).trans (hc _)⟩

theorem along_of (ht : Ok t) {x : Bool → Party G → Vals} {b : Bool} {n : ℕ} {φ : ℕ → Twin} (h1 : Deg (degree t b) φ)
    (h2 : ∀ j ∈ dealtTo t b, (x b j n).1 = (φ (G.point j)).1) (e : ℕ) : along t x e b n = (φ e).1 := by
  have C := core_facts ht b
  have sub (a) (ha : a ∈ core t b) : a ∈ dealtTo t b := List.mem_toFinset.1 (mem_sdiff.1 (C.1 ha)).1
  rw [← through_deg ((point_injOn_old ht).mono fun a ha => seats_old (sub a ha)) (fun a _ => (ht.setup.1 a).2) C.2.ge h1 e]
  simp only [along, through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul]
  exact sum_congr rfl fun a ha => by rw [h2 a (sub a ha)]
theorem along_seat (ht : Ok t) (T : TrueUpTo t γ o N) (hN : 2 ≤ N) {b : Bool} {j : Party G} (hj : j ∈ dealtTo t b) {x : ℕ}
    (h : x < place t b (N + 1)) : along t (pointsOf t o) (G.point j) b x = vals t j (o j) b x := by
  obtain ⟨φ, h1, h2⟩ := place_deg ht T hN b h
  exact (along_of ht h1 h2 _).trans (h2 j hj).symm
theorem along_dealt (ht : Ok t) (T : TrueUpTo t γ o N) (hN : 2 ≤ N) {b : Bool} {n : ℕ} (hn : n < (count t b).1) (e : ℕ) :
    along t (pointsOf t o) e b n = (dealtAt t o b e n).1 :=
  along_of ht (deg_at (dealtAt_deg ht b) n) (fun _ hj => dealt_fst ht T hN hj hn) e
theorem given_plain (ht : Ok t) (T : TrueUpTo t γ o N) {n g s : ℕ} (h3 : 3 ≤ n) (hN : n ≤ N) (hg : g < gives t false n)
    (hs : s < t.slots) : given t false n g (atSlot t (values t (pointsOf t o)) s) = putAt t γ o false n g s := by
  have := along_of ht (givenAt_deg ht false (putAt t γ o false n g) g) (fun _ hj => given_fst T hj h3 hN hg) (slotAt s)
  rw [givenAt_slot ht.setup ht false (by simp) _ _ (by simpa using hs)] at this
  exact ((curves_values ht _).2.2 s hs _).symm.trans this
theorem given_kept (ht : Ok t) (T : TrueUpTo t γ o N) {n g : ℕ} (h3 : 3 ≤ n) (hN : n ≤ N) (hg : g < gives t true n) :
    values t (pointsOf t o) true (place t true n + g) = readAt t γ o n (g / t.slots) (g % t.slots) := by
  have := along_of ht (givenAt_deg ht true (putAt t γ o true n g) g) (fun _ hj => given_fst T hj h3 hN hg) (slotAt 0)
  rw [givenAt_slot ht.setup ht true (by have := (seat_counts ht).2.1; simp; omega) _ _ (by simp)] at this
  exact ((curves_values ht _).2.1 _).symm.trans this
end MoulinHelped.Packed.Tru
