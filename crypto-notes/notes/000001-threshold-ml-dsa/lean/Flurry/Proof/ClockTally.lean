import Flurry.Proof.ClockStep
import Flurry.Proof.HintForm
import ShortLived.Proof.Kept
/-! # What ties the simulator's state and the history to the leak machine -/
noncomputable section
open Common
namespace Flurry.Clock
open Classical Finset Function Bridged
open scoped ENNReal
variable {G : Setting} {m m1 : Mem G} {K K1 K2 : Kept G} {w : Precision} {M : Machine} {τ₀ : ℕ} {s : Pair}

/-- Each hidden piece has a number under the count, and the piece with the number `τ₀` is the machine's. -/
structure Tied (τ₀ : ℕ) (s : Pair) (K : Kept G) : Prop where
  plant : ∀ kid p, K.plant kid = some p → p.1 < K.count
  secret : τ₀ < K.count → K.secret τ₀ = s
theorem Tied.fix (t : Tied τ₀ s K) (f : Fix K K1) : Tied τ₀ s K1 := ⟨f.1 ▸ f.3 ▸ t.plant, f.1 ▸ f.2 ▸ t.secret⟩
theorem Tied.moved (t : Tied τ₀ s K) {i n c} (f : Moved K K1 i n c) : Tied τ₀ s K1 :=
  ⟨f.1 ▸ f.3 ▸ t.plant, f.1 ▸ f.2 ▸ t.secret⟩
theorem Planted.old (t : ∀ kid p, K.plant kid = some p → p.1 < K.count) {kid s'} (p : Planted K K2 kid s') {kid' q}
    (h : K2.plant kid' = some q) : kid' = kid ∧ q.1 = K.count ∨ K.plant kid' = some q ∧ q.1 < K.count := by
  obtain ⟨v, h3⟩ := p.plant
  rw [h3] at h
  by_cases e : kid' = kid
  · subst e; rw [update_self] at h; cases h; exact .inl ⟨rfl, rfl⟩
  · rw [update_of_ne e] at h; exact .inr ⟨h, t _ _ h⟩
theorem Tied.planted (t : Tied τ₀ s K) {kid s'} (c : K.count = τ₀ → s' = s) (p : Planted K K2 kid s') : Tied τ₀ s K2 := by
  refine ⟨fun kid q h => ?_, fun l => ?_⟩
  · have := p.count; rcases p.old t.plant h with h | h <;> omega
  · rw [p.secret]
    by_cases e : τ₀ = K.count
    · rw [e, update_self]; exact c e.symm
    · rw [update_of_ne e]; exact t.secret (by have := p.count; omega)
theorem Tied.at (t : Tied τ₀ s K) {kid p} (h : K.plant kid = some p) (e : p.1 = τ₀) : K.secret p.1 = s :=
  e ▸ t.secret (e ▸ t.plant _ _ h)

/-- All honest signers of the request bound it. -/
def Done (m : Mem G) (kid : Dig) (ct : Request G) : Prop := ct.kid = kid ∧ G.T ≤ #ct.S ∧ ∀ i ∈ ct.S \ G.C, m.Bound ct i
/-- The honest parties that bound `ct` under a key of `T` makers. -/
def binders (m : Mem G) (ct : Request G) (T : ℕ) : Finset (Party G) :=
  {j ∈ ct.S \ G.C | ∃ r msg, (j, r, msg, ct) ∈ m.revealed ∧ #r.D = T}
/-- The values of `|c|²` of the requests `F`, each over its number of honest signers. -/
def spent (χ : Request G → Option (Fin 256 → ℤ)) (F : Finset (Request G)) (ζ : ℂ) : ℝ :=
  ∑ ct ∈ F, 1 / (#(ct.S \ G.C) : ℝ) * Challenge.spec ((χ ct).getD 0) ζ
abbrev Left (M : Machine) := Bridged.Form M (1 / M.a1 ^ 2 - 1 / M.π1 ^ 2) (1 / M.a2 ^ 2 - 1 / M.π2 ^ 2)
/-- The precision left is the first one less the hints of complete requests of the key with the number `τ₀`. Each fixed
challenge is that of every Answer to its request. The count of nonces put off is the count of binders. -/
structure Tally (M : Machine) (τ₀ : ℕ) (m : Mem G) (K : Kept G) (w : Precision) : Prop where
  apart : ∀ kid p kid' p', K.plant kid = some p → K.plant kid' = some p' → p.1 = p'.1 → kid = kid'
  first : K.count ≤ τ₀ → w = M.first
  form : ∀ kid p, K.plant kid = some p → p.1 = τ₀ → ∃ (F : Finset (Request G)) (i : Party G) (e : Opening G),
    (i, kid, e) ∈ m.opened ∧ (∀ ct ∈ F, Done m kid ct ∧ K.chal ct ≠ none) ∧ Left M #e.D (spent K.chal F) w
  chal : ∀ ct c, K.chal ct = some c → (∃ o, c = G.clip (sampleInBall o)) ∧ ∀ x ∈ m.charged, x.2.1 = ct → c = G.clip x.2.2
  off : ∀ ct T, (∃ j ∈ ct.S \ G.C, ¬ m.Bound ct j) → K.off (ct, T) = #(binders m ct T)
theorem Tally.fix (t : Tally M τ₀ m K w) (f : Fix K K1) (r : m1.revealed = m.revealed) (o : m.opened ⊆ m1.opened)
    (u : ∀ x ∈ m1.charged, x ∈ m.charged ∨ ∀ c ∈ K.chal x.2.1, c = G.clip x.2.2) : Tally M τ₀ m1 K1 w := by
  obtain ⟨a, -, c, d, e, -⟩ := f
  refine ⟨c ▸ t.apart, a ▸ t.first, fun kid p h h' => ?_, fun ct y h => ?_, fun ct T h => ?_⟩
  · obtain ⟨F, i, x, h1, h2, h3⟩ := t.form kid p (c ▸ h) h'
    exact ⟨F, i, x, o h1, by simpa only [Done, Mem.Bound, r, e] using h2, e ▸ h3⟩
  · rw [e] at h
    exact ⟨(t.chal ct y h).1, fun x hx z => (u x hx).elim (fun v => (t.chal ct y h).2 x v z) fun v => v y (z ▸ h)⟩
  · rw [d, binders, r]; exact t.off ct T (by simpa only [Mem.Bound, r] using h)
theorem Tally.planted (t : Tally M τ₀ m K w) (t' : Tied τ₀ s K) {s'} {k : Key G} (p : Planted K K2 k.kid s') (o) :
    Tally M τ₀ (m.afterOpen o k) K2 w := by
  refine ⟨fun kid q kid' q' h h' e => ?_, fun l => t.first (by have := p.count; omega), fun kid q h h' => ?_,
    p.chal ▸ t.chal, p.off ▸ t.off⟩
  · rcases p.old t'.plant h with h | h <;> rcases p.old t'.plant h' with h' | h'
    exacts [h.1.trans h'.1.symm, by omega, by omega, t.apart _ _ _ _ h.1 h'.1 e]
  · rcases p.old t'.plant h with h | h
    · refine ⟨∅, k.i, k.toOpening, h.1 ▸ List.mem_cons_self, by simp, ?_⟩
      rw [t.first (by omega), first_eq]; exact form_start ..
    · obtain ⟨F, i, x, h1, h2⟩ := t.form kid q h.1 h'
      exact ⟨F, i, x, List.mem_cons_of_mem _ h1, p.chal ▸ h2⟩

variable {κ τ : ℕ} {k : Key G} {d : Bytes × Tag} {a : Token G} {ct : Request G} {msg : Bytes}
theorem bound_after {ct' j} : (m.afterReveal κ τ k d.1 a msg ct).Bound ct' j ↔ j = k.i ∧ ct' = ct ∨ m.Bound ct' j := by
  simp only [Mem.Bound, Mem.afterReveal, List.mem_cons, Prod.mk.injEq]
  exact ⟨fun ⟨r, s, h⟩ => h.imp (fun h => ⟨h.1, h.2.2.2⟩) fun h => ⟨r, s, h⟩,
    fun h => h.elim (fun h => ⟨_, _, .inl ⟨h.1, rfl, rfl, h.2⟩⟩) fun ⟨r, s, h⟩ => ⟨r, s, .inr h⟩⟩
theorem Done.after {kid ct'} (h : Done m kid ct') : Done (m.afterReveal κ τ k d.1 a msg ct) kid ct' :=
  ⟨h.1, h.2.1, fun i hi => bound_after.2 (.inr (h.2.2 i hi))⟩
theorem binders_other {ct' T} (h : (ct', T) ≠ (ct, #k.D)) : binders (m.afterReveal κ τ k d.1 a msg ct) ct' T = binders m ct' T := by
  refine filter_congr fun j _ => ⟨fun ⟨r, s, h1, h2⟩ => ?_, fun ⟨r, s, h1, h2⟩ => ⟨r, s, List.mem_cons_of_mem _ h1, h2⟩⟩
  rcases List.mem_cons.1 h1 with h1 | h1
  · cases h1; exact (h (by rw [← h2]; rfl)).elim
  · exact ⟨r, s, h1, h2⟩
theorem Asked.honest (h : Asked m κ τ k d a ct) (i : m.Inv) : k.i ∈ ct.S \ G.C :=
  mem_sdiff.2 ⟨h.ok.2.2.2.1, (i.keys κ k h.key).2.1⟩
theorem Tally.early (t : Tally M τ₀ m K w) (h : Asked m κ τ k d a ct) (i : m.Inv)
    (f : Moved K K2 (ct, #k.D) (K.off (ct, #k.D) + 1) (K.chal ct)) : Tally M τ₀ (m.afterReveal κ τ k d.1 a msg ct) K2 w := by
  obtain ⟨h1, -, h3, h4, h5, -⟩ := f
  rw [update_eq_self] at h5
  refine ⟨h3 ▸ t.apart, h1 ▸ t.first, fun kid p hp e => ?_, h5 ▸ t.chal, fun ct' T ⟨j, hj, nb⟩ => ?_⟩
  · obtain ⟨F, j, x, b1, b2, b3⟩ := t.form kid p (h3 ▸ hp) e
    exact ⟨F, j, x, b1, fun c hc => ⟨(b2 c hc).1.after, h5 ▸ (b2 c hc).2⟩, h5 ▸ b3⟩
  · have := t.off ct' T ⟨j, hj, fun b => nb (bound_after.2 (.inr b))⟩
    rw [h4]
    by_cases e : (ct', T) = (ct, #k.D)
    · cases e
      have out : k.i ∉ binders m ct #k.D := fun c => let ⟨r, s, c, _⟩ := (mem_filter.1 c).2; h.new ⟨r, s, c⟩
      rw [update_self, this, ← card_insert_of_notMem out]
      congr 1; ext j
      simp only [binders, mem_insert, mem_filter, Mem.afterReveal, List.mem_cons, Prod.mk.injEq]
      refine ⟨?_, fun ⟨hj, r, s, c, e⟩ => c.imp (·.1) fun c => ⟨hj, r, s, c, e⟩⟩
      rintro (rfl | ⟨hj, r, s, c, e⟩)
      exacts [⟨h.honest i, _, _, .inl ⟨rfl, rfl, rfl, trivial⟩, rfl⟩, ⟨hj, r, s, .inr c, e⟩]
    · rw [update_of_ne e, binders_other e, this]
/-- At a last binding, the nonces put off and the last one are those of all honest signers. -/
theorem Tally.size (t : Tally M τ₀ m K w) (h : Asked m κ τ k d a ct) (i : m.Inv) (fin : Final ct.S k.i (m.Bound ct)) :
    K.off (ct, #k.D) + 1 = #(ct.S \ G.C) := by
  rw [t.off ct _ ⟨k.i, h.honest i, h.new⟩, ← card_erase_add_one (h.honest i)]
  congr 2; ext j
  rw [binders, mem_filter, mem_erase]
  refine ⟨fun ⟨hj, r, s, c, _⟩ => ⟨fun e => h.new ⟨r, s, e ▸ c⟩, hj⟩, fun ⟨ne, hj⟩ => ⟨hj, ?_⟩⟩
  obtain ⟨r, s, c⟩ := fin j hj ne
  obtain ⟨e1, -, -, -, -, ⟨grp, ds, f⟩, -⟩ := i.revealed.2 j r s ct c
  obtain ⟨e, o, gv⟩ := i.finished j grp r ds f
  obtain ⟨e', o', gv', -⟩ := (i.keys κ k h.key).2.2.2.2.2.2.1
  obtain rfl : e = e' := i.opened.2.2.1 _ o _ o' (e1.symm.trans h.kid)
  exact ⟨r, s, c, by rw [← gv.2.1, gv'.2.1]⟩
theorem done_now (h : Asked m κ τ k d a ct) (fin : Final ct.S k.i (m.Bound ct)) :
    Done (m.afterReveal κ τ k d.1 a msg ct) k.kid ct :=
  ⟨h.kid, h.ok.2.1, fun j hj => bound_after.2 (if e : j = k.i then .inl ⟨e, rfl⟩ else .inr (fin j hj e))⟩
theorem spent_update {χ : Request G → Option (Fin 256 → ℤ)} {F} (out : ct ∉ F) (c) : spent (update χ ct c) F = spent χ F :=
  funext fun _ => sum_congr rfl fun x hx => by rw [update_of_ne fun e : x = ct => out (e ▸ hx)]
/-- The precision after the hint of a last binder of the key with the number `τ₀`. -/
theorem Tally.next (t : Tally M τ₀ m K w) (h : Asked m κ τ k d a ct) (i : m.Inv) (fin : Final ct.S k.i (m.Bound ct)) {p}
    (hp : K.plant k.kid = some p) (e : p.1 = τ₀) (c : Fin 256 → ℤ) : ∃ F : Finset (Request G), ct ∉ F ∧
      (∀ x ∈ F, Done m k.kid x ∧ K.chal x ≠ none) ∧
      Left M #k.D (spent (update K.chal ct (some c)) (insert ct F)) (M.less ⟨#k.D, K.off (ct, #k.D) + 1, c⟩ w) := by
  obtain ⟨F, j, x, b1, b2, b3⟩ := t.form _ p hp e
  obtain ⟨e', o', gv', -⟩ := (i.keys κ k h.key).2.2.2.2.2.2.1
  obtain rfl : x = e' := i.opened.2.2.1 _ b1 _ o' rfl
  have out : ct ∉ F := fun c => h.new ((b2 ct c).1.2.2 _ (h.honest i))
  rw [gv'.2.1] at b3
  refine ⟨F, out, b2, ?_⟩
  have := Bridged.Form.step (x := ⟨#k.D, K.off (ct, #k.D) + 1, c⟩) b3
  convert this using 2 with ζ
  rw [spent, sum_insert out, update_self, add_comm, t.size h i fin]
  exact congrArg (· + _) (congrFun (spent_update out _) ζ)
/-- The load that a clipped challenge has at least, and that bounds its value at the root. -/
def least (c : Fin 256 → ℤ) (l : Fin 128) : ℕ := if c = 0 then 0 else ShortLived.charge c l
theorem least_le (e : Fin 256 → ℤ) (l) : least (G.clip e) l ≤ G.load e l ∧ G.load e l ≤ G.P * 2 ^ 32 := by
  unfold least Setting.clip Setting.load
  by_cases c : G.Peak e
  · simp only [if_pos c]; exact ⟨by split_ifs <;> omega, c l⟩
  · simp [if_neg c]
theorem le_least (o : Out) (l) :
    2 ^ 32 * Complex.normSq (ShortLived.atRoot (G.clip (sampleInBall o)) l) ≤ least (G.clip (sampleInBall o)) l := by
  unfold least
  split_ifs with c
  · simp [c, ShortLived.atRoot]
  · unfold Setting.clip at c ⊢
    split_ifs at c ⊢
    exacts [(ShortLived.chargeBounds o l).1, (c rfl).elim]
/-- The loads after the call fit the budget, since the state after the step is not broken. -/
theorem Tally.loads {a1 a2 : ℝ} (few : #G.C < G.T) (t : Tally (G.machine a1 a2) τ₀ m K w)
    (h : Asked m κ τ k d a ct) (i : m.Inv) (i' : (m.afterReveal κ τ k d.1 a msg ct).Inv) (fin : Final ct.S k.i (m.Bound ct))
    (na : ∀ j, (j, ct) ∉ m.answered) {p} (hp : K.plant k.kid = some p) (o : Out) (e : p.1 = τ₀) :
    ∃ S, Left (G.machine a1 a2) #k.D S ((G.machine a1 a2).less ⟨#k.D, K.off (ct, #k.D) + 1, G.clip (sampleInBall o)⟩ w) ∧
      ∀ j, S (Challenge.zeta j) ≤ (G.row #k.D).B := by
  obtain ⟨F, out, b2, b3⟩ := t.next h i fin hp e (G.clip (sampleInBall o))
  refine ⟨_, b3, fun j => ?_⟩
  obtain ⟨l, hl⟩ := ShortLived.spec_zeta j
  set χ := update K.chal ct (some (G.clip (sampleInBall o)))
  have form : ∀ x ∈ insert ct F, (∃ o, (χ x).getD 0 = G.clip (sampleInBall o)) ∧
      ∀ y ∈ m.charged, y.2.1 = x → (χ x).getD 0 = G.clip y.2.2 := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · refine ⟨⟨o, by simp [χ]⟩, fun y hy z => (na y.1 ?_).elim⟩
      exact z ▸ i.charged ▸ List.mem_map_of_mem (f := fun e => (e.1, e.2.1)) hy
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (b2 x hx).2
      simpa only [χ, update_of_ne fun e : x = ct => out (e ▸ hx), hc, Option.getD_some] using t.chal x c hc
  have done : ∀ x ∈ insert ct F, Done (m.afterReveal κ τ k d.1 a msg ct) k.kid x := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    exacts [done_now h fin, (b2 x hx).1.after]
  have safe : ∑ x ∈ insert ct F, ((if x ∈ insert ct F then least ((χ x).getD 0) l else 0 : ℕ) : ℝ) / (#x.S - G.T + 1 : ℕ) ≤
      2 ^ 32 * k.row.B := not_lt.1 fun lt => i'.safe (.inr ⟨κ, _, update_self .., insert ct F, _, l, done, fun x => by
    split_ifs with hx
    · obtain ⟨o, v⟩ := (form x hx).1; rw [v]; exact (least_le _ l).1.trans (least_le _ l).2
    · exact Nat.zero_le _, fun y hy => by
    split_ifs with hx
    · rw [(form _ hx).2 y hy rfl]; exact (least_le _ l).1
    · exact Nat.zero_le _, lt⟩)
  refine le_of_mul_le_mul_left (le_trans ?_ safe) (show (0 : ℝ) < 2 ^ 32 by positivity)
  rw [spent, mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨o, v⟩ := (form x hx).1
  have n : #x.S - G.T + 1 ≤ #(x.S \ G.C) := by
    have := card_sdiff_add_card_inter x.S G.C
    have : #(x.S ∩ G.C) ≤ #G.C := card_le_card inter_subset_right
    have := (done x hx).2.1; omega
  rw [if_pos hx, hl, v, mul_left_comm, one_div, inv_mul_eq_div]
  exact div_le_div₀ (Nat.cast_nonneg _) (le_least o l) (by positivity) (Nat.cast_le.2 n)
/-- So the machine takes the call. -/
theorem Tally.takes {a1 a2 : ℝ} (keeps : G.Keeps a1 a2) (few : #G.C < G.T) (t : Tally (G.machine a1 a2) τ₀ m K w)
    (h : Asked m κ τ k d a ct) (i : m.Inv) (i' : (m.afterReveal κ τ k d.1 a msg ct).Inv) (fin : Final ct.S k.i (m.Bound ct))
    (na : ∀ j, (j, ct) ∉ m.answered) {p} (hp : K.plant k.kid = some p) (o : Out) (e : p.1 = τ₀) :
    (G.machine a1 a2).Takes ⟨#k.D, K.off (ct, #k.D) + 1, G.clip (sampleInBall o)⟩ w :=
  have ⟨_, b, l⟩ := t.loads few h i i' fin na hp o e
  ⟨Nat.succ_pos _, b.posDef (keeps.1.1 _).1 (keeps.1.1 _).2 (keeps.2 _).1 (keeps.2 _).2 l⟩
theorem Tally.final (t : Tally M τ₀ m K w) (t' : Tied τ₀ s K) (h : Asked m κ τ k d a ct) (i : m.Inv)
    (fin : Final ct.S k.i (m.Bound ct)) (na : ∀ j, (j, ct) ∉ m.answered) {p} (hp : K.plant k.kid = some p) (o : Out)
    (f : Moved K K2 (ct, #k.D) 0 (some (G.clip (sampleInBall o)))) : Tally M τ₀ (m.afterReveal κ τ k d.1 a msg ct) K2
      (if p.1 = τ₀ then M.less ⟨#k.D, K.off (ct, #k.D) + 1, G.clip (sampleInBall o)⟩ w else w) := by
  obtain ⟨h1, -, h3, h4, h5, -⟩ := f
  refine ⟨h3 ▸ t.apart, fun l => ?_, fun kid p' hp' e' => ?_, fun x c hc => ?_, fun ct' T ⟨j, hj, nb⟩ => ?_⟩
  · rw [if_neg fun e => by have := t'.plant _ _ hp; omega]; exact t.first (h1 ▸ l)
  · rw [h3] at hp'; rw [h5]
    have keep {F : Finset (Request G)} {kid} (b : ∀ x ∈ F, Done m kid x ∧ K.chal x ≠ none) (out : ct ∉ F) (x) (hx : x ∈ F) :
        Done (m.afterReveal κ τ k d.1 a msg ct) kid x ∧ update K.chal ct (some (G.clip (sampleInBall o))) x ≠ none :=
      ⟨(b x hx).1.after, by rw [update_of_ne fun e : x = ct => out (e ▸ hx)]; exact (b x hx).2⟩
    split_ifs with e
    · obtain rfl := t.apart _ _ _ _ hp' hp (e'.trans e.symm)
      obtain ⟨F, out, b2, b3⟩ := t.next h i fin hp e (G.clip (sampleInBall o))
      obtain ⟨x, o', gv', -⟩ := (i.keys κ k h.key).2.2.2.2.2.2.1
      refine ⟨insert ct F, _, x, o', fun y hy => ?_, by rw [gv'.2.1]; exact b3⟩
      rcases mem_insert.1 hy with rfl | hy
      exacts [⟨done_now h fin, by simp⟩, keep b2 out y hy]
    · obtain ⟨F, j, x, b1, b2, b3⟩ := t.form kid p' hp' e'
      have out : ct ∉ F := fun c => h.new ((b2 ct c).1.2.2 _ (h.honest i))
      exact ⟨F, j, x, b1, keep b2 out, (spent_update out _).symm ▸ b3⟩
  · rw [h5] at hc
    by_cases e : x = ct
    · subst e; rw [update_self] at hc; cases hc
      exact ⟨⟨o, rfl⟩, fun y hy z => (na y.1 (z ▸ i.charged ▸ List.mem_map_of_mem (f := fun e => (e.1, e.2.1)) hy)).elim⟩
    · rw [update_of_ne e] at hc; exact t.chal x c hc
  · have e : (ct', T) ≠ (ct, #k.D) := fun e => by cases e; exact nb ((done_now h fin).2.2 j hj)
    rw [h4, update_of_ne e, binders_other e]
    exact t.off ct' T ⟨j, hj, fun b => nb (bound_after.2 (.inr b))⟩
end Flurry.Clock
