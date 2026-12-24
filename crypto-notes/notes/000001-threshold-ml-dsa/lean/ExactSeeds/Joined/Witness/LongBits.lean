import ExactSeeds.Prep.Proof.GatesFigures
import ExactSeeds.Prep.Statement.KeyProgram
import ExactSeeds.Shares.Witness.EngineWeights
import SeedEngine.Keyed.Statement.Keys
import SeedEngine.Witness.Figures
/-! # The number of bits in the values of a seed -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Blocks
open Classical Finset Function Common
open scoped BigOperators

/-- The type has at most `2ⁿ` values. -/
structure Under (α : Type) (n : ℕ) : Prop where le : Nat.card α ≤ 2 ^ n
/-- The type has at least `2^(n/100)` values. -/
structure Over (α : Type) (n : ℕ) : Prop where le : 2 ^ n ≤ Nat.card α ^ 100

section Tools
variable {α β ι : Type} {a b : ℕ}
theorem Under.mono (h : Under α a) (le : a ≤ b) : Under α b := ⟨h.le.trans (Nat.pow_le_pow_right two_pos le)⟩
theorem Under.equiv (h : Under α a) (e : β ≃ α) : Under β a := ⟨(Nat.card_congr e).trans_le h.le⟩
theorem Under.prod (h : Under α a) (h' : Under β b) : Under (α × β) (a + b) :=
  ⟨by rw [Nat.card_prod, pow_add]; exact Nat.mul_le_mul h.le h'.le⟩
theorem Under.pi [Fintype ι] {V : ι → Type} {w : ι → ℕ} (h : ∀ i, Under (V i) (w i)) : Under ((i : ι) → V i) (∑ i, w i) :=
  ⟨by rw [Nat.card_pi, ← prod_pow_eq_pow_sum]; exact prod_le_prod' fun i _ => (h i).le⟩
theorem Under.all [Fintype ι] {V : ι → Type} (h : ∀ i, Under (V i) a) (c : Fintype.card ι ≤ b) : Under ((i : ι) → V i) (b * a) :=
  (Under.pi h).mono (by rw [sum_const, card_univ, smul_eq_mul]; exact Nat.mul_le_mul_right _ c)
theorem Under.fin {n : ℕ} (h : Under α a) : Under (Fin n → α) (n * a) := .all (fun _ => h) (Fintype.card_fin n).le
theorem Over.mono (h : Over α a) (le : b ≤ a) : Over α b := ⟨(Nat.pow_le_pow_right two_pos le).trans h.le⟩
theorem Over.equiv (h : Over α a) (e : β ≃ α) : Over β a := ⟨h.le.trans_eq (by rw [Nat.card_congr e])⟩
theorem Over.prod (h : Over α a) (h' : Over β b) : Over (α × β) (a + b) :=
  ⟨by rw [Nat.card_prod, pow_add, mul_pow]; exact Nat.mul_le_mul h.le h'.le⟩
theorem Over.pi [Fintype ι] {V : ι → Type} {w : ι → ℕ} (h : ∀ i, Over (V i) (w i)) : Over ((i : ι) → V i) (∑ i, w i) :=
  ⟨by rw [Nat.card_pi, ← prod_pow_eq_pow_sum, ← prod_pow]; exact prod_le_prod' fun i _ => (h i).le⟩
theorem Over.zero [Finite α] [Nonempty α] : Over α 0 := ⟨Nat.one_le_pow _ _ Nat.card_pos⟩
/-- A type with more than `100 (n + 1)` hundredths of bits has more than `2 · 2ⁿ` values. -/
theorem Over.lt [Fintype α] {n : ℕ} (h : Over α a) (lt : 100 * (n + 1) < a) : 2 * 2 ^ n < Fintype.card α := by
  rw [← Nat.card_eq_fintype_card, ← pow_succ']
  refine lt_of_pow_lt_pow_left₀ 100 (Nat.zero_le _) (lt_of_lt_of_le ?_ h.le)
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right one_lt_two (by omega)
end Tools

theorem under_bit : Under (ZMod 2) 1 := ⟨by simp⟩
theorem under_q : Under Fq 23 := ⟨by rw [Nat.card_zmod]; norm_num⟩
theorem under_p : Under Fp 10 := ⟨by rw [Nat.card_zmod]; norm_num⟩
theorem over_bit : Over (ZMod 2) 100 := ⟨by simp⟩
theorem over_q : Over Fq 2299 := ⟨by rw [Nat.card_zmod]; decide +kernel⟩
theorem over_p : Over Fp 999 := ⟨by rw [Nat.card_zmod]; decide +kernel⟩

/-! ## The stream of a batch -/

section Batch
open Prep
variable {n f : ℕ} {ι Node : Type} [Fintype ι] [Fintype Node]
theorem sum_place (g : Ring → ℕ) : ∑ p : Place n ι Node, g p.ring =
    (253 * n * Fintype.card ι + Fintype.card Node + 75 * n) * g .bit + 2 * n * g .large + 384 * n * g .small := by
  have a : Fintype.card Part = 3 := by decide
  have b : Fintype.card Stock = 11 := (Fintype.card_congr (proxy_equiv% Stock)).symm.trans (by decide)
  rw [← (proxy_equiv% Place n ι Node).sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
  change ∑ _ : In n ι, g .bit + (∑ _ : Node, g .bit + (∑ _ : Opening n, g .bit + (∑ _ : Fin n, g .large +
    (∑ _ : Batch.Use, ∑ _ : Fin n, ∑ _ : Fin 64, g .small + ∑ _ : Fin n, g .large)))) = _
  simp only [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin, a, b, Fintype.card_bool,
    Fintype.card_congr (proxy_equiv% Opening n).symm, Fintype.card_sum, Fintype.card_sigma]
  ring
theorem sum_col (g : Stock → ℕ) {x y : ℕ} (h : g .nonce = x ∧ g .round = x ∧ (∀ u, g (.digit u) = y) ∧ ∀ P, g (.mask P) = y) :
    ∑ c : Col n ι, g c.1 = (2 * x + 9 * y) * (n * Fintype.card ι) := by
  have a : Fintype.card Part = 3 := by decide
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, smul_eq_mul, Gates.sum_stock, h.1, h.2.1, h.2.2.1, h.2.2.2, Fintype.card_prod, Fintype.card_fin, a,
    Fintype.card_bool]
  ring
variable {R : Stock → Type} {V : Ring → Type}
/-- The sources and masks of a batch, for residues `R` of the stocks and values `V` of the rings. -/
abbrev Stream (n f : ℕ) (ι Node : Type) (R : Stock → Type) (V : Ring → Type) :=
  (((c : Col n ι) → R c.1) × (Fin n → Fq) × (Fin n → Fin f → Fin 10 → ZMod 2) × (Fin n → Fin 1024)) × ((p : Place n ι Node) → V p.ring)
theorem stream_under (r : ∀ s, Under (R s) s.width) (v : Under (V .bit) 1 ∧ Under (V .large) 23 ∧ Under (V .small) 10) :
    Under (Stream n f ι Node R V) (389 * (n * Fintype.card ι) + Fintype.card Node + (3994 + 10 * f) * n) := by
  let g : Ring → ℕ | .bit => 1 | .large => 23 | .small => 10
  have each (s) : Under (V s) (g s) := by
    cases s
    exacts [v.1, v.2.1, v.2.2]
  have set : Under (Fin 1024) 10 := ⟨by simp⟩
  refine (((Under.pi fun c : Col n ι => r c.1).prod (under_q.fin.prod (under_bit.fin.fin.fin.prod set.fin))).prod
    (Under.pi fun p : Place n ι Node => each p.ring)).mono (le_of_eq ?_)
  rw [sum_place g, sum_col (x := 23) (y := 10) _ ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩]
  simp only [g]
  ring
theorem stream_over (r : ∀ s, Over (R s) (if s.width = 23 then 2299 else 999))
    (v : Over (V .bit) 100 ∧ Over (V .large) 2299 ∧ Over (V .small) 999) :
    Over (Stream n f ι Node R V) (38889 * (n * Fintype.card ι) + 395714 * n) := by
  let g : Ring → ℕ | .bit => 100 | .large => 2299 | .small => 999
  have each (s) : Over (V s) (g s) := by
    cases s
    exacts [v.1, v.2.1, v.2.2]
  refine (((Over.pi fun c : Col n ι => r c.1).prod Over.zero).prod (Over.pi fun p : Place n ι Node => each p.ring)).mono ?_
  rw [sum_place g, sum_col (x := 2299) (y := 999) (fun s => if s.width = 23 then 2299 else 999) ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩]
  simp only [g]
  rw [mul_assoc 253]
  omega
theorem design_under {N : ℕ} (D : Design N) {n c m f : ℕ} (hn : D.n = n) (hc : Fintype.card D.ι = c) (hm : Fintype.card D.Node ≤ m)
    (hf : D.base.f = f) : Under D.setting.Stream (389 * (n * c) + m + (3994 + 10 * f) * n) := by
  subst hn hc hf
  have a := under_q.equiv D.toQ.toEquiv.symm
  have b := under_p.equiv D.toP.toEquiv.symm
  exact (stream_under (R := fun s => D.base.Res (D.mod s)) (V := fun s => (D.kind s).V) (fun s => by cases s; exacts [a, a, b, b])
    ⟨under_bit, a, b⟩).mono (by omega)
theorem design_over {N : ℕ} (D : Design N) {n c : ℕ} (hn : D.n = n) (hc : Fintype.card D.ι = c) :
    Over D.setting.Stream (38889 * (n * c) + 395714 * n) := by
  subst hn hc
  have a := over_q.equiv D.toQ.toEquiv.symm
  have b := over_p.equiv D.toP.toEquiv.symm
  exact stream_over (R := fun s => D.base.Res (D.mod s)) (V := fun s => (D.kind s).V) (fun s => by cases s; exacts [a, a, b, b])
    ⟨over_bit, a, b⟩
end Batch

/-- The sources and masks of key generation, for `n` columns and at most `2²⁰` places. -/
theorem key_stream {ι P : Type} [Fintype ι] [Fintype P] {R : ι → Type} {V : P → Type} {n c : ℕ} (r : ∀ x, Under (R x) 23)
    (v : ∀ p, Under (V p) 23) (hn : Fintype.card ι ≤ n) (hP : Fintype.card P ≤ 2 ^ 20) :
    Under ((((x : ι) → R x) × (Fin c → Fq) × (Fin 32 → Fin 8 → ZMod 2)) × ((p : P) → V p)) (23 * (n + c + 2 ^ 20) + 256) :=
  (((Under.all r hn).prod (under_q.fin.prod under_bit.fin.fin)).prod (Under.all v hP)).mono (by omega)
theorem kind_under (D : Prep.Key.Design) (r : ∀ m, Under (D.base.Res m) 23) (s : Prep.Ring) : Under (D.kind s).V 23 := by
  cases s
  exacts [under_bit.mono (by decide), r _, r _]
theorem key_under (D : Prep.Key.Design) {n c : ℕ} (r : ∀ m, Under (D.base.Res m) 23) (hn : Fintype.card (Prep.Key.Col D.n D.ι) ≤ n)
    (hc : D.c = c) (hP : Fintype.card D.setting.Place ≤ 2 ^ 20) : Under D.setting.Stream (23 * (n + c + 2 ^ 20) + 256) :=
  hc ▸ key_stream (fun _ => r _) (fun _ => kind_under D r _) hn hP

/-! ## The link, the check and the blinds -/

/-- The moduli `q` and 1021. -/
abbrev two := SeedEngine.Witness.both
theorem under_two : Under (GaloisField 2 256) 260 := ⟨by rw [GaloisField.card _ _ (by decide)]; exact Nat.pow_le_pow_right two_pos (by decide)⟩
theorem under_odd (m : two.Mod) : Under (GaloisField (two.modulus m).p (two.degree m)) 260 :=
  ⟨by rw [GaloisField.card _ _ (NeZero.ne _)]; cases m <;> decide +kernel⟩
theorem under_res (m : two.Mod) : Under (ZMod (two.modulus m).p) 23 := ⟨by rw [Nat.card_zmod]; cases m <;> decide⟩
theorem card_sums : Fintype.card ((m : two.Mod) × Fin (two.modulus m).sums) ≤ 29 := by decide
theorem card_rings : Fintype.card (SeedEngine.Ring3 two.Mod Empty) ≤ 3 := by
  rw [Fintype.card_congr (proxy_equiv% SeedEngine.Ring3 two.Mod Empty).symm]
  decide
/-- A setting with at most three check rings of 260 bits, and at most 29 sums modulo primes of 23 bits. -/
structure Narrow (E : SeedEngine.Setting) : Prop where
  ring : ∀ c, Under (E.ring c).Λ 260
  res : ∀ m, Under (E.Res m) 23
  rings : Fintype.card E.Rg ≤ 3
  sums : Fintype.card E.Sums ≤ 29
  bits : ∀ m, (E.modulus m).nbits ≤ 23 ∧ (E.modulus m).kbits ≤ 43
theorem both_bits (m : two.Mod) : (two.modulus m).nbits ≤ 23 ∧ (two.modulus m).kbits ≤ 43 := by cases m <;> decide
theorem seed_under {E : SeedEngine.Setting} [E.Chosen] (h : Narrow E) {a N k d t : ℕ} (s : Under E.Stream a) (hN : Fintype.card E.H = N)
    (hk : Fintype.card E.σ = k) (hd : SeedEngine.parts E.deep = d) (ht : E.top = t) (rid U) :
    Under (SeedEngine.Setting.Use.Ans E (.seed rid U)) (a + (N * (4141 + 520 * d + 780 * k) + 10920 * t + 780 * k + 520)) := by
  subst hd ht
  have K : Under E.K.Λ 260 := h.ring .two
  have side := (Under.all (fun _ : E.H => Under.all (fun t : E.Sums => h.res t.1) h.sums) hN.le).prod
    ((Under.all (fun _ : Bool => K) (b := 2) (by simp)).prod
    ((Under.all (fun _ : E.H => Under.all (fun t : E.Sums => (under_bit.fin (n := (E.modulus t.1).nbits)).mono
      (Nat.mul_le_mul_right _ (h.bits _).1)) h.sums) hN.le).prod
    ((Under.all (fun _ : E.H => Under.all (fun t : E.Sums => (under_bit.fin (n := (E.modulus t.1).kbits)).mono
      (Nat.mul_le_mul_right _ (h.bits _).2)) h.sums) hN.le).prod
    ((Under.all (fun _ : E.H => (K.prod K).fin (n := SeedEngine.parts E.deep)) hN.le).prod
    ((Under.all (fun c : E.Rg => ((h.ring c).fin (n := 14)).fin (n := E.top)) h.rings).prod
    (Under.all (fun c : E.Rg => Under.all (fun _ : E.σ => h.ring c) hk.le) h.rings))))))
  have blinds := Under.all (fun _ : E.H => Under.all (fun c : E.Rg => Under.all (fun _ : E.Tested => h.ring c) (b := k + 2)
    (by simp [hk])) h.rings) hN.le
  refine (s.prod ((side.equiv ⟨fun x : E.Side => (x.nu, x.coin, x.nbit, x.kbit, x.part, x.level, x.last),
    fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩).prod blinds)).mono
    (le_of_eq (by ring))

theorem seed_over {E : SeedEngine.Setting} [E.Chosen] {a n : ℕ} (s : Over E.Stream a) (lt : 100 * (n + 1) < a) (rid U) :
    2 * 2 ^ n < Fintype.card (SeedEngine.Setting.Use.Ans E (.seed rid U)) :=
  Over.lt (a := a + 0) (s.prod Over.zero) lt

/-! ## The places of a run -/

open Shares in
theorem places_under : Under ((x : (c : Rg) × Place design c) → x.1.V) 120798 := by
  let g : Rg → ℕ | .two => 1 | .short => 10 | .long => 23
  have seats : Fintype.card (Seat design) = 58 := by decide
  have bits : Fintype.card (Place design .two) = 6202 := by
    rw [Fintype.card_congr (proxy_equiv% BitPlace design).symm]
    simp [seats]
  have short : Fintype.card (Place design .short) ≤ 1450 := by
    rw [Fintype.card_congr (proxy_equiv% ShortPlace design).symm, Fintype.card_sum, Fintype.card_sigma, seats]
    refine Nat.add_le_add_right ((sum_le_card_nsmul _ _ 24 fun s _ => ?_).trans (by simp [seats] : _ ≤ 1392)) 58
    rw [Fintype.card_fin]
    cases s.1 <;> decide
  have long : Fintype.card (Place design .long) = 4352 := by
    rw [Fintype.card_congr (proxy_equiv% LongPlace).symm]
    simp
  refine (Under.pi (w := fun x => g x.1) fun x => ?_).mono ?_
  · cases x.1
    exacts [under_bit, under_p, under_q]
  · rw [Fintype.sum_sigma, show (univ : Finset Rg) = {.two, .short, .long} from rfl, sum_insert (by decide), sum_pair (by decide)]
    simp only [sum_const, card_univ, smul_eq_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right 1 bits.le) (Nat.add_le_add (Nat.mul_le_mul_right 10 short) (Nat.mul_le_mul_right 23 long.le))
theorem under_K (c : Shares.Rg) : Under (Shares.Witness.K c) 260 :=
  ⟨by rw [Nat.card_eq_fintype_card, Shares.Witness.card_K]; cases c <;> decide +kernel⟩
theorem one_under {Γ : Profile} (G : Shares.Engine Γ) (slots : Γ.σ = design) (K : ∀ c, Under (G.K c) 260) (deep : G.deep ≤ 4) :
    Under G.One (120798 + 3 * (4 * (14 * 260)) + 3 * 260) := by
  have three : Fintype.card Shares.Rg ≤ 3 := by decide
  have plain : Under ((x : (c : Shares.Rg) × Shares.Place Γ.σ c) → x.1.V) 120798 := slots ▸ places_under
  refine ((plain.prod (Under.all (fun c => Under.all (fun _ : Fin G.deep => (K c).fin (n := 14)) ((Fintype.card_fin _).trans_le deep))
    three)).prod (Under.all K three)).equiv ⟨fun y => ((fun x => y (.plain x.1 x.2), fun c t m => y (.level c t m)), fun c => y (.opened c)),
      fun y => fun | .plain c x => y.1.1 ⟨c, x⟩ | .level c t m => y.1.2 c t m | .opened c => y.2 c, fun y => funext fun x => ?_, fun _ => rfl⟩
  cases x <;> rfl
end ExactSeeds.Joined.Witness.Blocks
