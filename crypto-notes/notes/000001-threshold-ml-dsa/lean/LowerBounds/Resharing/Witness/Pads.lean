import LowerBounds.Resharing.Witness.Controls
/-! # Control for (S): a signature that serves as a key

Code reads the bytes of tokens, and signing is deterministic or unique: party `j`'s token is a fixed secret value
`τ j`. The old party knows these values, for instance from a private message sent before the resharing. It has posted
each share masked by the token, `share j + τ j`, and has stopped. A new party signs, unmasks its share and goes on as
in the small resharing. Premises (P1) to (P3) hold on every schedule with no approval, at `p = 1` and `δ = 0`, the verifier reads no
token, and no passive attacker with one party forges with chance above `1/|K|`. So no function without the key can stand in
for this signing. -/
noncomputable section
namespace LowerBounds.Resharing.Pads
open Classical Toy
open scoped ENNReal
set_option linter.unusedSectionVars false

/-- Data is a named field element, a token is a field element, and a state is the party's share, if it has one. -/
abbrev T (K : Type) : Sorts :=
  { N := 3, Old := Unit, Text := Unit, Data := Fin 3 × K, Token := K, State := Option K, Coin := Unit,
    SignCoin := Unit, Oracle := Unit, Str := K, Pub := Unit, Key := K }

variable {K : Type} [Field K] [Fintype K]

/-- Deterministic signing: party `j`'s token is `τ j`. -/
def sign (τ : Fin 3 → K) : (T K).P → (T K).Sign
  | .new j, ms, _, o => (ms.map fun m => (m, τ j), o)
  | .old _, _, _, o => ([], o)

/-- The board holds the masked shares. -/
def board (c : Fin 3 → K) : (T K).Board := (List.finRange 3).map fun j => (.old (), (j, c j))

/-- The masked share of party `i` on the board. -/
def masked (b : (T K).Board) (i : Fin 3) : Option K := (b.find? fun e => e.2.1 = i).map (·.2.2)

/-- A share of another party among the messages. -/
def other (l : List (Msg (T K))) (i : Fin 3) : Option (Fin 3 × K) := (l.find? fun m => m.data.1 ≠ i).map (·.data)

/-- A new party asks for a token, unmasks its share with the token, and on approval shares and interpolates. -/
def rule : Rule (T K)
  | .new i, s, inp =>
    let mine := s.or ((masked inp.board i).bind fun u => inp.minted.head?.map fun t => u - t.2)
    (mine,
      { sends := if () ∈ inp.oks then mine.toList.flatMap fun v => (List.finRange 3).map fun j => (.new j, (i, v)) else []
        posts := []
        signs := [()]
        out := if () ∈ inp.oks then mine.bind fun v => (other inp.inbox i).map (recon (i, v)) else none })
  | .old _, s, _ => (s, ⟨[], [], [], none⟩)

/-- The world with key and slope `y.1` and tokens `y.2`. -/
def world (y : (K × K) × (Fin 3 → K)) : World (T K) where
  key := y.1.1
  pub := ()
  start := ⟨fun _ => none, fun _ => [], fun _ => [], board fun j => share y.1 j + y.2 j, (), 0, none⟩
  sign := sign y.2
  coins := fun _ => ((), ())

/-- Key, slope and tokens are uniform, and the verifier accepts the key alone. -/
def sys (K : Type) [Field K] [Fintype K] : System (T K) where
  rule := rule
  verify := fun k _ _ s => s = k
  μ := (PMF.uniformOfFintype ((K × K) × (Fin 3 → K))).map world
  κ := .pure fun _ => ((), ())
  init := fun _ => none
  stopped := fun _ => True

/-- Two parties each take a step to get a token, and then a step with an approval. -/
def order (a b : Fin 3) : List (Ev (T K)) :=
  [.act (.new a) (fun _ _ => true) [], .act (.new b) (fun _ _ => true) [],
    .act (.new a) (fun _ _ => true) [()], .act (.new b) (fun _ _ => true) [()]]

theorem find_board (c : Fin 3 → K) (i : Fin 3) : masked (board c) i = some (c i) := by
  fin_cases i <;> simp [masked, board, List.finRange]

/-- Before any approval the state follows from which parties have acted. -/
structure Inv (y : (K × K) × (Fin 3 → K)) (c : Cfg (T K)) : Prop where
  board : c.board = board fun j => share y.1 j + y.2 j
  queue : ∀ q, c.queue q = []
  host : ∀ i, c.host (.new i) = none ∨ c.host (.new i) = some (share y.1 i)
  minted : ∀ i, c.minted (.new i) = [] ∨ c.minted (.new i) = [((), y.2 i)]

theorem inv_apply {y : (K × K) × (Fin 3 → K)} {c : Cfg (T K)} (h : Inv y c) (ce : Unit × Unit) (e : Ev (T K))
    (he : ∀ p pick oks, e = .act p pick oks → () ∉ oks) : Inv y (c.apply rule () (sign y.2) ce e) := by
  cases e with
  | tick => exact ⟨h.board, h.queue, h.host, h.minted⟩
  | act p pick oks =>
    obtain rfl := oks_nil (he p pick oks rfl)
    cases p with
    | new i =>
      refine ⟨by simp [Cfg.apply, rule, h.board], by simp [Cfg.apply, rule, h.queue], fun j => ?_, fun j => ?_⟩
      · by_cases hj : j = i
        · subst hj
          rcases h.host j with h1 | h1 <;> rcases h.minted j with h2 | h2 <;>
            simp [Cfg.apply, rule, h.board, find_board, h1, h2]
        · simpa [Cfg.apply, hj] using h.host j
      · by_cases hj : j = i
        · simp [Cfg.apply, rule, sign, hj]
        · simpa [Cfg.apply, hj] using h.minted j
    | old o => exact ⟨by simp [Cfg.apply, rule, h.board], by simp [Cfg.apply, rule, h.queue],
        by simpa [Cfg.apply] using h.host, by simpa [Cfg.apply] using h.minted⟩

theorem inv_atD (y : (K × K) × (Fin 3 → K)) (sch : Schedule (T K)) (hs : Unapproved () sch) :
    Inv y ((sys K).atD sch (world y)) := by
  have : ∀ (d : ℕ) (ω : (T K).Coins) (c : Cfg (T K)), Inv y c → Inv y (runFor rule () (sign y.2) sch d ω c) := by
    intro d
    induction d with
    | zero => exact fun _ _ h => h
    | succ d ih => exact fun ω c h => ih _ _ (inv_apply h _ _ (hs c))
  have h := this sch.D (world y).coins (world y).start ⟨rfl, fun _ => rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩
  exact ⟨h.board, h.queue, h.host, h.minted⟩

theorem two_sign (h2 : (2 : K) ≠ 0) {y : (K × K) × (Fin 3 → K)} {c : Cfg (T K)} (h : Inv y c) {a b : Fin 3}
    (hab : a ≠ b) (ω : (T K).Coins) : (run rule () (sign y.2) ω (order a b) c).out = some y.1.1 := by
  have hba := hab.symm
  have hsend : ∀ (i j : Fin 3) (v : K), (((List.finRange 3).map fun j => ((Party.new j, (i, v)) : (T K).P × (T K).Data)).filter
      fun e => e.1 = .new j) = [(.new j, (i, v))] := by
    intro i j v; fin_cases j <;> simp [List.finRange]
  rcases h.host a with h1 | h1 <;> rcases h.minted a with h3 | h3 <;> rcases h.host b with h4 | h4 <;>
    rcases h.minted b with h5 | h5 <;>
    simp [order, run, Cfg.apply, rule, sign, h.board, h.queue, find_board, h1, h3, h4, h5, hab, hba, hsend,
      other, recon_share y.1 h2 hba]

/-- Two states look the same to the network and to party `z`. -/
theorem view_eq (z : Fin 3) (sch : Schedule (T K)) (hs : Unapproved () sch) (y y' : (K × K) × (Fin 3 → K))
    (h1 : ∀ j, share y.1 j + y.2 j = share y'.1 j + y'.2 j) (h2 : y.2 z = y'.2 z) :
    (sys K).view {z} sch (world y) = (sys K).view {z} sch (world y') := by
  have hb : (board fun j => share y.1 j + y.2 j) = board fun j => share y'.1 j + y'.2 j := by simp only [h1]
  have : ∀ (d : ℕ) (ω : (T K).Coins) (c c' : Cfg (T K)), Inv y c → Inv y' c' → c.clock = c'.clock →
      c.host (.new z) = c'.host (.new z) → c.minted (.new z) = c'.minted (.new z) →
      let e := runFor rule () (sign y.2) sch d ω c; let e' := runFor rule () (sign y'.2) sch d ω c'
      e.clock = e'.clock ∧ e.host (.new z) = e'.host (.new z) ∧ e.minted (.new z) = e'.minted (.new z) := by
    intro d
    induction d with
    | zero => exact fun _ _ _ _ _ a b c => ⟨a, b, c⟩
    | succ d ih =>
      intro ω c c' hc hc' ha hh hm
      have he : sch.at c' = sch.at c := by simp only [Schedule.at, hc.board, hc'.board, hb, ha, hc.queue, hc'.queue]
      refine ih _ _ _ (inv_apply hc _ _ (hs c)) (inv_apply hc' _ _ (hs c')) ?_ ?_ ?_ <;> rw [he] <;>
        cases sch.at c with
        | tick => simp [Cfg.apply, ha, hh, hm]
        | act p pick oks =>
          by_cases hp : Party.new z = p
          · subst hp; simp [Cfg.apply, rule, sign, ha, hh, hm, h2, hc.board, hc'.board, hb]
          · simp [Cfg.apply, hp, ha, hh, hm]
  have h := this sch.D (fun _ => ((), ())) (world y).start (world y').start
    ⟨rfl, fun _ => rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩ ⟨rfl, fun _ => rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩
    rfl rfl rfl
  have i1 := inv_atD y sch hs
  have i2 := inv_atD y' sch hs
  simp only [System.view]
  congr 1
  exacts [h.1, i1.board.trans (hb.trans i2.board.symm),
    funext fun ⟨i, hi⟩ => by cases Finset.mem_singleton.1 hi; exact h.2.1,
    funext fun i => (i1.queue _).trans (i2.queue _).symm,
    funext fun ⟨i, hi⟩ => by cases Finset.mem_singleton.1 hi; exact h.2.2,
    funext fun ⟨i, hi⟩ => by cases Finset.mem_singleton.1 hi; funext ms e o; simp [world, sign, h2],
    funext fun q => by rw [i1.queue, i2.queue]]

theorem mem_μ {w : World (T K)} (hw : w ∈ (sys K).μ.support) : ∃ y, world y = w := by
  obtain ⟨y, -, rfl⟩ := (PMF.support_map _ _ ▸ hw : w ∈ world '' _)
  exact ⟨y, rfl⟩

/-- **Control for (S).** On every schedule with no approval, any two parties sign, nothing waits for anyone, every
party starts empty, signing leaves the oracles alone, and one party cannot forge. -/
theorem control_pads (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (sch : Schedule (T K)) (hs : Unapproved () sch) :
    (∀ F a b, a ≠ b → a ∉ F → b ∉ F → (sys K).P1 F () sch (order a b) 1) ∧
    (∀ L, KeepsLate L sch → (sys K).P2 L sch 0) ∧
    (∀ L Z ord, (sys K).P3a L Z sch ord) ∧ (∀ L, (sys K).P3b L) ∧ (∀ L ord sim, (sys K).Unnoticed L () sch ord sim 0) ∧
    ∀ z A, (sys K).forges {z} sch () A ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
  refine ⟨fun F a b hab ha hb => ⟨fun p pick oks h => ?_, le_of_eq (((sys K).Pr_zero ?_).trans (tsub_self _).symm)⟩,
    fun L hL => ⟨hL, le_of_eq ((tsub_zero _).trans ((sys K).Pr_one fun _ _ _ _ => trivial).symm)⟩,
    fun L Z ord w h i _ => ?_, fun L w h i _ => by obtain ⟨y, rfl⟩ := mem_μ h; exact ⟨rfl, rfl, rfl⟩,
    fun L ord a => le_of_eq ((sys K).Pr_zero fun w _ ω _ h => h.2 h.1), fun z A => ?_⟩
  · simp only [order, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> cases h
    exacts [⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩, ⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩]
  · rintro w h ω - ⟨-, hno⟩
    obtain ⟨y, rfl⟩ := mem_μ h
    exact hno ⟨y.1.1, two_sign h2 (inv_atD y sch hs) hab ω, by simp [sys, world]⟩
  · obtain ⟨y, rfl⟩ := mem_μ h
    rw [(inv_atD y sch hs).queue]
    simp
  have hz : (pt z : K) ≠ 0 := by fin_cases z <;> norm_num [pt] <;> assumption
  have hPr : ∀ B : World (T K) → (T K).Coins → Prop, (sys K).Pr B = (Finset.univ.filter
      fun y : (K × K) × (Fin 3 → K) => B (world y) fun _ => ((), ())).card / Fintype.card ((K × K) × (Fin 3 → K)) := by
    intro B
    rw [← LowerBounds.Oracle.unif_event]
    simp only [System.Pr, sys, PMF.pure_map, PMF.bind_map, Function.comp_def]
    rw [show (PMF.bind (PMF.uniformOfFintype ((K × K) × (Fin 3 → K))) fun y => PMF.pure (world y, fun _ : ℕ => ((), ()))) =
      (PMF.uniformOfFintype ((K × K) × (Fin 3 → K))).map fun y => (world y, fun _ : ℕ => ((), ())) from rfl,
      PMF.toOuterMeasure_map_apply]
    rfl
  rw [System.forges, hPr]
  have hcard : (Finset.univ.filter fun y : (K × K) × (Fin 3 → K) => (sys K).Accepts (world y)
      ((sys K).atD sch (world y)).orc () (A ((sys K).view {z} sch (world y)) fun _ => ((), ()))).card ≤
      Fintype.card (K × (Fin 3 → K)) := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun y => (share y.1 z, fun j => share y.1 j + y.2 j))
      (fun _ _ => Finset.mem_univ _) ?_
    intro y hy y' hy' hyy
    obtain ⟨e1, e2⟩ := Prod.mk.inj hyy
    have e2 := congrFun e2
    have e3 : y.2 z = y'.2 z := by have := e2 z; rw [e1] at this; exact add_left_cancel this
    obtain ⟨s, hs1, hv⟩ := (Finset.mem_filter.1 hy).2
    obtain ⟨s', hs2, hv'⟩ := (Finset.mem_filter.1 hy').2
    rw [view_eq z sch hs y y' e2 e3, hs2] at hs1
    have k1 : y.1.1 = y'.1.1 := by
      have a : s = y.1.1 := by simpa [sys, world] using hv
      have b : s' = y'.1.1 := by simpa [sys, world] using hv'
      rw [← a, ← b, Option.some.inj hs1]
    have k2 : y.1 = y'.1 := Prod.ext k1 (mul_right_cancel₀ hz (by simp only [share, k1] at e1; exact add_left_cancel e1))
    exact Prod.ext k2 (funext fun j => by have := e2 j; rw [k2] at this; exact add_left_cancel this)
  have h0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by simp
  have h1 : (Fintype.card (K × (Fin 3 → K)) : ℝ≥0∞) ≠ 0 := by simp
  calc _ ≤ (Fintype.card (K × (Fin 3 → K)) : ℝ≥0∞) / Fintype.card ((K × K) × (Fin 3 → K)) := by gcongr
    _ = (Fintype.card K : ℝ≥0∞)⁻¹ := by
      rw [show Fintype.card ((K × K) × (Fin 3 → K)) = Fintype.card (K × (Fin 3 → K)) * Fintype.card K by
        simp only [Fintype.card_prod]; ring, Nat.cast_mul, div_eq_mul_inv, ENNReal.mul_inv (.inl h1) (.inl (ENNReal.natCast_ne_top _)),
        ← mul_assoc, ENNReal.mul_inv_cancel h1 (ENNReal.natCast_ne_top _), one_mul]

end LowerBounds.Resharing.Pads
