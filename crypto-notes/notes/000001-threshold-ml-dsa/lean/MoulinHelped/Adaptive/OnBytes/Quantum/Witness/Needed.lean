import MoulinHelped.Adaptive.OnBytes.Quantum.Witness.Met
import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Tangles
import Quantum.Lift.Proof.Mixture
import Quantum.Textbook.Proof.Basic
/-! # The advantages against ML-KEM are needed -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Witness
open Classical Common Finset Shared.Games Moulin.Proof
open _root_.Adaptive.Tables (Box)
open _root_.Adaptive.Tables.Box (symbols pickOne)
open MoulinHelped.ByteMove.Wit (plainKem plain_fail)
open MoulinHelped.Adaptive.OnBytes.Witness (peek toy toy_take toy_tail guess64)
open MoulinMajority.Linking.Guess (lazy_drawn lazy_new put_ne)
open Common.Hop.Key (avg_mono)
set_option exponentiation.threshold 600
variable {G : Setup} {k : Kit G} {g h : Party G} {Z : Type}

/-- The first place of the pair. -/
def spot (hp : (g, h) ∈ k.pairs) (hr : 0 < k.r) : Spot k := (⟨_, hp⟩, ⟨0, hr⟩)
/-- The state of the box on the coins z. -/
def dealt (k : Kit G) (z : (box k).Coins) : (box k).State := (box k).deal (fun b => (k.K.gen (z.1 b)).1) z
/-- Two reads and the test. -/
def twoReads (a b : Z) : Prog Z (fun _ => Stream) Bool := .ask a fun u => .ask b fun v => .ret (decide (u.read 0 64 = v.read 0 64))
/-- The test on two answers. -/
def agree (u v : Option Stream) : Bool := decide ((u.getD 0).read 0 64 = (v.getD 0).read 0 64)
theorem peeker_tree (hp : (g, h) ∈ k.pairs) (hh : k.host h = h) (hr : 0 < k.r) (pub : (box k).Public) {ct x} (hc : pub.2 (spot hp hr) = ct)
    (hx : inOpen (k := k) (ct.take 32) ct = x) :
    (peeker k g h).tree pub = .ask (.hash (fun _ => .sent (spot hp hr)) (ct, none)) fun u => .ask (.hash (fun _ => x.1) x.2) fun v => .ret (agree u v) := by
  subst hc hx
  have e : Book.next ({ pub := pub } : Book k) g h = some (spot hp hr) := dif_pos ⟨⟨hp, hr⟩, hh, List.not_mem_nil, List.not_mem_nil⟩
  have a : Book.answer (RS := fun _ : Empty => Unit) (.inl (.enc g h none)) ({ pub := pub } : Book k) =
      .ret (some (pub.2 (spot hp hr), 0), { pub := pub, made := [spot hp hr] }) := by simp only [Book.answer, e]; rfl
  simp only [peeker, Quantum.Attacker.inside, toBox, peek, pure, bind, call, Prog.bind, Prog.via, Quantum.after, Quantum.Tree.serve]
  erw [a]
  rfl
theorem open_toy (m : MoulinMajority.Coins) : inOpen (k := k) ((toy m).take 32) (toy m) = (.str m, toy m, none) := by
  rw [inOpen, toy_take, if_pos (by simp)]
  congr 2; funext i; rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
theorem game_play {K : Type} (M : Box K) (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) (A : M.Public → Prog (M.Call Empty) (Box.Call.Reply M Nothing) Bool) :
    ∃ p : PMF M.Coins, Game.play (Box.game pt Bool) A = .draw p fun z => let s := M.deal (fun b => (M.gen (z.1 b)).1) z
      ((A s.pub).serve (fun x s => raise ((Box.game pt Bool).host x s)) s).bind fun r => .ret r.1 := ⟨_, rfl⟩
theorem peeker_chance (hk : k.K = plainKem) (hp : (g, h) ∈ k.pairs) (hh : k.host h = h) (hr : 0 < k.r)
    (pt : (box k).State → (Fin 1 → (box k).Place) → (box k).X → Z) : ∃ p : PMF (box k).Coins, Box.chance pt .closed (peeker k g h) (· = true) =
      (avg p fun z => lazy (fun _ => unif _) (twoReads (pt (dealt k z) (fun _ => .sent (spot hp hr)) (toy (z.2 (spot hp hr)), none))
        (pt (dealt k z) (fun _ => .str (z.2 (spot hp hr))) (toy (z.2 (spot hp hr)), none))) (fun _ => none) true).toReal := by
  obtain ⟨p, e⟩ := game_play (box k) pt (peeker k g h).shadow
  refine ⟨p, ?_⟩
  rw [Box.chance, Env.closed, Quantum.Lifting.law_fixed, Quantum.Textbook.pr_true]
  refine (chance_eq (Box.game pt Bool) (peeker k g h).shadow).trans (congrArg ENNReal.toReal ?_)
  rw [e, lazy_drawn]
  refine congrArg _ (funext fun z => ?_)
  have ct : (dealt k z).pub.2 (spot hp hr) = toy (z.2 (spot hp hr)) := by show (k.K.enc _ _).1 = _; rw [hk]; rfl
  show lazy _ ((((peeker k g h).shadow (dealt k z).pub).serve _ (dealt k z)).bind _) _ true = _
  generalize dealt k z = s at *
  generalize z.2 (spot hp hr) = m at *
  have t := peeker_tree hp hh hr s.pub ct (open_toy m)
  have a1 : s.Allows (fun _ => .sent (spot hp hr)) (toy m, none) := fun _ e u => by
    rcases u with u | u
    · have e' : spot hp hr = e := Box.Place.sent.inj u
      refine ⟨rfl, ?_⟩
      rw [← e', ct]; exact toy_tail m
    · cases u
  have a2 : s.Allows (fun _ => .str m) (toy m, none) := fun _ e u => by rcases u with u | u <;> cases u
  congr 2
  rw [Quantum.Attacker.shadow, t]
  simp only [Quantum.Tree.shadow, Prog.serve, Box.game, Box.host]
  rw [if_pos a1]
  show Prog.ask _ _ = _
  congr 1; funext u
  show Prog.bind (Prog.bind (raise (if _ then _ else _)) _) _ = _
  rw [if_pos a2]
  rfl
theorem real_one (hk : k.K = plainKem) (hp : (g, h) ∈ k.pairs) (hh : k.host h = h) (hr : 0 < k.r) :
    Box.chance Box.State.point .closed (peeker k g h) (· = true) = 1 := by
  obtain ⟨p, e⟩ := peeker_chance hk hp hh hr Box.State.point
  rw [e, ← ENNReal.toReal_one]
  refine congrArg _ ((congrArg _ (funext fun z => ?_)).trans (avg_const _ 1))
  have : (dealt k z).point (fun _ => .sent (spot hp hr)) (toy (z.2 (spot hp hr)), none) =
      (dealt k z).point (fun _ => .str (z.2 (spot hp hr))) (toy (z.2 (spot hp hr)), none) := by
    refine Prod.ext (funext fun _ => ?_) rfl
    show (k.K.enc _ _).2 = _
    rw [hk]; rfl
  rw [this]
  generalize (dealt k z).point _ _ = a
  rw [twoReads, lazy_new _ rfl]
  refine (congrArg _ (funext fun u => ?_)).trans (avg_const _ 1)
  simp [lazy, MoulinMajority.Linking.Guess.put]
theorem table_small (hk : k.K = plainKem) (hp : (g, h) ∈ k.pairs) (hh : k.host h = h) (hr : 0 < k.r) :
    Box.chance (fun s => ((pairCells k).whole s).entry) .closed (peeker k g h) (· = true) ≤ 1 / 2 ^ 512 := by
  obtain ⟨p, e⟩ := peeker_chance hk hp hh hr fun s => ((pairCells k).whole s).entry
  rw [e]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((avg_mono _ fun z => ?_).trans_eq (avg_const ..))
  have ne : ((pairCells k).whole (dealt k z)).entry (fun _ => .str (z.2 (spot hp hr))) (toy (z.2 (spot hp hr)), none) ≠
      ((pairCells k).whole (dealt k z)).entry (fun _ => .sent (spot hp hr)) (toy (z.2 (spot hp hr)), none) := by
    intro e
    have := congrFun (congrArg Prod.fst e) 0
    simp only [Box.State.entry, Box.State.symbol, pickOne] at this
    rw [dif_neg fun ⟨_, ⟨_, u, _⟩, _⟩ => u] at this
    cases this
  rw [twoReads, lazy_new _ rfl]
  refine (avg_mono _ fun u => ?_).trans_eq (avg_const ..)
  rw [lazy_new _ (put_ne _ _ ne)]
  refine le_of_eq_of_le (congrArg _ (funext fun v => ?_)) (guess64 (u.read 0 64))
  by_cases e : u.read 0 64 = v.read 0 64 <;> simp [lazy, indB, e]
theorem advantageNeeded : AdvantageNeeded := fun G k g h hk hp hh hr => by
  refine ⟨real_one hk hp hh hr, table_small hk hp hh hr, fun B hm a b c => ?_⟩
  have fit : (peeker k g h).Meets Box.strings (Law.Plain (Box.queried fun _ => true) · 1) 0 0 2 := ⟨mass_both, fun pub => by
    rw [peeker_tree hp hh hr pub rfl rfl]
    exact ⟨(Bool.toNat_le _).trans one_le_two, fun _ => ⟨(Bool.toNat_le _).trans (by have := Bool.toNat_le (Box.strings (G := Empty) (M := box k) (.hash (fun _ => .sent (spot hp hr)) (pub.2 (spot hp hr), none))); omega), fun _ => trivial⟩⟩⟩
  obtain ⟨tw, -, fl, few⟩ := tangles G k _ _ (hk ▸ plain_spread)
  have r (pt w) := _root_.Adaptive.Tables.Witness.Named.reads_free (pairCells k) pt .closed (peeker k g h) 0 2 w
  have w := _root_.Adaptive.Tables.cellsNamed.2.2 _ _ _ _ (box k) .closed _ _ 0 0 2 fit _root_.Adaptive.Tables.Witness.still (pairCells k) 2 1 0 B _ (· = true)
    one_pos few a b c ⟨fun _ _ => ⟨r .., r ..⟩, r .., r ..⟩ (r ..)
  have cs : (Fintype.card (Spot k) : ℝ) = places k := by simp [places]
  have cc : (Fintype.card MoulinMajority.Coins : ℝ) = 2 ^ 256 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  have cp : (Fintype.card (pairCells k).Γ : ℝ) ≤ places k := by
    have : (1 : ℝ) ≤ k.r := by exact_mod_cast hr
    simpa [places] using le_mul_of_one_le_right (Nat.cast_nonneg #k.pairs) this
  simp only [cs, cc, Nat.cast_one, mul_one, Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_mul, zero_add, Box.reach, Real.sqrt_zero, add_zero] at w
  have w' := (le_abs_self _).trans (w (by norm_num)).2.2
  rw [real_one hk hp hh hr, fl, hk, plain_fail] at w'
  have t := table_small hk hp hh hr
  have κ : places k * (places k - 1) / 2 ^ 256 ≤ 1 / 2 ^ 182 := (keys_le hm).trans (by norm_num)
  have κ0 : 0 ≤ places k * (places k - 1) / 2 ^ 256 := keys_nonneg k
  have m0 : 0 ≤ places k := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have tw' := tw.trans (show places k ^ 2 * (1 / 2 ^ 256) ≤ (1 : ℝ) / 2 ^ 182 from
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ m0 hm 2) (by positivity)).trans (by norm_num))
  have rt : 2 * Box.rate 0 0 2 (2 / 2 ^ 256) (2 * (2 + Fintype.card (pairCells k).Γ) + places k * (places k - 1) / 2 ^ 256) ≤ 1 / 2 ^ 200 := by
    unfold Box.rate
    have u : 2 * (2 + (Fintype.card (pairCells k).Γ : ℝ)) + places k * (places k - 1) / 2 ^ 256 ≤ 2 * (2 + 2 ^ 37) + 1 / 2 ^ 182 := by
      have := cp.trans hm; gcongr
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u (by positivity)) (by norm_num)) zero_le_two).trans (by norm_num)
  have sum : (1 : ℝ) / 2 ^ 512 + 1 / 2 ^ 182 + 1 / 2 ^ 200 + 1 / 2 ^ 182 ≤ 1 / 2 ^ 170 := by norm_num
  generalize (1 : ℝ) / 2 ^ 512 = x₁ at *; generalize (1 : ℝ) / 2 ^ 182 = x₂ at *; generalize (1 : ℝ) / 2 ^ 200 = x₃ at *; generalize (1 : ℝ) / 2 ^ 170 = x₄ at *
  linarith
end MoulinHelped.Adaptive.OnBytes.Superposed.Witness
