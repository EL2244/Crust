import Refine.Graupel.Witness.Rate
import Graupel.Witness.Delivery.OnLuck
/-! # A deployment on which the run signs with a positive mean chance -/
noncomputable section
namespace Refine.Graupel.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result
open Graupel.Luck Graupel.Live Graupel.Control
namespace Often
abbrev Fn := Key → (x : PrfInput) → x.Ans
def partyOf (i : U8) : Party := Fin.ofNat 128 (i.val - 1)
theorem partyOf_eq {i j} (h : Names i j) : partyOf i = j := Fin.ext (by
  have := j.2; have h' : i.val = j.val + 1 := h
  show (i.val - 1) % 128 = j.val
  omega)
def ctx (view : Str 64#usize) (n : Usize) (source : Option (Str 64#usize)) : Context :=
  ⟨dig view, Fin.ofNat 56 n.val, source.elim 0 dig⟩
theorem ctx_eq {view n source c} (h : AtContext view n source c) : ctx view n source = c := by
  obtain ⟨a, b, d⟩ := h
  cases c with | mk v a' e =>
  dsimp only at a b d
  rw [ctx, a, d, b]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt a'.2)
def padOf (word : Bytes) : Masked := if h : ∃ m, word = ascii (padName m) then h.choose else .w
theorem pad_inj (m m' : Masked) (h : ascii (padName m) = ascii (padName m')) : m = m' := by
  cases m <;> cases m' <;> first | rfl | exact absurd h (by decide)
theorem padOf_eq (m : Masked) : padOf (ascii (padName m)) = m := by
  have h : ∃ m', ascii (padName m) = ascii (padName m') := ⟨m, rfl⟩
  rw [padOf, dif_pos h]; exact (pad_inj _ _ h.choose_spec).symm
theorem fit (u : Use) (c : u.Coins) (n : ℕ) : ((coinBytes u c).take n).length ≤ Usize.max :=
  fits (by rw [List.length_take, coinBytes_length]; cases u <;> simp only <;> omega)
def drawn (f : Fn) (key : Key) (j : Party) (s : Seed) (u : Use) (c : Context) : Bytes := coinBytes u (f key (.coins j s u c))
def padded (f : Fn) (key : Key) (i j : Party) (m : Masked) (c : Context) : List ℕ := padValues m (f key (.pad i j m c))
@[reducible] def withFn (f : Fn) (X : Ext) : Ext :=
  { X with
    hash_draw k i fresh word n view source length := ok ⟨vec ((drawn f (Rust.fixed 32 k.val) (partyOf i) (Rust.fixed 48 fresh.val)
      (Signs.useOf (bytes word.val)) (ctx view n source)).take length.val) (fit _ _ _)⟩
    hash_pad k word low high view n source count _ := Hash.wide ((padded f (Rust.fixed 32 k.val) (partyOf low) (partyOf high)
      (padOf (bytes word.val)) (ctx view n source)).take count.val)
    hash_view_key k low high view target :=
      ok (arr 32#usize (f (Rust.fixed 32 k.val) (.gate (partyOf low) (partyOf high) (dig view) (partyOf target)))) }
theorem pad_len (m : Masked) (v : m.Pad) : (padValues m v).length ≤ 2 ^ 24 := by
  cases m <;> simp only [padValues, vals, List.length_ofFn, List.length_singleton] <;> norm_num
theorem pad_mod (m : Masked) : padModulus m ≤ 2 ^ 64 := by cases m <;> decide
theorem prfs (f : Fn) (X : Ext) : Prfs (withFn f X) f where
  draw k i fresh word n view source length key j string u c hk hi hf hw hc _ := by
    refine (spec_ok _).2 ((bytes_vec _ (fit _ _ _)).trans ?_)
    show (drawn f _ _ _ _ _).take _ = (drawn f key j string u c).take _
    rw [Hash.fixed_eq hk, partyOf_eq hi, Hash.fixed_eq hf, hw, Signs.useOf_eq, ctx_eq hc]
  pad k word low high view n source count modulus key i j m c hk hw hi hj hc _ _ := by
    show Hash.wide ((padded f _ _ _ _ _).take _) ⦃ v => nats v.val.val = (padded f key i j m c).take _ ⦄
    rw [Hash.fixed_eq hk, partyOf_eq hi, partyOf_eq hj, hw, padOf_eq, ctx_eq hc]
    exact Hash.wide_spec _ ((List.length_take_le' ..).trans (pad_len m _)) fun x hx =>
      (padValues_lt m _ x (List.mem_of_mem_take hx)).trans_le (pad_mod m)
  view_key k low high view target key i j l hk hi hj hl := by
    refine (spec_ok _).2 ((bytes_arr _ _).trans ?_)
    rw [Hash.fixed_eq hk, partyOf_eq hi, partyOf_eq hj, partyOf_eq hl]; rfl
def swap (D : Deployment) (f : Fn) : Deployment :=
  { D with
    F := ⟨D.F.hash, f⟩
    X O := withFn f (Signs.stocked O (D.X O))
    oracles O := by obtain h := D.oracles O; cases h; constructor <;> assumption
    hashes O := by obtain h := D.hashes O; cases h; constructor <;> assumption
    prfs O := prfs f _
    reports O := D.reports O
    stored O p hT hN hi hA hh := D.stored O p hT hN hi hA hh }

theorem luck_any (E : Evaluator) (right : E.Correct (2 ^ (-990 : ℝ))) (passing : Passing E (fun _ => True) 1 0)
    (hash T N C t I msg) (few : #C < T) (many : T ≤ #t.signers) (most : N ≤ 128) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
    (a) (mem : a ∈ I) (has : ∀ a ∈ I, t.Has a) : ∃ prf, 1 / 50000 ≤ luck (E := E) ⟨hash, prf⟩ T N C t I msg := by
  let F : Primitives E := ⟨hash, fun _ x => x.dist.support_nonempty.some⟩
  have g := _root_.Graupel.Filter.rate
  have ideal : IdealLess 128 (1 / 45000) 0 := ideal_outright.2.2.2.2.mono (by have : 0.035 ≤ filterRate := g; linarith)
  have card : #t.signers ≤ 128 := (card_le_univ _).trans_eq (Fintype.card_fin 128)
  have none : #(∅ : Finset Party) < T := by rw [card_empty]; omega
  have every (j) (m : j ∈ t.signers) : j.val < N ∧ j ∉ (∅ : Finset Party) := ⟨(good j m).1, notMem_empty j⟩
  obtain ⟨f, k⟩ := Some.some_prf F T N C t I msg a fun j m => (good j m).2
  have s := Graupel.Luck.Quiet.soundX E F T N ∅ t I msg none many every ⟨a, mem⟩ has a most card mem
  have ti := tiedOn E F T N ∅ t I msg none many every ⟨a, mem⟩ has _ (fun _ => True) 1 0 a most mem (by positivity) right passing
  have id := ideal (tester E fun _ => True) t 1 a (card_pos.1 (by omega)) card (has a mem) passing.streamed
  have e₂ : genIdeal (tester E fun _ => True) t a - advGeneratorOn (fun _ => True) t a ≤ genReal (tester E fun _ => True) t a :=
    below_of_abs (le_refl (advGeneratorOn (fun _ => True) t a))
  have small {e : ℝ} (h : e ≤ -30) : (2 : ℝ) ^ e ≤ 2 ^ (-30 : ℤ) := by
    rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast h)
  have z := small (e := -990) (by norm_num)
  have u := (Uniform.oneBlock (fun _ => True) t a).trans (small (by norm_num))
  refine ⟨f, le_trans ?_ (s.trans k)⟩
  simp only [one_pow, mul_one, mul_zero, Pi.zero_apply] at id ti
  generalize (2 : ℝ) ^ (-990 : ℝ) = z' at z ti
  norm_num at z u id ti ⊢
  linarith
end Often
open Often in
theorem signsOften : SignsOften := by
  intro msg hl hh
  obtain ⟨E, all, right, alike⟩ := Every.everyBlock
  let D₀ := deploymentOf (Joint.circuit E) id reading (Joint.returns E) 2 2 (by decide)
  have pass (T α) : (Joint.copy E).passes ((Joint.copy E).eval T α) := by
    rw [Joint.eval_eq, Joint.passes_iff]; exact all _
  have cor : (Joint.copy E).Correct (2 ^ (-990 : ℝ)) :=
    le_trans (MeasureTheory.OuterMeasure.mono _ fun κ h r => h (Joint.right E alike r)) right
  have passing : Passing (Joint.copy E) (fun _ => True) 1 0 := ⟨zero_le_one, le_rfl, by
      rw [ENNReal.ofReal_one]; exact ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun _ _ => trivial).ge,
    le_of_eq_of_le ((PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun _ _ h => h.2 (pass _ _))) zero_le⟩
  have good : ∀ j ∈ ({0, 1} : Finset Party), j.val < 2 ∧ j ∉ (∅ : Finset Party) := by decide
  have has : ∀ a ∈ ({0} : Finset Attempt), (⟨{0, 1}, 0⟩ : Task).Has a := by
    intro a m; rw [mem_singleton.1 m]; show 0 < 7 * (0 + 1); omega
  obtain ⟨f, hf⟩ := luck_any (Joint.copy E) cor passing D₀.F.hash 2 2 ∅ ⟨{0, 1}, 0⟩ {0} msg (by simp) (by decide) (by omega) good 0
    (by simp) has
  have runs : (swap D₀ f).Runs ⟨{0, 1}, 0⟩ ∅ {0} msg :=
    ⟨⟨by show #(∅ : Finset Party) < 2; simp, by show 2 ≤ _; decide, good, by simp, has, hl, hh⟩, fun O pk hA =>
      let ⟨V, a, b⟩ := Signs.stocks O (D₀.X O) pk msg hA; ⟨V, a, b⟩⟩
  exact ⟨swap D₀ f, ⟨rfl, rfl, hashOf_standard _ _ _, ⟨_, _, _, _, HEq.rfl⟩, pass, cor, fun _ _ _ _ _ => pass _ _, passing⟩, runs,
    signsAt_of Main.delivers runs (by positivity) cor hf⟩
end Refine.Graupel.Witness
