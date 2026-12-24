import Rime.Counted.Proof.Chain.Join
open Cost Cost.Circuit Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted
open Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
open Rime.Counted.Lin
open Cost.Circuit (lay)
variable {x : Caps} {D : Val → PMF ℤ} {y : Prices} {c : ℕ → ℕ} {p : ℕ}

def passC : Code := .comp .ask (.pair (.num 0) (.comp .snd .fst))
instance : Cost.Plain leftCall passC 1 := by unfold passC; infer_instance
theorem pass_lay {j : ℕ} (hj : j < 2) (a g w : ℕ) (s : Val) : ∃ u ∈ lay (lends x 0) a g passC (.node (site j w) (.known s)), ∀ d, u.pre + (u.back d).1 ≤
    7 + ((site j w).whole + (answer x j).reads d + g * (((site j w).size - 1) / 1088 + max 1 (perms x j d))) := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals
    refine ⟨_, rfl, fun d => ?_⟩
    cases d
    exacts [Nat.le_add_right 7 _, le_of_eq rfl, le_of_eq rfl]
def Passes (c : ℕ → ℕ) (p : ℕ) : Prop := 1 ≤ c 3 ∧ 8 ≤ c 48 ∧ p ≤ c 52 ∧ ∀ j < 2, 6 ≤ c (46 + 4 * j) ∧ 2 ≤ c (47 + 4 * j) ∧ 1 ≤ c (49 + 4 * j) ∧
  let c (n : ℕ) := c (60 + 80 * j + n); 2 ≤ c 0 ∧ 1 ≤ c 2 ∧ 5 ≤ c 3 ∧ c 4 = 0 ∧ 1366 ≤ c 6 ∧ 1 ≤ c 11 ∧ 1344 ≤ c 12 ∧ 1 ≤ c 14
instance : Decidable (Passes c p) := by unfold Passes; infer_instance
theorem reads_le (j : ℕ) (d : Need) : (answer x j).reads d ≤ 1344 * (perms x j d - 1) + 1347 := by
  have key (w r : ℕ) (h : r = 1344 ∨ r = 1088) : (Shape.cell w (.known (num 0)) (.known (num 0))).reads d ≤ 1344 * ((d.cut w + r - 2) / r - 1) + 1347 := by
    have z (e : Need) : (Shape.known (num 0)).reads e = 0 := by cases e <;> rfl
    obtain rfl | rfl := h <;> cases d <;> simp only [Shape.reads, Need.cut, z] <;> omega
  match j with
  | 0 => exact key 10753 _ (.inl rfl)
  | 1 => exact key (8 * x.L + 1) _ (.inr rfl)
  | _ + 2 => exact key 2049 _ (.inr rfl)
theorem Passes.units (h : Passes c p) {j : ℕ} (hj : j < 2) (a g w : ℕ) (s : Val) :
    ∃ u ∈ lay (lends x 0) a g passC (.node (site j w) (.known s)), ∀ d, u.pre + (u.back d).1 ≤ Counted.units c a g j w (perms x j d) := by
  obtain ⟨u, hu, le⟩ := pass_lay (x := x) hj a g w s
  refine ⟨u, hu, fun d => (le d).trans ?_⟩
  obtain ⟨-, -, -, c0, c2, c3, c4, c6, c11, c12, c14⟩ := h.2.2.2 j hj
  beta_reduce at c0 c2 c3 c4 c6 c11 c12 c14
  have r := reads_le (x := x) j d
  have sj : j.size ≤ 1 := Nat.size_le.2 hj
  have a₁ : (site j w).whole ≤ 2 * w + 12 := by
    simp only [site, Shape.whole, Shape.reads, Shape.text, Need.cut, Need.fst, Need.snd, Val.size, Nat.size_zero]; omega
  have a₂ : ((site j w).size - 1) / 1088 ≤ (w + c (60 + 80 * j + 3)) / 1088 := by
    simp only [site, Shape.size, Val.size, Nat.size_zero]; omega
  generalize perms x j d = q at *
  have b₀ := Nat.mul_le_mul_right w c0
  have b₁ := Nat.mul_le_mul (Nat.mul_le_mul_right g c2) a₂
  have b₂ := Nat.mul_le_mul_right g c11
  have b₃ := Nat.mul_le_mul_right (q - 1) (Nat.add_le_add (c12.trans (Nat.le_add_right _ (c (60 + 80 * j + 13) * a))) (Nat.mul_le_mul_right g c14))
  have b₄ := Nat.mul_le_mul_left g (show max 1 q ≤ 1 + (q - 1) by omega)
  simp only [Counted.units, Finset.sum_range_succ', Nat.mul_zero, Nat.add_zero, Nat.reduceAdd, c4, Nat.not_lt_zero, if_false]
  rw [Nat.add_mul, one_mul] at b₃
  rw [one_mul] at b₁ b₂
  rw [Nat.add_zero] at b₀
  rw [Nat.mul_add] at b₄ ⊢
  omega
open Classical in
theorem Passes.steps (h : Passes c p) (hp : perms x 1 .all ≤ p) (z : Hash) :
    (library x D y 0).toll (.inl (code (Sum.inl z : Call x))) + 2 * (code (Sum.inl z : Call x)).size + 6 ≤
      Counted.steps y c (kind x (.inl z)) (code (Sum.inl z : Call x)).size := by
  obtain ⟨a, b, d, -⟩ := h.2.2.2 _ (kind_lt (x := x) (.inl z))
  have e : perms x (code (Sum.inl z : Call x)).snd.fst.nat .all ≤ c (48 + 4 * kind x (.inl z)) := by
    cases z; exacts [perms_xof.le.trans h.2.1, hp.trans h.2.2.1]
  change ite _ _ _ + _ + _ ≤ _
  rw [if_pos (.inr ⟨rfl, rfl⟩), if_neg (by decide)]
  generalize (code (Sum.inl z : Call x)).size = ℓ at *
  have f := Nat.mul_le_mul_right (ℓ / 1088) d
  have := Nat.mul_le_mul_left y.g (show (ℓ - 1) / 1088 + perms x (code (Sum.inl z : Call x)).snd.fst.nat .all ≤
    c (48 + 4 * kind x (.inl z)) + c (49 + 4 * kind x (.inl z)) * (ℓ / 1088) by omega)
  have := Nat.mul_le_mul_right ℓ b
  unfold Counted.steps; omega
theorem skips_none {Q β : Type} {R : Q → Type} {a : Q → Bool} (h : ∀ z, ¬ a z) : ∀ p : Prog Q R β, Skips a p
  | .ret _ => trivial | .draw _ k => fun b _ => skips_none h (k b) | .ask z k => Skips.ask.2 ⟨h z, fun r => skips_none h (k r)⟩
def signsL (p : ℕ) : Lins := { tollL p with call := one 7 (p + 1) }
def EufCovers (c : ℕ → ℕ) (A : Marking) (B : Turning) (p : ℕ) : Prop := let φ := (signL B (signsL p)).up 331
  Passes c p ∧ Prints c ∧ 8 ≤ p ∧ (signsL p).Plain ∧ φ.Plain ∧ A.s + 3 * B.s + 2 ^ 16 + 2000 ≤ c 0 ∧
    Covers c (A.move φ) ((((A.ends φ).plus (B.ends 2 (signsL p))).plus (Counted.Lin.scale 2 βL)).add 200) (one 0 0)
instance {c A B p} : Decidable (EufCovers c A B p) := by unfold EufCovers; infer_instance
theorem euf_solved {A : Marking} {B : Turning} (H : Hyps x D) (hA : A.Holds x) (hB : B.Holds x (EufCert x))
    (law : EufLaw x) (hp : perms x 1 .all ≤ p) (cov : EufCovers c A B p) (use : Bool) (j : HonestParty x.G) :
    Solved x D 0 c (Rime.B 2592) (Signs x.L Bytes) (Option (Signed × Bytes)) Sum.isLeft
      (fun P => (forger x.C x.S use j).run ((Shake.marker x.C x.S).run P)) fun _ => 0 := by
  have caps := H.caps
  obtain ⟨pass, prints, p8, p₁, p₂, c0, cov⟩ := cov
  obtain ⟨pA, eA, hA, a₁, a₂⟩ := hA
  obtain ⟨oB, eB, hB, b₁, b₂⟩ := hB
  obtain ⟨M₁, z₁, C₁⟩ := mark_cert hA (by omega)
  obtain ⟨M₂, z₂, C₂⟩ := hB use j
  have n₂ : 2 * x.N < 2 ^ 290 := by omega
  have z₃ := size_limited (c := .num 0) n₂ z₂ (by decide)
  refine solved_of (Θ := Unit) (δ := 0) (e₁ := 0) (M := M₁.comp (M₂.limited (2 * x.N) (.num 0)) Library.Programs.marker passC)
    (L := (markL x).comp (eufL x use j)) H (fun y => ?_) (Cost.Plain.mono (c := passC) inferInstance pass.1) leftCall_isLeft
    (by simp only [passC, Reduction.comp, handler, Reduction.size, Code.size, Nat.size_zero, Nat.size_one] at *; omega) prints (fun P hP z => ?_)
    fun _ _ => by simp
  swap
  · have hP' : Sends (midMark x) ((Shake.marker x.C x.S).run P) (2 * x.N) := by
      have := (Shake.passedUp x.ρ H.row _ _ _ _ _ x.S x.b wire_wired ⟨H.ok, shows_wire _⟩ P (Gains.counted 0) x.N hP).2
      rwa [show midMark x = Shake.Plan.onHash from funext fun z => by rcases z with (_ | _) | _ <;> rfl]
    refine ((Close.of_same (ε := 0) (law H.row use j _ hP' z)).trans (.of_alike (ε := 0) ?_)).mono (by simp)
    refine (congrArg (Alike _) (congrFun (comp_run (markL x) (eufL x use j) P) z)).mpr ?_
    exact run_alike _ (fun vk => (limited_alike hP vk).symm) z
  have own := cov.own (x := x) (y := y)
  have m₁ := marking_le (x := x) (y := y) A.n A.q p₂
  have m₂ := B.n₀.le_on (x := x) (y := y) p₁
  have m₃ := le_serve (x := x) (y := y) A.k A.w
  have m₄ := le_serve (x := x) (y := y) B.k₀ B.w
  have a₁ := a₁ (((signL B (signsL p)).up 331).at x y)
  have a₂ := a₂ (((signL B (signsL p)).up 331).at x y)
  have b₂ := b₂ ((signsL p).at x y)
  have call : ((signsL p).at x y).call = (p + 1) * y.g := at_one (by omega)
  have bit : ((signsL p).at x y).bit = y.bit := by simp only [signsL, tollL, Lins.at, afford]; omega
  obtain ⟨S₂, C₂⟩ := @C₂ _ _ (Lins.lends (y := y) H 0 (signsL p)) 0 nofun _ 0 n₂ _ (scheme_of H y 0)
    (fun k => by rw [call, bit]; exact toll_le y (by simp only [Val.size, Nat.size_zero]; omega) hp) (tollL_tolls (p := p) hp).2.2
  obtain ⟨S₁, C₁⟩ := C₁ _ 0 _ (dues y) (eB.at ((signsL p).at x y) + 0 + 6) (Lins.lends (y := y) H 0 ((signL B (signsL p)).up 331))
    (scheme_of H y 0) (Nat.add_le_add_left (Nat.le_add_left ..) _)
  have up : Raised 331 (signing (Rates.at { B.p with op := oB } ((signsL p).at x y)) (B.n.at x (dues y) ((signsL p).at x y))) (((signL B (signsL p)).up 331).at x y) := by
    obtain ⟨a, b, d, e, f, g, h⟩ := signL_raised (x := x) (y := y) p₁ b₁
    rw [Lins.up_at]
    exact ⟨a, Nat.add_le_add_right b _, Nat.add_le_add_right d _, e, f, Nat.add_le_add_right g _, Nat.add_le_add_right h _⟩
  have C₃ := (C₂.capped (d := noMid x) n₂ up.onMid (declines_zero no_mid)).lands (lands_signs (θ := plain x) hp p8 call.ge bit.ge (tollL_req p).ge)
  have T := (Cert.comp (a := passC) (C₁ (plain x)) C₃ (fits_marker port_tagged) fun z v s t k hz hc _ => by
    cases z; exacts [absurd hc.2.1 Bool.false_ne_true, absurd hz Bool.false_ne_true]).at join_low
  have W := piece_turns (Lins.lends (y := y) H 0 (signsL p))
  have rest : Cert (library x D y 0) 0 _ Sum.isLeft ((markL x).comp (eufL x use j)) (allPort x y c (pA.at (((signL B (signsL p)).up 331).at x y) +
      marking x (dues y) A.n A.q (((signL B (signsL p)).up 331).at x y) + 331 + 21)) _ _ never (sized (x.B + spare)) never _ 0 _ _ :=
    ⟨fun _ _ h => h.elim, fun z w s t k hz hc hS => by
      obtain z | z := z
      swap
      · cases hz
      obtain ⟨⟨⟩, -⟩ := hc
      have := pass.steps (D := D) (y := y) hp z
      exact .ask rfl fun r _ ⟨e, l⟩ => .ret ⟨⟨e, l.trans (by norm_num)⟩, rfl, by
        change 5 + (code (Sum.inl z : Call x)).size + 1 + (0 + (library x D y 0).toll (.inl (code (Sum.inl z : Call x)))) ≤ _ - _; omega⟩,
    fun z w s t k hz hc hS => by
      obtain z | z := z
      exacts [absurd rfl hz, T.host _ w s t k hz ⟨hc.1, rfl, hc.2 rfl⟩ hS],
    fun a w s t k h => T.last a w s t k ⟨h.1, h.2.trans (Nat.le_sub_of_add_le (Nat.add_assoc ..).le)⟩⟩
  refine ⟨_, _, (), _, fun _ => _, _, _, _, _, nought, fun _ => 0, ⟨Turns.beside (Z₀ := Empty) (bad := fun _ => false)
    ⟨fun _ => W.inj (plain x), fun _ => W.law _, fun _ _ _ => rfl, nofun⟩ _ _ _, fun _ => rest, fun z w hw => (T.first z w hw.1).mono
      fun u w g ⟨a, k, b, d⟩ => ⟨⟨a, a ▸ keys_size H.row _⟩, (), k, b, d⟩, fun _ => skips_none (by rintro (_ | _ | _) <;> exact Bool.false_ne_true) _⟩,
    fun _ k s t h => ⟨rfl, fun i hi a g w => pass.units hi a g w t, trivial, Nat.zero_le _, _, rest, h, fun _ _ _ _ => ⟨0, trivial, Nat.zero_le _⟩⟩,
    by decide, le_trans ?_ own⟩
  have β : ((signsL p).at x y).β = x.B + wide := rfl
  simp (disch := omega) only [Marking.move, Marking.ends, Turning.ends, at_add, at_plus, at_one, at_scale, at_β, Price.on_at, atom, total, marking, one_mul, β]
  refine le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (?_ : _ ≤ _))) (le_trans (le_of_eq (Nat.add_comm ..))
    ((Nat.add_le_add_left ?_ _).trans (Nat.le_add_right ..))) <;> omega
end Rime.Counted
