import Common.Hops.Proof.LawComp
import Rime.Counted.Proof.Chain.Flat
import Rime.Counted.Proof.Chain.Top
open Cost Rime.Counted.Library.Programs Rime.Counted.Witness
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
open Cost.Circuit (toView keyBits beside)
set_option linter.unusedSectionVars false
variable {x : Caps} {D : Val → PMF ℤ} {y : Prices} {I' Q' α' : Type} {R' : Q' → Type} [Cost.Data I'] [Cost.Data Q'] [∀ z, Cost.Data (R' z)] [Cost.Data α'] [Nonempty α']
  [Cost.Inj Q'] [Cost.Inj α'] {δ : ℝ≥0∞} {i : ℕ} {c c' : ℕ → ℕ}

theorem blank_size (row : x.ρ ∈ Rime.rows) : (code (blank x)).size ≤ spare := by
  have a := Costs.parts_length x.G
  obtain ⟨b, n⟩ := (by decide : ∀ ρ ∈ Rime.rows, ρ.n.choose (ρ.t - 1) ≤ 10 ∧ ρ.n ≤ 5) _ row
  change (pieceSets x.G).length ≤ x.ρ.n.choose (x.ρ.t - 1) at a
  have d := b_size (n := 64) 0; have k := b_size (n := 32) 0
  have v : (code (0 : Vec 6 Fq)).size ≤ 1536 * (1 + 1) + 1 := Cost.Met.fun_size _ fun _ => le_rfl
  have l := Cost.Met.list_size (b := 3073) ((pieceSets x.G).map (0 : PieceSet x.G → Vec 6 Fq)) fun u h => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact v
  have p := Cost.Met.fun_size (n := x.ρ.n) (α := Dig × List Dig × Option (B 2592)) (b := 518) (fun _ => (0, [], none)) fun _ => by
    change (code (0 : B 64)).size + 3 + 1 ≤ _; omega
  have s := Cost.Met.fun_size (n := x.ρ.n) (α := Box × Bytes) (b := 520) (fun _ => (([], 0), [])) fun _ => by
    change 2 + (code (0 : B 64)).size + 1 + 2 + 1 ≤ _; omega
  rw [List.length_map] at l
  have z := Cost.Met.bytes_size []
  have e : (code (blank x)).size = (code (0 : B 64)).size + ((code (0 : B 32)).size + ((code (0 : B 64)).size +
    ((code (α := Fin x.ρ.n → Dig × List Dig × Option (B 2592)) fun _ => (0, [], none)).size +
      (code ((pieceSets x.G).map (0 : PieceSet x.G → Vec 6 Fq))).size + 1) + 1) + 1 + (code (α := Fin x.ρ.n → Box × Bytes) fun _ => (([], 0), [])).size + 1) + 1 +
    ((code ([] : Bytes)).size + ((code ([] : Bytes)).size + (code ([] : Bytes)).size + 1) + 1) + 1 := rfl
  rw [e, spare, z, List.length_nil]; omega
def Prints (c : ℕ → ℕ) : Prop := 2 ^ 24 ≤ c 1 ∧ ∀ j < 2, 1 ≤ c (47 + 4 * j) ∧ c (46 + 4 * j) + 2 ≤ c 54 ∧ c (48 + 4 * j) ≤ c 55 ∧
  c (47 + 4 * j) + 58 ≤ c 56 ∧ c (49 + 4 * j) ≤ c 57
instance : Decidable (Prints c) := by unfold Prints; infer_instance
def total (x : Caps) (f start out b : ℕ) : ℕ := start + out + b + x.B + 2 ^ 24 + 2 ^ 18 + x.N * (f + x.B + 346)
theorem solved_of {Θ : Type} {M : Reduction} {L : Whole x I' R' α'} {below : Q' → Bool} {held : Adversary x → I' → Prog Q' R' α'} {e : ℕ → ℝ≥0∞}
    {e₁ : ℝ≥0∞} (H : Hyps x D) (ready : ∀ y, ∃ (p : Θ → L.Z → ℕ × Val) (m θ₀ bad S f start out b φ Φ : _), Fitted x D y i c δ M L p m θ₀ bad S f start out b ∧
      Viewed x D y i c δ M L p m S f out b φ Φ ∧ φ.text ≤ 2 ^ 12 ∧ total x f start out b ≤ ownSteps x y c)
    {mk : Val → Bool} (plain : Cost.Plain mk M.ans (c 3)) (hmk : ∀ z : Q', mk (code z) → below z) (c0 : M.size + M.ans.size + 2 ^ 16 ≤ c 0)
    (P : Prints c) (law : ∀ A, Sends Sum.isLeft A x.N → ∀ z, Close (2 ^ 23) e₁ (held A z) (L.run A z)) (he : ∀ T : ℕ, 1 ≤ T → δ * T + e₁ ≤ e T) :
    Solved x D i c I' R' α' below held e := by
  have bits : 1 ≤ c 47 ∧ 1 ≤ c 51 := ⟨(P.2 0 (by omega)).1, (P.2 1 (by omega)).1⟩
  refine ⟨⟨M, fun y A hA => ?_⟩, halted x M, fun y A Λ hA hΛ => ?_⟩
  all_goals obtain ⟨p, m, θ₀, bad, S, f, start, out, b, φ, Φ, C, V, s, t⟩ := ready y; unfold total at t
  · have := Nat.mul_le_mul_left x.N (show f + x.B ≤ f + x.B + 346 by omega)
    obtain ⟨h1, h2⟩ := C.ruled (T := ownSteps x y c) V plain hmk (by omega) P.1 bits (by omega) hA
    exact ⟨h1, fun z hz => ((law A hA.1 z).trans (h2 z hz)).mono (he _ (by omega))⟩
  · have caps := H.caps
    have c56 := (P.2 0 (by omega)).2.2.2.1
    have c47 := (P.2 0 (by omega)).1
    obtain ⟨h1, h2⟩ := C.printed (T := countedSteps x y Λ c) (below := below) (a := c 54 + c 55 * y.g) (p := c 56 - 59 + c 57 * y.bit) H.row (by omega)
      (blank_size H.row) (fun j hj ℓ => by
        obtain ⟨-, a₀, a₁, a₂, a₃⟩ := P.2 j hj
        have b₁ := Nat.mul_le_mul_right y.g a₁
        have b₂ := Nat.mul_le_mul_right ℓ (show c (47 + 4 * j) ≤ c 56 - 59 + 1 by omega)
        have b₃ := Nat.mul_le_mul a₃ (blocks_bit y ℓ)
        simp only [steps, Nat.mul_add, Nat.add_mul, Nat.mul_comm y.g (c _), Nat.mul_left_comm y.g, Nat.mul_assoc] at *; omega) bits c0 P.1 (by
        rw [show c 56 - 59 + c 57 * y.bit + 59 = c 56 + c 57 * (y.g / 1088 + 1) by unfold Prices.bit; omega,
          show f + 346 + x.B = f + x.B + 346 by omega, Nat.mul_comm _ x.q, Nat.mul_comm _ Λ]
        unfold countedSteps spare; omega) hA hΛ
    exact ⟨h1, fun z hz => ((law _ (fun vk => cut_sends _ _ _ _ (hA.1 vk)) z).trans (h2 z hz)).mono (he _ (by unfold countedSteps; omega))⟩

variable {X : Chain x I' R' α'} [m : Merges x X.V] {lay : I' → PMF Wide.Patch} {thin : X.σ × Wide.Patch → (z : Hash) → Low x R' (Ans x.L z)}
  {Ml M : Reduction} {l v a : Code} {ψ : Fees} {Sl : Ghost x → ℕ → Cost.Rep (liftL x).σ} {F sl ol u b : ℕ} {φ : Circuit.Shape} {θ : Ghost x} {E : Library}
variable (x X lay thin) in
abbrev wholeL : Whole x I' R' α' := (liftL x).comp (flat' x X lay thin)
def wholeM (Ml Mf : Reduction) : Reduction := Ml.comp Mf Library.Programs.marker (.comp Mf.ans toView)
def wholeAt (θ : Ghost x) : (Empty ⊕ Empty) ⊕ Piece → ℕ × Val := Sum.elim (fun z => pieceAt θ ((two (x := x) noM noM).at' z)) (pieceAt θ)
def wholeOf (x : Caps) : (z : (Empty ⊕ Empty) ⊕ Piece) → Val → Two (Two Nothing Nothing) (Piece.Ans x.L) z :=
  joint (fun z w => (two (x := x) noM noM).get z (pieceOf x.L ((two (x := x) noM noM).at' z) w)) (pieceOf x.L)
theorem comp_run {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (L : Layer I R α I' R' α')
    (L' : Layer I' R' α' I'' R'' α'') (A) : (L.comp L').run A = L'.run (L.run A) := Hop.composes _ _ _ _ _ _ _ _ _ _ _ _ L L' A
theorem whole_law {A : Adversary x} (h : Sends Sum.isLeft A x.N) (z : I') :
    Alike ((flat' x X lay thin).run ((lift x.C x.S).run A) z) ((wholeL x X lay thin).run A z) := by
  have fits : x.C.w.Fits := (wire_wired (x := x)).1
  have same : (lift x.C x.S).run A = (relabel x.C x.S).run ((Shake.marker x.C x.S).run A) :=
    (comp_run (Shake.marker x.C x.S) (Shake.rekey x.C x.S) A).trans (Shake.rekey_run (C := x.C) x.S fits.vk _)
  refine (congrArg₂ Alike (congrArg ((flat' x X lay thin).run · z) same)
    (congrFun ((comp_run (liftL x) (flat' x X lay thin) A).trans (congrArg _ (comp_run (markL x) (relabel x.C x.S) A))) z)).mpr ?_
  exact run_alike _ (fun vk => run_alike _ (fun vk => (limited_alike h vk).symm) vk) z
theorem whole_still (short : ∀ xi, Skips Shake.long (x.S.key xi)) (h : Still X m fun _ => true)
    (g : ∀ t z, ¬ Shake.long z → Skips (Sum.elim (fun _ => false) turns) (thin t z)) (z : I') :
    Skips (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) turns)) ((wholeL x X lay thin).first z) :=
  Skips.first (a := Sum.elim Shake.long fun _ => true) (L := liftL x) (L' := flat' x X lay thin)
    (fun vk => skips_mono (by rintro (_ | _ | _) h <;> exact h) (Skips.first (a := fun _ => true) (b := fun _ => false) (L := markL x)
      (fun _ => trivial) (relabel_short short) (fun _ _ e => absurd rfl e) vk))
    (fun z _ _ => Skips.map _ (skips_mono (by rintro (_ | _) h; exacts [rfl, h]) (h.merged z)))
    (fun | .inl z, s, e => (g s z e).map _ | .inr _, _, e => absurd rfl e) z
theorem pair_of {w p q : Val} (h : w.snd = pair p q) : w = pair w.fst (pair p q) := by
  cases w
  exacts [Val.noConfusion h, congrArg (pair _) h]
theorem left' {Q β β' γ : Type} {R : Q → Type} {J : Port Q R} {P : β → γ → ℕ → Prop} {p : Prog Q R β} {r : Cost.Run γ} (h : Sim δ J P p r) (e : β → β') :
    Sim δ J (fun b z g => ∃ a, P a z g ∧ b = e a) (p.bind fun a => .ret (e a)) r := h.left e fun a _ _ u => ⟨a, u, rfl⟩
theorem whole_rest {S : ℕ → Cost.Rep (X.σ × Wide.Patch)} {o : ℕ} (C : Lifted E δ Ml ψ Sl F sl ol u) (hβ : ψ.β = x.B + spare + 2 ^ 14)
    (C' : Cert E δ (flatM M l v a) Sum.isLeft (flat' x X lay thin) (fullPort θ ψ) (low θ E R') S never (sized ψ.β) never (sized b) 0 (fun _ => o) fun _ => 0)
    (ho : o ≤ u) (ha : ∀ k s w, S k s w → ∃ t p, w = pair t p ∧ Answers x E y i c' θ (thin s) a φ p) (more : More c' c) :
    Cert E δ (wholeM Ml (flatM M l v a)) Sum.isLeft (wholeL x X lay thin) (allPort x y c (F + 21)) (Port.low E R' (2 ^ 23) (wholeAt θ) (wholeOf x))
      (twice (Sl θ) S) never (sized (x.B + spare)) never (sized b) 0 (fun _ => ol + 12) fun _ => 0 := by
  have T := (top_comp (a := .comp (flatM M l v a).ans toView) (C.rest θ) C' port_tagged ho).at join_low
  rw [hβ, Nat.add_sub_cancel] at T
  refine ⟨T.first, fun z w s t k hz hc hS => ?_, fun z w s t k hz hc hS => ?_, T.last⟩
  swap
  · obtain z | z := z
    exacts [absurd rfl hz, T.host _ w s t k hz ⟨hc.1, rfl, hc.2 rfl⟩ hS]
  obtain z | z := z
  swap
  · cases hz
  obtain ⟨⟨⟩, -⟩ := hc
  obtain ⟨k₁, k₂, -, h₁, h₂⟩ := hS
  obtain ⟨t', p, e, h₃⟩ := ha _ _ _ h₂
  have le := more.steps (y := y) (kind_lt (x := x) (.inl z)) (code (Sum.inl z : Call x)).size
  have h := Sim.at join_low ((e ▸ flat_ans (lay := lay) (M := M) (l := l) (v := v) (t := t') h₃ z).lower (onM θ E (fullPort θ ψ) (two noM noM)))
  have τ := C.turn θ _ _ _ h₁
  obtain ⟨τ', vk⟩ := θ
  subst τ
  cases z
  all_goals
    refine Sim.right (left' (left' h _) _) _ ?_
    rintro _ w g ⟨_, ⟨r, ⟨h4, h5, h6⟩, rfl⟩, rfl⟩
    exact ⟨⟨h4.1, h4.2.trans (by norm_num)⟩, Prod.ext rfl h5, by simp only [allPort, Sum.isLeft, if_true]; omega⟩
end Rime.Counted
