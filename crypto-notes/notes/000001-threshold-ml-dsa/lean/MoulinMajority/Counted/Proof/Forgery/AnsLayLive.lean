import Quantum.Proof.WalkChainRuleCut
import Moulin.Counted.Absorb.Span
import Moulin.Counted.GameAAnswer
import Moulin.Counted.GameAOpen
import Moulin.Counted.MainLow
import Moulin.Counted.PhiKept
import Moulin.Counted.ToAllLead
import Moulin.Counted.ToAllMemberAnswer
import MoulinMajority.Counted.Proof.Forgery.AnsLazy
import MoulinMajority.Counted.Proof.Programs.Rep
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Counted.Forgery.Ans
open Cost.Val Cost.Circuit Cost.Circuit.Ab' Cost.Circuit.Lazy
variable {L : Lent} {a g : ℕ} {A A' B K X Y : Ab'} {b c c' : Code} {i k m m' p r s w w' z : ℕ} {f q h : ℕ → ℕ} {T : Val} {low : Bool}
  {F : Need → ℕ} {N : Need → Need}

instance (priority := 1200) siz_nat : Siz (Ab'.nat w s) (max (w + 1) 3) := ⟨le_rfl⟩
theorem lz_narrow (H : Lz' L a g c A B F N) (S : Sh' L a g c A A') : Lz' L a g c A A' F N := ⟨fun t p => by
  obtain ⟨x, h1, -, h3⟩ := H.out t p; obtain ⟨y, k1, k2⟩ := S.out t p
  obtain rfl : x = y := Option.some.inj (h1.symm.trans k1)
  exact ⟨x, h1, k2, h3⟩⟩
theorem Nz.from (H : Nz L a g c A w s f q h) (e : A'.Sub A) : Nz L a g c A' w s f q h := let ⟨F, N, h1, h2⟩ := H; ⟨F, N, h1.from e, h2⟩
instance gt_keepL [Circuit.Small w] [e : NeZero w] [Wire' (node K (kn (num w))) r] [Txt' (node K (kn (num w))) k] [Siz (node K (kn (num w))) z] :
    Gt' (lends low) a g (.keep 1) (node K (kn (num w))) (reg w) (r + k + (w + 2) + 1 + g * ((z - 1) / 1088 + max 1 ((w + 1087) / 1088))) :=
  gt_called (j := some 1) (fun _ => rfl) fun t p => by
    have u : t.right = .known (num w) := p.2.2
    exact ⟨.bits w, (lends_out (.inl rfl)).trans (by rw [out_one (by rw [u]; exact Circuit.Small.out (n := w)), u]; rfl), reg_bits e.pos le_rfl, bits_facts le_rfl⟩
theorem lz_shlReg : Lz' L a g (.op .shl) (node (reg p) (kn (num k))) (Ab'.nat (p + k) 0)
    (fun D => 0 + (k.size + 1 + (p + k.size + (p + k)) / 2 ^ 64)) fun D => .two' (D.cut (p + k + 1)) (.low (D.cut (p + k + 1) - k)) .none := ⟨fun t u => by
  have := (reg_facts' u.2.1).2.2
  rw [lay_live' u, show t.right = .known (num k) from u.2.2]
  have : (t.left.width + k.size + (t.left.width + k)) / 2 ^ 64 ≤ (p + k.size + (p + k)) / 2 ^ 64 := Nat.div_le_div_right (by omega)
  exact good_rule' (C := fun _ => 0) (A₁ := fun n => .low (n - k)) (A₂ := fun _ => .none) (w := t.left.width + k)
    (m := k.size + (t.left.width + k.size + (t.left.width + k)) / 2 ^ 64) (f := fun n => (0, .low (n - k), .none)) (by omega) (by omega)
    fun n n' e => ⟨le_rfl, low_le' (Nat.sub_le_sub_right e k), trivial⟩⟩
theorem lz_topReg : Lz' L a g (.op .add) (node (reg p) (kn (num i))) (Ab'.nat (max p i.size + 1) 0)
    (fun D => min (D.cut (max p i.size + 1 + 1)) p + min (D.cut (max p i.size + 1 + 1)) i.size + (1 + (p + i.size + (max p i.size + 1)) / 2 ^ 64))
    (addN' p i.size) := ⟨fun t u => by
  have := (reg_facts' u.2.1).2.2
  rw [lay_live' u, show t.right = .known (num i) from u.2.2]
  have : (t.left.width + i.size + (max t.left.width i.size + 1)) / 2 ^ 64 ≤ (p + i.size + (max p i.size + 1)) / 2 ^ 64 := Nat.div_le_div_right (by omega)
  exact good_rule' (C := fun n => min n p + min n i.size) (A₁ := .low) (A₂ := .low) (w := max t.left.width i.size + 1)
    (m := 0 + (t.left.width + i.size + (max t.left.width i.size + 1)) / 2 ^ 64) (f := fun n => (min n t.left.width + min n i.size, .low n, .low n))
    (by omega) (by omega) fun n n' e => ⟨by dsimp only; omega, low_le' e, low_le' e⟩⟩
theorem nz_shlLive (H : Nz L a g c A w s f q h) (S : Sh' L a g c A (reg w)) (hw : w < 2 ^ 38) (hk : k < 2 ^ 20) :
    Nz L a g (ap .shl c (.num k)) A (w + k) 0 (fun n => f (skip (n - k)) + 24) (fun n => q (skip (n - k))) fun n => h (skip (n - k)) := by
  obtain ⟨F, N, h1, h2⟩ := H
  have sz : k.size ≤ 20 := Nat.size_le.2 hk
  refine ⟨_, _, lz_comp (h' := lz_pair (h := lz_narrow h1 S) (h' := lz_num)) (h := lz_shlReg), fun d n l => ?_⟩
  beta_reduce
  simp only [two_fst', union_none']
  simp (disch := omega) only [no_slack]
  have := cut_lev d (w + k)
  have u := h2 _ (skip (n - k))
    ((lev_lowIf (d.cut (w + k + 1)) (d.cut (w + k + 1) - k) w).trans (by unfold skip; split_ifs <;> omega))
  exact ⟨by have := u.1; omega, u.2⟩
theorem nz_topLive (H : Nz L a g c A w s f q h) (S : Sh' L a g c A (reg w)) (hi : i.size = k) (hw : w < 2 ^ 38) (hk : k < 2 ^ 38) :
    Nz L a g (ap .add c (.num i)) A (max w k + 1) 0 (fun n => f n + min n w + min n k + 4) q h := by
  obtain ⟨F, N, h1, h2⟩ := H
  subst hi
  refine ⟨_, _, lz_comp (h' := lz_pair (h := lz_narrow h1 S) (h' := lz_num)) (h := lz_topReg), fun d n l => ?_⟩
  beta_reduce
  simp only [addN', two_fst', union_none']
  simp (disch := omega) only [no_slack]
  have := cut_lev d (max w i.size + 1)
  generalize d.cut (max w i.size + 1 + 1) = x at *
  have u := h2 _ n ((lev_lowIf x x w).trans (by unfold skip; split_ifs <;> omega))
  exact ⟨by have := u.1; omega, u.2⟩
theorem tot_read (H : Nz L a g c (node X (Ab'.span w' w')) w s f q h) (B : Gt' L a g b A X m) (H' : Gt' L a g c' A (node (tb T (Ab'.span w' w')) Y) m')
    [Live' Y] [Wire' Y r] [Txt' Y k] (hz : Y.siz ≤ 32768) : Tot L a g (.comp c (.pair b (.comp (.op .get) c'))) A w s
      (fun n => f n + m + m' + k + 4) q fun n => r + k + min (h n) (w' + 1) + 1 + 2 * a := by
  obtain ⟨F, N, h1, h2⟩ := H
  refine ⟨_, _, lz_comp (h' := lz_pair (h := .of B) (h' := lz_comp (h' := .of H') (h := lz_get hz))) (h := h1), fun d n l => ?_⟩
  have u := h2 d n l
  have v : (N d).snd.cut (w' + 1) ≤ h n := tot_read.cut_of (snd_le' u.2)
  have r1 : (Ab'.span w' w').rd (N d).snd ≤ (N d).snd.cut (w' + 1) + 1 := by cases (N d).snd; exacts [Nat.zero_le _, le_rfl, le_rfl]
  have := cut_most' (N d).snd (w' + 1)
  have := ((N d).snd.gate_le _).trans (Nat.mul_le_mul_right a
    (show r + k + (Ab'.span w' w').rd (N d).snd + 2 * a ≤ r + k + min (h n) (w' + 1) + 1 + 2 * a by omega))
  have := u.1
  beta_reduce; omega
where cut_of {d : Need} {n w : ℕ} (h : d.Le' (.low n)) : d.cut w ≤ n :=
  (cut_le' h le_rfl).trans (by unfold Need.low; split_ifs <;> simp only [Need.cut] <;> omega)
theorem table_has (hw : 1 ≤ w) : (tb T (Ab'.span w w)).Has (.table T (.bits w)) := ⟨_, rfl, span_bits hw le_rfl le_rfl⟩
theorem sponge_two {n p m j z' : ℕ} (hz : z ≤ m + 1) (hz' : z' ≤ m + 1) (h : n ≤ 1088 * p + 1 ∨ 2 ^ 28 ≤ 1088 * p) (hj : 2 < j) :
    sponge z 10240 n + sponge z' 268425216 (skip (n - 10240)) ≤ (if 2 < j ∧ 9 < p then 2 else 1) * (1 + m / 1088) + 1 * (p - 1) := by
  have main (W W' V : ℕ) (e : W + V = W') (e' : V = 10240) (h : n ≤ 1088 * p + 1 ∨ W' ≤ 1088 * p) :
      sponge z V n + sponge z' W (skip (n - V)) ≤ (if 2 < j ∧ 9 < p then 2 else 1) * (1 + m / 1088) + 1 * (p - 1) := by
    unfold sponge skip; split_ifs <;> omega
  exact main _ _ _ (by norm_num) rfl h
end MoulinMajority.Counted.Forgery.Ans
