import Gyre.Async.Proof.Keys.Run
import Gyre.Async.Proof.Signing.Guess
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I} {a : Foe L} {n : ℕ}
variable {H : Bytes → Common.Out}
variable {σ σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L} {m : Rec L} {g : ISt}

theorem linked_keys (hL : Linked E ω ω' σf msf Δ) : KeysAlike ω.τ ω'.τ :=
  ⟨fun s b i l => hL.rest (.key s b i l) fun _ _ _ _ _ _ e => (by cases e),
    fun s b i l => hL.rest (.offset s b i l) fun _ _ _ _ _ _ e => (by cases e)⟩
theorem hid_env (hk : KeysAlike ω.τ ω'.τ) (h2 : ω'.ς = ω.ς) : Hid E ω' = Hid E ω := by
  funext x
  rcases x with x | _ | ⟨y, v⟩
  · cases x with
    | hash y => cases y <;> first | rfl | simp only [Hid, hid_congr hk]
    | guess s b i l h' x => simp only [Hid, right_congr E.p.toSetup hk]
    | fips => rfl
    | act => rfl
  · rfl
  · simp only [Hid, h2]

theorem hit_guess (hS : Enough E I a) (hL : Linked E ω ω' σf msf Δ) (hR : Rel E ω ω' Δ a n)
    (h : ∃ x ∈ (realAt E ω a n).head, Hid E ω x) : Guess E ω' a n := by
  obtain ⟨x, hx, hh⟩ := h
  have hhead : (simAt E ω' a n).head = (realAt E ω a n).head := by
    unfold Cfg.head
    rw [hR.prog]
  exact ⟨x, hhead ▸ hx, (hS.2 ω n).2.2.2 x hx, by rw [hid_env (linked_keys hL) hL.kept.2]; exact hh⟩

def turnς (e : Fin (2 ^ 256)) (ω : Ω I) : I.R → Fin (2 ^ 256) := fun y =>
  if E.p.pair y.1.1 y.1.2.2.1 y.1.2.2.2 then ω.1.2.2.2.2.1 y + e else ω.1.2.2.2.2.1 y
def turn (d : L) (e : Fin (2 ^ 256)) (ω : Ω I) : Ω I :=
  ((fun y => ω.1.1 y + bump d y.1, ω.1.2.1, ω.1.2.2.1, ω.1.2.2.2.1, turnς (E := E) e ω, ω.1.2.2.2.2.2), ω.2)
theorem turn_neg (d : L) (e : Fin (2 ^ 256)) (ω : Ω I) : turn (E := E) (-d) (-e) (turn (E := E) d e ω) = ω := by
  obtain ⟨⟨τ, τ', h, u, r, p⟩, t⟩ := ω
  simp only [turn, Prod.mk.injEq, and_true, true_and]
  refine ⟨funext fun y => ?_, funext fun y => ?_⟩
  · obtain ⟨x, hx⟩ := y
    cases x <;> simp [bump, add_assoc, Pi.single_neg]
  · simp only [turnς]
    split_ifs <;> simp
def turnEquiv (d : L) (e : Fin (2 ^ 256)) : Ω I ≃ Ω I :=
  ⟨turn (E := E) d e, turn (E := E) (-d) (-e), turn_neg d e, fun ω => by simpa using turn_neg (E := E) (-d) (-e) ω⟩
theorem turn_raw (d : L) (e : Fin (2 ^ 256)) (ω : Ω I) (x : Place (V L)) :
    (turn (E := E) d e ω).raw x = ω.raw x + if x ∈ I.S then bump d x else 0 := by
  unfold Ω.raw table turn
  split_ifs <;> simp
theorem strip_turn (d : L) (e : Fin (2 ^ 256)) (ω : Ω I) : strip (turn (E := E) d e ω).τ = strip ω.τ := by
  funext x
  cases x <;> first | rfl | exact inField_congr sidOf (by rw [turn_raw]; simp [bump])
theorem open_turn (d : L) (e : Fin (2 ^ 256)) (ω : Ω I) : E.p.open (turn (E := E) d e ω).ς = E.p.open ω.ς := by
  funext x
  unfold Setup.open Ω.ς bytes table turn turnς
  split_ifs with h1 h2 <;> simp_all
theorem answer_strip (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ) (π : PadName L → V L) :
    E.p.answer E.u H (strip τ) τ' υ ς π = E.p.answer E.u H τ τ' υ ς π := by
  funext x m
  rcases x with (x | _ | _ | _) | _ | _
  · cases x <;> rfl
  all_goals rfl
theorem answer_open (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) {ς ς₁ : SaltName (V L) → ℕ} (π : PadName L → V L)
    (h : E.p.open ς₁ = E.p.open ς) : E.p.answer E.u H τ τ' υ ς₁ π = E.p.answer E.u H τ τ' υ ς π := by
  funext x m
  rcases x with (x | _ | _ | a) | _ | _
  · rfl
  · rfl
  · rfl
  · simp only [Setup.answer, Setup.ahead, h]
  · rfl
  · rfl
theorem simH_turn (d : L) (e : Fin (2 ^ 256)) (ω : Ω I) : simH E (turn (E := E) d e ω) = simH E ω := by
  have e1 : E.p.answer E.u (turn (E := E) d e ω).H (turn (E := E) d e ω).τ (turn (E := E) d e ω).τ' (turn (E := E) d e ω).υ (turn (E := E) d e ω).ς
      (turn (E := E) d e ω).π = E.p.answer E.u ω.H ω.τ ω.τ' ω.υ ω.ς ω.π := by
    rw [answer_open _ _ _ _ (open_turn d e ω), ← answer_strip (turn (E := E) d e ω).τ, strip_turn, answer_strip]
    rfl
  funext x g
  unfold simH
  rw [e1]
  rfl
theorem simAt_turn (d : L) (e : Fin (2 ^ 256)) (ω : Ω I) (j : ℕ) : simAt E (turn (E := E) d e ω) a j = simAt E ω a j := by
  unfold simAt
  rw [simH_turn]
theorem turn_keys (d : L) (e : Fin (2 ^ 256)) (ω : Ω I) (s : Sd L) (b i : ℕ) :
    keys (turn (E := E) d e ω).τ s b i = keys ω.τ s b i :=
  keys_congr (fun s b i l => inField_congr sidOf (by rw [turn_raw]; simp [bump])) s b i
theorem turn_offset (d : L) (e : Fin (2 ^ 256)) (ω : Ω I) {s : Sd L} {b i l : ℕ} (hS : Place.offset s b i l ∈ I.S) :
    (turn (E := E) d e ω).τ (.offset s b i l) 0 = ω.τ (.offset s b i l) 0 + (onto L (degree s.committee) d : L) := by
  have h : (turn (E := E) d e ω).raw (.offset s b i l) 0 = ω.raw (.offset s b i l) 0 + d := by
    rw [turn_raw, if_pos hS]
    simp [bump]
  exact (congrArg (fun y => (onto L (degree s.committee) y : L)) h).trans (congrArg Subtype.val (map_add _ _ _))
def sOf : Call₂ (V L) → Sd L
  | .old (.hash (.stream s ..)) | .old (.guess s ..) => s
  | _ => ⟨⟨0, .sign, .empty, 0, 0, []⟩, []⟩

theorem ς_turn (e : Fin (2 ^ 256)) (d : L) (ω : Ω I) {x : SaltName (V L)} (hx : x ∈ I.R) (hp : E.p.pair x.1 x.2.2.1 x.2.2.2) :
    (turn (E := E) d e ω).ς x = (ω.1.2.2.2.2.1 ⟨x, hx⟩ + e).val := by
  simp [Ω.ς, bytes, table, hx, turn, turnς, hp]
theorem hid_turn_unique {x : Call₂ (V L)} (hx : Aimed I x) {d d' : L} {e e' : Fin (2 ^ 256)}
    (h : Hid E (turn (E := E) d e ω) x) (h' : Hid E (turn (E := E) d' e' ω) x) :
    (∃ x', x = .old x') ∧ (onto L (degree (sOf x).committee) d : L) = onto L (degree (sOf x).committee) d' ∨
      (∃ y v, x = .salt y v) ∧ e = e' := by
  rcases x with x | _ | ⟨y, v⟩
  · refine Or.inl ⟨⟨x, rfl⟩, ?_⟩
    cases x with
    | hash y =>
      cases y with
      | stream s b i l κ u =>
        have hS : Place.offset s b i l ∈ I.S := hx _ rfl
        have e0 := h.2.symm.trans h'.2
        simp only [hid, turn_keys, turn_offset d e ω hS, turn_offset d' e' ω hS] at e0
        exact add_left_cancel (diag_inj (add_left_cancel e0))
      | _ => exact (h : False).elim
    | guess s b i l h0 x =>
      have hS : Place.offset s b i l ∈ I.S := hx _ rfl
      obtain ⟨hn, hf, -, hh, e1⟩ := h
      obtain ⟨-, -, -, -, e2⟩ := h'
      have e0 := e1.symm.trans e2
      simp only [turn_keys, turn_offset d e ω hS, turn_offset d' e' ω hS] at e0
      have e3 := smul_right_injective (V L) (lag_ne_zero E.p.toSetup hn hf hh) (add_left_cancel e0)
      exact add_left_cancel (diag_inj e3)
    | _ => exact (h : False).elim
  · exact (h : False).elim
  · refine Or.inr ⟨⟨y, v, rfl⟩, ?_⟩
    obtain ⟨hp, h1⟩ := h
    obtain ⟨-, h2⟩ := h'
    have hR : y ∈ I.R := hx
    rw [ς_turn e d ω hR hp] at h1
    rw [ς_turn e' d' ω hR hp] at h2
    exact add_left_cancel (Fin.ext (h1.symm.trans h2))

variable [Fintype L]
theorem fibre_le (E : Env L) (r : Committee ℕ) (d0 : L) :
    (Finset.univ.filter fun z : L × Fin (2 ^ 256) => onto L (degree r) z.1 = onto L (degree r) d0).card ≤
      Fintype.card L := by
  have hc := card_preimage (onto L (degree r)).toAddMonoidHom onto_surjective (· = onto L (degree r) d0)
  have hf : Fintype.card (field L (degree r)) = q ^ degree r := card_field E.p (E.dims r)
  have h1 : (Finset.univ.filter fun d : L => onto L (degree r) d = onto L (degree r) d0).card * q ^ degree r =
      Fintype.card L := by
    rw [← hf]
    have h0 : ∀ [DecidablePred (· = onto L (degree r) d0)],
        (Finset.univ.filter (· = onto L (degree r) d0)).card = 1 :=
      Finset.card_eq_one.2 ⟨onto L (degree r) d0, by ext; simp⟩
    rw [@h0 (_), one_mul] at hc
    convert hc using 3
    ext d
    exact Finset.mem_filter.trans (@Finset.mem_filter _
      (fun a => (onto L (degree r)).toAddMonoidHom a = onto L (degree r) d0) (_) _ _).symm
  have hprod : (Finset.univ.filter fun z : L × Fin (2 ^ 256) => onto L (degree r) z.1 = onto L (degree r) d0) =
      (Finset.univ.filter fun d : L => onto L (degree r) d = onto L (degree r) d0) ×ˢ Finset.univ := by
    ext ⟨u, w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have h2 : 2 ^ 256 ≤ q ^ degree r :=
    le_trans (by decide : 2 ^ 256 ≤ q ^ 12) (Nat.pow_le_pow_right (by decide) (degree_le r).1)
  nlinarith
theorem turns_le (ω : Ω I) (j : ℕ) :
    ∑ z : L × Fin (2 ^ 256), ind (Guess E (turn (E := E) z.1 z.2 ω) a j) ≤
      if ∃ x ∈ (simAt E ω a j).head, (!(x matches .old (.act _))) = true then (Fintype.card L : ENNReal) else 0 := by
  unfold ind
  rw [Finset.sum_boole]
  split_ifs with hc
  · by_cases hg : ∃ z : L × Fin (2 ^ 256), Guess E (turn (E := E) z.1 z.2 ω) a j
    · obtain ⟨z0, x, hx, hA, hh⟩ := hg
      rw [simAt_turn] at hx
      rcases x with x | _ | ⟨y, v⟩
      · refine le_trans (b := ((Finset.univ.filter fun z : L × Fin (2 ^ 256) =>
            onto L (degree (sOf (.old x)).committee) z.1 = onto L (degree (sOf (.old x)).committee) z0.1).card : ENNReal)) ?_ ?_
        · exact_mod_cast Finset.card_le_card fun z hz => by
            obtain ⟨x', hx', hA', hh'⟩ := (Finset.mem_filter.1 hz).2
            rw [simAt_turn] at hx'
            obtain rfl : Call₂.old x = x' := Option.mem_unique hx hx'
            rcases hid_turn_unique hA' hh' hh with ⟨-, e⟩ | ⟨⟨_, _, e0⟩, -⟩
            · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext e⟩
            · cases e0
        · exact_mod_cast fibre_le E _ _
      · exact (hh : False).elim
      · refine le_trans (b := ((Finset.univ.filter fun z : L × Fin (2 ^ 256) => z.2 = z0.2).card : ENNReal)) ?_ ?_
        · exact_mod_cast Finset.card_le_card fun z hz => by
            obtain ⟨x', hx', hA', hh'⟩ := (Finset.mem_filter.1 hz).2
            rw [simAt_turn] at hx'
            obtain rfl : Call₂.salt y v = x' := Option.mem_unique hx hx'
            rcases hid_turn_unique hA' hh' hh with ⟨⟨_, e0⟩, -⟩ | ⟨-, e⟩
            · cases e0
            · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩
        · have : (Finset.univ.filter fun z : L × Fin (2 ^ 256) => z.2 = z0.2).card = Fintype.card L := by
            rw [show (Finset.univ.filter fun z : L × Fin (2 ^ 256) => z.2 = z0.2) = Finset.univ ×ˢ {z0.2} by
              ext ⟨u, w⟩; simp [eq_comm]]
            simp
          rw [this]
    · push Not at hg
      simp [Finset.filter_false_of_mem fun z _ => hg z]
  · refine le_of_eq ?_
    norm_cast
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun z _ hg => hc ?_)
    obtain ⟨x, hx, -, hh⟩ := hg
    rw [simAt_turn] at hx
    exact ⟨x, hx, by rcases x with (x | _ | _ | _) | _ | _ <;> first | rfl | exact (hh : False).elim⟩
theorem mean_turn (d : L) (e : Fin (2 ^ 256)) (G : Ω I → ENNReal) :
    mean (unif (Ω I)) (fun ω => G (turn (E := E) d e ω)) = mean (unif (Ω I)) G :=
  mean_unif_equiv (turnEquiv (E := E) d e) G
theorem guess_sum (_hE : E.Fit) (_hp : Plain a) {q : ℕ} (hq : a.Calls (fun x => !(x matches .old (.act _))) q) (n : ℕ) :
    ∑ j ∈ Finset.range n, mass I (fun ω => Guess E ω a j) ≤ q / 2 ^ 256 := by
  have hL0 : (Fintype.card L : ENNReal) ≠ 0 := by simp
  have hT : (Fintype.card (L × Fin (2 ^ 256)) : ENNReal) = Fintype.card L * 2 ^ 256 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have key : (∑ j ∈ Finset.range n, mass I (fun ω => Guess E ω a j)) * (Fintype.card L * 2 ^ 256) ≤ q * Fintype.card L := by
    rw [Finset.sum_mul]
    calc ∑ j ∈ Finset.range n, mass I (fun ω => Guess E ω a j) * (Fintype.card L * 2 ^ 256)
        = ∑ j ∈ Finset.range n, mean (unif (Ω I)) fun ω =>
            ∑ z : L × Fin (2 ^ 256), ind (Guess E (turn (E := E) z.1 z.2 ω) a j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mean_sum]
          simp only [mean_turn (E := E) (G := fun ω => ind (Guess E ω a j))]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hT, mul_comm]
          rfl
      _ = mean (unif (Ω I)) fun ω => ∑ j ∈ Finset.range n,
            ∑ z : L × Fin (2 ^ 256), ind (Guess E (turn (E := E) z.1 z.2 ω) a j) := (mean_sum _ _ _).symm
      _ ≤ mean (unif (Ω I)) fun ω => ∑ j ∈ Finset.range n,
            (if ∃ x ∈ (simAt E ω a j).head, (!(x matches .old (.act _))) = true then (1 : ENNReal) else 0) *
              Fintype.card L :=
          mean_mono _ fun ω _ => Finset.sum_le_sum fun j _ => (turns_le ω j).trans (by split_ifs <;> simp)
      _ ≤ q * Fintype.card L := mean_le _ fun ω _ => by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (count_calls (simH E ω) _ n a _ q hq) zero_le
  have h2 : (2 : ENNReal) ^ 256 ≠ 0 := by positivity
  rw [ENNReal.le_div_iff_mul_le (Or.inl h2) (Or.inl (by simp))]
  have := key
  rw [← mul_assoc, mul_comm _ (Fintype.card L : ENNReal), mul_assoc, mul_comm (q : ENNReal)] at this
  exact (ENNReal.mul_le_mul_iff_right hL0 (by simp)).1 this
end Gyre.Async.Coupling
