import Rime.Witness.Identity
import Rime.Witness.IdentityBlindStatement
open Common.Hop Rime.Identity
noncomputable section
namespace Rime.Witness.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool.Hyb
open scoped ENNReal
variable {L : Scheme}
abbrev Log (L : Scheme) := List (Bytes × Option L.Sig)
def signer (sk : L.SK) (c : Empty ⊕ Bytes) (l : Log L) : PMF (Two (fun _ : Empty => Unit) (fun _ : Bytes => Option L.Sig) c × Log L) :=
  (lawWith Common.Env.closed.answer ((scheme L).oracle sk c l) ()).map Prod.fst
theorem hedged_any (B : (scheme L).Forger (Bytes × L.Sig)) : hedged L B = (avg (unif Key) fun x =>
    val (signer (L.gen x).2) (beats (L.gen x).1) (B (L.gen x).1) []).toReal := by
  unfold hedged Common.SigScheme.euf Common.Env.Pr Common.Env.law
  refine congrArg _ ?_
  refine (congrArg (· True) (PMF.pure_bind _ _)).trans ?_
  rw [prop_true, Tool.Hyb.avg_map]
  change val _ (fun P _ => if P then 1 else 0) _ () = _
  refine (val_bind ..).trans ((val_map ..).trans ((val_sample ..).trans (congrArg _ (funext fun x => ?_))))
  refine (val_bind ..).trans ?_
  have e := val_project (g := Common.Env.closed.answer) (h := (scheme L).oracle (L.gen x).2)
    (h' := signer (L.gen x).2) (fun l _ => l)
    (fun c l t G => (Tool.Hyb.avg_map _ Prod.fst G).symm) (beats (L.gen x).1) (B (L.gen x).1) [] ()
  refine Eq.trans (congrArg (val _ · _ _) (funext₂ fun r t => ?_)) e
  obtain ⟨⟨m, s⟩, l⟩ := r
  show val _ _ (pure (_ ∧ _)) t = _
  refine (val_pure _ _ _ _).trans ?_
  unfold beats
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1
theorem beats_le (vk : L.VK) (a) (l : Log L) : beats vk a l ≤ 1 := by unfold beats; split_ifs <;> simp
theorem avg_hit (s : Option Key) : avg (unif Key) (fun x => if s = some x then 1 else 0) ≤ 1 / 2 ^ 256 := by
  cases s with
  | none => simp [_root_.Rime.Tool.Hyb.avg_const]
  | some k =>
    unfold avg
    rw [tsum_eq_single k fun r h => by simp [Ne.symm h]]
    show (unif Key) k * (if some k = some k then 1 else 0) ≤ _
    rw [if_pos rfl, mul_one, PMF.uniformOfFintype_apply]
    refine le_of_eq ?_
    simp [Fintype.card_fin]
    norm_num
theorem signer_avg (sk : L.SK) (m : Bytes) (l : Log L) (F : Option L.Sig × Log L → ℝ≥0∞) :
    avg (signer sk (.inr m) l) F = (unformat m).elim (F (none, (m, none) :: l)) fun y =>
      avg (unif Key) fun r => F (L.sign sk y.1 y.2 r, (m, L.sign sk y.1 y.2 r) :: l) := by
  unfold signer
  simp only [Common.SigScheme.oracle, scheme]
  cases unformat m with
  | none => exact (Tool.Hyb.avg_map ..).trans (avg_pure _ _)
  | some y =>
    show avg (PMF.map Prod.fst ((unif Key).bind fun b => PMF.pure _)) F = _
    rw [Tool.Hyb.avg_map, avg_bind']
    exact congrArg _ (funext fun r => avg_pure _ _)
theorem blind_le (p : Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Option leaky.Sig) (Bytes × leaky.Sig)) :
    ∀ (q : ℕ) (l : Log leaky), Law.Calls (fun _ => true) p q →
      avg (unif Key) (fun x => val (signer (L := leaky) x) (beats (L := leaky) x) p l) ≤ (q + 1) * (1 / 2 ^ 256) := by
  induction p with
  | ret a =>
    intro q l _
    refine le_trans (avg_mono _ fun x => ?_) ((avg_hit a.2).trans (le_mul_of_one_le_left' le_add_self))
    rw [_root_.Rime.Tool.Hyb.val_ret]
    unfold beats
    split_ifs with h1 h2
    · exact le_rfl
    · obtain ⟨⟨y, -, v⟩, -⟩ := h1
      exact absurd (of_decide_eq_true v) h2
    · exact zero_le
    · exact le_rfl
  | draw μ k ih =>
    intro q l c
    simp only [_root_.Rime.Tool.Hyb.val_draw]
    rw [avg_comm, ← _root_.Rime.Tool.Hyb.avg_const μ (_ * _)]
    exact avg_le_avg fun b hb => ih b q l (c b hb)
  | ask c k ih =>
    intro q l n
    obtain ⟨q, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by have := n.1; simp at this; omega⟩
    rcases c with e | m
    · exact e.elim
    have step (x : Key) : val (signer (L := leaky) x) (beats (L := leaky) x) (.ask (.inr m) k) l ≤
        val (signer (L := leaky) x) (beats (L := leaky) x) (k ((unformat m).map fun _ => none)) ((m, (unformat m).map fun _ => none) :: l) +
          1 / 2 ^ 256 := by
      rw [_root_.Rime.Tool.Hyb.val_ask]
      refine (signer_avg (L := leaky) x m l _).le.trans ?_
      cases unformat m with
      | none => exact le_self_add
      | some y =>
        rw [← avg_zero]
        refine le_trans ?_ ((avg_add _ _ _).trans (congrArg (· + _) (_root_.Rime.Tool.Hyb.avg_const (unif Key) _))).le
        refine avg_mono _ fun r => ?_
        by_cases h : r = 0
        · rw [if_pos h]; exact (val_le_one _ _ (beats_le (L := leaky) x) _ _).trans le_add_self
        · rw [if_neg h, add_zero]
          simp only [leaky, h, if_false, Option.map_some]
          exact le_rfl
    refine (avg_mono _ step).trans ?_
    rw [avg_add, _root_.Rime.Tool.Hyb.avg_const, Nat.cast_succ, add_mul (_ + 1), one_mul]
    exact add_le_add (ih _ q _ (n.2 _)) le_rfl
theorem blind : Blind := by
  refine ⟨⟨fun _ _ => rfl, fun vk => (control.2.1 vk).2.2, control.2.2.1⟩, fun B q b c => ?_⟩
  rw [hedged_any]
  have e : (avg (unif Key) fun x => val (signer (leaky.gen x).2) (beats (leaky.gen x).1) (B (leaky.gen x).1) []) ≤
      (q + 1) * (1 / 2 ^ 256) := by
    refine le_trans (le_of_eq (congrArg _ (funext fun x => ?_))) (blind_le (B (0 : Key)) q [] (c _))
    rw [b (leaky.gen x).1 (0 : Key)]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp)) e).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp)]
  simp [div_eq_mul_inv]
theorem read : Read := by
  refine ⟨⟨fun _ => trivial, ?_⟩, fun _ => trivial, ?_⟩
  · rw [hedged_any]
    have e (x : Key) : val (signer (leaky.gen x).2) (beats (leaky.gen x).1) (reader (leaky.gen x).1) [] = 1 := by
      refine (val_pure _ _ _ _).trans ?_
      unfold beats
      simp [unformat_format _ (show ([] : Bytes).length < 256 by decide)]
    simp only [e, _root_.Rime.Tool.Hyb.avg_const, ENNReal.toReal_one]
  · rw [euf_val]
    have e (x : Key) : val (fun c l => .pure (Identity.given (leaky.gen x).2 c l)) (won (leaky.gen x).1)
        (pure (some (([], [1]), some (leaky.gen x).1))) [] = 1 := by
      refine (val_pure _ _ _ _).trans ?_
      simp [won, indB]
    exact (congrArg _ ((congrArg _ (funext e)).trans (_root_.Rime.Tool.Hyb.avg_const _ _))).trans ENNReal.toReal_one
theorem won_le (vk : L.VK) (h) (no : ¬ ∃ y : Signed × L.Sig, y.1.1.length < 256 ∧ L.verify vk y.1.1 y.1.2 y.2)
    (p : Prog (Signed × Key) (fun _ => Option L.Sig) (Option (Signed × L.Sig))) :
    ∀ l, Leaves (∀ y ∈ ·, y.1.1.length < 256) p → val h (won vk) p l ≤ 0 := by
  induction p with
  | ret a =>
    intro l s
    rw [_root_.Rime.Tool.Hyb.val_ret]
    have w : ¬ ∃ y ∈ a, L.verify vk y.1.1 y.1.2 y.2 ∧ y.1 ∉ l := fun ⟨y, m, v, _⟩ => no ⟨y, s y m, v⟩
    simp only [won, decide_eq_false w, indB]; exact le_rfl
  | draw μ k ih =>
    intro l s
    rw [_root_.Rime.Tool.Hyb.val_draw]
    exact (avg_mono _ fun b => ih b l (s b)).trans (_root_.Rime.Tool.Hyb.avg_const _ _).le
  | ask c k ih =>
    intro l s
    rw [_root_.Rime.Tool.Hyb.val_ask]
    refine le_trans (avg_mono _ fun r => ?_) (_root_.Rime.Tool.Hyb.avg_const _ _).le
    exact ih r.1 r.2 (s _)
theorem free : Free := fun L A d s => by
  let P (vk : L.VK) (y : Signed × L.Sig) : Prop := y.1.1.length < 256 ∧ L.verify vk y.1.1 y.1.2 y.2
  refine ⟨fun vk => pure (if h : ∃ y, P vk y then (format h.choose.1.1 h.choose.1.2, h.choose.2) else ([], d)),
    fun _ => trivial, ?_⟩
  rw [euf_val, hedged_any]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (avg_le_one _ fun x => val_le_one _ _ (beats_le _) _ _)) (avg_mono _ fun x => ?_)
  by_cases h : ∃ y, P (L.gen x).1 y
  · refine (val_le_one _ _ (fun _ _ => ind_le _) _ _).trans (le_of_eq ?_)
    refine Eq.symm ((val_pure _ _ _ _).trans ?_)
    rw [dif_pos h]
    exact if_pos ⟨⟨_, unformat_format _ h.choose_spec.1, h.choose_spec.2⟩, List.not_mem_nil⟩
  · exact (won_le _ _ h _ _ (s _)).trans zero_le
theorem blindOnly : BlindOnly := ⟨blind, read, free⟩
end Rime.Witness.Identity
