import ExactSeeds.Robust.Statement.Progress
import RobustTools.Proof.WordsSpan
import Common.Regularity.Proof.CellsBall
/-! # The views of a run among all holders in which all send one fixed message -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Many
open Classical Finset Function Common Engine
open Shares (Rg Place)
open scoped Polynomial

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}
variable (G) in
/-- The message of each round: one residue at bare places modulo `q`, and zero elsewhere. -/
def plain : G.Packet
  | .long, .bare _ => (300000 : Fq)
  | _, _ => 0
/-- The replies up to Release. -/
def replies (w : ℕ → Tops) (s s' : ℕ → PerSlot Fp) : List Reply :=
  [.tops w, .shifts s, .marks 0, .shifts s', .marks 0, .pass, .low fun _ => 300000, .tick, .pass]
/-- The steps of Table 2, with no Band. -/
def stepAt : ℕ → Step
  | 0 => .top | 1 => .shift false | 2 => .mark false | 3 => .shift true | 4 => .mark true | 5 => .reveal .early 0 0 | 6 => .low 0 0
  | 7 => .commit .second 0 0 | 8 => .reveal .second 0 0 | _ => .release 0
/-- The request names all holders, one attempt and one gate in one slot. -/
def Whole (r : Request Γ) : Prop := r.O = univ ∧ r.attempts.length = 1 ∧ r.gates.length = 1 ∧ r.gateSlot 0 = r.slot 0
/-- The view is one of such a run, and `c t₀` has its usual size. -/
structure Stage (t : Vec 6 Fq) (r : Request Γ) (u : G.Sight) : Prop where
  task : ∃ l, u.task = .run r l
  round : u.round ≤ 9
  view : ∃ w s s', u.view = (replies w s s').take u.round
  mild : ∀ a k, |u.hints t a k| ≤ 200704
theorem clear (V : Γ.Valid) (w : Tops) (e : Vec 6 ℤ) (h : ∀ k, |e k| ≤ 200704) :
    ¬ Shut Γ.setting.B w e (lift fun _ => 300000) ∧ Decided Γ.setting.B w e (lift fun _ => 300000) := by
  have B : (Γ.setting.B : ℤ) ≤ 86955 ∧ 0 ≤ (Γ.setting.B : ℤ) := by
    have := V.holders; have := V.small
    show (((Γ.f + 1) * 1023 : ℕ) : ℤ) ≤ _ ∧ _
    omega
  have g : ExactSeeds.G = 523776 := rfl
  have l (k) : lift (fun _ => 300000) k = 300000 := by
    show ((300000 : Fq).val : ℤ) = _
    rw [show (300000 : Fq) = ((300000 : ℕ) : Fq) from rfl, ZMod.val_natCast_of_lt (by norm_num [q])]
    rfl
  have a (k) : ¬ Hints (w k) (e k) (lowEnd Γ.setting.B (lift (fun _ => 300000) k)) := by
    have := abs_le.1 (h k)
    rw [l, Hints, lowEnd]
    split_ifs <;> omega
  have b (k) : ¬ Hints (w k) (e k) (highEnd (lift (fun _ => 300000) k)) := by
    have := abs_le.1 (h k)
    rw [l, Hints, highEnd]
    split_ifs <;> omega
  have s : sure Γ.setting.B w e (lift fun _ => 300000) = ∅ := filter_eq_empty_iff.2 fun k _ c => a k c.1
  have d : doubt Γ.setting.B w e (lift fun _ => 300000) = ∅ := filter_eq_empty_iff.2 fun k _ c => c.elim (a k ·.1) (b k ·.1)
  refine ⟨?_, by simp [Decided, s, d]⟩
  rintro (⟨k, n⟩ | n)
  · rw [l] at n
    omega
  · simp [s] at n
variable {t : Vec 6 Fq} {r : Request Γ} {u : G.Sight}
theorem Stage.step (V : Γ.Valid) (W : Whole r) (S : Stage t r u) : u.step t = stepAt u.round := by
  obtain ⟨⟨l, e⟩, k, ⟨w, s, s', v⟩, m⟩ := S
  have sh : r.short = true := by simp [Request.short, Request.full, W.1, W.2.1, V.holders]
  have c := clear V (w 0) (u.hints t 0) (m 0)
  have e' : u.step t = r.step (u.hints t) u.view := by unfold Sight.step; rw [e]
  rw [e', v]
  generalize u.round = n at k
  interval_cases n <;> simp [replies, stepAt, Request.step, Request.tail, Request.unmarked, W.2.1, W.2.2.1, W.2.2.2, sh, c.1, c.2]
theorem Stage.online (W : Whole r) (S : Stage t r u) : u.O = univ := by
  obtain ⟨l, e⟩ := S.task
  unfold Sight.O
  rw [e]
  exact W.1
/-- The reply of the coordinator on these messages. -/
def reply (pk : Online.Key) (P : Finset G.H) (u : G.Sight) : G.Msg := if u.round = 5 ∨ u.round = 8 then 0 else gather pk P u fun _ => plain G
theorem Stage.said {pk : Online.Key} (V : Γ.Valid) (W : Whole r) (most : 0 < G.most) {P : Finset G.H} (hP : P.Nonempty) (S : Stage pk.2 r u)
    (k : u.round < 9) : ∃ w s s', u.view ++ [u.said pk.2 (reply pk P u)] = (replies w s s').take (u.round + 1) := by
  have st := S.step V W
  obtain ⟨w, s, s', v⟩ := S.view
  have marks (a x) : (gather pk P u fun _ => plain G).on a (.plain .two (.mark x)) = 0 := by
    unfold Msg.on
    split_ifs
    · simp [gather, Sight.keep, Packs, Sums, plain]
    · rfl
  have low (h : u.step pk.2 = .low 0 0) (k) : (gather pk P u fun _ => plain G).on 0 (.plain .long (.low k)) = 300000 := by
    unfold Msg.on
    rw [dif_pos most]
    have : u.Holds pk.2 0 (.plain .long (.low k)) := ⟨0, h⟩
    simp only [gather, Sight.keep, this, if_true, Packs, Sums, if_false]
    exact (RobustTools.Proof.Word.decode_poly (G.slots .long) (g := Polynomial.C (300000 : Fq))
      (Polynomial.degree_C_le.trans_lt (by exact_mod_cast hP.card_pos)) (fun _ _ => Polynomial.eval_C.symm) _).trans Polynomial.eval_C
  unfold Sight.said reply
  rw [v, st]
  rw [st] at low
  generalize u.round = n at k low
  interval_cases n
  · exact ⟨_, s, s', rfl⟩
  · exact ⟨w, _, s', rfl⟩
  · refine ⟨w, s, s', ?_⟩
    simp [replies, stepAt, marks]
    exact funext₃ fun _ _ _ => dite_eq_ite.trans (ite_self _)
  · exact ⟨w, s, _, rfl⟩
  · refine ⟨w, s, s', ?_⟩
    simp [replies, stepAt, marks]
    exact funext₃ fun _ _ _ => dite_eq_ite.trans (ite_self _)
  · exact ⟨w, s, s', rfl⟩
  · refine ⟨w, s, s', ?_⟩
    simp [replies, stepAt, low rfl]
  · exact ⟨w, s, s', rfl⟩
  · exact ⟨w, s, s', rfl⟩
theorem Stage.next {pk : Online.Key} (V : Γ.Valid) (W : Whole r) (most : 0 < G.most) {P : Finset G.H} (hP : P.Nonempty) (S : Stage pk.2 r u)
    (k : u.round < 9) {ch : ℕ → Bytes × Chal} (hc : ∀ a k, |scale (ch a).2 (low pk.2) k| ≤ 200704) (y : G.Dg × G.Coins) :
    Stage pk.2 r (u.next pk.2 (reply pk P u) ch y) := by
  obtain ⟨l, e⟩ := S.task
  have full : u.full = true := by simp [Sight.full, S.online W, V.holders]
  have ends : u.Ends pk.2 := by
    unfold Sight.Ends
    rw [S.step V W]
    generalize u.round = n at k
    interval_cases n <;> simp [stepAt, full]
  have au : u.au = false := by
    unfold Sight.au Sight.mode
    rw [e]
    simp [W.2.1]
  let v := u.took pk.2 (reply pk P u) ch
  let v' : G.Sight := { v with
    round := u.round + 1
    seen := fun a => { v.seen a with z := fun c n => if u.level pk.2 c = some (a, n) then (y.2 c).2 else (v.seen a).z c n } }
  have S' : Stage pk.2 r v' := ⟨⟨l, e⟩, k, by simpa only [v', v, Sight.took, if_pos ends] using S.said V W most hP k, fun a k => by
    simpa only [v', v, Sight.took, Sight.hints, au, Bool.false_eq_true, if_false] using hc a k⟩
  have sk : v'.skips pk.2 = [] := by
    refine if_neg fun ⟨⟨a, g, h⟩, _⟩ => ?_
    rw [S'.step V W] at h
    unfold stepAt at h
    split at h <;> cases h
  exact ⟨⟨l, e⟩, k, by obtain ⟨w, s, s', h⟩ := S'.view; exact ⟨w, s, s', (congrArg (v'.view ++ ·) sk).trans ((List.append_nil _).trans h)⟩, S'.mild⟩
end ExactSeeds.Robust.Witness.Many
