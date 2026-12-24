import MoulinMajority.Sealed.OnBytes.Witness.RunPlan
import MoulinMajority.Proof.LinkCoreAll
/-! # The run on bytes: the shape of the phase -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.ByteMove.Run (Tri Sit handOf listOf)
open MoulinMajority.ByteMove.Run.Sign (wf Wv)
open MoulinMajority.Witness
open MoulinMajority.Witness.More (fineTable)
open Shared.Games Moulin.Proof
variable {β : Type}

/-- The kind of message n + 1 of a phase on one attempt. -/
def Kinded (n : ℕ) (m : Outgoing Tri OutputShares) : Prop := m.spread = decide (n = 1) ∧ (n < 5 → m.echo = univ) ∧ (n = 0 → m.lists = false) ∧
  (2 ≤ n → n < 5 → m.lists = true) ∧ (n = 4 → ∃ y, m.step = .accept y ∧ (List.range 32).countP (y · ≠ none) = 1) ∧
  ∀ o i, (n = 0 → (m.body o).entry i = 0) ∧ (n = 1 → Linking.Core.Van (0, 768) ((m.body o).entry i)) ∧ (2 ≤ n → n < 5 → ∀ i', (m.body o).entry i = (m.body o).entry i')
def Wavy : ℕ → PostCommit Tri β → Prop
  | n, .send m k => Kinded n m ∧ ∀ r l, Wavy (n + 1) (k r l)
  | n, .ask _ k => ∀ y, Wavy n (k y)
  | _, _ => True
theorem Wavy.served (g) {n} {p : PostCommit Tri β} (h : Wavy n p) : Wavy n (servedW g p).2 := by
  induction p with
  | ask x k ih => exact ih _ (h _)
  | _ => exact h
theorem wavy_fitted {γ : Type} {n s f l} {k : (ℕ → Vals) → PostCommit Tri γ} (h : ∀ c, Wavy n (k c)) :
    Wavy n (PartySteps.bind (fitted s f l) k) := by
  unfold fitted; cases fit Tri.point s f l
  exacts [trivial, h _]
theorem wavy_require {γ : Type} {n} {P : Prop} {k : Unit → PostCommit Tri γ} (h : P → Wavy n (k ())) : Wavy n (PartySteps.bind (require P) k) := by
  unfold require; split
  exacts [h ‹_›, trivial]
theorem bind_bind {α γ : Type} (p : PostCommit Tri α) (f : α → PostCommit Tri β) (g : β → PostCommit Tri γ) :
    PartySteps.bind (PartySteps.bind p f) g = PartySteps.bind p fun a => PartySteps.bind (f a) g := by
  induction p with
  | send m k ih => exact congrArg _ (funext₂ ih)
  | ask x k ih => exact congrArg _ (funext ih)
  | _ => rfl
theorem wavy_signing (key : KeyInfo) (j : Sit) (p : ReadyBatch) (msg : Bytes) :
    Wavy 0 ((fun _ => none) <$> signing (tb key) j p [0] msg : PostCommit Tri (Option ReadyBatch)) := by
  have mem : decide (j ∈ (tb key).parties) = true := decide_eq_true (mem_univ j)
  simp only [signing, openBatched, openChecked, listing, exchange, ask, PartySteps.bind_eq, Functor.map, bind_bind, PartySteps.bind]
  refine fun mu => ⟨⟨rfl, fun _ => rfl, fun _ => rfl, by omega, by omega, fun _ _ => ⟨fun _ => rfl, by omega, by omega⟩⟩, fun _ _ => ⟨⟨rfl, fun _ => rfl, by omega, by omega, by omega,
    fun _ i => ⟨by omega, fun _ => by
      dsimp only; rw [if_pos (show i ∈ (tb key).parties from mem_univ i)]
      exact (Linking.Core.van_symbols _ _ _ _).mono (by simp [Check.ceilDiv, tb_f]) (by simp [Check.ceilDiv, tb_f]), by omega⟩⟩, fun _ l => ?_⟩⟩
  refine wavy_fitted fun _ => ⟨⟨rfl, fun _ => rfl, by omega, fun _ _ => mem, by omega, fun _ _ => ⟨by omega, by omega, fun _ _ _ => rfl⟩⟩, fun _ l => wavy_fitted fun _ pick => wavy_require fun live => ?_⟩
  refine ⟨⟨rfl, fun _ => rfl, by omega, fun _ _ => mem, by omega, fun _ _ => ⟨by omega, by omega, fun _ _ _ => rfl⟩⟩, fun _ l => wavy_fitted fun v => ⟨⟨rfl, fun _ => rfl, by omega, fun _ _ => mem, fun _ => ⟨_, rfl, ?_⟩, fun _ _ => ⟨by omega, by omega, fun _ _ _ => rfl⟩⟩,
    fun _ l => wavy_fitted fun _ => wavy_require fun _ => ⟨⟨rfl, by omega, by omega, by omega, by omega, fun _ _ => ⟨by omega, by omega, by omega⟩⟩, fun _ _ => trivial⟩⟩⟩
  generalize hl : List.filter _ [0] = L at live ⊢
  obtain rfl : L = [0] := by
    rw [List.filter_cons] at hl
    split at hl
    · exact hl.symm
    · exact (live hl.symm).elim
  rw [show (32 : ℕ) = 31 + 1 from rfl, List.range_succ_eq_map, List.countP_cons_of_pos (by simp), List.countP_eq_zero.2]
  intro τ m; obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; simp
variable {key : KeyInfo} {own : Sit → OutputShares} {p : Sit → ReadyBatch} {msg : Bytes}
theorem wavy_at (V : Wv fineTable (tb key) own (waveQ₀ fineTable p ⟨tb key, []⟩ [0] msg)) (j : Sit) : ∀ n ≤ 5, Wavy n (V.q n j)
  | 0, _ => by
    have w := wavy_signing key j (p j) msg
    obtain ⟨k, e, -⟩ := signing_start (tb key) j (p j) [0] msg
    rw [V.first, waveQ₀, waveQ, e]
    rw [e] at w
    exact w _
  | n + 1, u => by
    have w := wavy_at V j n (by omega)
    obtain ⟨m, k, e, -⟩ := V.flies n (by omega) j
    have s := (V.late n u j m k e { list := listOf (tb key) (wf (tb key) n) (V.B n) } rfl).2
    rw [e] at w
    have := (w.2 { list := listOf (tb key) (wf (tb key) n) (V.B n) }
      (if m.spread then handOf (tb key) (wf (tb key) n) (V.B n) j false else listOf (tb key) (wf (tb key) n) (V.B n))).served fineTable
    rwa [s] at this
theorem wave_shape (V : Wv fineTable (tb key) own (waveQ₀ fineTable p ⟨tb key, []⟩ [0] msg)) {n j m k} (u : n ≤ 5) (e : V.q n j = .send m k) : Kinded n m := by
  have w := wavy_at V j n u
  rw [e] at w
  exact w.1
theorem taken_one {g q₀} (V : Wv g (tb key) own q₀) : (List.range 32).countP (fun n => (V.cb 0 n).1 = 1) = 1 := by
  have three : (tb key).f + 1 ≤ #(tb key).parties := by rw [tb_f]; show _ ≤ #(univ : Finset Sit); rw [Finset.card_fin]; decide
  have cuts (j) (k : ℕ) (hk : 1 ≤ k) : (listOf (tb key) (wf (tb key) 4) (V.B 4) j k).1 = 0 := by
    unfold listOf
    rcases e : ByteMove.Run.listed (tb key) (wf (tb key) 4) j with _ | f
    · rfl
    · obtain rfl : f = .echo "acc" (tb key).partyList (tb key).partyList [(false, 1)] := List.mem_singleton.1 (List.mem_of_find?_eq_some e)
      simp only [Option.elim, Field.entry, ite_self, List.append_nil, cut, Form.span]
      exact if_neg (by simp [span]; omega)
  have z := fit_unique (x := Tri.point) (s := (tb key).parties) trio_point_inj (fun a _ => trio_point_le a) three V.taken.1
    (c' := fun m k => (if k < 1 then (V.cb m k).1 else 0, (V.cb m k).2)) (fun j hj => funext fun k => Prod.ext (by
      rw [vals_curve_fst]
      by_cases c : k < 1
      · simp only [if_pos c]; rw [fit_spec V.taken.1 j hj, vals_curve_fst]
      · simp only [if_neg c, mul_zero, sum_const_zero]; exact cuts j k (by omega)) (by
      rw [fit_spec V.taken.1 j hj, vals_curve_snd, vals_curve_snd])) 0 (Nat.zero_le _)
  rw [show (32 : ℕ) = 31 + 1 from rfl, List.range_succ_eq_map, List.countP_cons_of_pos (by simpa using V.taken.2), List.countP_eq_zero.2]
  intro τ m; obtain ⟨x, -, rfl⟩ := List.mem_map.1 m
  have : (V.cb 0 (x + 1)).1 = 0 := by rw [z]; simp
  simp [this]
end MoulinMajority.Sealed.OnBytes.Run
