import LateApproval.Proof.Gate
import MoulinTables.Witness.Play

/-! # A forger with no bound on its work, and applications that never approve -/
noncomputable section
namespace LateApproval.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Profile KeyTest)
open MoulinTables.Witness (pr_zero keysPass)
open MoulinCores (commitment Valid)
open MoulinCores.Witness (zero_valid found pr_one)
variable {p : Profile} {Q α β : Type} {R : Q → Type}

/-- Finds a short key for `t` by search, and signs the message with the nonce zero. -/
def rob (msg : Bytes) : Option Public → P (Bytes × Sig)
  | some k => do
    let (ct, c) ← challengeOf call (← digest call k.pk msg) 0
    pure (msg, ⟨ct, modq (scale c (found k).1), fun _ => false⟩)
  | none => pure (msg, ⟨[], 0, 0⟩)
theorem rob_msg (msg : Bytes) (k) : Leaves (·.1 = msg) (rob msg k) := by
  cases k with
  | none => rfl
  | some k => exact Ends.seq _ fun _ => Ends.seq _ fun _ => rfl
theorem rob_valid (H : Bytes → Out) {key : Key} (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (msg : Bytes) :
    ∀ a ∈ (fixed H (rob msg (some key.pub))).support, Valid H key.pub.pk msg a.2 := by
  intro a ha
  obtain rfl : a = (msg, ⟨commitment H key.pub.pk msg 0, modq (scale (sampleInBall (H (commitment H key.pub.pk msg 0))) (found key.pub).1),
    fun _ => false⟩) := (PMF.mem_support_pure_iff _ _).1 ha
  have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2) ⟨key.2, h1, h2, rfl⟩
  have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 msg
  have pk : Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
  simpa only [pk] using v
theorem accepts_valid {H : Bytes → Out} {pk msg σ} (v : Valid H pk msg σ) : ∀ b ∈ (fixed H (accepts call 55 pk msg σ)).support, b := by
  intro b hb
  simp only [Valid, accepts, verify_fixed, pure_bind] at v
  rw [(PMF.mem_support_pure_iff _ _).1 hb]
  exact of_eq_true (Prog.ret.inj v)
/-- A game that is won exactly when a short key passes its test. -/
theorem pr_key {c : Key → P Prop} (h : ∀ key : Key, size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → ∀ H : Bytes → Out, ∀ a ∈ (fixed H (c key)).support, a ↔ KeyTest key.2) :
    Pr (sample (ideal Stock.key) >>= c) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧ 0.66 ≤ Pr (sample (ideal Stock.key) >>= c) := by
  have e : Pr (sample (ideal Stock.key) >>= c) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
    rw [MoulinCores.Hash.pr_sample, ← mean_ind, mean_congr (g' := fun key => ind (KeyTest key.2)) _ fun key hkey => ?_]
    · simp only [ideal, mean_bind', mean_pure', mean_const]
    · have s : key.2 ∈ Stock.key.support := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
        obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
      have t := h key (Stock.key_short s).1 (Stock.key_short s).2
      by_cases hk : KeyTest key.2
      · rw [pr_one fun H a ha => (t H a ha).2 hk, ind_pos hk, ENNReal.ofReal_one]
      · rw [pr_zero fun H a ha x => hk ((t H a ha).1 x), ind_neg hk, ENNReal.ofReal_zero]
  refine ⟨e, e ▸ (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass⟩
  rw [← mean_ind]; exact mean_ind_ne_top _ _
theorem pr_never {c : Key → P Prop} (h : ∀ key (H : Bytes → Out), ∀ a ∈ (fixed H (c key)).support, ¬ a) : Pr (sample (ideal Stock.key) >>= c) = 0 :=
  pr_zero fun H a ha => by
    obtain ⟨key, -, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
    exact h key H a ha

/-- The forger. It runs `A`, asks for the key by the move `x` and signs the message. -/
def thief (x : Q) (key : R x → Option Public) (msg : Bytes) (A : Mover R α) : Mover R (Bytes × Sig) :=
  A >>= fun _ => call (R := Two (fun _ => Out) R) (.inr x) >>= fun r => (rob msg (key r)).via fun z => call (R := Two (fun _ => Out) R) (.inl z)
variable (d : Door p R)
theorem gated_hash (c : P α) (G : Gate p) : (silent (c.via fun z => call (R := Two (fun _ => Out) R) (.inl z))).serve d.step G =
    (·, G) <$> c.via fun z => call (R := Two (fun _ => Out) R) (.inl z) := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
/-- Behind the gate the last moves of the forger pass. -/
theorem gated_thief {x : Q} (o : d.opens x = none) (j : ∀ r, d.joins x r = none) (key msg) (A : Mover R α) :
    d.gated (silent (thief x key msg A)) = d.gated (silent A) >>= fun y => (·, y.2) <$> thief x key msg (pure ()) := by
  simp only [Door.gated, thief, pure_bind]
  rw [silent, via_bind, serve_seq]
  refine congrArg _ (funext fun y => ?_)
  rw [via_bind, via_call, serve_seq, serve_call, d.step_open (by simp [o]), bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [j]
  exact gated_hash d _ _
/-- With no approval the gate holds none. -/
theorem none_given (A : Mover R α) : Leaves (·.2.given = ∅) (d.gated (silent A)) := by
  suffices ∀ G : Gate p, G.given = ∅ → Leaves (·.2.given = ∅) ((silent A).serve d.step G) from this _ rfl
  induction A using Prog.induction_do with
  | hp a => exact fun _ h => h
  | hs β l k ih => exact fun G h b => ih b G h
  | hc x k ih =>
    intro G h
    rw [silent, via_bind, via_call, serve_seq]
    rcases x with z | x
    · exact fun r => ih r G h
    · rw [serve_call]
      rcases d.step_cases x G with ⟨-, e⟩ | ⟨y, -, -, e⟩ <;> rw [e]
      · exact fun r => ih r _ ((G.join_given _).trans h)
      · exact ih _ G h
/-- A set of `T` preparers has an honest member. So a message that no approval names is not approved. -/
theorem unapproved {C : Finset p.Party} (ok : #p.preparers + p.f < 2 * p.T) (hC : #C ≤ p.f) {G : Gate p} {msg : Bytes}
    (h : ∀ a ∈ G.given, a.msg ≠ msg) : ¬ G.Approved C msg := by
  rintro ⟨l, -, sub, card, all⟩
  have a := card_le_card sub
  have b := le_card_sdiff C l.signers
  obtain ⟨j, hj⟩ := card_pos.1 (show 0 < #(l.signers \ C) by omega)
  exact h _ (all j hj) rfl

end LateApproval.Witness
