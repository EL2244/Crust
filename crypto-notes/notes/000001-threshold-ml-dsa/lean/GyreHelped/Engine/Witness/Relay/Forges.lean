import GyreHelped.Engine.Witness.Relay.Signs
import GyreHelped.Engine.Witness.Relay.Zero
import GyreHelped.Engine.Witness.Relay.Plant
/-! # Relay, then forge

The forger `relayThenForge` relays a key generation and one attempt on a message, as `relaySigner` does. It then searches for a
signature on another message, but only if no start, hand-off, take or round was refused, no call of `G` gave zero, and the stock verifier
accepts the signature that it formed. It wins the engine's game as often as the attempt passes in the clear, less `2^-340`
(`relay_forges`), far above luck under the premise of `Relay.Signs` on the hash and ExpandA. So the simulator of `Realizes` must win the
bare layer as often (`relay_forges_bare`): with that chance it answers each start, hand-off, take and round, and its replies and values
of `G` give a mask in its range and a signature that the verifier accepts under the key that opened. The premises are those of
`Relay.Signs`, two different messages, one run that may count, room for the `κ` lanes of the group, and for the bare layer `ℓ · d ≤ 3124`;
they hold at 3 of 5 and with helpers apart (`relay_forges_A`, `relay_forges_B`).

Controls. A simulator that is deaf to one kind of these moves never wins (`deaf_loses`); one that answers `G` from a function of its own wins
with chance at most `2^-1920` (`ownG_loses`); and under the hash that copies its input, one that does not plant the bare layer's key, such
as the game's own host, wins with chance at most `2^-256` (`unplanted_loses`). At that hash and some ExpandA, the simulator of `Realizes`
wins with chance at least `1/21` and all three kinds lose (`controls_gap`).

Limits. The search is free, since a program may compute any function. Under a hash whose verdict does not read the key, such as a
constant one, the game's own host, which ignores the bare layer, is not shown to lose. A simulator whose replies to starts, hand-offs,
takes or rounds are wrong but not empty meets only the range of the packed mask and the verifier's test, and no control here shows it
lose. -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Luck
open Finset hiding image
open GyreHelped.Witness.Rate (Regular)
open GyreHelped.Witness.LayerGame (blank blank_rejected)
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField} (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (w : Own p L)

/-- An accepted signature exists on each message, under every hash, for a key that key generation draws. -/
theorem accepted_on (k : Gyre.Circuit.KeyDraw) (m : Bytes) : ∃ σ, Accepted H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) m σ := by
  obtain ⟨σ, hσ⟩ := attempt_masks_accepted H (E k.2.2) (draw_short k) (e := 0) ⟨fun _ => by simp, fun _ => by simp⟩ 0 0
    (Gyre.Online.muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) m)
  exact ⟨σ, Gyre.Online.passOut_valid (a := (k.2.2, E k.2.2)) (m := m) (draw_short k)
    (forward (draw_short k) ⟨fun _ => by simp, fun _ => by simp⟩ (Prod.ext rfl hσ)).1⟩

theorem luck_forge (hp : p.Ok) : luck p 31 1 1 ≤ 1 / 2 ^ 300 := by
  unfold luck
  have he := eps_lt p hp.2.2.2.1
  have h : ((31 : ℕ) : ℝ) / (q : ℝ) ^ 16 ≤ 1 / 2 ^ 343 := by
    rw [div_le_div_iff₀ (by norm_num [q]) (by positivity), one_mul]
    have : (31 : ℕ) * 2 ^ 343 ≤ q ^ 16 := by decide +kernel
    exact_mod_cast this
  have h' : (4 : ℝ) * (1 / 2 ^ 343) ≤ 1 / 2 ^ 300 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : (4 : ℕ) * 2 ^ 300 ≤ 2 ^ 343 := by decide +kernel
    exact_mod_cast this
  push_cast at h ⊢
  linarith

theorem card_ge {n : ℕ} (h : 16 ≤ n) : q ^ 16 ≤ Fintype.card (Fin n → Fq) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by norm_num [q]) h
theorem zero_small {n : ℕ} (hn : n ≤ 2048) : ((n : ℝ≥0∞) * (Fintype.card (Fin 640 → Fq) : ℝ≥0∞)⁻¹).toReal ≤ 1 / 2 ^ 347 := by
  have c := card_ge (n := 640) (by norm_num)
  generalize Fintype.card (Fin 640 → Fq) = C at c
  have c' : n * 2 ^ 347 ≤ C := le_trans (Nat.mul_le_mul_right _ hn) (le_trans (by decide +kernel) c)
  have c0 : 0 < C := lt_of_lt_of_le (by decide +kernel) c
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← div_eq_mul_inv,
    div_le_div_iff₀ (by exact_mod_cast c0) (by positivity), one_mul]
  exact_mod_cast c'

section Main
variable (hp : p.Ok) (hM : p.M + p.N ≤ p.procs) (hd : sl.d ≤ 32) (r : Run p) {t : TaskNo p} (ht : t.val = 1) (h0 : 0 < t.val)
  {S : Finset (Fin p.N)} {level : ℕ} {senders : Finset (Fin p.M)} (hS : #S = p.T) (hl : level ∈ p.levels)
  (h1 : p.D₀ + p.h + level - 1 < #senders) (h2 : p.M + p.h < 2 * #senders) (l : Fin p.κ) {msg out : Bytes} (hm : out ≠ msg)
  {n : ℕ} (hn : p.κ ≤ n)
include hp hM hd ht hS hl h1 h2 hm hn

/-- **The forger that relays an attempt wins** as often as the attempt passes in the clear, with at least one run that may count. -/
theorem relay_forges {count : ℕ} (hc : 1 ≤ count) : ForgesRelayed H E sl w r t h0 S level senders l msg out count n := by
  let φ (y : Run p × Bytes × Sig) (s : State p L) (ω : Table p L) : Prop :=
    Accepted H (PK.of (keyOf E ω s y.1).1 (keyOf E ω s y.1).2) y.2.1 y.2.2 ∧ y.1 ∈ s.born ∧ ¬ s.Signed y.1 y.2.1 ∧
      s.born.length ≤ count ∧ ∀ r' ∈ s.born, (s.lanes r').length ≤ n
  have e : game H E sl count n (relayThenForge H E sl w r t S level senders l msg out) = (fun z => φ z.1 z.2.1 z.2.2) <$>
      play (Q := Empty) (R := fun _ => Unit) H E sl (relayThenForge H E sl w r t S level senders l msg out) := by
    rw [map_eq_bind_pure_comp]
    refine congrArg _ (funext fun ⟨⟨r', m, σ⟩, s, ω⟩ => ?_)
    exact congrArg (· >>= _) (accepts_eq (H := H) (PK.of (keyOf E ω s r').1 (keyOf E ω s r').2) m σ)
  have win {ω k δ σ} (hσ : Passing H E w ω r t h0 l msg k δ σ) {O : Fix p L} (hO : O.Ok) (hoff : ∀ z, Off (O (.coin z)))
      (hg : ∀ z, O (.g z) ≠ 0) :
      Must O H E sl ω (relayThenForge H E sl w r t S level senders l msg out) State.empty fun y s => φ y s ω := by
    refine (key_relays H E sl w hp hM hd r ω k O hσ.1.1 hO hoff).bind fun K s₀ hs₀ => (attempt_smooth hp hM ht hS hl h1 h2 l msg h0
      hσ.1 hO hoff (spares_unheard (by rw [Tested, hσ.2]; rfl) hg) hs₀).watch.bind ?_
    rintro ⟨σ', b⟩ s ⟨⟨a1, a2, -, a3, a4, a5⟩, rfl⟩
    obtain rfl := a5 σ hσ.2
    refine must_pure.2 ⟨?_, by simp [a1], ?_, by rw [a1]; exact hc, fun r' hr => ?_⟩
    · simp only [a2, hs₀.pk]
      rw [if_pos ⟨trivial, hσ.accepted l msg⟩]
      exact epsilon_spec (accepted_on H E k out)
    · rintro ⟨a, -, ⟨j, hj⟩, h⟩
      exact hm (a3 a j out (h j hj))
    · obtain rfl : r' = r := by simpa [a1] using hr
      exact a4.trans hn
  have key : passChance H E w r t h0 l msg - 1 / 2 ^ 340 ≤
      (Layer.W H E).Pr (game H E sl count n (relayThenForge H E sl w r t S level senders l msg out)) := by
    have z : ((2 * #S : ℕ) : ℝ≥0∞) * (Fintype.card (Fin 640 → Fq) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    have h := chance_of_paths (H := H) (E := E) (sl := sl) (relayThenForge H E sl w r t S level senders l msg out) φ
      (fun ω => ∃ k δ σ, Passing H E w ω r t h0 l msg k δ σ) (fun T => NodeHit T ∨ ZeroHit T) (ENNReal.add_ne_top.2 ⟨node_fin, z⟩)
      (fun ω => (mean_ind_or_le _ _ _).trans (add_le_add
        (node_chance ω (total_tosses r t S ▸ relayThenForge_calls tally_tosses r t S level senders l msg out) State.empty)
        (zero_chance ω (total_readsG r t S ▸ relayThenForge_calls tally_readsG r t S level senders l msg out) State.empty)))
      fun ω ⟨k, δ, σ, hσ⟩ y hy hb => by
        obtain ⟨O, hO, hA, hoff, hg⟩ := exists_fix' ω hy (fun h => hb (.inl h)) fun h => hb (.inr h)
        exact (win hσ hO hoff hg).support hy hA
    rw [ENNReal.toReal_add node_fin z, node_real] at h
    have b1 := nodeTerm_le hp
    have b2 := zero_small (n := 2 * #S) (by have := hp.2.2.1; have := hp.2.2.2.1; omega)
    have b3 : (2 : ℝ) * (1 / 2 ^ 347) ≤ 1 / 2 ^ 340 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have : (2 : ℕ) * 2 ^ 340 ≤ 2 ^ 347 := by decide +kernel
      exact_mod_cast this
    rw [e]
    show _ ≤ Env.closed.Pr _
    unfold passChance
    linarith
  have b : (1 : ℝ) / 2 ^ 340 ≤ 1 / 2 ^ 20 := by gcongr <;> norm_num
  exact ⟨relayThenForge_bounded hp r t hS level senders l msg out, key,
    fun h => by linarith [pass_regular H E w hp r ht h0 l h], luck_forge hp⟩

/-- **The simulator of `Realizes` must answer the moves of signing.** -/
theorem relay_forges_bare (hℓ : L.ℓ * sl.d ≤ 3124) : ForgesBare H E sl w r t h0 S level senders l msg out n := by
  obtain ⟨a1, a2, -, a3⟩ := relay_forges H E sl w hp hM hd r ht h0 hS hl h1 h2 l hm hn le_rfl
  have h := (realizes_of Luck.luckBound_holds perRun_holds counts p L sl H E _ 1 n 31 _ 1 1 hp hℓ a1).1
  rw [Finset.sum_range_one] at h
  have b1 : (1 : ℝ) / 2 ^ 340 ≤ 1 / 2 ^ 300 := by gcongr <;> norm_num
  have b2 : (1 : ℝ) / 2 ^ 299 = 2 * (1 / 2 ^ 300) := by rw [show (300 : ℕ) = 299 + 1 from rfl, pow_succ]; field_simp
  have b3 : (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 20 := by gcongr <;> norm_num
  exact ⟨by linarith, fun hr => by linarith [pass_regular H E w hp r ht h0 l hr]⟩
end Main

/-! ## Control: deaf simulators -/

section Deaf
theorem pr_never {c : Prog Empty (fun _ => Unit) Prop} (h : Leaves Not c) : Env.closed.Pr c = 0 := by
  have : LowerBounds.Exact.law c True = 0 := by
    induction c with
    | ret a => rw [Gyre.Online.law_ret]; exact PMF.pure_apply_of_ne _ _ fun e => h (e ▸ trivial)
    | draw d k ih => rw [Gyre.Online.law_draw, PMF.bind_apply]; simp [fun b => ih b (h b)]
    | ask x => exact x.elim
  rw [Gyre.Online.pr_eq_law, this]; rfl

variable (hp : p.Ok) (r : Run p) (t : TaskNo p) {S : Finset (Fin p.N)} {level : ℕ} {senders : Finset (Fin p.M)} (hS : #S = p.T)
  (h2 : p.M + p.h < 2 * #senders) (l : Fin p.κ) (msg : Bytes)
include hp hS h2
/-- The relay of an attempt makes a move of each kind on every path. -/
theorem makes_kind (κ : Kind) (K : KeyEnd p) :
    Makes (fun mv => decide (kindOf mv = some κ)) (relayAttempt H E sl w r t S level senders l msg K) := by
  obtain ⟨j, hj⟩ := honest_signer hp hS
  obtain ⟨hj, hc⟩ := mem_sdiff.1 hj
  obtain ⟨b, hb, hb'⟩ : ∃ b ∈ senders, b ∉ p.Ch := by
    by_contra h
    have := card_le_card (show senders ⊆ p.Ch from fun b hb => by_contra fun h' => h ⟨b, hb, h'⟩)
    have := hp.2.2.2.2.1
    have := OneKey.h_lt_M hp
    omega
  unfold relayAttempt
  cases κ with
  | start => exact Makes.left (Makes.left (makes_each b (by rw [if_neg hb']; exact makes_move rfl)) _) _
  | handoff =>
    exact makes_right _ fun _ => makes_right _ fun _ => Makes.left (makes_each b (by rw [if_pos hb, if_neg hb']; exact makes_move rfl)) _
  | take =>
    exact makes_right _ fun _ => makes_right _ fun _ => makes_right _ fun _ =>
      Makes.left (makes_each j (by rw [if_pos ⟨hj, hc⟩]; exact makes_move rfl)) _
  | round1 =>
    exact makes_right _ fun _ => makes_right _ fun _ => makes_right _ fun _ => makes_right _ fun _ =>
      Makes.left (makes_each j (by rw [if_pos hj, if_neg hc]; exact makes_move rfl)) _
  | round2 =>
    exact makes_right _ fun _ => makes_right _ fun _ => makes_right _ fun _ => makes_right _ fun _ => makes_right _ fun _ =>
      Makes.left (makes_each j (by rw [if_pos hj, if_neg hc]; exact makes_move rfl)) _
  | round3 =>
    exact makes_right _ fun _ => makes_right _ fun _ => makes_right _ fun _ => makes_right _ fun _ => makes_right _ fun _ =>
      makes_right _ fun _ => Makes.left (makes_each j (by rw [if_pos hj, if_neg hc]; exact makes_move rfl)) _
  | g =>
    exact makes_right _ fun _ => makes_right _ fun _ => makes_right _ fun _ => makes_right _ fun _ => makes_right _ fun _ =>
      makes_right _ fun _ => makes_right _ fun _ => Makes.left (makes_each j (by rw [if_pos hj]; exact makes_move rfl)) _

/-- **Control.** A simulator that gives nothing to each move of one kind never wins. -/
theorem deaf_loses (out : Bytes) (n : ℕ) : DeafLoses H E sl (relayThenForge H E sl w r t S level senders l msg out) n := by
  have all (κ : Kind) (σ : Type) (host : SimHost H E p L σ) (z : σ)
      (hh : ∀ pk ω mv z, kindOf mv = some κ → Leaves (fun y => unheard mv y.1 = true) (host pk ω mv z)) :
      bareChance H E (relayThenForge H E sl w r t S level senders l msg out) n host z = 0 := by
    have out' (pk ω) : Leaves (fun y => y.1.2.2 = blank) ((relayThenForge H E sl w r t S level senders l msg out).serve (host pk ω) z) := by
      unfold relayThenForge
      rw [Prog.bind_eq, Prog.serve_bind]
      refine leaves_bind_all _ fun y => ?_
      rw [Prog.bind_eq, Prog.serve_bind]
      refine leaves_bind (leaves_mono (watch_marked (host pk ω) (fun mv z h => hh pk ω mv z (of_decide_eq_true h))
        (makes_kind H E sl w hp r t hS h2 l msg κ y.1) y.2) fun x hx => ?_)
      exact if_neg fun h => by simp [hx] at h
    have out'' (pk ω) : Leaves (fun y => y.1.2.2 = blank)
        (aside Oracle.law ((relayThenForge H E sl w r t S level senders l msg out).serve (host pk ω) z)) :=
      leaves_map _ (served_leaves (out' pk ω) _ _)
    refine pr_never (leaves_bind_all _ fun a => leaves_bind_all _ fun s => leaves_bind_all _ fun K₀ => leaves_bind_all _ fun hs =>
      leaves_bind (leaves_mono (served_leaves (P := fun y : Bytes × Sig => y.2 = blank) ?_ _ _) ?_))
    · exact leaves_bind_all _ fun ω => leaves_bind (leaves_mono (out'' _ ω) fun y hy => hy)
    rintro ⟨⟨m, σ⟩, st⟩ rfl
    show Leaves Not (accepts (LowerBounds.Exact.fixedHash H) 55 _ m blank >>= _)
    rw [blank_rejected]
    exact fun h => h.1
  refine ⟨rfl, fun κ => all κ _ _ _ fun pk ω mv z h => ?_, all⟩
  simp only [deafTo, if_pos h]
  cases mv <;> first | exact leaves_pure _ rfl | exact leaves_pure _ (decide_eq_true rfl) | cases h
end Deaf

/-- **Relay, then forge, at 3 of 5**, two of them corrupt, with the design's lock field, any three signers and all five senders. -/
theorem relay_forges_A (w : Own badA GyreHelped.Witness.designLock) {S : Finset (Fin 5)} (hS : #S = 3) {msg out : Bytes} (hm : out ≠ msg) :
    let 𝒜 := relayThenForge H E Key.designSlots w (0 : Fin 1) (1 : Fin 2) S 1 (univ : Finset (Fin 5)) (0 : Fin 1) msg out
    ForgesRelayed H E Key.designSlots w (0 : Fin 1) (1 : Fin 2) Nat.one_pos S 1 (univ : Finset (Fin 5)) (0 : Fin 1) msg out 1 1 ∧
      ForgesBare H E Key.designSlots w (0 : Fin 1) (1 : Fin 2) Nat.one_pos S 1 (univ : Finset (Fin 5)) (0 : Fin 1) msg out 1 ∧
      DeafLoses H E Key.designSlots 𝒜 1 ∧ OwnGLoses H E 𝒜 1 :=
  ⟨relay_forges H E Key.designSlots w badA_ok (by decide) (by decide) _ rfl _ hS (by decide) (by decide) (by decide) _ hm le_rfl le_rfl,
    relay_forges_bare H E Key.designSlots w badA_ok (by decide) (by decide) _ rfl _ hS (by decide) (by decide) (by decide) _ hm le_rfl
      (by decide), deaf_loses H E Key.designSlots w badA_ok _ _ hS (by decide) _ msg out 1,
    ownG_loses H E Key.designSlots w badA_ok _ _ hS _ _ _ msg out 1⟩
/-- **The same with helpers apart**, one helper and one holder corrupt, any two signers, either lane and two hand-offs. -/
theorem relay_forges_B (w : Own badB GyreHelped.Witness.designLock) {S : Finset (Fin 3)} (hS : #S = 2) (l : Fin 2) {msg out : Bytes}
    (hm : out ≠ msg) :
    let 𝒜 := relayThenForge H E Key.designSlots w (0 : Fin 1) (1 : Fin 2) S 2 (univ : Finset (Fin 5)) l msg out
    ForgesRelayed H E Key.designSlots w (0 : Fin 1) (1 : Fin 2) Nat.one_pos S 2 (univ : Finset (Fin 5)) l msg out 1 2 ∧
      ForgesBare H E Key.designSlots w (0 : Fin 1) (1 : Fin 2) Nat.one_pos S 2 (univ : Finset (Fin 5)) l msg out 2 ∧
      DeafLoses H E Key.designSlots 𝒜 2 ∧ OwnGLoses H E 𝒜 2 :=
  ⟨relay_forges H E Key.designSlots w badB_ok (by decide) (by decide) _ rfl _ hS (by decide) (by decide) (by decide) l hm le_rfl le_rfl,
    relay_forges_bare H E Key.designSlots w badB_ok (by decide) (by decide) _ rfl _ hS (by decide) (by decide) (by decide) l hm le_rfl
      (by decide), deaf_loses H E Key.designSlots w badB_ok _ _ hS (by decide) l msg out 2,
    ownG_loses H E Key.designSlots w badB_ok _ _ hS _ _ l msg out 2⟩
omit H E in
/-- **The gap at one hash**, at 3 of 5 with two corrupt: under the hash that copies its input and some ExpandA, the simulator of `Realizes` wins
the bare layer with chance at least `1/21` against the forger that relays an attempt, and each simulator of the three controls loses. -/
theorem controls_gap (w : Own badA GyreHelped.Witness.designLock) {S : Finset (Fin 5)} (hS : #S = 3) {msg out : Bytes} (hm : out ≠ msg) :
    ∃ E, let 𝒜 := relayThenForge copyHash E Key.designSlots w (0 : Fin 1) (1 : Fin 2) S 1 (univ : Finset (Fin 5)) (0 : Fin 1) msg out
      1 / 21 ≤ bareChance copyHash E 𝒜 1 (simAnswer copyHash E Key.designSlots 0 1) simStart ∧
        DeafLoses copyHash E Key.designSlots 𝒜 1 ∧ OwnGLoses copyHash E 𝒜 1 ∧ UnplantedLoses E Key.designSlots 𝒜 1 :=
  (GyreHelped.Witness.Rate.met copyHash msg).imp fun E h =>
    let ⟨_, a, b, c⟩ := relay_forges_A copyHash E w hS hm
    ⟨a.2 h, b, c, (unplanted_loses E Key.designSlots w _ _ S _ _ _ msg out 1).2⟩
end GyreHelped.Engine.Witness
