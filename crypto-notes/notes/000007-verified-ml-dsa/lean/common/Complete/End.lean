import Complete.Game
import Runs.End
/-! Completeness, from the bounds on keys and on calls. -/
namespace MlDsa.Complete
open Skel Skel.Q Skel.Dist Skel.Prog Classical Signer Signer.Spec PPf Lang Join
open Problems (Y bytesOf unifT)
attribute [local irreducible] Spec.keygen Spec.sign Spec.signMu hash Fips.verify Fips.keyGen Fips.signMu reply test keyO keygenO signMuO stream

theorem bits : Params.keyBits = keyBits ∧ Params.callBits = callBits := by decide
theorem key_of {O : Oracle} {ξ : Bytes} (h : (reply (keygenO O ξ)).1 ≠ []) : keyO O ξ = some (reply (keygenO O ξ)) := by
  obtain ⟨l, e⟩ := keygenO_eq O ξ
  have z : reply (keygenO O ξ) = (keyO O ξ).getD ([], []) := by rw [e, reply_append]; unfold reply; rfl
  rw [z] at h ⊢
  cases c : keyO O ξ with
  | none => rw [c] at h; exact absurd rfl h
  | some k => rfl
theorem tr_of {O : Oracle} {ξ : Bytes} {k} (h : Gives O (Fips.keyGen ξ) (some k)) : (k.2.drop 64).take 64 = stream O .shake256 k.1 64 := by
  have e := h.unique (gives_keyGen O ξ)
  unfold keyO at e
  dsimp only at e
  split at e
  · cases e
  · cases e
    unfold skOf
    rw [List.append_assoc, List.append_assoc, List.drop_left' (by simp only [List.length_append, List.length_take, List.length_drop, length_stream]; decide),
      List.take_left' (length_stream ..)]
/-- m is M', or its μ under pk. -/
def Names (O : Oracle) (pk : Bytes) (ext : Bool) (m M : Bytes) : Prop :=
  m = if ext then stream O .shake256 (stream O .shake256 pk 64 ++ M) 64 else M
/-- No call has faulted, keys are those of the standard, and replies that are not empty verify. -/
def Honest (w : World) (τ : Tab) : Prop := w.fault = false ∧ (∀ e ∈ w.log, e.1 < w.keys.length) ∧ ∀ O, Over O τ →
  (∀ k ∈ w.keys, k.1 ≠ [] → ∃ ξ, Gives O (Fips.keyGen ξ) (some k)) ∧ ∀ e ∈ w.log, ∀ M, Names O (w.keys.getD e.1 ([], [])).1 e.2.1 e.2.2.1 M →
    Params.signs M = true → e.2.2.2 ≠ [] → Gives O (Fips.verify (w.keys.getD e.1 ([], [])).1 M e.2.2.2) (some true)
theorem honest_step (w : World) (τ : Tab) (c : Cmd) (r) (k : Honest w τ) (h : ((step exec w c).run (lazy uY) τ).Supp r) : Honest r.1.2 r.2 := by
  obtain ⟨a, b, d⟩ := k
  have gr := (run_supp h).1
  refine ⟨(rets_supp (step_rets w c) h).1.trans a, ?_⟩
  rcases step_supp h with ⟨x, y⟩ | ⟨ξ, l, s, x, y, -⟩ | ⟨g, q, ext, M, rnd, k, l, e, n, hr, s, x, y⟩ <;> rw [x, y]
  · exact ⟨b, fun O hO => d O (gr.over hO)⟩
  · refine ⟨fun e he => by have := b e he; rw [List.length_append]; omega, fun O hO => ⟨fun k hk n => ?_, fun e he => ?_⟩⟩
    · rcases List.mem_append.1 hk with m | m
      · exact (d O (gr.over hO)).1 k m n
      · have z : keygenO O ξ = l := ((run_supp s).2.2 O hO).1 _ (gives_keygen O ξ)
        rw [List.mem_singleton.1 m, ← z] at n ⊢
        exact ⟨ξ, key_of n ▸ gives_keyGen O ξ⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (b e he), ← List.getD_eq_getElem?_getD]
      exact (d O (gr.over hO)).2 e he
  · refine ⟨fun z hz => (List.mem_cons.1 hz).elim (fun u => u ▸ (List.getElem?_eq_some_iff.1 e).1) (b z),
      fun O hO => ⟨(d O (gr.over hO)).1, fun z hz => (List.mem_cons.1 hz).elim (fun u => ?_) ((d O (gr.over hO)).2 z)⟩⟩
    subst u
    intro M' i j o
    rw [List.getD_eq_getElem?_getD, e] at i ⊢
    obtain ⟨ξ, kg⟩ := (d O (gr.over hO)).1 k (List.mem_of_getElem? e) n
    obtain ⟨v, sg, z⟩ := reply_signMu O q k.2 (stream O .shake256 ((k.2.drop 64).take 64 ++ M') 64) rnd
    have u : signMuO O q k.2 (stream O .shake256 ((k.2.drop 64).take 64 ++ M') 64) rnd = l := ((run_supp s).2.2 O hO).1 _ (by
      cases ext
      · cases (show M = M' from i)
        rw [(sign_eq j q).1]; exact (hash_gives O ..).bind (gives_signMu O ..)
      · cases (show M = stream O .shake256 (stream O .shake256 k.1 64 ++ M') 64 from i)
        rw [sign_ext (length_stream ..), tr_of kg]; exact gives_signMu O ..)
    rw [u] at z
    cases v with
    | none => exact absurd z o
    | some σ => exact fips_correct O ξ k.1 k.2 M' rnd _ kg (by rw [(sign_eq j q).2]; exact (hash_gives O ..).bind (z ▸ sg))
theorem lost_le (M : Octets) {w : World} {τ : Tab} {k : Nat} (h : Honest w τ) (hk : w.keys.length ≤ k) :
    yes uY (lost M w) τ ≤ lsum (List.range k) fun g => ind (decide (Bad g w)) := by
  by_cases c : ∃ g, Bad g w
  · obtain ⟨g, b⟩ := c
    have lt : g < k := by obtain ⟨_, u, -⟩ := b; have := (List.getElem?_eq_some_iff.1 u).1; omega
    have := le_lsum_of_mem (fun g _ => ind_nonneg (decide (Bad g w))) (List.mem_range.2 lt)
    rw [decide_eq_true b] at this
    exact Rat.le_trans (E_test_le_one _ (test_ind _)) this
  refine Rat.le_trans (Orc.lazy_le_of_under uY_ne _ (.ret false) τ ind ind fun O hO => ?_) (by
    simp only [run, E_pure]; exact lsum_nonneg fun _ _ => ind_nonneg _)
  have ks : w.keys.any (·.1 == []) = false := List.any_eq_false.2 fun x hx e => by
    obtain ⟨g, u⟩ := List.getElem?_of_mem hx
    exact c ⟨g, x, u, .inl (eq_of_beq e)⟩
  have g : Gives O (lost M w) false := by
    refine gives_bind O (Orc.gives_mapM (g := fun _ => false) _ fun ⟨g, ext, m, σ⟩ he => ?_) ?_
    · have ne : Asked ext m → σ ≠ [] := fun a e =>
        c ⟨g, _, List.getElem?_eq_getElem (h.2.1 _ he), .inr ⟨_, he, rfl, a, e⟩⟩
      obtain ⟨v, gv⟩ := (Orc.verify_noCoin (w.keys.getD g ([], [])).1 (if ext then M.nat else m) σ).gives O
      refine gives_bind O (hash_gives O ..) (gives_bind O (hash_gives O ..) (gives_bind O gv (Eq.symm (Bool.or_eq_false_iff.2 ⟨?_, ?_⟩))))
      · exact Bool.eq_false_iff.2 fun a => by
          simp only [Bool.and_eq_true, beq_iff_eq] at a
          exact ne (by rw [a.1.1]; exact a.1.2) a.2
      · refine Bool.eq_false_iff.2 fun a => ?_
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at a
        refine a.2 (gv.unique ((h.2.2 O hO).2 _ he _ ?_ a.1.2 (ne ?_)))
        · cases ext
          · rfl
          · exact a.1.1.resolve_left nofun
        · cases ext
          · exact a.1.2
          · exact (congrArg List.length (a.1.1.resolve_left nofun)).trans (length_stream ..)
    · show false = (w.fault || w.keys.any (·.1 == []) || (w.log.map fun _ => false).or)
      rw [h.1, ks]
      exact (List.any_eq_false.2 fun b hb => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb; exact Bool.false_ne_true).symm
  exact le_of_eq' (by rw [Orc.gives_under g, Orc.under_ret])

variable (ha : Accept) (hc : Call) (hk : Made)
include ha hc hk
theorem spec_le (A : Prog Cmd Ans Octets) {k m : Nat} (hA : A.Budget Cmd.isMake k) (hm : A.Budget work m) :
    Processor.wins (step exec) {} lost A ≤ k * (1 / 2 ^ keyBits + (m : Rat) / 2 ^ 240 + m * eps m) := by
  have e : Processor.wins (step exec) {} lost A = ((A.via (step exec) {}).run (lazy uY) []).E fun r => yes uY (lost r.1.1 r.1.2) r.2 := by
    unfold Processor.wins Dist.Pr
    exact E_run_bind ..
  rw [e]
  refine Rat.le_trans (E_mono_supp fun r h => lost_le _ (k := k) (via_supp Honest honest_step A ⟨rfl, List.forall_mem_nil _, fun _ _ => ⟨List.forall_mem_nil _, List.forall_mem_nil _⟩⟩ h)
    (by simpa using (rets_supp (keys_le A hA {}) h).2)) ?_
  rw [E_lsum]
  refine Rat.le_trans (lsum_le fun g _ => early ha hc hk A (L := m) (Nat.zero_le g) nofun hm (by simp)) ?_
  exact le_of_eq' (by rw [lsum_const, List.length_range])
omit ha hc hk in
theorem terms {m c : Nat} (h : m + 2 ^ 17 ≤ c) : (m : Rat) / 2 ^ 240 + m * eps m ≤ c / 2 ^ callBits + (c : Rat) ^ 2 / 2 ^ 240 := by
  have a : (m : Rat) ≤ c := Rat.natCast_le_natCast.2 (by omega)
  have b : ((m + m * (m + 2 ^ 16) : Nat) : Rat) ≤ (c * c : Nat) := Rat.natCast_le_natCast.2 (by
    rw [show m + m * (m + 2 ^ 16) = m * (m + 2 ^ 16 + 1) from (Nat.add_comm ..).trans (Nat.mul_succ ..).symm]
    exact Nat.mul_le_mul (by omega) (by omega))
  have i : ∀ n : Nat, (0 : Rat) ≤ (2 ^ n : Rat)⁻¹ := fun n => inv_nonneg' (Rat.pow_nonneg (by decide))
  have a := Rat.mul_le_mul_of_nonneg_right a (i callBits)
  have b := Rat.mul_le_mul_of_nonneg_right b (i 240)
  rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul] at b
  simp only [eps, Rat.div_def]
  generalize (2 ^ callBits : Rat)⁻¹ = x at *
  generalize (2 ^ 240 : Rat)⁻¹ = y at *
  generalize ((m + 2 ^ 16 : Nat) : Rat) = z at *
  grind
open Processor OnProgram in
theorem answers_of {X : Callee Bool Entry} (hX : Plays (signer entry) entry X) : Answers X (unfit (signer entry) entry) := fun A q k n z a b c => by
  have B := (bud_ofProg (G := unit) (through_budget (toMachine (binShows entry)) a) (through_budget _ b) (through_budget _ c)).wrap
    (addLeak fun e => opened (entry e)) () (·.1) (leak_budget (fine_opened fine))
  rw [QP.via_ofProg, map_ofProg] at B
  refine Rat.le_trans (to_program fine (fun i => (OnBinary.carried i).1) hX _ A z) ((Rat.le_trans (to_spec (fine_opened fine) _ _)
    (Rat.le_trans (spec_le ha hc hk _ (of_ofProg B.make) (of_ofProg B.work)) (Rat.mul_le_mul_of_nonneg_left ?_ Rat.natCast_nonneg))))
  rw [Rat.add_assoc, Rat.add_assoc, bits.1, bits.2]
  refine Rat.add_le_add_left.2 (terms (c := all q k n) ?_)
  unfold all; omega
/-- What follows the key: the point K ‖ rnd ‖ μ on which the loop starts, if M' is signed. -/
noncomputable def pick (A : Bytes × Bytes → Orc (Bytes × Seed)) (k : Bytes × Bytes) : Orc (Option XQ) := (A k).bind fun c =>
  if Params.signs c.1 then (hash .shake256 ((k.2.drop 64).take 64 ++ c.1) 64).map fun μ => some (hpt ((k.2.drop 32).take 32 ++ bytesOf c.2 ++ μ))
  else .ret none
noncomputable def rest (A : Bytes × Bytes → Orc (Bytes × Seed)) (k : Bytes × Bytes) : Orc Bool := do
  let (M, rnd) ← A k
  if !Params.signs M then return false
  let some σ ← Fips.sign k.2 M (bytesOf rnd) | return true
  return (← Fips.verify k.1 M σ) != some true
omit ha hc hk in
theorem rest_eq (A) (k : Bytes × Bytes) : rest A k = (A k).bind fun c => if Params.signs c.1 then (Fips.sign k.2 c.1 (bytesOf c.2)).bind
    (·.elim (.ret true) fun σ => (Fips.verify k.1 c.1 σ).map (· != some true)) else .ret false := by
  refine congrArg (Prog.bind _) (funext fun ⟨M, rnd⟩ => ?_)
  dsimp only
  cases Params.signs M
  · rfl
  · exact congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl)
omit ha hc hk in
theorem rest_pick (A) {k : Bytes × Bytes} {rows τ} (hs : 64 ≤ k.2.length) (kn : Knows rows k.2 τ)
    (kg : ∀ O, Over O τ → ∃ ξ, Gives O (Fips.keyGen ξ) (some k)) :
    yes uY (rest A k) τ ≤ yes uY ((pick A k).bind fun o => o.elim (.ret false) (test rows k.2)) τ := by
  refine Orc.lazy_le_of_under uY_ne _ _ τ ind ind fun O hO => ?_
  rw [rest_eq, pick, Orc.bind_bind, Orc.under_bind, Orc.under_bind]
  refine E_mono _ fun c => ?_
  by_cases j : Params.signs c.1 = true
  · obtain ⟨ξ, kg⟩ := kg O hO
    obtain ⟨v, sg, -⟩ := reply_signMu O false k.2 (stream O .shake256 ((k.2.drop 64).take 64 ++ c.1) 64) (bytesOf c.2)
    have s : Gives O (Fips.sign k.2 c.1 (bytesOf c.2)) v := by rw [(sign_eq j false).2]; exact (hash_gives O ..).bind sg
    rw [if_pos j, if_pos j, Orc.under_bind, Orc.gives_under s, Orc.under_bind, Orc.under_map, Orc.gives_under (hash_gives O ..)]
    cases v with
    | none =>
      rw [Option.elim_none, Option.elim_some, Orc.under_ret,
        Orc.gives_under (none_test hs (length_stream ..) (Problems.PF.bytesOf_length _) kn.1 (kn.2 O hO) sg rfl)]
    | some σ =>
      rw [Option.elim_some, Orc.under_map, Orc.gives_under (fips_correct O ξ k.1 k.2 _ _ σ kg s)]
      exact E_nonneg _ fun _ => ind_nonneg _
  · rw [if_neg j, if_neg j, Orc.under_ret]
    exact E_nonneg _ fun _ => ind_nonneg _
omit hk in
theorem rest_le (A : Bytes × Bytes → Orc (Bytes × Seed)) {q : Nat} {k : Bytes × Bytes} (hA : (A k).Budget (fun _ => 1) q) {τ : Tab} (hs : 64 ≤ k.2.length)
    (s : Sound k.2 τ) (kg : ∀ O, Over O τ → ∃ ξ, Gives O (Fips.keyGen ξ) (some k)) {L : Nat} (hL : τ.length + (q + 1) ≤ L) :
    yes uY (rest A k) τ ≤ (q + 2) * eps L := by
  obtain ⟨rows, kn, z, le⟩ := sound ha hc s
  have a := rest_pick A hs kn kg
  have bud : (pick A k).Budget (fun _ => 1) (q + 1) := hA.bind fun c => by
    split
    · exact Orc.budget_map (Orc.budget_one _ (Nat.le_refl _)) _
    · trivial
  have st : Cover.Rets (fun o => ∀ p, o = some p → Start k.2 p) (pick A k) := Cover.rets_bind _ fun c => by
    split
    · exact (hash_rets ..).map fun μ h p e => Option.some.inj e ▸ (start hs h.1 (Problems.PF.bytesOf_length _)).1
    · exact nofun
  have main := load_le uY_ne (eps_nonneg L) (le L) _ bud τ hL
  rw [load_zero z, Rat.zero_add, Rat.natCast_add] at main
  refine Rat.le_trans a ?_
  rw [yes, E_run_bind]
  refine Rat.le_trans (E_mono_supp (g := fun r => load uY (test rows k.2) (Start k.2) r.2 + eps L) fun r h => ?_) ?_
  · have n := load_nonneg (uY := uY) (F := test rows k.2) (rel := Start k.2) r.2
    have e := eps_nonneg L
    cases o : r.1 with
    | none => simp only [Option.elim, run, E_pure, ind_false]; exact Rat.add_nonneg n e
    | some p =>
      have sp := rets_supp st h p o
      by_cases c : look r.2 p = none
      · have := le L p r.2 sp c (by have := (run_supp h).2.1 _ bud; omega)
        exact Rat.le_trans this (Rat.le_trans (le_of_eq' (Rat.zero_add _).symm) (Rat.add_le_add_right.2 n))
      · exact Rat.le_trans (le_load sp c) (Rat.le_trans (le_of_eq' (Rat.add_zero _).symm) (Rat.add_le_add_left.2 e))
  · rw [E_add]
    refine Rat.le_trans (add_le main (E_le_const _ (eps_nonneg L) fun _ _ => Rat.le_refl)) (le_of_eq' ?_)
    rw [show ((1 : Nat) : Rat) = 1 from rfl]
    generalize eps L = x
    grind
omit ha hc hk in
theorem trial_le (A) : ((trial A).run (lazy uY) []).Pr (·.1) ≤ yes uY (.coin (unifT Seed) fun ξ => (keygen (bytesOf ξ)).bind fun l =>
    if (reply l).1 = [] then .ret true else rest A (reply l)) [] := by
  refine Orc.lazy_le_of_under uY_ne _ _ [] ind ind fun O _ => ?_
  rw [trial, Orc.under_coin, Orc.under_coin]
  refine E_mono _ fun ξ => ?_
  rw [Orc.bind_eq, Orc.under_bind, Orc.under_bind, Orc.gives_under (gives_keyGen O _), Orc.gives_under (gives_keygen O _)]
  by_cases c : (reply (keygenO O (bytesOf ξ))).1 = []
  · rw [if_pos c, Orc.under_ret]; exact E_test_le_one _ (test_ind _)
  · rw [if_neg c, key_of c]; exact Rat.le_refl
omit ha hc hk in
theorem terms' (q : Nat) : (q + 2) * eps (2 ^ 11 + q) ≤ (q + 2) / 2 ^ callBits + (q + 2 ^ 17 : Rat) ^ 2 / 2 ^ 240 := by
  have b : (((q + 2) * (2 ^ 11 + q + 2 ^ 16) : Nat) : Rat) ≤ ((q + 2 ^ 17) * (q + 2 ^ 17) : Nat) :=
    Rat.natCast_le_natCast.2 (Nat.mul_le_mul (by omega) (by omega))
  have b := Rat.mul_le_mul_of_nonneg_right b (inv_nonneg' (Rat.pow_nonneg (by decide)) : (0 : Rat) ≤ (2 ^ 240 : Rat)⁻¹)
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_add q, Rat.natCast_add q, show ((2 ^ 17 : Nat) : Rat) = 2 ^ 17 by decide +kernel,
    show ((2 : Nat) : Rat) = 2 from rfl] at b
  rw [eps, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
  generalize (2 ^ callBits : Rat)⁻¹ = x
  generalize (2 ^ 240 : Rat)⁻¹ = y at b ⊢
  generalize ((2 ^ 11 + q + 2 ^ 16 : Nat) : Rat) = z at b ⊢
  generalize (q + 2 ^ 17 : Rat) = v at b ⊢
  generalize (q + 2 : Rat) = w at b ⊢
  grind
omit hk in
theorem after_key (A : Bytes × Bytes → Orc (Bytes × Seed)) {q : Nat} (hA : ∀ k, (A k).Budget (fun _ => 1) q) {ξ : Bytes} {r}
    (h : ((keygen ξ).run (lazy uY) []).Supp r) : yes uY (if (reply r.1).1 = [] then .ret true else rest A (reply r.1)) r.2 ≤
      ind (decide (¬ ((reply r.1).1 ≠ [] ∧ Sound (reply r.1).2 r.2))) + (q + 2) * eps (2 ^ 11 + q) := by
  by_cases c : (reply r.1).1 ≠ [] ∧ Sound (reply r.1).2 r.2
  · rw [if_neg c.1, decide_eq_false (not_not_intro c), ind_false, Rat.zero_add]
    refine rest_le ha hc A (hA _) (by rw [((rets_supp (keygen_fine _) h).2 c.1).1]; decide) c.2 (fun O hO => ?_) ?_
    · have z := ((run_supp h).2.2 O hO).1 _ (gives_keygen O _)
      have n := c.1
      rw [← z] at n ⊢
      exact ⟨_, key_of n ▸ gives_keyGen O _⟩
    · have := (run_supp h).2.1 _ (keygen_budget _); rw [List.length_nil] at this; omega
  · have p : (0 : Rat) ≤ (q + 2) * eps (2 ^ 11 + q) := Rat.mul_nonneg (Rat.add_nonneg Rat.natCast_nonneg (by decide)) (eps_nonneg _)
    rw [decide_eq_true c, ind_true]
    exact Rat.le_trans (E_test_le_one _ (test_ind _)) (Rat.le_trans (le_of_eq' (Rat.add_zero 1).symm) (Rat.add_le_add_left.2 p))
attribute [local irreducible] rest eps Sound unifT lazy in
theorem complete_of : Complete := fun A q hA => by
  have p : (0 : Rat) ≤ (q + 2) * eps (2 ^ 11 + q) := Rat.mul_nonneg (Rat.add_nonneg Rat.natCast_nonneg (by decide)) (eps_nonneg _)
  have m := hk []
  rw [List.length_nil, Rat.div_def ((0 : Nat) : Rat), show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero] at m
  refine Rat.le_trans (trial_le A) ?_
  rw [yes, run, E_bind, bits.1, bits.2, Rat.add_assoc]
  refine Rat.le_trans (le_of_eq' (E_congr _ fun ξ => E_run_bind ..)) ?_
  refine Rat.le_trans (E_mono _ fun ξ => E_mono_supp fun r h => after_key ha hc A hA h) ?_
  refine Rat.le_trans (le_of_eq' ((E_congr _ fun ξ => E_add ..).trans (E_add ..))) (add_le m (Rat.le_trans ?_ (terms' q)))
  exact E_le_const _ p fun _ _ => E_le_const _ p fun _ _ => Rat.le_refl
end MlDsa.Complete
