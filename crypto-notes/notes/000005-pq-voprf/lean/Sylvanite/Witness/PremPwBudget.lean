import Sylvanite.Witness.PwYardLive
import Sylvanite.Spec.Claims.Hardening
import Sylvanite.Spec.Code.Pw.YardArgon
import Sylvanite.Spec.Code.Pw.WebProbeQuota
import Sylvanite.Proof.Math.Passwords.LimitKit
import Sylvanite.Spec.Code.Pw.AccountJoined
import Sylvanite.Spec.Forms.PasswordsNoted
import Sylvanite.Spec.Passwords.OprfTermsFree
import Sylvanite.Spec.Lemmas.Math.Final.Basic
/-! The budgets of `Claim.harden` and `Claim.hidden` are met, together with the condition on `T`, by adversaries that hash and make calls
which reach the code. -/
namespace Sylvanite.Witness.PremPwBudget
open Final Final.Model Pw Impl.Pw Headline Claim
open PwYardLive (desk cfg served)
variable {M : Model Final.Bytes H} {Leak G α : Type} {RG : G → Type}

/-- Hashes one string, makes the calls in turn and returns `a`. -/
def plays (a : α) (qs : List G) : Adv M Leak G RG α :=
  .query (.inl (.inr [1])) fun _ => qs.foldr (fun q k => .query (.inr (.inl q)) fun _ => k) (.pure a)

theorem cost (a : α) (qs : List G) (w) : (plays (M := M) (Leak := Leak) (RG := RG) a qs).Cost w
    (w (.inl (.inr [1])) + (qs.map fun q => w (.inr (.inl q))).sum) := .query _ _ _ fun _ => by
  induction qs with
  | nil => exact .pure ..
  | cons q l ih => exact .query _ _ _ fun _ => ih

theorem calls (a : α) (qs : List G) (w : G → ℕ) {n} (h : (qs.map w).sum ≤ n) :
    Calls (plays (M := M) (Leak := Leak) (RG := RG) a qs) (Sum.elim w fun _ => 0) n := (cost a qs _).mono (by simpa using h)

theorem bounds (a : α) (qs : List G) (w : Weights G) (b : Budget) (h : 0 < b.hash ∧ 0 < b.keys ∧ (qs.map w.key).sum ≤ b.keys ∧
    (qs.map w.theft).sum ≤ b.thefts ∧ (qs.map w.own).sum ≤ b.own ∧ (qs.map w.call).sum ≤ b.calls) :
    w.Bounds (plays (M := M) (Leak := Leak) (RG := RG) a qs) b :=
  ⟨(cost a qs _).mono (by simp; omega), calls a qs _ h.2.2.1, calls a qs _ h.2.2.2.1, calls a qs _ h.2.2.2.2.1,
    calls a qs _ h.2.2.2.2.2, h.2.1⟩

/-! ### `harden` -/

section
open Yard
/-- Two keys, an enrolment and a check with the service's answers, a theft of the record and of the older key. -/
def raid : List Op := [.key, .key, .enrol (cfg 0 []) desk [] (some [7]), served 0, .check (cfg 1 [0]) desk [] (some [7]), served 1,
  .steal [], .corrupt 0]
def b₁ : Budget := ⟨1, 2, 1, 4, 8⟩

/-- Every form in which the clauses of `harden` state their budget: plain, with fees, behind the failure counts and with Argon2id. -/
theorem harden [Raid.Channel] (s : PwId) (g : Given) (a : α) (ver : Bool) (R : ℕ) :
    let o := if ver then s.row.verTerm g.hard else s.row.plainTerm g.hard; let T := 2 ^ 64
    let A : Adv Rom (Option Bool) Op Op.Ans α := plays a raid; let b := b₁.playing (2 ^ 41)
    o.Covers Op.weights b₁ T A ∧ (Calls A (Sum.elim Op.fee fun _ => 0) (2 ^ 41) ∧ o.fits (Op.weights.count b) (Op.weights.extra b) T) ∧
    (∀ x : Fin 1 × Set.Icc 0 9, (o.cap R).Covers (RG := (·.1.Ans)) (Op.weights.timed 1 0 9) b₁ T (plays a (raid.map (·, x)))) ∧
    Spends (M := Rom) (Leak := Option Bool) (plays a (raid.map .inl ++ [.inr (⟨19456, 2, 1⟩, [], [])])) { b₁ with calls := 9 } (2 ^ 41) 1 ∧
    o.fits (Op.weights.count ({ b₁ with calls := 9 }.playing (2 ^ 41))) (Op.weights.extra ({ b₁ with calls := 9 }.playing (2 ^ 41))) T ∧
    ∀ X rates t (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop) O, ∀ q ∈ raid,
      (YardPlay.onYard X rates t win O).small q ∧ q.costly (· = ⟨19456, 2, 1⟩) := by
  intro o T A b
  refine ⟨⟨bounds _ _ _ _ (by decide), ?_⟩, ⟨calls _ _ _ (by decide +kernel), ?_⟩, fun x => ⟨bounds _ _ _ _ (by
      simp only [List.map_map]; exact (by decide : 0 < b₁.hash ∧ 0 < b₁.keys ∧ (raid.map Op.weights.key).sum ≤ b₁.keys ∧
        (raid.map Op.weights.theft).sum ≤ b₁.thefts ∧ (raid.map Op.weights.own).sum ≤ b₁.own ∧ (raid.map Op.weights.call).sum ≤ b₁.calls)), ?_⟩,
    ⟨bounds _ _ _ _ (by decide), calls _ _ _ (by decide +kernel), calls _ _ _ (by decide)⟩, ?_, fun X rates t win O => ?_⟩
  iterate 4 cases ver <;> (change _ ≤ 2 ^ 64; decide +kernel)
  simp [raid, YardPlay.onYard, YardPlay.yard, HardenPlay.short, HardenPlay.long, HardenPlay.okCfg, HardenPlay.okNet, WebPlay.okDesk,
    YardPlay.fits, YardPlay.okSrc, cfg, PwYardLive.desk, served, Op.costly]
end

/-! ### `hidden` -/

section
open Harden
/-- A key, an enrolment on two sides that differ, a reply, and checks against the record and for an unknown account. -/
def blind : List Blind := [.load [] [], .enrol (cfg 0 []) ([1], [2]) ([3], [4]) (List.replicate 32 0, List.replicate 32 1), .finish 0 [5],
  .verify (cfg 0 []) (.inl 0) ([3], [4]), .verify (cfg 0 []) (.inr ([6], [6])) ([3], [4])]
def rogue : List Rogue := [.load [] [], .enrol (cfg 0 []) [1] [3] (List.replicate 32 0), .finish 0 [5], .verify (cfg 0 []) [1] [3] (some [5])]
def b₂ : Budget := ⟨1, 1, 0, 5, 5⟩

theorem fits (κ) : let n := Blind.weights.count b₂; let x := Blind.weights.extra b₂
    (freePlain (L := Leak) κ 0).fits n x (2 ^ 64) ∧ (freeVer (L := Leak) κ 0).fits n x (2 ^ 64) ∧
    ∀ N v, (qfreeOprf (Leak := Leak) N κ v).fits n x (2 ^ 64) :=
  ⟨show _ ≤ _ by decide +kernel, show _ ≤ _ by decide +kernel, fun _ _ => ⟨by decide +kernel, by decide +kernel⟩⟩

theorem timed (w : Weights G) {u t₀ t₁} (x : Fin u × Set.Icc t₀ t₁) (qs : List G) (k : ∀ q, w.key q = 0 ∧ w.theft q = 0 ∧ w.own q = 1 ∧ w.call q = 1)
    (h : qs.length ≤ 5) (a : α) : (w.timed u t₀ t₁).Bounds (plays (M := M) (Leak := Leak) (RG := fun q => RG q.1) a (qs.map (·, x))) b₂ :=
  bounds _ _ _ _ (by simp [Weights.timed, Function.comp_def, k, b₂, h])

/-- A malicious service, under any limit on errors with a ledger: at any suite's numbers, in both models, and without a change of unknown names. -/
theorem service (κ : Numbers) (l : Limit) (x : Fin l.n × Set.Icc l.t₀ l.t₁) (R : ℕ) :
    let A M : Adv M (Option Bool) (Timed Blind l.n l.t₀ l.t₁) (·.1.Ans) Bool := plays true (blind.map (·, x))
    let B M : Adv M (Option Bool) (Timed Rogue l.n l.t₀ l.t₁) (·.1.Ans) Unit := plays () (rogue.map (·, x))
    (freePlain κ 0).Covers (Blind.weights.timed ..) b₂ (2 ^ 64) (A Rom) ∧ ((freeVer κ 0).cap R).Covers (Rogue.weights.timed ..) b₂ (2 ^ 64) (B Rom) ∧
    (∀ N, (qfreeOprf N κ false).Covers (Blind.weights.timed ..) b₂ (2 ^ 64) (A (Qrom N)) ∧
      ((qfreeOprf N κ true).cap R).Covers (Rogue.weights.timed ..) b₂ (2 ^ 64) (B (Qrom N))) ∧
    (∀ M, Calls (A M) (Sum.elim (·.1.renames) fun _ => 0) 0) ∧ ∀ X O d b win,
      (∀ q ∈ blind, (LimitBlind.onBlind X l.J l.rate l.zero l.n l.t₀ l.t₁ d b O).small (q, x)) ∧
      ∀ q ∈ rogue, (LimitPlay.onRogue X l.J l.rate l.zero l.n l.t₀ l.t₁ win O).small (q, x) := by
  have ht : x.2.1 < 2 ^ 64 := by have := x.2.2.2; have := l.window.s₁; omega
  have c : HardenPlay.okCfg (cfg 0 []) := by simp [HardenPlay.okCfg, HardenPlay.short, cfg]
  intro A B
  have a M : (Blind.weights.timed ..).Bounds (A M) b₂ := timed _ x _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (by decide) _
  have b M : (Rogue.weights.timed ..).Bounds (B M) b₂ := timed _ x _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (by decide) _
  obtain ⟨f₁, f₂, f₃⟩ := fits (Leak := Option Bool) κ
  refine ⟨⟨a _, f₁⟩, ⟨b _, f₂⟩, fun N => ⟨⟨a _, f₃ N false⟩, b _, f₃ N true⟩, fun M => calls _ _ _ (le_of_eq rfl), fun X O d b win => ?_⟩
  simp only [blind, rogue, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨⟨?_, ht⟩, ⟨⟨c, ?_⟩, ht⟩, ⟨?_, ht⟩, ⟨⟨c, ?_, nofun⟩, ht⟩, ⟨c, ?_, ?_⟩, ht⟩, ⟨?_, ht⟩, ⟨⟨c, ?_⟩, ht⟩, ⟨?_, ht⟩, ⟨c, ?_⟩, ht⟩ <;>
    first | (simp [HardenPlay.short]; done) | (change _ < _; decide) | (change HardenPlay.short _; simp [HardenPlay.short])
end

section
open Probe Classical
/-- A key, a name in question, a check of it and the answer. -/
def probe : List (Op Final.Bytes) :=
  [.step (cfg 0 []) desk (.load [] []), .seed (cfg 0 []) [1] [], .step (cfg 0 []) desk (.visit (.check [1] [2])), .step (cfg 0 []) desk (.answer 0 (.ok [3]))]

/-- Counts the oversized calls. -/
noncomputable def large (X : Impl.Pw.Setting) (O : Final.Bytes → Block) {Y} : Op Y → ℕ
  | .step c d e => if (ProbePlay.onProbe X false (fun x _ => x) O).small (.step c d e) then 0 else 1
  | .seed .. => 0

theorem unseen_small {X past O} {A : Adv M (Option Bool) _ Op.Ans Bool} (h : Calls A (Sum.elim (large X O) fun _ => 0) 0) :
    Calls (unseen past A) (Sum.elim (fun q => if (ProbePlay.onProbe X false (fun x _ => x) O).small q then 0 else 1) fun _ => 0) 0 := by
  refine Comp.Cost.subst (w := wCall M (Sum.elim (large X O) fun _ => 0)) ?_ h
  rintro (q | (⟨c, d, e⟩ | ⟨c, a, x⟩) | u)
  · exact Calls.alone ..
  · exact Calls.call ..
  · exact (Comp.Cost.coin _ 0).bind' (m := 0) (fun _ => (Calls.alone ..).bind' (m := 0)
      (fun _ => (Calls.call ..).mono (le_of_eq (if_pos trivial))) le_rfl) le_rfl
  · exact Calls.call ..

theorem large_step (X O) {Y} {v} (h : ProbePlay.okEvent v) : large X O (.step (cfg 0 []) desk v : Op Y) = 0 :=
  if_pos ⟨by simp [HardenPlay.okCfg, HardenPlay.short, cfg], by simp [WebPlay.okDesk, desk], h⟩

/-- Both premises of `ProbePlay.OnCode`, whatever program makes the envelope. -/
theorem probes (X past O) : let A : Adv M (Option Bool) _ Op.Ans Bool := plays true probe
    Op.weights.Bounds A b₂ ∧
    Calls (unseen past A) (Sum.elim (fun q => if (ProbePlay.onProbe X false (fun x _ => x) O).small q then 0 else 1) fun _ => 0) 0 := by
  refine ⟨bounds _ _ _ _ (by decide), unseen_small (calls _ _ _ (le_of_eq ?_))⟩
  simp only [probe, List.map, List.sum_cons, List.sum_nil]
  rw [large_step, large_step, large_step] <;> first | rfl | simp [ProbePlay.okEvent]

/-- The same calls behind the quota, after the seed's entry has refilled. -/
def gated : List (Gated Final.Bytes) := List.map (⟨9, 1, false⟩, ·)
  [.step (cfg 0 []) desk (.load [] []), .seed (cfg 0 []) [1] ([], 5, 9), .step (cfg 0 []) desk (.visit (.check [1] [2])),
    .step (cfg 0 []) desk (.answer 0 (.ok [3]))]

theorem wait_lt {r g e s} (z : spendEntry r g e = .error (.limited s)) : s < 2 ^ 64 := by
  unfold spendEntry at z
  cases c : charge r e g.units g.now with
  | error x =>
    rw [c] at z; cases z
    have (r : Rate) (e) : (r.charge e g.units g.now).2 < 2 ^ 64 := by simp only [Rate.charge, sat]; omega
    have a := this r.1 e.1; have b := this r.2 e.2
    simp only [charge] at c
    split_ifs at c <;> cases c
    omega
  | ok n =>
    rw [c] at z
    change (if _ then _ else _ : Except Err _) = _ at z
    split_ifs at z <;> cases z
    decide

/-- Both premises of `ProbePlay.Refilled`, at any rates. -/
theorem refilled (X past O rates) : let A : Adv M (Option Bool) _ (fun q : Gated Final.Bytes => q.2.Ans) Bool := plays true gated
    Gated.weights.Bounds A b₂ ∧ Calls (unseen past ((quota rates true false).adv A))
      (Sum.elim (fun q => if (ProbePlay.onProbe X false (fun x _ => x) O).small q then 0 else 1) fun _ => 0) 0 := by
  refine ⟨bounds _ _ _ _ (by decide), unseen_small (Front.cost (v' := (large X O ·.2)) ?_ (calls _ _ _ (le_of_eq ?_)))⟩
  · rintro ⟨g, ⟨c, d, _ | _ | ⟨j, y⟩ | _ | _⟩ | _⟩ (m : Meter) <;> simp only [quota] <;> try exact (Comp.Cost.ask _).map _
    cases m.sent[j]? with
    | none => exact .pure ..
    | some x =>
      rw [Option.elim_some]
      simp only [Bool.false_eq_true, if_false]
      split_ifs
      · exact .pure ..
      split
      swap
      · exact (Comp.Cost.ask _).map _
      rename_i e z
      refine ((Comp.Cost.ask _).map _).mono ?_
      simp only [large]
      by_cases b : (ProbePlay.onProbe X false (fun x _ => x) O).small (.step c d (.answer j y))
      swap
      · rw [if_neg b]; split_ifs <;> decide
      refine (if_pos ⟨b.1, b.2.1, nofun, fun s t => ?_⟩).trans_le (Nat.zero_le _)
      cases t
      exact wait_lt z
  · simp only [gated, List.map, List.sum_cons, List.sum_nil]
    rw [large_step, large_step, large_step] <;> first | rfl | simp [ProbePlay.okEvent]
end

section
open Account Ind Classical
open Comp hiding pure
/-- Weights that depend on the input of a step and not on the account. -/
def flat {F} {Λ : Leakage F} (a : F.In → ℕ) : Obs Λ → ℕ | .step _ _ i => a i | .leak .. => 0 | _ => 2

theorem level_free {F} {Λ : Leakage F} (W : (M.E ⊕ Final.Bytes) ⊕ Obs Λ → ℕ) (h : ∀ n m, W (.inr (.leak n m)) = 0) (w f g) :
    ∀ ns, (level (M := M) w f g ns).Cost W 0
  | [] => .pure ..
  | _ :: ns => (Cost.ask _).bind' (fun _ => (Cost.ask _).bind' (fun _ => (level_free W h w f g ns).map _) (le_of_eq (h ..)))
      (le_of_eq (h ..))

/-- The exchange keeps weights: `u` on hash queries and `flat a` on calls. -/
theorem exchange (u : M.E ⊕ Final.Bytes → ℕ) (a) (x) {A : M.Adv (Swap (leakage.shown Leak)) Swap.Ans Bool} {n}
    (h : A.Cost (Sum.elim u fun | .obs q => flat (Λ := leakage.shown Leak) a q | _ => 0) n) :
    (reads (swapped x A)).Cost (Sum.elim u (Sum.elim (flat (Λ := leakage) a) fun _ => 0)) n := by
  refine (Cost.sim (w := Sum.elim u (flat (Λ := leakage.shown Leak) a)) ?_ ((Cost.sim ?_ h _).map _) _).map _
  · rintro (q | _ | _ | _ | _) s
    · exact Cost.query' (q := Sum.inl q) (n := 0) (fun _ => .pure ..) le_rfl
    · exact (Cost.ask _).bind' (fun _ => ((Cost.ask _).map _).map _) le_rfl
    · exact (Cost.ask _).map _
    · exact (Cost.ask _).bind' (fun _ => ((Cost.ask _).map _).map _) le_rfl
    · exact (Cost.ask _).map _
  · rintro (q | (⟨n, m, i⟩ | _ | _ | ⟨n, m⟩) | _ | _) s
    · exact Cost.query' (q := Sum.inl q) (n := 0) (fun _ => .pure ..) le_rfl
    all_goals simp only [Sum.elim_inr, Ind.hidden]
    · cases route x s n m; exacts [.pure .., (Cost.ask _).map _]
    · split; exacts [.pure .., (Cost.ask _).map _]
    · exact (Cost.ask _).map _
    · cases route x s n m; exacts [.pure .., (Cost.ask _).map _]
    · split; exacts [(level_free _ (fun _ _ => rfl) ..).map _, .pure ..]
    · split; exacts [.pure .., (level_free _ (fun _ _ => rfl) ..).map _]

/-- One hash query; accounts 0 and 1 are exchanged; an enrolment and a check are sent to account 0. -/
def swaps (m : Mode) : M.Adv (Swap (leakage.shown Leak)) Swap.Ans Bool :=
  .query (.inl (.inr [1])) fun _ => .query (.inr (.hide m [0, 1] (Equiv.swap 0 1))) fun _ =>
    .query (.inr (.obs (.step 0 m (cfg 0 [], desk, 1, .enrol (.inr [2]))))) fun _ =>
      .query (.inr (.obs (.step 0 m (cfg 0 [], desk, 2, .check (.inr [2]) .seen)))) fun o => .pure o.isSome

theorem swaps_cost (m w) : (swaps (M := M) (Leak := Leak) m).Cost w (w (.inl (.inr [1])) + (w (.inr (.hide m [0, 1] (Equiv.swap 0 1))) +
    (w (.inr (.obs (.step 0 m (cfg 0 [], desk, 1, .enrol (.inr [2]))))) +
      (w (.inr (.obs (.step 0 m (cfg 0 [], desk, 2, .check (.inr [2]) .seen)))) + 0)))) :=
  .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ => .pure ..

theorem swaps_bounds (m x) : Account.weights.Bounds (reads (swapped x (swaps (M := M) (Leak := Leak) m))) b₂ :=
  have c := ((exchange (fun _ => 0) (fun _ => 2) x (swaps_cost (M := M) (Leak := Leak) m _)).mono (Nat.le_succ 4)).mono_weight
    (v := wCall M (Sum.elim Account.weights.call fun _ => 0)) (by rintro (_ | (_ | _ | _ | _) | _) <;> simp [flat, Account.weights])
  have z {n} : Calls (reads (swapped x (swaps (M := M) (Leak := Leak) m))) (Sum.elim (fun _ => 0) fun _ => 0) n :=
    ((Cost.zero _).mono (Nat.zero_le _)).mono_weight (by rintro (_ | _ | _) <;> rfl)
  ⟨((exchange (Sum.elim M.cost fun _ => 1) (fun _ => 0) x (swaps_cost m _)).mono (le_of_eq rfl)).mono_weight
    (by rintro (_ | _ | _) <;> simp), z, z, c, c, Nat.one_pos⟩

/-- The premises of `AccountPlay.OnCode.swap`, and so of `obs`, in both models. -/
theorem accounts (κ m X O x) :
    (freePlain κ 0).Covers Account.weights b₂ (2 ^ 64) (reads (swapped x (swaps (M := Rom) (Leak := Option Bool) m))) ∧
    (∀ N, (qfreeOprf N κ false).Covers Account.weights b₂ (2 ^ 64) (reads (swapped x (swaps (M := Qrom N) (Leak := Option Bool) m)))) ∧
    Calls (reads (swapped x (swaps (M := M) (Leak := Option Bool) m)))
      (Sum.elim (fun q => if (AccountPlay.onPorter X O).small q then 0 else 1) fun _ => 0) 0 := by
  refine ⟨⟨swaps_bounds m x, (fits κ).1⟩, fun N => ⟨swaps_bounds m x, (fits κ).2.2 N _⟩, ?_⟩
  have e (i v) (h : AccountPlay.okEvent v) : (AccountPlay.onPorter X O).small (.step 0 m (cfg 0 [], desk, i, v)) :=
    ⟨by simp [HardenPlay.okCfg, HardenPlay.short, cfg], by simp [WebPlay.okDesk, desk], h⟩
  refine ((exchange (fun _ => 0) (fun i => if (AccountPlay.onPorter X O).small (.step 0 m i) then 0 else 1) x
    (swaps_cost m _)).mono (le_of_eq ?_)).mono_weight ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, flat]
    rw [if_pos (e _ _ (by simp [AccountPlay.okEvent, AccountPlay.okRef])), if_pos (e _ _ (by simp [AccountPlay.okEvent, AccountPlay.okRef]))]
  · rintro (_ | (_ | _ | _ | _) | _)
    exacts [le_rfl, le_rfl, (ite_le_sup ..).trans (by simp [flat]), (ite_le_sup ..).trans (by simp [flat]), le_of_eq (if_pos trivial), le_rfl]
end

end Sylvanite.Witness.PremPwBudget
