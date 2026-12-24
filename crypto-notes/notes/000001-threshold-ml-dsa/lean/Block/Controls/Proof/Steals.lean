import Block.Controls.Statement.Forges
import Block.Controls.Proof.Often
import Block.Controls.Proof.Fails
import Common.KeyOnly.Proof.Recover
import Common.Tools.Calls
/-! # Without the wide masks the thief forges -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open MoulinTracked.Signer (Kit)
open Rates (Inner kept_of test_chance inner_chance)
open IdealSigner (Oracle)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m] {g : Table} {s : Pair} {x : Keying} {α : Type} {n : ℕ}

/-! ## Key generation with masks 0 -/
def bared (x : Keying) : Keying := { x with wide := 0 }
theorem short_bared : Short (bared x) := ⟨fun _ => by simp [bared], fun _ => by simp [bared]⟩
variable (s x) in
def gotBare : Machine := fetched .init 0 false ⟨x.total s, 0, 0, 0, 0, dealt (bared x), 0⟩
theorem got_bare : (gotBare s x).got 0 false = ⟨x.total s, 0, 0, 0, 0, dealt (bared x), 0⟩ := by simp [gotBare, fetched_got]
theorem holds_bare : Holds 0 gen s (bared x) 0 (gotBare s x) :=
  ⟨by rw [got_bare]; rfl, by rw [got_bare]; rfl, fun _ => rfl, fun h => absurd rfl h, owns₀⟩
theorem dealt_bare : dealt (bared x) = ((1 - 1 / 2 : Fp) • x.M, 0) := by
  have z : ((modq 0, fun _ => ((0 : ℤ) : Fq)) : Wide Fq) = 0 := Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero)
  exact Prod.ext rfl ((congrArg _ z).trans (smul_zero _))
variable (g s x) in
/-- Party 0 keeps the key. -/
def StoresBare : Prop := Accepted (bb gen s) (tt g gen s x) ∧ Conforms (com 0) (W0 g 0 x) (Xi g 0 (bared x) 0) (dqOf 0 (conv (bared x)).1)
  fun j => if j = 0 then 0 + own g 0 gen (bared x) (gotBare s x) else 0
variable (g s x) in
def keyedBare : Machine := if StoresBare g s x then (gotBare s x).store 0 0 ⟨⟨key g s x, com 0⟩, false, 0, dqOf 0 (conv (bared x)).1⟩
  else km 0 gen (gotBare s x) (.committed :: view₅ g 0 gen s (bared x) 0)
section
variable {σ : Type} {A : Acts σ} (B : σ)
theorem start_bare : Mixes (RunOn noMasks g 0 A (Machine.init.step 0 0 (.inl cmd₀.2.2)) (Prep.empty.name caps bad 0 gen named0, s) B)
    (law₀ s) fun x r => ∃ z', True ∧ r = (((none, []), km 0 gen (gotBare s x) []), z',
      (A (.send (place 0 gen []).at (Field.load.of 0 + Field.conv.of (conv (bared x)))) B).2) := by
  have name0 : Prep.empty.name caps bad 0 gen named0 = { Prep.empty with named := update Prep.empty.named 0 (gen, named0), count := (1, 0, 0) } :=
    if_pos ⟨rfl, good0.fit, show (0 : ℕ × ℕ × ℕ) + (1, 0, 0) ≤ (1, 1, 1) by decide, trivial⟩
  refine mixes_fetch (Q := fun _ _ => True) ?_ (name0 ▸ rfl) rfl (fun _ _ _ => trivial) fun x _ u z => ?_
  · rw [name0]; simp [Prep.may, Prep.empty, bad, Task.S, com]
  · rw [deliver_lead good0 rfl, deliver_dealt good0 rfl, good0.vanish Fp, noMasks]
    dsimp only
    rw [← dealt_bare]; exact k₀ holds_bare ..
theorem last_bare (z) (p : (A (.passes (place 0 gen (view₅ g 0 gen s (bared x) 0)).at) B).1) :
    RunOn noMasks g 0 A ((km 0 gen (gotBare s x) (.committed :: view₅ g 0 gen s (bared x) 0)).keying 0 0 0 gen
      (.listed (fun j => if j = 0 then 0 + own g 0 gen (bared x) (gotBare s x) else 0) :: .committed :: view₅ g 0 gen s (bared x) 0)) z B =
    .pure (((none, if StoresBare g s x then [.key (key g s x)] else []), keyedBare g s x), z,
      (A (.passes (place 0 gen (view₅ g 0 gen s (bared x) 0)).at) B).2) := by
  refine (run_passes p).trans ((run_ora ..).trans ?_)
  unfold keyedBare
  by_cases ok : StoresBare g s x
  · refine (congrArg (RunOn _ g 0 A · z _) (if_pos ok)).trans ?_
    rw [if_pos ok, if_pos ok, show (km ..).store 0 0 _ = (gotBare s x).store 0 0 _ by simp only [km, Machine.store, set_set]; rfl]; rfl
  · refine (congrArg (RunOn _ g 0 A · z _) (if_neg ok)).trans ?_
    rw [if_neg ok, if_neg ok]; rfl
end
theorem stores_bare (hs : s ∈ Stock.key.support) (hx : x ∈ (law₀ s).support) (h : Kept (testBits s) (maskedImage (A0 g x) s x.κ)) :
    StoresBare g s x := by
  obtain ⟨χ, hM⟩ := mem_law₀ hx
  refine ⟨(accepted_iff ..).2 h, ?_⟩
  have : own g 0 gen (bared x) (gotBare s x) = listing (W0 g 0 x) (dealt (bared x)).2 := by simp [own, got_bare, Task.gen]; rfl
  simp only [zero_add, this]
  exact conforms (x := bared x) (Stock.key_short hs).1 (by rw [show (bared x).M = _ from hM]; exact add_zero _) short_bared good0

/-! ## The forgery -/
theorem law_hashing {e} (p : Prog Bytes (fun _ => Out) α) (c : Cfg e) :
    law g (hashing p : Relay e α) c = (fixed (fun y => g (.hash y)) p).map fun a => (some a, c) := by
  induction p with
  | ret a => exact (PMF.pure_map (fun a => (some a, c)) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _
theorem yields_matrix {e} (rho) (c : Cfg e) : Yields g (move (.oracle (.expandA rho)) : Relay e Mat) c (some (g (.expandA rho))) (· = c) :=
  fun _ i => by obtain rfl := (PMF.mem_support_pure_iff ..).1 i; exact ⟨rfl, rfl⟩
theorem wins_forged {c : Cfg noMasks} {m z k msg σ} (A : At c [cmd₀] [(0, 0, .key k)] 0 m .init z) :
    wins g ((capped _ caps).unanswered 4) ⟨⟨k, com 0⟩, msg, σ⟩ c =
      ind (KeyOnly.acc (fun y => g (.hash y)) ⟨k.1, g (.expandA k.1), k.2⟩ msg σ) := by
  have no (j n h new aux) : ¬ c.log.Started j n (.reshare h new aux) := fun e => by simpa using (A.started ..).1 e
  have hon {h j} (b : ¬ bad j) : (capped _ caps).Honest c.log h j := ⟨party.2 trivial, fun q => b (A.corrupt ▸ (party.1 q).1)⟩
  have few {h} {P : ℕ → Prop} (e : h.com = com 0) (hP : ∀ j, ¬ P j) : ¬ (capped _ caps).Enough c.log h P := by
    unfold Model.Enough
    rw [e]
    exact not_le.2 (bears (e := noMasks) good0 fun j p => by_contra fun b => p.elim (hP j) (· (hon b))).1
  have stay {new} : ¬ (capped _ caps).Agreed c.log true ⟨k, com 0⟩ new := fun ⟨_, a⟩ =>
    few rfl (fun j p => let ⟨n, e⟩ := party.1 p; no j n _ _ _ e) a
  have pr : (capped _ caps).Protects c.log true ⟨k, com 0⟩ := by
    refine ⟨.inr ⟨0, by simp [com], party.2 ⟨0, _, (A.started ..).2 (List.mem_singleton_self _), (A.noted ..).2 (by simp)⟩⟩, fun h r => ?_⟩
    obtain rfl : h = ⟨k, com 0⟩ := by
      induction r with
      | first => rfl
      | next _ a ih => exact absurd (ih ▸ a) stay
    exact bears good0 fun j p => by_contra fun b => p (hon b)
  have new : (capped _ caps).New c.log c.log.Answered true 4 ⟨⟨k, com 0⟩, msg, σ⟩ := fun h l => by
    obtain rfl : h = ⟨k, com 0⟩ := by
      induction l with
      | first => rfl
      | next _ a _ _ ih => exact absurd (ih ▸ a) stay
    rintro ⟨r, _, e, _⟩
    exact few rfl (fun j ⟨y, p⟩ => let ⟨n, e, _⟩ := party.1 p; by simpa using (A.started ..).1 e) e
  have v : fixed g ((upon caps (edited caps noMasks)).verify () k msg σ) =
      .pure (KeyOnly.acc (fun y => g (.hash y)) ⟨k.1, g (.expandA k.1), k.2⟩ msg σ) :=
    KeyOnly.fixed_accepts' (g := g) (h := (call <| Oracle.hash ·)) (fun _ => rfl) ..
  rw [wins, ← mean_ind_true]
  refine (congrArg (mean · ind) ((fixed_bind' ..).trans (congrArg (PMF.bind · _) ((fixed_bind' ..).trans (congrArg (PMF.bind · _) v))))).trans ?_
  rw [PMF.pure_bind]
  exact (congrArg (mean · ind) (PMF.pure_bind ..)).trans ((mean_pure ..).trans (ind_congr ⟨fun h => h.1.1, fun h => ⟨⟨h, pr⟩, new⟩⟩))
variable (g n) in
/-- The chance that the stock signer gives up under the key of the run. -/
def missed (msg : Bytes) (s : Pair) (x : Keying) : ℝ≥0∞ := fixed (fun y => g (.hash y)) (givesUp n (x.sd.rho, A0 g x) s msg) True
attribute [local irreducible] Stock.sign in
theorem steals (msg) (hs : s ∈ Stock.key.support) : mean (law₀ s) (fun x => ind (Kept (testBits s) (maskedImage (A0 g x) s x.κ))) ≤
    mean (law g (steal n msg : Relay noMasks _) (start s)) (fun r => wins g ((capped _ caps).unanswered 4)
      (r.1.getD ⟨⟨default, com 0⟩, msg, [], 0, fun _ => false⟩) r.2) + mean (law₀ s) (missed g n msg s) := by
  let first : Relay noMasks _ := do name 0 gen; keying 0 gen cmd₀.2.2 fun _ => pure 0
  let f (y : List In × Auth × Vec 5 ℤ × Key) : Relay noMasks (Forgery τ) := do
    let A ← move (.oracle (.expandA y.2.2.2.1))
    let σ ← hashing (Stock.sign call 55 n (y.2.2.2.1, A) (y.2.2.1, centred (reduceQ (tilde y.1) - A.app (modq y.2.2.1))) msg)
    pure ⟨⟨y.2.2.2, com 0⟩, msg, σ.getD ⟨[], 0, fun _ => false⟩⟩
  have mx : Mix g (law₀ s) first (start s) fun x o c => ∃ L, o = some (L, 0, dqOf 0 (conv (bared x)).1, key g s x) ∧ tilde L = tt g gen s x ∧
      (StoresBare g s x → ∃ m z, At c [cmd₀] [(0, 0, .key (key g s x))] 0 m .init z) := by
    refine (yields_name (at_start s) 0 gen).mix fun _ A => ?_
    rw [keying_eq]
    refine Mix.must ((mix_round (n := 0) (x := .inl cmd₀.2.2) (p := place 0 gen []) A (.inl nofun nofun) (owns₀ _)
      (fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => id⟩) rfl (start_bare _)).mono ?_)
    rintro x - _ _ ⟨rfl, B, z, F, -, A⟩
    simp only [Option.elim_some]
    exact yields_keying holds_bare (w' := .init) (z' := z) (l := 0) A F (fun _ _ B _ A p p' F => Must.pure ⟨rfl, B, p, p', F, A⟩)
      (fun B p => (seen_of p).2 ▸ last_bare B z (seen_of p).1) fun c' B p F A => ⟨_, rfl, rfl, fun ok => ⟨_, _, by rw [if_pos ok] at A; exact A⟩⟩
  rw [show (steal n msg : Relay noMasks _) = first >>= f from (LawfulMonad.bind_assoc ..).symm, law_bind, mean_bind]
  obtain ⟨κ, e, h⟩ := mx
  rw [e, mean_bind, ← mean_add]
  refine mean_mono _ fun x hx => ind_le fun K => ?_
  rw [← mean_add_const]
  refine le_mean _ fun ⟨o, c⟩ hr => ?_
  obtain ⟨L, rfl, hL, A⟩ := h x hx _ hr
  obtain ⟨m, z, A⟩ := A (stores_bare hs hx K)
  obtain ⟨χ, hM⟩ := mem_law₀ hx
  have sh := Stock.key_short hs
  have e₁ : dqOf 0 (conv (bared x)).1 = s.1 := (dq_eq (x := bared x) sh.1 (by rw [show (bared x).M = _ from hM]; exact add_zero _) short_bared).trans (sub_zero _)
  have e₂ : reduceQ (tt g gen s x) = image (A0 g x) s := reduceQ_maskedImage sh K.2
  have e₃ : centred (image (A0 g x) s - (A0 g x).app (modq s.1)) = s.2 := by
    rw [Common.image, add_sub_cancel_left]; exact centred_modq _ (sh.2.trans (by decide))
  have pk : (⟨(key g s x).1, A0 g x, (key g s x).2⟩ : PK) = .of (x.sd.rho, A0 g x) (image (A0 g x) s) := by rw [← e₂]; rfl
  have l : law g (f (L, 0, dqOf 0 (conv (bared x)).1, key g s x)) c = (fixed (fun y => g (.hash y))
      (Stock.sign call 55 n (x.sd.rho, A0 g x) s msg)).map fun σ => (some ⟨⟨key g s x, com 0⟩, msg, σ.getD ⟨[], 0, fun _ => false⟩⟩, c) := by
    dsimp only [f]
    rw [law_bind, show law g (move (.oracle (.expandA (key g s x).1)) : Relay noMasks Mat) c = .pure (some (A0 g x), c) from rfl, PMF.pure_bind]
    simp only [Option.elim_some]
    rw [law_bind, law_hashing, PMF.bind_map, hL, e₁, e₂, e₃]; rfl
  simp only [Option.elim_some]
  rw [l, mean_map]
  refine (KeyOnly.signs (g := fun y => g (.hash y)) (h := call) (f := fun y => g (.hash y)) (fun _ => rfl) n (x.sd.rho, A0 g x) sh sh rfl msg
    ⟨[], 0, fun _ => false⟩).trans (add_le_add (le_of_eq (mean_congr _ fun σ _ => ?_)) (le_of_eq ?_))
  · rw [← pk]; exact (wins_forged A).symm
  · rw [missed, givesUp, fixed_map, ← mean_ind_true, mean_map]

/-! ## The chances -/
/-- A key generation on true values, after which the stock signer gives up. -/
def missing (n : ℕ) (msg : Bytes) : Prog Oracle Oracle.Answer Prop := do
  let x ← sample law₁; let A ← call (Oracle.expandA x.sd.rho); let s ← sample Stock.key
  (givesUp n (x.sd.rho, A) s msg).via fun y => call (Oracle.hash y)
omit kit [NeZero kit.m] in
theorem lazy_hash (p : Prog Bytes (fun _ => Out) α) (T : (z : Oracle) → Option z.Answer) :
    lazy Oracle.law (p.via fun y => call (Oracle.hash y)) T = lazy (fun _ => unif Out) p fun y => T (.hash y) := by
  induction p generalizing T with
  | ret => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask y k ih =>
    show lazy Oracle.law (.ask (Oracle.hash y) fun v => (k v).via _) T = _
    unfold lazy
    beta_reduce
    cases h : T (.hash y) with
    | some v => exact ih v T
    | none =>
      refine congrArg (unif Out).bind (funext fun v => (ih v _).trans (congrArg _ (funext fun y' => ?_)))
      by_cases e : y' = y
      · subst e; simp
      · exact (update_of_ne (fun h => e (Oracle.hash.inj h)) ..).trans (by simp only [update, dif_neg e])
attribute [local irreducible] givesUp in
theorem missing_rare (msg) (h : ∀ rho, mean (unif Mat) (fun A => mean Stock.key fun s =>
    lazy (fun _ => unif Out) (givesUp n (rho, A) s msg) (fun _ => none) True) ≤ .ofReal (1 / 2 ^ 171)) :
    (Env.random Oracle.law).Pr (missing n msg) ≤ 1 / 2 ^ 171 := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [Env.law_random, ← mean_ind_true]
  refine (mean_bind ..).trans_le (mean_le _ fun x _ => le_trans (le_of_eq ?_) (h x.sd.rho))
  refine (mean_bind ..).trans (mean_congr _ fun A _ => (mean_bind ..).trans (mean_congr _ fun s _ => ?_))
  refine (mean_ind_true _).trans (congrArg (fun p : PMF Prop => p True) ((lazy_hash ..).trans (congrArg _ (funext fun y => update_of_ne (show Oracle.hash y ≠ .expandA x.sd.rho from nofun) ..))))
attribute [local irreducible] givesUp in
theorem missing_eq (msg) : fixed g (missing n msg) True = mean Stock.key fun s => mean (law₀ s) (missed g n msg s) := by
  have sd (s) (M : PMF Auth) : mean (Keying.law M) (missed g n msg s) = mean law₁ (missed g n msg s) := by
    simp only [Keying.law, mean_bind', mean_pure', missed, A0, mean_const]
  simp only [sd]
  rw [mean_comm, ← mean_ind_true]
  refine (mean_bind ..).trans (mean_congr _ fun x _ => (mean_bind ..).trans (mean_congr _ fun s _ => (mean_ind_true _).trans ?_))
  exact congrArg (fun p : PMF Prop => p True) (KeyOnly.fixed_via g (fun y => call (Oracle.hash y)) (fun y => g (.hash y)) (fun _ => rfl) _)
open Common.Threshold.Witness in
theorem thief_le (msg) : chance [] Trial.Kept ≤ forgeryOn (edited caps noMasks) (thief n msg) + (Env.random Oracle.law).Pr (missing n msg) := by
  let win := (capped (upon caps (edited caps noMasks)) caps).game {1, 3} ((capped _ caps).unanswered 4) (thief n msg)
  have := random_le_sum Oracle.law univ (Trial.Kept <$> trial []) (fun b : Bool => if b then win else missing n msg) fun g => by
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Threshold.Witness.Env.Pr_fixed]
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
    rw [trial_eq, missing_eq, show fixed g win True = _ from game_eq' (steal n msg) _ _, ← mean_add]
    refine mean_mono _ fun s hs => le_trans (le_of_eq ?_) (steals msg hs)
    simp only [Trial.Kept, tr, mean_const]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at this
  exact this
theorem thief_wins (msg) : chance [] Trial.Kept - 1 / 2 ^ 171 ≤ forgeryOn (edited caps noMasks) (thief (2 ^ 17) msg) :=
  sub_le_iff_le_add.2 ((thief_le msg).trans (add_le_add le_rfl (missing_rare msg (givesUp_rare · msg))))
theorem often_kept : 1 / 2 ^ 14 ≤ chance [] Trial.Kept := by
  refine of_one_le (random_le (7 * (2048 * 1)) fun g => ?_) sure.ge (by decide) ENNReal.toReal_nonneg
  rw [trial_eq]
  refine (PMF.coe_le_one ..).trans (test_chance.trans (step (chain fun s hs => ind_le fun t => ?_)))
  have : mean (law₀ s) (fun x => ind (Inner x.κ)) = mean (unif QuotientMask) fun κ => ind (Inner κ) := by
    simp only [Keying.law, mean_bind', mean_pure', mean_const, mean_unif_prod]
  refine inner_chance.trans (mul_le_mul_right ?_ _)
  rw [← this]
  exact mean_mono _ fun x _ => le_mean _ fun _ _ => le_mean _ fun _ _ => le_mean _ fun _ _ => ind_mono (kept_of hs t)

/-! ## The counts -/
theorem counts {R} (o : Move (upon caps R) → Bool) (a b : ℕ) (ha : ∀ z, (o (.oracle z)).toNat ≤ a)
    (hb : ∀ x, ¬ x.isOracle → (o x).toNat ≤ b) (msg i) : (thief (R := R) n msg i).Calls o (14 * b + a * ((2 * n + 2) * 1) + a) := by
  have bd {α β : Type} {p : Net R α} {f : α → Net R β} {m n} (h : p.run.Calls o m) (h' : ∀ x, (f x).run.Calls o n) :
      (p >>= f).run.Calls o (m + n) := Prog.Calls.bind h fun | none => trivial | some x => h' x
  have mv (x) (h : ¬ x.isOracle) : (move (R := R) x).run.Calls o b := ⟨hb x h, fun _ => trivial⟩
  have g (i n x) : (go (R := R) i n x).run.Calls o (b + 0) := bd (mv _ nofun) fun _ => trivial
  have r (i n x p) : (round (R := R) i n x p).run.Calls o (b + 0 + (b + 0)) :=
    bd (g ..) fun _ => bd (mv _ nofun) fun | some (some _) | some none | none => trivial
  have v (i n x p) : (vow (R := R) i n x p).run.Calls o (b + 0 + (b + 0 + (b + 0 + 0))) :=
    bd (g ..) fun _ => bd (bd (mv _ nofun) fun _ => trivial) fun _ => bd (g ..) fun _ => trivial
  have sg (k s) : (hashing (R := R) (Stock.sign call 55 n k s msg)).run.Calls o (a * ((2 * n + 2) * 1) + 0) :=
    Prog.Calls.bind (Prog.Calls.via (o := fun _ => true) (fun y => (Prog.Calls.call _).mono ((ha _).trans (by simp)))
      (Prog.Calls.sign (fun _ => .call_one _) ..)) fun _ => trivial
  have nm (s t) : (name (R := R) s t).run.Calls o (b + 0) := bd (mv _ nofun) fun _ => trivial
  have pu {α : Type} (x : α) : (pure x : Net R α).run.Calls o 0 := trivial
  have mx (rho) : (move (R := R) (.oracle (.expandA rho))).run.Calls o a := ⟨ha _, fun _ => trivial⟩
  have kg (s t c) : (keying (R := R) s t c fun _ => pure 0).run.Calls o (13 * b) :=
    Prog.Calls.mono (bd (r ..) fun _ => bd (r ..) fun _ => bd (v ..) fun _ => bd (pu _) fun _ => bd (r ..) fun _ => bd (v ..) fun _ =>
      bd (g ..) fun _ => pu _) (by omega)
  exact Prog.Calls.map (Prog.Calls.mono (bd (nm ..) fun _ => bd (kg ..) fun _ => bd (mx _) fun _ => bd (sg ..) fun _ => pu _) (by omega))
theorem masksNeeded : MasksNeeded := ⟨fun msg => ⟨thief_wins msg, le_trans (by have := often_kept; norm_num at this ⊢; linarith) (thief_wins msg),
  rfl, by norm_num, by norm_num, fun i => ((counts _ 1 0 (fun _ => le_rfl) (fun x h => by cases x <;> first | exact absurd rfl h | exact le_rfl) msg i).mono (by omega)).law,
  fun i => ((counts _ 0 1 (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) msg i).mono (by omega)).law, by norm_num⟩, fun _ => rfl⟩
end Block.Controls
