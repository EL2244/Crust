import RobustTools.Witness.CertificatesRun
/-! # Witnesses for signed claims, the dispute on a key and certificates

Four holders have the points 1 to 4 modulo 5, and holder 3 is corrupt. The hash is the identity on items, so no clash exists. Under
the logged service no forgery passes. The first part plays honest accounts and disputes. The second part holds controls, in which an
honest party is named or a key of honest members opens once a rule is dropped. -/
noncomputable section
namespace RobustTools.Witness
open Finset Function Classical Common Judging Polynomial Proof.Signed Signed
open SeedEngine (Points)

deriving instance Countable for Text
namespace Signed
instance five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
/-- The points 1 to 4 modulo 5. -/
def fourPoints : Points (Fin 4) (ZMod 5) := ⟨fun l => l.val + 1, fun j l h => by
  refine IsUnit.mk0 _ ?_
  revert j l; decide⟩
abbrev Texts := Text Unit (Fin 4) (Bool ⊕ Bool) (Unit → ZMod 5) (ZMod 5) (ZMod 5) Unit
/-- A code with one reading. -/
def spell (x : Texts) : Bytes := List.replicate ((exists_injective_nat Texts).choose x) 0
theorem spell_injective : Injective spell := fun _ _ h =>
  (exists_injective_nat Texts).choose_spec (by simpa [spell] using congrArg List.length h)
/-- Summary `true` is of holder 0 and summary `false` of holder 3. Key `true` has the members 0 and 3, and key `false` the members 0 and 1. -/
abbrev four (code : Texts → Bytes) : Judging 4 1 where
  Kid := Unit
  Dg := Bool ⊕ Bool
  Rg := Unit
  Summary := Bool
  Parts := Bool
  Val := ZMod 5
  Extra := Unit
  K _ := ZMod 5
  pts _ := fourPoints
  keys := ()
  slot := 0
  prover s := if s then 0 else 3
  members d := if d then {0, 3} else {0, 1}
  read _ := id
  code := code
  corrupt := {3}
/-- The values on the true summary are 0, those on the false one are 1, and each key is 2, with points on `2 + X`. -/
def world (code) : (four code).World := ⟨fun s _ _ _ => if s then 0 else 1, fun _ l => 2 + fourPoints.x l, fun _ _ => 2⟩
theorem world_ok (code) : (world code).Ok :=
  ⟨fun s _ _ => Lies.const _ _ _ (if s then 0 else 1), fun _ => ⟨2, ⟨C 2 + X, by compute_degree, by simp, fun _ _ => by simp [world]⟩, fun _ _ => rfl⟩⟩
/-- The result of a game under the plain or the logged service. -/
abbrev result (logs : Prop) {α : Type} (p : Code blank 4 Nothing α) : PMF α := (blank.beside 4 logs Env.closed).law p

theorem first {logs code φ h n} {xs : List ((four code).Act blank)} {c s b o l} (r : Runs logs h xs (state _) (book 4) s b)
    (e : lawWith (service' 4 logs) (judgeAt φ n c) (b, ()) = .pure ((o, l), b, ())) :
    result logs (named <$> playWith φ h n (asks xs c)) = .pure o := by
  rw [result, Env.law_map, law_play r e, PMF.pure_map]
  cases o <;> rfl
theorem lift {logs code φ guard x s b s' b'} (h : Leads (J := four code) logs (parties (plainly φ)) x s b s' b')
    (no : ∀ κ l d a a', x ≠ .point κ l d a a') :
    Leads logs (guarded φ guard) x s b s' b' := by
  cases x <;> first | exact h | exact absurd rfl (no _ _ _ _ _)

theorem opening {logs} (code) {φ guard} : Leads (J := four code) logs (guarded φ guard) (.store () (world code)) (state _) (book 4)
    ⟨fun _ => some (world code), [], [], fun _ => False⟩ (book 4) := lift (store rfl (_root_.funext fun _ => @update_self _ _ (_) ..)) nofun
end Signed

/-- The setting has one corrupt holder and a code with one reading, and its world meets the premise. -/
theorem judgingMet : (four spell).Ok ∧ (world spell).Ok := ⟨⟨by decide, spell_injective⟩, world_ok _⟩

/-! ## Honest play -/

/-- Three honest holders answer on a false account of holder 3, and their signed values name it. -/
def Signed.falseAccount : (four spell).Adversary blank Nothing :=
  asks [.store () (world _), .secret 3, .value () 0 false (), .value () 1 false (), .value () 2 false ()]
    (.account () 3 (.inl false) () (fun _ _ => 1) (fun _ => ()) () {0, 1, 2} (C 1) 3)
/-- **A certificate names a cheater on an account,** under the plain and under the logged service. The scheme accepts each
signature, so the logged case is the one with content. -/
theorem accountNames (logs : Prop) :
    result logs (named <$> play (plainly id) falseAccount) = .pure (some 3) ∧ (3 : Fin 4) ∈ (four spell).corrupt := by
  refine ⟨?_, by decide⟩
  rw [← playWith_eq]
  refine first (.cons (opening _) <| .cons (lift (secret (by decide)) nofun) <|
    .cons (lift (value (by decide) rfl (passes (.inl (.inl rfl)))) nofun) <| .cons (lift (value (by decide) rfl (passes (.inl (.inl rfl)))) nofun) <|
    .cons (lift (value (by decide) rfl (passes (.inl (.inl rfl)))) nofun) .nil)
    (names_account (by decide) (by simp) (fun l hl => ⟨passes (.inr ?_), by simp⟩) (passes (.inl (.inl rfl))) (by simp))
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> simp [world]

/-- Holder 0 signs a true account, and holders 1 and 2 answer. -/
def Signed.trueAccount : (four spell).Adversary blank Nothing :=
  asks [.store () (world _), .vouch () true, .value () 1 true (), .value () 2 true ()]
    (.account () 0 (.inl true) () (fun _ _ => 0) (fun _ => ()) () {0, 1, 2} 0 0)
/-- **An honest account is played:** one signature and two answers are given, no guard falls, and the judge names nobody. -/
theorem accountClears (logs : Prop) :
    result logs ((fun y => (named y, y.2.2.length, y.2.1.fallen ())) <$> play (plainly id) trueAccount) = .pure (none, 3, False) := by
  rw [← playWith_eq, result, Env.law_map, trueAccount, law_play (o := (none, []))
    (.cons (opening _) <| .cons (lift (vouch (by decide) rfl rfl) nofun) <|
    .cons (lift (value (by decide) rfl (passes (.inr (by simp)))) nofun) <| .cons (lift (value (by decide) rfl (passes (.inr (by simp)))) nofun) .nil),
    PMF.pure_map]
  · simp [state, named]
  · rw [judgeAt, lawWith_seq, law_checks, PMF.pure_bind, lawWith_seq, lawWith_each fun l => law_checks logs l _ _ _, PMF.pure_bind,
      if_neg (by simp)]
    rfl

/-- Holder 0 claims the true value 2 and holder 3 claims 3 on their key. Three honest holders send their points. -/
def Signed.disputed (code) : List ((four code).Act blank) :=
  [.store () (world _), .secret 3, .claim () 0 true, .point () 0 true ⟨0, 2, ()⟩ ⟨3, 3, ()⟩, .point () 1 true ⟨0, 2, ()⟩ ⟨3, 3, ()⟩,
    .point () 2 true ⟨0, 2, ()⟩ ⟨3, 3, ()⟩]
theorem Signed.runs_disputed (logs code) : ∃ s b, Runs logs (guarded id strict) (disputed code) (state _) (book 4) s b ∧ 3 ∈ b.shown ∧
    ∀ l ∈ ({0, 1, 2} : Finset (Fin 4)), (l, code (.point () l (.inr true) (2 + fourPoints.x l))) ∈ b.signed := by
  have ne : (2 : ZMod 5) ≠ 3 := by decide
  refine ⟨_, _, .cons (opening _) <| .cons (lift (secret (by simp)) nofun) <|
    .cons (lift (claim (by simp) rfl) nofun) <|
    .cons (point (by simp) rfl ⟨by simp, by simp, by simp, ne, passes (.inr ?_), passes (.inl (.inl rfl))⟩) <|
    .cons (point (by simp) rfl ⟨by simp, by simp, by simp, ne, passes (.inr ?_), passes (.inl (.inl rfl))⟩) <|
    .cons (point (by simp) rfl ⟨by simp, by simp, by simp, ne, passes (.inr ?_), passes (.inl (.inl rfl))⟩) .nil,
    .inl rfl, fun l hl => ?_⟩
  iterate 3 simp [world]
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> simp [world]
/-- The certificate on this key against the claim `v` of `m`. -/
def Signed.against (code) (m : Fin 4) (v : ZMod 5) : (four code).Cert blank :=
  .key () true ⟨m, v, ()⟩ (fun l => 2 + fourPoints.x l) (fun _ => ()) {0, 1, 2} (C 2 + X) m
/-- **A dispute on a key names the member whose claim is false.** -/
theorem disputeNames (logs : Prop) : result logs (named <$> play (plainly id) (asks (disputed spell) (against spell 3 3))) = .pure (some 3) := by
  obtain ⟨s, b, r, h3, h⟩ := runs_disputed logs spell
  rw [← playWith_eq]
  exact first r (names_key (by decide) (by compute_degree) (fun l hl => ⟨passes (.inr (h l hl)), by simp⟩) (passes (.inl h3))
    (by simp only [eval_add, eval_C, eval_X]; decide))

/-! ## Controls -/

/-- **Under all rules these moves fail.** With the logged service, no adversary gets an honest party named or makes a guard fall under a
name whose world meets `Ok`. -/
theorem underRules (B : (four spell).Adversary blank Nothing) : ∀ y ∈ (result True (play (plainly id) B)).support,
    ¬ (∃ z ∈ y.1, z.1 ∉ (four spell).corrupt ∧ y.2.1.Sound z.2) ∧ ¬ ∃ κ, y.2.1.fallen κ ∧ y.2.1.Sound κ := fun y hy =>
  not_or.1 fun bad => let ⟨_, _, _, _, ne, a, a'⟩ := play_clash judgingMet.1 _ B y hy bad
    ne ((hashed B y hy _ a).trans (hashed B y hy _ a').symm)

/-- Holder 0 signs a true account, holder 1 answers 0, and holder 3 signs the value 1. -/
def Signed.twoValues : (four spell).Adversary blank Nothing :=
  asks [.store () (world _), .secret 3, .vouch () true, .value () 1 true ()]
    (.account () 0 (.inl true) () (fun l _ => if l = 3 then 1 else 0) (fun _ => ()) () {1, 3} (C 3 * X + C 4) 0)
/-- **Too few values.** A judge that takes `2 = f + 1 = 2f` values that fit names the honest holder 0, with no forgery and no clash. -/
theorem fewValuesFrame : result True (named <$> playWith id (guarded id strict) 2 twoValues) = .pure (some 0) ∧
    (0 : Fin 4) ∉ (four spell).corrupt := by
  refine ⟨first (.cons (opening _) <| .cons (lift (secret (by decide)) nofun) <|
    .cons (lift (vouch (by decide) rfl rfl) nofun) <| .cons (lift (value (by decide) rfl (passes (.inr (by simp)))) nofun) .nil)
    (names_account (by decide) (by compute_degree) (fun l hl => ?_) (passes (.inr (by simp))) ?_), by decide⟩
  · simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact ⟨passes (.inr (by simp [world])), by simp only [eval_add, eval_mul, eval_C, eval_X]; decide⟩
    · exact ⟨passes (.inl (.inl rfl)), by simp only [eval_add, eval_mul, eval_C, eval_X]; decide⟩
  · simp only [eval_add, eval_mul, eval_C, eval_X]; decide

/-- Both honest members claim the true value, and holder 2 is asked for its point. -/
def Signed.agreed : (four spell).Adversary blank Nothing :=
  asks [.store () (world _), .claim () 0 false, .claim () 1 false, .point () 2 false ⟨0, 2, ()⟩ ⟨1, 2, ()⟩] (against spell 0 0)
theorem Signed.opens {guard} (h : ∀ p p' : Prop, p → p' → guard false ⟨0, 2, ()⟩ ⟨1, 2, ()⟩ p p') :
    result True ((·.2.1.fallen ()) <$> playWith id (guarded id guard) 3 agreed) = .pure True := by
  have r := Runs.cons (J := four spell) (logs := True) (h := guarded id guard) (opening spell) <|
    .cons (lift (claim (κ := ()) (m := 0) (d := false) (by decide) rfl) nofun) <|
    .cons (lift (claim (κ := ()) (m := 1) (d := false) (by decide) rfl) nofun) <|
    .cons (point (J := four spell) (κ := ()) (l := 2) (d := false) (a := ⟨0, 2, ()⟩) (a' := ⟨1, 2, ()⟩) (by decide) rfl
      (h _ _ (passes (.inr (by simp [world]))) (passes (.inr (by simp [world]))))) .nil
  rw [result, Env.law_map, agreed, law_play r (judge_pure 3 _ _).choose_spec, PMF.pure_map]
  exact congrArg _ (eq_true (.inr ⟨rfl, by decide⟩))
/-- **One signature, or equal values.** If a holder asks for one signed claim only, or for two with no test that they differ, it sends
its point of a key whose members are both honest, with no forgery and no clash. -/
theorem looseGuardOpens :
    result True ((·.2.1.fallen ()) <$> playWith id (guarded id fun d a _ ok _ => a.m ∈ (four spell).members d ∧ ok) 3 agreed) = .pure True ∧
    result True ((·.2.1.fallen ()) <$> playWith id (guarded id fun d a b ok ok' =>
      a.m ∈ (four spell).members d ∧ b.m ∈ (four spell).members d ∧ a.m ≠ b.m ∧ ok ∧ ok') 3 agreed) = .pure True :=
  ⟨opens fun _ _ p _ => ⟨by decide, p⟩, opens fun _ _ p p' => ⟨by decide, by decide, by decide, p, p'⟩⟩

/-- Holder 0 signs a true account, and holders 1 and 2 answer on the false account of holder 3. -/
def Signed.swapped : (four spell).Adversary blank Nothing :=
  asks [.store () (world _), .secret 3, .vouch () true, .value () 1 false (), .value () 2 false ()]
    (.account () 0 (.inl true) () (fun _ _ => 1) (fun _ => ()) () {1, 2, 3} (C 1) 0)
/-- **A clash.** If both summaries have one digest, the values on the false one name the honest holder 0, with no forgery. So the term for
clashes is needed. -/
theorem clashFrames : result True (named <$> play (plainly (J := four spell) fun _ => .inl true) swapped) = .pure (some 0) := by
  rw [← playWith_eq]
  refine first (.cons (opening _) <| .cons (lift (secret (by decide)) nofun) <| .cons (lift (vouch (by decide) rfl rfl) nofun) <|
    .cons (lift (value (by decide) rfl (passes (.inl (.inl rfl)))) nofun) <|
    .cons (lift (value (by decide) rfl (passes (.inl (.inl rfl)))) nofun) .nil)
    (names_account (by decide) (by simp) (fun l hl => ⟨passes ?_, by simp⟩) (passes (.inr (by simp))) (by simp))
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> simp [world]

/-- A world in which the honest values on the true summary lie on no line: zero at its prover, and one at holders 1 and 2. -/
def Signed.crooked : (four spell).World := ⟨fun _ _ l _ => if l = 0 then 0 else 1, fun _ _ => 0, fun _ _ => 0⟩
/-- **A world that is not `Ok`.** If the honest values lie on no polynomial of degree `f`, the judge names the honest holder 0, with no forgery
and no clash. So the games must ask that the world under the name meets `Ok`. -/
theorem crookedFrames : result True (named <$> play (plainly id) (asks
    [.store () crooked, .secret 3, .vouch () true, .value () 1 true (), .value () 2 true ()]
    (.account () 0 (.inl true) () (fun _ _ => 1) (fun _ => ()) () {1, 2, 3} (C 1) 0))) = .pure (some 0) := by
  rw [← playWith_eq]
  refine first (.cons (lift (store (st' := fun _ => some crooked) rfl (_root_.funext fun _ => @update_self _ _ (_) ..)) nofun) <|
    .cons (lift (secret (by decide)) nofun) <| .cons (lift (vouch (by decide) rfl rfl) nofun) <|
    .cons (lift (value (by decide) rfl (passes (.inr (by simp)))) nofun) <|
    .cons (lift (value (by decide) rfl (passes (.inr (by simp)))) nofun) .nil)
    (names_account (by decide) (by simp) (fun l hl => ⟨passes ?_, by simp⟩) (passes (.inr (by simp))) (by simp))
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> simp [crooked] <;> rfl

/-- A code with one tag for claims and points. -/
def Signed.merged : Texts → Bytes
  | .claim κ m D v => spell (.point κ m D v)
  | x => spell x
/-- **One tag for claims and points.** The signed point of the honest member 0 passes as a claim, and the judge of the protocol names it,
with no forgery and no clash. -/
theorem oneTagFrames : result True (named <$> play (plainly id) (asks (disputed merged) (against merged 0 3))) = .pure (some 0) ∧
    (0 : Fin 4) ∉ (four merged).corrupt ∧ #(four merged).corrupt ≤ 1 := by
  obtain ⟨s, b, r, -, h⟩ := runs_disputed True merged
  refine ⟨?_, by decide, by decide⟩
  rw [← playWith_eq]
  exact first r (names_key (by decide) (by compute_degree) (fun l hl => ⟨passes (.inr (h l hl)), by simp⟩) (passes (.inr (h 0 (by decide))))
    (by simp only [eval_add, eval_C, eval_X]; decide))

end RobustTools.Witness
