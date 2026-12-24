import Model.SK.Chain
import Model.SK.Enc
import Model.SK.Cuts
import Model.PK.Five
set_option exponentiation.threshold 400
namespace E2E.RO
open Classical Skel Skel.Dist Skel.Prog E2E E2E.SK E2E.Fig
variable {K : Kem1}

abbrev SimR (K : Kem1) := Codec → (U : Setup) → Caps → (np nk cm : Nat) → Bool → {α : Type} → RAdv K α → Adv α
abbrev SimS (K : Kem1) := Codec → (U : Setup) → Caps → (np nk cm : Nat) → RAdv K ((Party × Nat) × Vec) → Adv (Party × Vec)
structure Hops2 (K : Kem1) (simR : SimR K) (simS : SimS K) : Prop where
  draw : StmtDraw K
  box : StmtBox K
  early : ∀ cd nk cm, StmtEarly K (boxISys K cd nk cm true false) (boxESys K cd nk cm)
  nocut : StmtNoCut K (boxESys K)
  ref : StmtRef K simR
  refS : StmtRefS K simS

/-- At most qH calls of H, qR calls of the protocol's oracle, and qM other commands, among them qA approvals of key runs and clones. -/
def RWithin {α : Type} (A : RAdv K α) (qH qR qM qA : Nat) : Prop :=
  ∀ E, Budget RCmd.isHash (A E) qH ∧ Budget RCmd.isRo (A E) qR ∧ Budget RCmd.isMsg (A E) qM ∧ Budget RCmd.isKeyed (A E) qA

section
variable (pr : RWorld K → Prop) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool)
noncomputable def rsucc {α : Type} (A : RAdv K α) (fin : Env → α → RWorld K → BP K Bool) : Rat :=
  rplay U cap c.np named pr A fin (boxSys K cd c.nk c.cm)
/-- The terms of the KEM and of the oracle. gap = true: the KEM term is the gap of one explicit program in the game with many keys
and ciphertexts. gap = false: it is one single-challenge advantage, one failure and the chance to meet the challenge for each
of nk keys and each of cm ciphertexts per party. -/
noncomputable def storeLoss (gap : Bool) {α : Type} (A : RAdv K α) (fin : Env → α → RWorld K → BP K Bool) (δ γ : Rat) (qR qM qA : Nat) :
    Rat :=
  (if gap then kemGap cd (rprog U cap c.np named pr A fin) c.nk c.cm
    else kemLoss cd (rprog U cap c.np named pr A fin) δ γ c.nk c.cm (255 * qA)) + roLoss c γ qR qM qA
end

/-- The bound on forgeries while each session is tolerated. -/
def Forges (K : Kem1) (simR : SimR K) (H : AnaL) (N : Nat) (κ a : Rat) : Prop :=
  ∀ (gap : Bool) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (δ γ : Rat), K.toKem.Good δ γ →
  ∀ qH qR qM qA : Nat, cap.blk ≤ N → c.np ≤ 2 ^ 120 → qH ≤ 2 ^ 254 + 2 ^ 252 → qM ≤ 2 ^ 82 → ∀ named (A : RAdv K _), RWithin A qH qR qM qA →
    rsucc (Borne U) cd U cap c named A (rforged (RSigned U)) ≤
      cap.kg * (κ * hard (forger (wide U cap) cap H false (simR cd U cap c.np c.nk c.cm named A) (forged (Signed (wide U cap)))) + a +
        seedLoss cap (qH + 600 * qM) (2 ^ 18 * qM)) +
      cap.run * (1 / 2 ^ 384) + storeLoss (Borne U) cd U cap c named gap A (rforged (RSigned U)) δ γ qR qM qA

theorem add_left_le {a b c x : Rat} (h : a ≤ b + x) (h' : b ≤ c) : a ≤ c + x := by grind
theorem cut_le {a b b' c w x : Rat} (h : a + w ≤ b + x) (h' : b ≤ b') (k : b' ≤ c + w) : a ≤ c + x := by grind
theorem RWithin.stop {α : Type} {A : RAdv K α} {qH qR qM qA : Nat} (h : RWithin A qH qR qM qA) :
    RWithin (fun E => stop RCmd.isHear (A E)) qH qR qM qA := fun E =>
  ⟨T.budget_stop _ (h E).1, T.budget_stop _ (h E).2.1, T.budget_stop _ (h E).2.2.1, T.budget_stop _ (h E).2.2.2⟩
attribute [local irreducible] rprog in
/-- Early tests, from the store S to the store S'. -/
theorem early_le {S S' : Sys (BQ K) (BA K)} (h : StmtEarly K S S') (cd : Codec) (pr : RWorld K → Prop) (U : Setup) (cap : Caps) (np : Nat)
    (named : Bool) {qH qR qM qA : Nat} {α : Type} (A : RAdv K α) {fin : Env → α → RWorld K → BP K Bool} (hf : OnlyH fin)
    (hA : RWithin A qH qR qM qA) : rplay U cap np named pr A fin S ≤ rplay U cap np named pr A fin S' + (256 * qM : Nat) / 2 ^ 256 :=
  env_le (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide))) fun E =>
    h _ _ ((hopFair K cd U cap np named pr α A fin hf).2 E qR qM qA (hA E).2.1 (hA E).2.2.1 (hA E).2.2.2).1
section
variable {simR : SimR K} {simS : SimS K} (H2 : Hops2 K simR simS)
include H2
attribute [local irreducible] rprog boxSys boxISys in
theorem to_cut (gap : Bool) (pr : RWorld K → Prop) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) {δ γ : Rat}
    (g : K.toKem.Good δ γ) {qH qR qM qA : Nat} {α β : Type} (A : RAdv K α) (fin : Env → α → RWorld K → BP K Bool) (hf : OnlyH fin)
    (hA : RWithin A qH qR qM qA) {A' : RAdv K β} {fin' : Env → β → RWorld K → BP K Bool}
    (hc : ∀ E, Cuts (rprog U cap c.np named pr A fin E) (rprog U cap c.np named pr A' fin' E)) :
    rsucc pr cd U cap c named A fin + (256 * qM : Nat) / 2 ^ 256 ≤
      rplay U cap c.np named pr A' fin' (boxISys K cd c.nk c.cm true false) + storeLoss pr cd U cap c named gap A fin δ γ qR qM qA := by
  have F := hopFair K cd U cap c.np named pr α A fin hf
  have f := F.1 c.nk c.cm
  unfold rsucc storeLoss rplay
  unfold rplay at f
  have n := fun E => F.2 E qR qM qA (hA E).2.1 (hA E).2.2.1 (hA E).2.2.2
  cases gap
  · rw [if_neg Bool.false_ne_true]; exact to_ideal H2.draw H2.box cd c g (rprog U cap c.np named pr A fin) _ hc n f
  · rw [if_pos rfl]; exact to_ideal_gap H2.draw H2.box cd c g (rprog U cap c.np named pr A fin) _ hc n f
attribute [local irreducible] rplay in
theorem from_cut (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) (hp : c.np ≤ 2 ^ 120) {qH qR qM qA : Nat} {α : Type}
    {A : RAdv K α} {A' : RAdv K (Option α)} {fin : Env → α → RWorld K → BP K Bool} (hf : OnlyH fin) (hA : RWithin A' qH qR qM qA)
    (hs : ∀ E, Stops (A E) (A' E)) : rplay U cap c.np named (Borne U) A' (orCut fin) (boxISys K cd c.nk c.cm true false) ≤
      rplay U cap c.np named (Borne U) A fin (boxESys K cd c.nk c.cm) + (256 * qM : Nat) / 2 ^ 256 :=
  add_left_le (early_le (H2.early cd c.nk c.cm) cd _ U cap c.np named A' (T.onlyH_orCut hf) hA)
    (H2.nocut cd U cap c.np c.nk c.cm named α A A' fin hp hs)
attribute [local irreducible] rplay rsucc storeLoss in
theorem to_store (gap : Bool) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) (hp : c.np ≤ 2 ^ 120) {δ γ : Rat}
    (g : K.toKem.Good δ γ) {qH qR qM qA : Nat} {α : Type} (A : RAdv K α) (fin : Env → α → RWorld K → BP K Bool) (hf : OnlyH fin)
    (hA : RWithin A qH qR qM qA) : rsucc (Borne U) cd U cap c named A fin ≤
      rplay U cap c.np named (Borne U) A fin (boxESys K cd c.nk c.cm) + storeLoss (Borne U) cd U cap c named gap A fin δ γ qR qM qA :=
  cut_le (to_cut H2 gap _ cd U cap c named g A fin hf hA (T.cuts_borne U cap c.np named A hf)) Rat.le_refl
    (from_cut H2 cd U cap c named hp hf hA.stop fun E => T.stops_stop (A E))
theorem forges {H : AnaL} (hH : H.Holds) {N : Nat} {κ a : Rat} (T : Tier H N κ a) : Forges K simR H N κ a :=
  fun gap cd U cap c _ _ g qH _ qM _ hn hp _ _ named A hA =>
  have R := H2.ref cd U cap c.np c.nk c.cm named hp
  add_left_le (to_store H2 gap cd U cap c named hp g A _ (onlyH_forged _) hA) (Rat.le_trans (R.1 A)
    (zero_loss hopKL T hn (by omega) (by omega) (unforgeable (wide U cap) cap hH false _ fun E => R.2.2 _ A E qH qM (hA E).1 (hA E).2.2.1)))
end

/-- B makes at most n calls of H, the solver of SelfTargetMSIS made from it at most n + 2, and the distinguisher for MLWE (distOf
runs B and the check on a table of its own) answers at most n + 3. -/
def Asks (B : Forger) (n : Nat) : Prop :=
  (∀ sb M, Budget isH (B sb M) n) ∧ (∀ sb M t, Budget (fun _ => 1) (solveOf B sb M t) (n + 2)) ∧
    ∀ sb M t, Budget (fun _ => 1) (shifted B sb M t) (n + 3)
def Calls (K : Kem1) (simR : SimR K) (simS : SimS K) (H : AnaL) : Prop :=
  ∀ (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (qH qR qM qA : Nat), c.np ≤ 2 ^ 120 →
    (∀ named (A : RAdv K _), RWithin A qH qR qM qA → Asks (forger (wide U cap) cap H false (simR cd U cap c.np c.nk c.cm named A)
      (forged (Signed (wide U cap)))) (qH + 2252341848 * qM + 5)) ∧
    (∀ A : RAdv K _, RWithin A qH qR qM qA →
      Asks (forger (wide U cap) cap H false (simS cd U cap c.np c.nk c.cm A) guessed) (qH + 2252341848 * qM + 5)) ∧
    ∀ named (A : RAdv K _), RWithin A qH qR qM qA → Asks (forger (wide U cap) cap H false
      (keyToForge (simR cd U cap c.np c.nk c.cm named A)) (forged (Signed (wide U cap)))) (qH + 2252341848 * qM + 8)
theorem asks_of {U : Setup} {cap : Caps} {H : AnaL} {α : Type} {A : Adv α} {fin : α → World → Prog VQ VA Bool} {a b n : Nat}
    (h : ∀ E j, Budget QH.isHash (simAdv E j (prog U cap false A fin E)) a ∧ Budget QH.isMsg (simAdv E j (prog U cap false A fin E)) b)
    (le : a + 1026 * b + 2 ≤ n) : Asks (forger U cap H false A fin) n :=
  have x : ∀ sb M, Budget isH (forger U cap H false A fin sb M) n := fun sb M =>
    koAll_budget _ _ _ _ _ sb M _ fun j => (koH_asks H cap.blk _ _ _ (fun E => (h E j).1) (fun E => (h E j).2) sb M).mono le
  ⟨x, fun sb M t => (solveOf_budget _ x sb M t).mono (by omega), fun sb M t => (shifted_budget _ x sb M t).mono (by omega)⟩
theorem calls {simR : SimR K} {simS : SimS K} (hR : StmtRef K simR) (hS : StmtRefS K simS) (H : AnaL) : Calls K simR simS H :=
  fun cd U cap c qH _ qM _ hp =>
  have r := fun named {α : Type} (A : RAdv K α) (hA : RWithin A qH _ qM _) E =>
    (hR cd U cap c.np c.nk c.cm named hp).2.2 α A E qH qM (hA E).1 (hA E).2.2.1
  ⟨fun n A hA => asks_of (fun E j => (hopC (wide U cap) cap false E j _ _).1 _ (r n A hA E).1 (r n A hA E).2) (by omega),
   fun A hA => asks_of (fun E j =>
      have b := (hS cd U cap c.np c.nk c.cm A hp).2 E qH qM (hA E).1 (hA E).2.2.1
      (hopC (wide U cap) cap false E j _ _).2 _ b.1 b.2) (by omega),
   fun n A hA => asks_of (fun E j =>
      have b := (hopKey hopZ (wide U cap) cap _).2 E _ _ (r n A hA E).1 (r n A hA E).2
      (hopC (wide U cap) cap false E j _ _).1 _ b.1 b.2) (by omega)⟩

/-- The program against the KEM makes at most 255 qA encapsulations and 255 qA decapsulations in all, and each adversary against
single-challenge IND-CCA asks its oracle at most 255 qA times. -/
def KemCalls (K : Kem1) : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) (pr : RWorld K → Prop) (α : Type)
    (A : RAdv K α) (fin : Env → α → RWorld K → BP K Bool) (qH qR qM qA : Nat), OnlyH fin → RWithin A qH qR qM qA →
  let T := kemProg cd (rprog U cap c.np named pr A fin)
  Budget (KemQ.isEnc K.toKem) T (255 * qA) ∧ Budget (KemQ.isDec K.toKem) T (255 * qA) ∧
    ∀ u t ek ct k, Budget (fun _ => 1) (ccaOf K.toKem c.nk c.cm T u t ek ct k) (255 * qA)
attribute [local irreducible] rprog in
theorem kemCalls (K : Kem1) : KemCalls K := fun cd U cap c named pr α A fin _ qR qM qA hf hA =>
  have d := kemProg_dec cd _ fun E =>
    ((hopFair K cd U cap c.np named pr α A fin hf).2 E qR qM qA (hA E).2.1 (hA E).2.2.1 (hA E).2.2.2).2.2.2
  ⟨kemProg_enc cd _ fun E => F.rprog_enc U cap c.np named pr A fin hf E (hA E).2.2.2, d, ccaOf_budget _ _ _ _ d⟩

end E2E.RO
