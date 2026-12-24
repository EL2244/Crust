import Model.SK.Chain
import Model.SK.Enc
import Model.PK.Five
namespace E2E.RO
open Classical Skel Skel.Dist Skel.Prog E2E E2E.SK E2E.Fig
variable {K : Kem1}

abbrev SimR (K : Kem1) := Codec → (U : Setup) → Caps → (np nk cm : Nat) → Bool → {α : Type} → RAdv K α → Adv α
abbrev SimS (K : Kem1) := Codec → (U : Setup) → Caps → (np nk cm : Nat) → RAdv K ((Party × Nat) × Vec) → Adv (Party × Vec)
structure Hops2 (K : Kem1) (simR : SimR K) (simS : SimS K) : Prop where
  draw : StmtDraw K
  box : StmtBox K
  good : StmtGood K
  rl : StmtRL K
  ref : StmtRef K simR
  refS : StmtRefS K simS

/-- The premise on hits, in three forms. good: each session that opens holds a good party (specs/moulin-majority.md, section 15). few:
in each session that opens, corrupt and hit parties number less than T (same section). line: each session that opens holds a place with
one line, which both imply. -/
inductive Prem | good | few | line
def Prem.holds (m : Prem) (U : Setup) : RWorld K → Prop :=
  match m with | .good => HoldsGood U | .few => FewHits U | .line => Borne U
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
def Gives {α : Type} (A : RAdv K α) : Prop := ∀ fin, rplay U cap c.np named pr A fin (boxISys K cd c.nk c.cm true false) ≤
  rplay U cap c.np named (Borne U) A fin (boxISys K cd c.nk c.cm true false)
end

def Three (K : Kem1) (simR : SimR K) (simS : SimS K) (pr : Setup → RWorld K → Prop) (ok : {α : Type} → RAdv K α → Prop)
    (v : Forger → Rat) (H : AnaL) (N : Nat) (κ a : Rat) : Prop :=
  ∀ (gap : Bool) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (δ γ : Rat), K.toKem.Good δ γ →
  ∀ qH qR qM qA : Nat, cap.blk ≤ N → c.np ≤ 2 ^ 120 → qH ≤ 2 ^ 128 → qM ≤ 2 ^ 82 →
    (∀ named (A : RAdv K _) exc, exc = RSigned U ∨ exc = RLevel1 U ∨ (exc = RLevel4 U ∧ named = true) → ok A → RWithin A qH qR qM qA →
      rsucc (pr U) cd U cap c named A (rforged exc) ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (simR cd U cap c.np c.nk c.cm named A) (forged (Signed (wide U cap)))) + a +
          seedLoss cap (qH + 600 * qM) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (pr U) cd U cap c named gap A (rforged exc) δ γ qR qM qA) ∧
    (∀ A : RAdv K _, ok A → RWithin A qH qR qM qA →
      rsucc (pr U) cd U cap c false A rguessed ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (simS cd U cap c.np c.nk c.cm A) guessed) + a +
          seedLoss cap (qH + 600 * qM) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (pr U) cd U cap c false gap A rguessed δ γ qR qM qA) ∧
    ∀ named (A : RAdv K _), ok A → RWithin A qH qR qM qA →
      rsucc (pr U) cd U cap c named A rkeyed ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (keyToForge (simR cd U cap c.np c.nk c.cm named A))
          (forged (Signed (wide U cap)))) + a + seedLoss cap (qH + 600 * qM + 3) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (pr U) cd U cap c named gap A rkeyed δ γ qR qM qA
def Both2 (K : Kem1) (simR : SimR K) (simS : SimS K) (pr : Setup → RWorld K → Prop) (ok : {α : Type} → RAdv K α → Prop)
    (H : AnaL) (N : Nat) (κ a : Rat) : Prop := Three K simR simS pr ok succKL H N κ a ∧ Three K simR simS pr ok hard H N κ a

theorem add_left_le {a b c x : Rat} (h : a ≤ b + x) (h' : b ≤ c) : a ≤ c + x := by grind
section
variable {simR : SimR K} {simS : SimS K} (H2 : Hops2 K simR simS)
include H2
attribute [local irreducible] rprog boxSys boxISys in
theorem to_store (gap : Bool) (pr : RWorld K → Prop) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) {δ γ : Rat}
    (g : K.toKem.Good δ γ) {qH qR qM qA : Nat} {α : Type} (A : RAdv K α) (fin : Env → α → RWorld K → BP K Bool) (hf : OnlyH fin)
    (hA : RWithin A qH qR qM qA) : rsucc pr cd U cap c named A fin ≤
      rplay U cap c.np named pr A fin (boxISys K cd c.nk c.cm true false) + storeLoss pr cd U cap c named gap A fin δ γ qR qM qA := by
  have F := hopFair K cd U cap c.np named pr α A fin hf
  have f := F.1 c.nk c.cm
  unfold rsucc storeLoss rplay
  unfold rplay at f
  have n := fun E => F.2 E qR qM qA (hA E).2.1 (hA E).2.2.1 (hA E).2.2.2
  cases gap
  · rw [if_neg Bool.false_ne_true]; exact to_ideal H2.draw H2.box cd c g (rprog U cap c.np named pr A fin) n f
  · rw [if_pos rfl]; exact to_ideal_gap H2.draw H2.box cd c g (rprog U cap c.np named pr A fin) n f
theorem Prem.gives (m : Prem) (cd U cap c named) {α : Type} (A : RAdv K α) : Gives (m.holds U) cd U cap c named A := fun fin => by
  have g := H2.good cd U cap c.np c.nk c.cm named α A fin
  cases m
  · exact g.1
  · exact Rat.le_trans (g.2 _) g.1
  · exact Rat.le_refl

theorem three {pr : Setup → RWorld K → Prop} {ok : {α : Type} → RAdv K α → Prop}
    (hp : ∀ cd U cap c named {α : Type} (A : RAdv K α), ok A → Gives (pr U) cd U cap c named A)
    {v : Forger → Rat} (hv : ∀ B, succKL B ≤ v B) {H : AnaL} (hH : H.Holds) {N : Nat} {κ a : Rat} (T : Tier H N κ a) :
    Three K simR simS pr ok v H N κ a := fun gap cd U cap c _ _ g qH _ qM _ hn hp' _ _ =>
  have R := fun named => H2.ref cd U cap c.np c.nk c.cm named hp'
  have h1 : qH + 600 * qM + 3 ≤ 2 ^ 128 + 2 ^ 127 := by omega
  have h2 : 2 ^ 18 * qM ≤ 2 ^ 100 := by omega
  ⟨fun named A exc he o hA => by
    have w := fun E => (R named).2.2 _ A E qH qM (hA E).1 (hA E).2.2.1
    refine add_left_le (to_store H2 gap _ cd U cap c named g A _ (onlyH_forged exc) hA) (Rat.le_trans (hp cd U cap c named A o _)
      (Rat.le_trans ?_ (Rat.le_trans ((R named).1 A)
        (zero_loss hv T hn (by omega) h2 (unforgeable (wide U cap) cap hH false _ w).1))))
    rcases he with e | e | ⟨e, e'⟩ <;> subst e
    · exact Rat.le_refl
    · exact (H2.rl cd U cap c.np c.nk c.cm _ A).1 named
    · subst e'; exact (H2.rl cd U cap c.np c.nk c.cm _ A).2,
   fun A o hA =>
    have S := H2.refS cd U cap c.np c.nk c.cm A hp'
    have w := fun E => S.2 E qH qM (hA E).1 (hA E).2.2.1
    add_left_le (to_store H2 gap _ cd U cap c false g A _ onlyH_guessed hA) (Rat.le_trans (hp cd U cap c false A o _) (Rat.le_trans S.1
      (zero_loss hv T hn (by omega) h2
        (bounded_of hH fun _ => share_bound hops hH (wide U cap) cap _ (fun E => (w E).1) fun E => (w E).2)))),
   fun named A o hA =>
    have w := fun E => (R named).2.2 _ A E qH qM (hA E).1 (hA E).2.2.1
    add_left_le (to_store H2 gap _ cd U cap c named g A _ onlyH_keyed hA) (Rat.le_trans (hp cd U cap c named A o _)
      (Rat.le_trans ((R named).2.1 A) (zero_loss hv T hn h1 h2
        (bounded_of hH fun _ => key_bound hops hH (wide U cap) cap hopKey _ (fun E => (w E).1) fun E => (w E).2))))⟩
theorem both2 {pr : Setup → RWorld K → Prop} {ok : {α : Type} → RAdv K α → Prop}
    (hp : ∀ cd U cap c named {α : Type} (A : RAdv K α), ok A → Gives (pr U) cd U cap c named A)
    {H : AnaL} (hH : H.Holds) {N : Nat} {κ a : Rat} (T : Tier H N κ a) : Both2 K simR simS pr ok H N κ a :=
  ⟨three H2 hp (fun _ => Rat.le_refl) hH T, three H2 hp hopKL hH T⟩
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
    (h : ∀ E j, Budget Q2.isHash (simAdv E j (prog U cap false A fin E)) a ∧ Budget Q2.isMsg (simAdv E j (prog U cap false A fin E)) b)
    (le : a + 1026 * b + 2 ≤ n) : Asks (forger U cap H false A fin) n :=
  have x : ∀ sb M, Budget isH (forger U cap H false A fin sb M) n := fun sb M =>
    koAll_budget _ _ _ _ _ sb M _ fun j => (ko2_asks H cap.blk _ _ _ (fun E => (h E j).1) (fun E => (h E j).2) sb M).mono le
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
