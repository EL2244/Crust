import LedgerRules.ProfileBytesNode
import LedgerRules.WordEvents
/-! Events on words under profile W, with the forgery read on the signed word itself. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist)
/-- Sw passes under au an S item of b or a message of its txid that no run signed, in either profile -/
def ForgedW (Sw : W × W → Prop) (Lg : List (W × SReq W)) (au : W) (b : Body W) : Prop :=
  ∃ y, Names o P b.toHd y ∧ Sw (au, y) ∧ ∀ p ∈ Lg, p.2.tau = none → y ≠ p.2.msg o P ∧ y ≠ msgW o P p.2
/-- Sw passes such a word under x's au, and every run that signs it was under au, agrees with b and lists x's note at value v -/
def SignedW (Sw : W × W → Prop) (Lg : List (W × SReq W)) (x : HN W) (v : U) (b : Body W) : Prop :=
  ∃ y, Names o P b.toHd y ∧ Sw (x.1.au, y) ∧ ∀ p ∈ Lg, p.2.tau = none → y = p.2.msg o P ∨ y = msgW o P p.2 →
    p.1 = x.1.au ∧ Agree o P b p.2 ∧ { x.2 with v } ∈ p.2.acts true
def RanW (D : List (Call W)) (p : W × SReq W) : Prop := Ran o P D p ∧ p.2.cells ≠ [] ∧ sigW o P p.2 ⊆ D
structure WordsW (Sw : W × W → Prop) (J : Nat) (ch : List (Blk W × List (Mt W))) (Hn : List (HN W)) (Lg : List (W × SReq W)) : Prop
    extends Words o P Hs (fun _ => True) J ch Hn Lg where
  theftW : ∀ x ∈ Hn, x.2.cm o ∈ leafs o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.hit o P Hs J g = true →
    SignedW o P Sw Lg x x.2.v b
variable {o P Hs} {F : Fam o P Hs} {Sw : W × W → Prop} {D : List (Call W)} {J : Nat} {x : HN W} {Lg : List (W × SReq W)}
  {ch : List (Blk W × List (Mt W))}
theorem Cx.ranW (c : Cx o P D) {P' Hs' chk sd q out} {Au : Auth} {N : Slot o P' Hs'} (c' : Cx o P' D) (h : ChainCircuits.sign o P' Au chk sd q = some out)
    (k : devC N.sc (Au.au o sd) q ⊆ D) (s : sigW o P q ⊆ D) : RanW o P D (Au.au o sd, q) := ⟨c.ran c' h k, sign_some c'.ok h, s⟩
theorem Signed.w {v b} (lg : ∀ p ∈ Lg, RanW o P D p) (h : Signed o P (ViaAt o P Sw D b.toHd) Lg x v b) : SignedW o P Sw Lg x v b :=
  let ⟨_, _, ⟨y, n, s, u⟩, g⟩ := h
  ⟨y, n, s, fun p m t e => let ⟨⟨⟨k, d⟩, _⟩, a, b⟩ := lg p m; g p m t (u _ ⟨⟨_, k, d⟩, a, b, t⟩ e).symm⟩
/-- one signer: approved or forged -/
theorem SignedW.or {v b} (h : SignedW o P Sw Lg x v b) : Okayed o P Lg x v b ∨ ForgedW o P Sw Lg x.1.au b :=
  let ⟨y, n, s, g⟩ := h
  Classical.or_iff_not_imp_left.2 fun u => ⟨y, n, s, fun p m t => not_or.1 fun e => u ⟨p, m, (g p m t e).1, t, (g p m t e).2⟩⟩
/-- Whole chain. -/
theorem WitS.wordsW {Hn : List (HN W)} (w : WitS F (Via o P Sw D) D ch) (hn : ∀ x ∈ Hn, x.2.pk = x.1.pk o P ∧ x.calls (F.N 0).sc J ⊆ D)
    (lg : ∀ p ∈ Lg, RanW o P D p) (hJ : P.x ch.length < J) : WordsW o P Hs Sw J ch Hn Lg := by
  have v := w.words hn (fun p m => (lg p m).1) hJ
  refine ⟨{ v with theft := fun x m l b mb g mg e => let ⟨a, b, _, d⟩ := v.theft x m l b mb g mg e; ⟨a, b, trivial, d⟩ },
    fun x m l b mb g mg e => ?_⟩
  obtain ⟨c, Z, eb, H, _⟩ := w
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (eb ▸ mb)
  obtain ⟨h, an⟩ := H.body z mz
  obtain ⟨a, ma, rfl⟩ := h.pair (cx c _) mg
  obtain ⟨s, _, n⟩ := Fam.hit c h (hn x m).1 (hn x m).2 ma e
  obtain ⟨_, _, u, mu, _, _, v, f, _⟩ := H.birth c h an s
  obtain ⟨_, a1, a2⟩ := mem_flatten.1 l
  obtain ⟨_, u', mu', _, f', v', _⟩ := H.leaf_made c (fun _ t => (hn x m).2 (mem_append_left _ (mem_append_left _ t))) a1 a2
  cases H.psi c mu mu' (f.trans ((congrArg Note.psi n :).trans f'.symm))
  exact v' ▸ v ▸ (Fam.theft c (Fam.at c h) (hn x m).1 (hn x m).2 (fun p m => (lg p m).1) ma e).w lg
theorem WitClean.wordsW {D2} {Hn : List (HN W)} (w : WitClean F (Via o P Sw D) ch D D2) (hn : ∀ x ∈ Hn, x.2.pk = x.1.pk o P ∧ x.calls (F.N 0).sc J ⊆ D)
    (lg : ∀ p ∈ Lg, RanW o P D p) (hJ : P.x ch.length < J) : WordsW o P Hs Sw J ch Hn Lg := w.elim fun _ w => w.wordsW hn lg hJ
/-- One bundle. Its own units only; no anchor, no history call. -/
theorem theft_oneW {Au} {N : Slot o P Hs} (hP : P.Ok) (num : NumInj o) {as t y} (b : BodyOk o P Hs as t y) {Ux : Type} {X : List Ux}
    (cl : Ux → List (Call W)) {B} (pk : x.2.pk = x.1.pk o P) {g} (mg : g ∈ y.1.pairs) (e : x.hit o P Hs J g = true) :
    let C := hdC o y.1.toHd ++ x.calls N.sc J ++ B; let D := C ++ X.flatMap cl
    (NC o.H (zero o) D → (∀ p ∈ Lg, RanW o P D p) ∧ ∀ f ∈ y.1.facts o P y.2.2, Ev o P Hs Au (witC N.sc.core · ⊆ D) Sw D f) →
    OrBad o.H (zero o) C X cl (∃ v, SignedW o P Sw Lg x v y.1) := by
  classical
  intro C D k
  refine orBad fun nc => ?_
  have c : Cx o P D := ⟨nc, num, hP⟩
  have hd : hdC o y.1.toHd ⊆ D := fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q))
  have h : BOk box N.dead (Via o P Sw D) D (wbOf o P (fun f => if h : ∃ w, True1 o P Hs box (Via o P Sw D) (f, w) ∧ witC N.sc.core (f, w) ⊆ D
      then some h.choose else none) y.1 y.2.2 0 0) :=
    wb_body hP b.count b.nodup b.vbal b.short hd fun f mf => by
      have g := refine_M c (fun _ _ => .rfl) (mC_sub hd) b.short (k nc).2 f mf
      refine ⟨_, dite_eq_left g, g.choose_spec.1.1, fun _ q => g.choose_spec.2 ?_, g.choose_spec.1.2⟩
      generalize g.choose = w at q; cases f <;> cases w <;> exact q
  obtain ⟨a, ma, rfl⟩ := h.pair c mg
  exact ⟨_, (Fam.theft (F := .const box N.dead hP) (J := J) c (h.at c) pk (fun _ q => mem_append_left _ (mem_append_left _ (mem_append_right _ q)))
    (fun p m => ((k nc).1 p m).1) ma e).w (k nc).1⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.WitClean.wordsW
#print axioms LedgerRules.Safe.theft_oneW
