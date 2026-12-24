import Model.S2.Sim
import Model.S2.Count
import Model.S2.Kem
import Model.QT.One
namespace E2E.S2
open MM Fields Classical Skel Skel.Q Skel.Prog E2E.RO E2E.QM

def Calls (K : Kem1) : Prop := ∀ (R : Reg' K) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (H : AnaL) (qH q qR qM qA : Nat),
  (∀ g : Call K → Big,
    (∀ named (A : Adv2 R _), Within2 A qH q qR qM qA → QT.Solvers (forgerQ (wide U cap) cap H false (simG cd U cap c g named A)
      (forged (Signed (wide U cap)))) (qH + 327156312 * qM + 10)) ∧
    (∀ A : Adv2 R _, Within2 A qH q qR qM qA →
      QT.Solvers (forgerQ (wide U cap) cap H false (simSG cd U cap c g A) guessed) (qH + 327156312 * qM + 10)) ∧
    ∀ named (A : Adv2 R _), Within2 A qH q qR qM qA → QT.Solvers (forgerQ (wide U cap) cap H false
      (keyToForgeQ (simG cd U cap c g named A)) (forged (Signed (wide U cap)))) (qH + 327156312 * qM + 10)) ∧
  ∀ named pr (α : Type) (A : Adv2 R α) fin, OnlyH fin → Within2 A qH q qR qM qA →
    let T := kemProg2 pr cd U cap c named A fin
    Budget (KemQ.isEnc K.toKem) T (255 * qA) ∧ Budget (KemQ.isDec K.toKem) T (255 * qA) ∧
      ∀ u t ek ct k, Budget (fun _ => 1) (ccaOf K.toKem c.nk c.cm T u t ek ct k) (255 * qA)
end E2E.S2

namespace E2E.S2.Enc
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E E2E.RO E2E.SB E2E.S2 E2E.SK
variable {K : Kem1} {α β : Type}
def cE : Call K ⊕ KemQ K.toKem → Nat | .inl _ => 0 | .inr q => KemQ.isEnc K.toKem q
theorem upK_bud {P : KP K α} {n : Nat} (h : Budget (KemQ.isEnc K.toKem) P n) : Budget cE (upK P) n := by
  induction P generalizing n with
  | ret x => trivial
  | coin d f ih => exact fun b hb => ih b (h b hb)
  | ask q f ih =>
    rw [upK]
    refine ⟨h.1, fun a => ?_⟩
    cases a with
    | inl b => exact budget_fail _ _
    | inr y => exact ih y (h.2 y)
theorem rd_bud {c : Call K} {f : Big → OK K α} {n : Nat} (h : ∀ b, Budget cE (f b) n) : Budget cE (rd c f) n := by
  refine ⟨Nat.zero_le _, fun a => ?_⟩
  cases a with
  | inl b => exact h b
  | inr y => exact budget_fail _ _
theorem tags_bud {v : Nat → Bytes} {th : Y} {i : Id} {w : Wt} (l : List (Id × Nat)) {f : List Bytes → OK K α} {n : Nat}
    (h : ∀ r, Budget cE (f r) n) : Budget cE (tagsP v th i w l f) n := by
  induction l generalizing f with
  | nil => exact h []
  | cons x l ih => exact rd_bud fun a => ih fun r => h _
theorem boxJP_bud (cd : Codec) (s : ISt K) (q : BQ K) : Budget cE (boxJP cd s q) (BQ.isEnc q) := by
  cases q with
  | ro c => exact rd_bud fun _ => trivial
  | derive h c =>
    simp only [boxJP]; split
    · exact rd_bud fun _ => trivial
    · refine upK_bud ?_
      simp only [boxJ]
      split <;> first | trivial | exact fun _ _ => trivial
  | pair a b i j cx lo hi => exact rd_bud fun _ => rd_bud fun _ => trivial
  | eval h c =>
    simp only [boxJP]; split
    · exact rd_bud fun _ => trivial
    · refine upK_bud ?_
      simp only [boxJ]
      first | exact fun _ _ => trivial | (split <;> exact fun _ _ => trivial)
  | check h c n tag => exact rd_bud fun _ => trivial
  | vkey th i w l => exact tags_bud l fun _ => trivial
  | «seal» sk th i w m hs => exact rd_bud fun _ => trivial
  | sum a b => trivial
  | mention y => trivial
  | hash x => exact upK_bud (boxI_enc cd false s (.hash x))
  | ek p => exact upK_bud (boxI_enc cd false s (.ek p))
  | hedge p => exact upK_bud (boxI_enc cd false s (.hedge p))
  | enc cv tk i j p => exact upK_bud (boxI_enc cd false s (.enc cv tk i j p))
  | encTo cv tk i j e => exact upK_bud (boxI_enc cd false s (.encTo cv tk i j e))
  | dec p ct => exact upK_bud (boxI_enc cd false s (.dec p ct))
theorem recT_bud (ok : Call K → Prop) (t : Tab K) (x : Call K ⊕ KemQ K.toKem) : Budget cE (recT ok t x) (cE x) := by
  cases x with
  | inr q => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | inl c =>
    simp only [recT]; split
    · exact budget_fail _ _
    · split
      · trivial
      · exact rd_bud fun _ => trivial
theorem inL_bud (P : OP K α) : Budget cE (inL P) 0 := by
  induction P with
  | ret x => trivial
  | ask c f ih => exact rd_bud ih
  | coin d f ih => exact fun b _ => ih b
theorem close_bud {R : OReg K} (cd : Codec) {T : QP R (BQ K) (BA K) Bool} {n : Nat} (h : T.Budget BQ.isEnc 0 n) (s : ISt K) :
    Budget (KemQ.isEnc K.toKem) ((((plainK cd T (fun _ => True) [] s).den inL).via ownT []).map Prod.fst) n := by
  have a : (plainK cd T (fun _ => True) [] s).Budget cE 0 n := QP.Budget.map (QP.Budget.via _ (fun x q => by
    unfold guard; split
    · exact Budget.bind (m := 0) (Budget.bind (m := 0) (Budget.via (recT_bud _) (boxJP_bud cd x.2 q) _) fun _ => trivial) fun _ => trivial
    · exact budget_fail _ _) h _) _
  have b : Budget cE ((plainK cd T (fun _ => True) [] s).den inL) n :=
    ((inL_bud _).bind fun g => Kem.born_bud g a _).mono (by omega)
  refine (Budget.via (fun t x => ?_) b _).bind (m := 0) fun _ => trivial
  cases x with
  | inl c => exact fun _ _ => trivial
  | inr q => exact ⟨Nat.le_refl _, fun _ => trivial⟩

attribute [local irreducible] rctrl in
theorem game_enc {R : Reg' K} (pr : RWorld K → Prop) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) (A : Adv2 R α)
    (fin : Env → α → RWorld K → BP K Bool) (hf : OnlyH fin) {qH q qR qM qA : Nat} (hA : Within2 A qH q qR qM qA) (E h) :
    (gameT pr U cap c named A fin E h).Budget BQ.isEnc 0 (255 * qA) :=
  Count.lift U cap E c named _ (fun r => if pr r.2 then fin E r.1 r.2 else .ret false) rfl fun P s =>
    F.rprog_enc U cap c.np named pr (fun _ => P) fin hf E (s.budget (Nat.le_refl 0) (Count.fix_bud h (hA E).2.2.2.2))
end E2E.S2.Enc

namespace E2E.S2
open MM Fields Classical Skel Skel.Q Skel.Prog E2E.RO E2E.QM
theorem calls (K : Kem1) : Calls K := fun R cd U cap c H qH q qR qM qA =>
  have x := fun E M t => QM.calls R.toReg (wide U cap) cap H false (qH + 600 * qM) (2 ^ 18 * qM) E M t
  ⟨fun g =>
    have s := hopSimQ K R cd U cap c g
    ⟨fun named A hA E M t =>
      have b := (x E M t).1 _ (s.2.2.1 named _ A qH q qR qM qA hA)
      ⟨b.1.mono (by omega), b.2.mono (by omega)⟩,
     fun A hA E M t =>
      have b := (x E M t).2.1 _ (s.2.2.2.1 A qH q qR qM qA hA)
      ⟨b.1.mono (by omega), b.2.mono (by omega)⟩,
     fun named A hA E M t =>
      have b := (x E M t).2.2 _ (s.2.2.1 named _ A qH q qR qM qA hA)
      ⟨b.1.mono (by omega), b.2.mono (by omega)⟩⟩,
   fun named pr α A fin hf hA =>
    have d : Budget (KemQ.isDec K.toKem) (kemProg2 pr cd U cap c named A fin) (255 * qA) := fun E _ u _ =>
      Kem.close_bud cd (hopCountQ K R pr U cap c named α A fin hf qH q qR qM qA hA E u.1).2.2.2.2.2 _
    ⟨fun E _ u _ => Enc.close_bud cd (Enc.game_enc pr U cap c named A fin hf hA E u.1) _, d, ccaOf_budget _ _ _ _ d⟩⟩

end E2E.S2
