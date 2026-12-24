import Model.S2.Game
import Model.QM.Bridge
import Model.SK.Fair
namespace E2E.S2.Real
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E E2E.RO E2E.SK.F
variable {K : Kem1} {R : OReg K} {cd : Codec} {U : Setup} {α β : Type}

section progs
variable {Q A Q' A' γ τ : Type}
theorem bind_assocP (T : Prog Q A α) (f : α → Prog Q A β) (g : β → Prog Q A γ) :
    (T.bind f).bind g = T.bind fun x => (f x).bind g := by
  induction T with
  | ret x => rfl
  | ask q k ih => exact congrArg (Prog.ask q) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem via_mapP (i : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (f : α → β) (t : τ) :
    (T.map f).via i t = (T.via i t).map fun r => (f r.1, r.2) := by
  induction T generalizing t with
  | ret x => rfl
  | ask q k ih =>
    show ((i t q).bind fun r => ((k r.1).map f).via i r.2) = ((i t q).bind fun r => (k r.1).via i r.2).bind _
    rw [bind_assocP]; exact congrArg _ (funext fun r => ih r.1 r.2)
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b t)
end progs
theorem of_map (P : OP K α) (φ : α → β) {γ : Type} (k : β → QP R (Call K) Big γ) :
    (QP.ofProg (P.map φ)).bind k = (QP.ofProg P).bind fun x => k (φ x) := by
  rw [Prog.map, QP.ofProg_bind, QP.bind_assoc]; rfl

def FBQ (cd : Codec) (U : Setup) : QP R (BQ K) (BA K) α → SK.F.BH K → Prop
  | .ret _, _ => True
  | .ask q k, h => Loc cd U h q ∧ ∀ a, SK.F.Ans h a → FBQ cd U (k a) ((q, a) :: h)
  | .coin d k, h => ∀ b, d.Supp b → FBQ cd U (k b) h
  | .meas _ k, h => ∀ o, FBQ cd U (k o) h
  | .qry _ k, h => FBQ cd U k h
theorem fbq_bind {md : Bool} {p : SK.F.BH K → α → Prop} {P : BP K α} {h e c g} (H : SK.F.FB cd U True md p P h e c g)
    {f : α → QP R (BQ K) (BA K) β} (hf : ∀ h' x, p h' x → FBQ cd U (f x) h') : FBQ cd U ((QP.ofProg P).bind f) h := by
  induction P generalizing h e c g with
  | ret x => exact hf h x H
  | ask q k ih => exact ⟨H.1 trivial, fun a ha => ih a (H.2.2 a fun _ => ha)⟩
  | coin d k ih => exact fun b hb => ih b (H b hb)
theorem fbq_of {P : BP K α} (H : Budget BQ.isCall P 0) (h : SK.F.BH K) : FBQ cd U (QP.ofProg P : QP R _ _ _) h := by
  induction P generalizing h with
  | ret x => trivial
  | ask q k ih =>
    have a := (fb_onlyH (cd := cd) (U := U) (m := True) (md := true) (h := h) H).1 trivial
    exact ⟨a, fun x _ => ih x ((H.2 x).mono (Nat.sub_le _ _)) _⟩
  | coin d k ih => exact fun b hb => ih b (H b hb) h
attribute [local irreducible] rctrl in
theorem fbq_via {cap : Caps} {E : Env} (np : Nat) (named : Bool) (T : QP R (RCmd K) (RAns K) α) {f : α × RWorld K → QP R (BQ K) (BA K) β}
    (hf : ∀ x h, FBQ cd U (f x) h) {h : SK.F.BH K} {s : RWorld K} (w : WInv True U h s) :
    FBQ cd U ((T.via (rctrl U cap E np named) (fun _ => []) s).bind f) h := by
  induction T generalizing h s with
  | ret x => exact hf _ _
  | ask q k ih =>
    show FBQ cd U (((QP.ofProg _).bind _).bind f) h
    rw [QP.bind_assoc]
    exact fbq_bind (md := true) (ok_ctrl np named w q) fun h' r w' => ih r.1 w'
  | coin d k ih => exact fun b _ => ih b w
  | meas I k ih => exact fun o => ih o w
  | qry u k ih => exact ih w

theorem all_upK {p : α → Prop} {T : KP K α} (h : All p T) : All p (upK T) := by
  induction T with
  | ret x => exact h
  | ask q k ih =>
    rw [upK]; intro a
    cases a with
    | inl b => exact All.fail _
    | inr y => exact ih y (h y)
  | coin d k ih => exact fun b => ih b (h b)
theorem all_rd {p : α → Prop} {c : Call K} {k : Big → OK K α} (h : ∀ b, All p (k b)) : All p (rd c k) := fun a => by
  cases a with
  | inl b => exact h b
  | inr y => exact All.fail _
theorem all_tags {p : α → Prop} {v th i w} (l : List (Id × Nat)) (f : List Bytes → OK K α) (H : ∀ r, All p (f r)) :
    All p (tagsP v th i w l f) := by
  induction l generalizing f with
  | nil => exact H []
  | cons x l ih => exact all_rd fun _ => ih _ fun r => H _
theorem boxP_all (cm : Nat) (s : BSt K) (h : SK.F.BH K) (hl : (makers h).length = s.vals.length) (q : BQ K) :
    All (fun r => SK.F.Ans h r.1 ∧ (makers ((q, r.1) :: h)).length = r.2.vals.length) (boxP cd cm s q) := by
  have one : ∀ v, (makers h ++ [q]).length = (s.vals ++ [v]).length := fun _ => by simp [hl]
  have nil : (makers h ++ []).length = s.vals.length := by simp [hl]
  cases q with
  | hash x => exact all_upK (box_all cm s h hl _)
  | ek p => exact all_upK (box_all cm s h hl _)
  | hedge p => exact all_upK (box_all cm s h hl _)
  | dec p ct => exact all_upK (box_all cm s h hl _)
  | mention y => exact all_upK (box_all cm s h hl _)
  | tell a => exact all_upK (box_all cm s h hl _)
  | sum a b => exact all_upK (box_all cm s h hl _)
  | ro c => exact all_rd fun _ => ⟨trivial, nil⟩
  | derive k c => exact all_rd fun _ => ⟨hl.symm, one _⟩
  | enc cv tk i j p =>
    intro a
    cases a with
    | inl b => exact All.fail _
    | inr y =>
      cases y <;> first | exact All.fail _ | skip
      dsimp only
      split
      · exact all_rd fun _ => ⟨hl.symm, one _⟩
      · split
        · exact All.fail _
        · exact all_rd fun _ => ⟨hl.symm, one _⟩
  | encTo cv tk i j e => exact all_rd fun _ => ⟨hl.symm, one _⟩
  | pair a b i j cx lo hi => exact all_rd fun _ => all_rd fun _ => ⟨hl.symm, one _⟩
  | eval k c => exact all_rd fun _ => ⟨trivial, nil⟩
  | check k c n t => exact all_rd fun _ => ⟨trivial, nil⟩
  | vkey th i w l => exact all_tags l _ fun _ => ⟨hl.symm, one _⟩
  | «seal» sk th i w x hs => exact all_rd fun _ => ⟨trivial, nil⟩

section step
variable (st : KStep K)
noncomputable def run2 (ok : Call K → Prop) (P : OK K α) (t : Tab K) (k : KS K) : OP K ((α × Tab K) × KS K) :=
  (P.via (recT ok) t).via (kemIn st) k
variable {ok : Call K → Prop} {c : Call K} {t : Tab K} {k : KS K}
theorem run2_some {b : Big} (f : Big ⊕ KemA K.toKem → OK K α) (h : ok c) (e : look t c = some b) :
    run2 st ok (.ask (.inl c) f) t k = run2 st ok (f (.inl b)) t k := by
  unfold run2; simp only [Prog.via, recT]; rw [if_neg (fun n => n h), e]; rfl
theorem run2_none (f : Big ⊕ KemA K.toKem → OK K α) (h : ok c) (e : look t c = none) :
    run2 st ok (.ask (.inl c) f) t k = .ask c fun b => run2 st ok (f (.inl b)) ((c, b) :: t) k := by
  unfold run2; simp only [Prog.via, recT]; rw [if_neg (fun n => n h), e]; rfl
theorem run2_kem (q : KemQ K.toKem) (f : Big ⊕ KemA K.toKem → OK K α) :
    run2 st ok (.ask (.inr q) f) t k = .coin (st k q) fun r => run2 st ok (f (.inr r.1)) t r.2 := rfl
def InZ (zs : List (Call K)) (t : Tab K) : Prop := ∀ e ∈ t, e.1 ∈ zs
theorem look_key {X Z : Type} [DecidableEq X] {τ : Table X Z} {x : X} {y : Z} (h : look τ x = some y) : (x, y) ∈ τ := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    obtain ⟨x', y'⟩ := e
    simp only [look] at h
    split at h
    · cases h; subst_vars; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem step_le {zs : List (Call K)} (g : Call K → Big) {p : α → Prop} (P : OK K α) (hp : All p P) (t : Tab K) (k : KS K) (hz : InZ zs t)
    {κ : (α × Tab K) × KS K → QP R (Call K) Big β} (cv : Cov zs ((QP.ofProg (run2 st (fun _ => True) P t k)).bind κ))
    {F F' : (α × Tab K) × KS K → Rat} (hF : ∀ r, p r.1.1 → InZ zs r.1.2 → Cov zs (κ r) → F r ≤ F' r) :
    Skel.Q.pv g F (run2 st (fun _ => True) P t k) ≤ Skel.Q.pv g F' (run2 st (· ∈ zs) P t k) := by
  induction P generalizing t k with
  | ret x => exact hF ((x, t), k) hp hz cv
  | coin d f ih => exact E_mono_supp fun b hb => ih b (hp b) t k hz (cv b hb)
  | ask q f ih =>
    cases q with
    | inr q => rw [run2_kem] at cv ⊢; rw [run2_kem]; exact E_mono_supp fun r hr => ih _ (hp _) t r.2 hz (cv r hr)
    | inl c =>
      cases e : look t c with
      | some b =>
        have m : c ∈ zs := hz (c, b) (look_key e)
        rw [run2_some st f trivial e] at cv ⊢
        rw [run2_some (ok := (· ∈ zs)) st f m e]
        exact ih _ (hp _) t k hz cv
      | none =>
        rw [run2_none st f trivial e] at cv ⊢
        rw [run2_none (ok := (· ∈ zs)) st f cv.1 e]
        exact ih _ (hp _) _ k (fun x hx => (List.mem_cons.1 hx).elim (fun z => z ▸ cv.1) (hz x)) (cv.2 _)
theorem shut_ask {τ : Type} (impl : τ → BQ K → OK K (BA K × τ)) (ov : τ → Tab K) (q : BQ K) (f : BA K → QP R (BQ K) (BA K) Bool)
    (x : τ) (k : KS K) : shut st (((QP.ask q f).via impl ov x).map Prod.fst) k =
      (QP.ofProg ((impl x q).via (kemIn st) k)).bind fun r => shut st (((f r.1.1).via impl ov r.1.2).map Prod.fst) r.2 := by
  show QP.bind (QP.via _ _ (QP.bind (QP.bind (QP.ofProg _) _) _) k) _ = _
  rw [QP.bind_assoc, QP.via_bind, QP.via_ofProg, QP.bind_assoc]; rfl
end step

section run
variable (nk cm : Nat)
noncomputable def uT (T : QP R (BQ K) (BA K) Bool) (s : BSt K) (k : KS K) : QP R (Call K) Big Bool :=
  shut (kemSys K.toKem nk 0 true).step ((T.via (realE (fun _ => True) cd cm) (fun s => s.ro) s).map Prod.fst) k
noncomputable abbrev kst0 (K : Kem1) (nk : Nat) : KStep K := (kemSys K.toKem nk 0 true).step
theorem uT_ask (q : BQ K) (f : BA K → QP R (BQ K) (BA K) Bool) (s : BSt K) (k : KS K) : uT (cd := cd) nk cm (.ask q f) s k =
    (QP.ofProg (run2 (kst0 K nk) (fun _ => True) (boxP cd cm s q) s.ro k)).bind fun r =>
      uT (cd := cd) nk cm (f r.1.1.1) { r.1.1.2 with ro := r.1.2 } r.2 := by
  refine (shut_ask (kst0 K nk) (realE (fun _ => True) cd cm) (fun s => s.ro) q f s k).trans ?_
  unfold realE
  rw [via_mapP, of_map]; rfl
theorem realT_ask (ok : Call K → Prop) (q : BQ K) (f : BA K → QP R (BQ K) (BA K) Bool) (h : SK.F.BH K) (s : BSt K) (k : KS K) (hf : Fair cd h q) :
    realT cd nk cm (.ask q f) ok h (s, k) = (QP.ofProg (run2 (kst0 K nk) ok (boxP cd cm s q) s.ro k)).bind fun r =>
      realT cd nk cm (f r.1.1.1) ok ((q, r.1.1.1) :: h) ({ r.1.1.2 with ro := r.1.2 }, r.2) := by
  refine (shut_ask (kst0 K nk) (S2.guard cd (realE ok cd cm)) (fun x => x.2.ro) q f (h, s) k).trans ?_
  unfold S2.guard
  rw [if_pos hf]
  unfold realE
  rw [via_mapP, via_mapP, of_map, of_map]; rfl
theorem run_le {zs : List (Call K)} (g : Call K → Big) (T : QP R (BQ K) (BA K) Bool) (h : SK.F.BH K) (s : BSt K) (k : KS K) (v : R.V)
    (H : FBQ cd U T h) (td : Tidy U h) (hl : (makers h).length = s.vals.length) (hz : InZ zs s.ro) (cv : Cov zs (uT (cd := cd) nk cm T s k)) :
    ev g ind (uT (cd := cd) nk cm T s k) v ≤ ev g ind (realT cd nk cm T (· ∈ zs) h (s, k)) v := by
  induction T generalizing h s k v with
  | ret b => exact Rat.le_refl
  | coin d f ih => exact E_mono_supp fun b hb => ih b h s k v (H b hb) td hl hz (cv b hb)
  | meas I f ih => exact Skel.lsum_le fun o ho => ih o h s k _ (H o) td hl hz (cv o ho)
  | qry u f ih => exact ih h s k _ H td hl hz cv
  | ask q f ih =>
    rw [uT_ask] at cv
    rw [uT_ask, realT_ask nk cm _ q f h s k (td.fair H.1), ev_ofProg_bind, ev_ofProg_bind]
    exact step_le _ g _ (boxP_all cm s h hl q) s.ro k hz cv fun r a b c =>
      ih r.1.1.1 ((q, r.1.1.1) :: h) { r.1.1.2 with ro := r.1.2 } r.2 v (H.2 _ a.1) (td.cons H.1 _) a.2 b c
end run
end E2E.S2.Real

namespace E2E.S2
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SK.F Real
theorem hopRealQ (K : Kem1) : StmtRealQ K := fun R pr cd U cap c named α A fin hf E h τ => by
  have hY : Skel.Q.Full (univ Big) := ⟨nodup_univ, mem_univ⟩
  obtain ⟨z, _, a, _, b⟩ := exists_cov hY (realU cd c.nk c.cm (gameT pr U cap c named A fin E h) { τ := τ }) []
  refine ⟨z, fun zs hn hs => ?_⟩
  have cv := b.mono hs
  rw [val_eq hY hn (fun x hx => hs x (a x hx)) _ cv]
  refine E_mono _ fun g => ?_
  rw [over_nil]
  refine run_le (U := U) c.nk c.cm g _ [] _ {} _ ?_ (fun _ _ x => nomatch x) rfl (fun _ x => nomatch x) cv
  refine fbq_via c.np named _ (fun x h' => fbq_of ?_ h') ⟨fun _ x => (by cases x), fun _ _ x => (by cases x), fun _ _ x => (by cases x)⟩
  split
  · exact hf E _ _
  · trivial

end E2E.S2
