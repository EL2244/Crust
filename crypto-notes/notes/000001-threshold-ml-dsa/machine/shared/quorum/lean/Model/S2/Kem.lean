import Model.S2.Game
import Model.QM.Bridge
namespace E2E.S2.Kem
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E E2E.RO E2E.SB E2E.S2
variable {K : Kem1} {α β : Type}

section prog
variable {Q A Q' A' τ γ : Type}
theorem assoc (T : Prog Q A α) (f : α → Prog Q A β) (g : β → Prog Q A γ) : (T.bind f).bind g = T.bind fun x => (f x).bind g := by
  induction T with
  | ret x => rfl
  | ask q k ih => exact congrArg (Prog.ask q) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem viaBind (i : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (f : α → Prog Q A β) (t : τ) :
    (T.bind f).via i t = (T.via i t).bind fun r => (f r.1).via i r.2 := by
  induction T generalizing t with
  | ret x => rfl
  | ask q k ih => simp only [Prog.bind, Prog.via, assoc, ih]
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b t)
theorem viaMap (i : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (f : α → β) (t : τ) :
    (T.map f).via i t = (T.via i t).map fun r => (f r.1, r.2) := viaBind i T _ t
end prog

theorem swap (st : KStep K) (P : OK K α) (t : Tab K) (k : KS K) (F : α → Rat) :
    ((P.via ownT t).run st k).E (fun r => F r.1.1) = ((P.via (kemIn st) k).run (lazy (univ Big)) t).E fun r => F r.1.1 := by
  induction P generalizing t k with
  | ret x => simp only [Prog.via, Prog.run, E_pure]
  | coin d f ih => simp only [Prog.via, Prog.run, E_bind]; exact E_congr _ fun b => ih b t k
  | ask q f ih =>
    cases q with
    | inl c => simp only [Prog.via, ownT, kemIn, Prog.bind, Prog.run, E_bind]; exact E_congr _ fun r => ih _ r.2 k
    | inr q => simp only [Prog.via, ownT, kemIn, Prog.bind, Prog.run, E_bind]; exact E_congr _ fun r => ih _ t r.2
theorem inL_kem (st : KStep K) (k : KS K) (P : OP K α) : (inL P).via (kemIn st) k = P.map fun x => (x, k) := by
  induction P with
  | ret x => rfl
  | ask c f ih => exact congrArg (Prog.ask c) (funext ih)
  | coin d f ih => exact congrArg (Prog.coin d) (funext ih)
theorem close_val {R : OReg K} (st : KStep K) (G : QP R (Call K ⊕ KemQ K.toKem) (Big ⊕ KemA K.toKem) Bool) (k : KS K) :
    ((((G.den inL).via ownT []).map Prod.fst).run st k).E (fun r => ind r.1) = Q.val (univ Big) [] (shut st G k) := by
  rw [E_run_map]
  refine (swap st (G.den inL) [] k ind).trans ?_
  unfold Q.val shut QP.den Dist.Pr
  rw [viaBind, inL_kem, id, E_run_bind, E_run_bind, E_run_map]
  refine E_congr _ fun u => ?_
  have e := QP.born_bind_ofProg u.1 (G.via (kemIn st) (fun _ => []) k) (fun x => (.ret x.1 : OP K Bool)) R.v0
  rw [← QP.born_via]
  exact ((congrArg (fun P : OP K Bool => (P.run (lazy (univ Big)) u.2).E fun y => ind y.1) e).trans
    (E_run_map _ _ Prod.fst _ fun y => ind y.1)).symm

noncomputable def W (st : KStep K) (ok : Call K → Prop) (P : OK K α) (t : Tab K) (k : KS K) : OP K ((α × Tab K) × KS K) :=
  (P.via (recT ok) t).via (kemIn st) k
theorem W_hit {st : KStep K} {ok : Call K → Prop} {c : Call K} {t : Tab K} {b : Big} (h : ok c) (e : look t c = some b)
    (f : Big ⊕ KemA K.toKem → OK K α) (k : KS K) : W st ok (.ask (.inl c) f) t k = W st ok (f (.inl b)) t k := by
  unfold W; simp only [Prog.via, recT]; rw [if_neg (fun z => z h), e]; rfl
theorem W_new {st : KStep K} {ok : Call K → Prop} {c : Call K} {t : Tab K} (h : ok c) (e : look t c = none)
    (f : Big ⊕ KemA K.toKem → OK K α) (k : KS K) :
    W st ok (.ask (.inl c) f) t k = .ask c fun b => W st ok (f (.inl b)) ((c, b) :: t) k := by
  unfold W; simp only [Prog.via, recT]; rw [if_neg (fun z => z h), e]; rfl
def Dom (zs : List (Call K)) (t : Tab K) : Prop := ∀ e ∈ t, e.1 ∈ zs
theorem look_dom {zs : List (Call K)} {t : Tab K} (d : Dom zs t) {c : Call K} {b : Big} (e : look t c = some b) : c ∈ zs := by
  have : ∀ u : Tab K, (∀ x ∈ u, x.1 ∈ zs) → look u c = some b → c ∈ zs := fun u hu e => by
    induction u with
    | nil => cases e
    | cons x u ih =>
      obtain ⟨x1, x2⟩ := x
      simp only [look] at e
      split at e
      · rename_i z; exact z ▸ hu _ List.mem_cons_self
      · exact ih (fun y hy => hu y (List.mem_cons_of_mem _ hy)) e
  exact this _ d e
section
variable {R : OReg K} {zs : List (Call K)} (g : Call K → Big) (st : KStep K)
theorem pv_cut (P : OK K α) (t : Tab K) (k : KS K) (d : Dom zs t) {κ : (α × Tab K) × KS K → QP R (Call K) Big β}
    (c : Cov zs ((QP.ofProg (W st (fun _ => True) P t k)).bind κ)) {F F' : (α × Tab K) × KS K → Rat}
    (hF : ∀ x, Dom zs x.1.2 → Cov zs (κ x) → F x = F' x) :
    Skel.Q.pv g F (W st (fun _ => True) P t k) = Skel.Q.pv g F' (W st (· ∈ zs) P t k) := by
  induction P generalizing t k with
  | ret x => exact hF _ d c
  | coin D f ih => exact E_congr_supp fun b hb => ih b t k d (c b hb)
  | ask q f ih =>
    cases q with
    | inr q => exact E_congr_supp fun r hr => ih (.inr r.1) t r.2 d (c r hr)
    | inl x =>
      cases e : look t x with
      | some b =>
        rw [W_hit trivial e] at c
        rw [W_hit trivial e, W_hit (ok := (· ∈ zs)) (look_dom d e) e]
        exact ih _ t k d c
      | none =>
        rw [W_new trivial e] at c
        rw [W_new trivial e, W_new (ok := (· ∈ zs)) c.1 e]
        exact ih _ _ k (fun y hy => (List.mem_cons.1 hy).elim (fun z => z ▸ c.1) (d y)) (c.2 _)
variable (cd : Codec)
theorem shut_bind (P : OK K α) (κ : α → QP R (Call K ⊕ KemQ K.toKem) (Big ⊕ KemA K.toKem) β) (k : KS K) :
    shut st ((QP.ofProg P).bind κ) k = (QP.ofProg (P.via (kemIn st) k)).bind fun r => shut st (κ r.1) r.2 := by
  unfold shut QP.map
  rw [QP.via_bind, QP.via_ofProg, QP.bind_assoc]
theorem plainK_ask (ok : Call K → Prop) (q : BQ K) (f : BA K → QP R (BQ K) (BA K) Bool) (h : BH K) (s : ISt K) :
    plainK cd (.ask q f) ok h s = (QP.ofProg (guard cd (plainE ok cd) (h, s) q)).bind fun r => plainK cd (f r.1) ok r.2.1 r.2.2 :=
  QP.bind_assoc _ _ _
theorem shut_ask (ok : Call K → Prop) {q : BQ K} (f : BA K → QP R (BQ K) (BA K) Bool) {h : BH K} (hf : Fair cd h q) (s : ISt K)
    (k : KS K) : shut st (plainK cd (.ask q f) ok h s) k = (QP.ofProg (W st ok (boxJP cd s q) s.ro k)).bind fun x =>
      shut st (plainK cd (f x.1.1.1) ok ((q, x.1.1.1) :: h) { x.1.1.2 with ro := x.1.2 }) x.2 := by
  rw [plainK_ask, shut_bind]
  unfold guard plainE W
  rw [if_pos hf, viaMap, viaMap, Prog.map, Prog.map, QP.ofProg_bind, QP.ofProg_bind, QP.bind_assoc, QP.bind_assoc]
  rfl
theorem shut_unfair (ok : Call K → Prop) {q : BQ K} (f : BA K → QP R (BQ K) (BA K) Bool) {h : BH K} (hf : ¬ Fair cd h q) (s : ISt K)
    (k : KS K) (v : R.V) : ev g ind (shut st (plainK cd (.ask q f) ok h s) k) v = 0 := by
  rw [plainK_ask, shut_bind]
  unfold guard
  rw [if_neg hf]
  exact E_zero_dist _
theorem ev_cut (T : QP R (BQ K) (BA K) Bool) (h : BH K) (s : ISt K) (k : KS K) (v : R.V) (d : Dom zs s.ro)
    (c : Cov zs (shut st (plainK cd T (fun _ => True) h s) k)) :
    ev g ind (shut st (plainK cd T (fun _ => True) h s) k) v = ev g ind (shut st (plainK cd T (· ∈ zs) h s) k) v := by
  induction T generalizing h s k v with
  | ret b => rfl
  | coin D f ih => exact E_congr_supp fun b hb => ih b h s k v d (c b hb)
  | meas I f ih => exact Skel.lsum_congr fun o ho => ih o h s k _ d (c o ho)
  | qry u f ih => exact ih h s k _ d c
  | ask q f ih =>
    by_cases hf : Fair cd h q
    · rw [shut_ask st cd _ f hf] at c
      rw [shut_ask st cd _ f hf, shut_ask st cd _ f hf, ev_ofProg_bind, ev_ofProg_bind]
      exact pv_cut g st _ _ _ d c fun x dx cx => ih _ _ _ _ v dx cx
    · rw [shut_unfair g st cd _ f hf, shut_unfair g st cd _ f hf]
theorem val_mean (T : QP R (BQ K) (BA K) Bool) (s : ISt K) (hs : s.ro = []) (k : KS K) : Ev fun zs =>
    Q.val (univ Big) [] (shut st (plainK cd T (fun _ => True) [] s) k) = mean R zs (shut st (plainK cd T (· ∈ zs) [] s) k) := by
  have hY : Skel.Q.Full (univ Big) := ⟨nodup_univ, mem_univ⟩
  obtain ⟨z, _, a, _, b⟩ := exists_cov hY (shut st (plainK cd T (fun _ => True) [] s) k) []
  refine ⟨z, fun zs hn hz => ?_⟩
  rw [val_eq hY hn (fun x hx => hz x (a x hx)) _ (b.mono hz)]
  refine E_congr _ fun g => ?_
  rw [over_nil]
  exact ev_cut g st cd T [] s k _ (fun e he => by rw [hs] at he; cases he) (b.mono hz)
end

def cD : Call K ⊕ KemQ K.toKem → Nat | .inl _ => 0 | .inr q => KemQ.isDec K.toKem q
theorem upK_bud {P : KP K α} {n : Nat} (h : Budget (KemQ.isDec K.toKem) P n) : Budget cD (upK P) n := by
  induction P generalizing n with
  | ret x => trivial
  | coin d f ih => exact fun b hb => ih b (h b hb)
  | ask q f ih =>
    rw [upK]
    refine ⟨h.1, fun a => ?_⟩
    cases a with
    | inl b => exact budget_fail _ _
    | inr y => exact ih y (h.2 y)
theorem rd_bud {c : Call K} {f : Big → OK K α} {n : Nat} (h : ∀ b, Budget cD (f b) n) : Budget cD (rd c f) n := by
  refine ⟨Nat.zero_le _, fun a => ?_⟩
  cases a with
  | inl b => exact h b
  | inr y => exact budget_fail _ _
theorem tags_bud {v : Nat → Bytes} {th : Y} {i : Id} {w : Wt} (l : List (Id × Nat)) {f : List Bytes → OK K α} {n : Nat}
    (h : ∀ r, Budget cD (f r) n) : Budget cD (tagsP v th i w l f) n := by
  induction l generalizing f with
  | nil => exact h []
  | cons x l ih => exact rd_bud fun a => ih fun r => h _
theorem boxJP_bud (cd : Codec) (s : ISt K) (q : BQ K) : Budget cD (boxJP cd s q) (BQ.isDec q) := by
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
  | tell a => trivial
  | hash x => exact upK_bud (boxI_dec cd false s (.hash x))
  | ek p => exact upK_bud (boxI_dec cd false s (.ek p))
  | hedge p => exact upK_bud (boxI_dec cd false s (.hedge p))
  | enc cv tk i j p => exact upK_bud (boxI_dec cd false s (.enc cv tk i j p))
  | encTo cv tk i j e => exact upK_bud (boxI_dec cd false s (.encTo cv tk i j e))
  | dec p ct => exact upK_bud (boxI_dec cd false s (.dec p ct))
theorem recT_bud (ok : Call K → Prop) (t : Tab K) (x : Call K ⊕ KemQ K.toKem) : Budget cD (recT ok t x) (cD x) := by
  cases x with
  | inr q => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | inl c =>
    simp only [recT]; split
    · exact budget_fail _ _
    · split
      · trivial
      · exact rd_bud fun _ => trivial
theorem born_bud {X Z Q A : Type} [DecidableEq X] {R : Reg X Z} {c : Q → Nat} {cq n : Nat} (g : X → Z) {T : QP R Q A α}
    (h : T.Budget c cq n) (v : R.V) : Budget c (T.born g v) n := by
  induction T generalizing n v with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a) v⟩
  | coin d k ih => exact fun b hb => ih b (h b hb) v
  | meas I k ih => exact fun o _ => ih o (h o) _
  | qry u k ih => exact (ih h.2 _).mono (Nat.sub_le _ _)
theorem inL_bud (P : OP K α) : Budget cD (inL P) 0 := by
  induction P with
  | ret x => trivial
  | ask c f ih => exact rd_bud ih
  | coin d f ih => exact fun b _ => ih b
theorem close_bud {R : OReg K} (cd : Codec) {T : QP R (BQ K) (BA K) Bool} {n : Nat} (h : T.Budget BQ.isDec 0 n) (s : ISt K) :
    Budget (KemQ.isDec K.toKem) ((((plainK cd T (fun _ => True) [] s).den inL).via ownT []).map Prod.fst) n := by
  have a : (plainK cd T (fun _ => True) [] s).Budget cD 0 n := QP.Budget.map (QP.Budget.via _ (fun x q => by
    unfold guard; split
    · exact Budget.bind (m := 0) (Budget.bind (m := 0) (Budget.via (recT_bud _) (boxJP_bud cd x.2 q) _) fun _ => trivial) fun _ => trivial
    · exact budget_fail _ _) h _) _
  have b : Budget cD ((plainK cd T (fun _ => True) [] s).den inL) n :=
    ((inL_bud _).bind fun g => born_bud g a _).mono (by omega)
  refine (Budget.via (fun t x => ?_) b _).bind (m := 0) fun _ => trivial
  cases x with
  | inl c => exact fun _ _ => trivial
  | inr q => exact ⟨Nat.le_refl _, fun _ => trivial⟩

theorem Ev.both {C : Type} {P Q : List C → Prop} (h : Ev P) (h' : Ev Q) : Ev fun zs => P zs ∧ Q zs :=
  let ⟨a, ha⟩ := h; let ⟨b, hb⟩ := h'
  ⟨a ++ b, fun zs n s => ⟨ha zs n fun x hx => s x (List.mem_append_left _ hx), hb zs n fun x hx => s x (List.mem_append_right _ hx)⟩⟩
theorem Ev.imp {C : Type} {P Q : List C → Prop} (h : Ev P) (f : ∀ zs, P zs → Q zs) : Ev Q :=
  let ⟨a, ha⟩ := h; ⟨a, fun zs n s => f zs (ha zs n s)⟩
theorem Ev.onSupp {C ι : Type} {P : ι → List C → Prop} (h : ∀ i, Ev (P i)) (d : Dist ι) : Ev fun zs => ∀ i, d.Supp i → P i zs := by
  have l : ∀ l : List ι, Ev fun zs => ∀ i ∈ l, P i zs := fun l => by
    induction l with
    | nil => exact ⟨[], fun _ _ _ _ hi => nomatch hi⟩
    | cons a l ih => exact Ev.imp (Ev.both (h a) ih) fun zs x i hi => (List.mem_cons.1 hi).elim (fun e => e ▸ x.1) (x.2 i)
  exact Ev.imp (l (d.atoms.map Prod.fst)) fun _ x i ⟨w, hw, _⟩ => x i (List.mem_map.2 ⟨(i, w), hw, rfl⟩)

attribute [local irreducible] envLaw readAll gameT plainK Q.val mean shut in
theorem kem_val {R : Reg' K} (pr : RWorld K → Prop) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) (A : Adv2 R α)
    (fin : Env → α → RWorld K → BP K Bool) (real : Bool) : Ev fun zs =>
    ((kemProg2 pr cd U cap c named A fin).out (kemSys K.toKem c.nk c.cm real)).Pr id =
      around R fun E h τ => mean R.snd zs (plainT cd c.nk c.cm (gameT pr U cap c named A fin E h) real (· ∈ zs) [] ({ τ := τ }, {})) := by
  refine Ev.imp (Ev.onSupp (fun E => Ev.onSupp (fun u : (Bytes → Y) × Table Bytes Y =>
    val_mean (kemSys K.toKem c.nk c.cm real).step cd (gameT pr U cap c named A fin E u.1) { τ := u.2 } rfl {})
      ((readAll R.y0 R.toReg.pts).run (lazy (univ Y)) [])) envLaw) fun zs x => ?_
  have e : ((kemProg2 pr cd U cap c named A fin).out (kemSys K.toKem c.nk c.cm real)).Pr id =
      ((kemProg2 pr cd U cap c named A fin).run (kemSys K.toKem c.nk c.cm real).step {}).E fun r => ind r.1 :=
    (E_map _ _ _).trans ((E_bind _ _ _).trans (E_pure _ _))
  rw [e]
  unfold kemProg2 around
  refine (E_bind _ _ _).trans (E_congr_supp fun E hE => (E_bind _ _ _).trans (E_congr_supp fun u hu => ?_))
  exact (close_val _ _ _).trans (x E hE u hu)

end E2E.S2.Kem

namespace E2E.S2
open Skel E2E.RO
theorem hopKemQ (K : Kem1) : StmtKemQ K := fun _ pr cd U cap c named gap _ A fin δ γ G qA h =>
  Kem.Ev.imp (Kem.Ev.both (Kem.kem_val pr cd U cap c named A fin true) (Kem.kem_val pr cd U cap c named A fin false)) fun _ x => by
    rw [← x.1, ← x.2, kemQ]
    cases gap
    · rw [if_neg Bool.false_ne_true, ← Rat.add_assoc]
      exact hopKem K.toKem δ γ G c.nk c.cm (255 * qA) _ fun E _ u _ => Kem.close_bud cd (h E u.1) _
    · rw [if_pos rfl]
      generalize Dist.Pr _ id = a
      generalize Dist.Pr _ id = b
      grind

end E2E.S2
