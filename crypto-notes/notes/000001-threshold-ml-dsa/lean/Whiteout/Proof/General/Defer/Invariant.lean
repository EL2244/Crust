import Whiteout.Proof.General.Defer.Tools
/-! # Deferred nonces: the invariant -/

section
open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Deferred
variable {τ : Ty} (P : Par τ)

theorem upd2_apply {A B X : Type} (f : A → B → X) (a : A) (b : B) (x : X) (a' : A) (b' : B) :
    upd2 f a b x a' b' = if a' = a ∧ b' = b then x else f a' b' := by
  unfold upd2
  by_cases h1 : a' = a
  · subst h1; by_cases h2 : b' = b <;> simp [h2]
  · simp [h1]
abbrev Opn (τ : Ty) := τ.Pa → τ.Ct → Option τ.Z
abbrev Con (τ : Ty) := τ.Ct → τ.Pa → τ.V
def mk (t : Sd τ) (o : Opn τ) (cn : Con τ) : S2 τ := ⟨{ t.b with opn := o }, ⟨t.a.ans, cn⟩, t.sh, t.H⟩

noncomputable def X (o : Opn τ) (ans : τ.Ct → τ.Pa → Option τ.V) (cn : Con τ) (ct : τ.Ct) (j : τ.Pa) : τ.V :=
  if (ans ct j).isSome then cn ct j else (P.γ ct j).v (P.pr ((o j ct).getD 0))
def Full (b : Base τ) (ct : τ.Ct) : Prop := ∀ j ∈ P.HS ct, b.bnd j ct

def Dead (t : Sd τ) (ct : τ.Ct) : Prop :=
  ∃ j ∈ P.HS ct, t.b.bnd j ct ∧ t.b.opn j ct = none ∧ t.a.ans ct j = none

def Clause (t : Sd τ) (u : τ.Ct → τ.Z) (o : Opn τ) (cn : Con τ) (ct : τ.Ct) : Prop :=
  Dead P t ct ∨ ∑ j ∈ P.HS ct, X P o t.a.ans cn ct j =
    ∑ j ∈ P.HS ct, X P t.b.opn t.a.ans t.a.con ct j + if Full P t.b ct then 0 else P.pr (u ct)

structure Rel (t : Sd τ) (u : τ.Ct → τ.Z) (o : Opn τ) (cn : Con τ) : Prop where
  same : ∀ j ct, (o j ct).isSome = (t.b.opn j ct).isSome
  cl : ∀ ct, Clause P t u o cn ct

structure Inv (t : Sd τ) : Prop where
  bs : ∀ i ct, t.b.bnd i ct → ct.2.2 i ∈ t.b.seen ∧ t.b.fr i (ct.2.2 i) = none
  bh : ∀ i ct, t.b.bnd i ct → i ∈ P.HS ct
  ob : ∀ i ct, (t.b.opn i ct).isSome → t.b.bnd i ct ∧ t.a.ans ct i = none
  ab : ∀ i ct, (t.a.ans ct i).isSome → t.b.bnd i ct
  db : ∀ i ct, (t.df ct i).isSome → t.b.bnd i ct
  c1 : ∀ ct, t.df.cnt ct = 0 ∨ t.df.cnt ct < P.he ct
  c2 : ∀ ct, t.df.cnt ct + 1 < P.he ct → ∀ j, t.b.bnd j ct → (t.df ct j).isSome

variable {P}

lemma Rel.upd {t t' : Sd τ} {u u' : τ.Ct → τ.Z} {o o' : Opn τ} {cn cn' : Con τ} (h : Rel P t u o cn)
    (ct : τ.Ct)
    (hag : ∀ c, c ≠ ct → ∀ j, t'.b.opn j c = t.b.opn j c ∧ t'.a.ans c j = t.a.ans c j ∧
      t'.a.con c j = t.a.con c j ∧ (t'.b.bnd j c = t.b.bnd j c) ∧ o' j c = o j c ∧ cn' c j = cn c j)
    (hu : ∀ c, c ≠ ct → u' c = u c) (hs : ∀ j, (o' j ct).isSome = (t'.b.opn j ct).isSome)
    (hc : Clause P t' u' o' cn' ct) : Rel P t' u' o' cn' := by
  refine ⟨fun j c => ?_, fun c => ?_⟩
  · by_cases e : c = ct
    · subst e; exact hs j
    · rw [(hag c e j).1, (hag c e j).2.2.2.2.1]; exact h.same j c
  · by_cases e : c = ct
    · subst e; exact hc
    · have a := hag c e
      rcases h.cl c with ⟨j, hj, h1, h2, h3⟩ | h1
      · exact Or.inl ⟨j, hj, (a j).2.2.2.1 ▸ h1, (a j).1 ▸ h2, (a j).2.1 ▸ h3⟩
      · right
        have e1 : ∀ j, X P o' t'.a.ans cn' c j = X P o t.a.ans cn c j := fun j => by
          simp only [X, (a j).2.1, (a j).2.2.2.2.1, (a j).2.2.2.2.2]
        have e2 : ∀ j, X P t'.b.opn t'.a.ans t'.a.con c j = X P t.b.opn t.a.ans t.a.con c j := fun j => by
          simp only [X, (a j).2.1, (a j).1, (a j).2.2.1]
        have e3 : Full P t'.b c ↔ Full P t.b c := by simp only [Full, (a _).2.2.2.1]
        simp only [e1, e2, e3, hu c e]; exact h1

lemma Rel.frame {t t' : Sd τ} {u : τ.Ct → τ.Z} {o : Opn τ} {cn : Con τ} (h : Rel P t u o cn)
    (h1 : t'.b.opn = t.b.opn) (h2 : t'.a = t.a) (h3 : t'.b.bnd = t.b.bnd) : Rel P t' u o cn := by
  refine ⟨fun j c => h1 ▸ h.same j c, fun c => ?_⟩
  have := h.cl c
  have e3 : Full P t'.b c ↔ Full P t.b c := by simp only [Full, h3]
  simp only [Clause, Dead, e3, h1, h2, h3] at this ⊢
  exact this

lemma Inv.frame {t t' : Sd τ} (h : Inv P t) (h1 : t'.b.opn = t.b.opn) (h2 : t'.a = t.a)
    (h3 : t'.b.bnd = t.b.bnd) (h4 : t'.df = t.df) (h5 : t.b.seen ⊆ t'.b.seen)
    (h6 : ∀ i cm, cm ∈ t.b.seen → t'.b.fr i cm = t.b.fr i cm) : Inv P t' := by
  refine ⟨fun i ct hb => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h3] at hb
    exact ⟨h5 (h.bs i ct hb).1, (h6 _ _ (h.bs i ct hb).1).trans (h.bs i ct hb).2⟩
  · rw [h3]; exact h.bh
  · rw [h1, h2, h3]; exact h.ob
  · rw [h2, h3]; exact h.ab
  · rw [h3, h4]; exact h.db
  · rw [h4]; exact h.c1
  · rw [h3, h4]; exact h.c2

lemma sum_bump {A : Finset τ.Pa} {i : τ.Pa} (hi : i ∈ A) {f f' : τ.Pa → τ.V} {x : τ.V}
    (h : ∀ j, j ≠ i → f' j = f j) (hx : f' i = f i + x) : ∑ j ∈ A, f' j = ∑ j ∈ A, f j + x := by
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ f hi, hx,
    Finset.sum_congr rfl fun j hj => h j (Finset.ne_of_mem_erase hj)]
  abel

lemma Rel.kill {t t' : Sd τ} {u : τ.Ct → τ.Z} {o : Opn τ} {cn : Con τ} (h : Rel P t u o cn)
    (I : Inv P t) {i : τ.Pa} {ct : τ.Ct} (hi : (t.b.opn i ct).isSome)
    (h1 : t'.b.opn = upd2 t.b.opn i ct none) (h2 : t'.a = t.a) (h3 : t'.b.bnd = t.b.bnd) :
    Rel P t' u (upd2 o i ct none) cn := by
  refine h.upd ct (fun c e j => by simp [h1, h2, h3, upd2_apply, e]) (fun _ _ => rfl) (fun j => ?_) ?_
  · rw [h1, upd2_apply, upd2_apply]; split_ifs; · rfl
    exact h.same j ct
  · exact Or.inl ⟨i, I.bh i ct (I.ob i ct hi).1, h3 ▸ (I.ob i ct hi).1, by simp [h1, upd2_apply],
      h2 ▸ (I.ob i ct hi).2⟩

lemma Inv.close {t t' : Sd τ} (I : Inv P t) {i : τ.Pa} {ct : τ.Ct} (hi : (t.b.opn i ct).isSome)
    (h1 : t'.b.opn = upd2 t.b.opn i ct none)
    (h2 : t'.a.ans = t.a.ans ∨ ∃ v, t'.a.ans = upd2 t.a.ans ct i (some v))
    (h3 : t'.b.bnd = t.b.bnd) (h4 : t'.df = t.df) (h5 : t'.b.seen = t.b.seen) (h6 : t'.b.fr = t.b.fr) :
    Inv P t' := by
  refine ⟨?_, ?_, fun j c hj => ?_, fun j c hj => ?_, ?_, ?_, ?_⟩
  · rw [h3, h5, h6]; exact I.bs
  · rw [h3]; exact I.bh
  · rw [h1, upd2_apply] at hj
    split_ifs at hj with e
    · simp at hj
    · rw [h3]; refine ⟨(I.ob j c hj).1, ?_⟩
      rcases h2 with h2 | ⟨v, h2⟩
      · rw [h2]; exact (I.ob j c hj).2
      · rw [h2, upd2_apply, if_neg (fun x => e ⟨x.2, x.1⟩)]; exact (I.ob j c hj).2
  · rw [h3]
    rcases h2 with h2 | ⟨v, h2⟩
    · rw [h2] at hj; exact I.ab j c hj
    · rw [h2, upd2_apply] at hj
      split_ifs at hj with e
      · obtain ⟨rfl, rfl⟩ := e; exact (I.ob _ _ hi).1
      · exact I.ab j c hj
  · rw [h3, h4]; exact I.db
  · rw [h4]; exact I.c1
  · rw [h3, h4]; exact I.c2

lemma Rel.answer {t t' : Sd τ} {u : τ.Ct → τ.Z} {o : Opn τ} {cn : Con τ} (h : Rel P t u o cn)
    (I : Inv P t) {i : τ.Pa} {ct : τ.Ct} {r r2 : τ.Z} (hr : t.b.opn i ct = some r) (hr2 : o i ct = some r2)
    (c : τ.Ch) (v : τ.V) (h1 : t'.b.opn = upd2 t.b.opn i ct none)
    (h2 : t'.a = t.a.put ct i (P.con t.sh ct i r c) v) (h3 : t'.b.bnd = t.b.bnd) :
    Rel P t' u (upd2 o i ct none) (upd2 cn ct i (P.con t.sh ct i r2 c)) := by
  have hi := I.ob i ct (by simp [hr])
  refine h.upd ct (fun c e j => by simp [h1, h2, h3, Ans.put, upd2_apply, e]) (fun _ _ => rfl)
    (fun j => ?_) ?_
  · rw [h1, upd2_apply, upd2_apply]; split_ifs; · rfl
    exact h.same j ct
  · rcases h.cl ct with ⟨j, hj, a1, a2, a3⟩ | a
    · have e : j ≠ i := by rintro rfl; simp [hr] at a2
      exact Or.inl ⟨j, hj, h3 ▸ a1, by simp [h1, upd2_apply, a2], by simp [h2, Ans.put, upd2_apply, e, a3]⟩
    · right
      have e3 : Full P t'.b ct ↔ Full P t.b ct := by simp only [Full, h3]
      rw [sum_bump (I.bh i ct hi.1) (f := X P o t.a.ans cn ct)
          (x := P.cV c (P.lam ct.2.1 i • t.sh i) + P.kmask ct i)
          (fun j e => by simp [X, h2, Ans.put, upd2_apply, e])
          (by simp [X, h2, Ans.put, upd2_apply, hi.2, hr2, Par.con, add_assoc]),
        sum_bump (I.bh i ct hi.1) (f := X P t.b.opn t.a.ans t.a.con ct)
          (f' := X P t'.b.opn t'.a.ans t'.a.con ct)
          (x := P.cV c (P.lam ct.2.1 i • t.sh i) + P.kmask ct i)
          (fun j e => by simp [X, h1, h2, Ans.put, upd2_apply, e])
          (by simp [X, h2, Ans.put, upd2_apply, hi.2, hr, Par.con, add_assoc]), a]
      simp only [e3]; abel

lemma Rel.answer_eq {t : Sd τ} {u : τ.Ct → τ.Z} {o : Opn τ} {cn : Con τ} (h : Rel P t u o cn)
    (I : Inv P t) {i : τ.Pa} {ct : τ.Ct} {r r2 : τ.Z} (hr : t.b.opn i ct = some r) (hr2 : o i ct = some r2)
    (c : τ.Ch) : (Ans.mk t.a.ans cn).answer P ct i (P.con t.sh ct i r2 c) =
      t.a.answer P ct i (P.con t.sh ct i r c) := by
  have hi := I.ob i ct (by simp [hr])
  unfold Ans.answer
  have e : (Ans.mk t.a.ans cn).last P ct i ↔ t.a.last P ct i := Iff.rfl
  by_cases hl : t.a.last P ct i
  · rw [if_pos hl, if_pos (e.2 hl)]
    congr 1
    have hF : Full P t.b ct := fun j hj => by
      by_cases e : j = i
      · subst e; exact hi.1
      · exact I.ab j ct (hl j hj e)
    rcases h.cl ct with ⟨j, hj, a1, a2, a3⟩ | a
    · by_cases e : j = i
      · subst e; simp [hr] at a2
      · have := hl j hj e; simp [a3] at this
    · have hH := I.bh i ct hi.1
      rw [if_pos hF, add_zero, ← Finset.add_sum_erase _ _ hH, ← Finset.add_sum_erase _ _ hH] at a
      have s1 : ∀ (o' : Opn τ) (cn' : Con τ), ∑ j ∈ (P.HS ct).erase i, X P o' t.a.ans cn' ct j =
          ∑ j ∈ (P.HS ct).erase i, cn' ct j := fun o' cn' => Finset.sum_congr rfl fun j hj => by
        simp [X, hl j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)]
      rw [s1, s1] at a
      simp only [X, hi.2, hr, hr2, Option.isSome_none, Option.getD_some, Bool.false_eq_true, if_false] at a
      simp only [Ans.total, Finset.sum_sub_distrib, Par.con]
      have g : ∀ a1 a2 b1 b2 k1 k2 w : τ.V, a1 + b1 = a2 + b2 →
          a1 + k1 + k2 + (b1 - w) = a2 + k1 + k2 + (b2 - w) := fun a1 a2 b1 b2 k1 k2 w e => by
        rw [show a1 + k1 + k2 + (b1 - w) = (a1 + b1) + k1 + k2 - w by abel, e]; abel
      exact g _ _ _ _ _ _ _ a
  · rw [if_neg hl, if_neg (fun x => hl (e.1 x))]

lemma Inv.unbound {t : Sd τ} (I : Inv P t) {i : τ.Pa} {ct : τ.Ct} (h : t.b.can2 P i ct) :
    i ∈ P.HS ct ∧ ¬ t.b.bnd i ct ∧ t.b.opn i ct = none ∧ t.a.ans ct i = none ∧ t.df ct i = none := by
  have nb : ¬ t.b.bnd i ct := fun hb => by have := (I.bs i ct hb).2; rw [h.1] at this; simp at this
  refine ⟨Finset.mem_sdiff.2 ⟨h.2.2.1, h.2.1⟩, nb, ?_, ?_, ?_⟩
  · by_contra e; exact nb (I.ob i ct (Option.isSome_iff_ne_none.2 e)).1
  · by_contra e; exact nb (I.ab i ct (Option.isSome_iff_ne_none.2 e))
  · by_contra e; exact nb (I.db i ct (Option.isSome_iff_ne_none.2 e))

lemma Rel.bind {t t' : Sd τ} {u u' : τ.Ct → τ.Z} {o : Opn τ} {cn : Con τ} (h : Rel P t u o cn)
    (I : Inv P t) {i : τ.Pa} {ct : τ.Ct} (hc : t.b.can2 P i ct) (r r2 : τ.Z)
    (h1 : t'.b.opn = upd2 t.b.opn i ct (some r)) (h2 : t'.a = t.a)
    (h3 : t'.b.bnd = upd2 t.b.bnd i ct True) (hu : ∀ c, c ≠ ct → u' c = u c)
    (hsum : P.pr (u ct) + (P.γ ct i).v (P.pr r2) =
      (P.γ ct i).v (P.pr r) + if Full P t'.b ct then 0 else P.pr (u' ct)) :
    Rel P t' u' (upd2 o i ct (some r2)) cn := by
  obtain ⟨hH, nb, no, na, -⟩ := I.unbound hc
  have no2 : o i ct = none := by have := h.same i ct; rw [no] at this; simpa using this
  refine h.upd ct (fun c e j => by simp [h1, h2, h3, upd2_apply, e]) hu (fun j => ?_) ?_
  · rw [h1, upd2_apply, upd2_apply]; split_ifs; · rfl
    exact h.same j ct
  · rcases h.cl ct with ⟨j, hj, a1, a2, a3⟩ | a
    · have e : j ≠ i := by rintro rfl; exact nb a1
      exact Or.inl ⟨j, hj, by simp [h3, upd2_apply, a1], by simp [h1, upd2_apply, a2, e], h2 ▸ a3⟩
    · right
      rw [if_neg (fun hF => nb (hF i hH))] at a
      rw [sum_bump hH (f := X P o t.a.ans cn ct) (x := (P.γ ct i).v (P.pr r2))
          (fun j e => by simp [X, h2, upd2_apply, e]) (by simp [X, h2, upd2_apply, na, no2]),
        sum_bump hH (f := X P t.b.opn t.a.ans t.a.con ct) (f' := X P t'.b.opn t'.a.ans t'.a.con ct)
          (x := (P.γ ct i).v (P.pr r))
          (fun j e => by simp [X, h1, h2, upd2_apply, e]) (by simp [X, h1, h2, upd2_apply, na, no]), a,
        add_assoc, hsum, add_assoc]

lemma Inv.bind {t : Sd τ} (I : Inv P t) {i : τ.Pa} {ct : τ.Ct} (hc : t.b.can2 P i ct) (wh : τ.Wh)
    (r : τ.Z) (df : Dfr τ) (hd : ∀ c j, (c ≠ ct ∨ j ≠ i) → df c j = t.df c j)
    (c1 : df.cnt ct = 0 ∨ df.cnt ct < P.he ct)
    (c2 : df.cnt ct + 1 < P.he ct → (df ct i).isSome ∧ t.df.cnt ct + 1 < P.he ct) :
    Inv P { t with b := t.b.bind2 P i ct wh r, df := df } := by
  obtain ⟨hH, nb, no, na, nd⟩ := I.unbound hc
  have cnt : ∀ c, c ≠ ct → df.cnt c = t.df.cnt c := fun c e => by
    simp only [Dfr.cnt, hd c _ (Or.inl e)]
  refine ⟨fun j c hj => ?_, fun j c hj => ?_, fun j c hj => ?_, fun j c hj => ?_, fun j c hj => ?_,
    fun c => ?_, fun c h j hj => ?_⟩ <;>
    simp only [Base.bind2, Base.say, upd2_apply, Finset.mem_union] at *
  · split_ifs at hj with e
    · obtain ⟨rfl, rfl⟩ := e
      exact ⟨Or.inr (Finset.mem_image_of_mem _ hc.2.2.1), by simp⟩
    · refine ⟨Or.inl (I.bs j c hj).1, ?_⟩
      split_ifs; · rfl
      exact (I.bs j c hj).2
  · split_ifs at hj with e
    · obtain ⟨rfl, rfl⟩ := e; exact hH
    · exact I.bh j c hj
  · split_ifs at hj ⊢ with e
    · obtain ⟨rfl, rfl⟩ := e; exact ⟨trivial, na⟩
    · exact I.ob j c hj
  · split_ifs
    exact I.ab j c hj
  · split_ifs with e
    rw [hd c j (by tauto)] at hj; exact I.db j c hj
  · by_cases e : c = ct
    · subst e; exact c1
    · rw [cnt c e]; exact I.c1 c
  · split_ifs at hj with e
    · obtain ⟨rfl, rfl⟩ := e; exact (c2 h).1
    · rw [hd c j (by tauto)]
      by_cases e' : c = ct
      · subst e'; exact I.c2 c (c2 h).2 j hj
      · rw [cnt c e'] at h; exact I.c2 c h j hj

lemma Inv.cnt_last {t : Sd τ} (I : Inv P t) {i : τ.Pa} {ct : τ.Ct} (hc : t.b.can2 P i ct)
    (hl : t.b.lastB P i ct) : t.df.cnt ct + 1 = P.he ct := by
  have hH := (I.unbound hc).1
  have h1 := P.allowed_ge _ _ hc.2.2.2.1
  have h2 := P.f_le
  have h3 := P.card_C
  have h4 : ct.2.1.card ≤ (P.HS ct).card + P.C.card := Finset.card_le_card_sdiff_add_card
  have he : P.he ct = ct.2.1.card - P.f := rfl
  by_contra hne
  have hlt : t.df.cnt ct + 1 < P.he ct := by rcases I.c1 ct with h | h <;> omega
  have : ((P.HS ct).erase i).card ≤ t.df.cnt ct := Finset.card_le_card fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, I.c2 ct hlt j
      (hl j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))⟩
  rw [Finset.card_erase_of_mem hH] at this
  omega

lemma cnt_upd (df : Dfr τ) (ct : τ.Ct) (i : τ.Pa) (w : τ.G) (h : df ct i = none) :
    Dfr.cnt (upd2 df ct i (some w)) ct = df.cnt ct + 1 := by
  unfold Dfr.cnt
  rw [← Finset.card_insert_of_notMem (a := i) (by simp [h])]
  congr 1; ext j; by_cases e : j = i <;> simp [upd2_apply, e]

lemma dsum_upd (df : Dfr τ) (ct : τ.Ct) (i : τ.Pa) (w : τ.G) (h : df ct i = none) :
    P.dsum (upd2 df ct i (some w)) ct = P.dsum df ct + (P.γ ct i).g w := by
  unfold Par.dsum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_congr rfl (g := fun j => (P.γ ct j).g ((df ct j).getD 0)) fun j hj => by
      simp [upd2_apply, Finset.ne_of_mem_erase hj]]
  simp [upd2_apply, h, add_comm]

end Whiteout.General.Deferred
end

section
open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Deferred
variable {τ : Ty} {P : Par τ} (𝒜 : Adv τ) {cD : ℝ≥0∞}
noncomputable def v2 (P : Par τ) (𝒜 : Adv τ) := val (step2 P 𝒜) fun s => if Win P 𝒜 s.b.view then 1 else 0
noncomputable def vd (P : Par τ) (𝒜 : Adv τ) := val (stepd P 𝒜) fun s => if Win P 𝒜 s.b.view then 1 else 0

noncomputable def U (P : Par τ) (𝒜 : Adv τ) (k : ℕ) (t : Sd τ) (u : τ.Ct → τ.Z) : ℝ≥0∞ :=
  ⨆ (o : Opn τ) (cn : Con τ) (_ : Rel P t u o cn), v2 P 𝒜 k (mk t o cn)

lemma le_U {k : ℕ} {t : Sd τ} {u : τ.Ct → τ.Z} {o : Opn τ} {cn : Con τ} (h : Rel P t u o cn) :
    v2 P 𝒜 k (mk t o cn) ≤ U P 𝒜 k t u := le_iSup_of_le o (le_iSup_of_le cn (le_iSup_of_le h le_rfl))
noncomputable def g (P : Par τ) (t : Sd τ) (ct : τ.Ct) : ℕ := if Full P t.b ct then 0 else t.df.cnt ct

def Good (P : Par τ) (cD : ℝ≥0∞) (t : Sd τ) (ct : τ.Ct) (m : τ.Z → ℝ≥0∞) : Prop :=
  ∑' x, m x ≤ cD ^ g P t ct ∧ (¬ Full P t.b ct → (∀ x, m x ≠ 0 → P.Abar x = P.dsum t.df ct) ∧
    ∀ R, conv m (P.Dm ct.kc 1) R ≤ cD ^ t.df.cnt ct * P.Dm ct.kc (t.df.cnt ct + 1) R)

def Claim (P : Par τ) (𝒜 : Adv τ) (cD : ℝ≥0∞) (k : ℕ) : Prop := ∀ t μ, Inv P t → (∀ c, Good P cD t c (μ c)) →
  S μ (U P 𝒜 k t) ≤ cD ^ (∑ c, g P t c + k) * vd P 𝒜 k t

lemma Good.congr {t t' : Sd τ} {c : τ.Ct} {m : τ.Z → ℝ≥0∞} (h : Good P cD t c m)
    (h1 : Full P t'.b c ↔ Full P t.b c) (h2 : t'.df c = t.df c) :
    Good P cD t' c m ∧ g P t' c = g P t c := by
  have e1 : t'.df.cnt c = t.df.cnt c := by simp only [Dfr.cnt, h2]
  have e2 : P.dsum t'.df c = P.dsum t.df c := by simp only [Par.dsum, h2]
  have e3 : g P t' c = g P t c := by simp only [g, h1, e1]
  exact ⟨by simpa only [Good, e1, e2, e3, h1] using h, e3⟩

lemma passive (hD : Defer P cD) {k : ℕ} (ih : Claim P 𝒜 cD k) {t : Sd τ} {μ : τ.Ct → τ.Z → ℝ≥0∞}
    (hg : ∀ c, Good P cD t c (μ c))
    (h1 : ∀ u o cn, Rel P t u o cn →
      Ex (step2 P 𝒜 (mk t o cn)) (v2 P 𝒜 k) ≤ Ex (stepd P 𝒜 t) fun t' => U P 𝒜 k t' u)
    (h2 : ∀ t' ∈ (stepd P 𝒜 t).support, Inv P t' ∧ (∀ c, Full P t'.b c ↔ Full P t.b c) ∧ t'.df = t.df) :
    S μ (U P 𝒜 (k + 1) t) ≤ cD ^ (∑ c, g P t c + (k + 1)) * vd P 𝒜 (k + 1) t := by
  calc S μ (U P 𝒜 (k + 1) t) ≤ S μ fun u => Ex (stepd P 𝒜 t) fun t' => U P 𝒜 k t' u :=
        S_mono _ fun u _ => iSup_le fun o => iSup_le fun cn => iSup_le fun h => h1 u o cn h
    _ = Ex (stepd P 𝒜 t) fun t' => S μ (U P 𝒜 k t') := S_Ex _ _ _
    _ ≤ Ex (stepd P 𝒜 t) fun t' => cD ^ (∑ c, g P t c + (k + 1)) * vd P 𝒜 k t' := by
        refine Ex_mono _ fun t' ht => ?_
        obtain ⟨a, b, c⟩ := h2 t' ht
        have hc := fun x => (hg x).congr (t' := t') (b x) (by rw [c])
        refine (ih t' μ a fun x => (hc x).1).trans (mul_le_mul_left ?_ _)
        rw [Finset.sum_congr rfl fun x _ => (hc x).2]
        exact pow_le_pow_right₀ hD.one_le (Nat.add_le_add_left (Nat.le_succ k) _)
    _ = _ := Ex_mul _ _ _

def Quiet (b b' : Base τ) : Prop := b'.opn = b.opn ∧ b'.bnd = b.bnd ∧ b.seen ⊆ b'.seen ∧
  ∀ i cm, cm ∈ b.seen → b'.fr i cm = b.fr i cm

lemma quiet (hD : Defer P cD) {k : ℕ} (ih : Claim P 𝒜 cD k) {t : Sd τ} {μ : τ.Ct → τ.Z → ℝ≥0∞}
    (I : Inv P t) (hg : ∀ c, Good P cD t c (μ c)) (p : PMF (Base τ))
    (hd : stepd P 𝒜 t = p.map fun b => { t with b := b })
    (h2 : ∀ u o cn, Rel P t u o cn → step2 P 𝒜 (mk t o cn) = p.map fun b => mk { t with b := b } o cn)
    (hq : ∀ b ∈ p.support, Quiet t.b b) :
    S μ (U P 𝒜 (k + 1) t) ≤ cD ^ (∑ c, g P t c + (k + 1)) * vd P 𝒜 (k + 1) t := by
  refine passive 𝒜 hD ih hg (fun u o cn h => ?_) fun t' ht => ?_
  · rw [h2 u o cn h, hd, Ex_map, Ex_map]
    exact Ex_mono _ fun b hb => le_U 𝒜 (h.frame (hq b hb).1 rfl (hq b hb).2.1)
  · rw [hd, PMF.mem_support_map_iff] at ht
    obtain ⟨b, hb, rfl⟩ := ht
    obtain ⟨a1, a2, a3, a4⟩ := hq b hb
    exact ⟨I.frame a1 rfl a2 rfl a3 a4, fun c => by simp only [Full, a2], rfl⟩

lemma quiet_say (b : Base τ) (q : Qry τ) (r : Rsp τ) : Quiet b (b.say q r) :=
  ⟨rfl, rfl, Finset.Subset.refl _, fun _ _ _ => rfl⟩

lemma Dm_rot (ct : τ.Ct) (i : τ.Pa) (kc : τ.Kc) (n : ℕ) (r : τ.Z) :
    P.Dm kc n ((P.γ ct i).z r) = P.Dm kc n r := by
  conv_lhs => rw [← P.γ_law ct i kc n]
  rw [PMF.map_apply, tsum_eq_single r (fun b hb => by
    rw [if_neg (fun e => hb ((P.γ ct i).z.injective e).symm)])]
  simp

lemma Ex_rot (ct : τ.Ct) (i : τ.Pa) (kc : τ.Kc) (n : ℕ) (f : τ.Z → ℝ≥0∞) :
    Ex (P.Dm kc n) (fun r => f ((P.γ ct i).z r)) = Ex (P.Dm kc n) f := by
  conv_rhs => rw [← P.γ_law ct i kc n, Ex_map]

lemma full_bind {t : Sd τ} {i : τ.Pa} {ct : τ.Ct} (wh : τ.Wh) (r : τ.Z) (c : τ.Ct) (h : c ≠ ct) :
    Full P (t.b.bind2 P i ct wh r) c ↔ Full P t.b c := by simp [Full, Base.bind2, Base.say, upd2_apply, h]

lemma full_bind_self {t : Sd τ} {i : τ.Pa} {ct : τ.Ct} (wh : τ.Wh) (r : τ.Z) :
    Full P (t.b.bind2 P i ct wh r) ct ↔ t.b.lastB P i ct := by
  simp only [Full, Base.lastB, Base.bind2, Base.say, upd2_apply]
  refine forall₂_congr fun j _ => ?_
  by_cases e : j = i <;> simp [e]

lemma sum_g {t t' : Sd τ} (ct : τ.Ct) (h : ∀ c, c ≠ ct → g P t' c = g P t c) :
    ∑ c, g P t' c + g P t ct = ∑ c, g P t c + g P t' ct := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ct), ← Finset.add_sum_erase _ (g P t) (Finset.mem_univ ct),
    Finset.sum_congr rfl fun c hc => h c (Finset.ne_of_mem_erase hc)]
  ring

lemma step2_s2 {t : Sd τ} {i : τ.Pa} {ct : τ.Ct} (hq : 𝒜.next t.b.view = .s2 i ct)
    (hc : t.b.can2 P i ct) (o : Opn τ) (cn : Con τ) (k : ℕ) (r' : τ.Z → τ.Z) (df : τ.Z → Dfr τ) :
    v2 P 𝒜 (k + 1) (mk t o cn) = Ex (P.Dm ct.kc 1) fun r => v2 P 𝒜 k
      (mk { t with b := t.b.bind2 P i ct (P.Trunc ct.kc (P.Abar r)) (r' r), df := df r }
        (upd2 o i ct (some r)) cn) := by
  have hc' : (mk t o cn).b.can2 P i ct := hc
  have hv : (mk t o cn).b.view = t.b.view := rfl
  change Ex (step2 P 𝒜 (mk t o cn)) (v2 P 𝒜 k) = _
  simp only [step2, hv, hq, if_pos hc', Ex_map]
  rfl

end Whiteout.General.Deferred
end
