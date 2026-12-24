import Common.Tools.OracleTable
import Common.Tools.Calls
import Common.Tools.Encoding
import LowerBounds.Copies.Statement.Paths
/-! # Proofs: certificate paths and cold starts -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common
open scoped ENNReal

section Twins
variable {Fld PK Msg Sig Ans : Type}

theorem issued_append (a : PK) (l l' : List (Cert Fld PK Sig Ans)) :
    issued a (l ++ l') = issued a l ++ issued (lastKey a l) l' := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp [issued, lastKey, ih]

theorem lastKey_append (a : PK) (l l' : List (Cert Fld PK Sig Ans)) :
    lastKey a (l ++ l') = lastKey (lastKey a l) l' := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp [lastKey, ih]

variable {V : Validation Fld PK Msg Sig Ans} (A : Chooser V)

theorem below_fields (j : ℕ) (l : List (Cert Fld PK Sig Ans)) : (A.below j l).map (·.fields) = l.map (·.fields) := by
  induction l generalizing j with
  | nil => rfl
  | cons c l ih => simp [Chooser.below, ih]

theorem below_keys (j : ℕ) (l : List (Cert Fld PK Sig Ans)) :
    (A.below j l).map (·.key) = (List.range' (j + 1) l.length).map A.key := by
  induction l generalizing j with
  | nil => rfl
  | cons c l ih => simp [Chooser.below, ih, List.range'_succ]

theorem below_last (j : ℕ) (l : List (Cert Fld PK Sig Ans)) : lastKey (A.key j) (A.below j l) = A.key (j + l.length) := by
  induction l generalizing j with
  | nil => rfl
  | cons c l ih => simp only [Chooser.below, lastKey, ih, List.length_cons]; congr 1; omega

theorem below_valid (j : ℕ) (l : List (Cert Fld PK Sig Ans)) : ∀ p ∈ issued (A.key j) (A.below j l),
    V.verify p.1 (V.signed p.2.fields p.2.key) p.2.sig ∧ V.status p.1 p.2.fields p.2.answer := by
  induction l generalizing j with
  | nil => simp [Chooser.below, issued]
  | cons c l ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨A.valid _ _, V.issuer _ _ _ (A.valid _ _)⟩
    · exact ih (j + 1) p hp

/-- The path of twins reads only the fields of the certificates below the first twin. -/
theorem twins_pass {anchor : PK} {above rest : List (Cert Fld PK Sig Ans)} {c : Cert Fld PK Sig Ans} {σ : Sig}
    (ht : V.tests ((above ++ c :: rest).map (·.fields))) (hn : (above.map fun c => (c.fields, c.key)).Nodup)
    (hv : ∀ p ∈ issued anchor above,
      V.verify p.1 (V.signed p.2.fields p.2.key) p.2.sig ∧ V.status p.1 p.2.fields p.2.answer)
    (hs : V.status (lastKey anchor above) c.fields c.answer)
    (hσ : V.verify (lastKey anchor above) (V.signed c.fields (A.key 0)) σ) (hinj : Set.InjOn A.key (Set.Iic rest.length))
    (hfresh : ∀ j ≤ rest.length, ∀ d ∈ above, A.key j ≠ d.key) :
    V.Passes anchor (A.twins above c rest σ) ∧
      (A.twins above c rest σ).map (·.fields) = (above ++ c :: rest).map (·.fields) ∧
      lastKey anchor (A.twins above c rest σ) = A.key rest.length := by
  have hf : (A.twins above c rest σ).map (·.fields) = (above ++ c :: rest).map (·.fields) := by
    simp [Chooser.twins, below_fields]
  refine ⟨⟨hf ▸ ht, ?_, ?_⟩, hf, by simp [Chooser.twins, lastKey_append, lastKey, below_last]⟩
  · set new : List (Cert Fld PK Sig Ans) := ⟨c.fields, A.key 0, σ, c.answer⟩ :: A.below 0 rest with hnew
    have hk : new.map (·.key) = (List.range (rest.length + 1)).map A.key := by
      simp [hnew, below_keys, List.range_eq_range', List.range'_succ]
    rw [Chooser.twins, ← hnew, List.map_append, List.nodup_append]
    refine ⟨hn, ?_, ?_⟩
    · refine List.Nodup.of_map Prod.snd ?_
      rw [List.map_map]
      exact hk ▸ List.nodup_range.map_on fun x hx y hy e =>
        hinj (by simpa [Nat.lt_succ_iff] using hx) (by simpa [Nat.lt_succ_iff] using hy) e
    · intro x hx y hy e
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hy
      obtain ⟨j, hj, ej⟩ := List.mem_map.1
        (show d'.key ∈ (List.range (rest.length + 1)).map A.key from hk ▸ List.mem_map_of_mem hd')
      exact hfresh j (by simpa [Nat.lt_succ_iff] using hj) d hd (ej.trans (congrArg Prod.snd e).symm)
  · intro p hp
    rw [Chooser.twins, issued_append, List.mem_append] at hp
    rcases hp with hp | hp
    · exact hv p hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨hσ, hs⟩
      · exact below_valid A 0 rest p hp
end Twins

theorem oneKey : OneKey := by
  intro Fld PK Msg Sig Ans V A anchor above rest c σ ⟨ht, hn, hv⟩ hσ hinj hfresh
  rw [issued_append] at hv
  rw [List.map_append, List.nodup_append] at hn
  exact twins_pass A ht hn.1 (fun p hp => hv p (List.mem_append_left _ hp))
    (hv (_, c) (List.mem_append_right _ (List.mem_cons_self ..))).2 hσ hinj hfresh

/-! ## A fresh signature -/
namespace ColdRun
variable {St Fld Ans α : Type} (R : ColdRun St Fld Ans)

/-- The random oracle. -/
abbrev oracle := ro (V := fun _ : Bytes => Out) fun _ => unif Out

/-- The table `T'` holds all that `T` holds. -/
def Within (T T' : Asked) : Prop := ∀ x o, T x = some o → T' x = some o

theorem grows {p : P α} {T : Asked} {r : α × Asked} (hr : r ∈ (lawWith oracle p T).support) : Within T r.2 := by
  refine lawWith_inv (Inv := Within T) (fun z T' h r hr x o hx => ?_) p (fun _ _ h => h) r hr
  obtain ⟨e, same⟩ := mem_ro _ hr
  rw [e]
  by_cases hz : x = z
  · subst hz; simp [same o (h x o hx)]
  · simpa [hz] using h x o hx

theorem called {x : Bytes} {T : Asked} {r : Out × Asked} (hr : r ∈ (lawWith oracle (call x) T).support) :
    r.2 x = some r.1 := by
  rw [lawWith_call] at hr; rw [(mem_ro _ hr).1]; simp

/-- What the verifier found for the key `k` and the string `m`: the point begins with a digest of `m` that the table holds. -/
def Found (T : Asked) (k : StockKey) (m : Bytes) (l : StockKey × Bytes × Prop) : Prop :=
  l.1 = k ∧ ∃ tr o w, tr.length = 64 ∧ T (tr ++ m) = some o ∧ l.2.1 = take 64 o ++ w

theorem Found.mono {T T' : Asked} {k m l} (h : Found T k m l) (hT : Within T T') : Found T' k m l :=
  let ⟨e, tr, o, w, a, b, c⟩ := h; ⟨e, tr, o, w, a, hT _ _ b, c⟩

theorem found_check {k m σ} {T : Asked} {r} (hr : r ∈ (lawWith oracle (R.check k m σ) T).support) :
    Found r.2 k m r.1 := by
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  have g1 := grows hr
  obtain ⟨b, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨d, hd, ha⟩ := mem_lawWith_seq.1 ha
  have g2 := grows ha
  obtain ⟨c, -, ha⟩ := mem_lawWith_seq.1 ha
  obtain ⟨o₁, -, hd⟩ := mem_lawWith_seq.1 hd
  obtain ⟨o₂, h₂, hd⟩ := mem_lawWith_seq.1 hd
  rw [mem_lawWith_pure] at hr ha hd
  refine ⟨by rw [hr], take 64 o₁.1, o₂.1, w1Encode a.1.2.1, length_take64 _, g1 _ _ (g2 _ _ ?_), ?_⟩
  · rw [hd]; exact called h₂
  · rw [hr, ha, hd]

theorem found_all {β : Type} (k : β → StockKey) (m : β → Bytes) (σ : β → Sig) (L : List β) {T : Asked} {r}
    (hr : r ∈ (lawWith oracle (L.mapM fun p => R.check (k p) (m p) (σ p)) T).support) :
    List.Forall₂ (fun p l => Found r.2 (k p) (m p) l) L r.1 := by
  induction L generalizing T r with
  | nil => rw [List.mapM_nil, mem_lawWith_pure] at hr; rw [hr]; exact .nil
  | cons p L ih =>
    rw [List.mapM_cons] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure] at hr; rw [hr]
    exact .cons ((R.found_check ha).mono (grows (r := b) hb)) (ih hb)

/-- Take the first signature whose digest was not asked up to `θ`. -/
theorem first_new {T₁ T : Asked} {anchor : StockKey} {m : Bytes} (h1 : m ∉ List.drop 64 '' Tab.dom T₁)
    (h2 : ¬ ∃ x o, T x = some o ∧ T₁ x = none ∧ take 64 o ∈ List.take 64 '' Tab.dom T₁)
    (path : List (Cert Fld StockKey Sig Ans)) {k certs last} (hk : R.Old anchor T₁ k)
    (hc : List.Forall₂ (fun p l => Found T p.1 (R.signed p.2.fields p.2.key) l) (issued k path) certs)
    (hl : Found T (lastKey k path) m last) : ∃ l ∈ certs ++ [last], R.Old anchor T₁ l.1 ∧ T₁ l.2.1 = none := by
  have new : ∀ {k s l}, Found T k s l → T₁ l.2.1 = none ∨ ∃ x, T₁ x ≠ none ∧ x.drop 64 = s := by
    rintro k s l ⟨-, tr, o, w, h64, ho, e⟩
    by_cases h : T₁ (tr ++ s) = none
    · refine .inl (by_contra fun hp => h2 ⟨_, o, ho, h, _, hp, ?_⟩)
      rw [e, List.take_left' (length_take64 o)]
    · exact .inr ⟨_, h, List.drop_left' h64⟩
  induction path generalizing k certs with
  | nil =>
    rcases new hl with h | ⟨x, hx, e⟩
    · exact ⟨last, by simp, hl.1 ▸ hk, h⟩
    · exact absurd ⟨x, hx, e⟩ h1
  | cons c path ih =>
    obtain _ | ⟨hd, hc⟩ := hc
    rcases new hd with h | ⟨x, hx, e⟩
    · exact ⟨_, by simp, hd.1 ▸ hk, h⟩
    · obtain ⟨l, hl', h⟩ := ih (.inr ⟨x, hx, by rw [e, R.reads]⟩) hc hl
      exact ⟨l, List.mem_cons_of_mem _ hl', h⟩
end ColdRun

theorem signsAfresh : SignsAfresh := by
  intro St Fld Ans R Q₁ Q₂ ε h1 h2 hε
  rw [ColdRun.stale, ← Common.mean_ind, ColdRun.law]
  simp only [bind, pure, Common.mean_bind, Common.mean_pure]
  refine Common.mean_le _ fun ⟨st, T₁⟩ hT => ?_
  have size : (Tab.dom T₁).encard ≤ Q₁ := by
    simpa [Tab.size, Tab.dom] using ro_table_grows _ h1.law (fun _ => rfl) _ _ hT
  calc _ ≤ mean (R.message st) fun m => Common.ind (m ∈ List.drop 64 '' Tab.dom T₁) + Q₂ * (Q₁ / 2 ^ (8 * 64)) := by
        refine Common.mean_mono _ fun m _ => ?_
        have rare := ro_rare (fun _ : Bytes => unif Out)
          (W := fun x o => T₁ x = none ∧ take 64 o ∈ List.take 64 '' Tab.dom T₁) (ε := Q₁ / 2 ^ (8 * 64))
          (fun x => (Common.mean_ind_mono _ fun _ _ h => h.2).trans
            (mean_take_set 64 (by norm_num) _ Q₁ ((Set.encard_image_le _ _).trans size))) _ (h2 st m).law T₁
        rw [Common.ind_neg (by rintro ⟨x, o, h, h', -⟩; simp [h] at h'), zero_add] at rare
        refine le_trans ?_ (add_le_add_right rare _)
        refine le_trans ?_ ((Common.mean_add_const _ _ _).le.trans (add_comm _ _).le)
        refine Common.mean_mono _ fun r hr =>
          (Common.ind_mono fun h => ?_).trans ((Common.ind_or_le _ _).trans (add_comm _ _).le)
        by_contra hn
        obtain ⟨a, -, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
        have g := ColdRun.grows hr
        obtain ⟨c, hc, hr⟩ := mem_lawWith_seq.1 hr
        rw [mem_lawWith_pure] at hr
        subst hr
        obtain ⟨l, hl, ho, hp⟩ := R.first_new (not_or.1 hn).1 (not_or.1 hn).2 a.1.1 (.inl rfl)
          ((R.found_all _ _ _ _ hb).imp fun _ _ h => h.mono g) (R.found_check hc)
        exact h.2 ⟨l, hl, h.1 l hl, ho, hp⟩
    _ ≤ _ := by
        rw [Common.mean_add_const]
        refine add_le_add (Common.mean_ind_mem_le _ (hε st) _ Q₁ ((Set.encard_image_le _ _).trans size)) (le_of_eq ?_)
        rw [← mul_div_assoc, mul_comm]
end LowerBounds.Copies
