import LargeFew.Proof.Wire.Rules.Steps

/-! # Mask and Release at the last message on a view -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinTables (Name Item)
open LargeTables (Long statistic index)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {key : Key} {B : Book p} {V : Vault p}
  {r r' : Record p} {v : View p}

/-- The true number of position i under the challenge c. -/
def trueNumber (key : Key) (V : Vault p) (l : Listing p) (i : ℕ) (c : Chal) : Long := statistic key.2 (V.nonces (l.at i).attempt) c + (V.kits (l.at i).kit).mask
/-- The verdicts so far are those of the record. -/
def Right (V : Vault p) (r : Record p) : Prop := ∀ i < r.asked, ∀ y, r.numbers i = some y → ((V.kits (r.list.at i).kit).Passes (index y.2) ↔ r.passed = some i)
/-- The told numbers are true up to the last answered position. -/
def TrueTo (r : Record p) (v : View p) : Prop := ∀ i < v.answered, (r.numbers i).map (·.2) = v.told[i]?
theorem note_note : (B.note r).note r' = { B with records := update (update B.records r.list.coin (some r)) r'.list.coin (some r') } := rfl
theorem note_again (e : r'.list = r.list) : (B.note r).note r' = B.note r' := by rw [note_note, e, update_idem, note, e]
theorem note_self (h : B.records r.list.coin = some r) : B.note r = B := by rw [note, ← h, update_eq_self]
theorem chal_of {i π} (h : v.picks[i]? = some π) : chal v i = π.chal := by simp [chal, h]

/-- What holds when the last honest signer has sent on v. -/
structure Ready (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (key : Key) (B : Book p) (V : Vault p) (r : Record p) (v : View p) : Prop where
  (inv : B.Inv C Cs Q) (keyed : B.key ≠ none) (record : B.records v.list.coin = some r) (list : r.list = v.list) (agreed : B.Agreed Cs v) (paced : v.Paced)
  (short : v.list.positions.length ≤ 16) (fresh : ∀ i, Masks v i → r.numbers i = none)
  old : ∀ i π, i < v.told.length → v.picks[i]? = some π → r.numbers i = some (π, trueNumber key V v.list i π.chal)
  (right : Right V r) (above : r.asked ≤ (before v).answered) (below : TrueTo r v → r.passed ≠ none ∨ (before v).answered ≤ r.asked)
  order : (before v).answered ≤ v.answered
/-- What holds after Mask and Release. -/
structure Asked (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (J : Job R) (B : Book p) (r : Record p) (v : View p) (d : Shown) (r' : Record p) : Prop where
  (inv : (B.note r').Inv C Cs Q) (le : r.Le r')
  numbers : ∀ i π, v.picks[i]? = some π → r'.numbers i = some (π, trueNumber J.key J.vault v.list i π.chal)
  back : ∀ i y, r'.numbers i = some y → r.numbers i = some y ∨ y.2 = trueNumber J.key J.vault v.list i y.1.chal
  (right : Right J.vault r') (progress : TrueTo r' v → r'.passed ≠ none ∨ v.answered ≤ r'.asked) (shows : J.Shows v d)
  passed : ∀ i : Fin 16, (d.2 i).join ≠ none → r'.passed = some i.val ∧
    ∀ m r₀ i', B.records m = some r₀ → r₀.list.At i' (.attempt (v.list.at i).attempt) → ¬ i' < r₀.asked

theorem wp_asking {ρ : Type} {L : Rules _ _ ρ} {D : ρ} (ok : Bounded C Cs) {s : State R} (h : Ready C Cs Q key s.book s.vault r v) (ν : Named R) :
    Wp L (fun u D' => D' = D ∧ ∃ r', u.2 = { s with book := s.book.note r' } ∧ Asked C Cs Q ⟨key, s.vault, ν⟩ s.book r v u.1 r') (s.asking g C Cs Q key v) D := by
  have rc {r' : Record p} (e : r'.list = r.list) : (s.book.note r').records v.list.coin = some r' := by rw [note_records, if_pos (by rw [e, h.list])]
  have lets {B : Book p} {x : Call p} (e : B.Lets C x) : ∀ y, y = x ∧ True → B.Lets C y := fun _ z => z.1 ▸ e
  have long : v.picks.length ≤ 16 := h.paced.short.trans h.short
  refine Wp.bind (Wp.mono (Wp.positions _ (fun m (u : Shown × State R) D' => D' = D ∧ ∃ r', u.2 = { s with book := s.book.note r' } ∧ (s.book.note r').Inv C Cs Q ∧
    r'.list = r.list ∧ r'.seeds = r.seeds ∧ r'.asked = r.asked ∧ r'.passed = r.passed ∧ (∀ i, ¬ (Masks v i ∧ i < m) → r'.numbers i = r.numbers i) ∧
    (∀ i π, Masks v i → i < m → v.picks[i]? = some π → r'.numbers i = some (π, trueNumber key s.vault v.list i π.chal)) ∧
    (∀ i : Fin 16, Masks v i → i < m → u.1.1 i = some (trueNumber key s.vault v.list i (chal v i))) ∧ u.1.2 = fun _ => none) ?_ _ _ ?_) ?_)
  · rintro i ⟨d, u⟩ _ ⟨rfl, r', rfl, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩
    by_cases m : Masks v i
    swap
    · rw [Option.filter_eq_none_iff.2 (by simp [m])]
      have up {k} (x : Masks v k) : k < i + 1 ↔ k < i := by have : k ≠ i := fun e => m (e ▸ x); omega
      exact ⟨rfl, r', rfl, a₁, a₂, a₃, a₄, a₅, fun k x => a₆ k fun y => x ⟨y.1, y.2.trans (Nat.lt_succ_self _)⟩, fun k π x y => a₇ k π x ((up x).1 y),
        fun k x y => a₈ k x ((up x).1 y), a₉⟩
    obtain ⟨π, hπ⟩ : ∃ π, v.picks[i.val]? = some π := ⟨_, List.getElem?_eq_getElem m.2⟩
    rw [hπ, Option.filter_some, if_pos (by simpa using m)]
    refine Wp.map (Wp.step fun z B' V' q => ?_)
    have t : (s.book.note r').Numbers Cs r' i π := ⟨(a₆ i (by simp)).trans (h.fresh i m), fun j e => ⟨v, h.agreed j (by rwa [a₂, h.list] at e), (a₂.trans h.list).symm, hπ⟩⟩
    obtain ⟨rfl, rfl, rfl⟩ := q.number h.keyed (rc a₂) t
    have nx := a₁.next ok q.next (lets trivial)
    rw [numbered, note_again (by rfl)] at nx
    refine ⟨rfl, _, by rw [numbered, note_again (by rfl)], nx, a₂, a₃, a₄, a₅, fun k x => ?_, fun k π' x y z => ?_, fun k x y => ?_, a₉⟩
    · exact (update_of_ne (by rintro rfl; exact x ⟨m, Nat.lt_succ_self _⟩) ..).trans (a₆ k fun y => x ⟨y.1, y.2.trans (Nat.lt_succ_self _)⟩)
    · by_cases e : k = i
      · subst e; cases hπ.symm.trans z; simp only [update_self, a₂, h.list]; rfl
      · exact (update_of_ne e ..).trans (a₇ k π' x (by omega) z)
    · by_cases e : k = i
      · subst e; simp only [update_self, a₂, h.list, chal_of hπ]; rfl
      · exact (update_of_ne e ..).trans (a₈ k x (by have := Fin.val_ne_of_ne e; omega))
  · have e := note_self (h.list ▸ h.record)
    exact ⟨rfl, r, by rw [e], e.symm ▸ h.inv, rfl, rfl, rfl, rfl, fun _ _ => rfl, nofun, nofun, rfl⟩
  rintro ⟨d₁, u⟩ D ⟨rfl, r₁, rfl, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩
  let J : Job R := ⟨key, s.vault, ν⟩
  have all (i π) (e : v.picks[i]? = some π) : r₁.numbers i = some (π, trueNumber key s.vault v.list i π.chal) := by
    have lt := (List.getElem?_eq_some_iff.1 e).1
    by_cases m : Masks v i
    exacts [a₇ i π m (lt.trans_le long) e, (a₆ i fun x => m x.1).trans (h.old i π (not_le.1 fun x => m ⟨x, lt⟩) e)]
  have pk {i} (lt : i < v.answered) : ∃ π, v.picks[i]? = some π := ⟨_, List.getElem?_eq_getElem (lt.trans_le h.paced.answered_le)⟩
  have same (i) (lt : i < v.answered) : r₁.numbers i = r.numbers i := a₆ i fun x => (lt.trans_le View.answered_le).not_ge x.1.1
  have tr : TrueTo r₁ v ↔ ∀ n < v.answered, v.told[n]? = some (J.number v n) := forall₂_congr fun n lt => by
    obtain ⟨π, e⟩ := pk lt; rw [all n π e, eq_comm, Job.number, chal_of e]; rfl
  have ps {r' : Record p} (e : r'.numbers = r₁.numbers) (l : r'.list = r.list) (rt : Right s.vault r') (T : TrueTo r₁ v) {n} (lt : n < v.answered) (a : n < r'.asked) :
      J.Passes v n ↔ r'.passed = some n := by
    obtain ⟨π, z⟩ := pk lt
    have := T n lt; rw [all n π z] at this
    rw [← rt n a _ (e ▸ all n π z), Job.Passes, List.getD_eq_getElem?_getD, ← this, l, h.list]; rfl
  refine Wp.mono (Wp.positions _ (fun m (u : Shown × State R) D' => D' = D ∧ ∃ r', u.2 = { s with book := s.book.note r' } ∧ (s.book.note r').Inv C Cs Q ∧
    r₁.Le r' ∧ r'.numbers = r₁.numbers ∧ Right s.vault r' ∧ r'.asked ≤ max (before v).answered m ∧
    (TrueTo r₁ v → r'.passed ≠ none ∨ min (max (before v).answered m) v.answered ≤ r'.asked) ∧ u.1.1 = d₁.1 ∧
    (∀ i : Fin 16, u.1.2 i = if i < m ∧ Answers v i ∧ J.Live v i then some (J.verdict v i) else none) ∧
    ∀ i : Fin 16, (u.1.2 i).join ≠ none → r'.passed = some i.val ∧
      ∀ m r₀ i', s.book.records m = some r₀ → r₀.list.At i' (.attempt (v.list.at i).attempt) → ¬ i' < r₀.asked) ?_ _ _ ?_) ?_
  · rintro i ⟨d, u⟩ _ ⟨rfl, r', rfl, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩
    have ls : r'.list = r.list := b₂.list.trans a₂
    have keep (no : ¬ (Answers v i ∧ J.Live v i)) (k : Fin 16) : d.2 k = if k.val < i.val + 1 ∧ Answers v k ∧ J.Live v k then some (J.verdict v k) else none := by
      rw [b₈ k]; refine if_congr (and_congr_left fun x => ?_) rfl rfl
      have : k.val ≠ i := fun e => no (Fin.ext e ▸ x); omega
    dsimp only; split_ifs with m
    swap
    · exact ⟨rfl, r', rfl, b₁, b₂, b₃, b₄, by omega, fun T => (b₆ T).imp id fun x => by unfold Answers at m; have := h.order; omega, b₇, keep fun x => m x.1, b₉⟩
    refine Wp.map (Wp.step fun z B' V' q => ?_)
    have F := b₁.records _ _ (rc ls)
    obtain ⟨rfl, ⟨y, hy, t, z', e₁, rfl, rfl⟩ | ⟨no, rfl, rfl⟩⟩ := q.ask h.keyed (rc ls)
    · have T : TrueTo r₁ v := fun i lt => b₃ ▸ t.2.2.2.2 i lt
      have ea : r'.asked = i := by have := (b₆ T).resolve_left fun x => x t.2.2.2.1; have := m.1; have := m.2; omega
      have live : J.Live v i := ⟨tr.1 T, fun n lt x => by have := (ps b₃ ls b₄ T (lt.trans m.2) (ea ▸ lt)).1 x; rw [t.2.2.2.1] at this; cases this⟩
      obtain ⟨π, hπ⟩ := pk m.2
      obtain rfl : y = (π, trueNumber key s.vault v.list i π.chal) := Option.some.inj (hy.symm.trans (by rw [b₃, ea, all _ π hπ]))
      have pv : (s.vault.kits (v.list.at i).kit).Passes (index (trueNumber key s.vault v.list i π.chal)) ↔ J.Passes v i := by
        have := T i m.2; rw [all _ π hπ] at this
        rw [Job.Passes, List.getD_eq_getElem?_getD, ← this]; rfl
      have ez : z' = J.verdict v i := by rw [e₁, ls, h.list, ea, Job.verdict, chal_of hπ]; exact if_congr pv rfl rfl
      have nx := b₁.next ok q.next (lets trivial)
      rw [asked, note_again (by rfl)] at nx
      have np {k} (x : r'.passed = some k) : False := by rw [t.2.2.2.1] at x; cases x
      refine ⟨rfl, _, by rw [asked, note_again (by rfl)], nx, ⟨b₂.list, b₂.seeds, b₂.numbers, b₂.asked.trans (Nat.le_succ _), fun k x => (np (b₂.passed k x)).elim⟩, b₃,
        fun k lt y e => ?_, by dsimp only; omega, fun _ => .inr (by have := m.1; dsimp only; omega), b₇, fun k => ?_, fun k x => ?_⟩
      · dsimp only at lt e ⊢
        rcases Nat.lt_succ_iff_lt_or_eq.1 lt with w | rfl
        · rw [b₄ k w y e]; exact iff_of_false np (by split_ifs <;> simp [w.ne'])
        · cases hy.symm.trans e
          rw [ez, Job.verdict, ls, h.list, ea, pv]; split_ifs with c <;> simp_all
      · dsimp only; by_cases e : k = i
        · subst e; rw [update_self, if_pos ⟨Nat.lt_succ_self _, m, live⟩, ez]
        · rw [update_of_ne e, b₈ k]; refine if_congr (and_congr_left fun _ => ?_) rfl rfl
          have := Fin.val_ne_of_ne e; omega
      · dsimp only at x; by_cases e : k = i
        · subst e
          rw [update_self] at x
          refine ⟨by dsimp only; rw [if_pos (show z'.isSome from Option.isSome_iff_ne_none.2 x), ea], fun c r₀ i' w a lt => ?_⟩
          have lt' : r'.asked < r'.list.positions.length := (b₁.within (rc ls) hy).1
          by_cases cv : c = v.list.coin
          · subst cv; cases h.record.symm.trans w
            exact b₁.untested ok (rc ls) t.2.2.2.1 lt' (rc ls) (by rw [ls, ea, h.list]; exact h.list ▸ a) (lt.trans_le (a₄ ▸ b₂.asked))
          · exact b₁.untested ok (rc ls) t.2.2.2.1 lt' ((note_records.trans (if_neg (by rwa [ls, h.list]))).trans w) (by rw [ls, ea, h.list]; exact a) lt
        · rw [update_of_ne e] at x; exact (np (b₉ k x).1).elim
    · have dead : ¬ J.Live v i ∧ (TrueTo r₁ v → r'.passed ≠ none) := by
        by_cases T : TrueTo r₁ v
        swap; · exact ⟨fun x => T (tr.2 x.1), fun x => (T x).elim⟩
        have le : r'.asked ≤ i := by have := m.1; omega
        have pa : r'.passed ≠ none := fun x => by
          have ea : r'.asked = i := by have := (b₆ T).resolve_left fun y => y x; have := m.1; have := m.2; omega
          obtain ⟨π, hπ⟩ := pk m.2
          exact no ⟨by rw [b₃, ea, all _ π hπ]; nofun, ls.trans h.list, h.agreed, ea ▸ m.2, x, fun i lt => b₃ ▸ T i lt⟩
        obtain ⟨k, x⟩ := Option.ne_none_iff_exists'.1 pa
        have := F.passed k x
        exact ⟨fun y => y.2 k (by omega) ((ps b₃ ls b₄ T (by have := m.2; omega) (by omega)).2 x), fun _ => pa⟩
      have e : update d.2 i none = d.2 := by rw [update_eq_self_iff, b₈ i, if_neg (by simp)]
      exact ⟨rfl, r', rfl, b₁, b₂, b₃, b₄, by omega, fun T => .inl (dead.2 T), b₇, e.symm ▸ keep fun x => dead.1 x.2, e.symm ▸ b₉⟩
  · refine ⟨rfl, r₁, rfl, a₁, .rfl, rfl, fun i lt y e => ?_, by have := h.above; omega, fun T => ?_, rfl, by simp [show d₁.2 = _ from a₉],
      by simp [show d₁.2 = _ from a₉]⟩
    · have := h.above; have := h.order
      rw [a₂, a₅]; exact h.right i (a₄ ▸ lt) y (same i (by omega) ▸ e)
    · rw [a₄, a₅]; exact (h.below fun i lt => same i lt ▸ T i lt).imp id fun x => by omega
  rintro ⟨d, u⟩ _ ⟨rfl, r', rfl, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩
  refine ⟨rfl, r', rfl, b₁, ⟨b₂.list.trans a₂, b₂.seeds.trans a₃, fun i y e => ?_, a₄ ▸ b₂.asked, a₅ ▸ b₂.passed⟩, b₃ ▸ all, fun i y e => ?_, b₄,
    fun T => (b₆ (by unfold TrueTo at T ⊢; rwa [b₃] at T)).imp id fun x => ?_, fun i => ⟨fun m => ?_, ?_⟩, b₉⟩
  · rw [b₃, a₆ i fun x => by simp [h.fresh i x.1] at e, e]
  · rw [b₃] at e
    by_cases m : Masks v i
    · obtain ⟨π, hπ⟩ : ∃ π, v.picks[i]? = some π := ⟨_, List.getElem?_eq_getElem m.2⟩
      cases (all i π hπ).symm.trans e; exact .inr rfl
    · exact .inl (a₆ i (fun x => m x.1) ▸ e)
  · have := h.paced.answered_le; omega
  · exact b₇ ▸ a₈ i m i.2
  · simpa using b₈ i

end LargeFew.Wire
