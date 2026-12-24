import GyreHelped.Links.Proof.Follow.Face
/-! # The record: parties, numbers and meanings -/
noncomputable section
namespace GyreHelped.Links.OpsProof
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-! ## Parties -/
theorem role_party {x : Role p} (h : x.isLeft ∨ p.settingA = false) : role (party x) = x := by
  cases x with
  | inl a => simp [role, party]
  | inr i =>
    have hA : p.settingA = false := by simpa using h
    simp [role, party, keyDealer, hA]
theorem party_mem (x : Role p) : party x ∈ (net p L).members := mem_image_of_mem _ (mem_univ x)
theorem bad_dealer (ok : p.Ok) (i : Fin p.N) : (keyDealer i : Role p).Bad ↔ i ∈ p.Cs := by
  unfold keyDealer
  split
  · next h => exact (ok.2.2.2.2.2.2.2.2.1 h.1).2.2 ⟨i.val, h.2⟩ i rfl
  · rfl
theorem party_eq (x : Role p) : party x = finSumFinEquiv (x.elim .inl keyDealer) := by cases x <;> rfl
theorem bad_self (ok : p.Ok) (x : Role p) : Role.Bad (x.elim .inl keyDealer) ↔ x.Bad := by
  cases x with
  | inl a => rfl
  | inr i => exact bad_dealer ok i
theorem honest_iff (ok : p.Ok) (x : Role p) : party x ∈ (net p L).honest ↔ ¬ x.Bad := by
  refine ⟨fun h => ?_, fun h => mem_image_of_mem _ (mem_filter.2 ⟨mem_univ x, h⟩)⟩
  obtain ⟨y, hy, e⟩ := mem_image.1 h
  rw [party_eq, party_eq] at e
  rw [← bad_self ok, ← finSumFinEquiv.injective e, bad_self ok]
  exact (mem_filter.1 hy).2

/-! ## Numbers -/
variable (cap : Cap p)
theorem number_inj {ι : Type} (l : List (ι × Run p × Digest)) (a : ι) {v v' : Digest} (h : cap.number l a v = cap.number l a v') :
    v = v' := by
  unfold Cap.number at h
  dsimp only at h
  split at h <;> split at h
  · next h1 h2 =>
    have e := Fin.mk.inj h
    have k1 := List.findIdx_getElem (w := h1.1)
    have k2 := List.findIdx_getElem (w := h2.1)
    simp only [decide_eq_true_eq] at k1 k2
    simp only [e] at k1
    exact k1.2.symm.trans k2.2
  · next h1 _ => have := congrArg Fin.val h; simp only [Cap.above] at this; omega
  · next _ h2 => have := congrArg Fin.val h; simp only [Cap.above] at this; omega
  · have := congrArg Fin.val h
    simp only [Cap.above, Nat.add_left_cancel_iff] at this
    exact Digest.value.injective (Fin.ext this)
theorem number_snoc {ι : Type} (l : List (ι × Run p × Digest)) (e : ι × Run p × Digest) (a : ι) (v : Digest)
    (h : ¬ (e.1 = a ∧ e.2.2 = v)) : cap.number (l ++ [e]) a v = cap.number l a v := by
  unfold Cap.number
  dsimp only
  by_cases k : l.findIdx (fun y => y.1 = a ∧ y.2.2 = v) < l.length
  · have : (l ++ [e]).findIdx (fun y => y.1 = a ∧ y.2.2 = v) = l.findIdx (fun y => y.1 = a ∧ y.2.2 = v) := by
      rw [List.findIdx_append, if_pos k]
    simp only [this, List.length_append, List.length_singleton, k, Nat.lt_succ_of_lt k, true_and]
  · have : (l ++ [e]).findIdx (fun y => y.1 = a ∧ y.2.2 = v) = l.length + 1 := by
      rw [List.findIdx_append, if_neg k]
      have := List.findIdx_le_length (p := fun y : ι × Run p × Digest => y.1 = a ∧ y.2.2 = v) (xs := l)
      simp only [List.findIdx_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte, List.findIdx_nil]; omega
    rw [dif_neg (by rw [this]; simp), dif_neg fun x => k x.1]

/-! ## Meanings -/
variable {cap} {c c' : Core p}
theorem runOf_some {k r} (h : c.runOf k = some r) : ∃ V, c.kids r = some (k, V) := by
  have := List.find?_some h
  simp only [decide_eq_true_eq, Option.map_eq_some_iff] at this
  obtain ⟨⟨k', V⟩, e, rfl⟩ := this
  exact ⟨V, e⟩
theorem label_some {d lb} : c.label d = some lb ↔ c.get d = some (.label lb) := by
  unfold Core.label
  cases c.get d with
  | none => simp
  | some m => cases m <;> simp
/-- The meaning of an input reads the record at the digest that it names. -/
theorem meaning_congr (y : Node p) (hk : ∀ k, c'.runOf k = c.runOf k)
    (hg : ∀ d, Own.names (L := L) (κ := κ) (.inl (.hash y)) = some d → c'.get d = c.get d)
    (hs : ∀ k t ns, y = .batch k t ns → (∀ a, cap.number c'.starts a (ns a) = cap.number c.starts a (ns a)) ∧
      ∀ r a, (a, r, ns a) ∈ c'.starts ↔ (a, r, ns a) ∈ c.starts)
    (hn : ∀ k rid rq pub, y = .label k rid rq pub → (∀ a, cap.number c'.nonces a (rq.nonces a) = cap.number c.nonces a (rq.nonces a)) ∧
      ∀ r a, (a, r, rq.nonces a) ∈ c'.nonces ↔ (a, r, rq.nonces a) ∈ c.nonces) : c'.meaning cap y = c.meaning cap y := by
  cases y with
  | name r => rfl
  | kid => rfl
  | batch k t ns =>
    obtain ⟨h1, h2⟩ := hs k t ns rfl
    simp only [Core.meaning, hk, h1, h2]
  | label k rid rq pub =>
    obtain ⟨h1, h2⟩ := hn k rid rq pub rfl
    simp only [Core.meaning, Core.request, hk, h1, h2, hg rid rfl]
  | attempt lab g l msg => simp only [Core.meaning, Core.label, hg lab rfl]
  | keyNext d i => simp only [Core.meaning, hg d rfl]
  | next d i => simp only [Core.meaning, hg d rfl]
  | reply d e => simp only [Core.meaning, hg d rfl]
  | replies d e e' => simp only [Core.meaning, hg d rfl]
/-- The shape of each meaning. -/
inductive Gives (cap : Cap p) (c : Core p) : Node p → Meaning p → Prop
  | name r : Gives cap c (.name r) (.key r [])
  | keyNext d i r V : c.get d = some (.key r V) → Gives cap c (.keyNext d i) (.key r (V ++ [i]))
  | batch k t ns r : c.runOf k = some r → (∃ a, (a, r, ns a) ∈ c.starts) →
      Gives cap c (.batch k t ns) (.batch ⟨r, t, fun a => cap.number c.starts a (ns a)⟩ [])
  | next d i b V : c.get d = some (.batch b V) → Gives cap c (.next d i) (.batch b (V ++ [i]))
  | label k rid rq pub b : c.runOf k = some b.run → c.get rid = some (.batch b []) →
      Gives cap c (.label k rid rq pub) (.label ⟨b, c.request cap rq, pub⟩)
  | stray k rid rq pub r : c.runOf k = some r → (∃ i, (i, r, rq.nonces i) ∈ c.nonces) → Gives cap c (.label k rid rq pub) (.stray r)
  | attempt lab g l msg b : c.get lab = some (.label b) → Gives cap c (.attempt lab g l msg) (.d1 ((b, g, l), msg))
  | reply d e a : c.get d = some (.d1 a) → Gives cap c (.reply d e) (.d2 (a.1, a.2, e))
  | replies d e e' a : c.get d = some (.d2 a) → Gives cap c (.replies d e e') (.d3 (a.1, a.2.1, a.2.2, e, e'))
theorem gives {y m} (h : c.meaning cap y = some m) : Gives cap c y m := by
  cases y with
  | name r => cases h; exact .name r
  | kid => cases h
  | batch k t ns =>
    obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    split at h2
    · cases h2; exact .batch _ _ _ _ h1 ‹_›
    · cases h2
  | label k rid rq pub =>
    obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    split at h2
    · split at h2
      · next e k => cases h2; subst k; exact .label _ _ _ _ _ h1 e
      · split at h2
        · cases h2; exact .stray _ _ _ _ _ h1 ‹_›
        · cases h2
    · split at h2
      · cases h2; exact .stray _ _ _ _ _ h1 ‹_›
      · cases h2
  | attempt lab g l msg =>
    obtain ⟨b, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .attempt _ _ _ _ _ (label_some.1 h1)
  | keyNext d i =>
    obtain ⟨m', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    cases m' <;> cases h2; exact .keyNext _ _ _ _ h1
  | next d i =>
    obtain ⟨m', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    cases m' <;> cases h2; exact .next _ _ _ _ h1
  | reply d e =>
    obtain ⟨m', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    cases m' <;> cases h2; exact .reply _ _ _ h1
  | replies d e e' =>
    obtain ⟨m', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    cases m' <;> cases h2; exact .replies _ _ _ _ h1
theorem kid_eq {k k' r} (h : c.runOf k = some r) (h' : c.runOf k' = some r) : k = k' := by
  obtain ⟨V, e⟩ := runOf_some h
  obtain ⟨V', e'⟩ := runOf_some h'
  exact (Prod.mk.inj (Option.some.inj (e.symm.trans e'))).1
/-- Inputs with one meaning are equal, but for stray labels. -/
theorem gives_inj (ap : ∀ d d' m, c.get d = some m → c.get d' = some m → (∀ r, m ≠ .stray r) → d = d') {y y' m m'}
    (h : Gives cap c y m) (h' : Gives cap c y' m') (e : m = m') (hm : ∀ r, m ≠ .stray r) : y = y' := by
  cases h <;> cases h'
  all_goals try (exact absurd rfl (hm _))
  all_goals try (simp at e; done)
  case name.name => cases e; rfl
  case keyNext.keyNext h1 _ _ _ _ h2 =>
    obtain ⟨rfl, e1⟩ := Meaning.key.inj e
    obtain ⟨rfl, e2⟩ := List.append_inj' e1 rfl
    cases e2; rw [ap _ _ _ h1 h2 (by simp)]
  case batch.batch h1 _ _ _ _ _ h2 _ =>
    obtain ⟨rfl, rfl, e1⟩ := Rid.mk.inj (Meaning.batch.inj e).1
    rw [kid_eq h1 h2]; congr 1; exact funext fun a => number_inj cap _ a (congrFun e1 a)
  case next.next h1 _ _ _ _ h2 =>
    obtain ⟨rfl, e1⟩ := Meaning.batch.inj e
    obtain ⟨rfl, e2⟩ := List.append_inj' e1 rfl
    cases e2; rw [ap _ _ _ h1 h2 (by simp)]
  case label.label rq _ _ h1 g1 _ _ rq' _ _ h2 g2 =>
    obtain ⟨rfl, e1, rfl⟩ := Label.mk.inj (Meaning.label.inj e)
    obtain ⟨_, _, _, _, _⟩ := rq
    obtain ⟨_, _, _, _, _⟩ := rq'
    simp only [Core.request, Engine.Request.mk.injEq] at e1
    obtain ⟨rfl, rfl, e2, rfl, rfl⟩ := e1
    rw [kid_eq h1 h2, ap _ _ _ g1 g2 (by simp)]; congr 2; exact funext fun a => number_inj cap _ a (congrFun e2 a)
  case attempt.attempt h1 _ _ _ _ _ h2 =>
    cases e
    rw [ap _ _ _ h1 h2 (by simp)]
  case reply.reply a h1 _ _ a' h2 =>
    simp only [Meaning.d2.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, rfl⟩ := e
    obtain rfl : a = a' := Prod.ext e1 e2
    rw [ap _ _ _ h1 h2 (by simp)]
  case replies.replies a h1 _ _ _ a' h2 =>
    simp only [Meaning.d3.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3, rfl, rfl⟩ := e
    obtain rfl : a = a' := Prod.ext e1 (Prod.ext e2 e3)
    rw [ap _ _ _ h1 h2 (by simp)]
end GyreHelped.Links.OpsProof
