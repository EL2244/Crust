import GyreHelped.Links.Proof.Follow.HandoffNonce
/-! # Labels, nonces and masks -/
noncomputable section
namespace GyreHelped.Links.Hand
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w w' : St p L κ} {s t s' t' : State p L}
  {α β : Type}

theorem sim_right {c : Code p L κ α} {P : α → Unit → St p L κ → Prop} (b : β) (h : X.Sim c (pure ()) w P) :
    X.Sim c (pure b) w fun a b' w' => b' = b ∧ P a () w' := fun hb => ⟨rfl, h hb⟩
theorem up_calm {T} (k : Calm T w w') {r a} (h : w.Up r a) : w'.Up r a := by unfold St.Up at h ⊢; rw [k.ends]; exact h
theorem calm_none (F : Facts X) (h : Rel X w s t) (hw : Wire X w') (k : Calm ∅ w w') : Rel X w' s t :=
  F.calm _ _ _ _ _ h hw k fun _ _ _ _ e => e.elim
theorem label_get {c : Core p} {d lb} (e : c.label d = some lb) : c.get d = some (.label lb) := by
  obtain ⟨m, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  cases m <;> simp_all
theorem get_label {c : Core p} {d lb} (e : c.get d = some (.label lb)) : c.label d = some lb := by simp [Core.label, e]
/-- A set of senders that meets the rules holds an honest helper. -/
theorem honest_sender (ok : p.Ok) {rq : Request p} (h : rq.Rules) : ∃ a ∈ rq.senders, a ∉ p.Ch := by
  by_contra hn
  push_neg at hn
  have h1 : #rq.senders ≤ #p.Ch := card_le_card hn
  have h2 : #rq.senders ≤ p.M := by simpa using card_le_univ rq.senders
  have := ok.2.2.2.2.1
  have := h.2.2.2.2.2
  omega
/-- The number of an honest nonce is its place in the list. -/
theorem number_eq {ι : Type} {l : List (ι × Run p × Digest)} (nd : (l.map fun y => (y.1, y.2.2)).Nodup) {k : ℕ} {a r v}
    (hk : l[k]? = some (a, r, v)) (hc : k < X.cap.n) : (X.cap.number l a v).val = k := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hk
  have : l.findIdx (fun y => y.1 = a ∧ y.2.2 = v) = k := by
    rw [List.findIdx_eq lt]
    refine ⟨by simp [e], fun j hj => ?_⟩
    have lj : j < l.length := hj.trans lt
    simp only [decide_eq_false_iff_not]
    intro hy
    have := (List.nodup_iff_injective_getElem.1 nd) (a₁ := ⟨j, by simpa using lj⟩) (a₂ := ⟨k, by simpa using lt⟩)
      (by simp [e, hy.1, hy.2])
    exact hj.ne (congrArg Fin.val this)
  simp only [Cap.number, this, dif_pos (And.intro lt hc)]
/-- The meaning of a label that a signer hashes with its own live nonce. -/
theorem label_meaning (F : Facts X) (hw : Wire X w) {kid rid rq pub r V i} (kd : w.c.kids r = some (kid, V))
    (hn : (i, r, rq.nonces i) ∈ w.c.nonces) (hy : Node.label kid rid rq pub ∈ w.c.hashed) :
    w.c.get (X.h (.label kid rid rq pub)) = some (.stray r) ∨
      ∃ b : Rid p, b.run = r ∧ w.c.get (X.h (.label kid rid rq pub)) = some (.label ⟨b, w.c.request X.cap rq, pub⟩) := by
  rw [hw.current _ hy]
  simp only [Core.meaning, F.runOf w r _ hw kd, Option.bind_some]
  split
  · split
    · exact .inr ⟨_, ‹_›, rfl⟩
    · exact .inl (if_pos ⟨i, hn⟩)
  · exact .inl (if_pos ⟨i, hn⟩)
theorem value_handoff (F : Facts X) {c : Core p} {lab lb r} (e : c.label lab = some lb) (hr : lb.rid.run = r) (a j g) :
    c.value (L := L) r (party (.inl a)) (party (.inr j)) (.handoff lab g) = some ⟨.stream lb g a j, rfl⟩ := by
  simp only [Core.value, e, Option.bind_some, if_pos hr, F.helper, Role.helper, (F.holder j).1, Option.map_some]
/-- One mask between a sender and a signer, read by the one of them that is `me`. -/
theorem sim_mask (O : Ops X) (F : Facts X) (hw : Wire X w) {lab lb r} (e : w.c.label lab = some lb) (hr : lb.rid.run = r) (a j g)
    (out : Bool) {me peer : Role p} (hm : me = if out then .inl a else .inr j) (hp : peer = if out then .inr j else .inl a)
    (up : w.Up r me) (c : Prop) {_ : Decidable (c ∧ True)} {_ : Decidable (c ∧ peer.Bad)} :
    X.Sim (if c ∧ True then use r me peer out (.handoff lab g) else pure 0)
      (if c ∧ peer.Bad then use r me peer out (.handoff lab g) else pure 0) w fun u v w' =>
      (((peer.Bad → v = u) ∧ (¬ peer.Bad → v = 0)) ∧ (c → ¬ peer.Bad → u = X.g (.inr (.stream lb g a j))) ∧ (¬ c → u = 0)) ∧
        Wire X w' ∧ Calm ∅ w w' := by
  by_cases hc : c
  swap
  · rw [if_neg fun h => hc h.1, if_neg fun h => hc h.1]
    exact .pure fun _ => ⟨⟨⟨fun _ => rfl, fun _ => rfl⟩, fun h => (hc h).elim, fun _ => rfl⟩, hw, .refl ..⟩
  rw [if_pos ⟨hc, trivial⟩]
  by_cases hb : peer.Bad
  · rw [if_pos ⟨hc, hb⟩]
    exact (O.useBad w r me peer out _ hw hb).mono fun u v w' k =>
      ⟨⟨⟨fun _ => k.1.symm, fun h => (h hb).elim⟩, fun _ h => (h hb).elim, fun h => (h hc).elim⟩, k.2⟩
  · rw [if_neg fun h => hb h.2]
    refine (sim_right 0 (O.useGood w r me peer out (.handoff lab g) hw up hb (by
      simp only [Core.runIn, label_get e, Option.map_some, Meaning.run, hr]))).mono fun u v w' k =>
      ⟨⟨⟨fun h => (hb h).elim, fun _ => k.1⟩, fun _ _ => ?_, fun h => (h hc).elim⟩, k.2.2⟩
    refine k.2.1 ⟨.stream lb g a j, rfl⟩ ?_
    have := value_handoff (L := L) F e hr a j g
    cases out <;> simp only [hm, hp] <;> exact this
theorem getD_of_forall {ι : Type} {l : List ℕ} {v v' : List (ι → α)} [Zero α] {S : ℕ → (ι → α) → (ι → α) → Prop}
    (h : v.length = l.length ∧ v'.length = l.length ∧ ∀ (k : ℕ) (i : ℕ) a b, l[k]? = some i → v[k]? = some a → v'[k]? = some b → S i a b)
    (g : ℕ) : g ∈ l ∧ S g (v.getD (l.idxOf g) 0) (v'.getD (l.idxOf g) 0) ∨
      g ∉ l ∧ v.getD (l.idxOf g) 0 = 0 ∧ v'.getD (l.idxOf g) 0 = 0 := by
  by_cases hg : g ∈ l
  · have lt := List.idxOf_lt_length_of_mem hg
    refine .inl ⟨hg, h.2.2 (l.idxOf g) g _ _ (by simp [lt]) ?_ ?_⟩
    · rw [List.getD_eq_getElem _ _ (h.1 ▸ lt)]; simp
    · rw [List.getD_eq_getElem _ _ (h.2.1 ▸ lt)]; simp
  · rw [List.idxOf_eq_length hg]
    exact .inr ⟨hg, List.getD_eq_default _ _ h.1.le, List.getD_eq_default _ _ h.2.1.le⟩
end GyreHelped.Links.Hand
