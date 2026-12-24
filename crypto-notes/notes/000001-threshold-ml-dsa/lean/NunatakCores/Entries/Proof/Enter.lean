import NunatakCores.Entries.Proof.Shows
/-! # The entries, a dither that shows, and the last sum -/
noncomputable section
namespace NunatakCores.Entries
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {Q : ℕ} {g : Bytes → Out} {key : Key} {e : Extra Γ}
variable {N : Notes p Γ} {X : Full p Γ} {c : Name → PMF High} {B : Book p Γ} {W : Side p Γ} {s : Seen p} {V : Vault p} {n : ℕ} {r : Request p Γ}

theorem term_split (A : Mat) (x : Draw p) (R : Vec 6 Fq) : x.term A R = entry A x.items.1.u x.masks + hiddenSum A x + R := by
  simp only [Draw.term, entry, hiddenSum]; abel
theorem Rel.begun (h : Rel Q g key N X c B W s V) (hr : B.At n r) {i} (e : N.seen (n, i) ≠ none) :
    i < r.size ∧ B.On n r ∧ X.plans (n, i) = r.plan n i ∧ X.crews (n, i) = Γ.honest r.crew := by
  obtain ⟨r', a, b⟩ := h.started _ e
  cases hr.unique a; exact b
/-- The bits of a nonce that the batch names. -/
theorem Rel.named (ok : e.Ok) (h : Rel Q g key N X c B W s V) (hr : B.At n r) (on' : B.On n r) {m} (hy : r.Has n (.nonce m))
    (made : .nonce m ∈ B.made) : X.bits m = update (W.bits m) (Γ.hidden r.crew) (V.nonces m).u ∧
    (X.nonces m).u = ∑ j ∈ Γ.signers r.crew, X.bits m j := by
  obtain ⟨r', a, -⟩ := h.inv.sound.made _ made
  rw [(h.inv.sound.under hr (on' _ (ok.parties.hidden _)) hy).unique a.under]
  exact h.bits m r' made a
theorem Rel.hiddenEq (h : Rel Q g key N X c B W s V) {a π} (e : X.plans a = π) (m u) :
    hiddenSum key.1.2 (X.draw a u) = hiddenSum key.1.2 ⟨V.items π, m, u⟩ := by
  simp only [Entries.hiddenSum, Full.draw, Vault.items, e, (h.agree.xi _).1, h.agree.cores]; rfl

/-- The entry of another signer. -/
theorem Rel.other (h : Rel Q g key N X c B W s V) (hr : B.At n r) {i j R g'} (ad : N.Admits Q (plain B) n r (.enter i j R g'))
    (ne : j ≠ Γ.hidden r.crew) (m : Pair) (w : Vec 6 Fq) (o) :
    Rel Q g key (N.note n (.enter i j R g') o)
      { X with masks := update X.masks (n, i) (update (X.masks (n, i)) j m), sums := update X.sums (n, i) (X.sums (n, i) + w) } c B
      { W with masks := update W.masks (n, i) (update (W.masks (n, i)) j m), sums := update W.sums (n, i) (W.sums (n, i) + w) } s V := by
  have ins {a l} : l ∈ (N.note n (.enter i j R g') o).ins a ↔ l ∈ N.ins a ∨ a = (n, i) ∧ l = j := by
    by_cases z : a = (n, i) <;> simp [Notes.note, z, or_comm]
  have hid {a r'} (x : B.At a.1 r') : Γ.hidden r'.crew ∈ (N.note n (.enter i j R g') o).ins a ↔ Γ.hidden r'.crew ∈ N.ins a := by
    rw [ins, or_iff_left]; rintro ⟨rfl, z⟩; cases hr.unique x; exact ne z.symm
  refine { h with
    agree := { h.agree with }, entered := fun a r' x z => ?_, void := fun a x => ?_, ins := fun a l x => ?_, masks := fun a l => ?_
    before := fun a x => ?_, after := fun a r' u x y z z' => ?_
    cap := h.cap.imp fun E x => ⟨x.1, x.2.1.trans (subset_insert _ _), x.2.2⟩ }
  · obtain ⟨b1, b2, b3, b4⟩ := h.entered a r' x z
    refine ⟨b1, ?_, (hid z).2 b3, b4⟩
    by_cases y : a = (n, i)
    · subst y; cases hr.unique z; simpa only [update_self, update_of_ne ne.symm] using b2
    · simpa only [update_of_ne y] using b2
  · simp only [Notes.note]; split_ifs; exacts [.inr (h.void a x), h.void a x]
  · rcases ins.1 x with x | ⟨rfl, rfl⟩
    · exact h.ins a l x
    · exact ⟨ad.1, fun r' z => by cases hr.unique z; exact ⟨ad.2.2.2.1, fun z => absurd z ne⟩⟩
  · by_cases y : a = (n, i)
    · subst y; simp only [update_self, update_apply]; split_ifs; exacts [.inl rfl, h.masks _ l]
    · simp only [update_of_ne y]; exact h.masks a l
  · have := h.before a fun r' z y => x r' z ((hid z).2 y)
    simp only [update_apply]; split_ifs with y
    exacts [by rw [← y, this], this]
  · by_cases k : a = (n, i)
    · subst k; cases hr.unique x
      have := h.after _ r u hr ((hid hr).1 y) (fun k => (mem_sdiff.1 ad.2.1).2 (k ▸ (mem_sdiff.1 ad.2.1).1)) z'
      simp only [update_self, Full.draw] at this ⊢
      rw [this]; abel
    · have := h.after a r' u x ((hid x).1 y) (by simpa only [Notes.note, update_of_ne k] using z) z'
      simpa only [update_of_ne k, Full.draw] using this

/-- The entry of the hidden signer, by a call or on shown values. -/
theorem Rel.own (h : Rel Q g key N X c B W s V) (hr : B.At n r) {i R g'} (ad : N.Admits Q (plain B) n r (.enter i (Γ.hidden r.crew) R g'))
    {B' s' V' R'} (m : Pair) (u : High) (w w' : Vec 6 Fq) (own : Option (Vec 6 ℕ)) (i' : Inv Q g key B' s' V')
    (sum : ¬ N.Last (n, i) r.crew (Γ.hidden r.crew) → w' = w + hiddenSum key.1.2 (X.draw (n, i) u))
    (how : (n, i) ∈ W.known ∧ u = W.dithers (n, i) ∧ B' = B ∧ s' = s ∧ V' = V ∨ n ∉ B.spoiled ∧
      B' = { B with entered := update B.entered (n, i) (some own.isNone), tries := B.tries + 1 } ∧
      s' = s.note (.enter (n, i) (r.plan n i) R') own ∧ V' = V.keep (n, i) ⟨V.items (r.plan n i), m, u⟩) (ok : e.Ok) :
    Rel Q g key (N.note n (.enter i (Γ.hidden r.crew) R g') (own, none))
      { X with masks := update X.masks (n, i) (update (X.masks (n, i)) (Γ.hidden r.crew) m), sums := update X.sums (n, i) w }
      (update c (n, i) (.pure u)) B' { W with sums := update W.sums (n, i) w' } s' V' := by
  have out : Γ.hidden r.crew ∉ N.ins (n, i) := (mem_sdiff.1 ad.2.1).2
  have un : B.entered (n, i) = none := by_contra fun x => out (h.entered _ r x hr).2.2.1
  have ins {a l} : l ∈ (N.note n (.enter i (Γ.hidden r.crew) R g') (own, none)).ins a ↔ l ∈ N.ins a ∨ a = (n, i) ∧ l = Γ.hidden r.crew := by
    by_cases z : a = (n, i) <;> simp [Notes.note, z, or_comm]
  have void {a} (x : a ∈ N.voids) : a ∈ (N.note n (.enter i (Γ.hidden r.crew) R g') (own, none)).voids := by
    simp only [Notes.note]; split_ifs; exacts [.inr x, x]
  have masks (a l) : update X.masks (n, i) (update (X.masks (n, i)) (Γ.hidden r.crew) m) a l = W.masks a l ∨
      ∃ r', B.At a.1 r' ∧ l = Γ.hidden r'.crew := by
    by_cases y : a = (n, i)
    · subst y; simp only [update_self, update_apply]; split_ifs with z; exacts [.inr ⟨r, hr, z⟩, h.masks _ l]
    · simp only [update_of_ne y]; exact h.masks a l
  have before (a) (x : ∀ r', B.At a.1 r' → Γ.hidden r'.crew ∉ (N.note n (.enter i (Γ.hidden r.crew) R g') (own, none)).ins a) :
      update W.sums (n, i) w' a = update X.sums (n, i) w a := by
    have y : a ≠ (n, i) := by rintro rfl; exact x r hr (ins.2 (.inr ⟨rfl, rfl⟩))
    simp only [update_of_ne y]; exact h.before a fun r' z k => x r' z (ins.2 (.inl k))
  have after (a r' u') (x : B.At a.1 r') (y : Γ.hidden r'.crew ∈ (N.note n (.enter i (Γ.hidden r.crew) R g') (own, none)).ins a)
      (z : (N.note n (.enter i (Γ.hidden r.crew) R g') (own, none)).ins a ≠ Γ.honest r'.crew) (z' : update c (n, i) (.pure u) a = .pure u') :
      update W.sums (n, i) w' a = update X.sums (n, i) w a + Entries.hiddenSum key.1.2 (X.draw a u') := by
    by_cases k : a = (n, i)
    · subst k; cases hr.unique x
      simp only [update_self] at z' ⊢
      rw [← pure_inj z']; exact sum (by simpa only [Notes.note, update_self, Notes.Last] using z)
    · simp only [update_of_ne k] at z' ⊢
      exact h.after a r' u' x ((ins.1 y).resolve_right fun o => k o.1) (by simpa only [Notes.note, update_of_ne k] using z) z'
  rcases how with ⟨k, rfl, rfl, rfl, rfl⟩ | ⟨sp, rfl, rfl, rfl⟩
  · rw [← (h.known _ k).1, update_eq_self] at after ⊢
    refine { h with
      agree := { h.agree with }, entered := fun a r' x z => ?_, void := fun a x => void (h.void a x), ins := fun a l x => ?_
      masks := masks, before := before, after := after, cap := h.cap.imp fun E x => ⟨x.1, x.2.1.trans (subset_insert _ _), x.2.2⟩ }
    · obtain ⟨b1, b2, b3, b4⟩ := h.entered a r' x z
      exact ⟨b1, by simpa only [update_of_ne (show a ≠ (n, i) by rintro rfl; exact x un)] using b2, ins.2 (.inl b3), b4⟩
    · rcases ins.1 x with x | ⟨rfl, rfl⟩
      · exact h.ins a l x
      · exact ⟨ad.1, fun r' z => by cases hr.unique z; exact ⟨ad.2.2.2.1, fun _ => .inr k⟩⟩
  · have nk : (n, i) ∉ W.known := fun k => sp (h.known _ k).2.1
    obtain ⟨b1, b2, b3, -⟩ := h.begun hr ad.1
    refine { h with
      inv := i', agree := { h.agree with grids := fun a => ?_, plans := fun a => ?_ }, fresh := fun a x y z => ?_
      entered := fun a r' x z => ?_, known := fun a x => ?_, void := fun a x => ?_, ins := fun a l x => ?_
      masks := masks, before := before, after := after, cap := ?_ }
    · by_cases k : a = (n, i)
      · subst k; simp [Seen.note]
      · simpa only [Seen.note, update_of_ne k] using h.agree.grids a
    · by_cases k : a = (n, i)
      · subst k; simp only [Seen.note, update_self]; exact fun _ => b3
      · simpa only [Seen.note, update_of_ne k] using h.agree.plans a
    · have k : a ≠ (n, i) := by rintro rfl; simp at y
      rw [update_of_ne k]; exact h.fresh a x (by simpa only [update_of_ne k] using y) z
    · by_cases k : a = (n, i)
      · subst k; cases hr.unique z
        simp only [update_self, Vault.keep, true_and]
        exact ⟨ins.2 (.inr ⟨rfl, rfl⟩), fun np _ y hy =>
          h.inv.sound.unshown ok.parties hr (B.pending_of (b2 _ (ok.parties.hidden _)) (np _)) sp hy.has⟩
      · obtain ⟨c1, c2, c3, c4⟩ := h.entered a r' (by simpa only [update_of_ne k] using x) z
        simp only [update_of_ne k, Vault.keep]; exact ⟨c1, c2, ins.2 (.inl c3), c4⟩
    · have k : a ≠ (n, i) := by rintro rfl; exact nk x
      simp only [update_of_ne k]; exact h.known a x
    · by_cases k : a = (n, i)
      · subst k
        have : own = none := by simpa using x
        simp [Notes.note, this]
      · exact void (h.void a (by simpa only [update_of_ne k] using x))
    · have up {a} (x : B.entered a ≠ none) : update B.entered (n, i) (some own.isNone) a ≠ none := by
        rw [update_apply]; split_ifs; exacts [nofun, x]
      rcases ins.1 x with x | ⟨rfl, rfl⟩
      · exact ⟨(h.ins a l x).1, fun r' z => ⟨((h.ins a l x).2 r' z).1, fun y => (((h.ins a l x).2 r' z).2 y).imp_left up⟩⟩
      · exact ⟨ad.1, fun r' z => by cases hr.unique z; exact ⟨ad.2.2.2.1, fun _ => .inl (by simp)⟩⟩
    · obtain ⟨E, c1, c2, c3⟩ := h.cap
      refine ⟨insert (n, i) E, by rw [card_insert_of_notMem fun k => c3 _ k un, c1], insert_subset_insert _ c2, fun a x => ?_⟩
      dsimp only; rw [update_apply]; split_ifs with k
      exacts [nofun, c3 a ((mem_insert.1 x).resolve_left k)]
theorem Rel.room (h : Rel Q g key N X c B W s V) {a} (un : B.entered a = none) (cap : #(insert a N.begun) ≤ Q) : B.tries < Q := by
  obtain ⟨E, c1, c2, c3⟩ := h.cap
  have := card_le_card (insert_subset_insert a c2)
  rw [card_insert_of_notMem fun k => c3 _ k un] at this; omega

/-- A dither shows that no call has read. -/
theorem Rel.dither (h : Rel Q g key N X c B W s V) {a} (sp : a.1 ∈ B.spoiled) (st : N.seen a ≠ none) (un : B.entered a = none)
    (nk : a ∉ W.known) (u : High) :
    Rel Q g key N X (update c a (.pure u)) B { W with dithers := update W.dithers a u, known := insert a W.known } s V := by
  refine { h with
    fresh := fun a' x y z => ?_, entered := fun a' r' x z => ?_, known := ?_
    ins := fun a j x => ⟨(h.ins a j x).1, fun r' z => ⟨((h.ins a j x).2 r' z).1, fun w => (((h.ins a j x).2 r' z).2 w).imp_right .inr⟩⟩
    after := fun a' r' u' x y z => ?_, shown := ⟨h.shown.1, h.shown.2.1, h.shown.2.2.trans (Set.subset_insert _ _)⟩ }
  · rw [update_of_ne fun k => z (.inl k)]; exact h.fresh a' x y fun k => z (.inr k)
  · obtain ⟨c1, c2, c3, c4⟩ := h.entered a' r' x z
    exact ⟨by rwa [update_of_ne (by rintro rfl; exact x un)], c2, c3, fun y k => c4 y fun o => k (.inr o)⟩
  · rintro a' (rfl | x)
    · exact ⟨by simp only [update_self], sp, st, fun _ _ x => absurd un x⟩
    · simp only [update_of_ne (show a' ≠ a by rintro rfl; exact nk x)]; exact h.known a' x
  · rw [update_of_ne (by rintro rfl; exact (((h.ins _ _ y).2 r' x).2 rfl).elim (· un) nk)]; exact h.after a' r' u' x y z

/-- The last sum is the hidden signer's term plus those of the others. -/
theorem Rel.released (ok : e.Ok) (h : Rel Q g key N X c B W s V) (hr : B.At n r) {i} (en : B.entered (n, i) ≠ none) :
    released (X.crews (n, i)) (X.masks (n, i)) (X.bits (X.plans (n, i)).nonce) = (V.draw s (n, i)).release +
      released ((Γ.honest r.crew).erase (Γ.hidden r.crew)) (W.masks (n, i)) (W.bits (r.plan n i).nonce) := by
  obtain ⟨-, e2, e3, -⟩ := h.entered _ r en hr
  obtain ⟨b1, b2, b3, b4⟩ := h.begun hr (h.ins _ _ e3).1
  have nm : r.Names n i (.nonce (r.plan n i).nonce) := ⟨b1, .inl rfl⟩
  have bits := (h.named ok hr b2 nm.has (((h.ins _ _ e3).2 r hr).1 _ nm)).1
  funext l
  simp only [Entries.released, b3, b4, Pi.add_apply, ← add_sum_erase _ _ (ok.parties.hidden r.crew), bits, update_self, e2, Draw.release,
    Vault.draw, h.inv.exact.copies, Option.getD_none, Vault.items, h.inv.linked.plan _ r en hr]
  refine congrArg _ (sum_congr rfl fun j hj => ?_)
  rw [update_of_ne (ne_of_mem_erase hj), (h.masks _ j).resolve_right fun ⟨r', x, z⟩ => by
    cases hr.unique x; exact ne_of_mem_erase hj z]
end NunatakCores.Entries
