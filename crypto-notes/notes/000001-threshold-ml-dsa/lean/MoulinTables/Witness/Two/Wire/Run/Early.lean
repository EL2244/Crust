import MoulinTables.Witness.Two.Wire.Run.Commit

/-! # Key generation and the stock run alike on the ideal steps and on messages -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores.Wire.Witness.Run (Joint)
open MoulinTables.Wire.Witness (joint_left)
open Honest (parties)
variable {p : Profile} {R : Rings p} {α β : Type} (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) (C C' : Finset p.Party) (Q : ℕ)

/-- Both runs of `A` give one result, and end in states that meet `P`. -/
def Both (A : Adversary p α) (s : Book p × Vault p) (t : Tally R × Desk R × Vault p)
    (P : α → Book p × Vault p → Tally R × Desk R × Vault p → Prop) : Prop :=
  Joint (fun r r' => r.1 = r'.1 ∧ P r.1 r.2 r'.2) (lawWith (idealHost H key C Q) A s) (lawWith (clerkHost H g key C C' Q 0) A t)
variable {H g key C C' Q} {s : Book p × Vault p} {t : Tally R × Desk R × Vault p}
theorem Both.pure {a : α} {P} (h : P a s t) : Both H g key C C' Q (pure a) s t P := Joint.pure ⟨rfl, h⟩
theorem Both.bind {A : Adversary p β} {f : β → Adversary p α} {M P} (h : Both H g key C C' Q A s t M)
    (h' : ∀ b s t, M b s t → Both H g key C C' Q (f b) s t P) : Both H g key C C' Q (A >>= f) s t P := by
  rw [Both, lawWith_seq, lawWith_seq]
  exact Joint.bind h fun r r' e => e.1 ▸ h' _ _ _ e.2
theorem Both.mono {A : Adversary p α} {P P'} (h : Both H g key C C' Q A s t P) (i : ∀ a s t, P a s t → P' a s t) : Both H g key C C' Q A s t P' :=
  Joint.mono h fun _ _ e => ⟨e.1, i _ _ _ e.2⟩
theorem Both.forM {ι : Type} {f : ι → Adversary p Unit} {Inv : List ι → Book p × Vault p → Tally R × Desk R × Vault p → Prop} (l : List ι)
    (step : ∀ j rest s t, Inv (j :: rest) s t → Both H g key C C' Q (f j) s t fun _ => Inv rest) (h : Inv l s t) :
    Both H g key C C' Q (l.forM f) s t fun _ => Inv [] := by
  induction l generalizing s t with
  | nil => exact .pure h
  | cons j l ih => exact (step j l s t h).bind fun _ _ _ i => ih i
theorem Both.mapM {ι : Type} {f : ι → Adversary p α} {Inv : List ι → Book p × Vault p → Tally R × Desk R × Vault p → Prop} (l : List ι)
    (step : ∀ j rest s t, Inv (j :: rest) s t → Both H g key C C' Q (f j) s t fun _ => Inv rest) (h : Inv l s t) :
    Both H g key C C' Q (l.mapM f) s t fun _ => Inv [] := by
  induction l generalizing s t with
  | nil => rw [List.mapM_nil]; exact .pure h
  | cons j l ih => rw [List.mapM_cons]; exact (step j l s t h).bind fun _ _ _ i => (ih i).bind fun _ _ _ i => .pure i

theorem ideal_ask (x : Call p) (B : Book p) (V : Vault p) : lawWith (idealHost H key C Q) (ask x) (B, V) =
    (lawWith (Honest.beside H key) (Book.step C ∅ Q x B) V).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
theorem clerk_ask (x : Call p) (T : Tally R) (W : Desk R) (V : Vault p) : lawWith (clerkHost H g key C C' Q 0) (ask x) (T, W, V) =
    (lawWith (wire H g key C C' Q) (clerk C Q 0 (.inr x) T) (W, V)).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
theorem Fresh.desk (h : Fresh g key C C' s t) : t.2.1.book = s.1 := by
  rw [h.twin.book, show t.2.1.book.records = s.1.records from funext fun n => ((h.twin.records n).2 (h.none.2.2.1 n)).trans (h.none.2.2.1 n).symm,
    h.none.2.2.2.2, ← h.none.2.2.2.1]
/-- A step that leaves lists alone. -/
theorem Fresh.next (h : Fresh g key C C' s t) {B : Book p} {W : Desk R} {T : Tally R} (V : Vault p) (f : B.Sound C C')
    (hm : ∀ j y, B.mark j y ≠ Option.none → y ∈ B.made) (hl : B.lists = s.1.lists) (hd : B.called = s.1.called) (hr : B.records = s.1.records)
    (hp : B.passed = s.1.passed) (hk : ∀ k ∈ B.key, k = key.pub) (hW : W.book = B) (hn : ∀ y, W.at' y = {})
    (hc : ∀ j ∈ p.preparers \ C, ∀ a, (j, a) ∈ W.committed ↔ a ∈ B.committed) (hT : T.book = B) (st : Stored g key C C' V B T) :
    Fresh g key C C' (B, V) (T, W, V) :=
  ⟨rfl, ⟨by rw [hW], fun n => by rw [hW], hn, hc, hk⟩, hT, f, h.views.change B hd (by simp [hl]) hm fun n => by rw [hr], st,
    hl ▸ h.none.1, hd ▸ h.none.2.1, hr ▸ h.none.2.2.1, hp ▸ h.none.2.2.2.1, by rw [hW, hp]; exact h.none.2.2.2.1⟩
theorem Stored.keep {V V' : Vault p} {B B' : Book p} {T T' : Tally R} (h : Stored g key C C' V B T) (c : B'.committed = B.committed)
    (m : T'.msg = T.msg) (v : ∀ a ∈ B.committed, V'.attempts a = V.attempts a) : Stored g key C C' V' B' T' := fun a ha j hj => by
  obtain ⟨x, y⟩ := h a (c ▸ ha) j hj
  obtain ⟨z, w⟩ := rows_congr (g := g) (C := C) (C' := C') (J := plainJob R key V 0 []) (J' := plainJob R key V' 0 []) (a := a) rfl
    (by simp only [plainJob, values, v a (c ▸ ha)]) j
  exact ⟨m ▸ x.trans z, m ▸ y.trans w⟩
theorem step_eq {B : Book p} {F : Finset p.Party} {k} (h : B.key = some k) (x : Call p) : Book.step C F Q x B = B.act C F Q k x := by
  simp only [Book.step, h]
/-- A call that the game on messages passes on with no message. -/
theorem passes (h : Fresh g key C C' s t) (x : Call p) (hx : ∀ T : Tally R, clerk C Q 0 (.inr x) T = relay' x >>= fun r => mirror C Q T (0, none) x r.1)
    (nr : ∀ j n i, x ≠ .reclaim j n i) (q : ∀ B r, (t.2.1.note (fun _ => {}) B x r).2 = none) (ad : t.2.1.Admits x)
    (same : lawWith (faint H key) (Book.step C ∅ Q x s.1) s.2 = lawWith (Honest.beside H key) (Book.step C ∅ Q x s.1) s.2)
    {P : x.Reply → Book p × Vault p → Tally R × Desk R × Vault p → Prop}
    (again : ∀ o ∈ (lawWith (Honest.beside H key) (Book.step C ∅ Q x s.1) s.2).support, let n := t.2.1.note (fun _ => {}) o.1.2 x o.1.1
      n.1.book.key = s.1.key ∧ lawWith (heard H key (told C t.1 (0, none) x o.1.1)) (Book.step C ∅ Q x s.1) o.2 = .pure o ∧
        P o.1.1 (o.1.2, o.2) ({ t.1 with book := o.1.2 }, n.1, o.2)) : Both H g key C C' Q (ask x) s t P := by
  obtain ⟨B, V⟩ := s; obtain ⟨T, W, V'⟩ := t
  obtain rfl : V' = V := h.vault
  obtain rfl : T.book = B := h.book
  have b : W.book = T.book := h.desk
  rw [Both, ideal_ask, clerk_ask, hx, lawWith_seq, wire_quiet _ _ _ _ _ _ _ _ _ ad q, b, step_any C Q C' ∅ nr, same, PMF.bind_map, PMF.map_bind,
    ← PMF.bind_pure_comp]
  refine (Joint.diag (Rel := fun a b => a = b ∧ a ∈ _) fun a ha => ⟨rfl, ha⟩).bind ?_
  rintro o _ ⟨rfl, ho⟩
  obtain ⟨a₁, a₂, a₃⟩ := again o ho
  simp only [comp_apply]
  rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ a₁, a₂, PMF.pure_map, PMF.pure_map]
  exact .pure ⟨rfl, a₃⟩

/-- The state between the calls of the stock: the key stands, committed attempts were made, and the attempts that were made meet `M`. -/
def Stocked (g : (z : Table R) → z.Val) (key : Key) (C C' : Finset p.Party) (k : Public) (M : Name → Prop) (s : Book p × Vault p)
    (t : Tally R × Desk R × Vault p) : Prop :=
  Fresh g key C C' s t ∧ s.1.key = some k ∧ (∀ a ∈ s.1.committed, .attempt a ∈ s.1.made) ∧ ∀ a, .attempt a ∈ s.1.made → M a
variable {k : Public} {M : Name → Prop}
/-- Nothing changes. -/
theorem Stocked.stay (h : Stocked g key C C' k M s t) {W : Desk R} (hW : W.book = s.1) (hn : ∀ y, W.at' y = {}) (hc : W.committed = t.2.1.committed) :
    Stocked g key C C' k M (s.1, s.2) ({ t.1 with book := s.1 }, W, s.2) :=
  ⟨h.1.next _ h.1.sound h.1.views.made rfl rfl rfl rfl h.1.twin.keyed hW hn (hc ▸ h.1.twin.committed) rfl (h.1.stored.keep rfl rfl fun _ _ => rfl), h.2⟩
theorem Stocked.coin (h : Stocked g key C C' k M s t) (n : Name) : Both H g key C C' Q (ask (.coin n)) s t fun _ => Stocked g key C C' k M := by
  refine passes h.1 (.coin n) (fun _ => rfl) nofun (fun _ _ => rfl) trivial ?_ fun o ho => ?_ <;> simp only [step_eq h.2.1, Book.act] at *
  · split_ifs
    · rfl
    · simp only [lawWith_map, vault, lawWith_call]; rfl
  · split_ifs at ho ⊢
    · obtain rfl := mem_lawWith_pure.1 ho
      exact ⟨rfl, rfl, h.stay rfl h.1.twin.named rfl⟩
    · obtain ⟨r, hr, rfl⟩ := mem_lawWith_map.1 ho
      have v : r.2.attempts = s.2.attempts := by
        rw [vault, lawWith_call] at hr
        obtain ⟨κ, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        rw [(PMF.mem_support_pure_iff ..).1 hr]
      refine ⟨rfl, by simp only [lawWith_map, vault, lawWith_call, heard, PMF.pure_map], h.1.next _
        (h.1.sound.same _ rfl rfl rfl rfl rfl Set.Subset.rfl) (fun j y e => .inr (h.1.views.made j y e)) rfl rfl rfl rfl h.1.twin.keyed rfl h.1.twin.named
        h.1.twin.committed rfl (h.1.stored.keep rfl rfl fun _ _ => congrFun v _), h.2.1, fun a ha => .inr (h.2.2.1 a ha),
        fun a ha => h.2.2.2 a (ha.resolve_left nofun)⟩
theorem Stocked.attempt (h : Stocked g key C C' k M s t) {a : Name} (ha : ¬ M a) (v) : Both H g key C C' Q (ask (.attempt a v)) s t fun _ s t =>
    Stocked g key C C' k (fun b => M b ∨ b = a) s t ∧ .attempt a ∈ s.1.made ∧ ∀ j, s.1.mark j (.attempt a) = none := by
  have new : .attempt a ∉ s.1.made := fun e => ha (h.2.2.2 a e)
  refine passes h.1 (.attempt a v) (fun _ => rfl) nofun (fun _ _ => rfl) trivial ?_ fun o ho => ?_ <;> simp only [step_eq h.2.1, Book.act, if_neg new] at *
  · simp only [lawWith_map, vault, lawWith_call]; rfl
  · obtain ⟨r, hr, rfl⟩ := mem_lawWith_map.1 ho
    have w (b) (hb : b ≠ a) : r.2.attempts b = s.2.attempts b := by
      rw [vault, lawWith_call] at hr
      simp only [Honest.beside, Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hr
      exact update_of_ne hb ..
    refine ⟨rfl, by simp only [lawWith_map, vault, lawWith_call, heard, PMF.pure_map]; rfl, ⟨h.1.next _
      (h.1.sound.same _ rfl rfl rfl rfl rfl Set.Subset.rfl) (fun j y e => .inr (h.1.views.made j y e)) rfl rfl rfl rfl h.1.twin.keyed rfl h.1.twin.named
      h.1.twin.committed rfl (h.1.stored.keep rfl rfl fun b hb => w b fun e => new (e ▸ h.2.2.1 b hb)), h.2.1, fun b hb => .inr (h.2.2.1 b hb),
      fun b hb => hb.elim (fun e => .inr (Item.attempt.inj e)) fun e => .inl (h.2.2.2 b e)⟩, Set.mem_insert .., fun j => ?_⟩
    by_contra e; exact new (h.1.views.made j _ e)
theorem Stocked.hold (h : Stocked g key C C' k M s t) (j : p.Party) (y : Item) : Both H g key C C' Q (ask (.hold j y)) s t fun _ s' t' =>
    Stocked g key C C' k M s' t' ∧ s'.1.made = s.1.made ∧ ∀ a, y = .attempt a → ∀ l, s'.1.mark l y =
      if (j ∈ p.preparers \ C ∧ y ∈ s.1.made ∧ s.1.mark j y = none) ∧ l = j then some .waits else s.1.mark l y := by
  refine passes h.1 (.hold j y) (fun _ => rfl) nofun (fun _ _ => rfl) trivial ?_ fun o ho => ?_ <;> simp only [step_eq h.2.1, Book.act] at *
  · rfl
  obtain rfl := mem_lawWith_pure.1 ho
  have n (B : Book p) (z) : (t.2.1.note (fun _ => {}) B (.hold j y) ()).1.at' z = {} := by
    have := h.1.twin.named z
    simp only [Desk.note, Desk.at'] at this ⊢
    split_ifs
    exacts [this, this]
  split_ifs with c
  · refine ⟨rfl, rfl, ⟨h.1.next _ (h.1.sound.mark _ rfl rfl rfl rfl rfl rfl (mem_sdiff.1 c.1).2 (by simp [c.2.2]) (by simp [c.2.2]) ?_ ?_) (fun l z e => ?_)
      rfl rfl rfl rfl h.1.twin.keyed rfl (n _) h.1.twin.committed rfl (h.1.stored.keep rfl rfl fun _ _ => rfl), h.2⟩, rfl, fun a e l => ?_⟩
    · cases y <;> simp
    · rintro a rfl; simp
    · rw [Book.setMarks_mark] at e
      split_ifs at e with u
      · by_cases w : z = y
        exacts [w ▸ c.2.1, h.1.views.made j z (by rwa [update_of_ne w] at e)]
      · exact h.1.views.made l z e
    · subst e
      simp only [Book.setMarks_mark, c, true_and]
      split_ifs
      exacts [update_self .., rfl]
  · exact ⟨rfl, rfl, h.stay rfl (n _) rfl, rfl, fun a _ l => (if_neg fun x => c x.1).symm⟩
theorem Stocked.take (h : Stocked g key C C' k M s t) {j : p.Party} (hj : j ∈ p.preparers \ C) (a w) :
    Both H g key C C' Q (ask (.take j a w)) s t fun _ => Stocked g key C C' k M := by
  by_cases ad : a ∈ s.1.committed
  · refine passes h.1 (.take j a w) (fun _ => rfl) nofun (fun _ _ => rfl) ((h.1.twin.committed j hj a).2 ad) ?_ fun o ho => ?_ <;>
      simp only [step_eq h.2.1, Book.act] at *
    · rfl
    obtain rfl := mem_lawWith_pure.1 ho
    split_ifs with c
    · refine ⟨rfl, rfl, h.1.next _ (h.1.sound.mark (j := j) (y := .attempt a) (m := .free) _ rfl rfl rfl rfl rfl rfl (mem_sdiff.1 hj).2
        (by simp [c.1]) (by simp [c.1]) (by simp) fun _ z _ => Item.attempt.inj z ▸ ad) (fun l z e => ?_) rfl rfl rfl rfl h.1.twin.keyed rfl
        h.1.twin.named h.1.twin.committed rfl (h.1.stored.keep rfl rfl fun _ _ => rfl), h.2⟩
      change (s.1.setMarks j _).mark l z ≠ none at e
      rw [Book.setMarks_mark] at e
      split_ifs at e with u
      · by_cases w : z = .attempt a
        exacts [w ▸ h.2.2.1 a ad, h.1.views.made j z (by rwa [update_of_ne w] at e)]
      · exact h.1.views.made l z e
    · exact ⟨rfl, rfl, h.stay rfl h.1.twin.named rfl⟩
  · obtain ⟨B, V⟩ := s; obtain ⟨T, W, V'⟩ := t
    obtain rfl : V' = V := h.1.vault
    obtain rfl : T.book = B := h.1.book
    have b : W.book = T.book := h.1.desk
    have hk : T.book.key = some k := h.2.1
    rw [Both, ideal_ask, clerk_ask, clerk, lawWith_seq, wire_refused H g key C C' Q (.take j a w) W V' fun e => ad ((h.1.twin.committed j hj a).1 e), PMF.pure_bind,
      law_mirror _ _ _ _ _ _ _ _ _ _ _ _ (by rw [b])]
    simp only [step_eq hk, Book.act, show a ∉ T.book.committed from ad, and_false, if_false, lawWith_pure, PMF.pure_map]
    exact .pure ⟨trivial, h⟩
    all_goals nofun
variable {ε : ℝ}
theorem Stocked.commit (hp : p.Ok) {v : Choices p} (hw : Wired (R := R) C C' ε v key) (h : Stocked g key C C' k M s t) (a : Name)
    (all : ∀ j ∈ p.preparers \ C, s.1.mark j (.attempt a) = some .waits) :
    Both H g key C C' Q (ask (.commit a (v.points a))) s t fun _ => Stocked g key C C' k M := by
  obtain ⟨hR, hC, hf, pan, -⟩ := hw
  obtain ⟨h1, h2, -, h3⟩ := pan a
  obtain ⟨B, V⟩ := s; obtain ⟨T, W, V'⟩ := t
  obtain rfl : V' = V := h.1.vault
  obtain rfl : T.book = B := h.1.book
  have b : W.book = T.book := h.1.desk
  have hk : T.book.key = some k := h.2.1
  obtain rfl : k = key.pub := h.1.twin.keyed k hk
  have tw := h.1.twin
  rw [Both, ideal_ask, clerk_ask, clerk, lawWith_seq, h3]
  by_cases c : .attempt a ∈ T.book.made ∧ a ∉ T.book.committed ∧ T.book.tries < Q ∧ (Named.split (R := R) C' {} a).Sums C a
  · let B' : Book p := { T.book with committed := insert a T.book.committed, tries := T.book.tries + 1 }
    have e : lawWith (wire H g key C C' Q) (commits a (p.preparers \ C).toList T) (W, V') =
        lawWith (wire H g key C C' Q) (commits a (p.preparers \ C).toList T) ({ W with book := B' }, V') := by
      obtain ⟨j, hj, hj'⟩ : ∃ j, j ∈ p.wide a 0 ∧ j ∉ C := exists_mem_notMem_of_card_lt_card (by
        have := (hp.panels a).1 0; have := hp.sizes.2.2.1; have := card_le_card hC; omega)
      rcases e : (p.preparers \ C).toList with _ | ⟨i, L⟩
      · exact absurd (mem_toList.2 (mem_sdiff.2 ⟨h1 0 hj, hj'⟩)) (by simp [e])
      have hi : i ∈ p.preparers \ C := mem_toList.1 (by simp [e])
      have w : W.Waits i a := ⟨b ▸ all i hi, fun x => c.2.1 ((tw.committed i hi a).1 x)⟩
      rw [commits, lawWith_seq, lawWith_seq, law_commit C C' H g Q a i W V' (b ▸ hk) (tw.named _),
        law_commit C C' H g Q a i { W with book := B' } V' hk (tw.named _)]
      have e₁ : afterCommit C Q W.book a (Named.split (R := R) C' {} a) = B' := by rw [b]; exact if_pos c
      have e₂ : afterCommit C Q B' a (Named.split (R := R) C' {} a) = B' := if_neg fun x => x.2.1 (Set.mem_insert ..)
      simp only [e₁, e₂]
      rw [if_pos ⟨w, Set.mem_insert ..⟩, if_pos ⟨⟨all i hi, w.2⟩, Set.mem_insert ..⟩]
      simp only [commitOf, jobAt, Desk.setting, Desk.at', b]; rfl
    rw [e, PMF.map_bind]
    simp only [step_eq hk, Book.act, if_pos c, lawWith_map, vault, lawWith_call, Honest.beside, Vault.answer, PMF.map_comp, bind, PMF.map_bind]
    refine (joint_commits C C' H g Q hR a V' { W with book := B' } _ (nodup_toList _) T { W with book := B' } hk (tw.named _) (Set.mem_insert ..) rfl
      (fun j hj => ⟨all j (mem_toList.1 hj), fun x => c.2.1 ((tw.committed j (mem_toList.1 hj) a).1 x)⟩) _
      fun j hj => if_neg (mem_sdiff.1 (mem_toList.1 hj)).2).bind ?_
    rintro y ⟨T', _⟩ ⟨Y, y1, y2, y3, y4, y5, rfl⟩
    dsimp only at y3 y4 y5
    have zero (j) (hj : j ∉ p.preparers \ C) : y j = 0 := by
      have := y2 j (mt mem_toList.1 hj)
      split_ifs at this with m
      · exact (PMF.mem_support_pure_iff ..).1 this
      · obtain ⟨z, -, a₁, a₂⟩ := joint_left (joint_noise hR {} a _ j) this
        have n : j ∉ p.preparers := fun x => hj (mem_sdiff.2 ⟨x, m⟩)
        exact Prod.ext (funext fun i => (a₁ i).trans (if_neg fun x => n (h1 i x))) (funext fun i => (a₂ i).trans (if_neg fun x => n (h2 i x)))
    have m (j) (hj : j ∈ p.preparers \ C) := (y4 j).trans (if_pos (mem_toList.2 hj))
    dsimp only
    rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ (by rw [y3]), sum_commits hp hR hC hf h1 h2 (W := { W with book := B' }) tw.named hk V'
      (fun j hj => y1 j (mem_toList.2 hj)) zero m, y3]
    simp only [step_eq hk, Book.act, if_pos c, lawWith_map, vault, lawWith_call, heard, PMF.pure_map, pure]
    refine .pure ⟨rfl, h.1.next _ (h.1.sound.same _ rfl rfl rfl rfl rfl (Set.subset_insert ..)) h.1.views.made rfl rfl rfl rfl tw.keyed rfl tw.named
      (fun j hj a' => ?_) rfl (fun a' ha' j hj => ?_), hk, fun a' ha' => ha'.elim (· ▸ c.1) (h.2.2.1 a'), h.2.2.2⟩
    · simp only [Set.mem_union, tw.committed j hj, Set.mem_setOf_eq, mem_toList, hj, true_and, Set.mem_insert_iff, or_comm]
    · by_cases u : a' = a
      · subst u
        rw [show _ = _ from m j hj]
        exact rows_congr (J := jobAt key { W with book := B' } V' [] (Y j)) (J' := plainJob R key V' 0 []) (tw.named (some (.attempt a'))) rfl j
      · rw [show Tally.msg _ (.commit a') = _ from y5 a' u]
        exact h.1.stored a' (ha'.resolve_left u) j hj
  · have e₁ : afterCommit C Q W.book a (Named.split (R := R) C' {} a) = T.book := by rw [b]; exact if_neg c
    rw [law_idle C C' H g Q a _ T W V' (b ▸ hk) (tw.named _) fun j hj x => x.1.2 ((tw.committed j (mem_toList.1 hj) a).2 (e₁ ▸ x.2)), PMF.pure_bind]
    dsimp only
    rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ (by rw [b])]
    simp only [step_eq hk, Book.act, if_neg c, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, h⟩
/-- All honest preparers pass on an item. -/
theorem Stocked.holds (h : Stocked g key C C' k M s t) (y : Item) :
    Both H g key C C' Q ((p.preparers \ C).toList.forM fun j => do let _ ← ask (.hold j y)) s t fun _ => Stocked g key C C' k M :=
  .forM (Inv := fun _ => Stocked g key C C' k M) _ (fun j _ _ _ i => ((i.hold j y).mono fun _ _ _ e => e.1).bind fun _ _ _ e => .pure e) h

theorem early : Early := fun p R ε H g key C C' Q v hp hw => by
  have hC := hw.2.1; have hf := hw.2.2.1.le
  have first : Fresh g key C C' (({} : Book p), ({} : Vault p)) (({} : Tally R), {}, {}) :=
    ⟨rfl, ⟨rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ _ _ => Iff.rfl, nofun⟩, rfl, .first, .first hp hC hf, nofun, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
      rfl, rfl⟩
  refine ⟨?_, fun k s t h hk hm hc => ?_⟩
  · rw [ideal_ask, clerk_ask, clerk, lawWith_seq, wire_quiet H g key C C' Q .key {} {} trivial (fun _ _ => rfl), PMF.bind_map]
    · simp only [Book.step, if_neg not_false, lawWith_map, vault, lawWith_call, faint, Stays, if_true, Honest.beside, Vault.answer, pure, PMF.pure_map,
        PMF.pure_bind, comp_apply]
      rw [mirror, lawWith_map, lawWith_via]
      simp only [Book.step, if_neg not_false, lawWith_map, vault, lawWith_call, hears, lawWith_pure, PMF.pure_map]
      refine .pure ⟨rfl, first.next _ (first.sound.same _ rfl rfl rfl rfl rfl Set.Subset.rfl) first.views.made rfl rfl rfl rfl (fun k hk => ?_) rfl
        (fun _ => rfl) (fun _ _ _ => Iff.rfl) rfl nofun, rfl, rfl, rfl⟩
      change (if KeyTest key.2 then some key.pub else none) = some k at hk
      split_ifs at hk
      exact (Option.some.inj hk).symm
    all_goals nofun
  · show Both H g key C C' Q _ s t fun _ s t => Fresh g key C C' s t ∧ s.1.key = some k
    have h₀ : Stocked g key C C' k (fun _ => False) s t := ⟨h, hk, fun a e => by simp [hc] at e, fun a e => by simp [hm] at e⟩
    refine (Both.forM (Inv := fun _ => Stocked g key C C' k fun _ => False) _ (fun n _ _ _ i => (i.coin n).bind fun _ _ _ i => i.holds _) h₀).bind
      fun _ _ _ i => ?_
    refine (Both.mapM (Inv := fun l s t => l.Nodup ∧ Stocked g key C C' k (· ∉ l) s t) _ (fun a rest s t ⟨nd, i⟩ => ?_)
      ⟨List.nodup_range, i.1, i.2.1, i.2.2.1, fun a e => (i.2.2.2 a e).elim⟩).mono fun _ _ _ i => ⟨i.2.1, i.2.2.1⟩
    obtain ⟨na, nd⟩ := List.nodup_cons.1 nd
    refine (i.attempt (a := a) (by simp) _).bind fun _ s t ⟨i, m, n⟩ => ?_
    replace i : Stocked g key C C' k (· ∉ rest) s t := ⟨i.1, i.2.1, i.2.2.1, fun b e => (i.2.2.2 b e).elim (fun x y => x (by simp [y])) (· ▸ na)⟩
    refine (Both.forM (Inv := fun l s t => (∀ j ∈ l, j ∈ p.preparers \ C) ∧ Stocked g key C C' k (· ∉ rest) s t ∧ .attempt a ∈ s.1.made ∧
        ∀ j ∈ p.preparers \ C, s.1.mark j (.attempt a) = some .waits ∨ j ∈ l ∧ s.1.mark j (.attempt a) = none) _
      (fun j l s t i => ?_) ⟨fun j => mem_toList.1, i, m, fun j hj => .inr ⟨mem_toList.2 hj, n j⟩⟩).bind fun _ s t i => ?_
    · obtain ⟨u, i, m, n⟩ := i
      refine (i.hold j _).bind fun _ s' t' ⟨i', m', n'⟩ => .pure ⟨fun x hx => u x (by simp [hx]), i', m' ▸ m, fun x hx => ?_⟩
      rw [n' a rfl]
      split_ifs with c
      · exact .inl rfl
      · refine (n x hx).imp_right fun e => ⟨(List.mem_cons.1 e.1).resolve_left fun z => c ?_, e.2⟩
        subst z; exact ⟨⟨hx, m, e.2⟩, rfl⟩
    obtain ⟨-, i, -, n⟩ := i
    refine (i.commit hp hw a fun j hj => (n j hj).resolve_right fun e => by simp at e).bind fun _ _ _ i => ?_
    refine (Both.forM (Inv := fun l s t => (∀ j ∈ l, j ∈ p.preparers \ C) ∧ Stocked g key C C' k (· ∉ rest) s t) _
      (fun j l s t ⟨u, i⟩ => (i.take (u j (by simp)) a _).bind fun _ _ _ i => .pure ⟨fun x hx => u x (by simp [hx]), i⟩)
      ⟨fun j => mem_toList.1, i⟩).bind fun _ _ _ i => .pure ⟨nd, i.2⟩

end MoulinTables.Two.Wire.Witness
