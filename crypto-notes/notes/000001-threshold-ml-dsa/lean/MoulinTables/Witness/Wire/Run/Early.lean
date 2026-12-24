import MoulinTables.Witness.Wire.Run.Commit
import MoulinTables.Proof.Honest.Reach

/-! # Key generation and the stock run alike on the ideal steps and on messages -/
noncomputable section
namespace MoulinTables.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores.Wire.Witness.Run (Joint)
open Honest (beside parties)
variable {p : Profile} {R : Rings p} {α β : Type} (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) (C C' : Finset p.Party) (Q : ℕ)

/-- Both runs of `A` give one result, and end in states that meet `P`. -/
def Both (A : Adversary p α) (s : Book p × Vault p) (t : Tally R × Desk R × Vault p)
    (P : α → Book p × Vault p → Tally R × Desk R × Vault p → Prop) : Prop :=
  Joint (fun r r' => r.1 = r'.1 ∧ P r.1 r.2 r'.2) (lawWith (idealHost H key C C' Q) A s) (lawWith (clerkHost H g key C C' Q 0) A t)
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

theorem ideal_ask (x : Call p) (B : Book p) (V : Vault p) : lawWith (idealHost H key C C' Q) (ask x) (B, V) =
    (lawWith (beside H key) (Book.step C C' Q x B) V).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
theorem clerk_ask (x : Call p) (T : Tally R) (W : Desk R) (V : Vault p) : lawWith (clerkHost H g key C C' Q 0) (ask x) (T, W, V) =
    (lawWith (wire H g key C C' Q) (clerk C C' Q 0 (.inr x) T) (W, V)).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
theorem Fresh.book (h : Fresh key C C' s t) : t.2.1.book = s.1 := by
  rw [h.twin.book, show t.2.1.book.records = s.1.records from funext fun n => ((h.twin.records n).2 (h.none.2.2 n)).trans (h.none.2.2 n).symm]
/-- A step that leaves lists alone. -/
theorem Fresh.next (h : Fresh key C C' s t) {B : Book p} {W : Desk R} (V : Vault p) (f : Book.Fades C C' s.1 B) (hl : B.lists = s.1.lists)
    (hk : ∀ k ∈ B.key, k = key.pub) (hW : W.book = B) (hn : ∀ y, W.at' y = {})
    (hc : ∀ j ∈ p.preparers \ C, ∀ a, (j, a) ∈ W.committed ↔ a ∈ B.committed) : Fresh key C C' (B, V) ({ book := B }, W, V) :=
  ⟨rfl, ⟨by rw [hW], fun n => by rw [hW], hn, hc, hk⟩, rfl, h.sound.fades f, hl ▸ h.none.1, f.called ▸ h.none.2.1, f.records ▸ h.none.2.2⟩
theorem step_eq {B : Book p} {k} (h : B.key = some k) (x : Call p) : Book.step C C' Q x B = B.act C C' Q k x := by simp only [Book.step, h]
/-- A call that the game on messages passes on with no message. -/
theorem passes (h : Fresh key C C' s t) (x : Call p) (hx : ∀ T : Tally R, clerk C C' Q 0 (.inr x) T = relay' x >>= fun r => mirror C C' Q T none none x r.1)
    (ad : t.2.1.Admits x) (same : lawWith (faint H key) (Book.step C C' Q x s.1) s.2 = lawWith (beside H key) (Book.step C C' Q x s.1) s.2)
    {P : x.Reply → Book p × Vault p → Tally R × Desk R × Vault p → Prop}
    (again : ∀ o ∈ (lawWith (beside H key) (Book.step C C' Q x s.1) s.2).support, let n := t.2.1.note (fun _ => {}) o.1.2 x o.1.1
      n.1.book.key = s.1.key ∧ lawWith (heard H key (told C t.1 none none x o.1.1)) (Book.step C C' Q x s.1) o.2 = .pure o ∧
        P o.1.1 (o.1.2, o.2) ({ book := o.1.2 }, n.1, o.2)) : Both H g key C C' Q (ask x) s t P := by
  obtain ⟨B, V⟩ := s; obtain ⟨T, W, V'⟩ := t
  obtain rfl : V' = V := h.vault
  obtain rfl : T = { book := B } := h.tally
  have b : W.book = B := h.book
  rw [Both, ideal_ask, clerk_ask, hx, lawWith_seq, wire_call _ _ _ _ _ _ _ _ _ ad, b, same, PMF.bind_map, PMF.map_bind, ← PMF.bind_pure_comp]
  refine (Joint.diag (Rel := fun a b => a = b ∧ a ∈ _) fun a ha => ⟨rfl, ha⟩).bind ?_
  rintro o _ ⟨rfl, ho⟩
  obtain ⟨a₁, a₂, a₃⟩ := again o ho
  simp only [comp_apply]
  rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ _ a₁, a₂, PMF.pure_map, PMF.pure_map]
  exact .pure ⟨rfl, a₃⟩

/-- The state between the calls of the stock: the key stands, and the attempts that were made meet `M`. -/
def Stocked (key : Key) (C C' : Finset p.Party) (k : Public) (M : Name → Prop) (s : Book p × Vault p) (t : Tally R × Desk R × Vault p) : Prop :=
  Fresh key C C' s t ∧ s.1.key = some k ∧ ∀ a, .attempt a ∈ s.1.made → M a
variable {k : Public} {M : Name → Prop}
theorem Stocked.coin (h : Stocked key C C' k M s t) (n : Name) : Both H g key C C' Q (ask (.coin n)) s t fun _ => Stocked key C C' k M := by
  refine passes h.1 (.coin n) (fun _ => rfl) trivial ?_ fun o ho => ?_ <;> simp only [step_eq h.2.1, Book.act] at *
  · split_ifs
    · rfl
    · simp only [lawWith_map, vault, lawWith_call]; rfl
  · split_ifs at ho ⊢
    · obtain rfl := mem_lawWith_pure.1 ho
      exact ⟨rfl, rfl, h.1.next _ (.grow h.1.sound.toLocal rfl rfl rfl rfl Set.Subset.rfl Set.Subset.rfl) rfl h.1.twin.keyed rfl h.1.twin.named
        h.1.twin.committed, h.2⟩
    · obtain ⟨r, -, rfl⟩ := mem_lawWith_map.1 ho
      refine ⟨rfl, by simp only [lawWith_map, vault, lawWith_call, heard, PMF.pure_map], h.1.next _
        (.grow h.1.sound.toLocal rfl rfl rfl rfl (Set.subset_insert ..) Set.Subset.rfl) rfl h.1.twin.keyed rfl h.1.twin.named h.1.twin.committed, h.2.1,
        fun a ha => h.2.2 a (ha.resolve_left nofun)⟩
theorem Stocked.kit (h : Stocked key C C' k M s t) (n : Name) (v) : Both H g key C C' Q (ask (.kit n v)) s t fun _ => Stocked key C C' k M := by
  refine passes h.1 (.kit n v) (fun _ => rfl) trivial ?_ fun o ho => ?_ <;> simp only [step_eq h.2.1, Book.act] at *
  · split_ifs
    · rfl
    · simp only [lawWith_map, vault, lawWith_call]; rfl
  · split_ifs at ho ⊢
    · obtain rfl := mem_lawWith_pure.1 ho
      exact ⟨rfl, rfl, h.1.next _ (.grow h.1.sound.toLocal rfl rfl rfl rfl Set.Subset.rfl Set.Subset.rfl) rfl h.1.twin.keyed rfl h.1.twin.named
        h.1.twin.committed, h.2⟩
    · obtain ⟨r, -, rfl⟩ := mem_lawWith_map.1 ho
      refine ⟨rfl, by simp only [lawWith_map, vault, lawWith_call, heard, PMF.pure_map]; rfl, h.1.next _
        (.grow h.1.sound.toLocal rfl rfl rfl rfl (Set.subset_insert ..) Set.Subset.rfl) rfl h.1.twin.keyed rfl h.1.twin.named h.1.twin.committed, h.2.1,
        fun a ha => h.2.2 a (ha.resolve_left nofun)⟩
theorem Stocked.nonce (h : Stocked key C C' k M s t) {a : Name} (ha : ¬ M a) (v) : Both H g key C C' Q (ask (.nonce a v)) s t fun _ s t =>
    Stocked key C C' k (fun b => M b ∨ b = a) s t ∧ .attempt a ∈ s.1.made ∧ ∀ j, s.1.mark j (.attempt a) = none := by
  have new : .attempt a ∉ s.1.made := fun e => ha (h.2.2 a e)
  refine passes h.1 (.nonce a v) (fun _ => rfl) trivial ?_ fun o ho => ?_ <;> simp only [step_eq h.2.1, Book.act, if_neg new] at *
  · simp only [lawWith_map, vault, lawWith_call]; rfl
  · obtain ⟨r, -, rfl⟩ := mem_lawWith_map.1 ho
    refine ⟨rfl, by simp only [lawWith_map, vault, lawWith_call, heard, PMF.pure_map]; rfl, ⟨h.1.next _
      (.grow h.1.sound.toLocal rfl rfl rfl rfl (Set.subset_insert ..) Set.Subset.rfl) rfl h.1.twin.keyed rfl h.1.twin.named h.1.twin.committed, h.2.1,
      fun b hb => hb.elim (fun e => .inr (Item.attempt.inj e)) fun e => .inl (h.2.2 b e)⟩, Set.mem_insert .., fun j => ?_⟩
    by_contra e; exact new (h.1.sound.honest j _ e).2
theorem Stocked.hold (h : Stocked key C C' k M s t) (j : p.Party) (y : Item) : Both H g key C C' Q (ask (.hold j y)) s t fun _ s' t' =>
    Stocked key C C' k M s' t' ∧ s'.1.made = s.1.made ∧ ∀ a, y = .attempt a → ∀ l, s'.1.mark l y =
      if (j ∈ p.preparers \ C ∧ y ∈ s.1.made ∧ s.1.mark j y = none) ∧ l = j then some .waits else s.1.mark l y := by
  refine passes h.1 (.hold j y) (fun _ => rfl) trivial ?_ fun o ho => ?_ <;> simp only [step_eq h.2.1, Book.act] at *
  · rfl
  obtain rfl := mem_lawWith_pure.1 ho
  have n (B : Book p) (z) : (t.2.1.note (fun _ => {}) B (.hold j y) ()).1.at' z = {} := by
    have := h.1.twin.named z
    simp only [Desk.note, Desk.at'] at this ⊢
    split_ifs
    exacts [this, this]
  split_ifs with c
  · refine ⟨rfl, rfl, ⟨h.1.next _ (.one h.1.sound.toLocal s.1.took ⟨(mem_sdiff.1 c.1).2, c.2.1⟩ (fun n e => by simp [Book.In, c.2.2] at e)
      (fun e => by simp [c.2.2] at e) fun a e m => by subst e; cases m) rfl h.1.twin.keyed rfl (n _) h.1.twin.committed, h.2⟩, rfl, fun a e l => ?_⟩
    subst e
    simp only [Book.setMarks_mark, c, true_and, update_self]
  · exact ⟨rfl, rfl, ⟨h.1.next _ (.grow h.1.sound.toLocal rfl rfl rfl rfl Set.Subset.rfl Set.Subset.rfl) rfl h.1.twin.keyed rfl (n _)
      h.1.twin.committed, h.2⟩, rfl, fun a _ l => (if_neg fun x => c x.1).symm⟩
theorem Stocked.take (h : Stocked key C C' k M s t) {j : p.Party} (hj : j ∈ p.preparers \ C) (a w) :
    Both H g key C C' Q (ask (.take j a w)) s t fun _ => Stocked key C C' k M := by
  by_cases ad : a ∈ s.1.committed
  · refine passes h.1 (.take j a w) (fun _ => rfl) ((h.1.twin.committed j hj a).2 ad) ?_ fun o ho => ?_ <;> simp only [step_eq h.2.1, Book.act] at *
    · rfl
    obtain rfl := mem_lawWith_pure.1 ho
    split_ifs with c
    · exact ⟨rfl, rfl, h.1.next _ (.one h.1.sound.toLocal _ (h.1.sound.honest j _ (by simp [c.1])) (fun n e => by simp [Book.In, c.1] at e)
        (fun e => by simp [c.1] at e) fun b e _ => Item.attempt.inj e ▸ ad) rfl h.1.twin.keyed rfl h.1.twin.named h.1.twin.committed, h.2⟩
    · exact ⟨rfl, rfl, h.1.next _ (.grow h.1.sound.toLocal rfl rfl rfl rfl Set.Subset.rfl Set.Subset.rfl) rfl h.1.twin.keyed rfl h.1.twin.named
        h.1.twin.committed, h.2⟩
  · obtain ⟨B, V⟩ := s; obtain ⟨T, W, V'⟩ := t
    obtain rfl : V' = V := h.1.vault
    obtain rfl : T = { book := B } := h.1.tally
    have b : W.book = B := h.1.book
    have hk : B.key = some k := h.2.1
    rw [Both, ideal_ask, clerk_ask, clerk, lawWith_seq, wire_refused H g key C C' Q (.take j a w) W V' fun e => ad ((h.1.twin.committed j hj a).1 e), PMF.pure_bind,
      law_mirror _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [b])]
    simp only [step_eq hk, Book.act, show a ∉ B.committed from ad, and_false, if_false, lawWith_pure, PMF.pure_map]
    exact .pure ⟨trivial, h⟩
    all_goals nofun
variable {ε : ℝ}
theorem Stocked.commit (hp : p.Ok) {v : Choices p} (hw : Wired (R := R) C C' ε v key) (h : Stocked key C C' k M s t) (a : Name)
    (all : ∀ j ∈ p.preparers \ C, s.1.mark j (.attempt a) = some .waits) :
    Both H g key C C' Q (ask (.commit a (v.points a))) s t fun _ => Stocked key C C' k M := by
  obtain ⟨hR, hC, hf, pan, -⟩ := hw
  obtain ⟨h1, h2, h3⟩ := pan a
  obtain ⟨B, V⟩ := s; obtain ⟨T, W, V'⟩ := t
  obtain rfl : V' = V := h.1.vault
  obtain rfl : T = { book := B } := h.1.tally
  have b : W.book = B := h.1.book
  have hk : B.key = some k := h.2.1
  obtain rfl : k = key.pub := h.1.twin.keyed k hk
  have tw := h.1.twin
  rw [Both, ideal_ask, clerk_ask, clerk, lawWith_seq, h3]
  change Joint _ _ (PMF.map _ ((lawWith _ (List.mapM (commitBy a) _) _).bind _))
  by_cases c : .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ (Named.split (R := R) C' {} a).Sums C a
  · let B' : Book p := { B with committed := insert a B.committed, tries := B.tries + 1 }
    have e : lawWith (wire H g key C C' Q) ((p.preparers \ C).toList.mapM (commitBy a)) (W, V') =
        lawWith (wire H g key C C' Q) ((p.preparers \ C).toList.mapM (commitBy a)) ({ W with book := B' }, V') := by
      obtain ⟨j, hj, hj'⟩ := Honest.honest_member (S := p.wide a 0) (C := C) (by rw [(hp.panels a).1]; exact hp.sizes.2.2.1) ((card_le_card hC).trans hf.le)
      rcases e : (p.preparers \ C).toList with _ | ⟨i, L⟩
      · exact absurd (mem_toList.2 (mem_sdiff.2 ⟨h1 0 hj, hj'⟩)) (by simp [e])
      have hi : i ∈ p.preparers \ C := mem_toList.1 (by simp [e])
      have w : W.Waits i a := ⟨b ▸ all i hi, fun x => c.2.1 ((tw.committed i hi a).1 x)⟩
      rw [List.mapM_cons, lawWith_seq, lawWith_seq, law_commitBy C C' H g Q a i W V' (b ▸ hk) (tw.named _),
        law_commitBy C C' H g Q a i { W with book := B' } V' hk (tw.named _)]
      have e₁ : afterCommit C Q W.book a (Named.split (R := R) C' {} a) = B' := by rw [b]; exact if_pos c
      have e₂ : afterCommit C Q B' a (Named.split (R := R) C' {} a) = B' := if_neg fun x => x.2.1 (Set.mem_insert ..)
      simp only [e₁, e₂]
      rw [if_pos ⟨w, Set.mem_insert ..⟩, if_pos ⟨⟨all i hi, w.2⟩, Set.mem_insert ..⟩]
      simp only [plainAt, commitAt, Desk.setting, Desk.at', b]; rfl
    rw [e, PMF.map_bind]
    simp only [step_eq hk, Book.act, if_pos c, lawWith_map, vault, lawWith_call, beside, Vault.answer, PMF.map_comp, bind, PMF.map_bind]
    refine (joint_commits C C' H g Q hR a V' { W with book := B' } _ (nodup_toList _) { W with book := B' } hk (tw.named _) (Set.mem_insert ..) rfl
      (fun j hj => ⟨all j (mem_toList.1 hj), fun x => c.2.1 ((tw.committed j (mem_toList.1 hj) a).1 x)⟩) _
      fun j hj => if_neg (mem_sdiff.1 (mem_toList.1 hj)).2).bind ?_
    rintro y _ ⟨Y, y1, y2, rfl⟩
    have zero (j) (hj : j ∉ p.preparers \ C) : y j = 0 := by
      have := y2 j (mt mem_toList.1 hj)
      split_ifs at this with m
      · exact (PMF.mem_support_pure_iff ..).1 this
      · obtain ⟨z, -, a₁, a₂⟩ := joint_left (joint_noise hR {} a _ j) this
        have n : j ∉ p.preparers := fun x => hj (mem_sdiff.2 ⟨x, m⟩)
        exact Prod.ext (funext fun i => (a₁ i).trans (if_neg fun x => n (h1 i x))) (funext fun i => (a₂ i).trans (if_neg fun x => n (h2 i x)))
    rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), sum_commits hp hR hC hf h1 h2 (W := { W with book := B' }) tw.named hk V' (fun j hj => y1 j (mem_toList.2 hj)) zero]
    simp only [step_eq hk, Book.act, if_pos c, lawWith_map, vault, lawWith_call, heard, PMF.pure_map, pure]
    refine .pure ⟨rfl, h.1.next _ (.grow h.1.sound.toLocal rfl rfl rfl rfl Set.Subset.rfl (Set.subset_insert ..)) rfl tw.keyed rfl tw.named
      (fun j hj a' => ?_), hk, h.2.2⟩
    simp only [Set.mem_union, tw.committed j hj, Set.mem_setOf_eq, mem_toList, hj, true_and, Set.mem_insert_iff, or_comm]
  · have e (L : List p.Party) (hL : ∀ j ∈ L, j ∈ p.preparers \ C) :
        lawWith (wire H g key C C' Q) (L.mapM (commitBy a)) (W, V') = .pure (L.map fun _ => 0, W, V') := by
      induction L with
      | nil => rw [List.mapM_nil]; rfl
      | cons j L ih =>
        have e₁ : afterCommit C Q W.book a (Named.split (R := R) C' {} a) = B := by rw [b]; exact if_neg c
        rw [List.mapM_cons, lawWith_seq, law_commitBy C C' H g Q a j W V' (b ▸ hk) (tw.named _)]
        simp only [e₁]
        rw [if_neg fun x => x.1.2 ((tw.committed j (hL j (by simp)) a).2 x.2), PMF.pure_bind, lawWith_seq, ih fun i hi => hL i (by simp [hi]),
          PMF.pure_bind]; rfl
    rw [e _ fun j => mem_toList.1, PMF.pure_bind, law_mirror _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [b])]
    simp only [step_eq hk, Book.act, if_neg c, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, h⟩
/-- All honest preparers pass on an item. -/
theorem Stocked.holds (h : Stocked key C C' k M s t) (y : Item) :
    Both H g key C C' Q ((p.preparers \ C).toList.forM fun j => do let _ ← ask (.hold j y)) s t fun _ => Stocked key C C' k M :=
  .forM (Inv := fun _ => Stocked key C C' k M) _ (fun j _ _ _ i => ((i.hold j y).mono fun _ _ _ e => e.1).bind fun _ _ _ e => .pure e) h

theorem early : Early := fun p R ε H g key C C' Q v hp hw => by
  have hC := hw.2.1; have hf := hw.2.2.1.le
  have first : Fresh key C C' (({} : Book p), ({} : Vault p)) (({} : Tally R), {}, {}) :=
    ⟨rfl, ⟨rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ _ _ => Iff.rfl, nofun⟩, rfl, .first hp hC hf, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨?_, fun k s t h hk hm => ?_⟩
  · rw [ideal_ask, clerk_ask, clerk, lawWith_seq, wire_call H g key C C' Q .key {} {} trivial, PMF.bind_map]
    · simp only [Book.step, if_neg not_false, lawWith_map, vault, lawWith_call, faint, Stays, if_true, beside, Vault.answer, pure, PMF.pure_map,
        PMF.pure_bind, comp_apply]
      rw [mirror, lawWith_map, lawWith_via]
      simp only [Book.step, if_neg not_false, lawWith_map, vault, lawWith_call, hears, lawWith_pure, PMF.pure_map]
      refine .pure ⟨rfl, first.next _ (.grow first.sound.toLocal rfl rfl rfl rfl Set.Subset.rfl Set.Subset.rfl) rfl (fun k hk => ?_) rfl (fun _ => rfl)
        fun _ _ _ => Iff.rfl, rfl, rfl⟩
      change (if KeyTest key.2 then some key.pub else none) = some k at hk
      split_ifs at hk
      exact (Option.some.inj hk).symm
    all_goals nofun
  · show Both H g key C C' Q _ s t fun _ s t => Fresh key C C' s t ∧ s.1.key = some k
    have h₀ : Stocked key C C' k (fun _ => False) s t := ⟨h, hk, fun a e => by simp [hm] at e⟩
    refine (Both.forM (Inv := fun _ => Stocked key C C' k fun _ => False) _ (fun n _ _ _ i => (i.coin n).bind fun _ _ _ i => i.holds _) h₀).bind
      fun _ _ _ i => (Both.forM (Inv := fun _ => Stocked key C C' k fun _ => False) _
        (fun n _ _ _ i => (i.kit n _).bind fun _ _ _ i => i.holds _) i).bind fun _ _ _ i => ?_
    refine (Both.mapM (Inv := fun l s t => l.Nodup ∧ Stocked key C C' k (· ∉ l) s t) _ (fun a rest s t ⟨nd, i⟩ => ?_)
      ⟨List.nodup_range, i.1, i.2.1, fun a e => (i.2.2 a e).elim⟩).mono fun _ _ _ i => ⟨i.2.1, i.2.2.1⟩
    obtain ⟨na, nd⟩ := List.nodup_cons.1 nd
    refine (i.nonce (a := a) (by simp) _).bind fun _ s t ⟨i, m, n⟩ => ?_
    replace i : Stocked key C C' k (· ∉ rest) s t := ⟨i.1, i.2.1, fun b e => (i.2.2 b e).elim (fun x y => x (by simp [y])) (· ▸ na)⟩
    refine (Both.forM (Inv := fun l s t => (∀ j ∈ l, j ∈ p.preparers \ C) ∧ Stocked key C C' k (· ∉ rest) s t ∧ .attempt a ∈ s.1.made ∧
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
    refine (Both.forM (Inv := fun l s t => (∀ j ∈ l, j ∈ p.preparers \ C) ∧ Stocked key C C' k (· ∉ rest) s t) _
      (fun j l s t ⟨u, i⟩ => (i.take (u j (by simp)) a _).bind fun _ _ _ i => .pure ⟨fun x hx => u x (by simp [hx]), i⟩)
      ⟨fun j => mem_toList.1, i⟩).bind fun _ _ _ i => .pure ⟨nd, i.2⟩

end MoulinTables.Wire.Witness
