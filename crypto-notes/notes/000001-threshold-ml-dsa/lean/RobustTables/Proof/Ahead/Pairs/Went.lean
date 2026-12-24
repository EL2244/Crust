import RobustTables.Proof.After.Plan
import MoulinTables.Proof.Wire.Ends.Keeps

/-! # The outcomes of a step of the book, whatever answers the hash -/
noncomputable section
namespace RobustTables.Pairs
open Common Common.KeyOnly MoulinTables MoulinTables.Wire MoulinTables.Wire.Ends Finset Function Classical Book After
variable {p : Profile} {C F : Finset p.Party} {Q : ℕ} {key : Key} {α β : Type}

/-- A host that answers each call of the hash afresh, beside the vault as the book sees it on messages. -/
def wild (key : Key) : (z : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply z × Vault p)
  | .inl _, V => (unif Out).map (·, V)
  | .inr z, V => half key z V
theorem to_wild {Z τ : Type} {Y : Z → Type} {H : (z : Z) → τ → PMF (Y z × τ)}
    {h : (z : Bytes ⊕ Ask p) → Vault p → Prog Z Y (Two (fun _ => Out) Ask.Reply z × Vault p)}
    (e : ∀ z V t, ∀ o ∈ (lawWith H (h z V) t).support, o.1 ∈ (wild key z V).support) (c : Code p α) (V t) :
    ∀ o ∈ (lawWith H (c.serve h V) t).support, o.1 ∈ (lawWith (wild key) c V).support := by
  induction c generalizing V t with
  | ret a => intro o ho; rw [mem_lawWith_pure.1 ho]; exact mem_lawWith_pure.2 rfl
  | draw l k ih =>
    intro o ho
    obtain ⟨b, hb, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b V t o ho⟩
  | ask z k ih =>
    intro o ho
    obtain ⟨y, hy, ho⟩ := mem_lawWith_seq.1 ho
    exact (PMF.mem_support_bind_iff ..).2 ⟨y.1, e z V t y hy, ih _ _ _ o ho⟩
/-- The code changes the table of shifts alone. -/
def Mild (key : Key) (c : Code p α) : Prop := ∀ V, ∀ r ∈ (lawWith (wild key) c V).support, Grown V r.2
theorem Mild.pure (a : α) : Mild (p := p) key (pure a) := fun V r e => by rw [mem_lawWith_pure.1 e]; exact .refl _
theorem Mild.seq {c : Code p α} {f : α → Code p β} (a : Mild key c) (b : ∀ x, Mild key (f x)) : Mild key (c >>= f) := fun V r e => by
  obtain ⟨x, hx, e⟩ := mem_lawWith_seq.1 e
  exact (a V x hx).trans (b _ _ r e)
theorem Mild.map {c : Code p α} (f : α → β) (a : Mild key c) : Mild key (f <$> c) := fun V r e => by
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 e
  exact a V x hx
theorem Mild.hash (z : Bytes) : Mild (p := p) key (MoulinTables.hash z) := fun V r e => by
  rw [MoulinTables.hash, lawWith_call] at e
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
  exact .refl _
theorem Mild.plus (κ l i) : Mild (p := p) key (vault (.plus κ l i)) := fun V r e => by
  rw [vault, lawWith_call] at e
  exact (plus_grown key e).1
theorem Mild.mask (a κ c) : Mild (p := p) key (vault (.mask a κ c)) := fun V r e => by
  rw [vault, lawWith_call] at e
  rw [(PMF.mem_support_pure_iff ..).1 e]; exact .refl _
theorem Mild.each {n : ℕ} {f : Fin n → Code p α} (h : ∀ i, Mild key (f i)) : Mild key (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).seq fun _ => (ih fun i => h i.succ).seq fun _ => .pure _
theorem Mild.mapM {f : α → Code p β} (h : ∀ a, Mild key (f a)) (l : List α) : Mild key (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).seq fun _ => ih.seq fun _ => .pure _
theorem Mild.pick (k l κ i) : Mild (p := p) key (pick k l κ i) := by
  unfold MoulinTables.pick
  split
  · exact .pure _
  · exact (Mild.plus _ _ _).seq fun _ => Mild.seq ((Mild.hash _).seq fun _ => (Mild.hash _).seq fun _ => .pure _) fun _ =>
      .map _ (.each fun _ => .map _ ((Mild.hash _).seq fun _ => (Mild.hash _).seq fun _ => .pure _))
theorem length_mapM {Z σ : Type} {Y : Z → Type} {H : (z : Z) → σ → PMF (Y z × σ)} {f : α → Prog Z Y β} (l : List α) {s r}
    (e : r ∈ (lawWith H (l.mapM f) s).support) : r.1.length = l.length := by
  induction l generalizing s r with
  | nil => rw [mem_lawWith_pure.1 e]; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at e
    obtain ⟨x, -, e⟩ := mem_lawWith_seq.1 e
    obtain ⟨y, hy, e⟩ := mem_lawWith_seq.1 e
    rw [mem_lawWith_pure.1 e]; exact congrArg (· + 1) (ih hy)

variable {B B' : Book p} {V V' : Vault p} {x : Call p} {r : x.Reply}
theorem went_same (gr : Grown V V') (a : B'.key = B.key) (b : B'.made = B.made) (c : ∀ j y, B'.mark j y ≠ none ↔ B.mark j y ≠ none)
    (d : ∀ j n o, B'.lists j n = some o → B.lists j n = some o ∨ Firm.listOf x = some (j, n) ∧ After.Sends x r) (e : After.Sent B B' x r) :
    Went C B V x r B' V' :=
  ⟨fun _ => a, b.ge, fun _ _ => by rw [gr.1], fun _ _ => by rw [gr.1], fun _ _ => by rw [gr.1], fun j y => (c j y).2, fun j y e => .inl ((c j y).1 e), d, e⟩
theorem went_still (gr : Grown V V') (e : After.Sent B B x r) : Went C B V x r B V' := went_same gr rfl rfl (fun _ _ => .rfl) (fun _ _ _ => .inl) e
theorem went_left (j n keep) (gr : Grown V V') (e : After.Sent B (B.leave j n keep) x r) : Went C B V x r (B.leave j n keep) V' :=
  went_same gr rfl rfl (leave_marks _ _ _ _) (fun l m o e => by rw [leave_lists] at e; split_ifs at e; exact .inl e) e
theorem went_made (y : Item) (a : ∀ a, .attempt a ∈ B.made → V'.nonces a = V.nonces a) (b : ∀ a, .kit a ∈ B.made → V'.kits a = V.kits a)
    (c : ∀ a, .coin a ∈ B.made → V'.coins a = V.coins a) (e : After.Sent B { B with made := insert y B.made } x r) :
    Went C B V x r { B with made := insert y B.made } V' :=
  ⟨fun _ => rfl, Set.subset_insert .., a, b, c, fun _ _ e => e, fun _ _ e => .inl e, fun _ _ _ e => .inl e, e⟩
theorem went_list {j l κ} (t : B.Lists j l) (a : B'.key = B.key) (b : B'.made = B.made) (c : B'.mark = (B.listed j l).mark)
    (d : B'.lists = (B.listed j l).lists) : Went C B V (.list j l) (some κ) B' V := by
  refine went_same (.refl _) a b (fun k y => ?_) (fun k n o e => ?_) ⟨t, by rw [d, Book.listed, send_lists, if_pos ⟨rfl, rfl⟩]⟩
  · have := t.coin; have := t.items y; rw [c, listed_mark]; grind
  · rw [d, Book.listed, send_lists] at e
    split_ifs at e with u
    exacts [.inr ⟨by rw [u.1, u.2]; rfl, trivial⟩, .inl e]

theorem went_step {j n o toss reply more chals D} (ho : B.lists j n = some o) (st : Steps o reply more) (hc : chals.length = more)
    (kits : ∀ y ∈ o.view.list.items, B.mark j y ≠ none) (gr : Grown V V') (a : B'.key = B.key) (b : B'.made = B.made)
    (c : B'.mark = (B.stepped j n o toss reply more chals).mark) (d : B'.lists = (B.stepped j n o toss reply more chals).lists) :
    Went C B V (.step j n toss reply more) (some D) B' V' := by
  refine went_same gr a b (fun k y => ?_) (fun k m o' e => ?_) ⟨o, chals, ho, st, hc, by rw [d, Book.stepped, send_lists, if_pos ⟨rfl, rfl⟩]⟩
  · rw [c, stepped_mark]
    split_ifs with e
    · obtain ⟨rfl, x, e, rfl⟩ := e
      obtain ⟨t, -, -, e⟩ := mem_new.1 e
      simpa using kits _ (Listing.mem_items.2 ⟨t, Listing.at_kit e⟩)
    · rfl
  · rw [d, Book.stepped, send_lists] at e
    split_ifs at e with u
    exacts [.inr ⟨by rw [u.1, u.2]; rfl, trivial⟩, .inl e]

theorem went {o} (e : o ∈ (lawWith (wild key) (Book.step C F Q x B) V).support)
    (kits : ∀ j n o, B.lists j n = some o → ∀ y ∈ o.view.list.items, B.mark j y ≠ none) : Went C B V x o.1.1 o.1.2 o.2 := by
  have ret {α : Type} {a : α} {o : α × Vault p} {V} (e : o ∈ (lawWith (wild key) (pure a) V).support) : o = (a, V) := mem_lawWith_pure.1 e
  have ask {α : Type} {z : Ask p} {f : z.Reply → α} {o : α × Vault p} (e : o ∈ (lawWith (wild key) (f <$> vault z) V).support) :
      ∃ r ∈ (half key z V).support, o = (f r.1, r.2) := by
    rw [lawWith_map, vault, lawWith_call] at e
    obtain ⟨r, a, b⟩ := (PMF.mem_support_map_iff ..).1 e
    exact ⟨r, a, b.symm⟩
  have late {z : Ask p} (h : Stays z = false) {r} (e : r ∈ (half key z V).support) : ∃ y, r = (y, V) :=
    ⟨r.1, Prod.ext rfl ((fair_half key).still _ _ (by simp [h]) r e)⟩
  have fair := fair_half (p := p) key
  unfold Book.step at e
  cases hB : B.key with
  | none =>
    rw [hB] at e
    cases x with
    | key =>
      dsimp only at e
      split_ifs at e
      · rw [ret e]; exact went_still (.refl _) trivial
      · obtain ⟨r, a, rfl⟩ := ask e
        rw [fair.stays _ _ rfl] at a
        rw [(PMF.mem_support_pure_iff ..).1 a]
        exact ⟨fun a => (a hB).elim, subset_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ e => e, fun _ _ => .inl, fun _ _ _ => .inl, trivial⟩
    | _ => rw [ret e]; exact went_still (.refl _) trivial
  | some k =>
    have ne : B.key ≠ none := by simp [hB]
    rw [hB] at e
    cases x with
    | key => rw [ret e]; exact went_still (.refl _) trivial
    | nonce a known =>
      simp only [Book.act] at e
      split_ifs at e with u
      · rw [ret e]; exact went_still (.refl _) trivial
      · obtain ⟨r, a, rfl⟩ := ask e
        rw [fair.stays _ _ rfl] at a
        simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at a
        obtain ⟨_, -, _, -, _, -, rfl⟩ := a
        exact went_made _ (fun a w => update_of_ne (by rintro rfl; exact u w) ..) (fun _ _ => rfl) (fun _ _ => rfl) trivial
    | kit κ known =>
      simp only [Book.act] at e
      split_ifs at e with u
      · rw [ret e]; exact went_still (.refl _) trivial
      · obtain ⟨r, a, rfl⟩ := ask e
        rw [fair.stays _ _ rfl] at a
        simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at a
        obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := a
        exact went_made _ (fun _ _ => rfl) (fun a w => update_of_ne (by rintro rfl; exact u w) ..) (fun _ _ => rfl) trivial
    | coin n =>
      simp only [Book.act] at e
      split_ifs at e with u
      · rw [ret e]; exact went_still (.refl _) trivial
      · obtain ⟨r, a, rfl⟩ := ask e
        rw [fair.stays _ _ rfl] at a
        simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at a
        obtain ⟨_, -, rfl⟩ := a
        exact went_made _ (fun _ _ => rfl) (fun _ _ => rfl) (fun a w => update_of_ne (by rintro rfl; exact u w) ..) trivial
    | commit a split =>
      simp only [Book.act] at e
      split_ifs at e with u
      · obtain ⟨r, a, rfl⟩ := ask e
        obtain ⟨y, rfl⟩ := late rfl a
        exact went_same (.refl _) rfl rfl (fun _ _ => .rfl) (fun _ _ _ => .inl) trivial
      · rw [ret e]; exact went_still (.refl _) trivial
    | plus κ l i =>
      obtain ⟨r, a, rfl⟩ := ask e
      exact went_still (plus_grown key a).1 trivial
    | hold j y =>
      rw [ret e]; dsimp only
      split_ifs with u
      · have := (mem_sdiff.1 u.1).2
        refine ⟨fun _ => rfl, subset_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun l z e => ?_, fun l z e => ?_, fun _ _ _ => .inl, trivial⟩ <;>
          simp only [setMarks_mark, update_apply] at * <;> grind
      · exact went_still (.refl _) trivial
    | take j a w =>
      rw [ret e]; dsimp only
      split_ifs with u
      · exact went_same (.refl _) rfl rfl (one_marks _ _ (by simp [u.1])) (fun _ _ _ => .inl) trivial
      · exact went_still (.refl _) trivial
    | list j l =>
      simp only [Book.act] at e
      split_ifs at e with u w
      · obtain ⟨r, a, rfl⟩ := ask e
        obtain ⟨y, rfl⟩ := late rfl a
        exact went_list ⟨⟨u.1, u.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1⟩, u.2.2.1, u.2.2.2.2.2.2.1, u.2.2.2.2.2.2.2.1⟩ rfl rfl rfl rfl
      · rw [ret e]
        exact went_list ⟨⟨u.1, u.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1⟩, u.2.2.1, u.2.2.2.2.2.2.1, u.2.2.2.2.2.2.2.1⟩ rfl rfl rfl rfl
      · rw [ret e]; exact went_still (.refl _) trivial
    | step j n toss reply more =>
      simp only [Book.act] at e
      cases ho : B.lists j n with
      | none => rw [ho] at e; rw [ret e]; exact went_still (.refl _) trivial
      | some s =>
        rw [ho, Option.elim] at e
        by_cases u : Steps s reply more
        swap
        · erw [if_neg u] at e; rw [ret e]; exact went_still (.refl _) trivial
        erw [if_pos u] at e
        obtain ⟨t, ht, e⟩ := mem_lawWith_seq.1 e
        have t₁ := Mild.mapM (Mild.pick _ _ _) _ _ _ ht
        have t₂ := (length_mapM _ ht).trans List.length_range'
        by_cases hn : none ∈ t.1
        · rw [if_pos hn] at e; rw [ret e]; exact went_left _ _ _ t₁ trivial
        rw [if_neg hn] at e
        have hc : (t.1.filterMap id).length = more := by simpa [← t₂] using congrArg List.length (length_chals hn)
        have rc (f m) : ((B.setMarks j f).send j n m).records n = B.records n := rfl
        rw [rc] at e
        cases hr : B.records n with
        | none => rw [hr] at e; rw [ret e]; exact went_step ho u hc (kits j n s ho) t₁ rfl rfl rfl rfl
        | some r =>
          rw [hr, Option.elim] at e
          by_cases w : (B.stepped j n s toss reply more (t.1.filterMap id)).Agreed C (next s toss reply more)
          · erw [if_pos w] at e
            obtain ⟨d, hd, e⟩ := mem_lawWith_seq.1 e
            rw [ret e]
            exact went_step ho u hc (kits j n s ho) (t₁.trans (Mild.mapM (fun x : Position × MoulinCores.Chal => Mild.mask x.1.attempt x.1.kit x.2) _ _ _ hd)) rfl rfl rfl rfl
          · erw [if_neg w] at e
            rw [ret e]; exact went_step ho u hc (kits j n s ho) t₁ rfl rfl rfl rfl
    | ask n =>
      simp only [Book.act] at e
      cases hr : B.records n with
      | none => rw [hr] at e; rw [ret e]; exact went_still (.refl _) trivial
      | some r =>
        rw [hr, Option.elim] at e
        split at e
        · split_ifs at e with u
          · obtain ⟨z, a, rfl⟩ := ask e
            obtain ⟨y, rfl⟩ := late rfl a
            exact went_same (.refl _) rfl rfl (fun _ _ => .rfl) (fun _ _ _ => .inl) trivial
          · rw [ret e]; exact went_still (.refl _) trivial
        · rw [ret e]; exact went_still (.refl _) trivial
    | reclaim j n i =>
      rw [ret e]; dsimp only
      split
      · split_ifs with u
        exacts [went_left _ _ _ (.refl _) trivial, went_still (.refl _) trivial]
      · exact went_still (.refl _) trivial
    | close j n => rw [ret e]; exact went_left _ _ _ (.refl _) trivial
    | spend j y =>
      rw [ret e]; dsimp only
      split
      · exact went_left _ _ _ (.refl _) trivial
      · exact went_left _ _ _ (.refl _) trivial
      · next m a b u => exact went_same (.refl _) rfl rfl (one_marks _ _ (by simp [u])) (fun _ _ _ => .inl) trivial
      · exact went_still (.refl _) trivial
    | restart j =>
      rw [ret e]
      refine went_same (.refl _) rfl rfl (fun l z => ?_) (fun l n o e => .inl ?_) trivial
      · show (B.setMarks _ _).mark l z ≠ none ↔ _
        rw [setMarks_mark]; split_ifs with e <;> simp [e]
      · by_cases u : l = j
        · simp [u] at e
        · simpa [update_of_ne u] using e
/-- Each outcome of a step of the book on messages, under any host. -/
theorem went_booked {R : Rings p} {τ : Type} {H : (z : Bytes ⊕ Table R) → τ → PMF (Two (fun _ => Out) Table.Val z × τ)} {W : Desk R} {t : τ}
    (kits : ∀ j n o, W.book.lists j n = some o → ∀ y ∈ o.view.list.items, W.book.mark j y ≠ none) {o}
    (e : o ∈ (lawWith H (booked C Q key F x (W, V)) t).support) : Went C W.book V x o.1.1.1 o.1.1.2 o.1.2 := by
  refine went (key := key) (F := F) (Q := Q) (to_wild (fun z V t o ho => ?_) _ _ _ o e) kits
  rcases z with z | z
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 ho
    exact (PMF.mem_support_map_iff ..).2 ⟨y.1, PMF.mem_support_uniformOfFintype _, rfl⟩
  · simp only [wild, half] at ho ⊢
    split_ifs at ho ⊢
    · exact (mem_lawWith_sample.1 ho).1
    · rw [mem_lawWith_pure.1 ho]; exact (PMF.mem_support_pure_iff ..).2 rfl

end RobustTables.Pairs
