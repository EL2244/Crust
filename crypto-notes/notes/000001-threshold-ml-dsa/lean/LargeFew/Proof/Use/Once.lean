import LargeFew.Proof.Use.Inv

/-! # One use -/
noncomputable section
namespace LargeFew
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fit)
open LargeTables (Long)
open OutsideTables (After Runs Sure)
variable {p : Profile} {C : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {B B' : Book p} {G : Call p → Prop} {σ α : Type}
attribute [local irreducible] pick

/-! ## What both links read -/
theorem Book.complete_of_called {l} (e : ∀ k, base l ∈ B'.called k → base l ∈ B.called k) (a : B'.Complete Cs l) : B.Complete Cs l :=
  ⟨a.1.imp e, fun k u => e k (a.2 k u)⟩
theorem Book.Marked.back {j l l'} (a : Marked B' B j l) (b : B'.Complete Cs l') : l' = l ∨ B.Complete Cs l' := or_iff_not_imp_left.2 fun ne =>
  complete_of_called (fun _ e => (marked_called.1 (a.called ▸ e)).resolve_left fun z => ne (congrArg View.list z.2)) b
theorem Book.listed_back {j l l' e} (t : ¬ (B.marked j l).Agreed Cs (base l)) (b : (B.listed j l e).Complete Cs l') : B.Complete Cs l' :=
  (marked_listed.back b).resolve_left fun z => t fun k u => marked_listed.called ▸ (z ▸ b).2 k u
theorem Book.stepped_back {j n v count s l} (b : (B.stepped j n v count s).Complete Cs l) : B.Complete Cs l :=
  complete_of_called (fun _ e => (stepped_called.1 e).resolve_left fun z => by simpa using congrArg View.steps z.2) b
/-- The number of attempts with a Commit. -/
def Counted (B : Book p) (t : ℕ) : Prop := ∃ F : Finset Name, (∀ a, a ∈ F ↔ ∃ x, (x, a) ∈ B.committed) ∧ t = #F
theorem Counted.lt {t x a} (h : Counted B t) (hs : B.Stocked C Q) (u : ∃ j, (j, x) ∈ B.handed) (v : a ∈ x.allAttempts) (new : ¬ ∃ x, (x, a) ∈ B.committed) : t < Q := by
  obtain ⟨F, e, rfl⟩ := h
  have sub : insert a F ⊆ B.begun := insert_subset ((hs.handed _ _ u.choose_spec).begun v) fun b m =>
    let ⟨_, w⟩ := (e b).1 m; let ⟨w, _, z⟩ := hs.committed _ _ w; (hs.handed _ _ z).begun w
  have := card_le_card sub; rw [card_insert_of_notMem fun m => new ((e a).1 m)] at this
  exact this.trans hs.cap
theorem Counted.commit {t x a} (h : Counted B t) (e : B'.committed = insert (x, a) B.committed) :
    Counted B' (if ∃ x, (x, a) ∈ B.committed then t else t + 1) := by
  obtain ⟨F, u, rfl⟩ := h
  refine ⟨insert a F, fun b => ?_, ?_⟩
  · simp only [mem_insert, u, e, Set.mem_insert_iff, Prod.mk.injEq, exists_or, exists_and_right, exists_eq, true_and]
  · rw [card_insert_eq_ite]; simp only [u]
/-- The numbers that have shown are those of the records. -/
structure Masked (B : Book p) (m : Name → Option (Name × Chal × Long)) : Prop where
  source : ∀ κ, m κ ≠ none → ∃ n r i, B.records n = some r ∧ (r.list.at i).kit = κ ∧ r.numbers i ≠ none
  value : ∀ n r i y, B.records n = some r → r.numbers i = some y → m (r.list.at i).kit = some ((r.list.at i).attempt, y.1.chal, y.2)
theorem Masked.same {m} (h : Masked B m) (e : B'.records = B.records) : Masked B' m := ⟨e ▸ h.source, e ▸ h.value⟩
theorem Masked.note {m n r'} (h : Masked B m) (hB : B'.records = update B.records n (some r'))
    (hr : (B.records n = none ∧ r'.numbers = fun _ => none) ∨ ∃ r, B.records n = some r ∧ r'.list = r.list ∧ r'.numbers = r.numbers) : Masked B' m := by
  refine ⟨fun κ e => ?_, fun n' r i y e a => ?_⟩
  · obtain ⟨n', r, i, a, b, c⟩ := h.source κ e
    have := h.source; rw [hB]; simp only [update_apply]; grind
  · have := h.value n'; rw [hB, update_apply] at e; grind
theorem Masked.free {m j κ} (h : Masked B m) (hs : B.Inv C Cs Q) (ok : Bounded C Cs) (f : B.mark j (.kit κ) = .free) : m κ = none := by_contra fun e => by
  obtain ⟨n, r, i, a, rfl, c⟩ := h.source κ e
  obtain ⟨y, z⟩ := Option.ne_none_iff_exists'.1 c
  exact c (hs.left_unnumbered a ((hs.earlier ok f (hs.records n r a).complete (Listing.at_kit (hs.within a z).1)).2 _ rfl))
theorem Masked.next {m n r i π} (h : Masked B m) (hs : B.Inv C Cs Q) (ok : Bounded C Cs) (hr : B.records n = some r) (t : B.Numbers Cs r i π) :
    m (r.list.at i).kit = none := by_contra fun e => by
  obtain ⟨n', r', i', a, b, c⟩ := h.source _ e
  obtain ⟨y, z⟩ := Option.ne_none_iff_exists'.1 c
  obtain ⟨rfl, rfl⟩ := hs.one_number ok hr t.2 a z b.symm
  cases hr.symm.trans a; exact c t.1
theorem Masked.number {m n r i π D} (h : Masked B m) (hs : B.Inv C Cs Q) (ok : Bounded C Cs) (hr : B.records n = some r) (t : B.Numbers Cs r i π) :
    Masked (B.numbered r i π D) (update m (r.list.at i).kit (some ((r.list.at i).attempt, π.chal, D))) := by
  have un := h.next hs ok hr t
  have rc (n') : (B.numbered r i π D).records n' = if n' = n then some { r with numbers := update r.numbers i (some (π, D)) } else B.records n' :=
    note_records.trans (by rw [(hs.records n r hr).coin])
  refine ⟨fun κ e => ?_, fun n' r' i' y e a => ?_⟩
  · by_cases x : κ = (r.list.at i).kit
    · exact ⟨n, _, i, (rc n).trans (if_pos rfl), x.symm, by simp⟩
    · obtain ⟨n', r', i', a, b, c⟩ := h.source κ (by rwa [update_of_ne x] at e)
      by_cases z : n' = n
      · subst z; cases hr.symm.trans a
        exact ⟨n', _, i', (rc n').trans (if_pos rfl), b, by simp only [update_apply]; grind⟩
      · exact ⟨n', r', i', (rc n').trans ((if_neg z).trans a), b, c⟩
  · have := h.value n'; rw [rc] at e
    split_ifs at e with z
    · cases e; simp only [update_apply] at a ⊢; grind
    · simp only [update_apply]; grind
namespace Book.Inv
variable (hs : B.Inv C Cs Q) (ok : Bounded C Cs)
include hs
theorem masking {n r i π} (hr : B.records n = some r) (t : B.Numbers Cs r i π) : i < r.list.positions.length ∧ Fit π.chal ∧ ¬ B.Left Cs r.list i := by
  obtain ⟨j, s⟩ := (hs.sized (hs.records n r hr).complete).2.1
  obtain ⟨v, a, b, c⟩ := t.2 j s
  refine ⟨b ▸ (List.getElem?_eq_some_iff.1 c).1.trans_le (hs.views j v a).2.1.short, (hs.views j v a).2.1.fit _ (List.mem_of_getElem? c), fun ⟨k, u, _, _, w⟩ => ?_⟩
  obtain ⟨v, a, b, c⟩ := t.2 k u
  exact (w v a b).not_gt (List.getElem?_eq_some_iff.1 c).1
theorem alive {n r i} (hr : B.records n = some r) (e : r.passed = none ∨ i < r.asked) : ¬ B.Dead r.list i := fun d => by
  obtain ⟨k, a, b⟩ := d.passed ((hs.records n r hr).coin ▸ hr)
  have := (hs.records n r hr).passed k b
  rcases e with e | e
  exacts [by simp [e] at b, by omega]
include ok
/-- The items of a list that a signer may join: made, committed under this name, and dead in all complete lists. -/
theorem joins {j l i} (t : B.Joins j l) (lt : i < l.positions.length) : (l.coin.1, (l.at i).attempt) ∈ B.committed ∧
    (∀ x, (x, (l.at i).attempt) ∈ B.committed → x = l.coin.1) ∧ .kit (l.at i).kit ∈ B.made := by
  have o : B.Owns j l.coin := .inl t.coin
  have a := hs.has_items ok o t.valid (Listing.at_attempt lt).mem
  obtain ⟨b, c⟩ := hs.toStocked.fits ok.1 ok.2.1 (hs.owns j _ o).sized (hs.full j _ o)
  exact ⟨(hs.full j _ o).2 _ a, fun x m => let ⟨u, _, w⟩ := hs.committed _ _ m
    hs.toStocked.same_request ok.1 ok.2.1 (y := .attempt _) (hs.owns j _ o).sized (hs.full j _ o) w a u, c.made _ (hs.has_items ok o t.valid (Listing.at_kit lt).mem)⟩
/-- The attempt at the position that is asked for was not tested. -/
theorem untested {n r m r' i'} (hr : B.records n = some r) (e : r.passed = none) (lt : r.asked < r.list.positions.length) (hr' : B.records m = some r')
    (a : r'.list.At i' (.attempt (r.list.at r.asked).attempt)) : ¬ i' < r'.asked := fun u => by
  have F := hs.records n r hr; have F' := hs.records m r' hr'
  by_cases z : r.list = r'.list
  · obtain rfl : n = m := by rw [← F.coin, z, F'.coin]
    cases hr.symm.trans hr'
    exact u.ne (a.unique (hs.sized F.complete).2.2.1.nodup (Listing.at_attempt lt))
  · exact (hs.live_once ok F.complete F'.complete z (Listing.at_attempt lt) a).elim (hs.alive hr (.inl e)) (hs.alive hr' (.inr u))
end Book.Inv
theorem exists_same {n r r'} (hB : B'.records = update B.records n (some r')) (hr : B.records n = some r) (m) (P : Record p → Prop) (e : P r' ↔ P r) :
    (∃ s, B.records m = some s ∧ P s) ↔ ∃ s, B'.records m = some s ∧ P s := by
  rw [hB, update_apply]; split_ifs with z
  exacts [by simp [z, hr, e], .rfl]

/-! ## The calls -/
def plainUse (p : Profile) (Q : ℕ) : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) (Used p)
  | .inl _, u, Φ => ∀ r, Φ r u
  | .inr x, u, Φ => u.Allows Q x ∧ ∀ r, Φ r (u.note x r)
theorem plainUse_mono : (plainUse p Q).Mono := by
  rintro (x | x) s Φ Φ' h a
  exacts [fun r => h _ _ (a r), ⟨a.1, fun r => h _ _ (a.2 r)⟩]
theorem obeys_of {Φ} {c : Code p α} {u : Used p} (h : Runs (plainUse p Q) Φ c u) : Obeys Q c u := by
  induction c generalizing u with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact fun r => ih r (h r)
    | inr x => exact ⟨h.1, fun r => ih r (h.2 r)⟩
structure Tied (Cs : Finset p.Signer) (B : Book p) (u : Used p) : Prop where
  made : u.made = B.made
  names : ∀ a, (u.names a).Nodup ∧ ∀ x, x ∈ u.names a ↔ (x, a) ∈ B.committed
  tries : Counted B u.tries
  tested : ∀ a, a ∈ u.tested ↔ ∃ n r, B.records n = some r ∧ ∃ i, r.list.At i (.attempt a) ∧ i < r.asked
  masks : Masked B u.numbers
  lists : ∀ n ps, u.lists n = some ps ↔ ∃ l, B.Complete Cs l ∧ l.coin = n ∧ l.positions = ps
  void : ∀ n ∈ u.void, u.lists n ≠ none ∧ B.records n = none
  latest : ∀ l i y, B.Complete Cs l → l.At i y → u.latest y = some l.coin ∨ (B.Dead l i ∧ ∀ κ, y = .kit κ → B.Left Cs l i)
  passed : ∀ n a, (n, a) ∈ u.passed ↔ ∃ r, B.records n = some r ∧ ∃ k, r.passed = some k ∧ r.list.At k (.attempt a)
namespace Tied
variable {u : Used p} (h : Tied Cs B u) (hs : B.Inv C Cs Q) (ok : Bounded C Cs) (q : Next C Cs Q G B B') (hG : ∀ x, G x → B.Lets C x)
include h hs ok q hG
theorem latest' {l i y} (a : B.Complete Cs l) (b : l.At i y) : u.latest y = some l.coin ∨ (B'.Dead l i ∧ ∀ κ, y = .kit κ → B'.Left Cs l i) :=
  (h.latest l i y a b).imp id fun e => ⟨hs.dead q e.1, fun κ z => hs.left ok q hG (e.2 κ z)⟩
/-- A move that keeps the records and the complete lists. -/
theorem next (a : B'.records = B.records) (b : B'.made = B.made) (c : B'.committed = B.committed) (d : ∀ l, B'.Complete Cs l → B.Complete Cs l) : Tied Cs B' u :=
  ⟨b ▸ h.made, c ▸ h.names, by simpa only [Counted, c] using h.tries, a ▸ h.tested, h.masks.same a,
    fun n ps => (h.lists n ps).trans (exists_congr fun l => and_congr_left' ⟨(·.next q), d l⟩), a ▸ h.void,
    fun l _ _ e x => h.latest' hs ok q hG (d l e) x, a ▸ h.passed⟩
omit q hG in
theorem allows {j l} (t : B.Joins j l) (j' known) : u.Allows Q (.complete l j' known) := by
  refine ⟨by_contra fun e => ?_, t.valid.nodup, t.valid.short, fun x hx => ?_⟩
  · obtain ⟨ps, e⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨l', a, b, -⟩ := (h.lists _ _).1 e
    exact hs.incomplete t.coin a b
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨lt, rfl⟩ := Listing.at_of hi
  have f₁ := t.items _ (Listing.at_attempt lt).mem; have f₂ := t.items _ (Listing.at_kit lt).mem
  obtain ⟨m₁, m₂, m₃⟩ := hs.joins ok t lt
  refine ⟨?_, fun e => ?_, h.made ▸ m₃, h.masks.free hs ok f₂, fun n l' e i' y hy z => ?_⟩
  · obtain ⟨nd, mem⟩ := h.names (l.at i).attempt
    exact List.perm_singleton.1 ((List.perm_ext_iff_of_nodup nd (List.nodup_singleton _)).2 fun x => by
      rw [mem, List.mem_singleton]; exact ⟨m₂ x, fun e => e ▸ m₁⟩)
  · obtain ⟨n, r, a, i', b, c⟩ := (h.tested _).1 e
    exact hs.alive a (.inr c) (hs.earlier ok f₁ (hs.records n r a).complete b).1
  · obtain ⟨l', a, rfl, rfl⟩ := (h.lists n l').1 e
    obtain ⟨lt', rfl⟩ := Listing.at_of hy
    obtain ⟨r, b, rfl, k, c, d⟩ : B.Dead l' i' := z.elim (fun z => (hs.earlier ok f₁ a (z ▸ Listing.at_attempt lt')).1)
      fun z => (hs.earlier ok f₂ a (z ▸ Listing.at_kit lt')).1
    exact ⟨_, Listing.take_at.2 ⟨k, c, Listing.get_at (c.trans lt')⟩, (h.passed _ _).2 ⟨r, b, k, d, Listing.at_attempt (c.trans lt')⟩⟩
/-- The last call of List. -/
theorem complete {j l known e} (t : B.Joins j l) (ag : (B.marked j l).Agreed Cs (base l)) (a : Marked B' B j l) (b : B'.made = B.made) (c : B'.committed = B.committed)
    (d : (known = none ∧ B'.records = B.records) ∨ (known ≠ none ∧ ∃ s, B'.records = update B.records l.coin (some ⟨l, s, fun _ => none, 0, none⟩))) :
    Tied Cs B' (u.note (.complete l j known) e) := by
  have un := hs.untossed t.coin
  have old {m} (P : Record p → Prop) (no : ∀ s, ¬ P ⟨l, s, fun _ => none, 0, none⟩) : (∃ r, B.records m = some r ∧ P r) ↔ ∃ r, B'.records m = some r ∧ P r := by
    rcases d with ⟨-, d⟩ | ⟨-, s, d⟩ <;> rw [d]
    rw [update_apply]; split_ifs with z
    exacts [by simp [z, un, no], .rfl]
  refine ⟨b ▸ h.made, c ▸ h.names, show Counted B' u.tries by simpa only [Counted, c] using h.tries, fun x => (h.tested x).trans (exists_congr fun _ => old _ (by simp)), ?_,
    fun m ps => ?_, fun m z => ?_, fun l' i y z x => ?_, fun m x => (h.passed m x).trans (old _ (by simp))⟩
  · rcases d with ⟨-, d⟩ | ⟨-, s, d⟩
    exacts [h.masks.same d, h.masks.note d (.inl ⟨un, rfl⟩)]
  · show update u.lists l.coin _ m = _ ↔ _
    rw [update_apply]; split_ifs with z
    · subst z
      refine ⟨fun e => ⟨l, complete_marked ag a, rfl, Option.some.inj e⟩, fun ⟨l', x, w, v⟩ => ?_⟩
      rw [← v, (a.back x).resolve_right fun x => hs.incomplete t.coin x w]
    · exact (h.lists m ps).trans (exists_congr fun l' => and_congr_left fun w => ⟨(·.next q), fun x => (a.back x).resolve_left fun e => z (e ▸ w.1.symm)⟩)
  · have := h.void m; have := (h.allows hs ok t j known).1
    simp only [Used.note, update_apply] at z ⊢
    rcases d with ⟨rfl, d⟩ | ⟨w, s, d⟩ <;> simp only [d, update_apply] <;> grind
  · show (if _ then _ else _) = _ ∨ _
    rcases a.back z with rfl | z
    · exact .inl (if_pos x.mem)
    · split_ifs with w
      · have := hs.earlier ok (t.items y w) z x
        exact .inr ⟨hs.dead q this.1, fun κ e => hs.left ok q hG (this.2 κ e)⟩
      · exact h.latest' hs ok q hG z x
end Tied

theorem asks_plain {u} (ok : Bounded C Cs) (hG : ∀ x, G x → B.Lets C x) (hs : B.Inv C Cs Q) (h : Tied Cs B u) : Asks C Cs Q G (plainUse p Q) (Tied Cs) B u where
  quiet _ q := h.next hs ok (.quiet q) hG q.rest.1 q.rest.2.1 q.rest.2.2.1 fun _ => complete_of_called fun _ => q.rest.2.2.2.2.2 ▸ id
  key a _ := ⟨trivial, fun _ => h.next hs ok (.key a) hG rfl rfl rfl fun _ => id⟩
  nonce _ _ a := ⟨fun e => a (h.made ▸ e), fun _ => { h with made := congrArg (insert _) h.made, masks := h.masks.same rfl }⟩
  kit _ _ a := ⟨fun e => a (h.made ▸ e), fun _ => { h with made := congrArg (insert _) h.made, masks := h.masks.same rfl }⟩
  commit x a _ _ b c d := by
    obtain ⟨nd, mem⟩ := h.names a
    have new : x ∉ u.names a := fun e => d ((mem x).1 e)
    have nil : u.names a = [] ↔ ¬ ∃ x, (x, a) ∈ B.committed := by simp only [List.eq_nil_iff_forall_not_mem, mem, not_exists]
    refine ⟨⟨h.made ▸ (hs.handed _ _ b.choose_spec).made (.attempt a) c, new, hs.toStocked.names (a := a) (List.nodup_cons.2 ⟨new, nd⟩) fun x' m => ?_,
      fun e => h.tries.lt hs.toStocked b c (nil.1 e)⟩, fun _ => { h with names := fun a' => ?_, tries := ?_, masks := h.masks.same rfl }⟩
    · exact (List.mem_cons.1 m).elim (fun e => e ▸ ⟨c, b⟩) fun m => hs.committed _ _ ((mem x').1 m)
    · show (update u.names a _ a').Nodup ∧ ∀ x', x' ∈ update u.names a _ a' ↔ (x', a') ∈ insert (x, a) B.committed
      rw [update_apply]; split_ifs with z
      · subst z; exact ⟨List.nodup_cons.2 ⟨new, nd⟩, fun x' => by simp [mem]⟩
      · exact ⟨(h.names a').1, fun x' => by simp [(h.names a').2, z]⟩
    · have := h.tries.commit (B' := { B with committed := insert (x, a) B.committed }) rfl
      show Counted _ (if _ then _ else _)
      simp only [nil, ite_not]; exact this
  plus _ _ _ := ⟨trivial, fun _ => h⟩
  list _ _ _ t a := ⟨trivial, fun _ => h.next hs ok (.list t a) hG (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks])
    (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) fun _ => listed_back a⟩
  complete j l named _ t a b := ⟨h.allows hs ok t .., fun e => h.complete hs ok (.complete t a b) hG t a marked_completed (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks])
    (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) (.inr ⟨nofun, _, rfl⟩)⟩
  voided j l _ t a b := ⟨h.allows hs ok t .., fun e => h.complete hs ok (.voided t a b) hG t a marked_voided (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks])
    (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) (.inl ⟨rfl, by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]⟩)⟩
  step k j n v e numbers count said _ t _ g := by
    refine (runs_mapM plainUse_mono _ (fun _ _ s => s = u) (fun i _ _ s z => ?_) _ [] u rfl).mono plainUse_mono fun c s z => z ▸ ⟨fun _ => ?_, fun picks _ a b => ?_⟩
    · exact pick_runs plainUse_mono (fun _ _ => True) (fun _ _ _ a r => a r trivial) ⟨trivial, fun _ _ _ _ _ _ _ _ => z⟩
    · exact h.next hs ok (.quiet .close) hG rfl rfl rfl fun _ => id
    · exact h.next hs ok (.step (s := ⟨numbers, picks, said⟩) t a b g) hG (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks])
        (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) fun _ => stepped_back
  number n r i π _ hr t := by
    obtain ⟨lt, fit, nl⟩ := hs.masking hr t
    have F := hs.records n r hr
    refine ⟨⟨h.masks.next hs ok hr t, fit, n, r.list.positions, i, F.coin ▸ (h.latest _ i _ F.complete (Listing.at_kit lt)).resolve_right fun e => nl (e.2 _ rfl),
      (h.lists _ _).2 ⟨_, F.complete, F.coin, rfl⟩, fun e => by simpa [hr] using (h.void n e).2, _, Listing.get_at lt, rfl, rfl⟩, fun D => ?_⟩
    have q : Next C Cs Q G B (B.numbered r i π D) := .number hr t
    have hB : (B.numbered r i π D).records = update B.records n (some { r with numbers := update r.numbers i (some (π, D)) }) := F.coin ▸ rfl
    refine ⟨h.made, h.names, h.tries, fun a => (h.tested a).trans (exists_congr fun m => exists_same hB hr m _ .rfl), h.masks.number hs ok hr t, h.lists,
      fun m e => ⟨(h.void m e).1, ?_⟩, fun l i y a b => h.latest' hs ok q hG a b, fun m a => (h.passed m a).trans (exists_same hB hr m _ .rfl)⟩
    have := (h.void m e).2; rw [hB, update_of_ne, this]; rintro rfl; rw [hr] at this; cases this
  ask r v y _ hr hy t := by
    have F := hs.records _ r hr
    have lt := (hs.within hr hy).1
    have nd := (hs.sized F.complete).2.2.1.nodup
    have la {z} (a : r.list.At r.asked z) : u.latest z = some v.list.coin :=
      F.coin ▸ (h.latest _ _ z F.complete a).resolve_right fun e => hs.alive hr (.inl t.2.2.2.1) e.1
    refine ⟨⟨fun e => ?_, h.masks.value _ r _ y hr hy, v.list.coin, r.list.positions, r.asked, congrArg _ F.coin.symm, ⟨la (Listing.at_kit lt),
      (h.lists _ _).2 ⟨_, F.complete, F.coin, rfl⟩, fun e => by simpa [hr] using (h.void _ e).2, _, Listing.get_at lt, rfl, rfl⟩, la (Listing.at_attempt lt),
      fun z e => ?_⟩, fun z => ?_⟩
    · obtain ⟨m, r', a, i', b, c⟩ := (h.tested _).1 e; exact hs.untested ok hr t.2.2.2.1 lt a b c
    · obtain ⟨k, a, b⟩ := Listing.take_at.1 e
      obtain ⟨lk, rfl⟩ := Listing.at_of b
      refine ⟨(h.tested _).2 ⟨_, r, hr, k, Listing.at_attempt lk, a⟩, fun w => ?_⟩
      obtain ⟨r', c, k', d, -⟩ := (h.passed _ _).1 w
      cases hr.symm.trans c; rw [t.2.2.2.1] at d; cases d
    have q : Next C Cs Q G B (B.asked r z.isSome) := .ask hr t
    have hB : (B.asked r z.isSome).records = update B.records v.list.coin
        (some { r with asked := r.asked + 1, passed := if z.isSome then some r.asked else none }) := F.coin ▸ rfl
    have one {k a} (x : r.list.At k (.attempt a)) : k = r.asked ↔ a = (r.list.at r.asked).attempt :=
      ⟨fun e => e ▸ x.attempt, fun e => x.unique nd (e ▸ Listing.at_attempt lt)⟩
    refine ⟨h.made, h.names, h.tries, fun a => ?_, h.masks.note hB (.inr ⟨r, hr, rfl, rfl⟩), h.lists, fun m e => ⟨(h.void m e).1, ?_⟩,
      fun l i y a b => h.latest' hs ok q hG a b, fun m a => ?_⟩
    · show a = _ ∨ a ∈ u.tested ↔ _
      rw [h.tested, hB]
      refine ⟨?_, fun ⟨m, s, e, k, b, c⟩ => ?_⟩
      · rintro (e | ⟨m, s, e, k, b, c⟩)
        · exact ⟨_, _, update_self .., r.asked, e ▸ Listing.at_attempt lt, Nat.lt_succ_self _⟩
        · by_cases w : m = v.list.coin
          · subst w; cases hr.symm.trans e; exact ⟨_, _, update_self .., k, b, Nat.lt_succ_of_lt c⟩
          · exact ⟨m, s, (update_of_ne w ..).trans e, k, b, c⟩
      · by_cases w : m = v.list.coin
        · rw [w, update_self] at e; cases e; exact (Nat.lt_succ_iff_lt_or_eq.1 c).symm.imp (one b).1 fun c => ⟨_, r, hr, k, b, c⟩
        · exact .inr ⟨m, s, (update_of_ne w ..).symm.trans e, k, b, c⟩
    · have := (h.void m e).2; rw [hB, update_of_ne, this]; rintro rfl; rw [hr] at this; cases this
    · show (m, a) ∈ u.passed ∨ z ≠ none ∧ u.latest _ = some m ∧ a = _ ↔ _
      rw [h.passed, la (Listing.at_attempt lt), hB]
      by_cases w : m = v.list.coin
      · subst w
        simp only [update_self, hr, Option.some.injEq, exists_eq_left', t.2.2.2.1, reduceCtorEq, false_and, exists_false, false_or, true_and]
        cases z
        · simp
        · simpa using ⟨fun e => e ▸ Listing.at_attempt lt, (·.attempt)⟩
      · simp [update_of_ne w, Ne.symm w]

theorem oneUse : OneUse := fun p C Cs Q _ A ok => obeys_of <|
  around_runs ok plainUse_mono (Tied Cs) (fun _ _ _ h _ => h) (fun _ _ _ => asks_plain ok) A
    ⟨rfl, by simp, ⟨∅, by simp, rfl⟩, by simp, ⟨by simp, by simp⟩, by simp [Complete], by simp, by simp [Complete], by simp⟩

/-- The invariant holds at the end of each run, on all replies. -/
theorem around_inv (ok : Bounded C Cs) (A : Adversary p α) : Leaves (fun o => o.2.Inv C Cs Q) (around C Cs Q A) :=
  Runs.leaves <| Runs.serve OutsideTables.anyReply_mono (fun (B : Book p) _ => B.Inv C Cs Q) _ (fun x B _ a => by
    rcases x with x | x
    · exact fun _ => a
    · exact Runs.map OutsideTables.anyReply_mono ((runs_and OutsideTables.anyReply_mono (OutsideTables.runs_any _) (a.step ok id)).mono
        OutsideTables.anyReply_mono fun _ _ e => e.2)) A {} () .first
theorem sure_of_leaves {H : Bytes → Out} {key : Key} {Φ : α → Prop} {c : Code p α} (h : Leaves Φ c) (V) : Sure H (fun e => Φ e.1) (c.serve (keeper key) V) := by
  induction c generalizing V with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b) V
  | ask x k ih => cases x with
    | inl x => exact ih _ (h _) V
    | inr x => exact fun r _ => ih r.1 (h _) r.2
theorem approved : Approved := fun _ _ _ _ _ A _ _ ok e he m hm =>
  have h := (sure_of_leaves (around_inv ok A) {}).fixed e he
  let ⟨l, a, b⟩ := h.signed m hm
  ⟨l, a, (h.sized b).1, (h.sized b).2.1, b.2⟩

end LargeFew
