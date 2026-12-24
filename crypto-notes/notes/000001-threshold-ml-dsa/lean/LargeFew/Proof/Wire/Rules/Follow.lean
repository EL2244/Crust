import LargeFew.Proof.Wire.Rules.Asking
import LargeFew.Proof.Wire.Rules.Toss

/-! # The record of the board for sums follows the book and the vault -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {key : Key} {gate : Prop} {e : Word}
  {B B' : Book p} {V V' : Vault p} {v v' : View p} {k n n' : ℕ}

/-! ## Views -/
theorem before_next (s) : before (v.next s) = v := by simp [before, View.next]
theorem upTo_next (s) {t} (h : t ≤ v.steps.length) : upTo (v.next s) t = upTo v t := by simp [upTo, View.next, List.take_append_of_le_length h]
theorem upTo_all : upTo v v.steps.length = v := by simp [upTo]
theorem answered_mono (h : v.steps <+: v'.steps) : v.answered ≤ v'.answered := by
  obtain ⟨t, e⟩ := h
  by_cases z : t = []
  · simp [View.answered, ← e, z]
  · refine View.answered_le.trans ?_
    simp [View.answered, View.told, ← e, List.dropLast_append_of_ne_nil z]
theorem before_upTo (h : v'.Before v) (s : v'.steps ≠ []) : ∃ t, v' = upTo v t := by
  obtain ⟨a, b, c⟩ := h; obtain ⟨l, e, st⟩ := v'
  exact ⟨st.length, by simp only [upTo] at a b c ⊢; rw [a, c s, ← List.prefix_iff_eq_take.1 b]⟩
theorem home_spec {i} (h : i < v.answered) : ∃ c, 0 < c ∧ (upTo v c).steps ≠ [] ∧ home v i = upTo v c ∧ Answers (upTo v c) i := by
  have ex : ∃ t, i < (upTo v t).answered := ⟨v.steps.length, by rwa [upTo_all]⟩
  obtain ⟨c, spec, least⟩ : ∃ c, i < (upTo v c).answered ∧ ∀ t < c, ¬ i < (upTo v t).answered := ⟨_, Nat.find_spec ex, fun _ => Nat.find_min ex⟩
  have le : c ≤ v.steps.length := not_lt.1 fun z => least _ z (by rwa [upTo_all])
  have ne : (upTo v c).steps ≠ [] := fun z => by simp [View.answered, z] at spec
  have pos : 0 < c := Nat.pos_of_ne_zero fun z => ne (by simp [z, upTo])
  refine ⟨c, pos, ne, congrArg (upTo v) ?_, ?_, spec⟩
  · rw [← card_range c]; congr 1; ext t
    simp only [mem_filter, mem_range]
    refine ⟨fun ⟨_, b⟩ => by_contra fun z => ?_, fun z => ⟨by omega, not_lt.1 (least t z)⟩⟩
    have := answered_mono (v := upTo v c) (v' := upTo v t) (List.take_prefix_take_left (not_lt.1 z))
    omega
  · rw [show before (upTo v c) = upTo v (c - 1) by simp [before, upTo, List.dropLast_eq_take, List.take_take, min_eq_left le]]
    exact not_lt.1 (least _ (by omega))
/-- The told values of all requests are in form. -/
def Told (R : Rings p) (v : View p) : Prop := ∀ t, ∀ y ∈ v.steps[t]?, y.numbers = numbers R (upTo v t) y.said ∧ Formed R (upTo v t) y.said ∧
  (upTo v t).told.length + y.numbers.length = (upTo v t).picks.length
theorem Told.next (h : Told R v) {s : Step p} (a : s.numbers = numbers R v s.said) (b : Formed R v s.said) (c : v.told.length + s.numbers.length = v.picks.length) :
    Told R (v.next s) := fun t y m => by
  rcases lt_or_ge t v.steps.length with lt | ge
  · rw [upTo_next s lt.le]; exact h t y (by rwa [Option.mem_def, View.next_steps, List.getElem?_append_left lt] at m)
  · rw [Option.mem_def, View.next_steps, List.getElem?_append_right ge, List.getElem?_singleton] at m
    split_ifs at m with z; cases m
    rw [show t = v.steps.length by omega, upTo_next _ le_rfl, upTo_all]; exact ⟨a, b, c⟩
theorem Job.Shows.agree {J J' : Job R} {d} (h : J'.Shows v d) (a : J.Agree v.list.coin.1 J') (pc : v.Paced) (has : ∀ y ∈ v.list.items, v.list.coin.1.Has y) : J.Shows v d := by
  have one {i} (lt : i < v.picks.length) : J.number v i = J'.number v i ∧ (J.Passes v i ↔ J'.Passes v i) ∧ J.verdict v i = J'.verdict v i := by
    have lt := lt.trans_le pc.short
    have u := a.2.2.1 _ (has _ (Listing.at_attempt lt).mem); have w := a.2.2.2 _ (has _ (Listing.at_kit lt).mem)
    have ps : J.Passes v i ↔ J'.Passes v i := by simp only [Job.Passes, w]
    exact ⟨by simp only [Job.number, a.1, u.1, w], ps, if_congr ps (by simp only [a.1, u.2]) rfl⟩
  refine fun i => ⟨fun m => (one m.2).1 ▸ (h i).1 m, (h i).2.trans ?_⟩
  by_cases m : Answers v i
  · have lt := m.2.trans_le pc.answered_le
    rw [(one lt).2.2]
    refine if_congr (and_congr_right' (and_congr (forall₂_congr fun n w => ?_) (forall₂_congr fun n w => ?_))) rfl rfl
    exacts [by rw [(one (w.trans_le pc.answered_le)).1], (one (w.trans lt)).2.1.symm.not]
  · simp [m]

namespace Sum
variable {D : Sum.Rec R} {s : State R}
/-- At most k kits are made, if at most n more are, or k allows 16 kits for each attempt. -/
def Budget (Q k : ℕ) (B : Book p) (n : ℕ) : Prop := (∃ F : Finset Name, (∀ κ, .kit κ ∈ B.made → κ ∈ F) ∧ #F + n ≤ k) ∨ 16 * Q ≤ k
/-- The first attempts of complete lists differ, so their kits are at most 16 Q. -/
theorem kits_le {B : Book p} (h : B.Inv C Cs Q) (ok : Bounded C Cs) (F : Finset Name)
    (hF : ∀ κ ∈ F, ∃ c r i, B.records c = some r ∧ i < r.list.positions.length ∧ (r.list.at i).kit = κ) : #F ≤ 16 * Q := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨κ₀, m₀⟩
  · simp
  haveI : Nonempty (Coin p) := let ⟨c, _⟩ := hF κ₀ m₀; ⟨c⟩
  haveI : Nonempty (Record p) := let ⟨_, r, _⟩ := hF κ₀ m₀; ⟨r⟩
  choose! c r i rec lt kit using hF
  have done (κ) (m : κ ∈ F) := (h.records _ _ (rec κ m)).complete
  have val (κ) (m : κ ∈ F) := (h.sized (done κ m)).2.2.1
  have first (κ) (m : κ ∈ F) : (r κ).list.At 0 (.attempt ((r κ).list.at 0).attempt) := Listing.at_attempt ((Nat.zero_le _).trans_lt (lt κ m))
  refine (card_le_card_of_injOn (t := range 16 ×ˢ B.begun) (fun κ => (i κ, ((r κ).list.at 0).attempt)) (fun κ m => ?_) fun κ m κ' m' e => ?_).trans ?_
  · obtain ⟨j, hj⟩ := (done κ m).1
    have own : B.Owns j (r κ).list.coin := .inr ⟨_, hj, rfl⟩
    obtain ⟨a, ha⟩ := h.toStocked.fits ok.1 ok.2.1 (h.owns j _ own).sized (h.full j _ own)
    exact mem_coe.2 (mem_product.2 ⟨mem_range.2 ((lt κ m).trans_le ((val κ m).short.trans longest_le)), ha.begun (h.has_items ok own (val κ m) (first κ m).mem)⟩)
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have : (r κ).list = (r κ').list := by_contra fun ne => by
      rcases h.live_once ok (done κ m) (done κ' m') ne (first κ m) (e₂ ▸ first κ' m') with ⟨_, -, -, _, z, -⟩ | ⟨_, -, -, _, z, -⟩ <;> omega
    rw [← kit κ m, ← kit κ' m', this, e₁]
  · rw [card_product, card_range]; exact Nat.mul_le_mul_left _ h.cap
variable (C Cs Q key k) in
/-- What each step of the book keeps. -/
structure Core (s : State R) (D : Sum.Rec R) (n : ℕ) : Prop where
  (inv : s.book.Inv C Cs Q) (keyed : Keyed s.book) (budget : Budget Q k s.book n)
  image : ∀ x a, (x, a) ∈ s.book.committed → Quietly C x a (s.vault.noise x a) ∧ s.image x a = image key.1.2 (∑ t, s.vault.noise x a t)
  jobs : ∀ x J, D.jobs x = some J → J.Agree x ⟨key, s.vault, J.named⟩ ∧ s.named x = some J.named ∧ (∃ a, (a, x) ∈ s.book.handed) ∧
    ∀ a ∈ x.allAttempts, (x, a) ∈ s.book.committed
  told : ∀ j c o, s.book.lists j c = some o → Told R o
  kits : ∀ κ ∈ D.kits, ∃ c r i, s.book.records c = some r ∧ (r.list.at i).kit = κ ∧ r.numbers i ≠ none
  won : ∀ a ∈ D.won, ∃ c r i, s.book.records c = some r ∧ r.list.At i (.attempt a) ∧ i < r.asked
  passed : ∀ l i, (l, i) ∈ D.passed → ∃ r, s.book.records l.coin = some r ∧ r.list = l ∧ r.passed = some i
  values : ∀ c r, s.book.records c = some r → Right s.vault r ∧ ∀ i y, r.numbers i = some y → y.2 = trueNumber key s.vault r.list i y.1.chal
variable (Cs) in
/-- Mask and Release have come for each view on which all have sent. -/
def Served (B : Book p) : Prop := ∀ c r v, B.records c = some r → v.list = r.list → B.Agreed Cs v →
  (∀ i π, v.picks[i]? = some π → ∃ D, r.numbers i = some (π, D)) ∧ (TrueTo r v → r.passed ≠ none ∨ v.answered ≤ r.asked)
variable (C Cs Q key k) in
/-- What each move keeps. -/
structure Link (s : State R) (D : Sum.Rec R) (n : ℕ) : Prop extends Core C Cs Q key k s D n where
  (handed : D.handed = s.book.handed) (job : ∀ a x, (a, x) ∈ s.book.handed → D.jobs x ≠ none)
  (who : ∀ v j, j ∈ D.who v ↔ v ∈ s.book.called j ∧ v.steps ≠ []) (served : Served Cs s.book)

theorem made_at (h : B.Inv C Cs Q) (ok : Bounded C Cs) {c r i} (hr : B.records c = some r) (lt : i < r.list.positions.length) :
    .attempt (r.list.at i).attempt ∈ B.made ∧ .kit (r.list.at i).kit ∈ B.made := by
  obtain ⟨j, a⟩ := (h.records c r hr).complete.1
  have o : B.Owns j r.list.coin := .inr ⟨_, a, rfl⟩
  obtain ⟨b, u⟩ := h.toStocked.fits ok.1 ok.2.1 (h.owns j _ o).sized (h.full j _ o)
  exact ⟨u.made _ (h.has_items ok o (h.listed j _ a).1 (Listing.at_attempt lt).mem), u.made _ (h.has_items ok o (h.listed j _ a).1 (Listing.at_kit lt).mem)⟩
/-- A step of the book that makes no Commit, and changes no record but to add a new one. -/
theorem Core.step (h : Core C Cs Q key k s D n) (ok : Bounded C Cs) {x r} (a : Ran g C Cs Q key gate x e s.book s.vault r B' V') (lets : gate → s.book.Lets C x)
    (b : Budget Q k B' n') {I} (im : ∀ x a, (x, a) ∈ B'.committed → Quietly C x a (V'.noise x a) ∧ I x a = Common.image key.1.2 (∑ t, V'.noise x a t))
    (told : ∀ j c o, B'.lists j c = some o → Told R o)
    (records : ∀ c r, B'.records c = some r → s.book.records c = some r ∨ (r.numbers = (fun _ => none) ∧ r.asked = 0)) :
    Core C Cs Q key k { s with book := B', vault := V', image := I } D n' := by
  have q := a.next; have kept := a.kept
  refine ⟨h.inv.next ok q fun _ z => z.1 ▸ lets z.2, (a.keyed h.keyed).1, b, im, fun x J z => ?_, told, fun κ z => ?_, fun y z => ?_, fun l i z => ?_, fun c r z => ?_⟩
  · obtain ⟨⟨u₁, u₂, u₃, u₄⟩, v, ⟨j, w⟩, y⟩ := h.jobs x J z
    have m := (h.inv.handed j x w).made
    exact ⟨⟨u₁, u₂, fun c z => ⟨(u₃ c z).1.trans (kept.nonces c (m (.attempt c) z)).symm, (u₃ c z).2.trans (kept.noise x c (y c z)).symm⟩,
      fun c z => (u₄ c z).trans (kept.kits c (m (.kit c) z)).symm⟩, v, ⟨j, q.handed.1 w⟩, fun c z => q.handed.2.1 (y c z)⟩
  · obtain ⟨c, r, i, u, v, w⟩ := h.kits κ z
    obtain ⟨r', y, le⟩ := h.inv.grows q u
    obtain ⟨_, w⟩ := Option.ne_none_iff_exists'.1 w
    exact ⟨c, r', i, y, le.list ▸ v, by simp [le.numbers _ _ w]⟩
  · obtain ⟨c, r, i, u, v, w⟩ := h.won y z
    obtain ⟨r', y, le⟩ := h.inv.grows q u
    exact ⟨c, r', i, y, le.list ▸ v, w.trans_le le.asked⟩
  · obtain ⟨r, u, v, w⟩ := h.passed l i z
    obtain ⟨r', y, le⟩ := h.inv.grows q u
    exact ⟨r', y, le.list.trans v, le.passed _ w⟩
  · rcases records c r z with u | ⟨u, w⟩
    · obtain ⟨v, w⟩ := h.values c r u
      refine ⟨fun i lt y z => ?_, fun i y z => ?_⟩ <;> have m := made_at h.inv ok u (h.inv.within u z).1
      · rw [kept.kits _ m.2]; exact v i lt y z
      · rw [trueNumber, kept.kits _ m.2, kept.nonces _ m.1]; exact w i y z
    · exact ⟨fun i lt => by simp [w] at lt, fun i y z => by simp [u] at z⟩
theorem Core.image' (h : Core C Cs Q key k s D n) {x r} (a : Ran g C Cs Q key gate x e s.book s.vault r B' V') (c : B'.committed = s.book.committed) (x b)
    (m : (x, b) ∈ B'.committed) : Quietly C x b (V'.noise x b) ∧ s.image x b = Common.image key.1.2 (∑ t, V'.noise x b t) := by
  rw [a.kept.noise x b (c ▸ m)]; exact h.image x b (c ▸ m)

variable (Cs) in
/-- A move that leaves all that the record follows. -/
structure Calm (B B' : Book p) : Prop where
  (handed : B'.handed = B.handed) (committed : B'.committed = B.committed) (called : ∀ j (v : View p), v.steps ≠ [] → (v ∈ B'.called j ↔ v ∈ B.called j))
  lists : ∀ j c o, B'.lists j c = some o → B.lists j c = some o ∨ o.steps = []
  records : ∀ c r, B'.records c = some r → B.records c = some r ∨
    (r.numbers = (fun _ => none) ∧ r.asked = 0 ∧ ∀ v, v.list = r.list → B'.Agreed Cs v → v.steps = [])
theorem Calm.rfl : Calm Cs B B := ⟨.refl _, .refl _, fun _ _ _ => .rfl, fun _ _ _ => .inl, fun _ _ => .inl⟩
theorem calm_leave {j c keep} : Calm Cs B (B.leave j c keep) := { Calm.rfl (B := B) with
  lists := fun _ _ _ e => by rw [leave_lists] at e; split_ifs at e; exact .inl e }
theorem calm_soft (h : B.Local Cs) {x} (a : Soft x B B') : Calm Cs B B' := by
  cases a with
  | leave => exact calm_leave
  | seeds a b => exact { Calm.rfl (B := B) with
      lists := fun _ _ _ e => by
        rw [put_lists] at e; split_ifs at e
        exacts [by cases e; exact .inr (by_contra fun z => (h.opened _ _ _ a).paced.seeds z b), .inl e] }
  | restart => exact { Calm.rfl (B := B) with
      lists := fun _ _ _ e => by simp only [restarted, setMarks, update_apply] at e; split_ifs at e; exact .inl e }
  | _ => exact { Calm.rfl (B := B) with }
def isKit : Call p → Bool | .kit _ => true | _ => false
theorem budget_soft {x} (a : Soft x B B') (b : Budget Q k B n) (c : (isKit x).toNat ≤ n) : Budget Q k B' (n - (isKit x).toNat) := by
  rcases b with ⟨F, u, w⟩ | w
  swap; · exact .inr w
  have same : Budget Q k B (n - (isKit x).toNat) := .inl ⟨F, u, by omega⟩
  cases a with
  | @made y z =>
    by_cases e : ∃ κ, y = .kit κ
    · obtain ⟨κ, rfl⟩ := e; obtain rfl := z κ rfl
      exact .inl ⟨insert κ F, fun κ' m => mem_insert.2 (m.imp (by simp) (u κ')), by have := card_insert_le κ F; simp [isKit] at c ⊢; omega⟩
    · exact .inl ⟨F, fun κ m => u κ (m.resolve_left fun w => e ⟨κ, w.symm⟩), by omega⟩
  | _ => exact same
theorem calm_list (h : B.Local Cs) {j l named} (t : B.Joins j l) : Calm Cs B (afterList Cs B j l named e) := by
  obtain ⟨m, -, -, -, -, -, a, b⟩ := Toss.Link.frame (Cs := Cs) (B := B) (e := e) (j := j) (l := l) (named := named)
  have ca (i) (v : View p) (s : v.steps ≠ []) : v ∈ (afterList Cs B j l named e).called i ↔ v ∈ B.called i := by
    rw [m.called, marked_called]; exact or_iff_right fun z => s (z.2 ▸ rfl)
  refine ⟨a, b, ca, fun i c o z => ?_, fun c r z => ?_⟩
  · rw [m.lists, marked_lists] at z; split_ifs at z; exacts [by cases z; exact .inr rfl, .inl z]
  · have new : ∀ v, v.list = l → (afterList Cs B j l named e).Agreed Cs v → v.steps = [] := fun v u w => by_contra fun s =>
      h.fresh t.coin ((ca j v s).1 (w j (u ▸ (h.owns j _ (.inl t.coin)).member))) (u ▸ rfl)
    unfold afterList at z; split_ifs at z
    · rw [completed_records] at z; split_ifs at z; exacts [by cases z; exact .inr ⟨rfl, rfl, new⟩, .inl z]
    exacts [.inl z, .inl z]
theorem made_list {j l named} : (afterList Cs B j l named e).made = B.made := by unfold afterList; split_ifs <;> dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]
theorem served_nil {r : Record p} (s : v.steps = []) : (∀ i π, v.picks[i]? = some π → ∃ D, r.numbers i = some (π, D)) ∧ (TrueTo r v → r.passed ≠ none ∨ v.answered ≤ r.asked) :=
  ⟨by simp [View.picks, s], fun _ => .inr (by simp [View.answered, s])⟩
theorem Link.calm (h : Link C Cs Q key k s D n) (ok : Bounded C Cs) {x r} (a : Ran g C Cs Q key gate x e s.book s.vault r B' V') (lets : gate → s.book.Lets C x)
    (b : Budget Q k B' n') (m : Calm Cs s.book B') : Link C Cs Q key k { s with book := B', vault := V' } D n' := by
  refine ⟨h.toCore.step ok a lets b (h.image' a m.committed) (fun j c o z => (m.lists j c o z).elim (h.told j c o) fun u t y w => by simp [u] at w)
    fun c r z => (m.records c r z).imp id fun u => ⟨u.1, u.2.1⟩, h.handed.trans m.handed.symm, m.handed ▸ h.job,
    fun v j => (h.who v j).trans (and_congr_left fun u => (m.called j v u).symm), fun c r v z u w => ?_⟩
  by_cases st : v.steps = []
  · exact served_nil st
  · exact (m.records c r z).elim (fun z => h.served c r v z u fun j y => (m.called j v st).1 (w j y)) fun y => (st (y.2.2 v u w)).elim
end Sum

end LargeFew.Wire
