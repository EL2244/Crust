import LargeFew.Proof.Wire.Rules.Follow

/-! # The caller keeps the rules of the board for sums and keys -/
noncomputable section
namespace LargeFew.Wire.Sum
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {key : Key} {k n : ℕ} {D : Rec R} {s : State R}

variable (C Cs k) in
/-- The rules of this board, for the caller of both boards. -/
def rules : Rules (Toss.Post R ⊕ Post R) (Two Toss.Post.Reply Post.Reply) (Rec R) where
  allows := fun | _, .inl x => Toss.Own x | D, .inr x => D.Allows C Cs k x
  ok := fun | .inl x, r => Toss.Lean Cs x r | .inr x, r => Strict x r
  after := fun | D, .inl _, _ => D | D, .inr x, r => D.after x r
theorem wp_toss {x : Toss.Post R} {Φ} (c : Toss.Own x) (h : ∀ r, Toss.Lean Cs x r → Φ r D) : Wp (rules C Cs k) Φ (toss x) D := ⟨c, h⟩
theorem wp_sum {x : Post R} {Φ} (c : D.Allows C Cs k x) (h : ∀ r, Strict x r → Φ r (D.after x r)) : Wp (rules C Cs k) Φ (sum x) D := ⟨c, h⟩
theorem mem_masked {v : View p} {κ} (m : κ ∈ maskedKits v) : ∃ i, Masks v i ∧ (v.list.at i).kit = κ := by
  obtain ⟨i, u, w⟩ := mem_image.1 m
  simp only [bind_def, pure_def, mem_sup, mem_filter, mem_singleton] at u
  obtain ⟨a, u, rfl⟩ := u
  exact ⟨a, u.2, w⟩
/-- The moves that make a kit. -/
def makes : Bytes ⊕ Move R → Bool := fun | .inr (.call (.kit _)) => true | _ => false

namespace Link
variable (fine : Fine R C Cs C') (h : Link C Cs Q key k s D n)
include fine h
theorem soft {gate x} (hx : Softly x) (lets : gate → s.book.Lets C x) (c : (isKit x).toNat ≤ n) :
    Wp (rules C Cs k) (fun r D => Link C Cs Q key k r.2 D (n - (isKit x).toNat)) (s.step g C Cs Q key gate x) D :=
  Wp.step fun _ _ _ a => h.calm fine.bounded a lets (budget_soft (a.soft hx) h.budget c) (calm_soft h.inv.toLocal (a.soft hx))
theorem void {l b} (k' : s.book.key ≠ none) : Wp (rules C Cs k) (fun u D' => D' = D ∧ Link C Cs Q key k u D n ∧ ∃ T, u.book = { s.book with barred := T } ∧
    T l = if ∃ c ∈ b, ¬ s.book.Agreed Cs (base l) ∧ s.book.barred l = none ∧ c ∈ l.signers \ Cs then b else s.book.barred l) (s.void g C Cs Q key l b) D := by
  rcases b with _ | b
  · exact ⟨rfl, h, _, rfl, by simp⟩
  refine Wp.map (Wp.step fun _ B' V' a => ?_)
  have e := a.void k'
  split_ifs at e with c <;> subst e
  · exact ⟨rfl, h.calm fine.bounded a id h.budget { Calm.rfl (B := s.book) with }, _, rfl, by rw [update_self, if_pos ⟨b, rfl, c⟩]⟩
  · exact ⟨rfl, h.calm fine.bounded a id h.budget .rfl, _, rfl, (if_neg fun ⟨_, u, w⟩ => by cases u; exact c w).symm⟩
theorem hand (a x ν) : Wp (rules C Cs k) (fun r D => Link C Cs Q key k r.2 D n) (s.move g C Cs Q key (.hand a x ν)) D := by
  have ok := fine.bounded
  refine Wp.bind (Wp.step fun r B' V' q => ?_)
  obtain ⟨rfl, ⟨r', k', t, rfl⟩ | ⟨r', rfl⟩⟩ := q.hand
  swap; · dsimp only; rw [if_neg r']; exact h
  dsimp only; rw [if_pos r']
  generalize hν : (s.named x).getD ν = ν'
  have first := h.toCore.step ok q id (n' := n) h.budget h.image h.told fun _ _ => .inl
  refine Wp.bind (Wp.mono (Wp.foldlM _ (fun l (u : State R) D' => D' = D ∧ Core C Cs Q key k u D n ∧ u.book.key ≠ none ∧ u.book.handed = insert (a, x) s.book.handed ∧
    u.book.called = s.book.called ∧ u.book.records = s.book.records ∧ u.named x = some ν' ∧
    ∀ z : Fin p.most × Slot R, z ∉ l → nameOf x.attempts z.1 z.2 ∈ x.allAttempts → (x, nameOf x.attempts z.1 z.2) ∈ u.book.committed) ?_ _ _ _ ?_) ?_)
  · rintro z l u _ ⟨rfl, b, c, d₁, d₂, d₃, d₄, m⟩
    refine Wp.map (Wp.step fun _ B' V' q => ?_)
    have w := (q.committed c).2
    have last (z') (y : z' ∉ l) (v : nameOf x.attempts z'.1 z'.2 ∈ x.allAttempts) : (x, nameOf x.attempts z'.1 z'.2) ∈ B'.committed := by
      by_cases o : z' = z
      exacts [o ▸ w ⟨a, d₁ ▸ .inl rfl⟩ (o ▸ v), q.next.handed.2.1 (m z' (by simp [o, y]) v)]
    rcases q.commit c with ⟨new, y, y₁, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩
    · refine ⟨rfl, b.step ok q id b.budget (fun x' a' e => ?_) b.told fun _ _ => .inl, c, d₁, d₂, d₃, d₄, last⟩
      by_cases o : (x', a') = (x, nameOf x.attempts z.1 z.2)
      · cases o; simp only [update_self]; exact ⟨y₁, rfl⟩
      · have old := e.resolve_left o
        rw [q.kept.noise x' a' old]
        refine ⟨(b.image x' a' old).1, Eq.trans ?_ (b.image x' a' old).2⟩
        by_cases o' : x' = x
        · subst o'; rw [update_self, update_of_ne fun z => o (by rw [z])]
        · rw [update_of_ne o']
    · simp only [Option.getD_none, update_eq_self]; exact ⟨trivial, b, c, d₁, d₂, d₃, d₄, last⟩
  · refine ⟨rfl, { first with jobs := fun x' J z => (first.jobs x' J z).imp id (And.imp (fun e => ?_) id) }, k', rfl, rfl, rfl, by simp,
      fun z u => (u (by simp)).elim⟩
    show update s.named x _ x' = _
    by_cases o : x' = x
    · subst o; rw [update_self, ← hν, show s.named x' = _ from e]; rfl
    · rw [update_of_ne o]; exact e
  rintro u _ ⟨rfl, b, c, d₁, d₂, d₃, d₄, m⟩
  have mine : (a, x) ∈ u.book.handed := d₁ ▸ .inl rfl
  have all (c) (w : c ∈ x.allAttempts) : (x, c) ∈ u.book.committed := by obtain ⟨z, rfl⟩ := attempt_at fine.rings t.1.1 w; exact m z (by simp) w
  refine Wp.bind (wp_sum ⟨(mem_sdiff.1 (b.inv.handed a x mine).member).2, fun z => ?_, t.1, fun c w => (b.image x c (all c w)).1, fun J z => ?_,
    fun c w => (b.image x c (all c w)).2, by simp [d₁, h.handed]⟩ fun _ _ => Wp.map (wp_toss (by trivial) fun _ _ => ⟨{ b with jobs := fun x' J z => ?_ },
      by rw [d₁, ← h.handed]; rfl, fun a' x' z => ?_, d₂ ▸ h.who, by unfold Served Agreed; rw [d₂, d₃]; exact h.served⟩))
  · obtain ⟨o, w⟩ := t.1.2.1
    exact ((h.inv.handed a x (h.handed ▸ z)).gone _ (.inl ⟨o, w, rfl⟩)).1 (t.2.2.2.1 (.inl ⟨o, w, rfl⟩))
  · obtain ⟨⟨u₁, -, u₃, u₄⟩, v, -⟩ := b.jobs x J z
    exact ⟨u₁.symm, Option.some.inj (d₄.symm.trans v), fun c w => ⟨(u₃ c w).1.symm, (u₃ c w).2.symm⟩, fun c w => (u₄ c w).symm⟩
  · simp only [Rec.after, update_apply] at z; split_ifs at z with o
    · subst o
      rcases Option.or_eq_some_iff.1 z with z | ⟨-, z⟩
      · exact b.jobs _ J z
      · cases z; exact ⟨⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, d₄, ⟨a, mine⟩, all⟩
    · exact b.jobs x' J z
  · simp only [Rec.after, update_apply]; split_ifs with o
    · simp [Option.or_eq_none_iff]
    · exact h.job a' x' ((d₁ ▸ z :).resolve_left fun w => o (congrArg Prod.snd w))
theorem step (j c y count) : Wp (rules C Cs k) (fun r D => Link C Cs Q key k r.2 D n) (s.move g C Cs Q key (.step j c y count)) D := by
  have ok := fine.bounded
  simp only [State.move]
  rcases ho : s.book.lists j c with _ | o; · exact h
  refine Wp.bind (Wp.step fun r B' V' q => ?_)
  rcases q.step with ⟨r', formed, o', picks, t, len, rfl⟩ | ⟨r', e⟩
  swap
  · dsimp only; rw [Option.filter_eq_none_iff.2 (by simp [r'])]
    rcases e with rfl | rfl
    exacts [h.calm ok q (fun _ => trivial) h.budget .rfl, h.calm ok q (fun _ => trivial) h.budget calm_leave]
  cases ho.symm.trans t.list
  generalize hs : (⟨numbers R o y, picks, y⟩ : Step p) = st at q
  have op := h.inv.opened j c o ho
  have tn : Told R (o.next st) := (h.told j c o ho).next (hs ▸ rfl) (hs ▸ formed) (hs ▸ t.told)
  have li {i m} : (s.book.stepped j c o count st).lists i m = if i = j ∧ m = c then some (o.next st) else s.book.lists i m := op.coin ▸ stepped_lists
  have b := h.toCore.step ok q (fun _ => trivial) (n' := n) h.budget (h.image' q (by dsimp only [Book.stepped, Book.send, Book.put, Book.setMarks])) (fun i m u z => by
    rw [li] at z; split_ifs at z; exacts [by cases z; exact tn, h.told i m u z]) fun _ _ => .inl
  have mine : o.next st ∈ (s.book.stepped j c o count st).called j := stepped_called.2 (.inl ⟨rfl, rfl⟩)
  have pc := (b.inv.views j _ mine).2.1
  have val := b.inv.toLocal.valid mine
  have new : o.next st ∉ s.book.called j := fun z => by have := (op.last _ z op.coin).steps.length_le; simp at this
  have past := h.inv.toLocal.past op.listed
  have own : s.book.Owns j o.list.coin := .inr ⟨_, op.listed, rfl⟩
  obtain ⟨a, ha⟩ := exists_honest ok.1 ok.2.1 past.sized
  obtain ⟨J, hJ⟩ := Option.ne_none_iff_exists'.1 (h.job a _ ((h.inv.full j _ own).1 a ha))
  obtain ⟨agree, nm, -⟩ := b.jobs _ J hJ
  have last : (s.book.stepped j c o count st).Agreed Cs (o.next st) ↔ ((o.next st).list.signers \ Cs).erase j ⊆ D.who (o.next st) := by
    simp only [Agreed, stepped_called, subset_iff, mem_erase, h.who]
    exact forall_congr' fun i => by by_cases z : i = j <;> simp [z]
  have allows {d : Option Shown} (e : d ≠ none ↔ (s.book.stepped j c o count st).Agreed Cs (o.next st)) (sh : ∀ d' ∈ d, J.Shows (o.next st) d')
      (rest : ∀ d' ∈ d, Disjoint (maskedKits (o.next st)) D.kits ∧ #(D.kits ∪ maskedKits (o.next st)) ≤ k ∧
        ∀ i : Fin 16, (d'.2 i).join ≠ none → ((o.next st).list.at i).attempt ∉ D.won) :
      D.Allows C Cs k (.step j (o.next st) (((s.named c.1).map (·.points)).getD fun _ => {}) d) :=
    ⟨past.member, fun z => new ((h.who _ _).1 z).1, ⟨by simp, ⟨pc.short, val.short⟩, ⟨val.nodup, val.pairs⟩, tn⟩,
      fun z => by rw [before_next] at z ⊢; exact (h.who _ _).2 ⟨op.called z, z⟩,
      fun v' z w => before_upTo ((op.last v' ((h.who _ _).1 z).1 (w.trans op.coin)).next st) ((h.who _ _).1 z).2, e.trans last,
      ⟨J, hJ, by rw [← op.coin, show s.named _ = _ from nm]; rfl, sh⟩, rest⟩
  have who {d r} (v i) : i ∈ (D.after (.step j (o.next st) (((s.named c.1).map (·.points)).getD fun _ => {}) d) r).who v ↔
      v ∈ (s.book.stepped j c o count st).called i ∧ v.steps ≠ [] := by
    simp only [Rec.after, update_apply, stepped_called]; split_ifs with z
    · subst z; simp [h.who]
    · simp [h.who, z]
  have old {v} (ne : v ≠ o.next st) (z : (s.book.stepped j c o count st).Agreed Cs v) : s.book.Agreed Cs v := fun i m =>
    (stepped_called.1 (z i m)).resolve_left fun w => ne w.2
  dsimp only
  rw [li, if_pos ⟨rfl, rfl⟩, Option.filter_some, if_pos (by simpa using r')]
  simp only [Option.elim]; split_ifs with ag
  swap
  · refine Wp.map (wp_sum (allows (by simpa using ag) nofun nofun) fun _ _ => ⟨{ b with kits := ?_, won := ?_, passed := ?_ }, h.handed, h.job, who,
      fun m r v z u w => h.served m r v z u (old (by rintro rfl; exact ag w) w)⟩)
    exacts [by simpa [Rec.after] using b.kits, by simpa [Rec.after] using b.won, by simpa [Rec.after] using b.passed]
  obtain ⟨r, hr, el, -⟩ := b.inv.agreed_record (l := o.list) (fun i m => ⟨_, ag i m, rfl, by simp⟩) mine rfl (by simp)
  have F := h.inv.records _ r hr
  have tl : (o.next st).told.length = o.picks.length := by rw [pc.told]; simp [View.picks]
  have mem : j ∈ r.list.signers \ Cs := el ▸ past.member
  have prev := Classical.by_cases (p := o.steps = []) (served_nil (r := r)) fun z => h.served _ r o hr el.symm fun i m => by
    by_cases w : i = j
    · exact w ▸ op.called z
    · have := (h.inv.views i _ ((stepped_called.1 (ag i m)).resolve_left fun u => w u.1)).2.2.2 o.steps.length (List.length_pos_iff.2 z)
      rwa [show (o.next st).upTo o.steps.length = o from (upTo_next st le_rfl).trans upTo_all] at this
  have fresh (i) (m : Masks (o.next st) i) : r.numbers i = none := by_contra fun z => by
    obtain ⟨w, z⟩ := Option.ne_none_iff_exists'.1 z
    obtain ⟨v', u₁, u₂, u₃⟩ := F.numbers i w z j mem
    have := (List.getElem?_eq_some_iff.1 ((op.last v' u₁ (by rw [u₂, el, op.coin])).pick u₃)).1
    have := m.1; omega
  have order : o.answered ≤ (o.next st).answered := answered_mono (List.prefix_append ..)
  have ready : Ready C Cs Q key (s.book.stepped j c o count st) V' r (o.next st) := by
    refine ⟨b.inv, (q.keyed h.keyed).2 fun z => by simp [((h.keyed z).1 j).2] at ho, hr, el, ag, pc, val.short.trans longest_le, fresh, fun i π lt z => ?_,
      (b.values _ r hr).1, ?_, fun T => ?_, (before_next st).symm ▸ order⟩
    · rw [View.next_picks, List.getElem?_append_left (tl ▸ lt)] at z
      obtain ⟨D', w⟩ := prev.1 i π z
      rw [w, show D' = _ from (b.values _ r hr).2 i _ w, el]; rfl
    · rw [before_next]; refine not_lt.1 fun lt => ?_
      obtain ⟨v', u₁, u₂, u₃, -⟩ := F.asked _ lt
      exact u₃.not_ge (answered_mono (op.last v' (u₂ j (u₁ ▸ mem)) (by rw [u₁, el, op.coin])).steps)
    · rw [before_next]
      exact prev.2 fun i lt => (T i (lt.trans_le order)).trans (by rw [View.next_told, List.getElem?_append_left (lt.trans_le View.answered_le)])
  refine Wp.bind (Wp.map (Wp.mono (wp_asking ok ready J.named) ?_))
  rintro ⟨d, u⟩ D ⟨rfl, r', rfl, A⟩
  have rc (m) : ((s.book.stepped j c o count st).note r').records m = if m = o.list.coin then some r' else s.book.records m :=
    note_records.trans (by rw [A.le.list, el]; rfl)
  have grow {m r₀} (z : s.book.records m = some r₀) : ∃ r₁, ((s.book.stepped j c o count st).note r').records m = some r₁ ∧ r₀.Le r₁ := by
    rw [rc]; split_ifs with w
    · subst w; cases hr.symm.trans z; exact ⟨r', rfl, A.le⟩
    · exact ⟨r₀, z, .rfl⟩
  have here := (rc _).trans (if_pos rfl)
  have masked {κ} (m : κ ∈ maskedKits (o.next st)) : ∃ i π, Masks (o.next st) i ∧ (o.next st).picks[i]? = some π ∧ (r.list.at i).kit = κ := by
    obtain ⟨i, u, w⟩ := mem_masked m
    exact ⟨i, _, u, List.getElem?_eq_getElem u.2, el ▸ w⟩
  have within {i : Fin 16} (z : r'.passed = some i.val) : i.val < r'.asked ∧ i.val < o.list.positions.length := by
    have G := A.inv.records _ r' here
    have lt : i.val < r'.asked := by have := G.passed _ z; omega
    obtain ⟨v', u₁, u₂, u₃, -⟩ := G.asked _ lt
    have el' : v'.list = o.list := u₁.trans (A.le.list.trans el)
    have := (A.inv.views j v' (u₂ j (el' ▸ past.member))).2.1
    exact ⟨lt, el' ▸ (u₃.trans_le this.answered_le).trans_le this.short⟩
  refine Wp.map (wp_sum (allows (by simpa using ag) (fun _ e => ?_) fun _ e => ?_) fun _ _ => ⟨⟨A.inv, b.keyed, b.budget, b.image, b.jobs, b.told, fun κ z => ?_,
    fun x z => ?_, fun l i z => ?_, fun m r₀ z => ?_⟩, h.handed, h.job, who, fun m r₀ v z u w => ?_⟩)
  · cases e; exact A.shows.agree agree pc fun _ => h.inv.has_items ok own val
  · cases e
    refine ⟨disjoint_left.2 fun κ u w => ?_, ?_, fun i z w => ?_⟩
    · obtain ⟨i, π, u₁, u₂, rfl⟩ := masked u
      obtain ⟨m, r₀, i', w₁, w₂, w₃⟩ := b.kits _ w
      obtain ⟨_, w₄⟩ := Option.ne_none_iff_exists'.1 w₃
      obtain ⟨rfl, rfl⟩ := b.inv.one_number ok hr (fun i m => ⟨_, ag i (el ▸ m), el.symm, u₂⟩) w₁ w₄ w₂.symm
      cases hr.symm.trans w₁; exact w₃ (fresh _ u₁)
    · rcases b.budget with ⟨T, u, w⟩ | w
      swap
      · refine (kits_le b.inv ok _ fun κ z => ?_).trans w
        rcases mem_union.1 z with z | z
        · obtain ⟨m, r₀, i', w₁, rfl, w₃⟩ := b.kits _ z
          obtain ⟨_, w₄⟩ := Option.ne_none_iff_exists'.1 w₃
          exact ⟨m, r₀, i', w₁, (b.inv.within w₁ w₄).1, rfl⟩
        · obtain ⟨i, π, u₁, -, rfl⟩ := masked z
          exact ⟨_, r, i, hr, el ▸ u₁.2.trans_le pc.short, rfl⟩
      refine (card_le_card (union_subset (fun κ z => u κ ?_) fun κ z => u κ ?_)).trans (by omega)
      · obtain ⟨m, r₀, i', w₁, rfl, w₃⟩ := b.kits _ z
        obtain ⟨_, w₄⟩ := Option.ne_none_iff_exists'.1 w₃
        exact (made_at b.inv ok w₁ (b.inv.within w₁ w₄).1).2
      · obtain ⟨i, π, u₁, -, rfl⟩ := masked z
        exact (made_at b.inv ok hr (el ▸ u₁.2.trans_le pc.short)).2
    · obtain ⟨m, r₀, i', w₁, w₂, w₃⟩ := b.won _ w
      exact (A.passed i z).2 m r₀ i' w₁ w₂ w₃
  · rcases mem_union.1 (show κ ∈ D.kits ∪ _ from by simpa only [Rec.after, reduceCtorEq, if_false, Prod.map] using z) with z | z
    · obtain ⟨m, r₀, i, u, v, w⟩ := b.kits κ z
      obtain ⟨r₁, y, le⟩ := grow u
      obtain ⟨_, w⟩ := Option.ne_none_iff_exists'.1 w
      exact ⟨m, r₁, i, y, le.list ▸ v, by simp [le.numbers _ _ w]⟩
    · obtain ⟨i, π, -, u, w⟩ := masked z
      exact ⟨_, r', i, here, A.le.list ▸ w, by simp [A.numbers i π u]⟩
  · rcases z with z | ⟨_, e, i, z, rfl⟩
    · obtain ⟨m, r₀, i, u, v, w⟩ := b.won x z
      obtain ⟨r₁, y, le⟩ := grow u
      exact ⟨m, r₁, i, y, le.list ▸ v, w.trans_le le.asked⟩
    · cases e
      have := within (A.passed i z).1
      exact ⟨_, r', i, here, by rw [A.le.list, el]; exact Listing.at_attempt this.2, this.1⟩
  · rcases z with z | ⟨_, e, i, z, w⟩
    · obtain ⟨r₀, u, v, w⟩ := b.passed l i z
      obtain ⟨r₁, y, le⟩ := grow u
      exact ⟨r₁, y, le.list.trans v, le.passed _ w⟩
    · cases e; cases w; exact ⟨r', here, A.le.list.trans el, (A.passed i z).1⟩
  · have z := (rc m).symm.trans z; split_ifs at z with w
    · cases z
      exact ⟨A.right, fun i y z => (A.back i y z).elim (fun z => A.le.list ▸ (b.values _ r hr).2 i y z) fun z => by rw [A.le.list, el]; exact z⟩
    · exact b.values m r₀ z
  · have z := (rc m).symm.trans z; split_ifs at z with x
    · cases z
      have el' : v.list = o.list := u.trans (A.le.list.trans el)
      have bf : v.Before (o.next st) := (b.inv.opened j c _ (li.trans (if_pos ⟨rfl, rfl⟩))).last v (w j (el' ▸ past.member)) (el' ▸ op.coin)
      refine ⟨fun i π z => ⟨_, A.numbers i π (bf.pick z)⟩, fun T => ?_⟩
      by_cases e : v = o.next st
      · exact A.progress (e ▸ T) |>.imp id (e ▸ id)
      have S := h.served _ r v hr (el'.trans el.symm) (old e w)
      have pv := (b.inv.views j v (w j (el' ▸ past.member))).2.1
      refine (S.2 fun i lt => ?_).imp (fun z e => ?_) (·.trans A.le.asked)
      · obtain ⟨_, z⟩ := S.1 i _ (List.getElem?_eq_getElem (lt.trans_le pv.answered_le))
        rw [← T i lt, z, A.le.numbers _ _ z]
      · obtain ⟨_, z⟩ := Option.ne_none_iff_exists'.1 z
        rw [A.le.passed _ z] at e; cases e
    · exact h.served m r₀ v z u (old (by rintro rfl; exact x (by rw [← (h.inv.records m r₀ z).coin, ← u]; rfl)) w)
theorem move (x : Move R) (c : (makes (.inr x)).toNat ≤ n) :
    Wp (rules C Cs k) (fun r D => Link C Cs Q key k r.2 D (n - (makes (.inr x)).toNat)) (s.move g C Cs Q key x) D := by
  have ok := fine.bounded
  have loc := h.inv.toLocal
  have sent {j m v i} (hv : s.book.lists j m = some v) (lt : i < v.answered) : j ∈ D.who (home v i) ∧ Answers (home v i) i := by
    obtain ⟨t, pos, ne, e, a⟩ := home_spec lt
    have op := loc.opened j m v hv
    exact e ▸ ⟨(h.who _ _).2 ⟨(loc.views j v (op.called (View.steps_ne (lt.trans_le op.paced.answered_le)))).2.2.2 t pos, ne⟩, a⟩
  cases x with
  | hash z => cases z <;> first | exact Wp.map (wp_toss (by trivial) fun _ _ => h) | exact Wp.map (wp_sum id fun _ _ => h)
  | hand a x ν => exact h.hand fine a x ν
  | step j m y count => exact h.step fine j m y count
  | call x =>
    simp only [State.move]; split_ifs with a
    · cases x <;> first | exact a.elim | exact h.soft fine (by trivial) id c
    · cases x <;> first | exact h | exact (a trivial).elim
  | draw j c =>
    refine Wp.bind (Wp.step fun r B' V' a => ?_)
    rcases a.draw with ⟨rfl, u, w, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Wp.map (wp_toss (by trivial) fun _ _ => h.calm ok a id h.budget { Calm.rfl (B := s.book) with }), h.calm ok a id h.budget .rfl]
  | take j x w mac =>
    simp only [State.move]; split_ifs with t
    swap; · exact h
    have k' : s.book.key ≠ none := fun z => by obtain ⟨y, u, -⟩ := t.2.2.1; rw [((h.keyed z).1 j).1] at u; cases u
    refine Wp.bind (wp_toss (by trivial) fun r strict => Wp.step fun _ B' V' a => ?_)
    rcases a.take k' t with ⟨-, rfl⟩ | rfl <;> exact h.calm ok a strict h.budget { Calm.rfl (B := s.book) with }
  | list j m msg root pairs =>
    simp only [State.move]; split_ifs with t
    swap; · exact h
    refine Wp.bind (wp_toss (by trivial) fun r _ => Wp.bind (Wp.mono (h.void fine t.1) ?_))
    rintro ⟨B₁, V₁, N₁, I₁⟩ _ ⟨rfl, h₁, T, rfl, -⟩
    refine Wp.step fun _ B' V' a => ?_
    obtain rfl := a.list t.1 t.2
    exact h₁.calm ok a id (by unfold Budget; rw [made_list]; exact h₁.budget) (calm_list h₁.inv.toLocal (lists_of t.2))
  | seeds j m e =>
    simp only [State.move]
    rcases hv : s.book.lists j m with _ | v; · exact h
    have op := loc.opened j m v hv
    have k' : s.book.key ≠ none := fun z => by rw [((h.keyed z).1 j).2] at hv; cases hv
    simp only [Option.elim]; split_ifs with no
    swap; · exact Wp.bind (Wp.pure (by rw [if_neg id]; exact h.soft fine (by trivial) False.elim (Nat.zero_le _)))
    refine Wp.bind (wp_toss (by trivial) fun r strict => ?_)
    split_ifs with a
    swap; · exact h.soft fine (by trivial) (fun z => (a z).elim) (Nat.zero_le _)
    refine Wp.bind (Wp.mono (h.void fine k') ?_)
    rintro ⟨B₁, V₁, N₁, I₁⟩ _ ⟨rfl, h₁, T, rfl, e₁⟩
    refine h₁.soft fine (by trivial) (fun _ v' z => ?_) (Nat.zero_le _)
    cases hv.symm.trans z
    show (T v.list).elim _ _
    rw [e₁]; split_ifs with w
    · obtain ⟨b, z, -⟩ := w
      rw [show s.absent Cs v.list = some b from z]
      rintro rfl; exact (mem_filter.1 (mem_of_min (show _ = (j : WithTop p.Signer) from z))).2 op.listed
    · refine (strict a).elim (fun ⟨u₁, u₂⟩ => (w ?_).elim) fun u => u v hv
      obtain ⟨b, z⟩ := Option.ne_none_iff_exists'.1 u₁
      have m := mem_filter.1 (mem_of_min (show _ = (b : WithTop p.Signer) from z))
      exact ⟨b, z, fun u => m.2 (u b m.1), u₂, m.1⟩
  | respond j m i =>
    refine Wp.bind (Wp.step fun r B' V' a => ?_)
    have h₁ := h.calm ok a id (budget_soft (a.soft trivial) h.budget (Nat.zero_le _)) (calm_soft loc (a.soft trivial))
    by_cases z : r
    · obtain ⟨rfl, v, hv, lt⟩ := a.respond z
      dsimp only; rw [hv, Option.filter_some, if_pos (by simpa using z)]
      exact Wp.map (wp_sum (sent hv lt) fun _ _ => h₁)
    · dsimp only; rw [Option.filter_eq_none_iff.2 (by simp [z])]; exact h₁
  | «show» j m i y =>
    simp only [State.move]
    rcases hv : s.book.lists j m with _ | v; · exact h
    simp only [Option.elim]; split_ifs with a
    swap; · exact h.soft fine (by trivial) False.elim (Nat.zero_le _)
    refine Wp.bind (wp_sum ⟨(sent hv a.2).1, (sent hv a.2).2, fun z w => z fun v' u => ?_⟩ fun r strict => h.soft fine (by trivial) strict (Nat.zero_le _))
    cases hv.symm.trans u
    obtain ⟨r, u, w⟩ := h.passed _ _ w
    exact ⟨r, (loc.opened j m v hv).coin ▸ u, w⟩
end Link
theorem Link.first {n} (hn : n ≤ k ∨ 16 * Q ≤ k) : Link C Cs Q key k ({} : State R) {} n :=
  ⟨⟨.first, fun _ => ⟨fun _ => ⟨rfl, fun _ => rfl⟩, rfl⟩, hn.imp_left fun e => ⟨∅, by simp, by simpa⟩, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩,
    rfl, by simp, by simp, by simp [Served]⟩
theorem just (fine : Fine R C Cs C') (A : Player R (Bytes × Sig)) {n} (calls : Law.Calls makes A n) (hn : n ≤ k ∨ 16 * Q ≤ k) :
    Just C Cs k (toSum (Toss.lean C Cs) {} (outer g C Cs Q A)) {} := by
  have w : Wp (rules C Cs k) (fun _ _ => True) (outer g C Cs Q A) {} := by
    unfold outer
    refine Wp.bind (Wp.sample fun key _ => ?_)
    refine Wp.bind (Wp.mono (Wp.serve makes _ (fun s D n => Link C Cs Q key k s D n) (fun x s D _ h c => ?_) calls (.first hn)) fun _ _ _ => Wp.any _)
    rcases x with x | x
    exacts [h, h.move fine x c]
  refine Wp.fair (L := ⟨fun B => Rec.Allows C Cs B k, Strict, Rec.after⟩) (Φ := fun _ _ => True) (Wp.map (Wp.behind _ (fun x M D a => ?_) w _))
  rcases x with x | x
  · refine Wp.mono (Only.wp (P := fun y => ∃ z, y = .other z ∧ Toss.Mine z) (Only.via (lean_cells a M) fun z c => ?_) ?_) fun _ _ e => e
    · exact ⟨⟨z, rfl, c⟩, fun _ => trivial⟩
    · rintro _ ⟨z, rfl, c⟩; exact ⟨c, fun _ => rfl⟩
  · exact Wp.map ⟨a, fun _ r => ⟨r, rfl⟩⟩

end LargeFew.Wire.Sum
