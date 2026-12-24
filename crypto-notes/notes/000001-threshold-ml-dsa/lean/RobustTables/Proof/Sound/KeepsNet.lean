import RobustTables.Proof.Sound.Keeps
import RobustTables.Proof.Sound.Orders

/-! # Progress: each order keeps the facts on the network -/
noncomputable section
namespace RobustTables.Sound
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
namespace Keep
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {α : Type}
  {N N' : X.Net Z.σ} {s t : X.State}

variable (C key g) in
/-- The facts that an order starts from. -/
structure Firmly (N : X.Net Z.σ) (s : X.State) : Prop where
  sane : Sane C key s
  keyed : s.2.1.desk.book.key ≠ none
  named : s.1.names none ≠ none
  net : Netted g Z (N, s)
/-- The items that are made and the calls of the cheaters stay. -/
def Grows (N N' : X.Net Z.σ) : Prop := N.fixed ⊆ N'.fixed ∧ ∀ z, N.asked z ≠ none → N'.asked z ≠ none
theorem Grows.refl (N : X.Net Z.σ) : Grows N N := ⟨subset_rfl, fun _ h => h⟩
theorem Grows.trans {N'' : X.Net Z.σ} (h : Grows N N') (h' : Grows N' N'') : Grows N N'' := ⟨h.1.trans h'.1, fun z e => h'.2 z (h.2 z e)⟩

theorem plays_sane (k : Keeps) (fine : X.Fine C C' ε) {A : X.Player α} {a} (h : Plays C C' Q key g A s a t) (i : Sane C key s) : Sane C key t ∧ Later s t :=
  Path.keeps later_refl (fun _ _ _ => later_trans) (k p X C C' Q ε key g fine).2 h i
theorem Firmly.plays (k : Keeps) (fine : X.Fine C C' ε) {A : X.Player α} {a} (i : Firmly C key g N s) (h : Plays C C' Q key g A s a t) : Firmly C key g N t := by
  obtain ⟨i', l⟩ := plays_sane k fine h i.sane
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 i.keyed
  exact ⟨i', by simp [l.key w hw], ne_none_of l.names i.named,
    fun y hy => ⟨ne_none_of l.names (i.net.fixed y hy).1, ne_none_of l.names (i.net.fixed y hy).2⟩, i.net.holds⟩
theorem Firmly.tell (k : Keeps) (fine : X.Fine C C' ε) {w r} (i : Firmly C key g N s) (h : Plays C C' Q key g (Firm.tell Z w N) s r t) :
    Firmly C key g r.2 t ∧ Grows N r.2 := by
  have i' := i.plays k fine h
  have q := tell_quiet h
  have e : r.2.fixed = N.fixed := q.fixed
  exact ⟨⟨i'.sane, i'.keyed, i'.named, fun y hy => i'.net.fixed y (e ▸ hy), q.holds i.net.holds⟩, e ▸ subset_rfl, q.asked⟩
theorem Firmly.aloud (k : Keeps) (fine : X.Fine C C' ε) {x r} (i : Firmly C key g N s) (h : Plays C C' Q key g (Firm.aloud Z x N) s r t) :
    Firmly C key g r.2 t ∧ Grows N r.2 ∧ ∃ a u, Plays C C' Q key g (signers x) s a u ∧ u.2.1.desk.book.made ⊆ t.2.1.desk.book.made := by
  simp only [Firm.aloud, path_bind, path_pure] at h
  obtain ⟨a, u, h₁, b, w, h₂, rfl, rfl⟩ := h
  have i₁ := i.plays k fine h₁
  have := i₁.tell k fine h₂
  exact ⟨this.1, this.2, a, u, h₁, (plays_sane k fine h₂ i₁.sane).2.made⟩
/-- A call that makes an item. -/
theorem made_by {x : Call p} {y : Item} (hx : (∃ a c, x = .nonce a c ∧ y = .attempt a) ∨ (∃ a c, x = .kit a c ∧ y = .kit a) ∨ ∃ a, x = .coin a ∧ y = .coin a)
    (keyed : s.2.1.desk.book.key ≠ none) {a} (h : Plays C C' Q key g (signers x) s a t) : y ∈ t.2.1.desk.book.made := by
  obtain ⟨F, W, V⟩ := s
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 keyed
  have h' := ((plays_late (x := .call x fun _ => {}) (by rcases hx with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl, -⟩ <;> simp)
    (by rcases hx with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl, -⟩ <;> simp)).1 h).2
  obtain ⟨r, B, U, h₁, h₂⟩ := (mem_step_call (by rcases hx with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl, -⟩ <;> exact ⟨trivial, trivial⟩)).1 h'
  have e : Book.step C C' Q x W.desk.book = W.desk.book.act C C' Q w x := by unfold Book.step; rw [show W.desk.book.key = some w from hw]
  rw [e] at h₁
  rcases hx with ⟨b, c, rfl, rfl⟩ | ⟨b, c, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
  all_goals
    have e₂ : t.2.1.desk.book = B := by
      simp only [Core.note, Desk.note] at h₂
      exact congrArg (·.2.1.desk.book) h₂
    rw [e₂]
    simp only [Book.act] at h₁
    split at h₁
    · rename_i c; obtain ⟨e, -⟩ := h₁; cases e; exact c
    · obtain ⟨_, -, e⟩ := path_map.1 h₁; cases e; exact Set.mem_insert _ _
theorem Firmly.making (k : Keeps) (fine : X.Fine C C' ε) {y : Item} (i : Firmly C key g N s) (h : Plays C C' Q key g (Firm.making Z y N) s N' t) :
    Firmly C key g N' t ∧ Grows N N' ∧ y ∈ t.2.1.desk.book.made := by
  cases y with
  | attempt a =>
    simp only [Firm.making, path_bind, path_map] at h
    obtain ⟨⟨c, M⟩, u, h₁, r, h₂, rfl⟩ := h
    have i₁ := i.tell k fine h₁
    obtain ⟨i₂, l, b, w, h₃, m⟩ := i₁.1.aloud k fine h₂
    exact ⟨i₂, i₁.2.trans l, m (made_by (.inl ⟨_, _, rfl, rfl⟩) i₁.1.keyed h₃)⟩
  | kit a =>
    simp only [Firm.making, path_bind, path_map] at h
    obtain ⟨⟨c, M⟩, u, h₁, r, h₂, rfl⟩ := h
    have i₁ := i.tell k fine h₁
    obtain ⟨i₂, l, b, w, h₃, m⟩ := i₁.1.aloud k fine h₂
    exact ⟨i₂, i₁.2.trans l, m (made_by (.inr (.inl ⟨_, _, rfl, rfl⟩)) i₁.1.keyed h₃)⟩
  | coin a =>
    simp only [Firm.making, path_map] at h
    obtain ⟨r, h₂, rfl⟩ := h
    obtain ⟨i₂, l, b, w, h₃, m⟩ := i.aloud k fine h₂
    exact ⟨i₂, l, m (made_by (.inr (.inr ⟨_, rfl, rfl⟩)) i.keyed h₃)⟩
theorem Firmly.naming (k : Keeps) (fine : X.Fine C C' ε) {y : Option Item} {r} (i : Firmly C key g N s) (made : ∀ z ∈ y, z ∈ s.2.1.desk.book.made)
    (h : Plays C C' Q key g (Firm.naming Z y N) s r t) : Firmly C key g r.2 t ∧ Grows N r.2 := by
  simp only [Firm.naming, path_bind, path_pure] at h
  obtain ⟨⟨m, M⟩, u, h₁, _, w, h₂, rfl, rfl⟩ := h
  obtain ⟨i₁, l⟩ := i.tell k fine h₁
  have i₂ := i₁.plays k fine h₂
  have made' : ∀ z ∈ y, z ∈ u.2.1.desk.book.made := fun z hz => (plays_sane k fine h₁ i.sane).2.made (made z hz)
  have e := mem_fixed_pure.1 (plays_play.1 h₂)
  have named : t.1.names y ≠ none := by
    rw [show t = _ from congrArg Prod.snd e]
    simp only [Front.note]
    split
    · simp
    · rename_i c; exact fun e => c ⟨e, made'⟩
  refine ⟨⟨i₂.sane, i₂.keyed, i₂.named, fun z hz => ?_, i₂.net.holds⟩, l.1.trans Set.subset_union_left, l.2⟩
  rcases hz with hz | hz
  exacts [i₂.net.fixed z hz, ⟨i₂.named, (show y = some z from hz) ▸ named⟩]
theorem Firmly.make (k : Keeps) (fine : X.Fine C C' ε) (l : List Item) {a r : (Name → X.R.Slot) × X.Net Z.σ} (i : Firmly C key g a.2 s)
    (h : Plays C C' Q key g (l.foldlM (fun (s : (Name → X.R.Slot) × X.Net Z.σ) y => do
      let (t, N) ← Firm.naming Z (some y) (← Firm.making Z y s.2); pure (fun a => if y = .attempt a then t else s.1 a, N)) a) s r t) :
    Firmly C key g r.2 t ∧ Grows a.2 r.2 := by
  induction l generalizing a s with
  | nil => obtain ⟨rfl, rfl⟩ := h; exact ⟨i, .refl _⟩
  | cons y l ih =>
    simp only [List.foldlM_cons, path_bind, path_pure] at h
    obtain ⟨_, _, ⟨M, u, h₁, ⟨b, M'⟩, w, h₂, rfl, rfl⟩, h₃⟩ := h
    obtain ⟨i₁, l₁, m⟩ := i.making k fine h₁
    obtain ⟨i₂, l₂⟩ := i₁.naming k fine (fun z hz => by cases hz; exact m) h₂
    obtain ⟨i₃, l₃⟩ := ih i₂ h₃
    exact ⟨i₃, (l₁.trans l₂).trans l₃⟩
theorem Firmly.network (k : Keeps) (fine : X.Fine C C' ε) {x : Bytes ⊕ X.Order} {r} (i : Firmly C key g N s)
    (h : Plays C C' Q key g (Firm.network C Z x N) s r t) : Firmly C key g r.2 t ∧ Grows N r.2 := by
  have plain {β : Type} {A : X.Player β} {f : β → Two (fun _ => Out) Order.Reply x × X.Net Z.σ} (e : ∀ b, (f b).2 = N)
      (h : Plays C C' Q key g (f <$> A) s r t) : Firmly C key g r.2 t ∧ Grows N r.2 := by
    obtain ⟨b, h', rfl⟩ := path_map.1 h
    rw [e]; exact ⟨i.plays k fine h', .refl _⟩
  rcases x with z | x
  · exact plain (fun _ => rfl) h
  cases x with
  | plus κ l n => exact plain (fun _ => rfl) h
  | early z => exact plain (fun _ => rfl) h
  | late z => exact plain (fun _ => rfl) h
  | hash z => exact plain (fun _ => rfl) h
  | pair j l d ψ ψ' =>
    simp only [Firm.network, path_bind, path_pure] at h
    obtain ⟨a, u, h₁, b, w, h₂, rfl, rfl⟩ := h
    exact (i.plays k fine h₁).tell k fine h₂
  | pads l e => exact plain (fun _ => rfl) h
  | key =>
    simp only [Firm.network, path_bind, path_pure] at h
    obtain ⟨⟨a, M⟩, u, h₁, b, w, h₂, rfl, rfl⟩ := h
    obtain ⟨i₁, l₁, -⟩ := i.aloud k fine h₁
    obtain ⟨i₂, l₂⟩ := i₁.naming k fine (fun _ h => by cases h) h₂
    exact ⟨i₂, l₁.trans l₂⟩
  | make b => exact Firmly.make k fine _ (a := (fun _ => default, N)) i h
  | settle b K =>
    simp only [Firm.network, path_bind] at h
    obtain ⟨⟨a, M⟩, u, h₁, h₂⟩ := h
    obtain ⟨i₁, l₁⟩ := i.tell k fine h₁
    have i₂ := i₁.plays k fine h₂
    rcases path_ite.1 h₂ with ⟨-, h₃⟩ | ⟨-, rfl, -⟩
    · obtain ⟨_, _, -, rfl, -⟩ := path_bind.1 h₃; exact ⟨i₂, l₁⟩
    · exact ⟨i₂, l₁⟩
  | round S x =>
    simp only [Firm.network, path_bind, path_pure] at h
    obtain ⟨a, u, h₁, ⟨c, M⟩, w, h₂, rfl, rfl⟩ := h
    obtain ⟨i₂, l₂⟩ := (i.plays k fine h₁).tell k fine h₂
    cases x <;> first | exact ⟨i₂, l₂⟩ | exact ⟨⟨i₂.sane, i₂.keyed, i₂.named, i₂.net.fixed, i₂.net.holds⟩, l₂⟩
  | notice S x =>
    simp only [Firm.network, path_bind] at h
    obtain ⟨a, u, h₁, h₂⟩ := h
    exact (i.plays k fine h₁).tell k fine h₂
  | account S c =>
    simp only [Firm.network, path_bind, path_map] at h
    obtain ⟨_, _, h₀, ⟨a, M⟩, u, h₁, b, h₂, rfl⟩ := h
    obtain ⟨i₁, l₁⟩ := (i.plays k fine h₀).tell k fine h₁
    exact ⟨i₁.plays k fine h₂, l₁⟩
end Keep

theorem keepsNet_of (k : Keeps) : KeepsNet := fun p X C C' Q ε key g Z fine x u r u' h sane keyed named net => by
  cases x with
  | inl z =>
    have := Keep.Firmly.network k fine (N := u.1) ⟨sane, keyed, named, net⟩ h
    exact ⟨this.1.net, this.2⟩
  | inr x => rw [h.2]; exact ⟨net, subset_rfl, fun _ h => h⟩
theorem keepsNet : KeepsNet := keepsNet_of keeps

end RobustTables.Sound
