import MoulinUnaided.Proof.Whole.Channels.LateNetWent
import MoulinUnaided.Whole.Digest.Seeded
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {S : Says G It} {nb : ℕ}
section
variable {σ : Type} {B : Stack G It Pad Share Long σ R} {b : Book G It} {v v' : View G It}

variable (A B S b v v') in
inductive Tells : Turn G It B.Other → Done (chained G It Pad Share Long) × Book G It → Prop
  | told (r j x y e m) : b.1.through v r j = some y → B.wave x = none → later y.2.1.task j (v'.items r j).length = some e →
      Tells (.net r j x) (Prod.map id (·, b.2) (b.1.echo A B j (.inr e) (holds S b y (v'.items r j)) m r (v'.items r j)))
  | took (r j l g last x y) (b₂ : Book G It) : b.1.through v r j = some y → v.items r j ≠ [] →
      b₂ = ({ b.1 with held := offered y (v.items r j) l g :: b.1.held, last := Function.update b.1.last y.1 last },
        Function.update b.2 y.1 x) →
      Tells (.relay r j l g last x) (Prod.map id (·, b₂.2) (b₂.1.echo A B j (.inr .stored) (holds S b₂ y (l.map (·.1) ++ v.items r j)) [] r
        (l.map (·.1) ++ v.items r j)))
theorem note_cases (o N x) : note A B S b v v' o N x = Prod.map id (·, b.2) (b.1.note A B v v' o N x.bare) ∨
    Tells A S B b v v' x (note A B S b v v' o N x) := by
  cases x with
  | net r j x =>
    simp only [note, Book.note, Turn.bare]
    rcases o with _ | o; · exact .inl rfl
    rcases h : b.1.through v r j with _ | y; · exact .inl rfl
    simp only [Option.bind_some]
    by_cases h1 : (B.wave x).isSome
    · simp only [h1, if_true]; exact .inl trivial
    simp only [h1]
    rcases h3 : later y.2.1.task j (v'.items r j).length with _ | e
    · exact .inl rfl
    · exact .inr (.told r j x y e _ h (Option.not_isSome_iff_eq_none.1 h1) h3)
  | relay r j l g last x =>
    simp only [note, Book.note, Turn.bare]
    rcases h : b.1.through v r j with _ | y; · exact .inl rfl
    simp only [Option.elim_some]
    split_ifs with h1
    exacts [.inr (.took r j l g last x y _ h h1.2 rfl), .inl rfl]
  | _ => exact .inl rfl
theorem holds_rid (y L) : (holds S b y L).rid = y.2.2.2.rid := by unfold holds; split <;> rfl
variable (A B) in
def Echoes (b : DigestLayer.Book G It) (v : View G It) (x : DigestLayer.Turn G It B.Other) (y : Deed G It B.Other) (n : Noted G It Pad Share Long) : Prop :=
  ∃ r j z e a m L held last st, b.through v r j = some z ∧ a.rid = z.2.2.2.rid ∧ b.held ⊆ held ∧
    n = Book.echo A B { b with held, last } j (.inr e) a m r L ∧ (∀ {γ : Type} (l : List γ), moved B.wave y l = none) ∧
    b.aim A B v x = some ⟨z.1, j, z.2.1.task, st⟩ ∧ Plain st ∧ ∀ i t name, x ≠ .start i t name
theorem Tells.echoes {x n off y} (h : Tells A S B b v v' x n) (hd : b.1.deed A B nb v off x.bare = some y) :
    Echoes A B b.1 v x.bare y (n.1, n.2.1) := by
  cases h with
  | told r j x z e m h1 h2 =>
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hd
    obtain ⟨st, ha, hs⟩ : ∃ st, b.1.aim A B v (.net r j x) = some ⟨z.1, j, z.2.1.task, st⟩ ∧ Plain st :=
      ⟨_, by simp only [Book.aim, h1, Option.map_some]; rfl, by cases Option.filter _ _ <;> trivial⟩
    exact ⟨r, j, z, e, _, m, _, b.1.held, b.1.last, st, h1, holds_rid .., .refl _, rfl, fun l => by simp [moved, h2], ha, hs, nofun⟩
  | took r j l g last x z _ h1 _ e =>
    subst e
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hd
    have ha := (Option.filter_eq_some_iff.1 ha).1
    obtain ⟨z', h2, rfl⟩ := Option.map_eq_some_iff.1 ha
    cases h1.symm.trans (Option.filter_eq_some_iff.1 h2).1
    exact ⟨r, j, z, _, _, _, _, _, _, _, h1, holds_rid .., List.subset_cons_self _ _, rfl, fun _ => rfl, ha, trivial, nofun⟩
theorem note_le (o N x) : b.1.Le (note A B S b v v' o N x).2.1 := by
  rcases note_cases (A := A) (S := S) (b := b) (v := v) (v' := v') o N x with e | h
  · rw [e]; exact (noting ..).le
  generalize note A B S b v v' o N x = n at h
  cases h with
  | told => exact echo_le (A := A) ..
  | took _ _ _ _ _ _ _ _ _ _ e =>
    subst e; refine Book.Le.trans ?_ (echo_le (A := A) ..); exact { Book.Le.refl b.1 with held := List.subset_cons_self _ _ }
def Late {T : Kinds} : Step G T → Prop | .test (.inr _) .. | .other => True | _ => False
theorem aim_cases (x) : aim A B S b v x = b.1.aim A B v x.bare ∨ ∃ r j y st st', b.1.through v r j = some y ∧
    b.1.aim A B v x.bare = some ⟨y.1, j, y.2.1.task, st⟩ ∧ aim A B S b v x = some ⟨y.1, j, y.2.1.task, st'⟩ ∧ Late st ∧ Late st' ∧
    ∀ n d m, st' = .test n d m → d.1 = y.2.2.2.rid := by
  cases x with
  | net r j x =>
    simp only [aim, Book.aim, Turn.bare]
    rcases h : b.1.through v r j with _ | y; · exact .inl rfl
    refine .inr ⟨r, j, y, _, _, h, rfl, rfl, ?_⟩
    cases Option.filter _ _
    · exact ⟨trivial, trivial, nofun⟩
    · exact ⟨trivial, trivial, fun _ _ _ e => by cases e; exact holds_rid ..⟩
  | relay r j l g last x =>
    simp only [aim, Book.aim, Turn.bare]
    rcases h : Option.filter _ (b.1.through v r j) with _ | y; · exact .inl rfl
    exact .inr ⟨r, j, y, _, _, (Option.filter_eq_some_iff.1 h).1, rfl, rfl, trivial, trivial, fun _ _ _ e => by cases e; rfl⟩
  | _ => exact .inl rfl
end
theorem went_late {T : Kinds} {σ : Type} {N : Net G T I R} {W : Sight N σ} {g : Ghost W} {z z' c j t st st' done} (h1 : Late st) (h2 : Late st')
    (h : g.Went z (some ⟨c, j, t, st⟩) done z') : g.Went z (some ⟨c, j, t, st'⟩) done z' := by
  have a1 : st ≠ .start := by rintro rfl; exact h1
  have a2 (r l) : st ≠ .first r l := by rintro rfl; exact h1
  have a3 (n d y) : st ≠ .test (.inl n) d y := by rintro rfl; exact h1
  refine ⟨h.toGrows, fun e => ?_, fun c => (h.born c).imp_right (by rintro ⟨e, _, ⟨⟩, e'⟩; exact ⟨e, _, rfl, e'⟩), ?_,
    fun c => (h.rid c).imp_right (by rintro ⟨_, ⟨⟩, _, ⟨_, _, e⟩, _⟩; exact (a2 _ _ e).elim),
    fun c => ⟨(h.met c).1, fun e => ((h.met c).2 e).imp_right (by rintro ⟨_, ⟨⟩, _, _, _, e⟩; exact (a3 _ _ _ e).elim)⟩,
    fun n d y e => ?_, fun no e => ?_,
    fun r => ⟨(h.passed r).1, fun e => ((h.passed r).2 e).imp_right (by rintro ⟨e, _, ⟨⟩, e'⟩; exact ⟨e, _, rfl, e'⟩)⟩,
    fun n d e => ?_, h.stored⟩
  · obtain ⟨_, ⟨⟩, e, -⟩ := h.started e; exact (a1 e).elim
  · rintro _ ⟨⟩ r l rfl; exact h2.elim
  · obtain ⟨_, ⟨⟩, -, r, e1, e2, e3, e4, e5⟩ := h.echo n d y e
    exact ⟨_, rfl, by rintro rfl; exact h2, r, e1, e2, e3, fun e => let ⟨_, _, e⟩ := e4 e; (a2 _ _ e).elim, e5⟩
  · obtain ⟨_, ⟨⟩, ⟨_, _, e⟩, -⟩ := h.gated no e; exact (a3 _ _ _ e).elim
  · obtain ⟨_, ⟨⟩, -, e⟩ := h.wave n d e
    exact ⟨_, rfl, by revert h2; cases st' <;> simp [Late], e⟩
variable {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {Good : Λ.σ → Prop} {view : Λ.σ → View G It}
  {Has : Λ.σ → Party G → Digest G → Prop} {b b' : Book G It} {v v' : View G It} {s s' : Λ.σ} {T T' : Tab Λ.V}
variable (A S nb B Good view Has) in
def ghost : Ghost ((sight (I := I) A S B).tabled (τ := Tab Λ.V)) where
  Good z := Fine A nb B Good Has z.2.1.1.1 z.2.1.2
  lost z := z.1.1.1.Lost A B
  Aims z x a := a = aim A B S z.2.1.1 (view z.2.1.2) x
  born z c := z.2.1.1.1.runs[c]?.map fun y => (y.seat, y.task)
  rid z := z.2.1.1.1.rid
  root z := z.2.1.1.1.root
  met z c := c ∈ z.2.1.1.1.met
  passed z ρ := ∃ g ∈ z.2.1.1.1.gates, g.rid = ρ
  stored z := z.2.1.1.1.stored A B z.2.1.2
theorem went_lift {x done} (h : (DigestLayer.ghost (I := I) A nb B Good view Has).Went ((), (b.1, s), T) (b.1.aim A B (view s) x.bare) done
    ((), (b'.1, s'), T')) : (ghost (I := I) A S nb B Good view Has).Went ((), (b, s), T) (aim A B S b (view s) x) done ((), (b', s'), T') := by
  have lift {a} (h : (DigestLayer.ghost (I := I) A nb B Good view Has).Went ((), (b.1, s), T) a done ((), (b'.1, s'), T')) :
      (ghost (I := I) A S nb B Good view Has).Went ((), (b, s), T) a done ((), (b', s'), T') :=
    ⟨⟨h.good, h.root, h.logged, h.sealed⟩, h.started, h.born, h.first, h.rid, h.met, h.echo, h.gated, h.passed, h.wave, h.stored⟩
  rcases aim_cases (A := A) (S := S) (b := b) (v := view s) x with e | ⟨r, j, y, st, st', -, e, e', h1, h2, -⟩
  · rw [e]; exact lift h
  · rw [e'] ; rw [e] at h; exact went_late h1 h2 (lift h)
theorem aimed (hG : G.Ok) (hs : b.1.Sound A nb B) (hl : ¬ b.1.Lost A B) {x a} (ha : aim A B S b (view s) x = some a) :
    (ghost (I := I) A S nb B Good view Has).Aimed ((), (b, s), T) a := by
  rcases aim_cases (A := A) (S := S) (b := b) (v := view s) x with e | ⟨r, j, y, st, st', h, -, e', -, -, hd⟩
  · have := DigestLayer.aimed (I := I) (Good := Good) (Has := Has) (T := T) hG hs hl (e ▸ ha)
    exact ⟨this.born, this.test⟩
  cases e'.symm.trans ha
  obtain ⟨-, h1, h2, h3, h4, -⟩ := of_through h
  refine ⟨fun _ => by rw [← h3]; exact congrArg (Option.map _) h2, fun n d m e ρ hρ => ⟨?_, fun _ => h4⟩⟩
  cases h1.symm.trans hρ
  exact hd n d m e ▸ root_eq hG hs hl h2 (hd n d m e ▸ h1)
theorem note_pad {x off y o N} (hd : b.1.deed A B nb v off x.bare = some y) :
    (∀ w ∈ trip B y v' o, note A B S b v v' o N x = Prod.map id (·, b.2) (b.1.pad A B (some w))) ∧
      (trip B y v' o = none → ∀ n d, (note A B S b v v' o N x).1 ≠ .wave n d) := by
  have old := DigestLayer.note_pad (v' := v') (o := o) (N := N) hd
  rcases note_cases (A := A) (S := S) (b := b) (v := v) (v' := v') o N x with e | h
  · rw [e]; exact ⟨fun w hw => by rw [(old.1 w hw).1], old.2⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, e, hm, -⟩ := h.echoes hd
  exact ⟨fun w hw => by { rw [trip, hm] at hw; cases hw }, fun _ _ _ e' => by cases (congrArg Prod.fst e).symm.trans e'⟩
variable (hG : G.Ok) (hS : Splits A B) (hB : B.Lawful Λ Good view Has) (hz : Fine A nb B Good Has b.1 s) {x off y N}
  {o : Option B.Out × Λ.σ × Tab Λ.V} (hd : b.1.deed A B nb (view s) off (Turn.bare x) = some y) (ho : o ∈ (run Λ (B.act y) (s, T)).support)
include hB hz hd ho
theorem fine_step : Fine A nb B Good Has (note A B S b (view s) (view o.2.1) o.1 N x).2.1 o.2.1 := by
  have le := note_le (A := A) (S := S) (b := b) (v := view s) (v' := view o.2.1) o.1 N x
  rcases note_cases (A := A) (S := S) (b := b) (v := view s) (v' := view o.2.1) o.1 N x with e | h
  · rw [e]; exact hz.step hB hd ho
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, e, hm, -⟩ := h.echoes hd
  rw [show (note A B S b (view s) (view o.2.1) o.1 N x).2.1 = _ from congrArg Prod.snd e] at le ⊢
  have hk := hB.keeps y (s, T) hz.good o ho
  have hp := hB.pads y (s, T) hz.good o ho
  rw [hm] at hp
  exact ⟨hk.1, hz.sound.same le rfl rfl rfl, fun t ht e => (List.mem_cons.1 ht).elim (fun h => by subst h; cases e)
    fun h => (hk.2.2 _ _ (hz.has t h e)).1, fun g L h => hz.pads g L (by rwa [show B.pads o.2.1 = B.pads s from hp] at h)⟩
include hG hS in
theorem went (hl : ¬ (note A B S b (view s) (view o.2.1) o.1 N x).2.1.Lost A B) : let m := note A B S b (view s) (view o.2.1) o.1 N x
    (ghost (I := I) A S nb B Good view Has).Went ((), (b, s), T) (aim A B S b (view s) x) m.1 ((), (m.2, o.2.1), o.2.2) := by
  intro m
  refine went_lift ?_
  have le : b.1.Le m.2.1 := note_le ..
  have hz' : Fine A nb B Good Has m.2.1 o.2.1 := fine_step hB hz hd ho
  rcases note_cases (A := A) (S := S) (b := b) (v := view s) (v' := view o.2.1) o.1 N x with e | h
  · rw [e] at hl; rw [show m = _ from e]; exact DigestLayer.went hG hS hB hz hd ho hl
  have gr := grows (I := I) (view := view) (T := T) (T' := o.2.2) hG hz hz' le hl fun i d h => ((hB.keeps y (s, T) hz.good o ho).2.2 i d h).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, -, e, hm, ha, hs, -⟩ := h.echoes hd
  have hp := hB.pads y (s, T) hz.good o ho
  rw [hm] at hp
  rw [show m.2.1 = _ from congrArg Prod.snd e] at gr hz' ⊢
  rw [show (note A B S b (view s) (view o.2.1) o.1 N x).2.1 = _ from congrArg Prod.snd e] at hl
  rw [show m.1 = _ from (congrArg Prod.fst e :)]
  refine went_told hG h1 ha hs h2 rfl rfl rfl rfl ⟨gr, fun n d => .inl ?_, hz', hl⟩
  unfold Book.stored
  rw [show B.pads o.2.1 = B.pads s from hp]; rfl
end MoulinUnaided.Whole.DigestLayer.Seeded
