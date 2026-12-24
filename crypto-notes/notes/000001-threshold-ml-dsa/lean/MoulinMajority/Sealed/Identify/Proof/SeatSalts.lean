import MoulinMajority.Sealed.Identify.Proof.SeatBase
/-! # The numbers of the salts along the coordinator's code -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
open Split (Trace)
abbrev Walks (p : Coordinator D α) (m : Held G) (L : Trace G) (Q : α → Held G → Trace G → Prop) : Prop := Split.Gives (fun _ _ => True) p m L Q
/-- The code draws no salt, and its result meets P. -/
def Quiet (p : Coordinator D α) (P : α → Prop) : Prop := ∀ m L, Walks p m L fun a m' L' => P a ∧ m'.salts = m.salts ∧ L' = L
def Still (p : Coordinator D α) : Prop := ∀ m L, Walks p m L fun _ m' L' => m'.salts = m.salts ∧ L' = L
section
variable {p : Coordinator D α} {P : α → Prop} {L : Trace G}
theorem Quiet.of (u : Split.Keeps (fun _ _ => True) p P) : Quiet p P := fun m L => (u m L).mono fun _ _ _ v => ⟨v.1, v.2.1, v.2.2.2⟩
theorem Quiet.still (u : Quiet p P) : Still p := fun m L => (u m L).mono fun _ _ _ v => v.2
theorem Still.quiet (u : Still p) : Quiet p fun _ => True := fun m L => (u m L).mono fun _ _ _ v => ⟨trivial, v⟩
theorem Still.of (u : Split.Keeps (fun _ _ => True) p P) : Still p := (Quiet.of u).still
theorem Quiet.pure {a : α} (u : P a) : Quiet (Pure.pure a : Coordinator D α) P := fun _ _ => ⟨u, rfl, rfl⟩
theorem Quiet.then {f : α → Coordinator D β} {Q : β → Held G → Trace G → Prop} (u : Quiet p P) (v : ∀ a m', P a → m'.salts = m.salts → Walks (f a) m' L Q) :
    Walks (p >>= f) m L Q := Split.Gives.bind ((u m L).mono fun a m' _ ⟨x, y, e⟩ => e ▸ v a m' x y)
theorem Quiet.bind {f : α → Coordinator D β} {R : β → Prop} (u : Quiet p P) (v : ∀ a, P a → Quiet (f a) R) : Quiet (p >>= f) R :=
  fun _ L => u.then fun a m' x y => (v a x m' L).mono fun _ _ _ e => ⟨e.1, e.2.1.trans y, e.2.2⟩
theorem Quiet.map {f : α → β} {R : β → Prop} (u : Quiet p fun a => R (f a)) : Quiet (f <$> p) R := fun m L => Split.Gives.map (u m L)
theorem Quiet.mono {P' : α → Prop} (u : Quiet p P) (v : ∀ a, P a → P' a) : Quiet p P' := fun m L => (u m L).mono fun a _ _ x => ⟨v a x.1, x.2⟩
theorem Quiet.ite {e : Prop} [Decidable e] {q : Coordinator D α} (u : e → Quiet p P) (v : ¬ e → Quiet q P) : Quiet (if e then p else q) P := by
  split_ifs with k; exacts [u k, v k]
theorem walk_unbind {p : Split.Code D α} {f : α → Split.Code D β} {Q : β → Trace G → Prop} (u : Split.Walk (fun _ _ => True) (p.bind f) L Q) :
    Split.Walk (fun _ _ => True) p L fun a L' => Split.Walk (fun _ _ => True) (f a) L' Q := by
  induction p generalizing L with
  | ret a => exact u
  | draw p k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => rcases x with x | x; exacts [fun r e => ih r (u r e), fun a => ih a (u a)]
theorem Walks.unmap {q : Coordinator D β} {f : α → β} (e : q = f <$> p) {Q : β → Held G → Trace G → Prop} (u : Walks q m L Q) : Walks p m L fun a => Q (f a) :=
  walk_unbind (e ▸ u :)
theorem Still.unmap {q : Coordinator D β} {f : α → β} (e : q = f <$> p) (u : Still q) : Still p := fun m L => Walks.unmap e (u m L)
end
theorem still_hear {v : Seen G V} (u : v.salt = none) : Still (askCorrupt (D := D) v) := .of (Split.Keeps.hear u)
theorem still_gather {s v opens x} (u : v.salt = none) : Still (gather (D := D) s v opens x) := .of (Split.keeps_gather s u opens x)
theorem still_give {s opens x} : Still (give (D := D) s opens c x) := .of (Split.keeps_give s opens x)
theorem still_point (x : Point G) : Still (point x : Coordinator D _) := .of (Split.Keeps.point x)
theorem still_disclose : Still (h.disclose (D := D) t c) := fun m L => (Split.disclose_rule m L).mono fun _ _ _ u => ⟨u.2.1, u.1⟩
theorem still_late {i phase} {p : PostCommit G β} {x opens due} : Still (late (D := D) dec t i c phase p h x opens due) := .of (Split.keeps_late i phase p h x opens due)
theorem still_lateKept {i phase} {p : PostCommit G β} {x opens due} : Still (lateKept (D := D) dec t i c phase p h x opens due) := .unmap (late_eq _ _ _ _ _) still_late
theorem still_phasesKept {pub i part n p signed} : Still (phasesKept (D := D) dec t pub i c h part n p signed) :=
  .unmap (phases_eq _ _ _) (.of (Split.keeps_phases pub i n p signed))
theorem still_restKept {pub i key n κ x} : Still (restKept (D := D) t h dec pub i key c n κ x) := by
  refine Quiet.still (P := fun _ => True) (still_late.quiet.bind fun y _ => ?_)
  rcases y with y | ⟨_ | p, h'⟩
  exacts [.pure trivial, .pure trivial, still_phasesKept.quiet.bind fun _ _ => .pure trivial]
/-- The number, the identifier and the salt of the record stay. -/
def Alike (h : Record G) (y : Finding G ⊕ PrepResult G × Record G × (Party G → Input G V)) : Prop :=
  ∀ κ h' x', y = .inr (κ, h', x') → h'.no = h.no ∧ h'.rid = h.rid ∧ h'.salt = h.salt
/-- With two or more rounds in the record, no salt is due. -/
theorem early_later {key} (p : PreCommit G (PrepResult G)) : ∀ (h : Record G) x, 2 ≤ h.log.rounds.length → Quiet (early (D := D) dec t key c p h x) (Alike h) := by
  induction p with
  | done κ => exact fun _ _ _ => .pure fun _ _ _ e => by cases e; exact ⟨rfl, rfl, rfl⟩
  | fail => exact fun _ _ _ => .map (still_disclose.quiet.mono fun _ _ => nofun)
  | ask z => exact z.elim
  | send s k ih =>
    intro h x two
    rw [early]
    extract_lets jp
    refine still_give.quiet.bind fun y _ => ?_
    have tail (x : Party G → Inner G × Option Mark) : Quiet (jp (.inr (h, x))) (Alike h) := by
      dsimp -zeta only [jp]
      extract_lets bb jr
      have next (r : Broadcast G) : Quiet (jr r) (Alike h) := by
        dsimp -zeta only [jr]
        extract_lets v₀ v jn
        have fin (names : List (Party G)) : Quiet (jn names) (Alike h) := by
          dsimp only [jn]
          refine .ite (fun _ => .pure nofun) fun _ => (Quiet.of (Split.keeps_wrap _ _ _)).bind ?_
          rintro ⟨h', x'⟩ ⟨th, eh⟩
          dsimp only at eh ⊢
          refine .ite (fun _ => .map (still_disclose.quiet.mono fun _ _ => nofun)) fun _ => ?_
          exact (ih _ _ h' x' (by rw [eh]; simp; omega)).mono fun y u => by subst eh; exact u
        split_ifs
        · exact (Quiet.of (Split.keeps_unbound _ _)).bind fun names _ => fin names
        · exact (Quiet.pure (P := fun _ => True) trivial).bind fun names _ => fin names
      have any {q : Coordinator D (Broadcast G)} {P} (u : Split.Keeps (fun _ _ => True) q P) : Quiet (q >>= jr) (Alike h) := (Quiet.of u).bind fun r _ => next r
      split_ifs
      · exact any (Split.Keeps.map (R := fun _ => True) (Split.Keeps.oracles _))
      · exact any (Split.Keeps.pure (P := fun _ => True) trivial)
      · exact any (Split.Keeps.pure (P := fun _ => True) trivial)
      split
      · exact any (Split.Keeps.pure (P := fun _ => True) trivial)
      · exact any (Split.Keeps.drawn _)
      · exact any (Split.Keeps.map (R := fun _ => True) (Split.Keeps.oracles _))
      · exact any (Split.Keeps.pure (P := fun _ => True) trivial)
    split_ifs with one
    · omega
    refine (Quiet.of (Split.Keeps.map (R := fun y => (∃ f, y = .inl f) ∨ ∃ x, y = .inr (h, x)) ((Split.keeps_opened _ _ _).mono fun y _ => ?_))).bind fun y u => ?_
    · rcases y with f | x
      exacts [.inl ⟨f, rfl⟩, .inr ⟨x, rfl⟩]
    obtain ⟨f, rfl⟩ | ⟨x, rfl⟩ := u
    exacts [.pure nofun, tail x]
theorem Counted.same {m' : Held G} {L : Trace G} (u : Counted m L) (e : m'.salts = m.salts) : Counted m' L := ⟨e.trans u.1, u.2⟩
/-- What holds when the early rounds end. -/
def Salted (h : Record G) (L : Trace G) (y : Finding G ⊕ PrepResult G × Record G × (Party G → Input G V)) (m' : Held G) (L' : Trace G) : Prop :=
  Counted m' L' ∧ L'.length ≤ L.length + 1 ∧ ∀ κ h' x', y = .inr (κ, h', x') → h'.rid = h.rid ∧ (2 ≤ h'.log.rounds.length →
    L'.length = L.length + 1 ∧ ∃ x ∈ L', x.1.h.no = L.length ∧ x.1.h.rid = h'.rid ∧ x.2 = h'.salt)
theorem early_salt {key} {L : Trace G} (p : PreCommit G (PrepResult G)) (x) (one : h.log.rounds = [(fun _ => {}, {})]) (u : Counted m L) :
    Walks (early (D := D) dec t key c p h x) m L (Salted h L) := by
  have same {y m'} (e : m'.salts = m.salts) (n : ∀ κ h' x', y ≠ .inr (κ, h', x')) : Salted (V := V) h L y m' L :=
    ⟨u.same e, Nat.le_succ _, fun _ _ _ k => (n _ _ _ k).elim⟩
  cases p with
  | done κ => exact Split.Gives.pure ⟨u, Nat.le_succ _, fun _ _ _ e => by cases e; exact ⟨rfl, fun two => by rw [one] at two; simp at two⟩⟩
  | fail => exact Split.Gives.map ((still_disclose m L).mono fun _ _ _ ⟨e, e'⟩ => e' ▸ same e fun _ _ _ k => Sum.inl_ne_inr k)
  | ask z => exact z.elim
  | send s k =>
    rw [early]
    extract_lets jp
    refine still_give.quiet.then fun y m₁ _ s₁ => ?_
    have tail (h₁ : Record G) (x : Party G → Inner G × Option Mark) (e₁ : h₁.log = h.log) : Quiet (jp (.inr (h₁, x))) (Alike h₁) := by
      dsimp -zeta only [jp]
      extract_lets bb jr
      have next (r : Broadcast G) : Quiet (jr r) (Alike h₁) := by
        dsimp -zeta only [jr]
        extract_lets v₀ v jn
        have fin (names : List (Party G)) : Quiet (jn names) (Alike h₁) := by
          dsimp only [jn]
          refine .ite (fun _ => .pure nofun) fun _ => (Quiet.of (Split.keeps_wrap _ _ _)).bind ?_
          rintro ⟨h', x'⟩ ⟨th, eh⟩
          dsimp only at eh ⊢
          refine .ite (fun _ => .map (still_disclose.quiet.mono fun _ _ => nofun)) fun _ => ?_
          exact (early_later _ h' x' (by rw [eh]; simp [e₁, one])).mono fun y u => by subst eh; exact u
        split_ifs
        · exact (Quiet.of (Split.keeps_unbound _ _)).bind fun names _ => fin names
        · exact (Quiet.pure (P := fun _ => True) trivial).bind fun names _ => fin names
      have any {q : Coordinator D (Broadcast G)} {P} (u : Split.Keeps (fun _ _ => True) q P) : Quiet (q >>= jr) (Alike h₁) := (Quiet.of u).bind fun r _ => next r
      split_ifs
      · exact any (Split.Keeps.map (R := fun _ => True) (Split.Keeps.oracles _))
      · exact any (Split.Keeps.pure (P := fun _ => True) trivial)
      · exact any (Split.Keeps.pure (P := fun _ => True) trivial)
      split
      · exact any (Split.Keeps.pure (P := fun _ => True) trivial)
      · exact any (Split.Keeps.drawn _)
      · exact any (Split.Keeps.map (R := fun _ => True) (Split.Keeps.oracles _))
      · exact any (Split.Keeps.pure (P := fun _ => True) trivial)
    rw [if_pos (by rw [one]; rfl)]
    unfold Record.dealt; dsimp only
    split_ifs with some
    · exact Split.Gives.bind (Split.Gives.pure (Split.Gives.pure (same s₁ fun _ _ _ k => Sum.inl_ne_inr k)))
    refine .bind (.map fun a => ?_)
    have cnt : m₁.salts = L.length := s₁.trans u.1
    have fin (h₁ : Record G) (x) (m₂ : Held G) (y₀ : Shot G × Dig) (e₁ : h₁.log = h.log) (e₂ : h₁.rid = h.rid) (e₃ : m₂.salts = L.length + 1) (e₄ : y₀.1.h.no = L.length)
        (e₅ : y₀.1.h.rid = h.rid) (e₆ : y₀.2 = h₁.salt) : Walks (jp (.inr (h₁, x))) m₂ (y₀ :: L) (Salted h L) := by
      refine (tail h₁ x e₁ m₂ _).mono fun y m₃ L₃ ⟨al, s₃, e₇⟩ => ?_
      subst e₇
      refine ⟨⟨s₃.trans e₃, ?_⟩, le_rfl, fun κ h' x' e => ?_⟩
      · rw [List.map_cons, e₄, u.2, List.length_cons, List.range_succ, List.reverse_append]; rfl
      · obtain ⟨-, b, d⟩ := al κ h' x' e
        exact ⟨b.trans e₂, fun _ => ⟨rfl, _, .head _, e₄, e₅.trans (b.trans e₂).symm, e₆.trans d.symm⟩⟩
    exact fin _ _ _ _ rfl rfl (congrArg (· + 1) cnt) cnt rfl rfl
theorem counted_batch {pub S i key K n} {L : Trace G} (u : Counted m L) :
    Walks (batchKept (D := D) dec pub S i key K n) m L fun _ m' L' => Counted m' L' ∧ L'.length ≤ L.length + 1 := by
  rw [batchKept]
  refine (still_hear rfl).quiet.then fun a m₁ _ s₁ => (Quiet.of (Split.Keeps.modify (by exact fun _ => ⟨rfl, rfl⟩))).then fun _ m₂ _ s₂ =>
    (still_gather rfl).quiet.then fun y m₃ _ s₃ => ?_
  have u₃ := u.same (s₃.trans (s₂.trans s₁))
  refine Split.Gives.ite (fun _ => .pure ⟨u₃, Nat.le_succ _⟩) fun _ => ?_
  refine (still_point _).quiet.then fun e m₄ _ s₄ => (still_point _).quiet.then fun rid m₅ _ s₅ => (still_point _).quiet.then fun th m₆ _ s₆ => ?_
  refine .bind ((early_salt _ _ rfl (u₃.same (s₆.trans (s₅.trans s₄)))).mono ?_)
  rintro (f | ⟨κ, h, x⟩) m₇ L₇ ⟨c₇, l₇, -⟩
  · exact .pure ⟨c₇, l₇⟩
  · exact (still_restKept (t := .batch S.toFinset key K) (h := h) (dec := dec) (c := a.proc) (pub := pub) (i := i) (key := key) (n := n) (κ := κ) (x := x) m₇ L₇).mono
      fun _ _ _ ⟨s, e⟩ => e ▸ ⟨c₇.same s, l₇⟩
theorem counted_life {pub key K} (n : ℕ) : ∀ {p} {m : Held G} {L : Trace G}, Counted m L →
    Walks (lifetimeKept (D := D) dec pub key K n p) m L fun _ m' L' => Counted m' L' ∧ L'.length ≤ L.length + n := by
  induction n with
  | zero => exact fun u => .pure ⟨u, le_rfl⟩
  | succ n ih =>
    intro p m L u
    rw [lifetimeKept]
    refine (still_hear rfl).quiet.then fun a m₁ _ s₁ => ?_
    split
    swap; · exact .pure ⟨u.same s₁, by omega⟩
    refine .bind ((counted_batch (u.same s₁)).mono ?_)
    rintro ⟨⟨y, signed⟩, e⟩ m₂ L₂ ⟨c₂, l₂⟩
    refine .bind ((ih c₂).mono ?_)
    rintro ⟨⟨q, l⟩, e'⟩ m₃ L₃ ⟨c₃, l₃⟩
    exact .pure ⟨c₃, by omega⟩
end MoulinMajority.Sealed.Identify.Sure
