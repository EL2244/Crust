import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Rules
import Graupel.Adaptive.Keys.Proof.HiddenNames
import Common.Tools.Law
/-! # The layer front over any host that follows the rules: each fall ends -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Calm
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Falls.Wide
open Common (Nothing)
open Graupel.Falls.Mirror (Still)

/-! ## Programs that make allowed calls -/
section
variable {Q Q' α β μ : Type} {R : Q → Type} {R' : Q' → Type}
/-- All calls meet A, and all results meet P. -/
def Walks (A : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Walks A P (k b)
  | .ask x k => A x ∧ ∀ r, Walks A P (k r)
abbrev Only (A : Q → Prop) (p : Prog Q R α) : Prop := Walks A (fun _ => True) p
variable {A : Q → Prop} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α}
theorem Walks.bind {f : α → Prog Q R β} (h : Walks A P p) (k : ∀ a, P a → Walks A P' (f a)) : Walks A P' (p >>= f) := by
  induction p with
  | ret a => exact k a h
  | draw d g ih => exact fun b => ih b (h b)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.bind {f : α → Prog Q R β} (h : Only A p) (k : ∀ a, Walks A P' (f a)) : Walks A P' (p >>= f) := Walks.bind h fun a _ => k a
theorem Only.map {f : α → β} (h : Only A p) (k : ∀ a, P' (f a)) : Walks A P' (f <$> p) := h.bind k
theorem Only.image {f : α → β} (h : Only A p) : Only A (f <$> p) := h.map fun _ => trivial
theorem only_pure (a : α) : Only A (pure a : Prog Q R α) := trivial
theorem only_call {x : Q} (h : A x) : Only A (call x : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem only_sample (d : PMF α) : Only A (sample d : Prog Q R α) := fun _ => trivial
theorem Walks.dite {c : Prop} {_ : Decidable c} {f : c → Prog Q R α} {g} (h : ∀ e, Walks A P (f e)) (h' : ∀ e, Walks A P (g e)) :
    Walks A P (dite c f g) := by split_ifs; exacts [h _, h' _]
theorem Walks.ite {c : Prop} {_ : Decidable c} {q} (h : Walks A P p) (h' : Walks A P q) : Walks A P (if c then p else q) := by
  split_ifs; exacts [h, h']
theorem Walks.elim {o : Option β} {f : β → Prog Q R α} (h : Walks A P p) (h' : ∀ b, Walks A P (f b)) : Walks A P (o.elim p f) := by
  cases o; exacts [h, h' _]
theorem only_each : ∀ {n : ℕ} {f : Fin n → Prog Q R α}, (∀ i, Only A (f i)) → Only A (each n f)
  | 0, _, _ => trivial
  | _ + 1, _, h => (h 0).bind fun _ => (only_each fun i => h i.succ).bind fun _ => trivial
theorem only_forM {f : β → Prog Q R Unit} (h : ∀ b, Only A (f b)) : ∀ l : List β, Only A (l.forM f)
  | [] => trivial
  | b :: l => Only.bind (p := f b) (h b) fun _ => only_forM h l
theorem only_foldlM {f : α → β → Prog Q R α} (h : ∀ a b, Only A (f a b)) : ∀ (l : List β) a, Only A (l.foldlM f a)
  | [], _ => trivial
  | b :: l, a => by rw [List.foldlM_cons]; exact (h a b).bind (only_foldlM h l)
theorem Walks.via {A' : Q' → Prop} {g : (x : Q) → Prog Q' R' (R x)} (h : Walks A P p) (k : ∀ x, A x → Only A' (g x)) :
    Walks A' P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw d f ih => exact fun b => ih b (h b)
  | ask x f ih => exact Only.bind (p := g x) (k x h.1) fun r => ih r (h.2 r)
theorem walks_of (l : Leaves P p) : Walks (fun _ => True) P p := by
  induction p with
  | ret a => exact l
  | draw d f ih => exact fun b => ih b (l b)
  | ask x f ih => exact ⟨trivial, fun r => ih r (l r)⟩
variable (H : (x : Q) → μ → PMF (R x × μ))
/-- From states that meet I, each result and last state meet O. -/
def Run (p : Prog Q R α) (I : μ → Prop) (O : α → μ → Prop) : Prop := ∀ u, I u → ∀ r ∈ (lawWith H p u).support, O r.1 r.2
variable {H} {I J : μ → Prop} {O : α → μ → Prop} {O' : β → μ → Prop}
theorem Run.bind {f : α → Prog Q R β} (h : Run H p I O) (k : ∀ a, Run H (f a) (O a) O') : Run H (p >>= f) I O' := fun u i r m =>
  let ⟨x, a, b⟩ := mem_lawWith_seq.1 m; k x.1 x.2 (h u i x a) r b
theorem Run.pure {a : α} (h : ∀ u, I u → O a u) : Run H (pure a) I O := fun u i _ m => mem_lawWith_pure.1 m ▸ h u i
theorem Run.map {f : α → β} (h : Run H p I fun a => O' (f a)) : Run H (f <$> p) I O' := h.bind fun _ => .pure fun _ => id
theorem Run.mono {O₁ : α → μ → Prop} (h : Run H p J O₁) (i : ∀ u, I u → J u) (o : ∀ a u, O₁ a u → O a u) : Run H p I O :=
  fun u a r m => o _ _ (h u (i u a) r m)
theorem Run.each (h : ∀ u, I u → Run H p (· = u) O) : Run H p I O := fun u i => h u i u rfl
theorem Run.call {x : Q} {O : R x → μ → Prop} (h : ∀ u, I u → ∀ r ∈ (H x u).support, O r.1 r.2) : Run H (call x) I O :=
  fun u i r m => h u i r (lawWith_call H x u ▸ m)
theorem Run.forM {f : β → Prog Q R Unit} (L : List β → μ → Prop) (h : ∀ b l, Run H (f b) (L (b :: l)) fun _ => L l) :
    ∀ l : List β, Run H (l.forM f) (L l) fun _ => L []
  | [] => .pure fun _ => id
  | b :: l => Run.bind (p := f b) (h b l) fun _ => Run.forM L h l
theorem Walks.run (h : Walks A P p) (k : ∀ x u, A x → I u → ∀ r ∈ (H x u).support, I r.2) : Run H p I fun a u => P a ∧ I u := by
  induction p with
  | ret a => exact .pure fun _ i => ⟨h, i⟩
  | draw d f ih => exact fun u i r m => let ⟨b, _, e⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (h b) u i r e
  | ask x f ih => exact fun u i r m => let ⟨y, a, e⟩ := (PMF.mem_support_bind_iff ..).1 m; ih y.1 (h.2 _) _ (k x u h.1 i y a) r e
end

/-! ## A host that follows the rules -/
variable {E : Evaluator} {μ : Type} {P : Setting E} {w : Party → RQ}
  {H : (y : Wide.Call E ⊕ Empty) → μ → PMF (Two Wide.Call.Reply Nothing y × μ)} {mem : μ → Memory E} {Inv : μ → Prop}
variable (P w H mem Inv) in
structure Hall : Prop where
  good : ∀ u, Inv u → Good P (mem u)
  step : ∀ x u, Inv u → ∀ r ∈ (H (.inl x) u).support,
    Inv r.2 ∧ Wide.Step P (mem u) (mem r.2) ∧ Frame x (mem u) (mem r.2) ∧ Reached P (mem u) (mem r.2) x
  mark : ∀ i u, Inv u → (mem u).Free i ∧ #(mem u).book.marked + 1 < P.n → ∀ r ∈ (H (.inl (.mark i)) u).support, r.1 = some (w i)
abbrev Strings := Party → Seed → Prop
abbrev Fixes (E : Evaluator) := Party → Wide.Fixed E → Attempt → Prop
def Allowed (S : Strings) (X : Fixes E) : Wide.Call E ⊕ Empty → Prop
  | .inl (.mark _) | .inl .finish => False
  | .inl (.coin j z _) => S j z
  | .inl (.fix j B a) => X j B a
  | _ => True
/-- No fall is under way, M has fallen, and S and X cover the batches and the attempts. -/
structure Rest (mem : μ → Memory E) (Inv : μ → Prop) (M : Finset Party) (S : Strings) (X : Fixes E) (u : μ) : Prop where
  (inv : Inv u) (calm : (mem u).falling = none) (marked : (mem u).book.marked = M)
  (slot : ∀ j z, ((mem u).slot j z).isSome → S j z) (fixed : ∀ j B a, ((mem u).tries j B a).fixed.isSome → X j B a)
variable (h : Hall P w H mem Inv) {M : Finset Party} {S : Strings} {X : Fixes E}
theorem Rest.mono {S' X' u} (r : Rest mem Inv M S X u) (s : ∀ j z, S j z → S' j z) (x : ∀ j B a, X j B a → X' j B a) :
    Rest mem Inv M S' X' u := ⟨r.1, r.2, r.3, fun j z e => s j z (r.4 j z e), fun j B a e => x j B a (r.5 j B a e)⟩
include h
theorem rests {α : Type} {O : α → Prop} {p : Falls.Lower E α} (k : Walks (Allowed S X) O p) :
    Run H p (Rest mem Inv M S X) fun a u => O a ∧ Rest mem Inv M S X u := k.run fun y u a i r m => by
  rcases y with x | e
  swap; · exact e.elim
  obtain ⟨inv, -, f, -⟩ := h.step x u i.inv r m
  have n (j) : x ≠ .mark j := by rintro rfl; exact a
  exact ⟨inv, (f.falling n (by rintro rfl; exact a)).trans i.calm, (f.marked n).trans i.marked,
    fun j z e => (f.slot j z e).elim (i.slot j z) (by rintro ⟨t, rfl⟩; exact a),
    fun j B b e => (f.fixed j B b e).elim (i.fixed j B b) (by rintro rfl; exact a)⟩
omit h in
theorem only_along {β γ : Type} {A} {L : ByAttempt β} {f : Attempt → β → Falls.Lower E (Option γ)} (k : ∀ a b, Only A (f a b)) :
    Only A (Falls.along L f) := only_each fun a => Walks.elim (only_pure _) (k a)
omit h in
theorem only_tidy {A : Wide.Call E ⊕ Empty → Prop} (a : ∀ W b, A (.inl (.settle W b))) (b : ∀ k B c, A (.inl (.unseal k B c))) (W : Content E) :
    Only A (tidy W) := Only.bind (only_forM (fun _ => only_call (a ..)) _) fun _ =>
  only_forM (fun _ => only_forM (fun _ => only_call (b ..)) _) _
attribute [local irreducible] Falls.along tidy in
theorem thin_rests (P' : Setting E) (s : State E) (g : Notes E) (r x z) (new : S s.secrets.id z) :
    Run H (Falls.thin P' s g r x z) (Rest mem Inv M S fun j B a => (j, B, a) ∈ g.tries) fun o u => o.2.1.secrets = s.secrets ∧
      o.2.2.past = g.past ∧ Rest mem Inv M S (fun j B a => (j, B, a) ∈ o.2.2.tries) u := by
  have walk {p : Falls.Lower E (Output × State E × Notes E)} (k : Walks (Allowed S fun j B a => (j, B, a) ∈ g.tries)
      (fun o => o.2.1.secrets = s.secrets ∧ o.2.2.past = g.past ∧ o.2.2.tries = g.tries) p) :
      Run H p (Rest mem Inv M S fun j B a => (j, B, a) ∈ g.tries) fun o u => o.2.1.secrets = s.secrets ∧
        o.2.2.past = g.past ∧ Rest mem Inv M S (fun j B a => (j, B, a) ∈ o.2.2.tries) u :=
    (rests h k).mono (fun _ => id) fun _ _ e => ⟨e.1.1, e.1.2.1, e.1.2.2 ▸ e.2⟩
  unfold Falls.thin
  dsimp only
  split
  · exact walk (.ite (Only.map (only_call new) fun o => by cases o <;> exact ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩)
  · exact walk (.ite (Only.map (only_call trivial) fun _ => ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩)
  · split_ifs
    · exact (rests h (p := Falls.wide (.toss ..)) (only_call trivial)).bind fun o => Run.mono (J := Rest mem Inv M S fun j B a => (j, B, a) ∈ g.tries) (by
        cases o with
        | none => exact walk ⟨rfl, rfl, rfl⟩
        | some B =>
          dsimp only
          split_ifs
          swap; · exact walk ⟨rfl, rfl, rfl⟩
          refine (rests h (X := fun j B' a => (j, B', a) ∈ (List.finRange 56).map (s.secrets.id, B, ·) ++ g.tries)
            (O := fun o => o.2.1.secrets = s.secrets ∧ o.2.2.past = g.past ∧
              o.2.2.tries = (List.finRange 56).map (s.secrets.id, B, ·) ++ g.tries) ?_).mono
            (fun _ i => i.mono (fun _ _ => id) fun _ _ _ => List.mem_append_right _) fun _ _ e => ⟨e.1.1, e.1.2.1, e.1.2.2 ▸ e.2⟩
          exact Only.bind (only_call trivial) fun _ => Only.bind (only_along fun a _ => Only.image (only_call
            (List.mem_append_left _ (List.mem_map.2 ⟨a, List.mem_finRange a, rfl⟩)))) fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => And.right) fun _ _ => id
    · exact walk ⟨rfl, rfl, rfl⟩
  · split
    exacts [walk (.ite ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩), walk ⟨rfl, rfl, rfl⟩]
  · split
    · exact walk (.ite (Only.bind (Only.image (only_call trivial)) fun _ => Only.bind (only_tidy (fun _ _ => trivial) (fun _ _ _ => trivial) _)
        fun _ => Only.bind (Only.image (only_call trivial)) fun _ => ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩)
    · exact walk ⟨rfl, rfl, rfl⟩
  · exact walk (.elim ⟨rfl, rfl, rfl⟩ fun _ => .ite ⟨rfl, rfl, rfl⟩ (.ite ⟨rfl, rfl, rfl⟩ (Only.bind
      (only_along fun _ _ => Only.image (only_call trivial)) fun _ => .ite ⟨rfl, rfl, rfl⟩
        (Only.map (only_along fun _ _ => only_call trivial) fun _ => ⟨rfl, rfl, rfl⟩))))
  · exact walk (.elim ⟨rfl, rfl, rfl⟩ fun _ => .ite ⟨rfl, rfl, rfl⟩ (.ite ⟨rfl, rfl, rfl⟩
      (Only.map (only_along fun _ _ => only_call trivial) fun _ => ⟨rfl, rfl, rfl⟩)))
  · exact walk ⟨rfl, rfl, rfl⟩

/-! ## A fall -/
omit h in
/-- An input in use has a sender that committed on its attempt, and an honest signer. -/
theorem origin {m : Memory E} (good : Good P m) {x} (s : x ∈ m.book.seen) : (∃ j, (m.tries j x.batch x.attempt).fixed.isSome ∧
    m.input P j x.batch x.attempt x.masked = some x) ∧ ∀ i ∈ m.falling, ((m.book.honest Input.set x).erase i).Nonempty := by
  have all : ∃ j, (m.tries j x.batch x.attempt).fixed.isSome ∧ m.input P j x.batch x.attempt x.masked = some x ∧ P.n ≤ #x.set := by
    obtain ⟨j, u⟩ := good.pads.used x s
    have s := good.pads.sent x j u
    have of {u} (e : m.at' j x.batch x.attempt = some u) : (m.tries j x.batch x.attempt).fixed.isSome ∧ P.n ≤ #x.set :=
      ⟨Option.isSome_of_mem (at'_data e).2.2.2.2, (good.slots.signer (at'_data e).2.2.2.1).2⟩
    unfold Memory.Sent at s
    split_ifs at s with w
    · cases e : m.settled x.batch x.attempt with
      | none => simp [e] at s
      | some H =>
        obtain ⟨-, -, -, -, W, -, -, t⟩ := good.pads.settled e
        obtain ⟨y, t, -⟩ := Option.map_eq_some_iff.1 (t j (by simpa [e] using s))
        obtain ⟨-, -, -, ⟨u', e', -⟩, -⟩ := good.chain.asked t
        exact ⟨j, (of e').1, (by cases x <;> first | rfl | cases w), (of e').2⟩
    · obtain ⟨y, e⟩ : ∃ y, m.live j x.batch x.attempt = some y := by
        have := s.1
        generalize x.masked = k at this w
        cases k <;> simp only [Memory.input, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at this
        exacts [(w rfl).elim, this.imp fun _ h => h.1, this.imp fun _ h => h.1, this.imp fun _ h => h.1]
      obtain ⟨u', -, -, -, e', -⟩ := Memory.live_eq.1 e
      exact ⟨j, (of e').1, s.1, (of e').2⟩
  obtain ⟨j, a, b, n⟩ := all
  refine ⟨⟨j, a, b⟩, fun i f => ?_⟩
  obtain ⟨k, hk⟩ : (x.set \ m.book.marked).Nonempty :=
    card_pos.1 (by have := le_card_sdiff m.book.marked x.set; have := good.pads.few; omega)
  exact ⟨k, mem_erase.2 ⟨fun e => (mem_sdiff.1 hk).2 (e ▸ good.pads.falling i f), mem_sdiff.2 ⟨(mem_sdiff.1 hk).1,
    fun o => (mem_sdiff.1 hk).2 (mem_inter.1 (good.pads.out _ o)).1⟩⟩⟩
omit h in
theorem still_input {m m' : Memory E} (g : Still m m') (j B a k) : m'.input P j B a k = m.input P j B a k := by
  cases k <;> simp only [Memory.input, g.live, g.tries]
omit h in
theorem honest_down {m m' : Memory E} (g : Grows m m') {x i} (s : x ∈ m.book.seen) (n : i ∉ m.book.honest Input.set x) :
    i ∉ m'.book.honest Input.set x := fun q => n (sdiff_subset_sdiff Subset.rfl (g.book.out x s) q)
/-- One request of a fall, other than its first and its last. -/
theorem quiet (x : Wide.Call E) (I O : Memory E → Prop) (q : Quiet x) (n : ∀ i, x ≠ .mark i) (n' : x ≠ .finish)
    (k : ∀ m m', Good P m → I m → Still m m' → Reached P m m' x → O m') :
    Run H (Falls.wide x) (fun u => Inv u ∧ I (mem u)) fun _ u => Inv u ∧ O (mem u) := Run.call fun u i r m =>
  let ⟨a, b, c, d⟩ := h.step x u i.1 r m; let ⟨e1, e2, e3, e4⟩ := c.still q
  ⟨a, k _ _ (h.good u i.1) i.2 ⟨(h.good u i.1).grows b, e1, e2, e3, c.marked n, c.falling n n', e4⟩ d⟩
variable {i : Party} {m : Memory E} (f : m.falling = some i)
include f
theorem sync_four (good : Good P m) (j B a) : Run H ([Masked.w, .value, .response, .lock].forM fun k => Falls.wide (.sync j B a k))
    (fun u => Inv u ∧ mem u = m) fun _ u => Inv u ∧ Still m (mem u) ∧ (mem u).book.seen = m.book.seen ∧
      ∀ k, ∀ x ∈ m.input P j B a k, x ∈ m.book.seen → i ∉ (mem u).book.honest Input.set x := by
  let L (left : List Masked) (t : Memory E) := Still m t ∧ t.book.seen = m.book.seen ∧ left <:+ [Masked.w, .value, .response, .lock] ∧
    ∀ k ∉ left, ∀ x ∈ m.input P j B a k, x ∈ m.book.seen → i ∉ t.book.honest Input.set x
  refine (Run.forM (fun left u => Inv u ∧ L left (mem u))
    (fun k left => quiet h (.sync j B a k) (L (k :: left)) (L left) trivial nofun nofun fun m₁ m₂ g ⟨h2, h4, h5, h6⟩ s1 ⟨s3, s4⟩ =>
      ⟨h2.trans s1, s3.trans h4, (List.suffix_cons ..).trans h5, fun k' n x u s => ?_⟩) _).mono
    (fun u e => ⟨e.1, e.2 ▸ .refl _, e.2 ▸ rfl, List.suffix_rfl, fun k n => absurd (by cases k <;> simp) n⟩)
    fun _ _ e => ⟨e.1, e.2.1, e.2.2.1, fun k => e.2.2.2.2 k nofun⟩
  by_cases c : k' = k
  · subst c
    refine s4 i (h2.falling.trans f) x (still_input h2 .. ▸ u) (h4 ▸ s) ((origin g (h4 ▸ s)).2 i (h2.falling.trans f)) fun e z v => ?_
    subst e
    rw [still_input h2] at v
    refine h6 .response (fun q => ?_) z v ?_
    · simp only [List.suffix_cons_iff, List.cons.injEq, reduceCtorEq, false_and, false_or, true_and, List.suffix_nil, or_false] at h5
      simp [h5] at q
    · simp only [Memory.input, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at v
      obtain ⟨y, a1, w, a2, rfl⟩ := v
      exact good.pads.seen (good.pads.closed a2 a1).2
  · exact honest_down s1.grows (h4 ▸ s) (h6 k' (fun q => (List.mem_cons.1 q).elim c n) x u s)
/-- The corrupted party goes out on each input in use. -/
theorem sync_all {L : List (Party × Wide.Fixed E × Attempt)} (good : Good P m) (all : ∀ j B a, (m.tries j B a).fixed.isSome → (j, B, a) ∈ L) :
    Run H (L.forM fun y => [Masked.w, .value, .response, .lock].forM fun k => Falls.wide (.sync y.1 y.2.1 y.2.2 k)) (fun u => Inv u ∧ mem u = m)
      fun _ u => Inv u ∧ Still m (mem u) ∧ ∀ x ∈ (mem u).book.seen, i ∉ (mem u).book.honest Input.set x := by
  refine (Run.forM (fun rest u => Inv u ∧ Still m (mem u) ∧ (mem u).book.seen = m.book.seen ∧ ∀ x ∈ m.book.seen,
      i ∉ (mem u).book.honest Input.set x ∨ ∃ e ∈ rest, ∃ k, x ∈ m.input P e.1 e.2.1 e.2.2 k)
    (fun e rest u ⟨h1, h2, h4, h5⟩ r s => ?_) L).mono (fun u e => ⟨e.1, e.2 ▸ .refl _, e.2 ▸ rfl, fun x v => ?_⟩)
    fun _ _ b => ⟨b.1, b.2.1, fun x v => (b.2.2.2 x (b.2.2.1 ▸ v)).resolve_right nofun⟩
  · obtain ⟨u1, u2, u4, u5⟩ := sync_four h (h2.falling.trans f) (h.good u h1) e.1 e.2.1 e.2.2 u ⟨h1, rfl⟩ r s
    refine ⟨u1, h2.trans u2, u4.trans h4, fun x v => ?_⟩
    rcases h5 x v with q | ⟨e', q, k, w⟩
    · exact .inl (honest_down u2.grows (h4 ▸ v) q)
    rcases List.mem_cons.1 q with rfl | q
    exacts [.inl (u5 k x (still_input h2 .. ▸ w) (h4 ▸ v)), .inr ⟨e', q, k, w⟩]
  · obtain ⟨⟨j, u1, u2⟩, -⟩ := origin good v
    exact .inr ⟨(j, x.batch, x.attempt), all _ _ _ u1, _, u2⟩
/-- The commitments of the corrupted party are opened. -/
theorem bare_all {L : List (ℕ × Input × Seed)} {L' : List (Party × Wide.Fixed E × Attempt)}
    (all : ∀ z, (m.slot i z).isSome → ∃ y ∈ L, y.2.2 = z) (all' : ∀ B a, (m.tries i B a).fixed.isSome → (i, B, a) ∈ L')
    {α : Type} {p : Falls.Lower E α} {O} (k : Run H p (fun u => Inv u ∧ Still m (mem u) ∧ (mem u).Bare i) O) :
    Run H ((L.forM fun y => Falls.wide (.bare i y.2.2)) >>= fun _ => (L'.forM fun y => Falls.wide (.unseal i y.2.1 y.2.2)) >>= fun _ => p)
      (fun u => Inv u ∧ mem u = m) O := by
  let A (rest : List (ℕ × Input × Seed)) (t : Memory E) := Still m t ∧
    ∀ z, ∀ y ∈ m.slot i z, ∀ k ∈ Wide.handle none y.no, t.opened k ∨ ∃ e ∈ rest, e.2.2 = z
  let A' (rest : List (Party × Wide.Fixed E × Attempt)) (t : Memory E) := Still m t ∧
    (∀ z, ∀ y ∈ m.slot i z, ∀ k ∈ Wide.handle none y.no, t.opened k) ∧ ∀ B a, ∀ v ∈ m.at' i B a, t.opened v.2.1 ∨ ∃ j, (j, B, a) ∈ rest
  refine Run.bind ((Run.forM (fun rest u => Inv u ∧ A rest (mem u))
    (fun e rest => quiet h (.bare i e.2.2) (A (e :: rest)) (A rest) trivial nofun nofun fun m₁ m₂ _ ⟨h2, h4⟩ s1 s3 => ⟨h2.trans s1, fun z y u k v => ?_⟩) L).mono
    (fun u e => ⟨e.1, e.2 ▸ .refl _, fun z y v _ _ => .inr (all z (Option.isSome_of_mem v))⟩) fun _ _ => id) fun _ =>
    Run.bind ((Run.forM (fun rest u => Inv u ∧ A' rest (mem u))
    (fun e rest => quiet h (.unseal i e.2.1 e.2.2) (A' (e :: rest)) (A' rest) trivial nofun nofun fun m₁ m₂ _ ⟨h2, h3, h4⟩ s1 s3 =>
      ⟨h2.trans s1, fun z y u k v => s1.grows.opened _ (h3 z y u k v), fun B a u v => ?_⟩) L').mono
    (fun u e => ⟨e.1, e.2.1, fun z y a k b => (e.2.2 z y a k b).resolve_right nofun,
      fun B a v b => .inr ⟨i, all' B a (Option.isSome_of_mem (at'_data b).2.2.2.2)⟩⟩) fun _ _ => id) fun _ =>
    k.mono (fun u e => ⟨e.1, e.2.1, fun z y a k b => e.2.2.1 z y (e.2.1.slot ▸ a) k b,
      fun B a v b => (e.2.2.2 B a v (e.2.1.at' .. ▸ b)).resolve_right nofun⟩) fun _ _ => id
  · rcases h4 z y u k v with q | ⟨e', q, rfl⟩
    · exact .inl (s1.grows.opened _ q)
    rcases List.mem_cons.1 q with rfl | q
    exacts [.inl (s3 (h2.falling.trans f) y (h2.slot ▸ u) k v), .inr ⟨e', q, rfl⟩]
  · rcases h4 B a u v with q | ⟨j, q⟩
    · exact .inl (s1.grows.opened _ q)
    rcases List.mem_cons.1 q with rfl | q
    exacts [.inl (s3 (h2.falling.trans f) u (h2.at' .. ▸ v)), .inr ⟨j, q⟩]
omit h f in
theorem history_secrets (p : Secrets) : ∀ l, Leaves (fun s : State E × List (State E) => s.1.secrets = p) (history p l)
  | [] => rfl
  | y :: l => leaves_bind (history_secrets p l) fun s e => leaves_bind (P := fun t : State E => t.secrets = p) (by
      unfold redo
      dsimp only
      split
      · split_ifs
        exacts [any fun _ => any fun _ => any fun _ => e, e]
      · exact leaves_bind (After.Hidden.Names.secrets ..) fun _ a => a.trans e) fun _ => id
omit f in
/-- A fall shows the share w i, and it ends. -/
theorem falling_rests (F : Primitives E) (g : Notes E) (p : Secrets) (new : p.id ∉ M) (room : #M + 1 < P.n)
    (s : ∀ z, S p.id z → ∃ y ∈ g.past p.id, y.2.2 = z) : Run H (Falls.falling F g p) (Rest mem Inv M S fun j B a => (j, B, a) ∈ g.tries)
      fun o u => o.1.secrets.share = w p.id ∧ Rest mem Inv (insert p.id M) S (fun j B a => (j, B, a) ∈ g.tries) u := by
  refine Run.each fun u₀ r₀ => ?_
  have free : (mem u₀).Free p.id ∧ #(mem u₀).book.marked + 1 < P.n := ⟨⟨r₀.calm, r₀.marked ▸ new⟩, r₀.marked ▸ room⟩
  refine Run.bind (O := fun v u => v = w p.id ∧ Inv u ∧ (mem u).falling = some p.id ∧ (mem u).book.marked = insert p.id M ∧
    (mem u).slot = (mem u₀).slot ∧ (mem u).tries = (mem u₀).tries) (Run.map (p := Falls.wide (.mark p.id)) (Run.call ?_)) fun v => Run.each ?_
  · rintro _ rfl r m
    obtain ⟨a, -, c, d⟩ := h.step _ _ r₀.inv r m
    exact ⟨by rw [h.mark _ _ r₀.inv free r m]; rfl, a, (d free).1, r₀.marked ▸ (d free).2, (c.still trivial).1, (c.still trivial).2.2.1⟩
  rintro u₁ ⟨rfl, inv, f, marked, slot, tries⟩
  have fixed (j B a) (e : ((mem u₁).tries j B a).fixed.isSome) : (j, B, a) ∈ g.tries := r₀.fixed j B a (tries ▸ e)
  refine (bare_all h f (fun z e => s z (r₀.slot _ z (slot ▸ e))) (fixed _) ?_).mono (by rintro _ rfl; exact ⟨inv, rfl⟩) fun _ _ => id
  refine Run.bind (O := fun _ u => Inv u ∧ Still (mem u₁) (mem u) ∧ (mem u).Bare p.id) ?_ fun _ => Run.bind
    (O := fun _ u => Inv u ∧ Still (mem u₁) (mem u) ∧ (mem u).Bare p.id ∧ ∀ x ∈ (mem u).book.seen, p.id ∉ (mem u).book.honest Input.set x)
    (fun u ⟨a, b, c⟩ r m => ?_) fun _ => Run.bind (O := fun _ => Rest mem Inv (insert p.id M) S fun j B a => (j, B, a) ∈ g.tries)
      (Run.map (p := Falls.wide .finish) (Run.call fun u ⟨a, b, c, d⟩ r m => ?_)) fun keys => rests h ?_
  · have one {x : Wide.Call E} (q : Quiet x) (n : ∀ i, x ≠ .mark i) (n' : x ≠ .finish) := quiet h x
      (fun m => Still (mem u₁) m ∧ m.Bare p.id) (fun m => Still (mem u₁) m ∧ m.Bare p.id) q n n' fun _ _ _ a b _ => ⟨a.1.trans b, b.bare a.2⟩
    have all {β : Type} {f : β → Falls.Lower E Unit} {I : μ → Prop} (k : ∀ b, Run H (f b) I fun _ => I) (l : List β) :
        Run H (l.forM f) I fun _ => I := Run.forM (fun _ => I) (fun b _ => k b) l
    exact all (fun W => Run.bind (all (fun a => one (x := .settle W a) trivial nofun nofun) _) fun _ =>
      all (fun a => all (fun k => one (x := .unseal k W.toFixed a) trivial nofun nofun) _) _) _
  · obtain ⟨x, y, z⟩ := sync_all h (b.falling.trans f) (h.good u a) (fun j B a e => fixed j B a (b.tries ▸ e)) u ⟨a, rfl⟩ r m
    exact ⟨x, b.trans y, y.bare c, z⟩
  · obtain ⟨x, -, y, z⟩ := h.step _ _ a r m
    obtain ⟨e1, -, e3, -⟩ := y.still trivial
    exact ⟨x, z _ (b.falling.trans f) c d, ((y.marked nofun).trans b.marked).trans marked,
      fun j t e => r₀.slot j t (slot ▸ b.slot ▸ e1 ▸ e), fun j B a e => fixed j B a (b.tries ▸ e3 ▸ e)⟩
  · exact (walks_of (leaves_weak (history_secrets _ _) fun _ e => by rw [e])).via fun x _ =>
      (walks_of (leaves_true _)).via fun _ _ => only_call trivial
end Graupel.Adaptive.Keygen.Back.Calm
