import Refine.Glaze.Proof.Reasons.Start
import Common.Hops.Proof.Basic
/-! # The calls of mute -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common.Law (calls_mono)
open Common.Hop (calls_add calls_le calls_each calls_via calls_ite leaves_bind leaves_map leaves_true)
variable {Y : Setup} {α β : Type}

/-- At most n calls, all of oracles. -/
def Looks (p : Above₅ Y α) (n : ℕ) : Prop := Common.Law.Calls Sum.isLeft p n ∧ Common.Law.Calls Sum.isRight p 0
theorem Looks.pure (a : α) (n : ℕ) : Looks (pure a : Above₅ Y α) n := ⟨trivial, trivial⟩
theorem Looks.mono {p : Above₅ Y α} {n m} (h : Looks p n) (l : n ≤ m) : Looks p m := ⟨calls_mono h.1 l, h.2⟩
theorem Looks.bind {p : Above₅ Y α} {f : α → Above₅ Y β} {n m} (h : Looks p n) (k : ∀ a, Looks (f a) m) : Looks (p >>= f) (n + m) :=
  ⟨calls_add h.1 fun a => (k a).1, calls_add (m := 0) h.2 fun a => (k a).2⟩
theorem Looks.map {p : Above₅ Y α} (f : α → β) {n} (h : Looks p n) : Looks (f <$> p) n := h.bind (m := 0) fun _ => .pure _ _
theorem Looks.look (z : Y.Point) : Looks (look z) 1 := ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
theorem Looks.each {k n} {f : Fin k → Above₅ Y α} (h : ∀ j, Looks (f j) n) : Looks (Common.each k f) (k * n) :=
  ⟨calls_each fun j => (h j).1, calls_each (n := 0) fun j => (h j).2⟩
theorem Looks.members {S : Finset (Party Y.ρ)} {d : α} {f : Party Y.ρ → Above₅ Y α} {n} (hN : Y.ρ.N ≤ 20) (h : ∀ j, Looks (f j) n) :
    Looks (forMembers (Γ := Y.G) S d f) (20 * n) :=
  (Looks.each fun j => by split <;> [exact h j; exact .pure _ _]).mono (Nat.mul_le_mul_right _ hN)
theorem Looks.via {p : Code₃ Y.G α} {n} (h : Common.Law.Calls (fun _ => true) p n) :
    Looks (p.via fun z => Play.look (Y := Y) (.inl (.inr (.inr z)))) n :=
  ⟨by simpa using calls_via (k := 1) h fun z => (Looks.look _).1, by simpa using calls_via (k := 0) h fun z => (Looks.look _).2⟩
theorem calls_climb₅ {δ : Type} {node : δ → δ → Code₃ Y.G δ} (hn : ∀ l r, Common.Law.Calls (fun _ => true) (node l r) 1) :
    ∀ d p x s, Common.Law.Calls (fun _ => true) (HashTree.climb node d p x s) d
  | 0, _, _, _ => trivial
  | _ + 1, _, _, [] => trivial
  | d + 1, p, x, y :: s => calls_add (calls_climb₅ hn d _ x s) fun
    | none => trivial
    | some _ => calls_add (m := 0) (calls_ite (hn _ _) (hn _ _)) fun _ => trivial
theorem one₃ (z : Ora₃ Y.G) : Common.Law.Calls (fun _ => true) (ora₃ z) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem calls_elim {γ : Type} {a : Code₃ Y.G α} {f : γ → Code₃ Y.G α} {n} (y : Option γ) (h : Common.Law.Calls (fun _ => true) a n)
    (k : ∀ x, Common.Law.Calls (fun _ => true) (f x) n) : Common.Law.Calls (fun _ => true) (y.elim a f) n := by
  cases y <;> [exact h; exact k _]
theorem calls_check (o : Opening) (r : Root Y.G) (B s) (hB : Glaze.Game.depth Y.G B ≤ 25) :
    Common.Law.Calls (fun _ => true) (o.check r B s) 120000 := by
  have proof (b d) : Common.Law.Calls (fun _ => true) (o.proof.check (Γ := Y.G) b s d o.leaf) (1 + (1 + (1 + (1 + (1 + (8192 * 14 + 0)))))) := by
    unfold Proof.check
    refine calls_add (one₃ _) fun _ => calls_add (one₃ _) fun _ => calls_add (one₃ _) fun _ => calls_add (one₃ _) fun _ =>
      calls_add (one₃ _) fun _ => calls_add (calls_each fun p => ?_) fun _ => trivial
    exact calls_elim _ trivial fun _ => calls_add (n := 1) (one₃ _) fun _ => calls_climb₅ (fun l r => one₃ (.node l r)) 13 _ _ _
  unfold Opening.check
  refine calls_le (one₃ _) (fun _ => calls_add (calls_climb₅ (fun l r => one₃ (.tree l r)) _ _ _ _) fun _ =>
    calls_add (calls_climb₅ (fun l r => one₃ (.tree l r)) _ _ _ _) fun _ => calls_add (m := 0) (proof _ _) fun _ => trivial) ?_
  omega
theorem row_small {ρ : Row} (h : ρ ∈ rows) : ρ.N ≤ 20 ∧ ρ.K ≤ 375 := by revert ρ; decide

variable (hρ : Y.ρ ∈ rows) (φ : Form) (k : Public) (S : Finset (Party Y.ρ)) (p : Pool) (i : Party Y.ρ)
include hρ
theorem looks_reason (small : p.blocks < 2 ^ 16) (x : Request) : Looks (reason φ S p i x) 2400020 := by
  have N := row_small hρ
  have miss (made : Party Y.ρ → Above₅ Y Dig) (h : ∀ j, Looks (made j) 1) (c) : Looks (missed S p made c) 2400020 :=
    ((Looks.members N.1 h).map _).mono (by norm_num)
  have dp : Glaze.Game.depth Y.G p.blocks ≤ 25 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by
    have : p.blocks * Y.ρ.K ≤ 2 ^ 16 * 375 := Nat.mul_le_mul small.le N.2
    show p.blocks + p.blocks * Y.ρ.K ≤ _
    omega)
  cases x <;> unfold reason <;> (try dsimp only) <;> (repeat' split) <;> first | exact .pure _ _ | exact miss _ (fun _ => .look _) _ | skip
  refine ((Looks.members (n := 120001) N.1 fun j => ?_).map _).mono (by norm_num)
  unfold spoilt
  split
  · exact .pure _ _
  cases heard φ p.blocks _
  · exact .pure _ _
  · exact (Looks.look _).bind (n := 1) fun _ => (Looks.via (calls_check _ _ _ _ dp)).bind (m := 0) fun _ => .pure _ _
theorem looks_watched (x : Request) (y : Except Abort Bytes) : Looks (watched k S p x y) 60000 := by
  have N := row_small hρ
  unfold watched
  split <;> first | exact .pure _ _ | skip
  · exact ((Looks.look _).bind fun _ => (Looks.look _).bind fun _ => (Looks.look _).bind fun _ => .pure _ 0).mono (by norm_num)
  · exact (Looks.bind (n := 2) ((Looks.look _).bind fun _ => (Looks.look _).bind fun _ => .pure _ 0) fun _ =>
      (Looks.look _).bind fun _ => .pure _ 0).mono (by norm_num)
  · split
    swap; · exact .pure _ _
    refine ((Looks.each (n := 20 * 1 + (64 * 1 + 64 * 1)) fun a => ?_).bind fun _ => .pure _ 0).mono (by have := N.2; omega)
    refine (Looks.members N.1 fun j => ?_).bind fun _ => (Looks.each fun j => ?_).bind fun _ => (Looks.each fun j => ?_).map _
    exacts [.look _, .look _, (Looks.look _).map _]
omit hρ in
theorem watched_blocks (x : Request) (y : Except Abort Bytes) : Common.Leaves (fun o => ∀ a ∈ o, a.blocks = p.blocks) (watched k S p x y) := by
  have of {e : Except Abort (Bytes × Pool)} (h : ∀ o q, e = .ok (o, q) → q.blocks = p.blocks) : ∀ a ∈ e.toOption.map (·.2), a.blocks = p.blocks := by
    rcases e with _ | ⟨o, q⟩
    · nofun
    · rintro _ ⟨⟩; exact h o q rfl
  unfold watched
  split
  · rintro _ ⟨⟩; rfl
  · exact of fun _ _ e => by obtain ⟨-, _, _, _, rfl⟩ := History.echo_inv e; rfl
  · exact of fun _ _ e => by obtain ⟨-, _, rfl⟩ := History.openLinks_inv e; rfl
  · exact of fun _ _ e => by obtain ⟨-, _, _, rfl⟩ := History.settle_inv e; rfl
  · rintro _ _ _ _ ⟨⟩; rfl
  · show ∀ a ∈ _, _
    split <;> rintro _ ⟨⟩; rfl
  · show ∀ a ∈ _, _
    split <;> rintro _ ⟨⟩; rfl
  · nofun
  · rintro _ ⟨⟩; rfl
  · rintro _ _ _ _ ⟨⟩; rfl
  · split
    · exact leaves_bind (leaves_true _) fun _ _ => by rintro _ ⟨⟩; rfl
    · nofun
  · show ∀ a ∈ _, _
    split <;> rintro _ ⟨⟩ <;> rfl
  · show ∀ a ∈ _, _
    intro a ha
    split_ifs at ha <;> cases ha <;> rfl
  · rintro _ ⟨⟩; rfl

/-- The noted pools have fewer than 2^16 blocks. -/
def Small (w : Watch Y) : Prop := ∀ i S, ∀ a ∈ w.pool i S, a.blocks < 2 ^ 16
omit hρ in
theorem Small.put {w : Watch Y} (h : Small w) (i S) {o : Option Pool} (e : ∀ a ∈ o, a.blocks < 2 ^ 16) : Small (w.put i S o) := fun j S' a ha => by
  unfold Watch.put at ha
  by_cases c : j = i
  · subst c
    by_cases d : S' = S
    · subst d; exact e a (by simpa using ha)
    · exact h j S' a (by simpa [d] using ha)
  · exact h j S' a (by simpa [c] using ha)
theorem listen_counts (y : Y.Point ⊕ Move Y) (w : Watch Y) (h : Small w) :
    Common.Law.Calls Sum.isLeft (listen φ k y w) (y.isLeft.toNat + 2 ^ 22 * y.isRight.toNat) ∧
    Common.Law.Calls Sum.isRight (listen φ k y w) y.isRight.toNat ∧ Common.Leaves (fun r => Small r.2) (listen φ k y w) := by
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, fun _ => h⟩
  swap
  · refine ⟨⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, fun r => ?_⟩
    show Small _
    dsimp only
    (repeat' split) <;> exact h
  by_cases hi : HasSigner i S
  swap
  · rw [show listen φ k (.inr (.send i S x)) w = pure (none, w) by unfold listen; dsimp only; rw [if_pos hi]]
    exact ⟨trivial, trivial, h⟩
  have after {rest : Option Bytes → Above₅ Y (Option (Except Abort Bytes) × Watch Y)} (l : ∀ y, Looks (rest y) (2 ^ 22))
      (s : ∀ y, Common.Leaves (fun r => Small r.2) (rest y)) (e : listen φ k (.inr (.send i S x)) w = call (R := Replies Y) (.inr (.send i S x)) >>= rest) :
      Common.Law.Calls Sum.isLeft (listen φ k (.inr (.send i S x)) w) (0 + 2 ^ 22 * 1) ∧
      Common.Law.Calls Sum.isRight (listen φ k (.inr (.send i S x)) w) 1 ∧ Common.Leaves (fun r => Small r.2) (listen φ k (.inr (.send i S x)) w) := by
    rw [e]; exact ⟨⟨Nat.zero_le _, fun y => (l y).1⟩, ⟨le_rfl, fun y => (l y).2⟩, s⟩
  by_cases hx : ∃ m, x = .start m
  · obtain ⟨m, rfl⟩ := hx
    refine after (fun _ => .pure _ _) (fun y => ?_) (listen_begun φ k hi m w)
    show Small (begun i S m w y).2
    unfold begun
    rcases eo : opening₁ S m with _ | ⟨id, B⟩ <;> dsimp only
    · exact h
    (repeat' split) <;> first | exact h | exact Small.put (w := Watch.took _ i id) h i S (by rintro _ ⟨⟩; exact (opening_some eo).1)
  refine after (fun y => ?_) (fun y => ?_) (listen_later φ k hi (by cases x <;> first | exact (hx ⟨_, rfl⟩).elim | exact Bool.false_ne_true) w) <;>
    unfold later <;> split <;> (try first | exact .pure _ _ | exact h) <;> rcases e : w.pool i S with _ | a <;> try first | exact .pure _ _ | exact h
  · refine (Looks.bind (n := 2400020) ?_ fun y => (looks_watched hρ k S a x y).bind fun _ => .pure _ 0).mono (by norm_num)
    cases y
    · exact (looks_reason hρ φ S a i (h i S a e) x).map _
    · exact .pure _ _
  · refine leaves_bind (leaves_true _) fun y _ => leaves_bind (watched_blocks k S a x y) fun o ho => ?_
    have := h.put i S (o := o) fun b hb => ho b hb ▸ h i S a e
    show Small _
    dsimp only
    split <;> exact this
theorem serve_counts (p : Prog (Y.Point ⊕ Move Y) (Tells Y) α) : ∀ q M w, Small w → Common.Law.Calls Sum.isLeft p q → Common.Law.Calls Sum.isRight p M →
    Common.Law.Calls Sum.isLeft (p.serve (listen φ k) w) (q + 2 ^ 22 * M) ∧ Common.Law.Calls Sum.isRight (p.serve (listen φ k) w) M := by
  have step {o : Y.Point ⊕ Move Y → Bool} {γ δ : Type} {p : Above₅ Y γ} {f : γ → Above₅ Y δ} {P : γ → Prop} {n m : ℕ} (h : Common.Law.Calls o p n)
      (l : Common.Leaves P p) (e : ∀ a, P a → Common.Law.Calls o (f a) m) : Common.Law.Calls o (p.bind f) (n + m) := by
    induction p generalizing n with
    | ret a => exact calls_mono (e a l) (Nat.le_add_left ..)
    | draw p c ih => exact fun b hb => ih b (h b hb) (l b)
    | ask x c ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => calls_mono (ih r (h.2 r) (l r)) (by have := h.1; omega)⟩
  induction p with
  | ret a => exact fun _ _ _ _ _ _ => ⟨trivial, trivial⟩
  | draw l c ih => exact fun q M w h a b => ⟨fun v hv => (ih v q M w h (a v hv) (b v hv)).1, fun v hv => (ih v q M w h (a v hv) (b v hv)).2⟩
  | ask x c ih =>
    intro q M w h a b
    obtain ⟨c1, c2, c3⟩ := listen_counts hρ φ k x w h
    refine ⟨calls_mono (step c1 c3 fun r hr => (ih r.1 _ _ r.2 hr (a.2 _) (b.2 _)).1) ?_,
      calls_mono (step c2 c3 fun r hr => (ih r.1 _ _ r.2 hr (a.2 _) (b.2 _)).2) (by have := b.1; omega)⟩
    have := a.1; have := b.1
    omega

end Refine.Glaze.Play
