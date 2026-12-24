import Refine.GlazeNamed.Statement.Watched
import Refine.GlazeNamed.Proof.Carried.Replies
import Refine.GlazeNamed.Proof.Carried.Rounds
import Refine.GlazeNamed.Proof.Carried.Early
import Common.Hops.Proof.Basic
/-! # Values of programs on a table, and shadows of pools -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Common.Hop (calls_add calls_le calls_each calls_via)
open Common.Law (calls_mono)
variable {Y : Setup} {g : Y.Tables} {α β : Type} {S : Finset (Party Y.ρ)}

/-- The value of a program that calls oracles alone, on the tables g. -/
def Yields (g : Y.Tables) : Above₅ Y α → α → Prop
  | .ret a, v => a = v
  | .ask (.inl z) k, v => Yields g (k (g z)) v
  | _, _ => False
theorem Yields.bind {p : Above₅ Y α} {f : α → Above₅ Y β} {a v} (h : Yields g p a) (k : Yields g (f a) v) : Yields g (p >>= f) v := by
  induction p with
  | ret x => cases h; exact k
  | draw => exact h.elim
  | ask x c ih =>
    rcases x with z | m
    · exact ih _ h
    · exact h.elim
theorem Yields.map {p : Above₅ Y α} {f : α → β} {a v} (h : Yields g p a) (e : f a = v) : Yields g (f <$> p) v := h.bind e
theorem Yields.look (z : Y.Point) : Yields g (look z) (g z) := rfl
theorem Yields.each : ∀ {n} {f : Fin n → Above₅ Y α} (v : Fin n → α), (∀ j, Yields g (f j) (v j)) → Yields g (Common.each n f) v
  | 0, _, _, _ => funext fun j => j.elim0
  | _ + 1, _, v, h => (h 0).bind ((Yields.each (fun j => v j.succ) fun j => h j.succ).bind (Fin.cons_self_tail v))
theorem Yields.members {d : α} {f : Party Y.ρ → Above₅ Y α} (v : Party Y.ρ → α) (h : ∀ j ∈ S, Yields g (f j) (v j)) :
    Yields g (forMembers (Γ := Y.G) S d f) fun j => if j ∈ S then v j else d :=
  Yields.each _ fun j => by split <;> [exact h j ‹_›; exact rfl]
theorem Yields.pure (a : α) : Yields g (pure a) a := rfl
theorem Yields.of_eq {a b : α} (h : a = b) : Yields g (Pure.pure a) b := h
theorem Yields.next {p : Above₅ Y α} {f : α → Above₅ Y β} {v} (a : α) (h : Yields g p a) (k : Yields g (f a) v) : Yields g (p >>= f) v := h.bind k
theorem Yields.over {p : Above₅ Y α} {f : α → β} {v} (a : α) (h : Yields g p a) (e : f a = v) : Yields g (f <$> p) v := h.map e
theorem Yields.argued {p : Code₃ Y.G α} (h : Common.NoDraw p) {a} (e : fixed (argued g) p = .pure a) : Yields g (p.via look₃) a := by
  induction p with
  | ret b => exact ((PMF.mem_support_pure_iff _ _).1 (e ▸ (PMF.mem_support_pure_iff b b).2 rfl : b ∈ (PMF.pure a).support))
  | draw p c ih => exact h.elim
  | ask x c ih => exact ih _ (h _) e
theorem Yields.unique {p : Above₅ Y α} {a b} (h : Yields g p a) (h' : Yields g p b) : a = b := by
  induction p with
  | ret x => exact h.symm.trans h'
  | draw => exact h.elim
  | ask x k ih =>
    rcases x with z | m
    · exact ih _ h h'
    · exact h.elim
theorem law_bind {Q σ : Type} {A : Q → Type} (h : (x : Q) → σ → PMF (A x × σ)) (p : Prog Q A α) (f : α → Prog Q A β) (s : σ) :
    lawWith h (p >>= f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_bind (a, s) fun r => lawWith h (f r.1) r.2).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b s)).trans (PMF.bind_bind _ _ _).symm
  | ask x k ih => exact (congrArg (h x s).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind _ _ _).symm
theorem Yields.law (K : Funs Y) (g : Y.Tables) (dealt) {p : Above₅ Y α} {v} (h : Yields g p v) (s : Hosted Y) :
    lawWith (host K g dealt) p s = .pure (v, s) := by
  induction p with
  | ret a => cases h; rfl
  | draw => exact h.elim
  | ask x k ih =>
    rcases x with z | m
    · exact (PMF.pure_bind _ _).trans (ih _ h)
    · exact h.elim

theorem cut_str {n} (x : Fin n → Fin 256) : cut n (str x) = x := funext fun e => by simp [cut, str]
theorem cut_app {n} (x : Fin n → Fin 256) (r : Bytes) : cut n (str x ++ r) = x := funext fun e => by
  rw [cut, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by simp)]; simp [str]
theorem at_idx {j : Party Y.ρ} (hj : j ∈ S) : At (G := Y.G) S ((across (G := Y.G) S (·.val)).idxOf j.val) j := by
  have : j.val ∈ across (G := Y.G) S (·.val) := mem_across.2 ⟨j, hj, rfl⟩
  refine at_of_val (by rw [← across_length (G := Y.G) (S := S) (·.val)]; exact List.idxOf_lt_length_iff.2 this) ?_
  rw [getElem!_pos (across (G := Y.G) S (·.val)) _ (List.idxOf_lt_length_iff.2 this), List.getElem_idxOf]
theorem placeIn_across [Inhabited α] {a : Pool} (e : a.set = across (G := Y.G) S (·.val)) {j} (hj : j ∈ S) (f : Party Y.ρ → α) :
    placeIn a (across (G := Y.G) S f) j = f j := by rw [placeIn, e, (at_idx hj).get]

/-! ## Shadows -/
def SameToss (a b : Toss) : Prop := a.seed = b.seed ∧ a.lambda = b.lambda
/-- The toss that a link holds. -/
def tossIn : Link → Option Toss
  | .tossed t | .opened t | .committed t .. | .settling t _ => some t
  | _ => none
def SameBound (a b : Bound) : Prop := a.content = b.content ∧ a.mu = b.mu ∧ a.sums = b.sums ∧
  a.picks.map (·.map (·.c)) = b.picks.map (·.map (·.c))
/-- Nothing is asked where the second block is not bound or proved. -/
def SameBlock : Block → Block → Prop
  | .bound _ a, .bound _ b => SameBound a b
  | .proved _ _ a k s, .proved _ _ b k' s' => SameBound a b ∧ k = k' ∧ s = s'
  | _, .bound .. | _, .proved .. => False
  | _, _ => True
/-- The pool a has the public values of the pool b. -/
structure Shadows (a b : Pool) : Prop where
  named : a.id = b.id ∧ a.set = b.set ∧ a.place = b.place ∧ a.blocks = b.blocks
  lines : b.link = .echoed → a.roots = b.roots ∧ a.tossCommits = b.tossCommits
  link : ∀ t ∈ tossIn b.link, ∃ t' ∈ a.toss, SameToss t' t
  toss : ∀ t ∈ b.toss, ∃ t' ∈ a.toss, SameToss t' t
  state : a.state.length = b.state.length ∧ ∀ n : ℕ, SameBlock a.state[n]! b.state[n]!
structure Watches (w : Watch Y) (s : Hosted Y) : Prop where
  pools : ∀ i a, HasSigner i a → ∀ p ∈ (s.signers i a).pool, ∃ x ∈ w.pool i a, Shadows x p
  file : ∀ i a, HasSigner i a → w.file i a = s.file i a
  files : ∀ i ∉ Y.C, w.files i = s.files i
theorem Watches.first : Watches (Y := Y) {} {} := ⟨fun _ _ _ => nofun, fun _ _ _ => rfl, fun _ _ => rfl⟩
theorem Watches.order {w : Watch Y} {s} (h : Watches w s) {i a} (hi : HasSigner i a) : w.order i a = a.order 0 (s.file i a) := by
  rw [Watch.order, h.file i a hi]
/-- The state of the host is one that the game behind the front mirrors. -/
def Mirrored (K : Funs Y) (g : Y.Tables) (pub : Public × Pair) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) (s : Hosted Y) : Prop := ∃ t c, Sim K g pub dealt s t c
theorem Coupled.keeps {K : Calls Y} {pub dealt y} (h : Coupled K g pub dealt y) {s} (m : Mirrored K.toFuns g pub dealt s) {r}
    (hr : r ∈ (host K g dealt y s).support) : Mirrored K.toFuns g pub dealt r.2 := by
  obtain ⟨t, c, m⟩ := m
  obtain ⟨p, e, -, hp⟩ := h s t c m
  rw [e] at hr
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨_, _, hp a ha⟩
theorem Shadows.names {a p : Pool} (h : Shadows a p) (x y) : a.names x y = p.names x y := by
  rw [Pool.names, Pool.names, h.named.1, h.named.2.2.2]
theorem SameBound.picks {a b : Bound} (h : SameBound a b) (n : ℕ) : a.picks[n]!.map (·.c) = b.picks[n]!.map (·.c) := by
  have := congrArg (·[n]?) h.2.2.2
  simp only [List.getElem?_map] at this
  simp only [List.getElem!_eq_getElem?_getD]
  revert this
  cases a.picks[n]? <;> cases b.picks[n]? <;> simp
theorem SameBound.nil {a b : Bound} (h : SameBound a b) : a.picks = [] ↔ b.picks = [] := by
  have := congrArg List.length h.2.2.2
  simp only [List.length_map] at this
  rw [← List.length_eq_zero_iff, this, List.length_eq_zero_iff]
/-- The pool of a signer is live in the game, under an order that is the host's but for the count of blocks. -/
theorem Sim.living {K : Funs Y} {pub dealt} {s : Hosted Y} {t c} (h : Sim K g pub dealt s t c) {i a} (hi : HasSigner i a) {p}
    (hp : p ∈ (s.signers i a).pool) : ∃ id B hd r m, Live g (K.X g (a.order 0 (s.file i a))).H i a.1 B t (c.state i) id hd r m p ∧ r.set = a.1 ∧
      r.order = B ∧ hd.order = B ∧ B.size < 2 ^ 16 ∧ a.order 0 (s.file i a) = { B with blocks := 0 } := by
  have P := (h.signers i a hi).2
  rw [Pooled] at P
  split at P
  · rw [P] at hp; cases hp
  · rename_i e
    obtain ⟨hd, r, m, -, -, -, -, -, a6, a7, -, a9, -, a11, -, -, -, z⟩ := P
    rw [show (s.signers i a).pool = _ from hp] at z
    exact ⟨_, _, hd, r, m, z, a6, a9, a7, a11, (h.order hi e).1⟩

/-! ## Counts -/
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
theorem Looks.members {d : α} {f : Party Y.ρ → Above₅ Y α} {n} (hN : Y.ρ.N ≤ 25) (h : ∀ j, Looks (f j) n) :
    Looks (forMembers (Γ := Y.G) S d f) (25 * n) :=
  (Looks.each fun j => by split <;> [exact h j; exact .pure _ _]).mono (Nat.mul_le_mul_right _ hN)
theorem Looks.via {p : Code₃ Y.G α} {n} (h : Common.Law.Calls (fun _ => true) p n) : Looks (p.via (look₃ (Y := Y))) n :=
  ⟨by simpa using calls_via (k := 1) h fun z => (Looks.look _).1, by simpa using calls_via (k := 0) h fun z => (Looks.look _).2⟩
theorem row_small {ρ : Row} (h : ρ ∈ rows) : ρ.N ≤ 25 ∧ ρ.K ≤ 388 := by revert ρ; decide

end Refine.Glaze.Play
