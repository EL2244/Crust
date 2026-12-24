import Refine.Flat.Proof.Tape
import Aggregate.Circuit.Proof.Fidelity.BoolMap
import Aggregate.Flat.Proof.Grind
/-! # Steps of the listing that track steps of the model -/
noncomputable section
namespace Refine.Flat
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Reader Refine.Aggregate Soft
open Aggregate.Iop.Fields (K E2 E4 lam)
open Aggregate.Iop.Inner (point)

variable (g : Cell Srt → Val) {A B C D : Type}

/-- From each state with P, the step a tracks the model's step m, and Q holds after it. -/
def Tr (P Q : Tx → Prop) (R : A → B → Prop) (a : Soft Tx A) (m : Act B) : Prop :=
  ∀ t, P t → Tracks (fun s t' => s = t' ∧ Q t') R (a t) (m.on g t)
/-- New words wait for a call, or a run of draws is open. -/
def Fr (t : Tx) : Prop := t.link.fresh
@[inherit_doc Fr]
def Op (t : Tx) : Prop := ¬ t.link.fresh
@[inherit_doc Fr]
def Any (_ : Tx) : Prop := True
/-- The step refuses from each state. -/
def Refuses {σ : Type} (a : Soft σ A) : Prop := ∀ s, a s = none

variable {g} {P P' Q Q' : Tx → Prop} {R : A → B → Prop} {R' : C → D → Prop} {a : Soft Tx A} {m : Act B}

theorem Tr.bind {k : A → Soft Tx C} {k' : B → Act D} (h : Tr g P Q R a m)
    (hk : ∀ x y, R x y → Tr g Q Q' R' (k x) (k' y)) : Tr g P Q' R' (a >>= k) (m >>= k') := fun t ht => by
  rw [Act.on_bind]
  exact (h t ht).bind (k' := fun y t => (k' y).on g t) fun x y s t' hr hs => by
    obtain ⟨rfl, hq⟩ := hs
    exact hk x y hr s hq
theorem Tr.pure {x : A} {y : B} (h : R x y) (hq : ∀ t, P t → Q t) : Tr g P Q R (pure x) (pure y) :=
  fun t ht => Tracks.pure h ⟨rfl, hq t ht⟩
theorem Tr.pre (h : Tr g P Q R a m) (hp : ∀ t, P' t → P t) : Tr g P' Q R a m := fun t ht => h t (hp t ht)
theorem Tr.any (h : Tr g Any Q R a m) : Tr g P Q R a m := h.pre fun _ _ => trivial
theorem Tr.mono {R₂ : A → B → Prop} (h : Tr g P Q R a m) (hr : ∀ x y, R x y → R₂ x y) (hq : ∀ t, Q t → Q' t) :
    Tr g P Q' R₂ a m := fun t ht => (h t ht).mono hr fun _ _ e => ⟨e.1, hq _ e.2⟩
theorem Tr.congr {m' : Act B} (h : Tr g P Q R a m) (e : ∀ t, P t → m'.on g t = m.on g t) : Tr g P Q R a m' :=
  fun t ht => e t ht ▸ h t ht
theorem Tr.left {a' : Soft Tx A} (h : Tr g P Q R a m) (e : a' = a) : Tr g P Q R a' m := e ▸ h
theorem Tr.refuse (h : Refuses a) : Tr g P Q R a (refuse : Act B) := fun t _ => by
  rw [h t]; exact Tracks.none
/-- A test that both sides make here. -/
theorem Tr.need {p q : Prop} {k : Unit → Soft Tx A} {k' : Unit → Act B} (e : p ↔ q) (h : q → Tr g P Q R (k ()) (k' ())) :
    Tr g P Q R (Soft.need p >>= k) (Aggregate.Reader.need q >>= k') := by
  by_cases hq : q
  · rw [need_pos (e.2 hq), pure_bind, Aggregate.Reader.need, if_pos hq, pure_bind]; exact h hq
  · rw [Aggregate.Reader.need, if_neg hq, refuse_bind]
    exact Tr.refuse fun s => by rw [Soft.need_bind, if_neg fun hp => hq (e.1 hp)]
/-- A test that the model makes here and the listing later. -/
theorem Tr.defer {q : Prop} {k' : Unit → Act B} (h : q → Tr g P Q R a (k' ())) (h' : ¬ q → Refuses a) :
    Tr g P Q R a (Aggregate.Reader.need q >>= k') := by
  by_cases hq : q
  · rw [Aggregate.Reader.need, if_pos hq, pure_bind]; exact h hq
  · rw [Aggregate.Reader.need, if_neg hq, refuse_bind]; exact Tr.refuse (h' hq)
theorem Refuses.right {σ : Type} {a : Soft σ A} {k : A → Soft σ C} (h : ∀ x, Refuses (k x)) : Refuses (a >>= k) := fun s => by
  rw [Soft.bind_apply]
  cases a s with
  | none => rfl
  | some x => rw [Option.bind_some, h]; rfl
theorem Refuses.need {σ : Type} {p : Prop} (h : ¬ p) : Refuses (Soft.need p : Soft σ Unit) := need_neg h

theorem Tr.lift (h : ∀ t x t', P t → m.on g t = some (x, t') → Q t') : Tr g P Q Eq (lifted g m) m := fun t ht => by
  unfold lifted
  cases e : m.on g t with
  | none => exact Tracks.none
  | some y => exact ⟨y.1, y.2, False, rfl, id, rfl, rfl, h t y.1 y.2 ht e⟩
theorem Tr.lift_any : Tr g P Any Eq (lifted g m) m := Tr.lift fun _ _ _ _ _ => trivial

/-! ## Words -/

theorem op_word {t t' : Tx} {x : Word} (e : Ref.word.on g t = some (x, t')) : Op t' := by
  by_cases h : t.link.fresh
  · rw [on_word_fresh h] at e; cases e; exact not_fresh_drew _ _ _
  · by_cases hr : t.link.read < 110
    · rw [on_word_open h hr] at e; cases e; exact h
    · rw [Act.on, Ref.word, if_neg h, if_neg hr] at e; cases e
theorem op_times : ∀ (n : ℕ) {t t' : Tx} {x : List Word}, (Op t ∨ 1 ≤ n) → (times Ref.word n).on g t = some (x, t') →
    Op t'
  | 0, _, _, _, h, e => by cases e; exact h.resolve_right (by omega)
  | n + 1, t, _, _, _, e => by
    rw [times, Act.on_bind] at e
    obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 e
    rw [Act.on_bind] at e
    obtain ⟨z, hz, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    exact op_word hz
theorem op_grind {gv : ℕ} (hg : gv ≠ 0) {t t' : Tx} {x : Unit} (e : (Ref.grind gv).on g t = some (x, t')) : Op t' := by
  rw [on_grind hg] at e
  split at e
  · cases e; exact not_fresh_drew _ _ _
  · cases e

/-- The words that give the value y of the reading d. -/
def ReadBy {M : Type} (d : Decode M) (w : List Word) (y : M) : Prop := y = rd d (pt w)

theorem Tr.via {M : Type} {s : ℕ → Act (List Word)} {d : Decode M} {a : Soft Tx (List Word)} {m₀ : Act Unit}
    (h : Tr g P Q Eq a (m₀ >>= fun _ => s d.w)) : Tr g P Q (ReadBy d) a (m₀ >>= fun _ => via s d) := by
  have := h.bind (k := Pure.pure) (k' := fun w => Pure.pure (rd d (pt w))) (R' := ReadBy d) (Q' := Q)
    fun x y e => Tr.pure (e ▸ rfl) fun _ h => h
  simpa only [bind_pure, bind_assoc, Refine.Aggregate.via] using this
theorem tr_words {M : Type} (d : Decode M) {n : ℕ} (hn : n = d.w) (h1 : 1 ≤ d.w) :
    Tr g P Fr (ReadBy d) ((tapeOne g).words n) (recv d) := by
  subst hn
  have h : Tr g P Fr Eq (lifted g (Ref.words d.w)) (Pure.pure () >>= fun _ => Ref.words d.w) := by
    rw [pure_bind]
    refine Tr.lift fun t x t' _ e => ?_
    rw [on_words] at e
    split at e
    · cases e; exact fresh_took h1 ‹_›
    · cases e
  have := h.via
  rwa [pure_bind, ← recv_eq] at this
theorem tr_bare {M : Type} (d : Decode M) {n : ℕ} (hn : n = d.w) (h1 : ∀ t, P t → Op t ∨ 1 ≤ d.w) :
    Tr g P Op (ReadBy d) ((tapeOne g).bare n) (pull d) := by
  subst hn
  have h : Tr g P Op Eq (lifted g (times Ref.word d.w)) (Pure.pure () >>= fun _ => times Ref.word d.w) := by
    rw [pure_bind]
    exact Tr.lift fun t x t' ht e => op_times _ (h1 t ht) e
  have := h.via
  rwa [pure_bind] at this
theorem tr_grind {gv : ℕ} (hg : gv ≠ 0) : Tr g P Op (fun _ _ => True) (lifted g (Ref.grind gv)) (Ref.grind gv) :=
  (Tr.lift fun _ _ _ _ e => op_grind hg e).mono (fun _ _ _ => trivial) fun _ h => h
theorem tr_owed : Tr g P Op (fun _ _ => True) (owed g) (Ref.grind 16) := fun t _ => by
  rw [on_grind (by norm_num), owed]
  by_cases hs : t.short 16
  · rw [if_pos hs, if_neg fun h => h.1 hs]
    intro x s m e; cases e; trivial
  · rw [if_neg hs]
    split
    · exact ⟨_, _, _, rfl, not_not.2 (‹_ ∧ _›).2, trivial, rfl, not_fresh_drew _ _ _⟩
    · rename_i hn
      intro x s m e; cases e; exact fun hp => hn ⟨hs, hp⟩
theorem tr_coin_open {M : Type} (d : Decode M) {n : ℕ} (hn : n = d.w) : Tr g Op Op (ReadBy d) (coined g n) (pull d) :=
  fun t ht => by
    rw [coined, if_neg ht]
    exact tr_bare d hn (fun _ h => .inl h) t ht
theorem tr_coin_fresh {M : Type} (d : Decode M) {n : ℕ} (hn : n = d.w) :
    Tr g Fr Op (ReadBy d) (coined g n) (Ref.grind 16 >>= fun _ => pull d) := fun t ht => by
  have e : coined g n t = (owed g >>= fun _ => lifted g (times Ref.word n)) t := if_pos ht
  rw [e]
  exact (tr_owed.bind fun _ _ _ => tr_bare d hn fun _ h => .inl h) t ht

theorem Tr.passes (h : Tr g Any Q R a m) (t : Tx) : a.Passes t ↔ (m.on g t).isSome := (h t trivial).passes
theorem Tr.congr' {m' : Act B} (h : Tr g P Q R a m) (e : m' = m) : Tr g P Q R a m' := e ▸ h

/-! ## Elements -/

/-- The embedding of the field of coins. -/
def up : E2 →ₐ[K] E4 := IsScalarTower.toAlgHom K E2 E4
theorem up_eq (z : E2) : algebraMap E2 E4 z = up z := rfl
/-- A point of coins, embedded. -/
def ups (p : ℕ → E2) : ℕ → E4 := fun k => up (p k)
theorem up_inj {x y : E2} : up x = up y ↔ x = y := (algebraMap E2 E4).injective.eq_iff
theorem ups_zero : ups 0 = 0 := funext fun _ => map_zero up
theorem ups_update (p : ℕ → E2) (k : ℕ) (x : E2) : ups (Function.update p k x) = Function.update (ups p) k (up x) :=
  Function.comp_update up p k x
/-- The map lam, with its value embedded. -/
def upLam (ρ : E2) : E4 → E4 := fun x => up (lam ρ x)

theorem Tr.value {M : Type} {d : Decode M} {a : Soft Tx (List Word)} {m : Act M} {f : List Word → A} {R : A → M → Prop}
    (h : Tr g P Q (ReadBy d) a m) (hf : ∀ w, R (f w) (rd d (pt w))) : Tr g P Q R (a >>= fun w => Pure.pure (f w)) m := by
  have := h.bind (k := fun w => Pure.pure (f w)) (k' := Pure.pure) (R' := R) (Q' := Q)
    fun x y e => Tr.pure (e ▸ hf x) fun _ h => h
  rwa [bind_pure] at this
theorem wordsAt_eq (w : List Word) (a i : ℕ) : wordsAt w a i = pt w (a + i) := rfl

theorem tr_readE : Tr g P Fr (fun x y => x = up y) (tapeOne g).readE (recv (Decode.elem e2)) :=
  Tr.value (d := Decode.elem e2) (tr_words _ rfl (by decide)) fun _ => rfl
/-- Elements in turn, under any reading d that takes them in this order. -/
theorem tr_readEs {M : Type} (d : Decode M) {n : ℕ} (hn : 2 * n = d.w) (h1 : 1 ≤ n) {R : (ℕ → E4) → M → Prop}
    (hR : ∀ (f : ℕ → Word), R (fun i => if i < n then up (e2 (f (2 * i), f (2 * i + 1))) else 0) (rd d f)) :
    Tr g P Fr R ((tapeOne g).readEs n) (recv d) :=
  (tr_words d hn (by omega)).value fun w => hR (pt w)
theorem ups_point {n : ℕ} (v : Fin n → E2) (f : ℕ → E2) (h : ∀ i : Fin n, v i = f i) :
    (fun i => if i < n then up (f i) else 0) = ups (point v) := funext fun i => by
  unfold ups point
  split
  · rw [h]
  · rw [map_zero]
theorem tr_reads {n : ℕ} (h1 : 1 ≤ n) :
    Tr g P Fr (fun x y => x = ups (point y)) ((tapeOne g).readEs n) (recv (reads e2 n)) :=
  tr_readEs _ (w_reads n).symm h1 fun f => ups_point _ (fun i => e2 (f (2 * i), f (2 * i + 1))) (rd_reads f n)
theorem tr_list {n : ℕ} (h1 : 1 ≤ n) :
    Tr g P Fr (fun x y => x = ups (point y)) ((tapeOne g).readList n) (recv (list e2 n)) :=
  (tr_words _ (w_list n).symm (by rw [w_list]; omega)).value fun w => by
    refine ups_point _ (fun i => e2 (pt w (0 * n + i), pt w (1 * n + i))) fun i => ?_
    rw [rd_list, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
theorem rd_whole (f : ℕ → Word) : rd (map quad e4) f = e4 fun i => f i := by
  rw [rd_map]; exact congrArg e4 (funext fun j => rd_quad f j)
theorem tr_wholes {n : ℕ} (h1 : 1 ≤ n) :
    Tr g P Fr (fun x y => x = point y) ((tapeOne g).readWholes n) (recv (Decode.pi n (map quad e4))) :=
  (tr_words _ (Nat.mul_comm _ _) (show 1 ≤ n * 4 by omega)).value fun w => funext fun i => by
    unfold point
    split
    · show e4 (fun j => pt w (4 * i + j)) = rd (map quad e4) fun j => pt w (i * 4 + j)
      rw [rd_whole, Nat.mul_comm]
    · rfl
theorem tr_whole : Tr g P Fr (fun x y => x 0 = y) ((tapeOne g).readWholes 1) (recv (map quad e4)) :=
  (tr_words _ rfl (by decide)).value fun w => by rw [rd_whole]; rfl

theorem tr_drawE : Tr g Op Op (fun x y => x = up y) (tapeOne g).drawE (pull (Decode.elem e2)) := by
  unfold Tape.drawE
  exact Tr.value (d := Decode.elem e2) (tr_coin_open _ rfl) fun _ => rfl
theorem tr_drawE_fresh :
    Tr g Fr Op (fun x y => x = up y) (tapeOne g).drawE (Ref.grind 16 >>= fun _ => pull (Decode.elem e2)) := by
  unfold Tape.drawE
  exact Tr.value (d := Decode.elem e2) (tr_coin_fresh _ rfl) fun _ => rfl
theorem tr_drawWhole : Tr g Op Op Eq (tapeOne g).drawWhole (pull (map quad e4)) :=
  (tr_coin_open _ rfl).value fun w => by rw [rd_whole]; rfl
theorem tr_drawMap : Tr g Op Op (fun x y => x = upLam y) (tapeOne g).drawMap (pull (Decode.elem e2)) :=
  Tr.value (d := Decode.elem e2) (f := fun w => upLam (e2 (w.getD 0 0, w.getD 1 0))) (tr_coin_open _ rfl) fun _ => rfl

/-! ## Runs of equal steps -/

theorem tr_times [Zero A] [Zero B] {f : B → A} (h0 : f 0 = 0) {a : Soft Tx A} {m : Act B} {m₀ : Act Unit} {n₀ : ℕ}
    (h : Tr g Op Op (fun x y => x = f y) a m)
    (first : Tr g P Op (fun x l => l.length = n₀ ∧ x = fun i => f (l.getD i 0)) (many a n₀) (m₀ >>= fun _ => times m n₀)) :
    ∀ n, Tr g P Op (fun x l => l.length = n₀ + n ∧ x = fun i => f (l.getD i 0)) (many a (n₀ + n))
      (m₀ >>= fun _ => times m (n₀ + n))
  | 0 => first
  | n + 1 => by
    rw [← Nat.add_assoc, many]
    simp only [times, ← bind_assoc m₀]
    refine (tr_times h0 h first n).bind fun x l e => h.bind fun y z e' => Tr.pure ⟨by simp [e.1], ?_⟩ fun _ h => h
    rw [e.2, e', ← e.1]
    funext i
    by_cases hi : i = l.length
    · subst hi; simp
    · rw [Function.update_of_ne hi]
      rcases Nat.lt_or_gt_of_ne hi with hi | hi
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [List.getD_eq_default _ _ hi.le, List.getD_eq_default _ _ (by simp; omega)]
theorem Tr.pointed [Zero A] [Zero B] {f : B → A} {n : ℕ} {a : Soft Tx (ℕ → A)} {m₀ : Act Unit} {d : Decode B}
    (h : Tr g P Q (fun x l => l.length = n ∧ x = fun i => f (l.getD i 0)) a (m₀ >>= fun _ => times (pull d) n)) :
    Tr g P Q (fun x y => x = fun i => f (point y i)) a (m₀ >>= fun _ => pull (Decode.pi n d)) := by
  have := h.bind (k := Pure.pure) (k' := fun l => Pure.pure fun i : Fin n => l.getD i 0) (Q' := Q)
    (R' := fun x y => x = fun i => f (point y i)) fun x l e => Tr.pure (by
      rw [e.2]
      funext i
      unfold point
      split
      · rfl
      · rw [List.getD_eq_default _ _ (by omega)]) fun _ h => h
  simpa only [bind_pure, bind_assoc, pull_pi n d 0] using this
theorem tr_many [Zero A] [Zero B] {f : B → A} (h0 : f 0 = 0) {a : Soft Tx A} {d : Decode B}
    (h : Tr g Op Op (fun x y => x = f y) a (pull d)) (n : ℕ) :
    Tr g Op Op (fun x y => x = fun i => f (point y i)) (many a n) (pull (Decode.pi n d)) := by
  have := tr_times (P := Op) (m₀ := Pure.pure ()) (n₀ := 0) h0 h (by
    rw [pure_bind]; exact Tr.pure ⟨rfl, funext fun _ => h0.symm⟩ fun _ h => h) n
  rw [Nat.zero_add] at this
  simpa only [pure_bind] using this.pointed
theorem tr_drawEs (n : ℕ) : Tr g Op Op (fun x y => x = ups (point y)) (many (tapeOne g).drawE n) (pull (reads e2 n)) :=
  tr_many (map_zero up) tr_drawE n
theorem tr_drawEs_fresh {n : ℕ} (h1 : 1 ≤ n) : Tr g Fr Op (fun x y => x = ups (point y)) (many (tapeOne g).drawE n)
    (Ref.grind 16 >>= fun _ => pull (reads e2 n)) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = 1 + k := ⟨n - 1, by omega⟩
  refine (tr_times (f := up) (map_zero up) tr_drawE ?_ n).pointed
  simp only [many, pure_bind, times_one, ← bind_assoc (Ref.grind 16)]
  refine tr_drawE_fresh.bind fun x y e => Tr.pure ⟨rfl, funext fun i => ?_⟩ fun _ h => h
  rcases i with _ | i <;> simp [e]

attribute [irreducible] Tr

end Refine.Flat
