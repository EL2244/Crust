import Stateless.Steps.Proof.Realizes.Lock.Rounds
import Stateless.Steps.Proof.Realizes.Lock.Rules
import Stateless.Steps.Proof.Realizes.Reads
import Stateless.Proof.Sessions.Defs
/-! # Two runs in step: what stays true

Facts on places, sessions with no message and shapes of messages; what a later state keeps; and what a view fixes. -/
noncomputable section
namespace Stateless.Steps
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Nunatak.Engine.Tools (Extends)
open Stateless.Sessions (Index Item Poly Tag Pieces Book label FactsHold Takes Cookies)

/-! ## Sessions with no message -/
namespace Sess
variable (s : Sess)
@[simp] theorem blank_blank : s.blank.blank = s.blank := rfl
@[simp] theorem blank_kind : s.blank.kind = s.kind := rfl
@[simp] theorem blank_plan : s.blank.plan = s.plan := rfl
@[simp] theorem blank_D : s.blank.S.D = s.S.D := rfl
@[simp] theorem blank_E₁ : s.blank.S.E₁ = s.S.E₁ := rfl
@[simp] theorem blank_E₂ : s.blank.S.E₂ = s.S.E₂ := rfl
@[simp] theorem blank_items : s.blank.S.items = s.S.items := rfl
@[simp] theorem blank_lists : s.blank.S.Lists = s.S.Lists := rfl
@[simp] theorem blank_distinct : s.blank.S.Distinct = s.S.Distinct := rfl
@[simp] theorem blank_C : s.blank.C = s.C := rfl
@[simp] theorem blank_list : s.blank.list = s.list := rfl
@[simp] theorem blank_party : s.blank.party = s.party := rfl
@[simp] theorem blank_width : s.blank.width = s.width := rfl
@[simp] theorem blank_header : s.blank.header = s.header := rfl
@[simp] theorem blank_due : s.blank.Due = s.Due := rfl
@[simp] theorem blank_last : s.blank.last = s.last := rfl
@[simp] theorem blank_item : s.blank.item = s.item := rfl
@[simp] theorem blank_uses : s.blank.Uses = s.Uses := rfl
@[simp] theorem blank_slots : s.blank.slots = s.slots := rfl
@[simp] theorem blank_valid : s.blank.Valid = s.Valid := rfl
@[simp] theorem blank_facts (J : Party) (C : Cookies) (l : Dig) : FactsHold J C l s.blank.S = FactsHold J C l s.S := rfl
@[simp] theorem blank_shape {P : Setup} : shape (P := P) s.blank = shape s := rfl
@[simp] theorem blank_topsOf : topsOf s.blank = topsOf s := rfl
@[simp] theorem blank_tables : tables s.blank = tables s := rfl
@[simp] theorem blank_pieceIndex (A : Mat) : pieceIndex A s.blank = pieceIndex A s := rfl
@[simp] theorem blank_publicPart (A : Mat) : publicPart A s.blank = publicPart A s := rfl

/-! ## Places -/
@[simp] theorem party_zero : s.party 0 = s.S.D := rfl
@[simp] theorem party_one : s.party 1 = s.S.E₁ := rfl
@[simp] theorem party_two : s.party 2 = s.S.E₂ := rfl
variable {s} {n : ℕ} {x y : Place}
theorem party_inj (h : s.S.Distinct) : Injective s.party := by
  obtain ⟨a, b, c⟩ := h
  intro x y e
  fin_cases x <;> fin_cases y <;> simp_all [party, eq_comm]
theorem Valid.party_inj (h : s.Valid) : Injective s.party := Sess.party_inj h.1
theorem Due.ne (h : s.Due n x y) : x ≠ y := h.1
theorem not_due_self : ¬ s.Due n x x := fun h => h.1 rfl
theorem due_low (hn : n ≤ s.C.E) : s.Due n x y ↔ (x = 0 ∧ y = 2) ∨ (1 ≤ n ∧ x ≠ 0 ∧ y = across x) := by
  simp only [Sess.Due, if_pos hn]
  by_cases h : 1 ≤ n <;> simp only [h] <;> revert x y <;> decide
theorem due_one : s.Due (s.C.E + 1) x y ↔ x ≠ y := by simp [Sess.Due]
theorem due_two : s.Due (s.C.E + 2) x y ↔ x ≠ y ∧ y ≠ 0 := by simp [Sess.Due]
theorem due_three : s.Due (s.C.E + 3) x y ↔ x ≠ 0 ∧ y = across x := by
  simp only [Sess.Due, show ¬ s.C.E + 3 ≤ s.C.E by omega, Nat.add_left_cancel_iff, if_false, if_true, Nat.reduceEqDiff]
  revert x y; decide
theorem due_late (hn : s.C.E + 4 ≤ n) : s.Due n x y ↔
    s.kind = .attempts ∧ ((n = s.C.E + 5 ∧ x = 1 ∧ y = 2) ∨ ((n = s.C.E + 4 ∨ n = s.C.E + 6) ∧ x = 2 ∧ y = 1)) := by
  simp only [Sess.Due, show ¬ n ≤ s.C.E by omega, show n ≠ s.C.E + 1 by omega, show n ≠ s.C.E + 2 by omega,
    show n ≠ s.C.E + 3 by omega, if_false]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rcases h.2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> decide
end Sess

namespace Ops
variable {P : Setup}
theorem place_three (y : Place) : y = 0 ∨ y = 1 ∨ y = 2 := by revert y; decide
@[simp] theorem across_one : across 1 = 2 := rfl
@[simp] theorem across_two : across 2 = 1 := rfl
theorem across_ne_zero (y : Place) : across y ≠ 0 := by revert y; decide
theorem across_ne (y : Place) : across y ≠ y := by revert y; decide
theorem across_across {y : Place} (h : y ≠ 0) : across (across y) = y := by revert y; decide
theorem label_inj {mu mu' : Bytes} (h : mu.length = 64) (h' : mu'.length = 64) (e : label mu = label mu') : mu = mu' := by
  rw [← Sessions.ofFn_label_of_length h, e, Sessions.ofFn_label_of_length h']

/-! ## Shapes -/
section Shape
variable (s : Sess) (n : ℕ) (x y : Place) (b b' : Body P)
theorem shape_add : shape s n x y (b + b') = shape s n x y b + shape s n x y b' := by
  simp only [shape, Body.bits, Body.levels, Body.coins, Body.hash, Body.pair, Body.mac, Body.tags,
    Prod.mk_add_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, funext_iff, Pi.add_apply]
  refine ⟨fun k i j => ?_, fun j p => ?_, ?_, ?_, ?_, ?_, fun k p => ?_⟩
  all_goals intros; split_ifs <;> simp
@[simp] theorem shape_shape : shape s n x y (shape s n x y b) = shape s n x y b := by
  simp only [shape, Body.bits, Body.levels, Body.coins, Body.hash, Body.pair, Body.mac, Body.tags, Prod.mk.injEq, funext_iff]
  refine ⟨fun k i j => ?_, fun j p => ?_, ?_, ?_, ?_, ?_, fun k p => ?_⟩
  all_goals intros; split_ifs <;> rfl
theorem shape_sub : shape s n x y (b - b') = shape s n x y b - shape s n x y b' := by
  rw [eq_sub_iff_add_eq, ← shape_add, sub_add_cancel]
@[simp] theorem shape_zero : shape s n x y (0 : Body P) = 0 := by simpa using shape_sub s n x y (0 : Body P) 0
/-- A message opens under the pad that sealed it. -/
theorem shape_open : shape s n x y (shape s n x y (b + b') - b') = shape s n x y b := by
  rw [shape_sub, shape_shape, ← shape_sub, add_sub_cancel_right]
/-- A message on a hidden link opens to the kept one. -/
theorem shape_open' : shape s n x y (shape s n x y b - (b - b')) = shape s n x y b' := by
  rw [shape_sub, shape_shape, ← shape_sub, sub_sub_cancel]
theorem shape_bits_dealer : (shape s n 0 y b).1 = fun k i (w : Fin 256) => if s.Uses k i ∧ s.C.dealtIn n w then b.1 k i w else 0 := by
  funext k i w; simp [shape, Body.bits]
variable {x y} in
theorem shape_bits (hx : x ≠ 0) (hy : y ≠ 0) : (shape s n x y b).1 = fun k i (w : Fin 256) =>
    if s.Uses k i ∧ (s.C.opensIn n w ∨ (n = s.C.E + 3 ∧ (w : ℕ) < s.C.κ)) then b.1 k i w else 0 := by
  funext k i w; simp [shape, Body.bits, hx, hy]
variable {x} in
theorem shape_bits_to_dealer (hx : x ≠ 0) : (shape s n x 0 b).1 = 0 := by
  funext k i w; simp [shape, hx]
theorem shape_levels : (shape s n x y b).2.1 = fun (j : Fin 5) (p : Fin 128) => if n = s.C.E + 1 ∧ (y = 2 ∨ (x = 2 ∧ y = 1)) ∧
    (p : ℕ) < Nunatak.Engine.Check.count (s.slots x) j then b.2.1 j p else 0 := rfl
theorem shape_coins : (shape s n x y b).2.2.1 = if n = s.C.E + 1 ∧ (y = 0 ∨ (x = 0 ∧ y = 1)) then b.2.2.1 else 0 := rfl
theorem shape_hash : (shape s n x y b).2.2.2.1 = if (n = s.C.E + 1 ∧ y = 0) ∨ n = s.C.E + 2 then b.2.2.2.1 else 0 := rfl
theorem shape_pair : (shape s n x y b).2.2.2.2.1 = if n = s.C.E + 2 then b.2.2.2.2.1 else 0 := rfl
theorem shape_mac : (shape s n x y b).2.2.2.2.2.1 = if (n = s.C.E + 1 ∧ x = 0) ∨ n = s.C.E + 3 then b.2.2.2.2.2.1 else 0 := rfl
theorem shape_tags : (shape s n x y b).2.2.2.2.2.2 = fun (k : Fin 64) p =>
    if n = s.C.E + 1 ∧ x = 0 ∧ s.kind = .attempts ∧ (k : ℕ) < s.list.length then b.2.2.2.2.2.2 k p else 0 := rfl
end Shape

/-! ## The messages after a reply -/
section Extend
variable {s : Sess} {old : Msgs P} {n m : ℕ} {y x x' : Place} {inbox out : Place → Option (Payload P)}
@[simp] theorem bodyOf_sealed (b : Body P) : bodyOf (some (.sealed b)) = b := rfl
theorem extend_out : extend s old n y inbox out n y x = shape s n y x (bodyOf (out x)) := if_pos ⟨rfl, rfl⟩
theorem extend_in : extend s old (m + 1) y inbox out m x y = bodyOf (inbox x) := by simp [extend]
theorem extend_old (h : m + 1 < n) : extend s old n y inbox out m x x' = old m x x' := by
  simp [extend, show m ≠ n by omega, show m + 1 ≠ n by omega]
theorem extend_gave (h : m < n) (hx : x ≠ y) : extend s old n y inbox out m y x = old m y x := by simp [extend, h.ne, hx]
end Extend

/-! ## Tables and books -/
section Tables
variable {T T' : Table P}
theorem SlotIs.mono (e : Extends T T') {o : Option (Wire P)} {h : Option B64} (k : SlotIs T o h) : SlotIs T' o h := by
  rcases o with _ | w
  · exact k
  · exact k.imp fun _ a => ⟨e _ _ a.1, a.2⟩
/-- A slot fixes the message on its link. -/
theorem SlotIs.unique (i : Inj T) {o o' : Option (Wire P)} {h : Option B64} (k : SlotIs T o h) (k' : SlotIs T o' h) : o = o' := by
  rcases o with _ | w <;> rcases o' with _ | w'
  · rfl
  · obtain ⟨v, -, e⟩ := k'; cases k.symm.trans e
  · obtain ⟨v, -, e⟩ := k; cases k'.symm.trans e
  · obtain ⟨v, a, rfl⟩ := k; obtain ⟨v', a', e⟩ := k'
    cases e
    rw [Call.slot.inj (Pt.pub.inj (i _ _ _ _ v a a' rfl rfl))]
theorem Chain.mono (e : Extends T T') {salt VP hs w ms pts j} (c : Chain T salt VP hs w ms pts j) : Chain T' salt VP hs w ms pts j :=
  ⟨e _ _ c.1, e _ _ c.2.1, fun i hi => ⟨e _ _ (c.2.2 i hi).1, (c.2.2 i hi).2.imp fun _ a => ⟨e _ _ a.1, a.2⟩⟩⟩
/-- A history reads its views up to round `n` and its slots below `n`. -/
theorem Hist.congr {s l n} {views views' : ℕ → B64} {slots slots' : ℕ → Slots} (H : Hist T s l views slots n)
    (ev : ∀ m ≤ n, views m = views' m) (es : ∀ m < n, slots m = slots' m) : Hist T s l views' slots' n :=
  ⟨ev 0 n.zero_le ▸ H.1, fun m hm => by rw [← ev m hm.le, ← ev (m + 1) hm, ← es m hm]; exact H.2 m hm⟩
theorem Hist.blank {s l n views slots} : Hist T s.blank l views slots n ↔ Hist T s l views slots n := Iff.rfl
end Tables
theorem Keeps.update {K V : Type} [DecidableEq K] {f : K → Option V} {k : K} (e : f k = none) (v : V) :
    Keeps f (update f k (some v)) := fun k' u a => by rwa [update_of_ne fun c => by subst c; simp [e] at a]
theorem Fuller.rfl {b : Book} : Fuller b b := ⟨subset_rfl, subset_rfl, subset_rfl⟩
theorem Fuller.trans {b b' b'' : Book} (h : Fuller b b') (k : Fuller b' b'') : Fuller b b'' :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩
theorem takes_mono {J C C' l S e f} (h : C ⊆ C') (t : Takes J C l S e f) : Takes J C' l S e f :=
  t.imp (@h _) fun k o a b => (k o a b).imp_right (@h _)
theorem factsHold_mono {J C C' l S e} (h : C ⊆ C') (t : FactsHold J C l S e) : FactsHold J C' l S e := fun ν =>
  ⟨fun r hr => ⟨takes_mono h ((t ν).1 r hr).1, fun a ha => takes_mono h (((t ν).1 r hr).2 a ha)⟩, fun a b => takes_mono h ((t ν).2 a b)⟩

namespace Fix
variable {X : Fix P} {σ σ' : St P} {s : Sess} {views views' : ℕ → B64} {slots slots' : ℕ → Slots} {m n : ℕ} {x y : Place}
theorem holds_iff : X.Holds s x y ↔ s.party x = X.J ∨ s.party y = X.J := by simp [Holds, KeyName.HeldBy, eq_comm]
theorem not_holds (hx : s.party x ≠ X.J) (hy : s.party y ≠ X.J) : ¬ X.Holds s x y := by simp [holds_iff, hx, hy]
theorem Alike.rfl {b : Body P} : X.Alike s m x y b b :=
  ⟨Eq.refl _, Eq.refl _, Eq.refl _, fun _ _ _ => ⟨Eq.refl _, Eq.refl _, Eq.refl _⟩, fun _ _ _ => ⟨Eq.refl _, Eq.refl _⟩, fun _ => Eq.refl _⟩

/-! ## Links -/
section Links
variable {b b' : Body P}
theorem Car.mono (l : Later σ σ') (h : X.Car σ s views slots m x y b) : X.Car σ' s views slots m x y b := by
  unfold Car at h ⊢
  split_ifs at h ⊢
  exacts [h.mono l.T, h.imp fun _ a => ⟨l.chan _ _ a.1, a.2⟩]
/-- What a link carried reads the view and the slot of its round. -/
theorem Car.congr (h : X.Car σ s views slots m x y b) (ev : views m = views' m) (es : slots m x y = slots' m x y) :
    X.Car σ s views' slots' m x y b := by
  unfold Car Wired at h ⊢
  rwa [← ev, ← es]
/-- A link carried one message in a round. -/
theorem Car.unique (i : Inj σ.T) (h : X.Car σ s views slots m x y b) (h' : X.Car σ s views' slots' m x y b')
    (ev : views m = views' m) (es : slots m x y = slots' m x y) : b = b' := by
  unfold Car at h h'
  split_ifs at h h'
  · exact h.unique i h' ev es
  · obtain ⟨b₀, e, rfl⟩ := h; obtain ⟨b₁, e', rfl⟩ := h'
    rw [Option.some.inj (e.symm.trans (ev ▸ e'))]
theorem Car.shaped (h : X.Car σ s views slots m x y b) : shape s m x y b = b := by
  unfold Car at h
  split_ifs at h
  · obtain ⟨c, t, v, -, -, rfl⟩ := h; exact shape_shape ..
  · obtain ⟨c, -, rfl⟩ := h; exact shape_shape ..
theorem Car.wired (h : X.Car σ s views slots m x y b) (k : X.Holds s x y) : Wired X.held σ.T s views slots m x y b := by
  rwa [Car, if_pos k] at h
theorem Sent.mono {V w} (l : Later σ σ') (h : X.Sent σ s V n y x b w) : X.Sent σ' s V n y x b w := by
  obtain ⟨c, t, e, h⟩ := h
  refine ⟨c, t, e, ?_⟩
  split_ifs at h ⊢
  exacts [h, ⟨l.chan _ _ h.1, h.2.imp fun _ a => ⟨l.T _ _ a.1, a.2⟩⟩]
/-- A sent message whose hash is in its slot is carried. -/
theorem Sent.car {w} (h : X.Sent σ s (views m) m x y b w) (k : SlotIs σ.T w (slots m x y)) :
    X.Car σ s views slots m x y (shape s m x y b) := by
  obtain ⟨c, t, rfl, h⟩ := h
  obtain ⟨v, a, e⟩ := k
  unfold Car
  split_ifs at h ⊢
  · exact ⟨c, t, v, e, a, by rw [h, shape_open]⟩
  · exact ⟨b, h.1, rfl⟩
end Links

/-! ## Proofs -/
theorem Proved.mono {k₁ k₂ V₀ VP T₁ T₂ ms c} (l : Later σ σ') (h : X.Proved σ k₁ k₂ V₀ VP T₁ T₂ ms c) :
    X.Proved σ' k₁ k₂ V₀ VP T₁ T₂ ms c := ⟨h.1, h.2.1, fun k => (h.2.2 k).imp fun _ => l.prf _ _⟩
theorem Viewed.mono {V V₀ k sh VP} (l : Later σ σ') (h : X.Viewed σ y V V₀ k sh VP) : X.Viewed σ' y V V₀ k sh VP := by
  unfold Viewed at h ⊢
  split_ifs at h ⊢
  exacts [l.T _ _ h, ⟨l.T _ _ h.1, l.names _ _ h.2.1, l.prov _ _ h.2.2⟩]
theorem Viewed.viewOf {V V₀ k sh VP} (h : X.Viewed σ y V V₀ k sh VP) : ViewOf σ.T y V VP := by
  unfold Viewed at h
  split_ifs at h
  exacts [.inl ⟨_, h⟩, .inr h.1]
theorem Firsted.mono {T T' : Table P} {k VP c T₁ p} (e : Extends T T') (h : X.Firsted T k VP c T₁ p) : X.Firsted T' k VP c T₁ p :=
  h.imp fun _ a => ⟨e _ _ a.1, a.2⟩
theorem Seconded.mono {T T' : Table P} {k V₀ VP ms T₂ p c} (e : Extends T T') (h : X.Seconded T k V₀ VP ms T₂ p c) :
    X.Seconded T' k V₀ VP ms T₂ p c := h.imp fun _ => Exists.imp fun _ a => ⟨a.1.mono e, a.2⟩

/-! ## Streams -/
section Streams
variable {S S' : B64 → Option Planes} {j : Party}
theorem Drawn.of_ne (h : j ≠ X.J) : X.Drawn S j views n := fun e => absurd e h
theorem Drawn.mono (k : Keeps S S') (h : X.Drawn S j views n) : X.Drawn S' j views n := fun e m hm => k.ne_none (h e m hm)
theorem Drawn.take (h : X.Drawn S j views n) (hm : m ≤ n) : X.Drawn S j views m := fun e k hk => h e k (hk.trans hm)
theorem Drawn.congr (h : X.Drawn S j views n) (ev : ∀ m ≤ n, views m = views' m) : X.Drawn S j views' n :=
  fun e m hm => ev m hm ▸ h e m hm
theorem strm_congr (ev : views m = views' m) : X.strm S j views m = X.strm S j views' m := by unfold strm; rw [ev]
theorem Drawn.strm (k : Keeps S S') (h : X.Drawn S j views n) (hm : m ≤ n) : X.strm S' j views m = X.strm S j views m := by
  unfold Fix.strm
  split_ifs with e
  · obtain ⟨v, a⟩ := Option.ne_none_iff_exists'.1 (h e m hm)
    rw [a, k _ _ a]
  · rfl
theorem Drawn.upTo (k : Keeps S S') (h : X.Drawn S j views n) : upTo n (X.strm S' j views) = upTo n (X.strm S j views) :=
  upTo_congr fun _ => h.strm k
theorem upTo_strm_congr (ev : ∀ m ≤ n, views m = views' m) : upTo n (X.strm S j views) = upTo n (X.strm S j views') :=
  upTo_congr fun m hm => strm_congr (ev m hm)
theorem canon_mono {F l} (k : Keeps S S') (h₂ : X.Drawn S s.S.E₂ views n) (h₁ : X.Drawn S s.S.E₁ views n) :
    X.canon F S' s l views n = X.canon F S s l views n := by
  funext x; unfold canon; rw [h₂.upTo k, h₁.upTo k]
theorem canon_congr {F l} (ev : ∀ m ≤ n, views m = views' m) : X.canon F S s l views n = X.canon F S s l views' n := by
  funext x; unfold canon; rw [upTo_strm_congr ev, upTo_strm_congr ev]
end Streams

/-! ## Records -/
section Records
variable {Memo τ : Type} {G : Game P Memo τ} {mu : Bytes} {z : Run P Memo} {h : Half P Memo} {msg : Msgs P}
theorem Drew.mono (l : Later σ σ') (d : X.Drew σ s mu y n slots z) : X.Drew σ' s mu y n slots z :=
  ⟨d.hist.mono l.T, fun k => ⟨(d.stA k).1.mono l.S, (d.stA k).2.trans ((d.stA k).1.upTo l.S).symm⟩,
    fun k => ⟨(d.stB k).1.mono l.S, (d.stB k).2.trans ((d.stB k).1.upTo l.S).symm⟩⟩
/-- Both streams of an honest party's session are drawn. -/
theorem Drew.drawn (d : X.Drew σ s mu y n slots z) (hy : s.party y ≠ X.J) :
    X.Drawn σ.2.S s.S.E₂ z.views (min n (s.C.E + 1)) ∧ X.Drawn σ.2.S s.S.E₁ z.views (min n (s.C.E + 1)) := by
  rcases place_three y with rfl | rfl | rfl
  exacts [⟨(d.stA (by decide)).1, (d.stB (by decide)).1⟩, ⟨(d.stA (by decide)).1, .of_ne hy⟩, ⟨.of_ne hy, (d.stB (by decide)).1⟩]
theorem Drew.canon {F l} (k : Later σ σ') (d : X.Drew σ s mu y n slots z) (hy : s.party y ≠ X.J) (hm : m ≤ min n (s.C.E + 1)) :
    X.canon F σ'.2.S s l z.views m = X.canon F σ.2.S s l z.views m :=
  canon_mono k.S ((d.drawn hy).1.take hm) ((d.drawn hy).2.take hm)
theorem Base.mono (l : Later σ σ') (b : X.Base σ s mu y n slots h) : X.Base σ' s mu y n slots h where
  drew := b.drew.mono l
  took m hm x d := (b.took m hm x d).mono l
  gave m hm x d := (b.gave m hm x d).mono l
  out x := by
    have := b.out x
    split_ifs at this ⊢
    exacts [this.imp fun _ a => ⟨a.1, a.2.1, a.2.2.mono l⟩, this]
  quiet := b.quiet
/-- A message that a party sent was due. -/
theorem Base.of_sent (b : X.Base σ s mu y n slots h) {w} (e : h.z.sent x = some w) : s.Due n y x ∧
    ∃ c, h.said.out x = some (.sealed c) ∧ h.msg n y x = shape s n y x c ∧ X.Sent σ s (h.z.views n) n y x c (h.z.sent x) := by
  have := b.out x
  split_ifs at this with d
  exacts [⟨d, this⟩, by simp [e] at this]
theorem Base.of_due (b : X.Base σ s mu y n slots h) (d : s.Due n y x) :
    ∃ c, h.said.out x = some (.sealed c) ∧ h.msg n y x = shape s n y x c ∧ X.Sent σ s (h.z.views n) n y x c (h.z.sent x) := by
  have := b.out x
  rwa [if_pos d] at this
theorem Own.mono (l : Later σ σ') (d : X.Drew σ s mu y n slots z) (hy : s.party y ≠ X.J) (o : X.Own G σ s mu y n z msg) :
    X.Own G σ' s mu y n z msg where
  got := o.got
  theirs := o.theirs
  mine := o.mine
  shares := o.shares
  dealt := o.dealt
  proveD a b := by
    obtain ⟨VD, ms, c, e, p, k⟩ := o.proveD a b
    refine ⟨VD, ms, c, l.T _ _ e, p.mono l, fun x hx => (k x hx).imp fun mac u => ⟨u.1, ?_⟩⟩
    have := u.2
    split_ifs at this ⊢
    exacts [l.etas _ _ this, this]
  proveE a b := by
    obtain ⟨sh, VP, ms, c, v, p, k⟩ := o.proveE a b
    exact ⟨sh, VP, ms, c, v.mono l, p.mono l, k⟩
  verdicts a b x hx := by
    obtain ⟨v, p, e, k, f⟩ := o.verdicts a b x hx
    exact ⟨v, p, l.T _ _ e, k, fun c => (f c).mono l.T⟩
  checkO a b := by
    obtain ⟨VP, c, e, k⟩ := o.checkO a b
    exact ⟨VP, c, l.T _ _ e, fun u => ⟨(k u).1.mono l, (k u).2.mono l.T⟩⟩
  checkD a b := by
    obtain ⟨VD, c, e, e', k⟩ := o.checkD a b
    refine ⟨VD, c, l.T _ _ e, l.T _ _ e', fun u => ?_⟩
    have := k u
    split_ifs at this ⊢ <;> exact this.mono l.T
  told := o.told
  fromD a b c := by
    rw [d.canon l hy (by omega)]
    exact ⟨(o.fromD a b c).1, (o.fromD a b c).2.1, fun u => l.etas _ _ ((o.fromD a b c).2.2 u)⟩
  truth a b := by rw [d.canon l hy (by omega)]; exact o.truth a b
  unmasked := o.unmasked
theorem Again.mono {d} (l : Later σ σ') (a : X.Again G σ s mu y n d h) : X.Again G σ' s mu y n d h :=
  ⟨a.start, fun m e => (a.opens m e).mono l, fun e => (a.round e).mono l, a.sends.mono l,
    fun e => ⟨(a.five e).1.mono l, (a.five e).2⟩⟩
end Records

variable {D D' : Recs P} {z z' : Notes} {a a' : St P} {b b' : St P × Book} {κ : Party × B64} {ρ ρ' : Rec P} {mu : Bytes}
theorem Started.mono {c c' : Book} (f : Fuller c c') (t : z.took ⊆ z'.took) (h : X.Started z c s mu y) : X.Started z' c' s mu y :=
  ⟨h.valid, h.length, h.honest, t h.took, fun u v => factsHold_mono f.2.2 (h.facts u v)⟩
theorem FactOK.mono {c c' : Book} {i l f} (k : c.cookies ⊆ c'.cookies) (h : X.FactOK c i l f) : X.FactOK c' i l f := ⟨k h.1, h.2⟩
theorem RecOK.mono (h : X.RecOK D z a b κ ρ) (hD : Keeps D D') (t : z.took ⊆ z'.took) (la : Later a a') (lb : Later b.1 b'.1)
    (f : Fuller b.2 b'.2) : X.RecOK D' z' a' b' κ ρ :=
  { h with
    started := h.started.mono f t
    baseA := h.baseA.mono la
    baseB := h.baseB.mono lb
    ownA := h.ownA.mono la h.baseA.drew h.started.honest
    ownB := h.ownB.mono lb h.baseB.drew h.started.honest
    againA := h.againA.mono la
    againB := h.againB.mono lb
    parent := fun m e => ⟨(h.parent m e).1, fun x => ⟨((h.parent m e).2.1 x).1, fun u => (((h.parent m e).2.1 x).2 u).mono la.T⟩,
      (h.parent m e).2.2.imp fun _ u => ⟨hD _ _ u.1, u.2⟩⟩ }
theorem RecOK.went {κ' N} (h : X.RecOK D z a b κ ρ) (w : X.Went (Moves κ' N) a b a' b') : X.RecOK D z a' b' κ ρ :=
  h.mono .rfl subset_rfl w.one.later w.two.later (w.book ▸ .rfl)
theorem Heard.mono {V sent d inbox inbox'} (h : X.Heard D σ s mu y n V sent d inbox inbox') (hD : Keeps D D') (l : Later σ σ') :
    X.Heard D' σ' s mu y n V sent d inbox inbox' where
  due := h.due
  slots x hx := ⟨(h.slots x hx).1.mono l.T, (h.slots x hx).2.mono l.T⟩
  none := h.none
  sealed x c t e := by
    have := h.sealed x c t e
    split_ifs at this ⊢
    exacts [this, this.imp fun _ u => ⟨hD _ _ u.1, u.2⟩]
  clear x m t e k := ⟨(h.clear x m t e k).1, (h.clear x m t e k).2.1, fun u => l.issued ((h.clear x m t e k).2.2 u)⟩
/-- A message that is clear at a named view stays clear. -/
theorem Clear.grow {T T' : Table P} {V m} (g : Grow T T') (n : V ∈ Names T) (h : X.Clear T V m) : X.Clear T' V m :=
  fun s views slots k H e => h s views slots k (H.back g (e ▸ n)) e

/-! ## What a view fixes -/
section View
variable {i i' : Party} {V : B64} {l : Dig}
theorem RecOK.hist (h : X.RecOK D z a b κ ρ) : Hist a.T ρ.s (label ρ.mu) ρ.one.z.views ρ.slots ρ.n := h.baseA.drew.hist
theorem RecOK.party (h : X.RecOK D z a b (i, V) ρ) : ρ.s.party ρ.y = i := (Prod.mk.inj h.key).1.symm
theorem RecOK.view (h : X.RecOK D z a b (i, V) ρ) : ρ.one.z.views ρ.n = V := (Prod.mk.inj h.key).2.symm
theorem RecOK.views_eq (h : X.RecOK D z a b κ ρ) : ρ.two.z.views = ρ.one.z.views := h.rel.views.symm
theorem RecOK.named (h : X.RecOK D z a b (i, V) ρ) : V ∈ Names a.T := h.view ▸ h.hist.view_mem le_rfl
/-- A record and a history at one view. -/
theorem RecOK.at_hist (j : Inj a.T) (h : X.RecOK D z a b (i, V) ρ) (bl : s.blank = s) (H : Hist a.T s l views slots n)
    (e : views n = V) : ρ.s = s ∧ label ρ.mu = l ∧ ρ.n = n ∧ (∀ m ≤ n, ρ.one.z.views m = views m) ∧ ∀ m < n, ρ.slots m = slots m := by
  obtain ⟨u, v, rfl, w⟩ := h.hist.unique_blank j h.blank bl H (h.view.trans e.symm)
  exact ⟨u, v, rfl, w⟩
/-- The same with `μ` and the place. -/
theorem RecOK.at_place (j : Inj a.T) (h : X.RecOK D z a b (s.party x, V) ρ) (bl : s.blank = s) (hl : mu.length = 64)
    (H : Hist a.T s (label mu) views slots n) (e : views n = V) : ρ.s = s ∧ ρ.mu = mu ∧ ρ.y = x ∧ ρ.n = n ∧
    (∀ m ≤ n, ρ.one.z.views m = views m) ∧ ∀ m < n, ρ.slots m = slots m := by
  obtain ⟨rfl, v, w⟩ := h.at_hist j bl H e
  exact ⟨rfl, label_inj h.started.length hl v, h.started.valid.party_inj h.party, w⟩
/-- Two records at one view. -/
theorem RecOK.at_view (j : Inj a.T) (h : X.RecOK D z a b (i, V) ρ) (h' : X.RecOK D' z' a b' (i', V) ρ') :
    ρ.s = ρ'.s ∧ ρ.mu = ρ'.mu ∧ ρ.n = ρ'.n ∧ (∀ m ≤ ρ'.n, ρ.one.z.views m = ρ'.one.z.views m) ∧
      ∀ m < ρ'.n, ρ.slots m = ρ'.slots m :=
  have ⟨u, v, w⟩ := h.at_hist j h'.blank h'.hist h'.view
  ⟨u, label_inj h.started.length h'.started.length v, w⟩
theorem Inv.inj (h : X.Inv D z a b) : Inj a.T := h.twins.liveA.inj
/-- The record of an honest party at a view of a history. -/
theorem Inv.at_place (h : X.Inv D z a b) (e : D (s.party x, views n) = some ρ) (bl : s.blank = s) (hl : mu.length = 64)
    (H : Hist a.T s (label mu) views slots n) : ρ.s = s ∧ ρ.mu = mu ∧ ρ.y = x ∧ ρ.n = n ∧
    (∀ m ≤ n, ρ.one.z.views m = views m) ∧ ∀ m < n, ρ.slots m = slots m :=
  (h.recs _ _ e).at_place h.inj bl hl H rfl
end View
end Fix
end Ops
end Stateless.Steps
