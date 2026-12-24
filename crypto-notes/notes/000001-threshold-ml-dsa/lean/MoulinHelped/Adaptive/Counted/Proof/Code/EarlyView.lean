-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.EarlyView`.
import MoulinHelped.Adaptive.Static.Proof.Packed.Base
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatCode
import MoulinHelped.Counted.Proof.Programs.AlgVals
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}

def seatOf (t : Task G) : _root_.Cost.Rep (Party G) := fun j w => sized 257 j w ∧ j ∈ seats t
def crew (t : Task G) (n : ℕ) : _root_.Cost.Rep (Finset (Party G)) := fun s w => many (seatOf t) n (s.sort (· ≤ ·)) w
def band (t : Task G) (n : ℕ) : _root_.Cost.Rep (Finset (Party G)) := fun s w => ∃ l : List (Party G), l.Nodup ∧ l.toFinset = s ∧ many (seatOf t) n l w
section
variable {t : Task G} {i : Party G} {S : Finset (Party G)} {r : _root_.Cost.Rep γ}
scoped instance : _root_.Cost.Sub (seatOf t) (sized 257) := ⟨fun _ _ u => u.1⟩
scoped instance (priority := 430) [h : Ev E v i (seatOf t) c m] : Ev E v i (sized 257) c m := h.as fun _ u => u.1
theorem many_mem {r : _root_.Cost.Rep α} : ∀ {l : List α} {w}, many r k l w → ∀ x ∈ l, ∃ u, r x u
  | y :: l, _, h, x, e => by
    obtain ⟨u, t, -, h1, h2⟩ := h.split
    rcases List.mem_cons.1 e with rfl | e
    exacts [⟨u, h1⟩, many_mem h2 x e]
theorem crew_seats (h : crew t n S w) : ∀ j ∈ S, j ∈ seats t := fun j e =>
  let ⟨_, u⟩ := many_mem h j ((mem_sort _).2 e); u.2
theorem crew_set (h : crew t n S w) (e : n ≤ 256) : seatSet S w :=
  ⟨(code_of_many (many_mono (fun _ _ u => u.1) h h.1)).1, by have := h.1; rw [length_sort] at this; omega⟩
scoped instance : _root_.Cost.Sub (crew t n) (band t n) := ⟨fun _ _ u => ⟨_, sort_nodup _ _, sort_toFinset _ _, u⟩⟩
scoped instance (priority := 430) [h : Ev E v S (crew t n) c m] : Ev E v S (band t n) c m := h.into'
scoped instance [h : Ev E v S (crew t n) c m] : Ev E v (S.sort (· ≤ ·)) (many (seatOf t) n) c m := h.as fun _ => id
theorem ev_band {l : List (Party G)} (h : Ev E v l (many (seatOf t) n) c m) (e : l.Nodup) : Ev E v l.toFinset (band t n) c m :=
  h.as fun _ u => ⟨l, e, rfl, u⟩
theorem of_band {x : γ} (h : Ev E v S (band t n) c m)
    (H : ∀ l : List (Party G), l.Nodup → l.toFinset = S → Ev E v l (many (seatOf t) n) c m → Ev E v x r c' m') : Ev E v x r c' m' :=
  let ⟨w, j, h1, ⟨l, e, e', u⟩, h3⟩ := h.out; H l e e' ⟨w, j, h1, u, h3⟩
scoped instance (priority := 1100) {f : Party G → γ} [Source v f] [h' : Ev E v i (seatOf t) c' m'] [h : Ev E v f (atSeats t r) c m] :
    Ev E v (f i) r (ap .get c c') (m + m' + 1 + 2 * 257 + 1) := h.op .get h' fun _ _ hu hu' =>
  ⟨hu'.1.1 ▸ hu i hu'.2, Nat.mul_le_mul_left 2 hu'.1.2⟩
scoped instance (priority := 1100) {f : Bool → γ} {x : Bool} [Source v f] [h : Ev E v f (sides r) c m] [h' : Ev E v x (sized b) c' m'] :
    Ev E v (f x) r (.ite c' (.comp .snd c) (.comp .fst c)) (m' + (m + 1 + 1) + 1) :=
  (h'.branch (fun _ => test_bool) (fun e => h.comp fun _ u => ⟨_, _, rfl, e ▸ u.2.1, le_rfl⟩)
    fun e => h.comp fun _ u => ⟨_, _, rfl, (Bool.not_eq_true x ▸ e : x = false) ▸ u.1, le_rfl⟩).le (by omega)
scoped instance (priority := 1100) {l : List α} {p : _root_.Cost.Rep α} [h : Ev E v l (many p k) c m] : Ev E v l.length (sized (wd k))
    (walk c (.num 0) (ap .add (.comp .snd .fst) (.num 1))) (m + 1 + k * (k.size + 9 + k.size + 23) + 16) :=
  (inferInstance : Ev E v l.length (upto k) _ _).as fun _ => upto_sized
scoped instance (priority := 1050) {l : List α} {p : _root_.Cost.Rep α} [h : Ev E v l (many p k) c m] : Ev E v l.length (upto k)
    (walk c (.num 0) (ap .add (.comp .snd .fst) (.num 1))) (m + 1 + k * (k.size + 9 + k.size + 23) + 16) := Ev.want
abbrev onto (g c : Code) : Code := .comp g (.pair (.comp .fst .snd) (.comp c (.pair .fst (.comp .snd .snd))))
abbrev fold (c c' c'' : Code) : Code := walk c c' (.comp c'' (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)))
theorem ev_fold {l : List α} {p : _root_.Cost.Rep α} {f : α → γ} {op : γ → γ → γ} {x : γ} {u : _root_.Cost.Rep γ} (h : Ev E v l (many p n) c m) (h₀ : Ev E v x u d j)
    (h' : ∀ z : Held p, Ev E (pair v z.w) (f z.a) r c' m') [s : _root_.Cost.Sub r u] (H : ∀ z : Held (_root_.Cost.both u u), Ev E z.w (op z.a.1 z.a.2) u g k) :
    Ev E v (l.foldl (fun y z => op y (f z)) x) u (fold c d (onto g c')) (m + j + n * (m' + k + n.size + 44) + 16) :=
  (h.foldl (f := fun y z => op y (f z)) u h₀ (m'' := m' + k + 11) fun z =>
    (call2 H (show Ev E (pair v z.w) z.a.1 u (.comp .fst .snd) 3 from ⟨_, _, rfl, z.ok.1, le_rfl⟩) (h' ⟨z.a.2, _, z.ok.2⟩).under).le
      (by omega)).le (by rw [show 9 + (m' + k + 11) + 1 + n.size + 23 = m' + k + n.size + 44 by omega])
scoped instance [AddCommMonoid γ] {f : Party G → γ} {p : Held (seatOf t) → _root_.Cost.Rep γ} {u : _root_.Cost.Rep γ} [h : Ev E v S (band t n) c m]
    [h' : ∀ z : Held (seatOf t), Ev E (pair v z.w) (f z.a) (p z) c' m'] [e : Const p r] [A : Adds r u g k] :
    Ev E v (∑ j ∈ S, f j) u (fold c (.num 0) (onto g c')) (m + 1 + n * (m' + k + n.size + 44) + 16) := by
  obtain rfl := e.out; have := A.sub
  refine of_band h fun l e e' p => (ev_fold (op := (· + ·)) p (x := 0) ⟨_, _, rfl, A.zero, le_rfl⟩ h' (A.add E)).as fun _ q => ?_
  rwa [← e', List.sum_toFinset f e, List.sum_eq_foldl, List.foldl_map]
scoped instance [CommMonoid γ] {f : Party G → γ} {p : Held (seatOf t) → _root_.Cost.Rep γ} {u : _root_.Cost.Rep γ} [h : Ev E v S (band t n) c m]
    [h' : ∀ z : Held (seatOf t), Ev E (pair v z.w) (f z.a) (p z) c' m'] [e : Const p r] [A : Muls r u d j g k] :
    Ev E v (∏ j ∈ S, f j) u (fold c d (onto g c')) (m + j + n * (m' + k + n.size + 44) + 16) := by
  obtain rfl := e.out; have := A.sub
  refine of_band h fun l e e' p => (ev_fold (op := (· * ·)) p (A.one E v) h' (A.mul E)).as fun _ q => ?_
  rwa [← e', List.prod_toFinset f e, List.prod_eq_foldl, List.foldl_map]
scoped instance (priority := 400) {r r' : _root_.Cost.Rep α} [h : _root_.Cost.Sub r r'] [e : Le a b] : _root_.Cost.Sub (many r a) (many r' b) :=
  ⟨fun _ _ u => many_mono h.out u (u.1.trans e.out)⟩
theorem mem_made : Made 100 fun g => ∀ (G : Setup) E (t : Task G) (z : Held (_root_.Cost.both (many (seatOf t) 256) (sized 257))),
    Ev E z.w (z.a.2 ∈ z.a.1) (sized 2) g (2 ^ 18) :=
  ⟨_, fun _ _ _ z => Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance (priority := 1100) {l : List (Party G)} [h : Ev E v l (many (seatOf t) n) c m] [Le n 256] [h' : Ev E v i (sized 257) c' m'] :
    Ev E v (i ∈ l) (sized 2) (.comp mem_made.code (.pair c c')) (m + m' + 1 + 2 ^ 18 + 1) :=
  call2 (f := fun l i => i ∈ l) (mem_made.spec G E t) h h'
scoped instance [h : Ev E v S (band t n) c m] [Le n 256] [h' : Ev E v i (sized 257) c' m'] :
    Ev E v (i ∈ S) (sized 2) (.comp mem_made.code (.pair c c')) (m + m' + 1 + 2 ^ 18 + 1) :=
  of_band h fun l _ e p => (call2 (f := fun l i => i ∈ l) (mem_made.spec G E t) p h').test (by simp [← e])
scoped instance [h : Ev E v S (band t n) c m] : Ev E v (S = ∅) (sized 2) (.ite c (.num 0) (.num 1)) (m + max 1 2 + 1) :=
  of_band h fun l _ e p => (inferInstance : Ev E v (l = []) _ _ _).test (by simp [← e])
scoped instance (priority := 1100) {x y : γ} {r₁ r₂} [h : Ev E v (i ∈ S) (sized k) c m] [h' : Ev E v x r₁ c' m']
    [h'' : Ev E v y r₂ c'' m''] [j : Join r₁ r₂ r] : Ev E v (if i ∈ S then x else y) r (.ite c c' c'') (m + max m' m'' + 1) :=
  h.branch (fun _ => test_zero) (fun hp => h'.as fun w u => by rw [if_pos hp]; exact j.left _ w u)
    fun hp => h''.as fun w u => by rw [if_neg hp]; exact j.right _ w u
theorem sum_erase_ite [AddCommMonoid γ] {d : DecidableEq (Party G)} (f : Party G → γ) :
    ∑ j ∈ @erase _ d S i, f j = ∑ j ∈ S, if j = i then 0 else f j := by
  rw [← filter_ne', sum_filter]; exact sum_congr rfl fun j _ => by by_cases e : j = i <;> simp [e]
theorem prod_erase_ite [CommMonoid γ] {d : DecidableEq (Party G)} (f : Party G → γ) :
    ∏ j ∈ @erase _ d S i, f j = ∏ j ∈ S, if j = i then 1 else f j := by
  rw [← filter_ne', prod_filter]; exact prod_congr rfl fun j _ => by by_cases e : j = i <;> simp [e]
theorem band_le (h : band t a S w) (e : a ≤ b) : band t b S w := let ⟨l, p, p', u⟩ := h; ⟨l, p, p', u.le (u.1.trans e)⟩
theorem seek (E : Library) (v : Val) (x : γ) [h : Ev E v x r c m] : Ev E v x r c m := h
theorem seekAs (E : Library) (v : Val) (x : γ) (p : _root_.Cost.Rep γ) [h : Ev E v x r c m] [_root_.Cost.Sub r p] : Ev E v x p c m := h.into'
theorem hold {x : α} {p : _root_.Cost.Rep α} (f : α → γ) (h : Ev E v x p c m) (h' : ∀ z : Held p, Ev E (pair v z.w) (f z.a) r c' m') :
    Ev E v (f x) r (.comp c' (.pair .id c)) (1 + m + 1 + m' + 1) := h.keep fun u e => h' ⟨x, u, e⟩
end

structure View (t : Task G) (w : Val) : Prop where
  ok : t.Ok
  fair : Fair G
  old : crew t 128 t.parties (place 0 w)
  new : crew t 128 t.receivers (place 1 w)
  deal : crew t 128 t.dealers.toFinset (place 2 w)
  rounders : crew t 128 t.rounders (place 3 w)
  all : crew t 256 (t.parties ∪ t.receivers) (place 4 w)
  dealers : many (seatOf t) 128 t.dealers (place 5 w)
  seats : sides (many (seatOf t) 128) t.dealtTo (place 6 w)
  point : atSeats t (upto 128) G.point (place 7 w)
  row : Code.row t.row (place 8 w)
  f : upto 63 t.f (place 9 w)
  tries : upto 32 t.attempts (place 10 w)
  width : upto 128 t.width (place 11 w)
  degree : sides (upto 63) t.degree (place 12 w)
  signs : upto (2 ^ 21) t.plan.signs (place 13 w)
  masks : upto (2 ^ 17) t.plan.masks (place 14 w)
  kept : upto (2 ^ 18) t.plan.kept (place 15 w)
  keptq : upto (2 ^ 18) t.plan.keptModQ (place 16 w)
  first : upto (2 ^ 18) t.plan.firstKeptMask (place 17 w)
  k1 : upto (2 ^ 11) t.plan.k1 (place 18 w)
  k2 : upto (2 ^ 11) t.plan.k2 (place 19 w)
  count : sides (_root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 18))) (t.plan.count t) (place 20 w)
  k : upto 63 t.slots (place 21 w)
  holders : crew t 128 t.holders (place 22 w)
  audits : upto 32 t.audits (place 23 w)
  cands : upto 64 t.candidates (place 24 w)
  guards : _root_.Cost.both (upto 41092) (upto 34560) t.macCount (place 25 w)
  signers : upto 128 #t.signers (place 26 w)
def view : _root_.Cost.Rep (Task G) := View
section
variable {t : Task G} [h : Ev E v t view c m]
scoped instance : Ev E v t.parties (crew t 128) (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) := h.place 0 fun _ u => u.old
scoped instance : Ev E v t.receivers (crew t 128) (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) := h.place 1 fun _ u => u.new
scoped instance : Ev E v t.dealers.toFinset (crew t 128) (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) := h.place 2 fun _ u => u.deal
scoped instance : Ev E v t.rounders (crew t 128) (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) := h.place 3 fun _ u => u.rounders
scoped instance : Ev E v (t.parties ∪ t.receivers) (crew t 256) (.comp (placeCode 4) c) (m + (2 * 4 + 1) + 1) := h.place 4 fun _ u => u.all
scoped instance : Ev E v t.dealers (many (seatOf t) 128) (.comp (placeCode 5) c) (m + (2 * 5 + 1) + 1) := h.place 5 fun _ u => u.dealers
scoped instance : Ev E v t.dealtTo (sides (many (seatOf t) 128)) (.comp (placeCode 6) c) (m + (2 * 6 + 1) + 1) := h.place 6 fun _ u => u.seats
scoped instance : Ev E v G.point (atSeats t (upto 128)) (.comp (placeCode 7) c) (m + (2 * 7 + 1) + 1) := h.place 7 fun _ u => u.point
scoped instance : Ev E v t.row (row) (.comp (placeCode 8) c) (m + (2 * 8 + 1) + 1) := h.place 8 fun _ u => u.row
scoped instance : Ev E v t.f (upto 63) (.comp (placeCode 9) c) (m + (2 * 9 + 1) + 1) := h.place 9 fun _ u => u.f
scoped instance : Ev E v t.attempts (upto 32) (.comp (placeCode 10) c) (m + (2 * 10 + 1) + 1) := h.place 10 fun _ u => u.tries
scoped instance : Ev E v t.width (upto 128) (.comp (placeCode 11) c) (m + (2 * 11 + 1) + 1) := h.place 11 fun _ u => u.width
scoped instance : Ev E v t.degree (sides (upto 63)) (.comp (placeCode 12) c) (m + (2 * 12 + 1) + 1) := h.place 12 fun _ u => u.degree
scoped instance : Ev E v t.plan.signs (upto (2 ^ 21)) (.comp (placeCode 13) c) (m + (2 * 13 + 1) + 1) := h.place 13 fun _ u => u.signs
scoped instance : Ev E v t.plan.masks (upto (2 ^ 17)) (.comp (placeCode 14) c) (m + (2 * 14 + 1) + 1) := h.place 14 fun _ u => u.masks
scoped instance : Ev E v t.plan.kept (upto (2 ^ 18)) (.comp (placeCode 15) c) (m + (2 * 15 + 1) + 1) := h.place 15 fun _ u => u.kept
scoped instance : Ev E v t.plan.keptModQ (upto (2 ^ 18)) (.comp (placeCode 16) c) (m + (2 * 16 + 1) + 1) := h.place 16 fun _ u => u.keptq
scoped instance : Ev E v t.plan.firstKeptMask (upto (2 ^ 18)) (.comp (placeCode 17) c) (m + (2 * 17 + 1) + 1) := h.place 17 fun _ u => u.first
scoped instance : Ev E v t.plan.k1 (upto (2 ^ 11)) (.comp (placeCode 18) c) (m + (2 * 18 + 1) + 1) := h.place 18 fun _ u => u.k1
scoped instance : Ev E v t.plan.k2 (upto (2 ^ 11)) (.comp (placeCode 19) c) (m + (2 * 19 + 1) + 1) := h.place 19 fun _ u => u.k2
scoped instance : Ev E v (t.plan.count t) (sides (_root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 18)))) (.comp (placeCode 20) c) (m + (2 * 20 + 1) + 1) := h.place 20 fun _ u => u.count
scoped instance : Ev E v t.slots (upto 63) (.comp (placeCode 21) c) (m + (2 * 21 + 1) + 1) := h.place 21 fun _ u => u.k
scoped instance : Ev E v t.holders (crew t 128) (.comp (placeCode 22) c) (m + (2 * 22 + 1) + 1) := h.place 22 fun _ u => u.holders
scoped instance : Ev E v t.audits (upto 32) (.comp (placeCode 23) c) (m + (2 * 23 + 1) + 1) := h.place 23 fun _ u => u.audits
scoped instance : Ev E v t.candidates (upto 64) (.comp (placeCode 24) c) (m + (2 * 24 + 1) + 1) := h.place 24 fun _ u => u.cands
scoped instance : Ev E v t.macCount (_root_.Cost.both (upto 41092) (upto 34560)) (.comp (placeCode 25) c) (m + (2 * 25 + 1) + 1) := h.place 25 fun _ u => u.guards
scoped instance (priority := 1200) : Ev E v #t.signers (upto 128) (.comp (placeCode 26) c) (m + (2 * 26 + 1) + 1) := h.place 26 fun _ u => u.signers
scoped instance : Source v G.point := ⟨⟩
end

structure Ctx (G : Setup) where (t : Task G) (i : Party G) (o : PartyState G)
def ctx0 : _root_.Cost.Rep (Ctx G) := fun x w => view x.t (place 0 w) ∧ seatOf x.t x.i (place 1 w) ∧ own x.t x.o (place 2 w)
def ctx : _root_.Cost.Rep (Ctx G) := fun x w => ctx0 x w ∧ sides vals (x.t.plan.points x.t x.i x.o) (place 3 w)
section
variable {x : Ctx G}
scoped instance : _root_.Cost.Sub (ctx : _root_.Cost.Rep (Ctx G)) ctx0 := ⟨fun _ _ u => u.1⟩
scoped instance (priority := 430) [h : Ev E v x ctx c m] : Ev E v x ctx0 c m := h.as fun _ u => u.1
scoped instance [h : Ev E v x ctx0 c m] : Ev E v x.t view (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) := h.place 0 fun _ u => u.1
scoped instance [h : Ev E v x ctx0 c m] : Ev E v x.i (seatOf x.t) (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) := h.place 1 fun _ u => u.2.1
scoped instance [h : Ev E v x ctx0 c m] : Ev E v x.o (own x.t) (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) := h.place 2 fun _ u => u.2.2
scoped instance [h : Ev E v x ctx c m] : Ev E v (x.t.plan.points x.t x.i x.o) (sides vals) (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) :=
  h.place 3 fun _ u => u.2
variable {t : Task G} {o : PartyState G} [h : Ev E v o (own t) c m]
scoped instance : Ev E v o.streams (atSeats t arcs) (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) :=
  h.place 0 fun _ ⟨_, _, _, e, u⟩ => e ▸ u.1
scoped instance : Ev E v o.received (sides (atSeats t vals)) (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) :=
  h.place 1 fun _ ⟨_, _, _, e, u⟩ => e ▸ ⟨u.2.1.1.1, u.2.1.2.1.1, u.2.1.2.2⟩
scoped instance : Ev E v o.dither diths (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) := h.place 2 fun _ ⟨_, _, _, e, u⟩ => e ▸ u.2.2
end

scoped instance (priority := 1100) {r : _root_.Cost.Rep γ} {y : γ} {f : Party G → γ} {i : Party G} [Source v f] [h : Ev E v f (sparse y r) c m]
    [h' : Ev E v i (sized b) c' m'] : Ev E v (f i) r (ap .get (.comp .snd c) c') (m + 1 + 1 + m' + 1 + 2 * b + 1) :=
  (h.comp (r' := table r) (e' := f) fun _ ⟨_, _, u⟩ => ⟨_, _, rfl, u.2.1, le_rfl⟩).op .get h' fun _ _ hu hu' =>
    ⟨hu'.1 ▸ hu i, Nat.mul_le_mul_left 2 hu'.2⟩
scoped instance {p : PairStreams × PairStreams} [h : Ev E v p arcs c m] : Ev E v p.1 arc (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1.1, le_rfl⟩
scoped instance {p : PairStreams × PairStreams} [h : Ev E v p arcs c m] : Ev E v p.2 arc (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1.2, le_rfl⟩
scoped instance {x : Bool} [h : Ev E v (0, x) (sized b) c m] : Ev E v (Use.point x) (sized b) c m := h.as fun _ => id
scoped instance {x : Bool} [h : Ev E v (1, x) (sized b) c m] : Ev E v (Use.deal x) (sized b) c m := h.as fun _ => id
scoped instance [h : Ev E v (2, n % lit 32) (sized b) c m] : Ev E v (Use.opening (.ofNat 32 n)) (sized b) c m := h.as fun _ => id
scoped instance : Ev E v Use.rounding (sized 3) (.num 3) 3 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
end MoulinHelped.Adaptive.Code.Early
