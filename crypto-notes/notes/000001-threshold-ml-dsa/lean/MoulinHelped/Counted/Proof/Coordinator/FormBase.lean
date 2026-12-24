import MoulinHelped.Counted.Proof.Coordinator.FormShape
import MoulinHelped.Counted.Proof.Programs.ByteFieldStub
import MoulinHelped.Counted.Proof.Programs.SeatTab
import MoulinHelped.Counted.Proof.Programs.WireTab
open Cost MoulinHelped.ByteBlame MoulinHelped.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Cheaters.Form
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinHelped.ByteBlame (Parts sentForm)
variable {G : Setup} {k : Kit G} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ}
  {l : Link G} {t : Task G} {i j : Party G} {f : Field G}
open MoulinHelped.Counted.Programs.Wire (wl)
open MoulinHelped.Counted.Programs.Byte (tagOf formOf byOf countOf)

theorem evAs {x y : X} {r : Cost.Rep X} (e : x = y) (h : Ev E v y r c m) : Ev E v x r c m := e ▸ h
theorem evFst {x : X × Y} {r r'} (h : Ev E v x (Cost.both r r') c m) : Ev E v x.1 r (.comp .fst c) (m + 1 + 1) := inferInstance

section
variable {x : X} {r : Cost.Rep X}
theorem varAt (n : ℕ) (p : r x (place n w)) : Var w x r (.comp (placeCode n) .id) (1 + (2 * n + 1) + 1) :=
  ⟨fun _ => (ev_id (r := fun _ u => u = w) (x := ()) rfl).place n fun _ e => e ▸ p⟩
theorem var1 (p : r x w.snd) : Var w x r .snd 1 := ⟨fun _ => ⟨_, _, rfl, p, le_rfl⟩⟩
theorem var3 (p : r x w.snd.snd.snd) : Var w x r (.comp .snd (.comp .snd .snd)) 5 := ⟨fun _ => ⟨_, _, rfl, p, le_rfl⟩⟩
theorem varIn (h : Var w x r c n) (v : Val) : Var (pair v w) x r (.comp c .snd) (1 + n + 1) :=
  ⟨fun E => (ev_snd (r := fun _ u => u = w) (x := ()) rfl).comp fun _ e => e ▸ h.out E⟩
end

theorem many_in {L : List X} {r : Cost.Rep X} (h : many r n L w) : many (fun x u => r x u ∧ x ∈ L) n L w :=
  (many_imp h fun x hx u g => ⟨g, hx⟩).le h.1
abbrev mapCode (c c' : Code) : Code := Cost.walk (Cost.walk c (.num 0) (.pair (atCell c') (.comp .snd .fst))) (.num 0) (.pair .snd (.comp .snd .fst))
theorem evMap {L : List X} {r : Cost.Rep X} {g : X → Y} {r' : Cost.Rep Y} (h : Ev E v L (many r n) c m)
    (h' : ∀ z : Cost.Held r, z.a ∈ L → Ev E (pair v z.w) (g z.a) r' c' m') :
    Ev E v (L.map g) (many r' n) (mapCode c c') (m + n * (m' + 2 * n.size + 61) + 34) := by
  have := (h.as (r' := many (fun x u => r x u ∧ x ∈ L) n) (e' := L) fun _ => many_in).revMap fun z => h' ⟨z.a, z.w, z.ok.1⟩ z.ok.2
  exact ((inferInstance : Ev E v (L.map g).reverse.reverse _ _ _).as fun _ u => by simpa using u).le (by ring_nf; omega)
theorem evCopies {L : List X} {r : Cost.Rep X} {y : Y} {r' : Cost.Rep Y} (h : Ev E v L (many r n) c m) (h' : Ev E v y r' c' m') :
    Ev E v (L.map fun _ => y) (many r' n) (mapCode c (.comp c' .fst)) (m + n * (m' + 2 * n.size + 63) + 34) :=
  (evMap h fun _ _ => h'.inRound).le (by ring_nf; omega)
instance {d : X} {L : List X} {r} [h : Ev E v (L.getD 0 d) r c m] : Ev E v (L.headD d) r c m := by cases L <;> exact h
instance {L : List X} {g : X → Option Y} {r} [h : Ev E v (L.filterMap g).head? r c m] : Ev E v (L.findSome? g) r c m :=
  List.head?_filterMap ▸ h
theorem lookup_find {d : BEq X} [LawfulBEq X] (x : X) : ∀ L : List (X × Y), L.lookup x = (L.find? fun y => decide (y.1 = x)).map (·.2)
  | [] => rfl
  | (y, z) :: L => by
    rw [List.lookup_cons, List.find?_cons, lookup_find x L]
    by_cases e : x = y
    · simp [e]
    · simp [beq_false_of_ne e, Ne.symm e]
instance {d : PLift (BEq X)} [@LawfulBEq X d.down] {x : X} {L : List (X × Y)} {r}
    [h : Ev E v ((L.find? fun y => decide (y.1 = x)).map (·.2)) r c m] : Ev E v (@List.lookup X Y d.down x L) r c m :=
  lookup_find (d := d.down) x L ▸ h
def only [Data X] (L : List X) (r : Cost.Rep Y) : Cost.Rep (X → Y) := fun g w =>
  ∀ j, (j ∈ L → r (g j) (w.get (code j).path)) ∧ (j ∉ L → w.get (code j).path = num 0)
theorem evOnly [Data X] [i : Inj X] {L : List X} {g : X → Y} {r : Cost.Rep Y} (h : Ev E v L (many (sized b) n) c m)
    (h' : ∀ z : Cost.Held (sized b), z.a ∈ L → Ev E (pair v z.w) (g z.a) r c' m') :
    Ev E v g (only L r) (Wire.onCode c c') (m + 17 + n * (m' + 2 * b + n.size + 40)) := by
  refine (h.walk (fun d u => only d r g u) (x := ()) (m'' := m' + 2 * b + 17) evEnd
    (fun _ p => p ▸ fun _ => ⟨nofun, fun _ => get_zero _⟩) (fun d y l e u t' p p' => ?_) fun _ => id).le (by ring_nf; omega)
  refine ((Ev.soFar p').op .put (k := 2 * b) ((ev_snd p).two (h' ⟨y, u, p⟩ (by simp [e])).atCell) ?_).le (by omega)
  rintro o _ p ⟨_, x, rfl, ⟨rfl, hy⟩, p'⟩
  dsimp only at hy
  refine ⟨fun j => ?_, by simp only [Op.run, Val.fst]; omega⟩
  simp only [Op.run, Val.fst, Val.snd, get_put, i.out.eq_iff, List.mem_append, List.mem_singleton]
  split_ifs with e
  · subst e; exact ⟨fun _ => p', fun g => (g (.inr rfl)).elim⟩
  · exact ⟨fun g => (p j).1 (g.resolve_right e), fun g => (p j).2 fun g' => g (.inl g')⟩

theorem evIn [Programs.Fair G] {L : List (Party G)} (h : Ev E v L (many (sized b) n) c m) (e : L ⊆ seats t) (e' : L.length ≤ s) :
    Ev E v L (many (seatIn t) s) c m :=
  h.as fun _ u => (many_imp u fun x hx _ g => ⟨⟨g.1, g.1 ▸ seat_size x⟩, e hx⟩).le e'
theorem only_at {g : Party G → Y} {r : Cost.Rep Y} (B : Batch l) (h : only l.task.partyList r g w) : atSeats l.task r g w :=
  fun j e => (h j).1 (seats_eq B ▸ e)
theorem only_table {g : Party G → Y} {r : Cost.Rep Y} {L} (h : only L r g w) (e : ∀ j ∉ L, r (g j) (num 0)) : table r g w := fun j => by
  by_cases p : j ∈ L
  exacts [(h j).1 p, (h j).2 p ▸ e j p]
instance (priority := 440) {p : ByteBlame.Parts G} [h : Ev E v p parted c m] : Ev E v p (many (Cost.both field (many piece 129)) 4) c m := h.as fun _ u => u.1
instance (priority := 440) {y : Party G → ByteBlame.Parts G} [h : Ev E v y (msgs t) c m] : Ev E v y (atSeats t parted) c m := h.as fun _ u => u.1
theorem has_link {r : ℕ → Task G → Cost.Rep X} {x : Link G × X} (h : onLink r β x w) : Has (Cost.both (wl β) (r β x.1.task)) x w := ⟨h.1.1, h.2⟩

variable (G) in
abbrev Forms (s : ℕ) (r : ℕ → Cost.Rep X) (f : X → Y) (r' : ℕ → X → Cost.Rep Y) (P : Programs.Poly) : Prop := Made s fun c =>
  ∀ (k : Kit G) (E : Library) (β π : ℕ) [Lends E G k β π] x w, r β x w → Ev E w (f x) (r' β x) c (P.pure β π)
section
variable {r : ℕ → Cost.Rep X} {g : X → Y} {r' : ℕ → X → Cost.Rep Y} {P : Programs.Poly}
theorem Forms.makes (H : Forms G s r g r' P) (k : Kit G) : Makes k s r g r' P := let ⟨c, h, e⟩ := H; ⟨c, h k, e⟩
theorem Forms.call (H : Forms G s r g r' P) [Lends E G k β π] {x : X} (h : Ev E v x (r β) c m) :
    Ev E v (g x) (r' β x) (.comp (Made.code H) c) (m + P.pure β π + 1) := h.comp fun w e => Made.spec H k E β π x w e
end
theorem evOn {r : ℕ → Task G → Cost.Rep X} {x : X} (F : Batch l ∧ 2 ^ 29 ≤ β) (h : Ev E v l (wl β) c m) (h' : Ev E v x (r β l.task) c' m') :
    Ev E v (l, x) (onLink r β) (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, p, q⟩ => e ▸ ⟨⟨p, F⟩, q⟩
variable (G) in
theorem fields_forms : Forms G (9 * 2 ^ 15) wl (Link.fields (G := G)) (fun _ _ => fields) ⟨2 ^ 30 + 2 ^ 19, 0, 0, 530, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have A : Ev E w (x.task.rounds.getD x.n []) fields _ _ := have : Ev E w x.task.rounds _ _ _ := inferInstance; Ev.want
    have B : Ev E w (x.attempts, x.live, x.taken) (Cost.both (upto 32) (Cost.both (upto 32) (upto 32))) _ _ := Ev.want
    have B : Ev E w (onlineRounds x.task x.attempts x.live x.taken) _ _ _ := inferInstance
    have B : Ev E w ((onlineRounds x.task x.attempts x.live x.taken).getD (x.n - x.start) []) fields _ _ := Ev.want
    have C : Ev E w (x.attempts, x.live) (Cost.both (upto 32) (upto 32)) _ _ := Ev.want
    have C : Ev E w (fastRounds x.task x.attempts x.live) _ _ _ := inferInstance
    have C : Ev E w ((fastRounds x.task x.attempts x.live).getD (x.n - x.start) []) fields _ _ := Ev.want
    apply Ev.le
    · unfold Link.fields; rw [apply_ite (List.getD · _ _)]; exact Ev.want
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance [Lends E G k β π] [h : Ev E v l (wl β) c m] : Ev E v l.fields fields (.comp (Made.code (fields_forms G)) c)
    (m + Poly.pure ⟨2 ^ 30 + 2 ^ 19, 0, 0, 530, 0, 0, 0, 0⟩ β π + 1) := (fields_forms G).call h
instance (priority := 1100) [h : Ev E v f field c m] : Ev E v (formOf f) form (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) :=
  h.place 3 fun _ u => u.1.2.2.2.1
instance (priority := 1100) [h : Ev E v f field c m] : Ev E v (countOf f) (upto long) (.comp (placeCode 6) c) (m + (2 * 6 + 1) + 1) :=
  h.place 6 fun _ u => u.1.2.2.2.2.2.2.1
end MoulinHelped.Counted.Cheaters.Form
