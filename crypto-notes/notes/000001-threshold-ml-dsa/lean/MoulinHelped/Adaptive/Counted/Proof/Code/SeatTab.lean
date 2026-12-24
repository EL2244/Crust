-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.SeatTab`.
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatTask
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {α γ δ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β β' π : ℕ}
variable {t : Task G} {r r' : _root_.Cost.Rep γ} {f : Party G → γ} {j : Party G} {x : γ} {l : List (Party G)} {S : Finset (Party G)}

section
variable {g : Bool → γ}
theorem _root_.Cost.Ev.sides (h : Ev E v (g false) r c m) (h' : Ev E v (g true) r c' m') : Ev E v g (sides r) (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, e, p, q⟩ => e ▸ ⟨p, q, rfl⟩
end

class Among (t : Task G) (j : Party G) : Prop where out : j ∈ seats t
def seatIn (t : Task G) : _root_.Cost.Rep (Party G) := fun j w => seat j w ∧ j ∈ seats t
instance {z : Held (seatIn t)} : Among t z.a := ⟨z.ok.2⟩
instance : _root_.Cost.Sub (seatIn t) seat := ⟨fun _ _ h => h.1⟩
instance (priority := 430) [h : Ev E v j (seatIn t) c m] : Ev E v j seat c m := h.as fun _ u => u.1
theorem many_among : ∀ {l : List (Party G)} {w}, many seat n l w → (∀ j ∈ l, j ∈ seats t) → many (seatIn t) n l w
  | [], _, h, _ => many_nil.2 (many_nil.1 h)
  | j :: l, _, h, e => by
    obtain ⟨u, y, rfl, p, q⟩ := h.split
    exact (many.cons ⟨p, e j (by simp)⟩ (many_among q fun i s => e i (by simp [s]))).le h.1
theorem _root_.Cost.Ev.among (h : Ev E v l (many seat n) c m) (e : ∀ j ∈ l, j ∈ seats t) : Ev E v l (many (seatIn t) n) c m :=
  h.as fun _ u => many_among u e

theorem _root_.Cost.Ev.atParty (h : Ev E v f (atSeats t r) c m) (h' : Ev E v j (sized b) c' m') (e : j ∈ seats t) :
    Ev E v (f j) r (ap .get c c') (m + m' + 1 + 2 * b + 1) :=
  h.op .get h' fun _ _ u u' => ⟨u'.1 ▸ u j e, Nat.mul_le_mul_left 2 u'.2⟩
instance (priority := 410) [Source v f] [h : Ev E v f (atSeats t r) c m] [e : Among t j] [h' : Ev E v j (sized b) c' m'] :
    Ev E v (f j) r (ap .get c c') (m + m' + 1 + 2 * b + 1) := h.atParty h' e.out
instance [Zero γ] [h : Blank r 0] : Blank (atSeats t r) 0 := ⟨fun _ _ => (get_zero _).symm ▸ h.out⟩
instance (priority := 430) [h : Ev E v f (sparse x r) c m] : Ev E v f (table r) (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ ⟨_, _, _, u, _⟩ => ⟨_, _, rfl, u, le_rfl⟩
instance [h : Blank r x] : Blank (sparse (G := G) x r) fun _ => x :=
  ⟨by decide, ∅, Blank.out, fun _ => (get_zero _).symm ▸ h.out, fun _ _ => rfl⟩
instance [Zero γ] [h : Blank r 0] : Blank (sparse (G := G) 0 r) 0 := ⟨by decide, ∅, Blank.out, fun _ => (get_zero _).symm ▸ h.out, fun _ _ => rfl⟩
instance [Zero γ] [Blank r 0] : Ev E v (0 : Party G → γ) (sparse 0 r) (.num 0) 1 := Ev.blank
instance [Blank r x] : Ev E v (fun _ : Party G => x) (sparse x r) (.num 0) 1 := Ev.blank
abbrev mostlyCode : Code := .comp (.ite .snd (.comp .snd .snd) .fst) (.pair (.comp .fst .fst) (ap .get (.comp .snd .fst) .snd))
instance (priority := 410) [Source v f] [h : Ev E v f (mostly r) c m] [h' : Ev E v j (sized b) c' m'] :
    Ev E v (f j) r (.comp mostlyCode (.pair c c')) (m + m' + 1 + (2 * b + 16) + 1) :=
  (h.two h').comp fun _ ⟨u, y, e, p, q⟩ => by
    obtain ⟨rfl, q⟩ := q; subst e
    have s := p.2 j
    dsimp only at s
    refine (Ev.comp (e := ()) (r := fun _ z => z = pair u.fst (u.snd.get (code j).path)) (m := 2 * b + 10) (m' := 5)
      ⟨_, 3 + (3 + 1 + 1 + 2 * (code j).size + 1) + 1, rfl, rfl, by dsimp only at q; omega⟩ fun _ e => ?_).le (by omega)
    subst e
    by_cases g : u.snd.get (code j).path = num 0
    · rw [g]; exact ⟨_, _, run_else (m := 1) (n := 1) rfl rfl, by rw [if_pos g] at s; exact s, by omega⟩
    · exact ⟨_, _, run_then (m := 1) (n := 3) rfl g rfl, by rw [if_neg g] at s; exact s, le_rfl⟩
instance (priority := 900) [Zero γ] [Blank r 0] [Le 1 b] : Ev E v (0 : Party G → γ) (fits b (table r)) (.num 0) 1 := Ev.blank

def cells (l : List (Party G)) (s : ℕ) (r : _root_.Cost.Rep γ) : _root_.Cost.Rep (Party G → γ) := fun f w =>
  (∀ j ∈ l, r (f j) (w.get (code j).path)) ∧ (∀ j ∉ l, w.get (code j).path = num 0) ∧ w.size ≤ l.length * (1028 + s) + 1
abbrev cellsCode (c c' : Code) : Code := walk c (.num 0) (ap .put (.comp .snd .fst) (.pair .snd (atCell c')))
theorem evCells {ρ : _root_.Cost.Rep (Party G)} [p : _root_.Cost.Sub ρ seat] [N : Narrow' r s] (h : Ev E v l (many ρ n) c m)
    (h' : ∀ z : Held ρ, z.a ∈ l → Ev E (pair v z.w) (f z.a) r c' m') :
    Ev E v f (cells l s r) (cellsCode c c') (m + 1 + n * (m' + 530 + n.size + 23) + 16) :=
  Ev.walk (x := ()) (s₀ := fun _ u => u = num 0) (fun d => cells d s r f) h ⟨_, _, rfl, rfl, le_rfl⟩
    (fun _ e => e ▸ ⟨by simp, fun _ _ => get_zero _, by simp [Val.size]⟩)
    (fun d y _ e u z g g' => ((Ev.soFar (e := ()) (s := fun _ a => a = z) rfl).op (k := 514) .put
      ((ev_snd (r := fun _ a => a = u) (x := ()) rfl).two (h' ⟨y, u, g⟩ (by simp [e])).atCell) fun _ _ e₁ ⟨_, a, e₂, e₃, q⟩ => by
        obtain ⟨e₄, g⟩ := p.out _ _ g
        subst e₂ e₃ e₄; obtain rfl := e₁.symm
        refine ⟨⟨fun i s => ?_, fun i s => ?_, ?_⟩, Nat.mul_le_mul_left 2 g⟩
        · show r _ ((z.put (code y).path a).get _); rw [get_put]; split_ifs with e'
          · rw [Inj.out e']; exact q
          · exact g'.1 i ((List.mem_append.1 s).resolve_right fun s => e' (by rw [List.mem_singleton.1 s]))
        · show (z.put (code y).path a).get _ = _
          rw [get_put, if_neg fun e' => s (by simp [Inj.out e'])]; exact g'.2.1 i fun s' => s (by simp [s'])
        · have := size_put a (code y).path z; have := length_path (code y); have := N.out _ _ q; have := g'.2.2
          show (z.put (code y).path a).size ≤ _; rw [List.length_append, List.length_singleton, Nat.succ_mul]; omega).le (by omega))
    fun _ u => u
theorem cells.size (h : cells l s r f w) (e : l.length ≤ 256) (e' : s ≤ 2 ^ 30 + 2 ^ 29) : w.size + 2 ^ 37 ≤ 2 ^ 39 + 2 ^ 19 := by
  have := h.2.2; have := Nat.mul_le_mul e (Nat.add_le_add_left e' 1028); omega
theorem cells.atSeats (h : cells (seats t) s r f w) : Code.atSeats t r f w := h.1
theorem cells.table (h : cells l s r f w) (e : ∀ j ∉ l, r (f j) (num 0)) : _root_.Cost.table r f w := fun j => by
  by_cases u : j ∈ l; exacts [h.1 j u, h.2.1 j u ▸ e j u]
variable [Fair G]
theorem evSparse [N : Narrow' r s] [z : Blank r x] (h : Ev E v S seatSet c m)
    (h' : ∀ z : Held seat, z.a ∈ S → Ev E (pair v z.w) (f z.a) r c' m') (e : ∀ j ∉ S, f j = x) (e' : s ≤ 2 ^ 30 + 2 ^ 29) :
    Ev E v f (sparse x r) (.pair c (cellsCode c c')) (2 * m + 256 * m' + 2 ^ 18) :=
  ((h.two (evCells (evSort (h := h)) fun z u => h' z (by simpa using u))).as fun _ ⟨u, y, e₁, p, q⟩ => by
    subst e₁
    have := q.size (by simpa using p.2) e'; have := Narrow'.out _ _ p
    exact ⟨by change u.size + y.size + 1 ≤ _; omega, S, p, q.table fun j s => by show r (f j) _; rw [e j (by simpa using s)]; exact z.out, e⟩).le (by
      simp only [sizes]; omega)
omit [Fair G] in
theorem evMostly {ρ : _root_.Cost.Rep (Party G)} [_root_.Cost.Sub ρ seat] [N : Narrow' r s] (h : Ev E v l (many ρ 256) c m)
    (h' : ∀ z : Held ρ, z.a ∈ l → Ev E (pair v z.w) (f z.a) r c' m') (h'' : Ev E v x r c'' m'') (e : ∀ j ∉ l, f j = x) (e' : s ≤ 2 ^ 30) :
    Ev E v f (mostly r) (.pair c'' (cellsCode c (.pair (.num 1) c'))) (m + m'' + 256 * m' + 2 ^ 18) :=
  have : Narrow' (fun y w => ∃ u, w = pair (num 1) u ∧ r y u) (s + 3) := ⟨fun _ _ ⟨u, e, p⟩ => e ▸ size_tag le_rfl (N.out _ _ p)⟩
  ((h''.two (evCells (r := fun y w => ∃ u, w = pair (num 1) u ∧ r y u) h fun z u => (h' z u).tag 1 fun u p => ⟨u, rfl, p⟩)).as
    fun _ ⟨u, y, e₁, p, q⟩ => by
    subst e₁
    have := q.size h.long (by omega); have := N.out _ _ p
    refine ⟨by change u.size + y.size + 1 ≤ _; omega, fun j => ?_⟩
    by_cases s : j ∈ l
    · obtain ⟨a, e₂, g⟩ := q.1 j s; simpa [Val.snd, e₂] using g
    · simpa [Val.snd, Val.fst, q.2.1 j s, e j s] using p).le (by simp only [sizes]; omega)
omit [Fair G] in
theorem _root_.Cost.Ev.setSeat {d : DecidableEq (Party G)} (h : Ev E v f (atSeats t r) c m) (h' : Ev E v j (sized b) c' m') (h'' : Ev E v x r c'' m'') :
    Ev E v (Function.update f j x) (atSeats t r) (ap .put c (.pair c' c'')) (m + (m' + m'' + 1) + 1 + 2 * b + 1) :=
  h.op .put (h'.two h'') fun y _ p ⟨u, u', e, q, q'⟩ => by
    subst e; refine ⟨fun i s => ?_, Nat.mul_le_mul_left 2 q.2⟩
    show r _ ((y.put u.path u').get _)
    rw [q.1, get_put]
    by_cases e : i = j
    · subst e; rw [if_pos rfl, Function.update_self]; exact q'
    · rw [if_neg fun e' => e (Inj.out e'), Function.update_of_ne e]; exact p i s
end MoulinHelped.Adaptive.Code
