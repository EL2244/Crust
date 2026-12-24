import MoulinMajority.Counted.Proof.Programs.BackDithLaw
import MoulinMajority.Counted.Proof.Programs.ByteStub
import MoulinMajority.Counted.Proof.Programs.RelaySpec
import MoulinMajority.Counted.Proof.Programs.SeatCode
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Relay
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' : Code} {a b j n m m' m'' : ℕ} {t t' : Shelf G}

abbrev hid : _root_.Cost.Rep ℕ := sized 292
abbrev secret : _root_.Cost.Rep (ℕ ⊕ Bytes) := either hid (sized 520)
abbrev getCode (i : ℕ) (c : Code) : Code := .comp (ap .get .snd (.num i)) c
theorem hid_of {x : ℕ} (h : upto j x w) (l : j ≤ 2 ^ 290) : hid x w := sized_num.2 ⟨h.1, size_lt.2 (by have := h.2; omega)⟩
abbrev setCode (i : ℕ) (c c' : Code) : Code :=
  .comp (.pair (.comp .fst .fst) (ap .put (.comp .snd .fst) (.pair (.num i) .snd))) (.pair c c')
theorem ev_next {x : ℕ} (h : Ev E v x hid c m) (l : x < j) : Ev E v (x + 1) (upto j) (ap .add c (.num 1)) (m + 2 + 1 + 294 + 1) :=
  (inferInstance : Ev E v (x + 1) _ _ _).as fun _ g => ⟨g.1, l⟩
abbrev namedCode : Code := .comp (.ite .id (.pair (.num 1) (ap .sub .id (.num 1))) (.num 0)) (ap .get (.comp .fst (.comp .fst .fst)) .snd)
theorem ev_named {y : Bytes} {u : Val} (h : namedAt a t.named w.fst.fst) (g : sized b y u) :
    Ev E (pair w u) (t.named y) (maybe (sized 301)) namedCode (2 * b + 330) := by
  have A : Ev E (pair w u) () (fun _ x => x = w.fst.fst.get (code y).path) (ap .get (.comp .fst (.comp .fst .fst)) .snd) (2 * b + 8) :=
    ⟨_, _, rfl, by rw [g.1]; rfl, by have := g.2; simp only [Val.snd]; omega⟩
  refine (A.comp (m' := 320) fun x e => ?_).le (by omega)
  obtain ⟨k, p, q⟩ := h.2.2 (code y)
  have r := h.2.1 y
  subst e; rw [p] at r ⊢
  have K : Ev E (num k) k (sized 301) .id 1 := ev_id (sized_num.2 ⟨rfl, by omega⟩)
  refine (K.branch (p := t.named y ≠ none) (fun _ e => ?_) (fun e => ?_) (m'' := 1) fun e => ?_).le (m := 1 + max 311 1 + 1) (by decide)
  · rw [e.1, show code k = num k from rfl, r]; cases t.named y <;> simp
  · obtain ⟨d, o⟩ := Option.ne_none_iff_exists'.1 e
    rw [o] at r ⊢; cases r
    exact (((inferInstance : Ev E _ (d + 1 - 1) _ _ _).tag 1 fun _ g => ⟨rfl, g⟩)).le (by decide)
  · rw [not_not.1 e]; exact ⟨_, _, rfl, rfl, le_rfl⟩
abbrev heldCode : Code := .comp (.ite .id (.pair (.num 1) .id) (.num 0)) (ap .get (.comp .snd (.comp .snd (.comp .fst .fst))) .snd)
theorem stream_ne {s : Stream} (h : stream s w) : w ≠ num 0 := fun e => by
  have := h.2 0 (by decide); rw [e, get_zero] at this; exact bytes_ne _ this.symm
theorem ev_held {x : Key} {u : Val} (h : heldAt n t.held w.fst.snd) (g : sized b x u) :
    Ev E (pair w u) (t.held x) (maybe stream) heldCode (2 * b + 20) := by
  have A : Ev E (pair w u) () (fun _ z => z = w.fst.snd.snd.get (code x).path) (ap .get (.comp .snd (.comp .snd (.comp .fst .fst))) .snd)
      (2 * b + 10) := ⟨_, _, rfl, by rw [g.1]; rfl, by have := g.2; simp only [Val.snd]; omega⟩
  refine (A.comp (m' := 6) fun z e => ?_).le (by omega)
  have r := h.2.2.1 x
  simp only [← e] at r
  refine ((ev_id (r := fun _ y => y = z) (x := ()) rfl).branch (p := t.held x ≠ none) (fun _ e => ?_) (fun e => ?_) (m' := 4) (m'' := 1)
    fun e => ?_).le (by decide)
  · subst e; cases o : t.held x <;> rw [o] at r
    exacts [by simpa using r, by simpa using stream_ne r]
  · obtain ⟨d, o⟩ := Option.ne_none_iff_exists'.1 e
    rw [o] at r ⊢; exact ⟨_, _, rfl, ⟨rfl, r⟩, by decide⟩
  · rw [not_not.1 e]; exact ⟨_, _, rfl, rfl, le_rfl⟩
end MoulinMajority.Counted.Programs.Relay
