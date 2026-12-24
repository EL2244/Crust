import Rime.Counted.Proof.KeyBox.Base
import Rime.Counted.Proof.Library.Tables.Grow
open Cost
noncomputable section
set_option synthInstance.maxSize 2000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace Rime.Counted.KeyBox
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Rime.Counted.Library.Tables (Since Tab)
variable {x : Caps} {E : Library} {φ : Fees} {v w a : Val} {α : Type} {b i j j' m m' m'' : ℕ} {c c' c'' : Code} {s s' : Box' x.T}

abbrev madeRep : _root_.Cost.Rep (ℕ → Option (Party x.G × Key)) := table (maybe (both party key))
abbrev sentRep : _root_.Cost.Rep (Party x.G → Party x.G → Option (B 1568 × Key × Dig)) := table (table (maybe (both (sized 12546) (both key dig))))
abbrev seenRep : _root_.Cost.Rep ((Party x.G → Key) × Key × Dig × Mat) := both (sized 1296) (both key (both dig matrix))
abbrev tossRep : _root_.Cost.Rep (Key × Dig × (Party x.G → Key) × (Party x.G → Dig)) := both key (both dig (both (sized 1296) (sized 2576)))
abbrev imageRep : _root_.Cost.Rep (Dig × List (Vec 6 Fq) × Dig × List Rime.Wide) := both dig (both (many six 10) (both dig (many wides 10)))
abbrev closedRep : _root_.Cost.Rep (List (Party x.G × Dig × Dig)) := many (both party (both dig dig)) 5
abbrev linksRep : _root_.Cost.Rep (Party x.G × ℕ × ℕ → Masked.Link x.ρ x.W) := table linked
def field (x : Caps) (j : ℕ) : ℕ → _root_.Cost.Rep (Box' x.T)
  | 0 => fun s => asSet s.roots | 1 => fun s u => madeRep s.made u ∧ ∀ m y, s.made m = some y → m < x.W.qRun
  | 2 => fun s => asSet s.watched | 3 => fun s => maybe cnt s.mine | 4 => fun s => asSet s.past
  | 5 => fun s => maybe (table cnt) s.star | 6 => fun s => table (maybe dig) s.kem | 7 => fun s => maybe seenRep s.seen
  | 8 => fun s => sentRep s.sent | 9 => fun s => asSet s.taken | 10 => fun s => asSet s.kidded
  | 11 => fun s u => asSet (s.shown.map (·.1)) u ∧ (s.shown.map (·.1)).Nodup ∧ ∀ p ∈ s.shown, p.1 < x.W.qRun
  | 12 => fun s => maybe (maybe (both (sized 7) (pairs 9))) s.piece | 13 => fun s => maybe (sized (2 ^ 21)) s.listed
  | 14 => fun s => maybe (sized 384021) s.img | 15 => fun s => table (maybe (both pieces (sized 1296))) s.shares
  | 16 => fun s => asSet s.macs | 17 => fun s u => closedRep s.closed u ∧ (s.closed.map (·.1)).Nodup
  | 18 => fun s => maybe group s.group | 19 => fun s => linksRep s.links | 20 => fun s => recordAt (2 * j) s.log
  | 21 => fun s => sized 2 s.lost | 22 => fun s => sized 2 s.won | _ => any
abbrev tab (w : Val) : Val := w.snd.snd.snd.fst
def dataIn (a : Val) (j : ℕ) : _root_.Cost.Rep (Keygen.Data x.G) := fun d w => dataAt j d w ∧ Since 258 a (tab w) ∧ (tab w).fst.nat ≤ d.shown.length
def boxAt (a : Val) (j : ℕ) : _root_.Cost.Rep (Box' x.T) := fun s w => dataIn a j s.data w.fst ∧ ∀ i, field x j i s (w.snd.get (num i).path)
theorem dataAt_mono {d : Keygen.Data x.G} (h : dataAt j d w) (e : j ≤ j') : dataAt j' d w :=
  let ⟨t, p, q, r⟩ := h; ⟨t, p, ⟨q.1.mono le_rfl le_rfl e, q.2⟩, r⟩
theorem boxAt.mono (h : boxAt a j s w) (e : j ≤ j') : boxAt a j' s w := by
  refine ⟨⟨dataAt_mono h.1.1 e, h.1.2⟩, fun i => ?_⟩
  have := h.2 i
  unfold field at *; split at this
  case h_21 => exact this.mono (by omega)
  all_goals exact this
instance : _root_.Cost.Sub (boxAt a j : _root_.Cost.Rep (Box' x.T)) (boxAt a (j + 1)) := ⟨fun _ _ h => h.mono j.le_succ⟩
theorem boxAt.data (h : boxAt a j s w) : dataAt j s.data w.fst := h.1.1
theorem boxAt.since (h : boxAt a j s w) : Since 258 a w.fst.snd.snd.snd.fst := h.1.2.1
theorem since_iff (a : Val) : (fun (j _ : ℕ) (s : Box' x.T) w => boxAt (num 0) j s w ∧ Since 258 a w.fst.snd.snd.snd.fst) = fun j _ => boxAt a j := by
  funext j _ s w
  refine propext ⟨fun h => ⟨⟨h.1.1.1, h.2, h.1.1.2.2⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.1, ?_, h.1.2.2⟩, h.2⟩, h.since⟩⟩
  obtain ⟨t, e, q, -⟩ := h.1.1
  rw [tab, e]; exact q.1.2.2.2
theorem boxAt.made (h : boxAt a j s w) {m y} (e : s.made m = some y) : m < x.W.qRun := (h.2 1).2 m y e

abbrev getCode (i : ℕ) (c : Code) : Code := .comp (ap .get .snd (.num i)) c
theorem ev_field (i : ℕ) (h : Ev E v s (boxAt a j) c m) (l : i < 2 ^ 5 := by decide) : Ev E v s (field x j i) (getCode i c) (m + 22) :=
  (h.comp (m' := 21) fun w g => ⟨_, _, rfl, g.2 i, by have := Nat.size_le.2 l; simp only [Val.size, Val.snd]; omega⟩).le (by omega)
section
variable [h : Ev E v s (boxAt a j) c m]
instance : Ev E v s.roots asSet (getCode 0 c) (m + 22) := (ev_field 0 h).as fun _ => id
instance : Ev E v s.made madeRep (getCode 1 c) (m + 22) := (ev_field 1 h).as fun _ g => g.1
instance : Ev E v s.watched asSet (getCode 2 c) (m + 22) := (ev_field 2 h).as fun _ => id
instance : Ev E v s.mine (maybe cnt) (getCode 3 c) (m + 22) := (ev_field 3 h).as fun _ => id
instance : Ev E v s.past asSet (getCode 4 c) (m + 22) := (ev_field 4 h).as fun _ => id
instance : Ev E v s.star (maybe (table cnt)) (getCode 5 c) (m + 22) := (ev_field 5 h).as fun _ => id
instance : Ev E v s.kem (table (maybe dig)) (getCode 6 c) (m + 22) := (ev_field 6 h).as fun _ => id
instance : Ev E v s.seen (maybe seenRep) (getCode 7 c) (m + 22) := (ev_field 7 h).as fun _ => id
instance : Ev E v s.sent sentRep (getCode 8 c) (m + 22) := (ev_field 8 h).as fun _ => id
instance : Ev E v s.taken asSet (getCode 9 c) (m + 22) := (ev_field 9 h).as fun _ => id
instance : Ev E v s.kidded asSet (getCode 10 c) (m + 22) := (ev_field 10 h).as fun _ => id
instance : Ev E v (s.shown.map (·.1)) asSet (getCode 11 c) (m + 22) := (ev_field 11 h).as fun _ g => g.1
instance : Ev E v s.piece (maybe (maybe (both (sized 7) (pairs 9)))) (getCode 12 c) (m + 22) := (ev_field 12 h).as fun _ => id
instance : Ev E v s.listed (maybe (sized (2 ^ 21))) (getCode 13 c) (m + 22) := (ev_field 13 h).as fun _ => id
instance : Ev E v s.img (maybe (sized 384021)) (getCode 14 c) (m + 22) := (ev_field 14 h).as fun _ => id
instance : Ev E v s.shares (table (maybe (both pieces (sized 1296)))) (getCode 15 c) (m + 22) := (ev_field 15 h).as fun _ => id
instance : Ev E v s.macs asSet (getCode 16 c) (m + 22) := (ev_field 16 h).as fun _ => id
instance : Ev E v s.closed closedRep (getCode 17 c) (m + 22) := (ev_field 17 h).as fun _ g => g.1
instance : Ev E v s.group (maybe group) (getCode 18 c) (m + 22) := (ev_field 18 h).as fun _ => id
instance : Ev E v s.links linksRep (getCode 19 c) (m + 22) := (ev_field 19 h).as fun _ => id
instance : Ev E v s.log (recordAt (2 * j)) (getCode 20 c) (m + 22) := (ev_field 20 h).as fun _ => id
instance : Ev E v s.lost (sized 2) (getCode 21 c) (m + 22) := (ev_field 21 h).as fun _ => id
instance : Ev E v s.won (sized 2) (getCode 22 c) (m + 22) := (ev_field 22 h).as fun _ => id
instance : Ev E v s.data (dataIn a j) (.comp .fst c) (m + 2) := h.comp fun _ g => ⟨_, _, rfl, g.1, le_rfl⟩
end
def part : ℕ → Code | 0 => .fst | i + 1 => .comp (part i) .snd
instance : Sized (part i) (2 * i + 1) := ⟨by induction i <;> simp only [part, Code.size] <;> omega⟩
theorem maybe_code [_root_.Cost.Data α] {r : _root_.Cost.Rep α} {o : Option α} (h : ∀ y ∈ o, r y (code y)) : maybe r o (code o) := by
  cases o; exacts [rfl, ⟨rfl, h _ rfl⟩]
theorem many_tight [_root_.Cost.Data α] [_root_.Cost.Small α b] {l : List α} {k : ℕ} (h : l.length ≤ k) : many (sized b) k l (code l) :=
  (many_code fun _ _ => tight rfl).le h
section
variable {d : Keygen.Data x.G} {r : _root_.Cost.Rep α} {y : α}
theorem ev_part (i : ℕ) (h : Ev E v d (dataAt j) c m) (H : ∀ t, shownAt j d.shown t → d.Fits x.dl → ∃ u k, run E (part i) (Library.Programs.tuple [code (d.rho₀, d.sid₀, d.A₀),
    code d.pid, code d.toss, t, code d.image, code d.si, code (d.image.map (imageBytes x))]) = pure (u, k) ∧ r y u ∧ k ≤ 11) : Ev E v y r (.comp (part i) c) (m + 11 + 1) :=
  h.comp fun _ ⟨t, e, p, q⟩ => e ▸ ⟨H t p q⟩
instance (priority := 900) [h : Ev E v d (dataIn a j) c m] : Ev E v d (dataAt j) c m := h.as fun _ g => g.1
variable [h : Ev E v d (dataAt j) c m]
def heads (d : Keygen.Data x.G) := (d.rho₀, d.sid₀, d.A₀)
instance : Ev E v (heads d) (both key (both dig matrix)) (.comp (part 0) c) (m + 11 + 1) :=
  ev_part 0 h fun _ _ _ => ⟨_, _, rfl, ⟨tight rfl, tight rfl, tight rfl⟩, by decide⟩
instance : Ev E v d.pid (maybe dig) (.comp (part 1) c) (m + 11 + 1) := ev_part 1 h fun _ _ _ => ⟨_, _, rfl, maybe_code fun _ _ => tight rfl, by decide⟩
instance [Lends E x φ] : Ev E v d.toss (maybe tossRep) (.comp (part 2) c) (m + 11 + 1) := have := rowed E
  ev_part 2 h fun _ _ _ => ⟨_, _, rfl, maybe_code fun _ _ => ⟨tight rfl, tight rfl, tight rfl, tight rfl⟩, by decide⟩
instance : Ev E v d.shown (shownAt j) (.comp (part 3) c) (m + 11 + 1) := ev_part 3 h fun _ p _ => ⟨_, _, rfl, p, by decide⟩
instance [Lends E x φ] : Ev E v d.image (maybe imageRep) (.comp (part 4) c) (m + 11 + 1) := have := rowed E
  ev_part 4 h fun _ _ q => ⟨_, _, rfl, maybe_code fun y e => ⟨tight rfl, many_tight ((q.2 y e).1.trans_le (led_le _)), tight rfl,
    many_tight ((q.2 y e).2.trans_le (led_le _))⟩, by decide⟩
instance : Ev E v d.si (maybe (sized 386)) (.comp (part 5) c) (m + 11 + 1) :=
  ev_part 5 h fun _ _ _ => ⟨_, _, rfl, maybe_code fun _ _ => tight rfl, by decide⟩
end
section
variable {r : _root_.Cost.Rep α}
instance {r} [h : Ev E v (heads s.data).1 r c m] : Ev E v s.rho₀ r c m := h
instance {r} [h : Ev E v (heads s.data).2.1 r c m] : Ev E v s.sid₀ r c m := h
instance {r} [h : Ev E v (heads s.data).2.2 r c m] : Ev E v s.A₀ r c m := h
instance {r} [h : Ev E v s.data.pid r c m] : Ev E v s.pid r c m := h
instance {r} [h : Ev E v s.data.toss r c m] : Ev E v s.toss r c m := h
instance {r} [h : Ev E v s.data.image r c m] : Ev E v s.image r c m := h
instance {r} [h : Ev E v s.data.si r c m] : Ev E v s.si r c m := h
end
instance {k : Key} [h : Ev E v s.data.shown (shownAt j) c m] [h' : Ev E v k (sized b) c' m'] : Ev E v (Keygen.named s k) (maybe cnt)
    (.comp (.ite .id (.pair (.num 1) (ap .sub .id (.num 1))) (.num 0)) (ap .get (.comp .snd c) c')) (m + m' + 2 * b + 280) := by
  have A : Ev E v s.shown (fun l u => ∃ t, shownAt j l t ∧ u = t.snd) (.comp .snd c) (m + 1 + 1) := h.comp fun t g => ⟨_, _, rfl, ⟨t, g, rfl⟩, le_rfl⟩
  have B := A.op (z := s.shown.find? (·.2 = k)) (r'' := fun o u => u = o.elim (num 0) (fun p => num (p.1 + 1)) ∧ u.nat.size ≤ 257) (k := 2 * b) .get h'
    fun _ _ ⟨t, g, e⟩ ⟨e', l⟩ => by
      subst e e'
      obtain ⟨i, p, q⟩ := g.1.2.2.1 (code k)
      simp only [Op.run]
      exact ⟨⟨g.2 k, by rw [p]; exact q⟩, Nat.mul_le_mul_left 2 l⟩
  refine (B.comp (m' := 270) fun u g => ?_).le (by omega)
  obtain ⟨e, l⟩ := g
  unfold Keygen.named
  generalize s.shown.find? (·.2 = k) = o at e ⊢
  rcases o with _ | p <;> subst e
  · exact ⟨num 0, _, run_else rfl rfl, rfl, by decide⟩
  · change (p.1 + 1).size ≤ 257 at l
    have : p.1.size ≤ 257 := (Nat.size_le_size p.1.le_succ).trans l
    exact ⟨pair (num 1) (num p.1), _, run_then rfl nofun rfl, ⟨rfl, rfl, (Nat.succ_le_succ this).trans (by decide)⟩, by
      simp only [Option.elim, Val.nat, Val.fst, Val.snd, Nat.size_one]; omega⟩
end Rime.Counted.KeyBox
