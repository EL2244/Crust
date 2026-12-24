import MoulinHelped.Counted.Proof.Programs.Rep
import MoulinHelped.Proof.ByteEncode
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Counted.Programs
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {α : Type} {E : Library} {v w : Val} {c c' : Code} {a b k m m' n N x : ℕ}

def named : Cost.Rep String := fun s w => sized 98 (text s) w
def strings (B k : ℕ) : Cost.Rep (List Bytes) := fun l w => sized B l w ∧ l.length ≤ k
def Form.Ok (f : Form) : Prop := f.length ≤ 6 ∧ (f.map (·.2)).sum ≤ long
def form : Cost.Rep Form := fun f w => many (Cost.both (sized 2) (upto long)) 6 f w ∧ Form.Ok f
abbrev padded : Cost.Rep (Form × ℕ) := Cost.both form (upto 2048)
abbrev seatList : Cost.Rep (List (Party G)) := many cnt 256
def draws (s : Stream) (h : Bool) : Drawn := fun i => s.draw (modulus h) i
def picked : Cost.Rep (Finset ℕ) := fun s w => w = code s ∧ s ⊆ range 64
def rowsOf (s : Stream) (i K : ℕ) : ℕ → ℕ → Bool := fun g n => (Moulin.Engine.nth s (i + (2816 * K * g + n) / 8)).val.testBit (n % 8)
def fieldParts : Field G → ℕ × List (Party G) × List (Party G) × Form × Form × String × ℕ × Bool
  | .nonces => (0, [], [], [], [], "", 0, false) | .ciphertexts s r => (1, s, r, [], [], "", 0, false)
  | .deal b => (2, [], [], [], [], "", 0, b) | .sum s f => (3, s, [], f, [], "", 0, false)
  | .list f => (4, [], [], f, [], "", 0, false) | .echo y s r f g => (5, s, r, f, g, y, 0, false)
  | .batched y x => (6, [], [], [x], [], y, 0, false) | .toCoordinator s f => (7, s, [], f, [], "", 0, false)
  | .octets s => (8, s, [], [], [], "", 0, false) | .word n => (9, [], [], [], [], "", n, false)
  | .image n => (10, [], [], [], [], "", n, false) | .packed n => (11, [], [], [], [], "", n, false)
  | .clear n => (12, [], [], [], [], "", n, false)
abbrev fieldRep : Cost.Rep (ℕ × List (Party G) × List (Party G) × Form × Form × String × ℕ × Bool) :=
  Cost.both (upto 12) (Cost.both seatList (Cost.both seatList (Cost.both form (Cost.both form (Cost.both named (Cost.both (upto long) (sized 2)))))))
def field : Cost.Rep (Field G) := fun f w => fieldRep (fieldParts f) w ∧
  Form.Ok ((fieldParts f).2.2.2.1 ++ (fieldParts f).2.2.2.2.1) ∧ ∀ n, f = .word n → n ≤ 64
abbrev fields : Cost.Rep (List (Field G)) := many field 4
instance {f : Field G} [h : Ev E v f field c m] : Ev E v (fieldParts f) fieldRep c m := h.as fun _ g => g.1
instance (priority := 460) {f : Form} [h : Ev E v f form c m] : Ev E v f (many (Cost.both (sized 2) (upto long)) 6) c m :=
  h.as fun _ g => g.1
theorem many_imp {r r' : Cost.Rep α} : ∀ {l : List α} {w}, many r k l w → (∀ x ∈ l, ∀ u, r x u → r' x u) → many r' l.length l w
  | [], _, h, _ => many_nil.2 (many_nil.1 h)
  | _ :: _, _, h, g => let ⟨_, _, e, h1, h2⟩ := h.split
    e ▸ many.cons (g _ List.mem_cons_self _ h1) (many_imp h2 fun x hx => g x (List.mem_cons_of_mem _ hx))
theorem form_of {f : Form} (h : many (Cost.both (sized a) (sized b)) k f w) (ok : Form.Ok f) : form f w :=
  ⟨(many_imp h fun x hx _ g => ⟨⟨g.1.1, g.1.1 ▸ Small.out x.1⟩, g.2.1,
    (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hx)).trans ok.2⟩).le ok.1, ok⟩
instance (priority := 440) {f : Form} [ok : Fact (Form.Ok f)] [h : Ev E v f (many (Cost.both (sized a) (sized b)) k) c m] :
    Ev E v f form c m := h.as fun _ g => form_of g ok.out
instance : Fact (Form.Ok [(true, 1536)]) := ⟨by simp [Form.Ok, long]⟩
instance : Fact (Form.Ok [(false, 12)]) := ⟨by simp [Form.Ok, long]⟩
instance : Ev E v ([] : Form) form (.num 0) 1 := ⟨_, _, rfl, ⟨many_nil.2 rfl, by simp [Form.Ok]⟩, le_rfl⟩
theorem Form.Ok.size_lt {f : Form} (h : Form.Ok f) : f.size ≤ 23068677 := by
  have key : ∀ f : Form, 8 * f.size ≤ 44 * (f.map (·.2)).sum + 7 * f.length := fun f => by
    induction f with
    | nil => simp [Form.size]
    | cons x l ih =>
      have : x.2 * width x.1 ≤ 44 * x.2 := by unfold width; split_ifs <;> omega
      simp only [Form.size, List.map_cons, List.sum_cons, List.length_cons] at *; omega
  have := key f; have := h.1; have := h.2; simp only [long] at *; omega
instance : Cost.Sub vals (table twin) := ⟨fun _ _ h => h.1.1⟩
theorem strings_many {B : ℕ} {l : List Bytes} (h : strings B k l w) : many (sized B) k l w :=
  h.1.1 ▸ (many_of_code l (h.1.1 ▸ h.1.2)).1.le h.2
instance (priority := 460) {B : ℕ} {l : List Bytes} [h : Ev E v l (strings B k) c m] : Ev E v l (many (sized B) k) c m :=
  h.as fun _ => strings_many

class Named (s : String) : Prop where out : (text s).length ≤ 12
theorem named_made (s : String) [h : Named s] : Made 98 fun c => ∀ E v, Ev E v s named c 98 :=
  ⟨word (text s), fun _ _ => (ev_word (k := 12) _ h.out).as fun _ => id, Sized.out.trans (by have := h.out; omega)⟩
instance (priority := 450) {s : String} [Named s] : Ev E v s named (named_made s).code 98 := (named_made s).spec E v
instance (priority := 450) {s : String} [h : Ev E v s named c m] : Ev E v (text s) (sized 98) c m := h.as fun _ => id
theorem label_eq (s : String) : label s = text "moulin-m/1/" ++ text s := by simp [label, text]
instance : Named "moulin-m/1/" := ⟨by decide +kernel⟩
instance : Named "moulin-h-1" := ⟨by decide +kernel⟩
instance : Named "wide" := ⟨by decide +kernel⟩
instance : Named "kept" := ⟨by decide +kernel⟩
instance : Named "plain" := ⟨by decide +kernel⟩
instance : Named "audit" := ⟨by decide +kernel⟩
instance : Named "pair" := ⟨by decide +kernel⟩
instance : Named "run" := ⟨by decide +kernel⟩
instance : Named "echo" := ⟨by decide +kernel⟩
instance : Named "pad" := ⟨by decide +kernel⟩
instance : Named "key" := ⟨by decide +kernel⟩
instance : Named "seed" := ⟨by decide +kernel⟩
instance : Named "dither" := ⟨by decide +kernel⟩
instance : Named "draw" := ⟨by decide +kernel⟩
instance : Named "point" := ⟨by decide +kernel⟩
instance : Named "deal" := ⟨by decide +kernel⟩
instance : Named "show pad" := ⟨by decide +kernel⟩
instance : Named "field pad" := ⟨by decide +kernel⟩
instance : Named "round pad" := ⟨by decide +kernel⟩
instance : Named "rid" := ⟨by decide +kernel⟩
instance : Named "task" := ⟨by decide +kernel⟩
instance : Named "view" := ⟨by decide +kernel⟩
instance : Named "mask" := ⟨by decide +kernel⟩
instance : Named "cohort" := ⟨by decide +kernel⟩
instance : Named "sign" := ⟨by decide +kernel⟩
instance : Named "image" := ⟨by decide +kernel⟩
instance : Named "gate" := ⟨by decide +kernel⟩
instance : Named "locked" := ⟨by decide +kernel⟩
instance : Named "dealt" := ⟨by decide +kernel⟩
instance : Named "omega" := ⟨by decide +kernel⟩
instance : Named "Tz" := ⟨by decide +kernel⟩
instance : Named "T" := ⟨by decide +kernel⟩
instance : Named "stored" := ⟨by decide +kernel⟩
instance : Named "load" := ⟨by decide +kernel⟩
instance : Named "loaded" := ⟨by decide +kernel⟩
instance : Named "coin" := ⟨by decide +kernel⟩
instance : Named "tag key" := ⟨by decide +kernel⟩
instance : Named "tag gap" := ⟨by decide +kernel⟩
instance : Named "tag test" := ⟨by decide +kernel⟩
instance : Named "w" := ⟨by decide +kernel⟩
instance : Named "w listed" := ⟨by decide +kernel⟩
instance : Named "gv" := ⟨by decide +kernel⟩
instance : Named "held" := ⟨by decide +kernel⟩
instance : Named "acc" := ⟨by decide +kernel⟩
theorem label_made : Made 160 fun c => ∀ E (s : String) w, named s w → Ev E w (label s) (sized 200) c 1200 :=
  ⟨_, fun E s w h => have : Has named s w := ⟨h⟩
    Ev.mono (r := sized _) (by rw [label_eq]; infer_instance) (fun _ g => ⟨g.1, g.2.trans (by decide)⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance (priority := 450) {s : String} [h : Ev E v s named c m] :
    Ev E v (label s) (sized 200) (.comp label_made.code c) (m + 1200 + 1) := h.comp fun w => label_made.spec E s w

theorem integer_eq : ∀ d : Bytes, integer d = Cost.body d
  | [] => rfl
  | z :: d => by rw [body_cons, ← integer_eq d]; rfl
theorem pack_le (n x : ℕ) : Cost.pack (le n x) = x % 2 ^ (8 * n) + 1 * 2 ^ (8 * n) := by
  rw [pack_eq, ← integer_eq, Byte.integer_le, Byte.le_length, pow8, one_mul]
instance {d : Bytes} [h : Ev E v d (sized a) c m] :
    Ev E v (integer d) (sized a) (.comp (ap .low .id (Cost.span .id)) c) (m + (2 * a + 2 * wd a + 13) + 1) :=
  integer_eq d ▸ h.body
theorem wd_le (n : ℕ) : wd n ≤ n + 1 := by rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 Nat.lt_two_pow_self)
theorem le_made : Made 40 fun g => ∀ E N a (n x : ℕ) u w, upto N n u → sized a x w →
    Ev E (pair u w) (le n x) (sized (8 * N + 2)) g (2 * a + 40 * N + 80) := by
  apply Exists.intro; refine ⟨fun E N a n x u w h h' => ?_, ?_⟩
  · have K : Ev E (pair u w) n (sized (N + 1)) .fst 1 := ⟨_, _, rfl, ⟨h.1, (upto_sized h).2.trans (wd_le N)⟩, le_rfl⟩
    have X : Ev E (pair u w) x (sized a) .snd 1 := ⟨_, _, rfl, h', le_rfl⟩
    have S := (K.shl (ev_num 3 3) le_rfl).tight (b := N + 4) (by
      have := (upto_sized h).2.trans (wd_le N); rw [h.1] at this
      have e : (n * 2 ^ 3).size ≤ n.size + 3 := Nat.size_le.2 (by have := Nat.lt_size_self n; rw [pow_add]; omega)
      simp only [code, Val.size] at *; omega)
    have L := (X.low S).tight (b := 8 * N + 1) (Nat.succ_le_succ (Nat.size_le.2 ((Nat.mod_lt _ (by positivity)).trans_le
      (Nat.pow_le_pow_right two_pos (by have := h.2; omega)))))
    have T := (ev_num 1 2).shl (d := 8 * N) S (by have := h.2; omega)
    refine ((inferInstance : Ev E _ (x % 2 ^ (n * 2 ^ 3) + 1 * 2 ^ (n * 2 ^ 3)) _ _ _).as fun _ t =>
      sized_pack.2 ⟨?_, by have := h.2; rw [Byte.le_length]; omega⟩).le (by omega)
    rw [t.1, pack_le, mul_comm 8]; rfl
  · exact Sized.out.trans (by decide +kernel)
instance [h : Up E v n N c m] [h' : Ev E v x (sized a) c' m'] : Ev E v (le n x) (sized (8 * N + 2))
    (.comp le_made.code (.pair c c')) (m + m' + 1 + (2 * a + 40 * N + 80) + 1) :=
  (h.ev.two h').comp fun _ ⟨u, u', e, g, g'⟩ => e ▸ le_made.spec E N a n x u u' g g'
instance {h : Bool} [g : Ev E v (if h = true then lit q else lit Moulin.P) (sized a) c m] : Ev E v (modulus h) (sized 45) c m :=
  g.as fun _ t => ⟨t.1, t.1 ▸ by cases h <;> decide +kernel⟩

theorem Ev.flatMap {l : List α} {r : Cost.Rep α} {f : α → Bytes} {D : ℕ} (h : Ev E v l (many r k) c m)
    (h' : ∀ z : Held r, z.a ∈ l → Ev E (pair v z.w) (f z.a) (sized b) c' m') (hD : 8 * (l.flatMap f).length + 2 ≤ D) :
    Ev E v (l.flatMap f) (sized D) (walk c (.num 1) (.comp (ap .add (ap .low .fst (Cost.span .fst)) (ap .shl .snd (Cost.span .fst)))
      (.pair (.comp .snd .fst) (atCell c')))) (m + 18 + k * (m' + 10 * D + 2 * b + k.size + 66)) :=
  (h.walk (fun d s => sized D (d.flatMap f) s) (x := ([] : Bytes)) (s₀ := sized 2) (m'' := m' + 10 * D + 2 * b + 43) inferInstance
    (fun _ g => sized_pack.2 ⟨g.1, by simp; omega⟩) (fun d y t e u s g g' => by
      have A := Ev.soFar (E := E) (v := v) (u := u) g'
      have B := (h' ⟨y, u, g⟩ (by simp [e])).atCell (t := s)
      have := wd_le D
      dsimp only at B
      have C := (inferInstance : Ev E (pair (pair v s) u) (d.flatMap f ++ f y) (sized (D + b)) _ _)
      refine Ev.le (C.as fun x p => show sized D ((d ++ [y]).flatMap f) x from sized_pack.2 ⟨?_, ?_⟩) ?_
      · rw [p.1]; simp; rfl
      · subst e; simp at hD ⊢; omega
      · omega) fun _ => id).le (by ring_nf; omega)
theorem flatMap_bits {l : List α} {f : α → Bytes} (h : ∀ x ∈ l, 8 * (f x).length + 2 ≤ b) (hk : l.length ≤ k) :
    8 * (l.flatMap f).length + 2 ≤ k * b + 2 := by
  have : 8 * (l.flatMap f).length ≤ l.length * b := by
    clear hk; induction l with
    | nil => simp
    | cons x l ih =>
      have := h x (by simp); have := ih fun y hy => h y (by simp [hy])
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega
  have := Nat.mul_le_mul_right b hk; omega
theorem held_of_many {r : Cost.Rep α} : ∀ {l : List α} {w}, many r k l w → ∀ x ∈ l, ∃ u, r x u
  | [], _, _, _, h => nomatch h
  | _ :: _, _, h, x, hx => let ⟨u, _, _, h1, h2⟩ := h.split
    (List.mem_cons.1 hx).elim (fun e => ⟨u, e ▸ h1⟩) (held_of_many h2 x)
instance {l : List α} {r : Cost.Rep α} {f : α → Bytes} [h : Ev E v l (many r k) c m]
    [h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) (sized b) c' m'] :
    Ev E v (l.flatMap f) (sized (k * b + 2)) (walk c (.num 1) (.comp (ap .add (ap .low .fst (Cost.span .fst))
      (ap .shl .snd (Cost.span .fst))) (.pair (.comp .snd .fst) (atCell c'))))
      (m + 18 + k * (m' + 10 * (k * b + 2) + 2 * b + k.size + 66)) :=
  Ev.flatMap h (fun z _ => h' z) (flatMap_bits (fun x hx => by
    obtain ⟨_, _, -, g, -⟩ := h.out; obtain ⟨u, p⟩ := held_of_many g x hx
    obtain ⟨_, _, -, p', -⟩ := (h' ⟨x, u, p⟩).out; exact (sized_pack.1 p').2) h.long)
end MoulinHelped.Counted.Programs
