import Cost.Proof.ShapeMore
import MoulinMajority.Counted.Proof.Programs.ByteFew
import MoulinMajority.Counted.Proof.Programs.ByteLeanUn
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs.Byte
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {E : Library} {v w : Val} {c c' d : Code} {a b j k m m' n D : ℕ}
open MoulinMajority.Counted.Programs.Wire (walkOwed ex ex_sized)

theorem fitsBy_made : Made 3600 fun g => ∀ E (z : Held (Cost.both padded ex)),
    Ev E z.w (Fits z.a.1 z.a.2) (sized 2) g (5 * (2 ^ 31 - 2 ^ 27 + 2 ^ 20) + 45000 * z.a.2.length + 2 ^ 16) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have F : Ev E z.w z.a.1.1 form _ _ := Ev.want
    have Y : Ev E z.w z.a.2 (sized (8 * z.a.2.length + 2)) .snd 1 := ⟨_, _, rfl, ex_sized z.ok.2, le_rfl⟩
    have S := F.comp fun u => size_made.spec E _ u
    have U := F.via Y fun u w => unpackBy_made.spec E _ _ _ u w
    have P := F.via U fun u w p q => packBy_made.spec E _ _ u w p q.1.1
    have L : Ev E z.w (z.a.2.length = z.a.1.1.size + z.a.1.2) (sized _) _ _ := inferInstance
    have R : Ev E z.w (pack z.a.1.1 (unpack z.a.1.1 z.a.2) = z.a.2.take z.a.1.1.size) (sized _) _ _ := inferInstance
    have := wd_half (8 * z.a.2.length + 2); have := heft_size z.a.1.1; have := z.ok.1.1.2.1
    refine (L.branch (p := z.a.2.length = z.a.1.1.size + z.a.1.2) (m' := 5 * (2 ^ 31 - 2 ^ 27 + 2 ^ 20) + 44000 * z.a.2.length + 50000) (m'' := 1)
      (c'' := .num 0) (fun _ => test_zero) (fun e => (R.test (by simp [Fits, e])).le ?_) fun e => ⟨_, _, rfl, ⟨by simp [Fits, e, code], by decide⟩, le_rfl⟩).le ?_
    all_goals simp only [show wd 2048 = 13 ∧ wd (2 ^ 25) = 27 by decide +kernel]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem flatten_take : ∀ (l : List ℕ) (d : Bytes), (pieces l d).flatten = d.take l.sum
  | [], _ => rfl
  | x :: l, d => by rw [pieces, List.flatten_cons, flatten_take l, List.sum_cons, List.take_add]
theorem zip_bytes {α : Type} : ∀ (l : List α) (p : List Bytes), ((l.zip p).map (·.2.length)).sum ≤ p.flatten.length
  | [], _ | _ :: _, [] => by simp
  | _ :: l, y :: p => by have := zip_bytes l p; simp at *; omega
theorem total_made : Made 100 fun g => ∀ E (l : List ℕ) u, many (sized 28) (2 ^ 11) l u → Ev E u l.sum (sized 40) g (2 ^ 18) := by
  apply Exists.intro; refine ⟨fun E l u h => ?_, ?_⟩
  · refine ((ev_id h).walk (fun d s => s = num d.sum ∧ d.sum ≤ d.length * 2 ^ 27) (ev_num 0 1) (fun _ p => ⟨p.1, le_rfl⟩) (m'' := 80)
      (c'' := ap .add (.comp .snd .fst) .snd) (fun d y t e w s p q => ?_) fun _ p => ⟨p.1, p.1 ▸ Nat.succ_le_succ (Nat.size_le.2 (by
        have := h.1; have := p.2; omega))⟩).le (by decide +kernel)
    have := done_lt e h.1; have := lt_pow (sized_num.1 p).2
    have A : Ev E (pair (pair u s) w) d.sum (sized 40) (.comp .snd .fst) 3 :=
      ⟨_, _, rfl, ⟨q.1, q.1 ▸ Nat.succ_le_succ (Nat.size_le.2 (by have := q.2; omega))⟩, le_rfl⟩
    have B := ev_snd (E := E) (v := pair u s) p
    exact ((inferInstance : Ev E _ (d.sum + y) (sized _) _ _).as fun _ g => ⟨by rw [g.1, List.sum_append, List.sum_singleton]; rfl, by have := q.2; simp; omega⟩).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem cutBy_made : Made 4800 fun g => ∀ E a (l : List (Form × ℕ)) (d : Bytes) u w, many padded (2 ^ 11) l u → sized a d w →
    Ev E (pair u w) (cutBy l d) (maybe (many (sized (2 ^ 28)) l.length)) g (l.length * (2 ^ 33 + 2 ^ 31 + 32 * a) + 2 ^ 19 + 5700 * a) := by
  apply Exists.intro; refine ⟨fun E a l x u w h h' => ?_, ?_⟩
  · have : Has (many padded l.length) l u := ⟨h.le le_rfl⟩
    have : Has (sized a) x w := ⟨h'⟩
    have k : l.length ≤ 2 ^ 11 := h.1
    have S : ∀ z : Held padded, Ev E (pair (pair u w) z.w) (z.a.1.size + z.a.2) (sized _) _ _ := fun z =>
      have := (Ev.want : Ev E (pair (pair u w) z.w) z.a.1 form _ _).comp fun u => size_made.spec E _ u
      inferInstance
    have M := (inferInstance : Ev E (pair u w) (l.map fun x => x.1.size + x.2) (many (sized _) _) _ _)
    have P := M.via (ev_snd h') fun u w => pieces_made.spec E a _ _ _ x u w
    have T := (M.comp fun t p => total_made.spec E _ t (many_mono (fun _ _ => sized_le (by decide +kernel)) p (by simpa using k)))
    have small := flatten_pieces (l.map fun x => x.1.size + x.2) x
    have len := (sized_pack.1 h').2
    have fl : (pieces (l.map fun x => x.1.size + x.2) x).flatten = x ↔ x.length ≤ (l.map fun x => x.1.size + x.2).sum := by
      rw [flatten_take, List.take_eq_self_iff]
    rw [cut_eq, cutTest]; simp only [fl]
    generalize (l.map fun x => x.1.size + x.2).sum = N at *
    generalize pieces (l.map fun x => x.1.size + x.2) x = p at *
    have C := P.keep (y := if x.length ≤ N ∧ ∀ z ∈ l.zip p, Fits z.1 z.2 then some p else none) (r' := maybe (many (sized a) l.length)) fun t q => by
      have : Has (many (sized a) l.length) p t := ⟨q⟩
      have T := T.inRound (s := t)
      have Z := (inferInstance : Ev E (pair (pair u w) t) (l.zip p) (many _ _) _ _).as (r' := many (Cost.both padded ex) (l.zip p).length)
        fun _ g => (many_mono (fun _ _ g => ⟨g.1, g.2.1⟩) g le_rfl)
      have A := walkOwed (e := ∀ z ∈ l.zip p, Fits z.1 z.2) (s₁ := sized 2) (n := 5 * (2 ^ 31 - 2 ^ 27 + 2 ^ 20) + 2 ^ 16 + 10)
        (c'' := .ite (.comp .snd .fst) (.comp fitsBy_made.code .snd) (.num 0)) (fun d s => sized 2 (∀ z ∈ d, Fits z.1 z.2) s)
        (fun d => 45000 * (d.map (·.2.length)).sum) (by simp; omega) Z (ev_true trivial) (fun _ g => by simpa using g)
        (fun d y _ e s o g g' => ⟨_, ((Ev.soFar g').branch (p := ∀ z ∈ d, Fits z.1 z.2) (fun _ => test_zero)
          (fun e => (((ev_snd g).comp (e' := Fits y.1 y.2) (m' := 5 * (2 ^ 31 - 2 ^ 27 + 2 ^ 20) + 45000 * y.2.length + 2 ^ 16)
            fun s g => fitsBy_made.spec E ⟨y, s, g⟩).test (p' := ∀ z ∈ d ++ [y], Fits z.1 z.2) (by
              simp only [List.forall_mem_append, List.forall_mem_singleton]; exact ⟨fun g => ⟨e, g⟩, fun g => g.2⟩)).as fun _ => id)
          (m'' := 1) fun e => ⟨_, _, rfl, ⟨by simp only [code]; rw [if_neg fun g => e fun z m => g z (by simp [m])], by decide⟩, le_rfl⟩),
          by simp; omega⟩) fun _ => id
      infer_instance
    refine C.mono (fun t q => ?_) ?_
    · split_ifs at q ⊢ with e
      · refine ⟨q.1, (many_imp q.2 fun y hy _ g => sized_pack.2 ⟨g.1, ?_⟩).le q.2.1⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        have hl : i < l.length := hi.trans_le q.2.1
        have := (e.2 (l[i], p[i]) (List.mem_iff_getElem.2 ⟨i, by simp; omega, List.getElem_zip⟩)).1
        obtain ⟨_, g⟩ := held_of_many h _ (List.getElem_mem hl)
        have := g.1.2.size_lt; have := g.2.2
        dsimp only at *; omega
      · exact q
    · have h1 : l.length * l.length.size ≤ l.length * 12 := Nat.mul_le_mul_left _ (Nat.size_le.2 (by omega))
      have h2 : l.length * l.length ≤ l.length * 2 ^ 11 := Nat.mul_le_mul_left _ k
      have h3 : 45000 * ((l.zip p).map (·.2.length)).sum + 3 * wd a ≤ 5699 * a + 9 := by have := zip_bytes l p; have := wd_half a; omega
      clear small len
      have h5 := Nat.mul_le_mul_right (5 * (2 ^ 31 - 2 ^ 27 + 2 ^ 20) + 2 ^ 16 + 10 + 280) ((List.length_zip (l₁ := l) (l₂ := p)).le.trans (min_le_left ..))
      simp only [show wd 2048 = 13 ∧ wd (2 ^ 25) = 27 ∧ max 27 13 = 27 by decide +kernel]
      generalize l.length = k at *
      ring_nf at h1 h2 h5 ⊢; omega
  · exact Sized.out.trans (by decide +kernel)

def joinCode : ℕ → Code
  | 0 => .comp (.ite .id (.pair .id (Cost.span .id)) (.pair (.num 1) (.num 0))) .fst
  | d + 1 => .comp join_made.code (.pair (joinCode d) (.comp (joinCode d) (dropCode (2 ^ d))))
theorem size_join : ∀ d, (joinCode d).size + 50 ≤ 2 ^ d * (90 + d)
  | 0 => by decide +kernel
  | d + 1 => by
    have := Sized.out (c := join_made.code); have := size_join d
    simp only [joinCode, Code.size, size_drop, pow_succ] at *; nlinarith
theorem join_ev : ∀ d (l : List Bytes), 8 * (l.take (2 ^ d)).flatten.length + 2 ≤ D → ∃ j,
    Ev E (code l) (l.take (2 ^ d)).flatten spanned (joinCode d) j ∧ j + (3 * wd D + 70) ≤
      (3 * d + 1) * (8 * (l.take (2 ^ d)).flatten.length) + 2 ^ d * (4 * wd D + 100 + d)
  | 0, [], _ => ⟨_, Ev.comp (e := ()) (r := fun _ u => u = num 0) (m := 1) (m' := 6) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => e ▸
      ⟨pair (num 1) (num 0), _, run_else rfl rfl, rfl, by decide⟩, by omega⟩
  | 0, p :: l, h => by
    rw [show ((p :: l).take (2 ^ 0)).flatten = p from List.append_nil p] at h ⊢
    have Y : Ev E (code p) p (sized (8 * p.length + 2)) .id 1 := ev_id (sized_pack.2 ⟨rfl, le_rfl⟩)
    obtain ⟨x, j, h1, ⟨_, _, rfl, ⟨rfl, -⟩, rfl, -⟩, h3⟩ := (Y.two Y.span).out
    have P : Ev E (code p) p spanned (.ite .id (.pair .id (Cost.span .id)) (.pair (.num 1) (.num 0))) (1 + j + 1) :=
      ⟨_, _, run_then rfl (fun z => by have := size_pack p; rw [show Cost.pack p = 0 from Val.num.inj z] at this; simp at this) h1, rfl, le_rfl⟩
    have := wd_most h
    refine ⟨_, Ev.comp (e := ()) (r := fun _ u => u = code p) (m := 1) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => e ▸ P, ?_⟩
    omega
  | d + 1, l, h => by
    have e : l.take (2 ^ (d + 1)) = l.take (2 ^ d) ++ (l.drop (2 ^ d)).take (2 ^ d) := by rw [pow_succ, mul_two, List.take_add]
    rw [e, List.flatten_append] at h ⊢
    have h0 := h; rw [List.length_append] at h0
    obtain ⟨i, A, hi⟩ := join_ev d l (by omega)
    obtain ⟨j, B, hj⟩ := join_ev d (l.drop (2 ^ d)) (by omega)
    have B' : Ev E (code l) _ spanned (.comp (joinCode d) (dropCode (2 ^ d))) (2 * 2 ^ d + 1 + j + 1) :=
      Ev.comp (e := ()) (r := fun _ u => u = code (l.drop (2 ^ d))) ⟨_, _, run_drop .., rfl, le_rfl⟩ fun _ e => e ▸ B
    refine ⟨_, (A.two B').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ join_made.spec E D _ _ u w g g' (Nat.le_of_add_right_le h), ?_⟩
    rw [List.length_append]
    generalize (l.take (2 ^ d)).flatten.length = x at *; generalize ((l.drop (2 ^ d)).take (2 ^ d)).flatten.length = y at *
    generalize 4 * wd D + 100 = K at *
    rw [pow_succ]; nlinarith
end MoulinMajority.Counted.Programs.Byte
namespace MoulinMajority.Counted.Programs
open Classical Shared.Games Shared.GamesMoulin MoulinMajority Cost.Val MoulinMajority.Counted.Programs.Byte Byte MoulinMajority.Byte
open Cost.Data (code)
theorem joinFew_made (d : ℕ) : Made (2 ^ d * (90 + d)) fun g => ∀ E D (l : List Bytes) w, w = code l → l.length ≤ 2 ^ d →
    8 * l.flatten.length + 2 ≤ D → Ev E w l.flatten (sized D) g ((3 * d + 1) * D + 2 ^ d * (4 * wd D + 100 + d)) := by
  refine ⟨.comp .fst (joinCode d), fun E D l w e h hD => ?_, by have := size_join d; simp only [Code.size]; omega⟩
  subst e
  obtain ⟨j, A, hj⟩ := join_ev (E := E) (D := D) d l (by rwa [List.take_of_length_le h])
  rw [List.take_of_length_le h] at A hj
  refine (A.comp (m' := 1) fun _ g => ⟨_, _, rfl, g ▸ sized_pack.2 ⟨rfl, hD⟩, le_rfl⟩).le ?_
  have h1 := Nat.mul_le_mul_left (3 * d + 1) (show 8 * l.flatten.length ≤ D by omega)
  omega
variable {E : Library} {v : Val} {c c' : Code} {a b k m m' n : ℕ}
theorem flatten_bits : ∀ {l : List Bytes} {w}, many (sized b) k l w → 8 * l.flatten.length ≤ l.length * b
  | [], _, _ => by simp
  | y :: l, _, h => by
    obtain ⟨u, t, rfl, g, g'⟩ := h.split
    have := flatten_bits g'; have := (sized_pack.1 g).2
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega
theorem Ev.join {l : List Bytes} (h : Ev E v l (many (sized b) k) c m) : Ev E v l.flatten (sized (k * b + 2)) (.comp (joinFew_made (depth k)).code c)
    (m + ((3 * depth k + 1) * (k * b + 2) + 2 ^ depth k * (4 * wd (k * b + 2) + 100 + depth k)) + 1) :=
  h.comp fun w g => (joinFew_made _).spec E _ l w (code_of_many g).1 (g.1.trans (le_depth k)) (by
    have := flatten_bits g; have := Nat.mul_le_mul_right b g.1; omega)
def hefty (n : ℕ) : Cost.Rep Form := fun f w => form f w ∧ heft f ≤ n
class Heft (r : Cost.Rep Form) (n : outParam ℕ) : Prop where out : ∀ f w, r f w → hefty n f w
instance : Heft form 260 := ⟨fun _ _ h => ⟨h, heft_le h.2⟩⟩
instance : Heft (hefty n) n := ⟨fun _ _ => id⟩
variable {f : Form} {r : Cost.Rep Form}
instance (priority := 1100) {x : Vals} {r'} [h : Ev E v f r c m] [e : Heft r n] [h' : Ev E v x r' c' m'] [s : Cost.Sub r' (table twin)] :
    Ev E v (pack f x) (sized (720896 * n + 2)) (.comp packBy_made.code (.pair c c')) (m + m' + 1 + (n * (2 ^ 30 + 2 ^ 27) + 2 ^ 14) + 1) :=
  (h.two h').comp fun _ ⟨u, w, p, g, g'⟩ => p ▸ (packBy_made.spec E f x u w (e.out _ _ g).1 (s.out _ _ g')).mono
    (fun _ => sized_le (by have : heft f ≤ n := (e.out _ _ g).2; omega)) (by have : heft f ≤ n := (e.out _ _ g).2; omega)
instance (priority := 1100) {d : Bytes} [h : Ev E v f r c m] [e : Heft r n] [h' : Ev E v d (sized a) c' m'] : Ev E v (unpack f d) vals
    (.comp unpackBy_made.code (.pair c c')) (m + m' + 1 + (n * (2 ^ 29 + 2 ^ 28) + 128 * a + 2 ^ 14) + 1) :=
  (h.two h').comp fun _ ⟨u, w, p, g, g'⟩ => p ▸ (unpackBy_made.spec E a f d u w (e.out _ _ g).1 g').le (by have : heft f ≤ n := (e.out _ _ g).2; omega)
instance (priority := 1100) {l : List (Form × ℕ)} {d : Bytes} [h : Ev E v l (many padded k) c m] [e : Fact (k ≤ 2 ^ 11)] [h' : Ev E v d (sized a) c' m'] :
    Ev E v (cutBy l d) (maybe (many (sized (2 ^ 28)) k)) (.comp cutBy_made.code (.pair c c'))
      (m + m' + 1 + (k * (2 ^ 33 + 2 ^ 31 + 32 * a) + 2 ^ 19 + 5700 * a) + 1) :=
  (h.two h').comp fun _ ⟨u, w, p, g, g'⟩ => p ▸ (cutBy_made.spec E a l d u w (g.le (g.1.trans e.out)) g').mono
    (fun x p => by
      cases e : cutBy l d <;> rw [e] at p
      exacts [p, ⟨p.1, p.2.le (p.2.1.trans g.1)⟩]) (by have := Nat.mul_le_mul_right (2 ^ 33 + 2 ^ 31 + 32 * a) (show l.length ≤ k from g.1); omega)
end MoulinMajority.Counted.Programs
