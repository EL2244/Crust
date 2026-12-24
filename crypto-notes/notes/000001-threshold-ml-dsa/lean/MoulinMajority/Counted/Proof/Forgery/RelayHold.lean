import MoulinMajority.Counted.Proof.Forgery.PackStub
import MoulinMajority.Counted.Proof.Forgery.RelayRep
import MoulinMajority.Counted.Proof.Programs.RelayHold
import MoulinMajority.Counted.Proof.Programs.SafeBase
open Cost MoulinMajority.Counted.Forgery
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs.Relay.Whole
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Safe
open MoulinMajority.Counted.Forgery (flagged)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' c₃ : Code} {a a' : Past} {b j n n' m m' m'' m₃ : ℕ} {t t' : Shelf G}

theorem ev_head (i : ℕ) (h : Ev E v t (shelf a j n) c m) (h' : Ev E v t'.named (namedAt a'.n) c' m')
    (h'' : Ev E v t'.held (heldAt t'.count) c'' m'') (h₃ : Ev E v t' (field a' j i) c₃ m₃) (l : t'.count ≤ n') (s : i < 2 ^ 5 := by decide)
    (e : ∀ i' ≠ i, ∀ u, field a j i' t u → field a' j i' t' u := by
      intro _ n _; unfold field; split <;> first | exact id | exact absurd rfl n) :
    Ev E v t' (shelf a' j n') (.pair (.pair c' c'') (ap .put (.comp .snd c) (.pair (.num i) c₃))) (m + m' + m'' + m₃ + 30) := by
  have z := Nat.size_le.2 s
  have A := (h.comp (e' := t) (r' := fun t u => j ≤ 2 ^ 290 ∧ ∀ i, field a j i t (u.get (num i).path)) (c' := .snd) fun _ g =>
    ⟨_, _, rfl, g.2.2.2, le_rfl⟩).op (z := t') (r'' := fun t u => j ≤ 2 ^ 290 ∧ ∀ i, field a' j i t (u.get (num i).path)) (k := 12) .put
    (h₃.tag i (y := t') (r' := fun t u => u.fst = num i ∧ field a' j i t u.snd) fun _ g => ⟨rfl, g⟩) fun u y g g' => by
    refine ⟨⟨g.1, fun i' => ?_⟩, ?_⟩
    · change field a' j i' t' ((u.put y.fst.path y.snd).get _)
      rw [g'.1, get_put]; split_ifs with q
      · cases q; exact g'.2
      · exact e i' (fun q' => q (congrArg num q')) _ (g.2 i')
    · change 2 * y.fst.size ≤ 12; rw [g'.1]; simp only [Val.size]; omega
  exact (((h'.two h'').two A).as fun _ ⟨_, _, p, ⟨_, _, q, g, g'⟩, g''⟩ => by subst p q; exact ⟨g, g', l, g''⟩).le (by omega)
theorem ev_names (h : Ev E v t (shelf a j n) c m) : Ev E v t.named (namedAt a.n) (.comp (.comp .fst .fst) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, g.1, le_rfl⟩
theorem ev_streams (h : Ev E v t (shelf a j n) c m) : Ev E v t.held (heldAt t.count) (.comp (.comp .snd .fst) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, g.2.1, le_rfl⟩
theorem write_name {f : Bytes → Option ℕ} {x : Bytes} {d : ℕ} (h : Ev E v f (names a j) c m) (h' : Ev E v x (sized 514) c' m')
    (h'' : Ev E v (d + 1) (sized b) c'' m'') (l : d < j) : Ev E v (update f x (some d)) (names a.next j)
      (.comp writeCode (.pair c (.pair c' c''))) (m + m' + m'' + 2000) := by
  refine (Ev.comp (e' := update f x (some d)) (r' := names a.next j) (c' := writeCode) (m' := 2 * 520 + 700) (h.two (h'.two h'')) ?_).le (by omega)
  rintro _ ⟨u, _, rfl, g, y, z, rfl, ⟨rfl, p⟩, rfl, -⟩
  have p : (code x).size ≤ 520 := p.trans (by decide)
  refine (ev_write g.1.1 p).as fun _ e => e ▸ ⟨g.1.put p (Nat.succ_ne_zero d) (Nat.size_le_size l), fun y => ?_, below_update g.2.2 l⟩
  change (u.snd.put (code x).path (num (d + 1))).get _ = _
  rw [get_put]; split_ifs with e
  · rw [Inj.out e, update_self]; rfl
  · rw [update_of_ne fun e' => e (congrArg _ e')]; exact g.2.1 y
abbrev flagCode : Code := ap .add (ap .add .id .id) (.num 1)
theorem ev_flag {x : ℕ} (h : sized (b + 1) x w) : Ev E w (2 * x + 1) (fun y u => u = num y ∧ y.size ≤ b + 1) flagCode (3 * b + 20) := by
  obtain ⟨rfl, l⟩ := sized_num.1 h
  have p : x < 2 ^ b := Nat.size_le.1 (by omega)
  have : (x + x).size ≤ b + 1 := Nat.size_le.2 (by rw [pow_succ]; omega)
  exact ⟨num (x + x + 1), _, rfl, ⟨by rw [two_mul], Nat.size_le.2 (by rw [pow_succ]; omega)⟩,
    by simp only [Val.fst, Val.snd, Val.nat, Nat.size_one]; omega⟩
open MoulinMajority.Counted.Forgery.Route in
def packTo (L b : ℕ) : ℕ → Code
  | 0 => .comp bareCode (.pair (.pair (.num (2 ^ L)) (.num b)) .id)
  | i + 1 => .comp mergeCode (.pair (.pair (.num (2 ^ (L - (i + 1)))) (.num (b * 2 ^ i))) (packTo L b i))
open MoulinMajority.Counted.Forgery.Route in
theorem packTo_ev {x L : ℕ} (hb : 0 < b) (hW : b * 2 ^ L < 2 ^ 29) (ht : Route.blocks x b (2 ^ L) w) : ∀ i ≤ L, ∃ n,
    Ev E w () (fun _ => slices x (b * 2 ^ i) (2 ^ (L - i))) (packTo L b i) n ∧
      2 * n + 880 * 2 ^ (L - i) ≤ i * (5 * (b * 2 ^ L) + 200) + 2 * (2 ^ L * (b + 280) + 80) + 880 * 2 ^ L
  | 0, _ => by
    obtain ⟨-, -, -, n, -⟩ := level_facts hb hW le_rfl
    obtain ⟨-, -, -, -, b'⟩ := level_facts hb hW (Nat.zero_le _)
    rw [pow_zero, mul_one] at b' ⊢
    exact ⟨_, feed (T := is w) (ev_num _ 30 (by omega)) (ev_num b 30 (by omega)) (c'' := .id) ⟨_, 1, rfl, rfl, le_rfl⟩
      fun t q => bare_ev n b' (q ▸ ht), by rw [Nat.sub_zero]; omega⟩
  | i + 1, e => by
    obtain ⟨n, p, q⟩ := packTo_ev hb hW ht i (by omega)
    obtain ⟨-, -, -, -, u⟩ := level_facts hb hW (show i ≤ L by omega)
    obtain ⟨-, -, -, k, -⟩ := level_facts hb hW (Nat.sub_le L (i + 1))
    have e₁ : 2 ^ (L - i) = 2 * 2 ^ (L - (i + 1)) := by rw [show L - i = L - (i + 1) + 1 by omega]; ring
    have e₂ : 2 * (b * 2 ^ i) = b * 2 ^ (i + 1) := by ring
    have e₃ : 2 * (2 ^ (L - (i + 1)) * (5 * (b * 2 ^ i) + 440)) = 5 * (b * 2 ^ L) + 880 * 2 ^ (L - (i + 1)) := by
      rw [show 2 ^ L = 2 ^ (i + 1) * 2 ^ (L - (i + 1)) by rw [← pow_add]; congr 1; omega]; ring
    exact ⟨_, feed (ev_num _ 30 (by omega)) (ev_num _ 30 (by omega)) p fun t g => e₂ ▸ merge_ev k u e₁ g, by rw [Nat.add_mul i 1, one_mul]; omega⟩
open MoulinMajority.Counted.Forgery.Route in
theorem pack_made : Made 3000 fun c => ∀ (E : Library) (u : Stream) w, stream u w → Ev E w (Forgery.digits u) (sized (2 ^ 28 + 1)) c 13400000000 := by
  refine ⟨ap .get (packTo 19 512 19) (.num 0), fun E u w h => ?_, by decide +kernel⟩
  have s := size_digits u
  obtain ⟨n, p, q⟩ := packTo_ev (E := E) (x := Forgery.digits u) (L := 19) (b := 512) (by decide) (by decide) (fun j hj => (h.2 j hj).trans
    (code_read hj fun i _ => congrArg Fin.val (congrFun (bytes_digits u) i).symm)) 19 le_rfl
  refine (p.op (k := 2) .get (ev_num 0 1) fun s _ p q => ⟨sized_num.2 ⟨?_, by omega⟩, by rw [q.1]; rfl⟩).le (by omega)
  rw [q.1]; exact (p 0 one_pos).trans (by rw [slice_zero (by omega)])
theorem write_stream {f : Key → Option Stream} {x : Key} {s : Stream} (h : Ev E v f (streams a n) c m) (h' : Ev E v x (sized 25600) c' m')
    (h'' : Ev E v s stream c'' m'') (l : Short x) : Ev E v (update f x (some s)) (streams a (n + 1))
      (.comp writeCode (.pair c (.pair c' (.comp flagCode (.comp pack_made.code c'')))))
      (m + m' + m'' + (13400000000 + 3 * 2 ^ 28 + 2 ^ 16)) := by
  refine (Ev.comp (e' := update f x (some s)) (r' := streams a (n + 1)) (c' := writeCode) (m' := 2 * 25600 + 700)
    (h.two (h'.two ((h''.comp (pack_made.spec E s)).comp fun _ => ev_flag))) ?_).le (by omega)
  rintro _ ⟨u, _, rfl, g, y, z, rfl, ⟨rfl, p⟩, rfl, q⟩
  refine (ev_write g.1.1 p).as fun _ e => e ▸ ⟨g.1.put p (Nat.succ_ne_zero _) q, fun y => ?_⟩
  change (u.snd.put (code x).path (num (2 * Forgery.digits s + 1))).get _ = _ ∧ _
  rw [get_put]; split_ifs with e
  · rw [Inj.out e, update_self]; exact ⟨rfl, fun _ => l⟩
  · rw [update_of_ne fun e' => e (congrArg _ e')]; exact g.2 y
theorem hold_made : Made 3400 fun g => ∀ (G : Setup) E a j n (t : Shelf G) (x : Key) (s : Stream) w u y, shelf a j n t w → sized 25600 x u →
    stream s y → Short x → Ev E (pair w (pair u y)) (t.hold x s) (shelf a j (n + 1)) g 14480000000 := by
  apply Exists.intro; refine ⟨fun G E a j n t x s w u y h h' h'' l => ?_, ?_⟩
  · have T : Ev E (pair w (pair u y)) t _ .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have X : Ev E (pair w (pair u y)) x _ (.comp .fst .snd) 3 := ⟨_, _, rfl, h', le_rfl⟩
    have S : Ev E (pair w (pair u y)) s _ (.comp .snd .snd) 3 := ⟨_, _, rfl, h'', le_rfl⟩
    exact (ev_head (t' := t.hold x s) 16 T (ev_names (t := t) T) (put_held (ev_streams T) (X.as fun _ => sized_le (by decide)) S)
      ((write_stream (ev_counted T) X S l).as fun _ => id) (Nat.succ_le_succ h.2.2.1)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_hold {x : Key} {s : Stream} (h : Ev E v t (shelf a j n) c m) (h' : Ev E v x (sized 25600) c' m') (h'' : Ev E v s stream c'' m'')
    (l : Short x) : Ev E v (t.hold x s) (shelf a j (n + 1)) (.comp hold_made.code (.pair c (.pair c' c'')))
      (m + (m' + m'' + 1) + 1 + 14480000000 + 1) :=
  (h.two (h'.two h'')).comp fun _ ⟨_, _, e, g, _, _, e', g', g''⟩ => e ▸ e' ▸ hold_made.spec G E a j n t x s _ _ _ g g' g'' l
theorem key_made : Made 1200 fun g => ∀ E (c : ℕ) (b : Bytes) (j : ℕ) u w x, hid c u → sized 24576 b w → sized 8 j x →
    Ev E (pair u (pair w x)) (ditherKey c b j) (sized 25600) g (2 ^ 19) := by
  apply Exists.intro; refine ⟨fun E c b j u w x h h' h'' => ?_, ?_⟩
  · have C : Ev E (pair u (pair w x)) c _ .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have B : Ev E (pair u (pair w x)) b _ (.comp .fst .snd) 3 := ⟨_, _, rfl, h', le_rfl⟩
    have J : Ev E (pair u (pair w x)) j _ (.comp .snd .snd) 3 := ⟨_, _, rfl, h'', le_rfl⟩
    unfold ditherKey
    exact Ev.le evCode (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance {d i : ℕ} {y : Bytes} [h : Ev E v d hid c m] [h' : Ev E v y (sized 24576) c' m'] [h'' : Ev E v i (sized b) c'' m''] [l : Le b 8] :
    Ev E v (ditherKey d y i) (sized 25600) (.comp key_made.code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + 2 ^ 19 + 1) :=
  (h.two (h'.two h'')).comp fun _ ⟨_, _, e, g, _, _, e', g', g''⟩ => e ▸ e' ▸ key_made.spec E d y i _ _ _ g g' (sized_le l.out g'')
theorem dither_short {y : Bytes} (h : sized 24576 y w) (d i : ℕ) : Short (ditherKey d y i) := by
  have := (sized_pack.1 h).2
  have : (encode [le 2 i]).length = 4 := by
    simp only [Byte.encode_cons, List.length_append, List.length_cons, List.length_reverse, Byte.le_length]; decide +kernel
  exact ⟨show (label "dither").length ≤ 24 by decide +kernel, by simp only [ditherKey, List.length_append]; omega⟩
theorem holdAll_made : Made 5200 fun g => ∀ (G : Setup) E a j n (t : Shelf G) (c : ℕ) (y : List Bytes) (s : Fin 8 → Stream) w u x z,
    shelf a j n t w → hid c u → sized 24576 (encode y) x → table stream s z →
    Ev E (pair (pair (pair w u) x) z) (t.holdAll c y s) (shelf a j (n + 8)) g 115900000000 := by
  apply Exists.intro; refine ⟨fun G E a j n t c y s w u x z h h₁ h₂ h₃ => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ c u := ⟨h₁⟩; have : Has _ s z := ⟨h₃⟩
    unfold Shelf.holdAll; simp only [dither_key]
    generalize encode y = b at *
    have : Has _ b x := ⟨h₂⟩
    have L : Ev E (pair (pair (pair w u) x) z) (List.finRange 8) (many (sized 5) 8) (quote (code (List.finRange 8))) 64 :=
      ⟨_, _, run_quote .., many_code fun i _ => ⟨rfl, Small.out i |>.trans (by decide +kernel)⟩, by decide +kernel⟩
    apply Ev.le
    · apply L.walk (fun d p => shelf a j (n + d.length) (d.foldl (fun r (i : Fin 8) => r.hold (ditherKey c b i) (s i)) t) p)
        (x := t) inferInstance (fun _ => id) _ fun _ => id
      rotate_left 2
      intro d i _ e p q g g'
      have : Has _ i p := ⟨g⟩
      exact (ev_hold (x := ditherKey c b i) (s := s i) (Ev.soFar g') evCode Ev.want (dither_short h₂ c i)).as fun _ r => by simpa [← add_assoc] using r
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem show_made : Made 500 fun g => ∀ (G : Setup) E a j n (t : Shelf G) (c : ℕ) (x : Bytes) w u y, shelf a j n t w → hid c u →
    sized 514 x y → c < j → Ev E (pair (pair w u) y) (t.show c x) (shelf a.next j n) g (2 ^ 14) := by
  apply Exists.intro; refine ⟨fun G E a j n t c x w u y h h' h'' l => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ c u := ⟨h'⟩; have : Has _ x y := ⟨h''⟩
    have T : Ev E (pair (pair w u) y) t (shelf a j n) _ _ := inferInstance
    have l' : (t.named x).getD c < j := by cases e : t.named x; exacts [l, (h.2.2.2.2 15).2.2 x _ e]
    have D : Ev E (pair (pair w u) y) ((t.named x).getD c + 1) (sized 301) _ _ := Ev.tight inferInstance
      (Nat.succ_le_succ (Nat.size_le.2 (by have := h.2.2.2.1; omega)))
    have S := ev_set 13 (t' := { t with shown := update t.shown c (some ((t.shown c).getD x)) }) T
      ((inferInstance : Ev E _ (update t.shown c (some ((t.shown c).getD x))) _ _ _).as fun _ => id)
    exact (ev_head (t' := t.show c x) (a' := a.next) 15 S (put_named (ev_names T) inferInstance D) (ev_streams (t := t) T)
      ((write_name ((ev_field 15 T).as fun _ g => g.1) inferInstance D l').as fun _ => id) h.2.2.1).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Relay.Whole
