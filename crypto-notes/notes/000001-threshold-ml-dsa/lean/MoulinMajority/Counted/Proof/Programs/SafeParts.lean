import MoulinMajority.Counted.Proof.Programs.ByteFew
import MoulinMajority.Counted.Proof.Programs.Plan
import MoulinMajority.Counted.Proof.Programs.SafeBase
import MoulinMajority.Counted.Proof.Programs.SeatCode
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option exponentiation.threshold 400
set_option maxRecDepth 100000
namespace MoulinMajority.Counted.Programs.Safe
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {α γ : Type} {δ : ℝ≥0∞} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n β π : ℕ} {G : Setup} {k : Kit G}

scoped instance (priority := 920) {x : α} {r} [h : Var w x r c n] : Var (pair v w) x r (.comp c .snd) (n + 2) :=
  ⟨fun E => evAfter (h.out E) (k := 1) rfl⟩
theorem tagged {t : ℕ} (h : w.fst = num (t + 1)) : w = pair (num (t + 1)) w.snd := by
  cases w with
  | num _ => cases h
  | pair _ _ => cases h; rfl

section
variable [Data α] {l l' : List α} {x : α}
theorem size_append : ∀ l : List α, (code (l ++ l')).size + 1 = (code l).size + (code l').size
  | [] => Nat.add_comm _ _
  | x :: l => by
    have := size_append l
    change (code x).size + (code (l ++ l')).size + 1 + 1 = (code x).size + (code l).size + 1 + _; omega
theorem evNil : Ev E v ([] : List α) (sized 1) (.num 0) 1 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
theorem evCons (h : Ev E v x (sized a) c m) (h' : Ev E v l (sized b) c' m') :
    Ev E v (x :: l) (sized (a + b + 1)) (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, e, p, p'⟩ => ⟨by rw [e, p.1, p'.1]; rfl, e ▸ Nat.succ_le_succ (add_le_add p.2 p'.2)⟩
theorem app_made : Made 200 fun g => ∀ (α : Type) [Data α] E a b (l l' : List α) u w, sized a l u → sized b l' w →
    Ev E (pair u w) (l ++ l') (sized (a + b)) g (a * (2 * a.size + 56) + 40) := by
  apply Exists.intro; refine ⟨fun α _ E a b l l' u w h h' => ?_, ?_⟩
  · have p : Ev E (pair u w) l (many (sized (a + b)) a) .fst 1 :=
      ⟨_, _, rfl, many_mono (fun _ _ => sized_le (by omega)) (h.1 ▸ (many_of_code l (h.1 ▸ h.2)).1) (many_of_code l (h.1 ▸ h.2)).1.1, le_rfl⟩
    have p' : Ev E (pair u w) l' (many (sized (a + b)) b) .snd 1 :=
      ⟨_, _, rfl, many_mono (fun _ _ => sized_le (by omega)) (h'.1 ▸ (many_of_code l' (h'.1 ▸ h'.2)).1) (many_of_code l' (h'.1 ▸ h'.2)).1.1, le_rfl⟩
    have q := Ev.revAppend (l := l.reverse) inferInstance p'
    rw [List.reverse_reverse] at q
    refine q.mono (fun _ g => ⟨(code_of_many g).1, ?_⟩) (by ring_nf; omega)
    have := size_append (l' := l') l; have := h.1 ▸ h.2; have := h'.1 ▸ h'.2
    rw [(code_of_many g).1]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem evApp (h : Ev E v l (sized a) c m) (h' : Ev E v l' (sized b) c' m') :
    Ev E v (l ++ l') (sized (a + b)) (.comp app_made.code (.pair c c')) (m + m' + 1 + (a * (2 * a.size + 56) + 40) + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, p, p'⟩ => e ▸ app_made.spec α E a b l l' u w p p'
end
theorem evPair [Data α] [Data γ] {x : α} {y : γ} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') :
    Ev E v (x, y) (sized (a + b + 1)) (.pair c c') (m + m' + 1) := codePair (h := h) (h' := h')
theorem evLabel {s : String} (h : Ev E v s named c m) : Ev E v (label s) (sized 200) (.comp label_made.code c) (m + 1200 + 1) :=
  inferInstance
def ofLength (n : ℕ) : Cost.Rep Bytes := fun y w => sized (8 * n + 2) y w ∧ y.length = n
theorem exFresh {Q : Type} {R : Q → Type} {J : Port Q R} [Flips E] (n : ℕ) : Cost.Ex E δ J v (fresh n) (ofLength n)
    (bytes_fixed n).code (40 * n + 8 * wd n + 64) :=
  ⟨((bytes_fixed n).spec E δ Q R J v).out.left _ fun _ _ _ p => ⟨⟨p.1, List.length_ofFn⟩, p.2⟩⟩
theorem evLe [Data α] {x : α} (h : Ev E v x (sized a) c m) (e : a ≤ b := by norm_num [wd_eq, size_lit]) : Ev E v x (sized b) c m :=
  h.as fun _ => sized_le e
theorem parts_le : ∀ l : List Bytes, 3 * l.length + 1 ≤ (code l).size
  | [] => le_rfl
  | x :: l => by
    have := parts_le l; have := size_pack x
    change _ ≤ (Cost.pack x).size + 1 + (code l).size + 1; rw [List.length_cons]; omega
theorem encShort {l : List Bytes} (h : Ev E v l (sized 5000) c m) :
    Ev E v (encode l) (sized 30000) (.comp encode_made.code c) (m + 1880000000) :=
  (h.comp fun w p => encode_made.spec E 5000 1666 30000 l w ⟨p, by have := parts_le l; have := p.1 ▸ p.2; omega⟩
    (encode_bits' p)).le (by norm_num)

abbrev shelfParts : Cost.Rep (ℕ × (ℕ → Option Bytes)) := Cost.both cnt (table (maybe (sized 520)))
def shelf : Cost.Rep (List Bytes) := fun l => shelfParts (l.length, fun i => l[i]?)
section
variable {l : List Bytes} {x : Bytes} {i : ℕ}
scoped instance (priority := 1100) [h : Ev E v l shelf c m] : Ev E v l.length cnt (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ p => ⟨_, _, rfl, p.1, le_rfl⟩
theorem get_made : Made 60 fun g => ∀ E (l : List Bytes) (i : ℕ) u w, shelf l u → cnt i w →
    Ev E (pair u w) (l.getD i []) (sized 520) g 700 := by
  apply Exists.intro; refine ⟨fun E l i u w h h' => ?_, ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z, z = (l.length, fun i : ℕ => l[i]?) := ⟨_, rfl⟩
    have : Has shelfParts z u := ⟨hz ▸ h⟩
    have : Has cnt i w := ⟨h'⟩
    refine Ev.le (Ev.as (e := (z.2 i).getD []) (r := sized 520) evCode fun _ p => ?_) (by norm_num)
    rw [List.getD_eq_getElem?_getD]; subst hz; exact p
  · exact Sized.out.trans (by decide +kernel)
scoped instance (priority := 1100) [h : Ev E v l shelf c m] [h' : Ev E v i cnt c' m'] :
    Ev E v (l.getD i []) (sized 520) (.comp get_made.code (.pair c c')) (m + m' + 1 + 700 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, p, p'⟩ => e ▸ get_made.spec E l i u w p p'
theorem add_made : Made 60 fun g => ∀ E (l : List Bytes) (x : Bytes) u w, shelf l u → sized 520 x w → l.length < 2 ^ 290 →
    Ev E (pair u w) (l ++ [x]) shelf g 1000 := by
  apply Exists.intro; refine ⟨fun E l x u w h h' e => ?_, ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z, z = (l.length, fun i : ℕ => l[i]?) := ⟨_, rfl⟩
    have : Has shelfParts z u := ⟨hz ▸ h⟩
    have : Has (sized 520) x w := ⟨h'⟩
    refine Ev.le (Ev.as (e := (z.1 + 1, Function.update z.2 z.1 (some x))) (r := Cost.both (sized (max 301 2 + 1)) (table (maybe (sized 520))))
      Ev.want fun _ p => ?_) (by norm_num)
    subst hz
    refine ⟨⟨by simpa using p.1.1, p.1.1 ▸ size_le_of_lt (d := 300) (by dsimp only; omega)⟩, ?_⟩
    convert p.2 using 1
    funext i
    simp only [Function.update_apply, List.getElem?_append, List.getElem?_singleton]
    split_ifs <;> simp_all; omega
  · exact Sized.out.trans (by decide +kernel)
theorem evAdd (h : Ev E v l shelf c m) (h' : Ev E v x (sized 520) c' m') (e : l.length < 2 ^ 290) :
    Ev E v (l ++ [x]) shelf (.comp add_made.code (.pair c c')) (m + m' + 1 + 1000 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e₀, p, p'⟩ => e₀ ▸ add_made.spec E l x u w p p' e
end

abbrev low (G : Setup) (β : ℕ) (φ : Fees) (x : Bool) : Port (KemCall G ⊕ Fun) (Two KemCall.Reply Fun.Ans) :=
  asking (ringPort φ) (side (funPort β φ.sec φ.ora) x)
variable {φ : Fees} {z : Bool}
abbrev funCode (x : Bool) (c : Code) : Code := .comp .ask (.pair (.num 1) (.pair (.num (cond x 1 0)) c))
theorem exFun {x : Bool} {f : Fun} {y : α} [Data α] (h : Ev E v y (sized a) c m) (e : code y = code f) (l : a ≤ cond x (2 ^ 15) (big β + 2 ^ 13)) :
    Cost.Ex E δ (low G β φ x) v (call (Sum.inr f)) ((low G β φ x).reply (.inr f)) (funCode x c) (m + a + cond x φ.sec φ.ora + 14) :=
  exLe (asked (J := low G β φ x) (x := .inr f) (s := a + 6) (f := cond x φ.sec φ.ora)
    (evPair (ev_num 1 2) (evPair (ev_num (cond x 1 0) 2 (by cases x <;> decide)) h)) fun _ p => by
      obtain ⟨_, _, -, q, -⟩ := h.out
      have q' : (code f).size ≤ _ := (e ▸ q.1 ▸ q.2).trans l
      refine ⟨⟨code (x, f), congrArg _ (p.1.trans ?_), rfl, by cases x <;> exact q'⟩, p.2.trans (by omega), by cases x <;> exact le_rfl⟩
      cases x <;> exact congrArg (fun u => pair _ (pair _ u)) e) (by omega)
theorem exG {s : String} {l : List Bytes} (h : Ev E v s named c m) (h' : Ev E v (encode l) (sized a) c' m') (e : a + 2 ^ 10 ≤ 2 ^ 15) :
    Cost.Ex E δ (low G β φ true) v (Safe.gAt s l) stream (funCode true (.pair (.num 1) (.pair (.comp label_made.code c) c')))
           (m + m' + a + φ.sec + 1500) :=
  exLe (exFun (x := true) (f := .g (label s) (encode l)) (evPair (ev_num 1 2) (evPair (evLabel h) h')) rfl
    (by simp only [cond]; omega)) (by simp only [cond]; omega)
theorem exPrf {s : String} {key : Bytes} {l : List Bytes} (h₀ : Ev E v key (sized 520) c'' m'') (h : Ev E v s named c m)
    (h' : Ev E v (encode l) (sized a) c' m') (e : a + 2 ^ 10 ≤ 2 ^ 15) : Cost.Ex E δ (low G β φ true) v (Safe.prfAt key s l) stream
      (funCode true (.pair (.num 2) (.pair c'' (.pair (.comp label_made.code c) c')))) (m'' + m + m' + a + φ.sec + 2100) :=
  exLe (exFun (x := true) (f := .prf key (label s) (encode l)) (evPair (ev_num 2 3) (evPair h₀ (evPair (evLabel h) h'))) rfl
    (by simp only [cond]; omega)) (by simp only [cond]; omega)
theorem exG' {s : String} {l : List Bytes} (h : Ev E v s named c m) (h' : Ev E v (encode l) (sized a) c' m') (e : a + 2 ^ 10 ≤ big β + 2 ^ 13) :
    Cost.Ex E δ (low G β φ false) v (Safe.gAt s l) heads (funCode false (.pair (.num 1) (.pair (.comp label_made.code c) c')))
           (m + m' + a + φ.ora + 1500) :=
  exLe (exFun (x := false) (f := .g (label s) (encode l)) (evPair (ev_num 1 2) (evPair (evLabel h) h')) rfl
    (by simp only [cond]; omega)) (by simp only [cond]; omega)
theorem exPrf' {s : String} {key : Bytes} {l : List Bytes} (h₀ : Ev E v key (sized 520) c'' m'') (h : Ev E v s named c m)
    (h' : Ev E v (encode l) (sized a) c' m') (e : a + 2 ^ 10 ≤ big β + 2 ^ 13) : Cost.Ex E δ (low G β φ false) v (Safe.prfAt key s l) heads
      (funCode false (.pair (.num 2) (.pair c'' (.pair (.comp label_made.code c) c')))) (m'' + m + m' + a + φ.ora + 2100) :=
  exLe (exFun (x := false) (f := .prf key (label s) (encode l)) (evPair (ev_num 2 3) (evPair h₀ (evPair (evLabel h) h'))) rfl
    (by simp only [cond]; omega)) (by simp only [cond]; omega)
theorem exEnc {j : Party G} (h : Ev E v j (sized 257) c m) : Cost.Ex E δ (low G β φ z) v (Safe.ringed (.enc j))
    (maybe (Cost.both (sized (2 ^ 14)) (sized 520))) (.comp .ask (.pair (.num 0) (.pair (.num 1) c))) (m + φ.move + 300) :=
  exLe (asked (J := low G β φ z) (x := .inl (.enc j)) (y := ((0 : ℕ), (1 : ℕ), j)) (s := 270) (f := φ.move) Ev.wantCode fun _ p =>
    ⟨⟨_, congrArg _ p.1, _, rfl, rfl, by simp [code, Val.fst]⟩, p.2.trans (by norm_num), le_rfl⟩) (by omega)
theorem exDec {j : Party G} {ct : Bytes} (h : Ev E v j (sized 257) c m) (h' : Ev E v ct (sized (2 ^ 14)) c' m') :
    Cost.Ex E δ (low G β φ z) v (Safe.ringed (.dec j ct)) (Cost.both (sized 520) (sized 2))
           (.comp .ask (.pair (.num 0) (.pair (.num 2) (.pair c (.pair c' (.num 0)))))) (m + m' + φ.move + 2 ^ 15) := by
  obtain ⟨_, _, -, hc, -⟩ := h'.out
  exact exLe (asked (J := low G β φ z) (x := .inl (.dec j ct)) (y := ((0 : ℕ), (2 : ℕ), j, ct, (0 : ℕ))) (s := 2 ^ 14 + 300) (f := φ.move)
    (evPair (ev_num 0 1) (evPair (ev_num 2 3) (evPair h (evPair h' (ev_num 0 1)))))
    fun _ p => ⟨⟨_, congrArg _ p.1, _, rfl, ⟨_, rfl, rfl, hc.1 ▸ hc.2⟩, by simp [code, Val.fst]⟩, p.2.trans (by norm_num), le_rfl⟩)
    (by norm_num; omega)
theorem long_le : big β + 2 ^ 12 + 2 ^ 10 ≤ big β + 2 ^ 13 := by omega
theorem longer_le : 600 + (big β + 2 ^ 12) + 2 ^ 10 ≤ big β + 2 ^ 13 := by omega
theorem short_le : 30000 + 2 ^ 10 ≤ 2 ^ 15 := by decide
theorem encOne {x : Bytes} (h : Ev E v x (sized 520) c m) :
    Ev E v (encode [x]) (sized 600) (.comp (encodeFew_made 0).code (.pair c (.num 0))) (m + 2 ^ 13) :=
  (Ev.encodeFew (k := 1) 0 ((evCons h evNil).as fun _ p => ⟨p, le_rfl⟩) le_rfl (by decide +kernel)).le (by norm_num [wd_eq, size_lit])
variable [L : Lends E G k β π]
include L
theorem encLong {l : List Bytes} (h : Ev E v l (sized (big β)) c m) (e : l.length ≤ 8) :
    Ev E v (encode l) (sized (big β + 2 ^ 12)) (.comp (encodeFew_made 3).code c) (m + 12 * big β + 2 ^ 21) :=
  Ev.encodeEight (h.as fun _ p => ⟨p, e⟩) (by have := L.large; unfold big; omega)
omit L

def safeAt (j : ℕ) : Cost.Rep (Safe G) := fun s w => Cost.both shelf (Cost.both shelf shelf) (s.kems, s.pairs, s.names) w ∧
  s.kems.length ≤ j ∧ s.pairs.length ≤ j ∧ s.names.length ≤ j
variable {j : ℕ} {s s' : Safe G} {x : Bytes}
scoped instance [h : Ev E v s (safeAt j) c m] : Ev E v s.kems shelf (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ p => ⟨_, _, rfl, p.1.1, le_rfl⟩
scoped instance [h : Ev E v s (safeAt j) c m] : Ev E v s.pairs shelf (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ p => ⟨_, _, rfl, p.1.2.1, le_rfl⟩
scoped instance [h : Ev E v s (safeAt j) c m] : Ev E v s.names shelf (.comp (.comp .snd .snd) c) (m + 3 + 1) :=
  h.comp fun _ p => ⟨_, _, rfl, p.1.2.2, le_rfl⟩
theorem evBoth {x : α} {y : γ} {r : Cost.Rep α} {r' : Cost.Rep γ} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') :
    Ev E v (x, y) (Cost.both r r') (.pair c c') (m + m' + 1) := inferInstance
theorem same (s : Safe G) [h : Ev E v s (safeAt j) c m] (e : (s'.kems, s'.pairs, s'.names) = (s.kems, s.pairs, s.names) := by rfl) :
    Ev E v s' (safeAt (j + 1)) c m := h.as fun _ p => by
  obtain ⟨e₁, e₂, e₃⟩ : s'.kems = s.kems ∧ s'.pairs = s.pairs ∧ s'.names = s.names := by simpa using e
  exact ⟨e ▸ p.1, by rw [e₁, e₂, e₃]; have := p.2; omega⟩
theorem built {c₁ c₂ c₃ : Code} {m₁ m₂ m₃ : ℕ} (h₁ : Ev E v s.kems shelf c₁ m₁) (h₂ : Ev E v s.pairs shelf c₂ m₂)
    (h₃ : Ev E v s.names shelf c₃ m₃) (e : s.kems.length ≤ j ∧ s.pairs.length ≤ j ∧ s.names.length ≤ j) :
    Ev E v s (safeAt j) (.pair c₁ (.pair c₂ c₃)) (m₁ + (m₂ + m₃ + 1) + 1) := (evBoth h₁ (evBoth h₂ h₃)).as fun _ p => ⟨p, e⟩
section
variable [h : Ev E v s (safeAt j) c m] (h' : Ev E v x (sized 520) c' m') (e : j < 2 ^ 290)
include h h' e
theorem addKem : Ev E v { s with kems := s.kems ++ [x] } (safeAt (j + 1)) (.pair (.comp add_made.code (.pair (.comp .fst c) c'))
    (.pair (.comp (.comp .fst .snd) c) (.comp (.comp .snd .snd) c))) (3 * m + m' + 1020) := by
  obtain ⟨_, _, -, p, -⟩ := h.out
  exact (built (s := { s with kems := s.kems ++ [x] }) (evAdd (l := s.kems) inferInstance h' (p.2.1.trans_lt e))
    (Ev.want (e := s.pairs)) (Ev.want (e := s.names)) (by have := p.2; simp; omega)).le (by omega)
theorem addPair : Ev E v { s with pairs := s.pairs ++ [x] } (safeAt (j + 1)) (.pair (.comp .fst c)
    (.pair (.comp add_made.code (.pair (.comp (.comp .fst .snd) c) c')) (.comp (.comp .snd .snd) c))) (3 * m + m' + 1020) := by
  obtain ⟨_, _, -, p, -⟩ := h.out
  exact (built (s := { s with pairs := s.pairs ++ [x] }) (Ev.want (e := s.kems)) (evAdd (l := s.pairs) inferInstance h'
    (p.2.2.1.trans_lt e)) (Ev.want (e := s.names)) (by have := p.2; simp; omega)).le (by omega)
theorem addName : Ev E v { s with names := s.names ++ [x] } (safeAt (j + 1)) (.pair (.comp .fst c)
    (.pair (.comp (.comp .fst .snd) c) (.comp add_made.code (.pair (.comp (.comp .snd .snd) c) c')))) (3 * m + m' + 1020) := by
  obtain ⟨_, _, -, p, -⟩ := h.out
  exact (built (s := { s with names := s.names ++ [x] }) (Ev.want (e := s.kems)) (Ev.want (e := s.pairs))
    (evAdd (l := s.names) inferInstance h' (p.2.2.2.trans_lt e)) (by have := p.2; simp; omega)).le (by omega)
end
abbrev fee (π : ℕ) (φ : Fees) : ℕ := 26 * 2 ^ 28 + 2 ^ 24 + 208 * π + φ.move + 2 * φ.ora
abbrev load (_ : ℕ) (φ : Fees) : ℕ := 22200000000 + φ.sec
abbrev loads (_ : ℕ) (φ : Fees) : ℕ := 26900000000 + 8 * φ.sec
def Does (k : Kit G) {A : Type} (f : A → SecretCall G) (z : Bool) (n : ℕ → Fees → ℕ) (c : Code) : Prop :=
  ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ j a v (s : Safe G) t, j < 2 ^ 290 → secCall β (f a) v → safeAt j s t →
    Cost.Ex E δ (low G β φ z) (pair v t) (s.answer k false (f a)) (Cost.both (secReply (f a)) (safeAt (j + 1))) c (n π φ)
end MoulinMajority.Counted.Programs.Safe
