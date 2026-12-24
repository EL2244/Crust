import Rime.Counted.Proof.Samplers.Sets
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q scale modq image)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Le)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n W : ℕ}
variable {γ : Type}
theorem Ev.codes [Data α] [Data β] {x : α} {y : β} {r r'} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') [s : _root_.Cost.Sub r exact]
    [s' : _root_.Cost.Sub r' exact] : Ev E v (x, y) exact (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, e, p, p'⟩ => by rw [e, s.out _ _ p, s'.out _ _ p']; rfl
theorem Ev.on [Data α] {x : α} {e : β} {r r'} (h : Ev E v x r c m) [s : _root_.Cost.Sub r exact] (g : Ev E (code x) e r' c' m') :
    Ev E v e r' (.comp c' c) (m + m' + 1) := h.comp fun _ p => s.out _ _ p ▸ g
theorem Ev.onTwo [Data α] [Data β] {x : α} {y : β} {e : γ} {r r' r''} (h : Ev E v x r c m) (h' : Ev E v y r' c' m')
    [_root_.Cost.Sub r exact] [_root_.Cost.Sub r' exact] (g : Ev E (code (x, y)) e r'' d k) : Ev E v e r'' (.comp d (.pair c c')) (m + m' + 1 + k + 1) :=
  Ev.on (Ev.codes h h') g
theorem Ev.fit [Data α] {x : α} {r} (h : Ev E v x r c m) [s : _root_.Cost.Sub r exact] (g : (code x).size ≤ b) : Ev E v x (sized b) c m :=
  h.as fun _ p => ⟨s.out _ _ p, s.out _ _ p ▸ g⟩
theorem Ev.plus {x y : ℕ} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') :
    Ev E v (x + y) (sized (max a b + 1)) (ap .add c c') (m + m' + 1 + (a + b) + 1) := inferInstance
theorem Ev.minus {x y : ℕ} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') :
    Ev E v (x - y) (sized a) (ap .sub c c') (m + m' + 1 + (a + b) + 1) := inferInstance

abbrev downCode (n : ℕ) (c : Code) : Code :=
  upTo n (.num 0) (.pair (.comp c (.pair (.comp .fst .fst) (ap .sub (.num (n - 1)) (.comp .snd .fst)))) .snd)
theorem evDown [Data β] {f : Fin n → β} (h : ∀ i : Fin n, Ev E (pair v (num i)) (f i) exact c m) :
    Ev E v f exact (downCode n c) (n * (m + 5 * n.size + 34) + n.size + 11) :=
  (Ev.upTo (m := m + 3 * n.size + 17) (m' := 1) (x := ()) (r := fun _ s => s = num 0) (fun i s => s = code ((List.ofFn f).drop (n - i)))
    ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ u => by rw [u, List.drop_eq_nil_of_le (by simp)]; rfl) (fun i e s u => by
      have e' : n - 1 - i < n := by omega
      obtain ⟨w, j, h1, h2, h3⟩ := (h ⟨n - 1 - i, e'⟩).out
      have := Nat.size_le_size (Nat.sub_le n 1); have := Nat.size_le_size e.le
      refine ⟨pair w s, 3 + ((n - 1).size + 1 + 3 + 1 + ((n - 1).size + i.size + 1) + 1) + 1 + j + 1 + 1 + 1, ?_, ?_, by omega⟩
      · simp only [run]; show ((run E c (pair v (num (n - 1 - i)))).bind _).bind _ = _; rw [h1]; rfl
      · rw [show n - (i + 1) = n - 1 - i by omega, List.drop_eq_getElem_cons (by simpa using e'), List.getElem_ofFn,
          show n - 1 - i + 1 = n - i by omega, h2, u]; rfl)
    fun _ u => by rw [Nat.sub_self, List.drop_zero] at u; exact u).le (by ring_nf; omega)
theorem Ev.down [Data β] {f : Fin n → β} {r} [s : _root_.Cost.Sub r exact] (h : ∀ i : _root_.Cost.Held (sized (wd n) : _root_.Cost.Rep (Fin n)), Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v f exact (downCode n c) (n * (m + 5 * n.size + 34) + n.size + 11) := evDown fun i => (h (index i le_rfl)).into
abbrev zipCell (d : Code) : Code := .ite (.comp .fst (.comp .snd .fst))
  (.pair (.comp .snd (.comp .fst (.comp .snd .fst))) (.pair (.comp d (.pair (.comp .fst .fst) (.pair .snd (.comp .fst (.comp .fst (.comp .snd .fst))))))
    (.comp .snd (.comp .snd .fst)))) (.comp .snd .fst)
abbrev zipCode (c c' d : Code) : Code := walk (.comp .snd (walk c (.pair c' (.num 0)) (zipCell d))) (.num 0) (.pair .snd (.comp .snd .fst))
theorem Ev.zipWith {f : α → β → γ} {l : List α} {l' : List β} {r r' s k'} (h : Ev E v l (many r k) c m) (h' : Ev E v l' (many r' k') c' m')
    (g : ∀ z : _root_.Cost.Held (both r r'), Ev E (pair v z.w) (f z.a.1 z.a.2) s d j) :
    Ev E v (List.zipWith f l l') (many s k) (zipCode c c' d) (m + m' + k * (j + 2 * k.size + 85) + 37) := by
  have h1 : Ev E v (List.zipWith f l l').reverse (many s k) _ _ :=
    Ev.comp (m' := 1) (c' := .snd) (e := ()) (r := fun _ t => many s k (List.zipWith f l l').reverse t.snd)
      (h.walk (c'' := zipCell d) (m'' := j + 34) (fun p t => many r' k' (l'.drop p.length) t.fst ∧ many s p.length (List.zipWith f p l').reverse t.snd)
        (h'.two (evNil (r := s) (k := 0))) (fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩) (fun p y t e u x q ⟨g₁, g₂⟩ => ?_)
        fun _ g => g.2.le (g.2.1.trans h.long)) fun _ g => ⟨_, _, rfl, g, le_rfl⟩
  · exact (by simpa using (inferInstance : Ev E v (List.zipWith f l l').reverse.reverse _ _ _) : Ev E v _ _ _ _).le (by ring_nf; omega)
  cases e' : l'.drop p.length with
  | nil =>
    rw [e'] at g₁
    have z : List.zipWith f (p ++ [y]) l' = List.zipWith f p l' := by
      rw [List.drop_eq_nil_iff] at e'
      exact List.ext_getElem (by simp; omega) fun i a b => by simp at b; simp [List.getElem_append_left b.1]
    refine ⟨x, _, run_else (m := 5) (by rw [← many_nil.1 g₁]; rfl) rfl, ⟨?_, ?_⟩, by omega⟩
    · rw [List.length_append, ← List.drop_drop, e']; exact g₁
    · rw [z]; exact g₂.le (g₂.1.trans (by simp))
  | cons y' t' =>
    rw [e'] at g₁; obtain ⟨a, b, e₁, g₃, g₄⟩ := g₁.split
    have z : List.zipWith f (p ++ [y]) l' = List.zipWith f p l' ++ [f y y'] := by
      conv_lhs => rw [← List.take_append_drop p.length l', e']
      have : p.length ≤ l'.length := by by_contra c; rw [List.drop_eq_nil_of_le (by omega)] at e'; cases e'
      rw [List.zipWith_append (by simp [this])]; simp [List.zipWith_eq_zipWith_take_min (l₁ := p) (l₂ := l'), this]
    have A : Ev E (pair (pair v x) u) (f y y') s _ (13 + j + 1) := Ev.comp (e := ()) (r := fun _ t => t = pair v (pair u a))
      (c := .pair (.comp .fst .fst) (.pair .snd (.comp .fst (.comp .fst (.comp .snd .fst))))) ⟨_, 13, rfl, by change pair v (pair u x.fst.fst) = _; rw [e₁]; rfl, le_rfl⟩
      fun _ e => e ▸ g ⟨(y, y'), pair u a, q, g₃⟩
    have B : Ev E (pair (pair v x) u) () (fun _ t => t = b) (.comp .snd (.comp .fst (.comp .snd .fst))) 7 :=
      ⟨_, 7, rfl, by change x.fst.snd = _; rw [e₁]; rfl, le_rfl⟩
    have C : Ev E (pair (pair v x) u) () (fun _ t => t = x.snd) (.comp .snd (.comp .snd .fst)) 5 := ⟨_, 5, rfl, rfl, le_rfl⟩
    obtain ⟨_, i, h₁, ⟨b', _, rfl, e₂, o, _, rfl, h₂, rfl⟩, h₃⟩ := (B.two (A.two C)).out
    refine ⟨_, _, run_then (x := pair a b) (m := 5) (by rw [← e₁]; rfl) (by simp) h₁, ⟨?_, ?_⟩, by omega⟩
    · rw [List.length_append, ← List.drop_drop, e', show b' = b from e₂]; exact g₄
    · rw [z]; simpa [snd] using many.cons h₂ g₂
instance (priority := 900) evZipWith {f : α → β → γ} {l l' r r' s' k'} [h : Ev E v l (many r k) c m] [h' : Ev E v l' (many r' k') c' m']
    {s : _root_.Cost.Held (both r r') → _root_.Cost.Rep γ} [g : ∀ z : _root_.Cost.Held (both r r'), Ev E (pair v z.w) (f z.a.1 z.a.2) (s z) d j] [e : Const s s'] :
    Ev E v (List.zipWith f l l') (many s' k) (zipCode c c' d) (m + m' + k * (j + 2 * k.size + 85) + 37) := by
  obtain rfl := e.out; exact Ev.zipWith h h' g
theorem many_and {r : _root_.Cost.Rep α} {P : α → Prop} : ∀ {l : List α} {w}, many r k l w → (∀ x ∈ l, P x) → many (fun x u => r x u ∧ P x) k l w
  | [], _, h, _ => many_nil.2 (many_nil.1 h)
  | x :: l, _, h, g => by
    obtain ⟨u, t, rfl, p, p'⟩ := h.split
    exact (many.cons ⟨p, g x (by simp)⟩ (many_and p' fun y e => g y (by simp [e]))).le h.1
theorem cells [Data α] {x : Fin n → α} {r : _root_.Cost.Rep α} {N} (l : n ≤ N) (h : ∀ i, r (x i) (code (x i))) : many r N (List.ofFn x) (code x) :=
  (many_code (l := List.ofFn x) (by simpa [List.forall_mem_ofFn_iff] using h)).le (by simpa using l)
theorem Ev.places [Data α] [Data β] [Data γ] {f : α → β → γ} {x : Fin n → α} {y : Fin n → β} {r r' s} (N : ℕ) (l : n ≤ N)
    (hx : ∀ i, r (x i) (code (x i))) (hy : ∀ i, r' (y i) (code (y i))) [t : _root_.Cost.Sub s exact]
    (g : ∀ z : _root_.Cost.Held (both r r'), Ev E z.w (f z.a.1 z.a.2) s d j) :
    Ev E (code (x, y)) (fun i => f (x i) (y i)) exact (zipCode .fst .snd (.comp d .snd)) (N * (j + 2 * N.size + 87) + 39) :=
  ((Ev.zipWith (ev_fst (cells l hx)) (ev_snd' (cells l hy)) fun z => (ev_snd (r := fun _ u => u = z.w) (x := ()) rfl).comp
    fun _ e => e ▸ g z).as fun _ p => by
      rw [show List.zipWith f (List.ofFn x) (List.ofFn y) = List.ofFn fun i => f (x i) (y i) from List.ext_getElem (by simp) (by simp)] at p
      exact many_exact t.out p).le (by ring_nf; omega)
abbrev mapCode (c d : Code) : Code := walk (walk c (.num 0) (.pair (atCell d) (.comp .snd .fst))) (.num 0) (.pair .snd (.comp .snd .fst))
theorem Ev.each [Data α] [Data β] {f : α → β} {x : Fin n → α} {r s} (N : ℕ) (l : n ≤ N) (hx : ∀ i, r (x i) (code (x i))) [t : _root_.Cost.Sub s exact]
    (g : ∀ z : _root_.Cost.Held r, Ev E z.w (f z.a) s d j) :
    Ev E (code x) (fun i => f (x i)) exact (mapCode .id (.comp d .snd)) (N * (j + 2 * N.size + 63) + 35) := by
  have := (ev_id (E := E) (cells l hx)).revMap fun z => (ev_snd (r := fun _ u => u = z.w) (x := ()) rfl).comp fun _ e => e ▸ g z
  refine ((inferInstance : Ev E _ ((List.ofFn x).map f).reverse.reverse _ _ _).as fun _ p => ?_).le (by ring_nf; omega)
  rw [List.reverse_reverse, List.map_ofFn] at p; exact many_exact t.out p
theorem zeros_made (n : ℕ) (z : Val) : Made (2 * wd n + z.size + 50) fun c => ∀ (α : Type) [Data α] E v (y : α), code y = z →
    Ev E v (fun _ : Fin n => y) exact c (n * (z.size + 5 * n.size + 34) + n.size + 11) :=
  ⟨_, fun α _ E v y e => evDown (c := quote z) fun i => ⟨_, _, run_quote E _ _, e.symm, le_rfl⟩, Sized.out.trans (by
    have := Nat.size_le_size (Nat.sub_le n 1); simp only [wd_eq, sz]; omega)⟩

section
variable {M : ℕ}
theorem mod_size [NeZero M] (h : M ≤ 2 ^ b) (x : ZMod M) : (code x).size ≤ b + 1 :=
  Nat.succ_le_succ (Nat.size_le.2 ((ZMod.val_lt x).trans_le h))
def red (z : ℕ × ℕ) : ℕ := if z.2 < z.1 then z.2 else z.2 - z.1
theorem red_made : Made 30 fun c => ∀ E (z : ℕ × ℕ) w, both (sized 25) (sized 26) z w → Ev E w (red z) (sized 26) c 130 :=
  ⟨_, fun E z w p => have : Has _ z w := ⟨p⟩; Ev.le (by unfold red; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_red {s : ℕ} {x : ZMod M} [NeZero M] (l : M ≤ 2 ^ 23) (h : Ev E v s (sized a) c m) (g : s < 2 * M) (e : x.val = s % M) :
    Ev E v x exact (.comp red_made.code (.pair (cst 24 M) c)) (m + 157) :=
  (((ev_cst (N := 2 ^ 23) l (by decide)).via h fun u w p p' => red_made.spec E (M, s) _ ⟨sized_le (by decide +kernel) (upto_sized p),
    p'.1, p'.1 ▸ Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩).as fun _ p => by
      rw [p.1]; change num _ = num _; rw [e, red]; split_ifs with t
      · rw [Nat.mod_eq_of_lt t]
      · rw [Nat.mod_eq_sub_mod (not_lt.1 t), Nat.mod_eq_of_lt (by omega)]).le (by omega)
theorem addMod_made (M : ℕ) : Made 70 fun c => ∀ [NeZero M], M ≤ 2 ^ 23 → ∀ E (z : _root_.Cost.Held (both (sized 24 : _root_.Cost.Rep (ZMod M)) (sized 24))),
    Ev E z.w (z.a.1 + z.a.2) exact c 220 :=
  ⟨_, fun l E z => (ev_red l (inferInstance : Ev E z.w (z.a.1.val + z.a.2.val) _ _ _)
    (by have := ZMod.val_lt z.a.1; have := ZMod.val_lt z.a.2; omega) (ZMod.val_add ..)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem subMod_made (M : ℕ) : Made 110 fun c => ∀ [NeZero M], M ≤ 2 ^ 23 → ∀ E (z : _root_.Cost.Held (both (sized 24 : _root_.Cost.Rep (ZMod M)) (sized 24))),
    Ev E z.w (z.a.1 - z.a.2) exact c 300 :=
  ⟨_, fun l E z => by
    have : Ev E z.w M (sized 25) _ _ := (ev_cst (b := 24) (N := 2 ^ 23) l (by decide)).as fun _ p => sized_le (by decide +kernel) (upto_sized p)
    have := ZMod.val_lt z.a.1; have := ZMod.val_lt z.a.2
    refine (ev_red l (inferInstance : Ev E z.w (M - z.a.2.val + z.a.1.val) _ _ _) (by omega) ?_).le (by decide +kernel)
    rw [← ZMod.val_natCast]; congr 1; push_cast [this.le]; simp; ring, Sized.out.trans (by decide +kernel)⟩
theorem negMod_made (M : ℕ) : Made 110 fun c => ∀ [NeZero M], M ≤ 2 ^ 23 → ∀ E (z : _root_.Cost.Held (sized 24 : _root_.Cost.Rep (ZMod M))),
    Ev E z.w (-z.a) exact c 240 :=
  ⟨_, fun l E z => by
    have : Ev E z.w M (sized 25) _ _ := (ev_cst (b := 24) (N := 2 ^ 23) l (by decide)).as fun _ p => sized_le (by decide +kernel) (upto_sized p)
    have := ZMod.val_lt z.a
    exact (ev_red l (inferInstance : Ev E z.w (M - z.a.val) _ _ _) (by omega) (ZMod.neg_val' _)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
variable [NeZero M]
theorem ev_addMods (l : M ≤ 2 ^ 23) (g : n ≤ 1536) (x y : Fin n → ZMod M) :
    Ev E (code (x, y)) (x + y) exact (zipCode .fst .snd (.comp (addMod_made M).code .snd)) 506000 :=
  (Ev.places 1536 g (fun i => ⟨rfl, mod_size l _⟩) (fun i => ⟨rfl, mod_size l _⟩) ((addMod_made M).spec l E)).le (by decide +kernel)
theorem ev_subMods (l : M ≤ 2 ^ 23) (g : n ≤ 1536) (x y : Fin n → ZMod M) :
    Ev E (code (x, y)) (x - y) exact (zipCode .fst .snd (.comp (subMod_made M).code .snd)) 629000 :=
  (Ev.places 1536 g (fun i => ⟨rfl, mod_size l _⟩) (fun i => ⟨rfl, mod_size l _⟩) ((subMod_made M).spec l E)).le (by decide +kernel)
end

theorem q_le : q ≤ 2 ^ 23 := by decide
theorem vec_size (x : Vec n Fq) : (code x).size ≤ n * 256 * 25 + 1 := size_list fun i => fq_size (x i)
theorem zeroVec_made (n : ℕ) : Made 100 fun c => n ≤ 6 → ∀ E v, Ev E v (0 : Vec n Fq) (sized (n * 256 * 25 + 1)) c 140000 := by
  by_cases h : n ≤ 6
  · have s : (n * 256).size ≤ 11 := Nat.size_le.2 (by omega)
    refine ⟨_, fun _ E v => (Ev.fit ((zeros_made (n * 256) (num 0)).spec Fq E v 0 rfl) (vec_size _)).le ?_,
      Sized.out.trans (by simp only [wd_eq, Val.size, sz]; omega)⟩
    have := Nat.mul_le_mul (show n * 256 ≤ 1536 by omega) (show (num 0).size + 5 * (n * 256).size + 34 ≤ 90 by simp only [Val.size, sz]; omega)
    omega
  · exact ⟨.id, fun g => absurd g h, by decide⟩
theorem negVec_made (n : ℕ) : Made 400 fun c => n ≤ 6 → ∀ E (x : Vec n Fq), Ev E (code x) (-x) (sized (n * 256 * 25 + 1)) c 500000 :=
  ⟨_, fun h E x => (Ev.fit (Ev.each 1536 (by omega) (fun i => ⟨rfl, fq_size _⟩) ((negMod_made q).spec q_le E)) (vec_size (-x))).le
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem addVec_made (n : ℕ) : Made 500 fun c => n ≤ 6 → ∀ E (x y : Vec n Fq),
    Ev E (code (x, y)) (x + y) (sized (n * 256 * 25 + 1)) c 506000 :=
  ⟨_, fun h E x y => Ev.fit (ev_addMods q_le (by omega) x y) (vec_size _), Sized.out.trans (by decide +kernel)⟩
theorem subVec_made (n : ℕ) : Made 500 fun c => n ≤ 6 → ∀ E (x y : Vec n Fq),
    Ev E (code (x, y)) (x - y) (sized (n * 256 * 25 + 1)) c 629000 :=
  ⟨_, fun h E x y => Ev.fit (ev_subMods q_le (by omega) x y) (vec_size _), Sized.out.trans (by decide +kernel)⟩
theorem modq_made (n : ℕ) : Made 500 fun c => n ≤ 6 → ∀ a E (x : Vec n ℤ) w, table (sized a) x w →
    Ev E w (modq x) (sized (n * 256 * 25 + 1)) c (1500000 + 40000 * a) := by
  by_cases h : n ≤ 6
  · have s : (n * 256).size ≤ 11 := Nat.size_le.2 (by omega)
    have := Nat.size_le_size (Nat.sub_le (n * 256) 1)
    apply Exists.intro
    refine ⟨fun _ a E x w p => ?_, ?_⟩
    · have : Has _ x w := ⟨p⟩
      refine (Ev.fit (Ev.down (f := modq x) fun i => (inferInstance : Ev E _ ((x i.a : ℤ) : Fq) (sized _) _ _)) (vec_size _)).le ?_
      refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul (show n * 256 ≤ 1536 by omega)
        (show _ ≤ 950 + 24 * a by simp only [wd_eq, sz, q]; omega)) _) _).trans (by omega)
    · exact Sized.out.trans (by simp only [wd_eq, sz, q]; omega)
  · exact ⟨.id, fun g => absurd g h, by decide⟩
theorem sumSets_made : Made 800 fun c => ∀ n k E (f : Sets n k → Vec 6 Fq) w, bySets exact f w →
    Ev E w ((sets n k).map f).sum six c 5300000 :=
  ⟨_, fun n k E f w p => by
    rw [List.sum_eq_foldl]
    have h : Ev E w ((sets n k).map f) (many exact 10) .id 1 := ev_id p
    exact (h.foldl six ((zeroVec_made 6).spec le_rfl E w) fun z => Ev.onTwo (inferInstance : Ev E _ z.a.1 six _ _)
      (inferInstance : Ev E _ z.a.2 exact _ _) ((addVec_made 6).spec le_rfl E z.a.1 z.a.2)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end Rime.Counted
