import Refine.Yedoma.Statement.Adders
import Refine.Yedoma.Proof.Basics
/-! # Rules for steps in the clear -/
namespace Refine.Yedoma
open _root_.ExactSeeds.Lines (Bit)
variable {σ W S α β γ : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' u'' : V.World} {k k' n : ℕ} {t t' : List W}

namespace Reading
theorem Later.has (h : V.Later k t u u') {w} (x : V.Has u w n) : V.Has u' w n := h.2.2.2.2.1 w n x
theorem Later.shows (h : V.Later k t u u') {p} (x : V.Shows u p n) : V.Shows u' p n := h.2.2.2.2.2.1 p n x
theorem Later.top (h : V.Later k t u u') (x : V.Tops u n) : V.Tops u' n := h.2.2.2.2.2.2 n x
theorem Later.agrees (h : V.Later k t u u') (x : V.Agrees u') : V.Agrees u := h.2.2.2.1 x
theorem Later.is (h : V.Later k t u u') {w f} (x : V.Is u w n f) : V.Is u' w n f := ⟨h.has x.1, fun a => x.2 (h.agrees a)⟩
theorem Later.opens (h : V.Later k t u u') {p f} (x : V.Opens u p n f) : V.Opens u' p n f := ⟨h.shows x.1, fun a => x.2 (h.agrees a)⟩
theorem Later.fits (h : V.Later k t u u') {l} (x : V.Fits u n l) : V.Fits u' n l := fun w m => h.has (x w m)
theorem Later.each (h : V.Later k t u u') {p} (x : V.Each u n p) : V.Each u' n p := fun a => x (h.agrees a)
theorem Later.mono (h : V.Later k t u u') (hk : k ≤ k') : V.Later k' t u u' := ⟨by have := h.1; omega, h.2⟩
theorem Each.mono {p q : ℕ → Prop} (x : V.Each u n p) (h : ∀ l < n, p l → q l) : V.Each u n q := fun a l m => h l m (x a l m)
theorem Each.and {p q : ℕ → Prop} (x : V.Each u n p) (y : V.Each u n q) : V.Each u n fun l => p l ∧ q l :=
  fun a l m => ⟨x a l m, y a l m⟩
theorem Is.each {w f} (x : V.Is u w n f) : V.Each u n fun l => V.val w l = f l := x.2
@[simp] theorem value_zero (l) : V.value .Zero l = 0 := rfl
@[simp] theorem value_one (l) : V.value .One l = 1 := rfl
@[simp] theorem value_is (w l) : V.value (.Is w) l = V.val w l := rfl
@[simp] theorem fits_nil : V.Fits u n [] := nofun
theorem fits_append {l m} : V.Fits u n (l ++ m) ↔ V.Fits u n l ∧ V.Fits u n m := by
  simp [Fits, or_imp, forall_and]
theorem fits_cons {a l} : V.Fits u n (a :: l) ↔ V.Fits u n [a] ∧ V.Fits u n l := fits_append (l := [a])
@[simp] theorem fits_zero : V.Fits u n [.Zero] := by simp [Fits]
@[simp] theorem fits_one : V.Fits u n [.One] := by simp [Fits]
@[simp] theorem fits_is {w} : V.Fits u n [.Is w] ↔ V.Has u w n := by simp [Fits]
theorem Fits.sub {l m} (x : V.Fits u n m) (h : ∀ a ∈ l, a ∈ m) : V.Fits u n l := fun w a => x w (h _ a)
theorem Fits.one {l a} (x : V.Fits u n l) (h : a ∈ l) : V.Fits u n [a] := x.sub (by simpa using h)
theorem Fits.get {l : List (Member W)} (x : V.Fits u n l) (i : ℕ) : V.Fits u n [l[i]!] := by
  by_cases h : i < l.length
  · exact x.one (by simp [h])
  · simp [h, default]
/-- More room, a weaker claim on the result, and the same list of tops. -/
theorem Gives.mono {x : Does σ α} {p q : α → V.World → Prop} {f g : α → List W} (h : V.Gives k u x p f) (hk : k ≤ k')
    (hp : ∀ a u', V.Later k (f a) u u' → p a u' → q a u' ∧ f a = g a) : V.Gives k' u x q g := by
  intro s hs hr
  obtain ⟨a, s', u', e, h1, h2, h3⟩ := h s hs (by omega)
  obtain ⟨h4, h5⟩ := hp a u' h2 h3
  exact ⟨a, s', u', e, h1, h5 ▸ h2.mono hk, h4⟩
theorem Gives.imp {x : Does σ α} {p q : α → V.World → Prop} {f : α → List W} (h : V.Gives k u x p f)
    (hp : ∀ a u', V.Later k (f a) u u' → p a u' → q a u') : V.Gives k u x q f := h.mono le_rfl fun a u' l x => ⟨hp a u' l x, rfl⟩
theorem Gives.more {x : Does σ α} {p : α → V.World → Prop} {f : α → List W} (h : V.Gives k u x p f) (hk : k ≤ k') :
    V.Gives k' u x p f := h.mono hk fun _ _ _ x => ⟨x, rfl⟩
end Reading

namespace Chain
variable (C : Chain G V)
include C
theorem same (u : V.World) (k : ℕ) : V.Later k [] u u :=
  ⟨by omega, by simp, C.refl u, id, fun _ _ => id, fun _ _ => id, fun _ => id⟩
theorem next (a : V.Later k t u u') (b : V.Later k' t' u' u'') : V.Later (k + k') (t ++ t') u u'' :=
  ⟨by have := a.1; have := b.1; omega, by rw [b.2.1, a.2.1, List.append_assoc], C.trans _ _ _ a.2.2.1 b.2.2.1,
    fun x => a.agrees (b.agrees x), fun _ _ x => b.has (a.has x), fun _ _ x => b.shows (a.shows x), fun _ x => b.top (a.top x)⟩
theorem pure {a : α} {p : α → V.World → Prop} (h : p a u) : V.Gives k u (pure a) p :=
  fun s hs _ => ⟨a, s, u, rfl, hs, C.same u k, h⟩
/-- A step that only reads. -/
theorem read {x : Does σ α} {p : α → V.World → Prop} (h : ∀ s, V.Holds s u → ∃ a, x s = some (a, s) ∧ p a u) : V.Gives k u x p := by
  intro s hs _
  obtain ⟨a, e, h⟩ := h s hs
  exact ⟨a, s, u, e, hs, C.same u k, h⟩
theorem need {p : Prop} (h : p) : V.Gives k u (need p) fun _ u' => u' = u := C.read fun s _ => ⟨(), by simp [h], rfl⟩
theorem entry {l : List α} {i : ℕ} (h : i < l.length) : V.Gives k u (entry l i) fun a u' => a = l[i] ∧ u' = u :=
  C.read fun s _ => ⟨l[i], by simp [h], rfl, rfl⟩
theorem lanesOf {w} (h : V.Has u w n) : V.Gives k u (G.lanesOf w) fun a u' => a = n ∧ u' = u :=
  C.read fun s hs => ⟨n, by simp [Gates.lanesOf, (C.count s u w n hs h).1], rfl, rfl⟩
/-- One step after another, where either may call keepTop. -/
theorem bindTops {x : Does σ α} {f : α → Does σ β} {p : α → V.World → Prop} {q : β → V.World → Prop} {tx : α → List W}
    {tf : α → β → List W} {tb : β → List W} {k₁ k₂ : ℕ} (hx : V.Gives k₁ u x p tx) (hk : k₁ + k₂ ≤ k)
    (hf : ∀ a u', V.Later k₁ (tx a) u u' → p a u' → V.Gives k₂ u' (f a) (fun b u'' => q b u'' ∧ tx a ++ tf a b = tb b) (tf a)) :
    V.Gives k u (x >>= f) q tb := by
  intro s hs hr
  obtain ⟨a, s', u', e, h1, h2, h3⟩ := hx s hs (by omega)
  obtain ⟨b, s'', u'', e', h4, h5, h6, h7⟩ := hf a u' h2 h3 s' h1 (by have := h2.1; omega)
  exact ⟨b, s'', u'', run_bind.2 ⟨a, s', e, e'⟩, h4, h7 ▸ (C.next h2 h5).mono hk, h6⟩
/-- One step after another, where the first does not call keepTop. The second has the room that is left. -/
theorem bind {x : Does σ α} {f : α → Does σ β} {p : α → V.World → Prop} {q : β → V.World → Prop} {tb : β → List W} {k₁ : ℕ}
    (hx : V.Gives k₁ u x p) (hk : k₁ ≤ k) (hf : ∀ a u', V.Later k₁ [] u u' → p a u' → V.Gives (k - k₁) u' (f a) q tb) :
    V.Gives k u (x >>= f) q tb :=
  C.bindTops (tf := fun _ => tb) hx (by omega) fun a u' l h => (hf a u' l h).imp fun _ _ _ h => ⟨h, rfl⟩
theorem map {x : Does σ α} {f : α → β} {q : β → V.World → Prop} (hx : V.Gives k u x fun a => q (f a)) : V.Gives k u (f <$> x) q := by
  rw [← bind_pure_comp]
  exact C.bind hx le_rfl fun _ _ _ h => C.pure h
/-- A fold whose turn i costs c i. P i holds before the turn i. -/
theorem foldlM' {f : α → γ → Does σ α} (P : ℕ → α → V.World → Prop) (c : ℕ → ℕ) {l : List γ} {a : α} (h0 : P 0 a u)
    (hs : ∀ i (h : i < l.length) a u', V.Later (∑ j ∈ Finset.range i, c j) [] u u' → P i a u' → V.Gives (c i) u' (f a l[i]) (P (i + 1))) :
    V.Gives (∑ j ∈ Finset.range l.length, c j) u (l.foldlM f a) (P l.length) := by
  induction l using List.reverseRecOn with
  | nil => exact C.pure h0
  | append_singleton l x ih =>
    rw [List.foldlM_append, List.length_append, List.length_singleton, Finset.sum_range_succ]
    refine C.bind (ih fun i h a u' hl hp => ?_) (by omega) fun b u' hl hp => ?_
    · have := hs i (by simp; omega) a u' hl hp
      rwa [List.getElem_append_left h] at this
    · simpa using hs l.length (by simp) b u' hl hp
/-- The same, where each turn costs k. -/
theorem foldlM {f : α → γ → Does σ α} (P : ℕ → α → V.World → Prop) {l : List γ} {a : α} (h0 : P 0 a u)
    (hs : ∀ i (h : i < l.length) a u', V.Later (i * k) [] u u' → P i a u' → V.Gives k u' (f a l[i]) (P (i + 1))) :
    V.Gives (l.length * k) u (l.foldlM f a) (P l.length) := by
  simpa using C.foldlM' P (fun _ => k) h0 fun i h a u' hl => hs i h a u' (by simpa using hl)
/-- mapM, where the result for item i meets Q i, which later worlds keep. -/
theorem mapM {g : γ → Does σ β} (Q : ℕ → β → V.World → Prop) {l : List γ}
    (keep : ∀ i b u u' k, V.Later k [] u u' → Q i b u → Q i b u')
    (hs : ∀ i (h : i < l.length) u', V.Later (i * k) [] u u' → V.Gives k u' (g l[i]) (Q i)) :
    V.Gives (l.length * k) u (l.mapM g) fun m u' => m.length = l.length ∧ ∀ i (h : i < m.length), Q i m[i] u' := by
  rw [mapM_as_fold]
  refine C.foldlM (fun i (m : List β) u' => m.length = i ∧ ∀ j (h : j < m.length), Q j m[j] u') ⟨rfl, by simp⟩ ?_
  rintro i h m u' hl ⟨rfl, hm⟩
  refine C.map ((hs _ h u' hl).imp fun b u'' hl' hb => ⟨by simp, fun j hj => ?_⟩)
  by_cases c : j < m.length
  · rw [List.getElem_append_left c]; exact keep _ _ _ _ _ hl' (hm j c)
  · have : j = m.length := by simp at hj; omega
    subst this; simpa using hb
end Chain

/-- The same reading, with room counted in units of d. -/
abbrev Reading.scale (V : Reading σ W S) (d : ℕ) : Reading σ W S := { V with room := fun u => V.room u / d }
/-- The unit for vectors with at most N lanes. -/
def unit (N : ℕ) : ℕ := N / 16 + 64
theorem Reading.Gives.down {x : Does σ α} {p : α → V.World → Prop} {f : α → List W} {d : ℕ} (h : V.Gives k u x p f) (j : ℕ) (hd : 0 < d)
    (hk : k ≤ j * d) : (V.scale d).Gives j u x p f := by
  intro s hs hr
  obtain ⟨a, s', u', e, h1, h2, h3⟩ := h s hs (hk.trans ((Nat.le_div_iff_mul_le hd).1 hr))
  refine ⟨a, s', u', e, h1, ⟨?_, h2.2⟩, h3⟩
  show V.room u / d ≤ V.room u' / d + j
  rw [← Nat.add_mul_div_right _ _ hd]
  exact Nat.div_le_div_right (h2.1.trans (Nat.add_le_add_left hk _))
theorem Reading.Gives.up {x : Does σ α} {p : α → V.World → Prop} {f : α → List W} {d j : ℕ} (h : (V.scale d).Gives j u x p f) (hd : 0 < d)
    (hk : (j + 1) * d ≤ k) : V.Gives k u x p f := by
  intro s hs hr
  rw [Nat.succ_mul] at hk
  obtain ⟨a, s', u', e, h1, h2, h3⟩ := h s hs ((Nat.le_div_iff_mul_le hd).2 (by omega))
  refine ⟨a, s', u', e, h1, ⟨?_, h2.2⟩, h3⟩
  have a : V.room u / d ≤ V.room u' / d + j := h2.1
  have b := Nat.mul_le_mul_right d a
  have c := Nat.div_mul_le_self (V.room u') d
  have e := Nat.lt_div_mul_add (a := V.room u) hd
  rw [Nat.add_mul] at b
  omega
/-- j units on N lanes have a price of at most K (N + 1024). -/
theorem Reading.Gives.lift {x : Does σ α} {p : α → V.World → Prop} {f : α → List W} {N j K : ℕ} (h : (V.scale (unit N)).Gives j u x p f)
    (hk : j + 1 ≤ 16 * K) : V.Gives (K * (N + 1024)) u x p f :=
  h.up (by unfold unit; omega) ((Nat.mul_le_mul_right _ hk).trans (by
    rw [Nat.mul_comm 16, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by unfold unit; omega)))
/-- The calls on vectors with at most N lanes, with their prices in units. -/
structure Units (G : Gates σ W S) (V : Reading σ W S) (N : ℕ) : Prop extends Chain G V where
  xor : ∀ u a b n, V.Has u a n → V.Has u b n → V.Gives 1 u (G.xor a b) fun w u' => V.Is u' w n (V.val a + V.val b)
  not : ∀ u a n, V.Has u a n → V.Gives 1 u (G.not a) fun w u' => V.Is u' w n (1 + V.val a)
  and : ∀ u a p n, V.Has u a n → V.Shows u p n → V.Gives 1 u (G.and a p) fun w u' => V.Is u' w n (V.val a * V.shown p)
  zeros : ∀ u n, n < lanes → V.Gives 1 u (G.zeros n) fun w u' => V.Is u' w n 0
  concat : ∀ u l, l.length < lanes → (l.map (·.2.2)).sum < lanes → (∀ x ∈ l, ∃ n, V.Has u x.1 n ∧ x.2.1 + x.2.2 ≤ n) →
    V.Gives 1 u (G.concat l) fun w u' => V.Is u' w (l.map (·.2.2)).sum (joined V.val l)
  keep : ∀ u l a n, n ≤ N → V.Formed u l a n → V.Gives (16 * l.length + 17) u (G.keep l a) fun w u' => V.Is u' w n (formAt V.val l a)
  keepTop : ∀ u l a n, n ≤ N → V.Formed u l a n → l.length = 1 → V.Tops u n →
    V.Gives 129 u (G.keepTop l a) (fun w u' => V.Is u' w n (formAt V.val l a)) ([·])
  dot : ∀ u a b z m n k, V.Has u a.wire m → V.Has u b.wire n → z.outer ∣ m → z.outer ∣ n → Bounded a b z → z.cols ≤ 256 → z.price ≤ k * unit N →
    V.Gives (k + 1) u (G.dot a b z) fun w u' => V.Is u' w (z.rows * z.cols * z.outer) (dotAt V.val a b z m n)
  «open» : ∀ u a n, n ≤ N → V.Has u a n → V.Gives 33 u (G.open a 0) fun p u' => V.Opens u' p n (V.val a)
theorem Clear.units (C : Clear G V) (N : ℕ) : Units G (V.scale (unit N)) N := by
  have d : 0 < unit N := by unfold unit; omega
  have one : 64 ≤ 1 * unit N := by unfold unit; omega
  refine ⟨⟨C.refl, C.trans, C.count⟩, fun u a b n x y => (C.xor u a b n x y).down 1 d one, fun u a n x => (C.not u a n x).down 1 d one,
    fun u a p n x y => (C.and u a p n x y).down 1 d one, fun u n x => (C.zeros u n x).down 1 d one,
    fun u l x y z => (C.concat u l x y z).down 1 d one, fun u l a n hn x => (C.keep u l a n x).down _ d ?_,
    fun u l a n hn x y z => (C.keepTop u l a n x y z).down _ d (by unfold unit; omega),
    fun u a b z m n k x y h1 h2 h3 h4 h5 => (C.dot u a b z m n x y h1 h2 h3 h4).down _ d (by rw [Nat.succ_mul]; omega),
    fun u a n hn x => (C.open u a n x).down _ d (by unfold unit; omega)⟩
  have := Nat.mul_le_mul_left (l.length + 1) (show n + 65 ≤ 16 * unit N by unfold unit; omega)
  have e : (16 * l.length + 17) * unit N = (l.length + 1) * (16 * unit N) + unit N := by ring
  have f : (l.length + 1) * (n + 65) = (l.length + 1) * (n + 1) + 64 * l.length + 64 := by ring
  have : n / 64 ≤ unit N := by unfold unit; omega
  omega
end Refine.Yedoma
