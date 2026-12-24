import NistP.GoSmall.Asm.Walk
import NistP.GoSmall.Check.Trios
import NistP.GoSmall.Check.VectorTrios
import NistP.Spec.Params
/-! # Pieces on elements -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Trace

/-- f takes elements of the classes `ins` to one of class `out`, and computes g. -/
def Maps (V : Vector) (m : ℕ) (f : List W → List W) (ins : List ℕ) (out : ℕ) (g : List (ZMod m) → ZMod m) : Prop :=
  ∀ l : List (List W × ℕ × ZMod m), l.map (·.2.1) = ins → (∀ e ∈ l, V.Holds m e.2.1 e.1 e.2.2) →
    V.Holds m out ((List.range V.planes).map ((f (l.flatMap (·.1))).getD · 0)) (g (l.map (·.2.2)))

/-- The meaning of a table of functions without calls. -/
def meaning (t : Trie Fn) : Calls := ⟨fun i => (total ((t.get i).getD default)).fn 0, fun _ _ => True⟩
theorem meaning_inlines {t : Trie Fn} (h : ∀ i g, t.get i = some g → noAsserts g = true) : Inlines (meaning t) t := fun i g e y => by
  simp only [meaning, e, Option.getD_some]; exact noAsserts_eval (h i g e) _ _ y

theorem listed_plain {l : List (ℕ × Fn)} (h : l.all (noAsserts ·.2) = true) : ∀ i g, (l.foldl (fun t x => t.set x.1 x.2) Trie.nil).get i = some g → noAsserts g = true := by
  have : ∀ (l : List (ℕ × Fn)) (t : Trie Fn), l.all (noAsserts ·.2) = true → (∀ i g, t.get i = some g → noAsserts g = true) →
      ∀ i g, (l.foldl (fun t x => t.set x.1 x.2) t).get i = some g → noAsserts g = true := fun l => by
    induction l with
    | nil => exact fun _ _ k => k
    | cons a l ih =>
      intro t h k
      rw [List.all_cons, Bool.and_eq_true] at h
      refine ih _ h.2 fun i g e => ?_
      rw [Trie.get_set] at e
      split at e
      exacts [Option.some.inj e ▸ h.1, k i g e]
  exact this l _ h fun _ _ e => by simp at e
theorem all_at {l : List Seg} {P : Seg → Prop} (n) (e : l.length = n) (h : ∀ i < n, P (l.getD i default)) : ∀ S ∈ l, P S := fun S hS => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hS
  simpa [hi] using h i (e ▸ hi)
def Kind.vector (K : Kind) : Vector := if K.limbs = 8 then trios384 else trios521
def Kind.prime (K : Kind) : ℕ := if K.limbs = 8 then params384.p else params521.p

/-- The products of the rounds of double (0 to 7) and steps (8 to 25): the classes of the inputs, and the values. -/
def classes (i : ℕ) : List ℕ := if i = 10 ∨ i = 23 then [16, 17, 17] else if i = 12 then [16, 17] else
  .replicate (((Kind.doubling ++ Kind.stepping).flatMap (·.2)).getD i []).length 17
def formula {R : Type} [CommRing R] : ℕ → List R → R
  | 0, [h, s, t] => (h - s - t) * s | 1, [t] => t ^ 2 | 2, [h, s] => (h - s) ^ 2 | 3, [h, s, t] => (h - s - t) ^ 2
  | 4, [g, e] => g * e | 5, [g, w, n] => (g - w) * n | 6, [g, w] => (g - w) ^ 2 | 7, [g, w, t] => (g - w) * t
  | 8, [b, x, h] => (b + 2 * x) * h | 9, [b, x, y] => (b - x) * y | 10, [v, e, y] => v * e - y
  | 11, [u, h] => 2 * u * h | 12, [v, z] => v * z | 13, [m, k] => m ^ 2 - 4 * k
  | 14, [m, e, q] => m * e + 2 * q | 15, [a, e] => a * e | 16, [e] => e ^ 2
  | 17, [k, u] => k * u | 18, [a, e] => a * e | 19, [k, q, y] => (k + 2 * q) * y
  | 20, [b, e, u] => b * e + 4 * u | 21, [a, e] => a * e | 22, [j, e, k] => (2 * j + e) * k
  | 23, [v, e, w] => 2 * w - v * e | 24, [z, e] => z * e | 25, [b, x] => (b - x) ^ 2
  | _, _ => 0

/-- What is known: elements with their classes and values. -/
abbrev Known (m : ℕ) := List (El × ℕ × ZMod m)
variable {env : Env} {p : Program} {V : Vector} {m : ℕ} {S : Seg} {F : Calls} {z : Where} {s s' : State}

def Has (V : Vector) (S : Seg) (z : Where) (s : State) (l : Known m) : Prop := ∀ e ∈ l, V.Holds m e.2.1 ((S.places e.1).map (z.get s)) e.2.2

/-- The piece leaves the element as it is. -/
def spared (S : Seg) : El → Bool
  | .plane b j => (S.wins.any fun v => v.b == b && v.lo ≤ j && j < v.hi) && S.wins.all fun v => !v.w || v.b != b || j < v.lo || v.hi ≤ j
  | _ => false
def look (l : Known m) (e : El) : ℕ × ZMod m := (l.lookup e).getD (0, 0)
def next (S : Seg) (out : ℕ → ℕ) (g : ℕ → List (ZMod m) → ZMod m) (l : Known m) : Known m :=
  S.pieces.map (fun x => (x.out, out x.fn, g x.fn (x.ins.map fun e => (look l e).2))) ++ l.filter (spared S ·.1)

theorem sees_lt {zero st i} (f : S.Fits z.o zero z.size) (h : S.Sees z.o st i) : i < z.size := by
  obtain ⟨f1, f2, f3, -⟩ := f
  rcases h with ⟨r, hr, -, -, h⟩ | ⟨v, hv, -, k, hk, -, h⟩
  · have := f2 r hr; omega
  · have := f3 v hv; have := Seg.plane_lt (a := S.stride) hk; omega

theorem word_spared {zero i} (ok : z.room.Ok env p s.mem) (f : S.Fits z.o zero z.size) (A : S.After env F z s s') (hi : i < z.size) (n : ¬ S.Sees z.o true i) : word s'.mem z.w i = word s.mem z.w i :=
  A.mem.word ok (fun _ => sees_lt f) hi n

/-- A word before the planes that no flat lets the piece write. -/
theorem flat_spared {zero i} (ok : z.room.Ok env p s.mem) (f : S.Fits z.o zero z.size) (A : S.After env F z s s') (hi : i < zero) (n : S.flats.all fun r => !r.2.2 || i < r.1 || r.2.1 ≤ i) :
    z.get s' (word1 i) = z.get s (word1 i) := word_spared ok f A (by have := f.1; omega) fun h => by
  rcases h with ⟨r, hr, w, a, b⟩ | ⟨v, hv, -, k, hk, a, -⟩
  · have := List.all_eq_true.1 n r hr; simp [w rfl] at this; omega
  · have := f.2.2.1 v hv; omega

theorem places_spared {zero e} (ok : z.room.Ok env p s.mem) (f : S.Fits z.o zero z.size) (A : S.After env F z s s') (h : spared S e) : (S.places e).map (z.get s') = (S.places e).map (z.get s) := by
  cases e <;> try cases h
  rename_i b j
  simp only [spared, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne] at h
  obtain ⟨⟨u, hu, ⟨rfl, u1⟩, u2⟩, h⟩ := h
  simp only [Seg.places, List.map_map]
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.1 hk
  have a := f.2.2.1 u hu; have := Seg.plane_lt (a := S.stride) hk; have := f.1
  simp only [Function.comp, Nat.add_comm 2, Where.get]
  refine word_spared ok f A (by omega) ?_
  rintro (⟨r, hr, -, -, c⟩ | ⟨v, hv, w, k', hk', c, d⟩)
  · have := f.2.1 r hr; omega
  · have b := f.2.2.1 v hv
    have far : z.o u.b + j < z.o v.b + v.lo ∨ z.o v.b + v.hi ≤ z.o u.b + j := by
      by_cases e : v.b = u.b
      · have := h v hv; simp only [w rfl, e] at this ⊢; simp at this; omega
      · have := f.2.2.2 v hv (w rfl) u hu e; omega
    rcases Nat.lt_trichotomy k k' with l | rfl | l
    · have := Seg.plane_lt (a := S.stride) l; omega
    · omega
    · have := Seg.plane_lt (a := S.stride) l; omega

theorem Has.next {zero} {l : Known m} {out g} {cls : ℕ → List ℕ} (h : Has V S z s l) (ok : z.room.Ok env p s.mem) (f : S.Fits z.o zero z.size) (A : S.After env F z s s') (pl : S.limbs = V.planes)
    (M : ∀ x ∈ S.pieces, Maps V m (F.fn x.fn) (cls x.fn) (out x.fn) (g x.fn))
    (known : ∀ x ∈ S.pieces, x.ins.map (fun e => (l.lookup e).map (·.1)) = (cls x.fn).map some) : Has V S z s' (next S out g l) := fun e he => by
  rcases List.mem_append.1 he with he | he
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    have k := known x hx
    have := M x hx (x.ins.map fun e => ((S.places e).map (z.get s), look l e)) (by
      refine List.map_injective_iff.2 (Option.some_injective _) (.trans ?_ k)
      simp only [List.map_map]
      refine List.map_congr_left fun a ha => ?_
      have : (l.lookup a).map (·.1) ∈ (cls x.fn).map some := k ▸ List.mem_map_of_mem ha
      simp only [Function.comp, look]; revert this; cases l.lookup a <;> simp) fun y hy => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      have : (l.lookup a).map (·.1) ∈ (cls x.fn).map some := k ▸ List.mem_map_of_mem ha
      cases q : l.lookup a with
      | none => simp [q] at this
      | some r =>
        obtain ⟨l1, l2, rfl, -⟩ := List.lookup_eq_some_iff.1 q
        simpa [look, q] using h (a, r) (by simp)
    rw [A.pieces x hx, pl]
    simpa only [List.flatMap_map, List.map_map, Function.comp_def] using this
  · rw [places_spared ok f A (List.mem_filter.1 he).2]; exact h e (List.mem_filter.1 he).1

end NistP.GoSmall.Asm.Arm
