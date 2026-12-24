import NistP.Read.Out
/-! # Loops in pieces -/
namespace NistP.Read
variable {α β ε : Type}

def Range.steps (f : Nat → β → Except ε (ForInStep β)) : Nat → Nat → β → Except ε (ForInStep β)
  | 0, _, b => .ok (.yield b)
  | k + 1, i, b => match f i b with
    | .ok (.yield b) => steps f k (i + 1) b
    | r => r
theorem range_go {f : Nat → β → Except ε (ForInStep β)} : ∀ {k n i j b c r}, Range.steps f k i b = .ok (.yield c) → Nat.beq (i + k) j = true → Range.loop f n j c = r → Range.loop f (n + k) i b = r
  | 0, _, _, _, _, _, _, h, e, t => by cases h; cases Nat.eq_of_beq_eq_true e; exact t
  | k + 1, n, i, j, b, c, r, h, e, t => by
    rw [← Nat.add_assoc, Range.loop]; rw [Range.steps] at h
    split at h
    · next b' q => rw [q]; exact range_go h (by rw [← e]; congr 1; omega) t
    · next q => exact (q _ h).elim
theorem range_done {f : Nat → β → Except ε (ForInStep β)} : ∀ {k n i b c}, Range.steps f k i b = .ok (.done c) → Range.loop f (n + k) i b = .ok c
  | 0, _, _, _, _, h => by cases h
  | k + 1, n, i, b, c, h => by
    rw [← Nat.add_assoc, Range.loop]; rw [Range.steps] at h
    split at h
    · next b' q => rw [q]; exact range_done h
    · rw [h]; rfl

def listSteps (f : α → β → Except ε (ForInStep β)) : Nat → List α → β → Option (List α × β)
  | k + 1, a :: l, b => match f a b with
    | .ok (.yield b) => listSteps f k l b
    | _ => none
  | _, l, b => some (l, b)
theorem list_go {f : α → β → Except ε (ForInStep β)} : ∀ {k l l' b c r}, listSteps f k l b = some (l', c) → each f l' c = r → each f l b = r
  | 0, _, _, _, _, _, h, t | _ + 1, [], _, _, _, _, h, t => by cases h; exact t
  | k + 1, a :: l, _, b, _, _, h, t => by
    rw [listSteps] at h; rw [each]
    split at h
    · next q => rw [q]; exact list_go h t
    · cases h

def mapOnto (f : α → β) : Nat → List α → List β → List α × List β
  | k + 1, a :: l, t => let r := mapOnto f k l t; (r.1, f a :: r.2)
  | _, l, t => (l, t)
theorem map_go {f : α → β} : ∀ {k l l' t r}, mapOnto f k l t = (l', r) → l'.map f = t → l.map f = r
  | 0, _, _, _, _, h, e | _ + 1, [], _, _, _, h, e => by cases h; exact e
  | k + 1, a :: l, _, t, _, h, e => by cases h; exact congrArg (f a :: ·) (map_go rfl e)
theorem map_one {f : α → β} {a l x r} (h : f a = x) (e : l.map f = r) : (a :: l).map f = x :: r := by rw [List.map_cons, h, e]

def foldSteps (f : β → α → β) : Nat → List α → β → List α × β
  | k + 1, a :: l, b => foldSteps f k l (f b a)
  | _, l, b => (l, b)
theorem fold_go {f : β → α → β} : ∀ {k l l' b c r}, foldSteps f k l b = (l', c) → l'.foldl f c = r → l.foldl f b = r
  | 0, _, _, _, _, _, h, e | _ + 1, [], _, _, _, _, h, e => by cases h; exact e
  | k + 1, a :: l, _, b, _, _, h, e => fold_go (k := k) (l := l) (b := f b a) h e

section
open NistP.Edge.C
def turns (f : Nat → β → P (ForInStep β)) (x : Input) : Nat → Nat → β → S → Except String (ForInStep β × S)
  | 0, _, b, s => .ok (.yield b, s)
  | k + 1, i, b, s => match f i b x s with
    | .ok (.yield b, s) => turns f x k (i + 1) b s
    | r => r
theorem turns_go {z : P β} {f : Nat → β → P (ForInStep β)} {x} : ∀ {k n i j b c s t r}, turns f x k i b s = .ok (.yield c, t) → Nat.beq (i + k) j = true →
    Range.capped z f n j c x t = r → Range.capped z f (n + k) i b x s = r
  | 0, _, _, _, _, _, _, _, _, h, e, t => by cases h; cases Nat.eq_of_beq_eq_true e; exact t
  | k + 1, n, i, j, b, c, s, t, r, h, e, q => by
    rw [← Nat.add_assoc, Range.capped]; rw [turns] at h
    show (f i b x s >>= _) = _
    split at h
    · next b' s' p => rw [p]; exact turns_go h (by rw [← e]; congr 1; omega) q
    · next p => exact (p _ _ h).elim
theorem turns_done {z : P β} {f : Nat → β → P (ForInStep β)} {x} : ∀ {k n i b c s t}, turns f x k i b s = .ok (.done c, t) → Range.capped z f (n + k) i b x s = .ok (c, t)
  | 0, _, _, _, _, _, _, h => by cases h
  | k + 1, n, i, b, c, s, t, h => by
    rw [← Nat.add_assoc, Range.capped]; rw [turns] at h
    show (f i b x s >>= _) = _
    split at h
    · next b' s' p => rw [p]; exact turns_done h
    · rw [h]; rfl
end

/-! A kernel compares a literal with `String.out v` quickly but takes it apart slowly. -/

theorem code_ofNat : ∀ n, n < 256 → min 255 (_root_.Char.ofNat n).toNat = n := by decide +kernel
theorem digits_lt : ∀ k n l, (∀ c ∈ l, c.toNat < 256) → ∀ c ∈ String.digits k n l, c.toNat < 256
  | 0, _, _, h => h
  | k + 1, n, l, h => digits_lt k _ _ (List.forall_mem_cons.2 ⟨Nat.mod_lt _ (by decide), h⟩)
theorem codes_out {s} {v : String} (h : s = v.out) : codes s = v.toList.map (·.toNat) := by
  rw [h, codes, String.out, _root_.String.toList_ofList, List.map_map]
  exact List.map_congr_left fun c m => code_ofNat _ (digits_lt _ _ [] nofun c m)
def again (v : String) : String := .ofList ((v.toList.map (·.toNat)).map Char.mk)
theorem string_of {s} {v w : String} (h : s = v.out) (e : again v = w) : String.of s = w := by rw [String.of, codes_out h]; exact e
def Text.more (t : Text) (v : String) : Text := (v.toList.map (·.toNat)).foldl Text.push t
theorem text_go {s l} {v : String} {t u r : Text} (h : s = v.out) (e : t.more v = u) (q : l.foldl (fun t s => (codes s).foldl Text.push t) u = r) :
    (s :: l).foldl (fun t s => (codes s).foldl Text.push t) t = r := by rw [List.foldl_cons, codes_out h]; subst e; exact q

theorem program_eq {sw text w t hs r P} (a : String.of sw = w) (b : Text.of text = t)
    (c : (_root_.NistP.Edge.C.system.map fun h => (String.of h.1, Text.of [h.2])) = hs)
    (d : NistP.Edge.C.reading (NistP.Edge.C.switches w) ((.empty, t) :: hs) = .ok ⟨r⟩) (e : r.out = P) : program sw text = some P := by
  rw [program, a, b, c, d, ← e]; rfl
theorem program_none {sw text w t hs m} (a : String.of sw = w) (b : Text.of text = t)
    (c : (_root_.NistP.Edge.C.system.map fun h => (String.of h.1, Text.of [h.2])) = hs)
    (d : NistP.Edge.C.reading (NistP.Edge.C.switches w) ((.empty, t) :: hs) = .error m) : program sw text = none := by
  rw [program, a, b, c, d]; rfl
theorem out_eq {fs ds gs es} (a : List.map (fun f : String × NistP.Edge.Func => (f.1.out, (⟨f.2.params, f.2.vars, f.2.body.out⟩ : _root_.NistP.Edge.Func))) fs = gs)
    (b : List.map (fun d : Nat × List NistP.Edge.Init => (d.1, d.2.map NistP.Edge.Init.out)) ds = es) : NistP.Edge.Program.out ⟨fs, ds⟩ = ⟨gs, es⟩ := by
  rw [← a, ← b]; rfl

end NistP.Read
