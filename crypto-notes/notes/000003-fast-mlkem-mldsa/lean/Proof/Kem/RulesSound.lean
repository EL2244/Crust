import Proof.Kem.Rules
import Proof.Top.Xof
import Proof.Sample.Link
import Proof.Math.KemPack
/-! # The rules for ML-KEM are sound -/
namespace PQ.Kem
open Top Isa.Sym Spec Spec.Kem Math.Dsa
open Spec.Keccak (little lanes permute squeeze)
variable [Perm]

def stream (τ : List Bytes) (k : Nat) : Nat → Byte := squeeze 168 (lanes (τ.getD k []))
def found (s : Nat → Byte) (n : Nat) : List Nat := (Sample.kemSample false).accepted (take s (168 * n))
def firsts (s : Nat → Byte) (n : Nat) : List Nat := (found s n).take 256

open Classical in
noncomputable def entryOf (s : Nat → Byte) : Poly := if h : ∃ a, SampleLoop s 0 [] a then h.choose else []

omit [Perm] in
theorem entryOf_eq {s a} (h : SampleLoop s 0 [] a) : entryOf s = a := by
  have e : ∃ a, SampleLoop s 0 [] a := ⟨a, h⟩
  rw [entryOf, dif_pos e]; exact Math.Kem.SampleLoop.unique e.choose_spec h

noncomputable def PT.eval (τ : List Bytes) : PT → Poly
  | .zero => List.replicate 256 0
  | .cbd η x => samplePolyCBD η (x.bytes τ)
  | .expand d x => expanded d (x.bytes τ)
  | .decode12 x => byteDecode12 (x.bytes τ)
  | .entry k => entryOf (stream τ k)
  | .ntt t => Spec.Kem.ntt (t.eval τ)
  | .inv t => nttInv (t.eval τ)
  | .add a b => Spec.Kem.add (a.eval τ) (b.eval τ)
  | .sub a b => Spec.Kem.sub (a.eval τ) (b.eval τ)
  | .mul a b => multiplyNTTs (a.eval τ) (b.eval τ)

def Begins (b : Bytes) (l : List Nat) : Prop := b.length = 512 ∧ (entries b).take l.length = l

def KX.Sat (T : Target) : KX → List Bytes → Bytes → Prop
  | .holds s t n, τ, b => b.length = n ∧ (T.form s).Holds b (t.eval τ)
  | .pack12 t, τ, b => b = byteEncode12 (t.eval τ)
  | .squeeze d t, τ, b => b = squeezed d (t.eval τ)
  | .select k o c c', τ, b => b = if c.bytes τ = c'.bytes τ then k.bytes τ else o.bytes τ
  | .small x, τ, _ => ∀ v ∈ byteDecode 12 (x.bytes τ), v < q
  | .begun k n, τ, b => Begins b (firsts (stream τ k) (n.val τ))
  | .count k n, τ, b => b = word (firsts (stream τ k) (n.val τ)).length
  | .ends k, τ, _ => ∃ n, 256 ≤ (found (stream τ k) n).length

variable {τ ρ : List Bytes} {T : Target}

omit [Perm] in
theorem PT.le {k k'} (h : k ≤ k') : ∀ {t : PT}, t.under k = true → t.under k' = true
  | .zero, _ => rfl
  | .cbd .., b | .expand .., b | .decode12 _, b => Str.below_le h b
  | .entry _, b => by simp only [under, Nat.blt_eq] at b ⊢; omega
  | .ntt t, b | .inv t, b => le (t := t) h b
  | .add .., b | .sub .., b | .mul .., b => by simp only [under, Bool.and_eq_true] at b ⊢; exact ⟨le h b.1, le h b.2⟩

theorem stream_mono {k} (h : k < τ.length) (ρ) : stream (τ ++ ρ) k = stream τ k := by rw [stream, getD_old h]; rfl

theorem PT.mono (ρ) : ∀ {t : PT}, t.under τ.length = true → t.eval (τ ++ ρ) = t.eval τ
  | .zero, _ => rfl
  | .cbd .., b | .expand .., b | .decode12 _, b => by simp only [eval, Str.bytes_mono b]
  | .entry _, b => by simp only [eval, stream_mono (Nat.blt_eq ▸ b :)]
  | .ntt t, b | .inv t, b => by simp only [eval, mono (t := t) ρ b]
  | .add .., b | .sub .., b | .mul .., b => by
    simp only [under, Bool.and_eq_true] at b; simp only [eval, mono ρ b.1, mono ρ b.2]

def sem (T : Target) : Sem KX where
  below := KX.below
  Sat := KX.Sat T
  le {n _ _} h b := by
    cases n <;> simp only [KX.below, Bool.and_eq_true, Nat.blt_eq] at b ⊢
    any_goals exact PT.le h b
    · exact ⟨⟨⟨Str.below_le h b.1.1.1, Str.below_le h b.1.1.2⟩, Str.below_le h b.1.2⟩, Str.below_le h b.2⟩
    · exact Str.below_le h b
    · exact ⟨by omega, Num.le h b.2⟩
    · exact ⟨by omega, Num.le h b.2⟩
    · omega
  mono {n _} ρ _ b := by
    cases n <;> simp only [KX.below, Bool.and_eq_true, Nat.blt_eq] at b <;> simp only [KX.Sat]
    any_goals rw [PT.mono ρ b]
    · rw [Str.bytes_mono b.1.1.1, Str.bytes_mono b.1.1.2, Str.bytes_mono b.1.2, Str.bytes_mono b.2]
    · rw [Str.bytes_mono b]
    · rw [stream_mono b.1, Num.mono ρ b.2]
    · rw [stream_mono b.1, Num.mono ρ b.2]
    · rw [stream_mono b]

abbrev Ok (T : Target) := Inv (sem T).sponge

variable {S : State}

theorem Ok.x (h : Ok T τ S) {a x} (e : S.ext a = some (.inr x)) : a < τ.length ∧ x.below τ.length = true ∧ x.Sat T τ (τ.getD a []) := h.ext e

theorem entry_ok {x : KX} {b} (bl : x.below τ.length = true) (s : x.Sat T τ b) : Entry.Ok (sem T).sponge τ b ⟨.ext (.inr x), none⟩ :=
  ⟨bl, s, nofun⟩

/-- The term stands for the polynomial. -/
def Is (τ : List Bytes) (t : PT) (f : Poly) : Prop := t.under τ.length = true ∧ t.eval τ = f

theorem Is.mono {t f} (h : Is τ t f) (ρ) : Is (τ ++ ρ) t f := ⟨PT.le (by simp) h.1, (PT.mono ρ h.1).trans h.2⟩

theorem Is.dot {k} {f g : Nat → PT} {x y : Nat → Poly} (hf : ∀ i < k, Is τ (f i) (x i)) (hg : ∀ i < k, Is τ (g i) (y i)) :
    Is τ (.dot k f g) (dot k x y) := by
  unfold PT.dot Spec.Kem.dot
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (fun i hi => hf i (by omega)) fun i hi => hg i (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨by simp [PT.under, a, (hf k (by omega)).1, (hg k (by omega)).1], by simp only [PT.eval, b, (hf k (by omega)).2, (hg k (by omega)).2]⟩

omit [Perm] in
theorem args_at : ∀ {a : List Arg} {i : List Bytes} {j : Nat} {x : Arg}, Args τ a i → a[j]? = some x → x.Is τ i[j]!
  | _ :: _, _ :: _, 0, _, h, e => by cases e; exact h.1
  | _ :: _, _ :: _, j + 1, _, h, e => args_at (j := j) h.2 e

omit [Perm] in
theorem solidAt_ok {a i j l} (k : Args τ a i) (e : solidAt a j = some l) : l.below τ.length = true ∧ l.bytes τ = i[j]! := by
  unfold solidAt at e
  split at e
  · split at e <;> cases e
    have : Mt τ l i[j]! := args_at (x := .part l) k ‹_›
    exact ⟨this.below, (this.eq ‹_›).symm⟩
  · cases e

theorem PE.term_ok {g a i} (k : Args τ a i) (hg : ∀ j, (g j).under τ.length = true) :
    ∀ {e : PE} {t}, e.term g a = some t → Is τ t (e.eval (fun j => (g j).eval τ) i)
  | .held j, _, e => by cases e; exact ⟨hg j, rfl⟩
  | .cbd .., _, e | .expand .., _, e | .decode12 _, _, e => by
    obtain ⟨l, e0, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨(solidAt_ok k e0).1, by simp only [PT.eval, eval, (solidAt_ok k e0).2]⟩
  | .ntt x, _, e | .inv x, _, e => by
    obtain ⟨l, e0, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨(term_ok k hg e0).1, by simp only [PT.eval, eval, (term_ok k hg e0).2]⟩
  | .add x y, _, e | .sub x y, _, e => by
    obtain ⟨s, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨l, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨by simp [PT.under, (term_ok k hg e1).1, (term_ok k hg e2).1], by simp only [PT.eval, eval, (term_ok k hg e1).2, (term_ok k hg e2).2]⟩
  | .dot .., _, e => by cases e; exact Is.dot (fun _ _ => ⟨hg _, rfl⟩) fun _ _ => ⟨hg _, rfl⟩

omit [Perm] in
theorem within_ok {s s' : Shape} (e : s.within s' = true) {b f} (h : (T.form s).Holds b f) : (T.form s').Holds b f := by
  unfold Shape.within at e
  split at e
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    exact ⟨h.1, fun j hj => let ⟨x, y, z⟩ := h.2 j hj; ⟨Int.le_trans e.1 x, Int.le_trans y e.2, z⟩⟩
  · exact of_decide_eq_true e ▸ h

omit [Perm] in
theorem Mt.atom {a n b} (m : Mt τ [.seg ⟨a, 0, n⟩] b) (l : a < τ.length) (e : (τ.getD a []).length = n) : b = τ.getD a [] := by
  rw [m.eq rfl, ← (Mt.seg l e).eq rfl]

theorem heldIn_ok (h : Ok T τ S) {s l t b} (e : heldIn S s l = some t) (m : Mt τ l b) :
    t.under τ.length = true ∧ (T.form s).Holds b (t.eval τ) := by
  unfold heldIn at e
  split at e
  · split at e
    · split at e <;> cases e
      have c : _ ∧ _ := ‹_›
      obtain ⟨l, bl, s⟩ := h.x ‹_›
      rw [Mt.atom m l (c.1 ▸ s.1)]
      exact ⟨bl, within_ok c.2 s.2⟩
    · cases e
  · cases e

omit [Perm] in
theorem Args.tail : ∀ {a : List Arg} {i : List Bytes}, Args τ a i → Args τ a.tail i.tail
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => h.2

theorem given_ok (h : Ok T τ S) : ∀ {ins a g i}, given S ins a = some g → Args τ a i →
    (∀ j, (g.getD j .zero).under τ.length = true) ∧ T.Given ins (fun j => (g.getD j .zero).eval τ) i
  | [], _, _, _, e, _ => by cases e; exact ⟨fun _ => rfl, nofun⟩
  | .form s :: r, .part l :: a, _, x :: i, e, k => by
    obtain ⟨t, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨g, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨p, q⟩ := given_ok h e2 k.2
    obtain ⟨u, v⟩ := heldIn_ok h e1 k.1
    exact ⟨fun | 0 => u | j + 1 => p j, fun | 0, _, e => by cases e; exact v | j + 1, s, e => q j s e⟩
  | .bits _ :: r, a, _, i, e, k | .skip _ :: r, a, _, i, e, k => by
    obtain ⟨g, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨p, q⟩ := given_ok h e2 (Args.tail k)
    exact ⟨fun | 0 => rfl | j + 1 => p j, fun | 0, _, e => nomatch e | j + 1, s, e => by simpa using q j s e⟩

theorem made_ok (h : Ok T τ S) {x : KX} {b n} (bl : x.below τ.length = true) (s : x.Sat T τ b) (one : ∀ y, x.Sat T τ y → y = b)
    (l : b.length = n) : ∃ ρ, Ok T (τ ++ ρ) (made S x n).1 ∧ Mts (τ ++ ρ) (made S x n).2 [b] :=
  let ⟨ρ, a, m⟩ := h.internMt (entry_ok bl s) one l; ⟨ρ, a, m, trivial⟩

omit [Perm] in
theorem one_out {o : List Bytes} {n} (h : o.map (·.length) = [n]) : ∃ b, o = [b] ∧ b.length = n := by simpa using h

omit [Perm] in
theorem two_outs {o : List Bytes} {n m} (h : o.map (·.length) = [n, m]) : ∃ b w, o = [b, w] ∧ b.length = n ∧ w.length = m := by
  obtain ⟨b, r, rfl, l, h⟩ := List.map_eq_cons_iff.1 h
  obtain ⟨w, rfl, k⟩ := one_out h
  exact ⟨b, w, rfl, l, k⟩

theorem jobRule_ok (h : Ok T τ S) {sizes J a S' outs i o s} (e : jobRule sizes J a S = some (S', outs)) (k : Args τ a i)
    (p : (J.meaning T s).post i o) (len : o.map (·.length) = sizes) : ∃ ρ, Ok T (τ ++ ρ) S' ∧ Mts (τ ++ ρ) outs o := by
  obtain ⟨g, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨u, v⟩ := given_ok h e1 k
  have p := p _ v
  split at e
  · obtain ⟨t, e2, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨b, rfl, l⟩ := one_out len
    obtain ⟨x, y⟩ := PE.term_ok k u e2
    rw [‹J.out = _›] at p
    exact ⟨[b], h.push (entry_ok x ⟨l, y ▸ p⟩), h.n ▸ Mt.new l, trivial⟩
  · obtain ⟨t, e2, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨b, rfl, l⟩ := one_out len
    obtain ⟨x, y⟩ := PE.term_ok k u e2
    rw [‹J.out = _›] at p
    have p : b = byteEncode12 (t.eval τ) := y ▸ p
    have := made_ok h (x := .pack12 t) x p (fun _ e => e.trans p.symm) l
    rwa [e] at this
  · obtain ⟨t, e2, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨b, rfl, l⟩ := one_out len
    obtain ⟨x, y⟩ := PE.term_ok k u e2
    rw [‹J.out = _›] at p
    have p : b = squeezed _ (t.eval τ) := Eq.trans p (congrArg _ y.symm)
    have := made_ok h (x := .squeeze _ t) x p (fun _ e => e.trans p.symm) l
    rwa [e] at this
  · obtain ⟨x, e2, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨b, w, rfl, l, l8⟩ : ∃ b w, o = [b, w] ∧ b.length = _ ∧ w.length = 8 := two_outs len
    obtain ⟨bx, ex⟩ := solidAt_ok k e2
    rw [‹J.out = _›] at p
    have h1 := h.push (entry_ok (x := .holds (.plain 0 4095) (.decode12 x) _) bx ⟨l, by rw [PT.eval, ex]; exact p.1⟩)
    have bx' : x.below (τ ++ [b]).length = true := Str.below_le (by simp) bx
    refine ⟨[b] ++ [w], List.append_assoc .. ▸ h1.push ⟨rfl, trivial, fun z hz => ?_⟩, List.append_assoc .. ▸ ⟨h.n ▸ (Mt.new l).mono _, ?_, trivial⟩⟩
    · cases hz
      exact ⟨l8, bx', p.2.trans (by show _ ↔ ∀ v ∈ byteDecode 12 (x.bytes _), _; rw [Str.bytes_mono bx, ex]), nofun⟩
    · simpa [h.n] using Mt.new (τ := τ ++ [b]) l8
  · cases e

theorem jobsRule_ok (s : Nat) (Js : List Job) : Sound (sem T).sponge (jobsRule (jobs T 0 Js).sig.outSizes Js) (jobs T s Js) := by
  intro a S S' outs τ i e h k
  obtain ⟨J, hJ, e⟩ := List.exists_of_findSome?_eq_some e
  exact ⟨trivial, fun o p len => jobRule_ok h e k (p J hJ) len⟩

theorem selectRule_ok (n s : Nat) : Sound (sem T).sponge selectRule (select T n s) := by
  intro a S S' outs τ i e h k
  simp only [selectRule, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨x, e0, y, e1, c, e2, c', e3, e⟩ := e
  refine ⟨trivial, fun o p len => ?_⟩
  obtain ⟨b, rfl, l⟩ := one_out (n := 32) (by rw [len]; unfold select; cases T.a64 <;> rfl)
  have p : (KX.select x y c c').Sat T τ b := by
    simp only [KX.Sat, (solidAt_ok k e0).2, (solidAt_ok k e1).2, (solidAt_ok k e2).2, (solidAt_ok k e3).2]; exact p
  have := made_ok h (by simp [KX.below, (solidAt_ok k e0).1, (solidAt_ok k e1).1, (solidAt_ok k e2).1, (solidAt_ok k e3).1]) p
    (fun _ e => e.trans p.symm) l
  rwa [e] at this

/-! ## Sampling -/

theorem stateOf_ok (h : Ok T τ S) {a k n} (e : stateOf S a = some (k, n)) : a < τ.length ∧ k < τ.length ∧ n.below τ.length = true ∧
    τ.getD a [] = stateBytes (Nat.repeat permute (n.val τ) (lanes (τ.getD k []))) := by
  unfold stateOf at e
  split at e <;> cases e
  · obtain ⟨l, b, s⟩ := h.ext ‹_›
    have b : (Nat.blt k τ.length && n.below τ.length) = true := b
    simp only [Bool.and_eq_true, Nat.blt_eq] at b
    exact ⟨l, b.1, b.2, s⟩
  · obtain ⟨l, _, s⟩ := h.ext ‹_›
    have s : τ.getD a [] = stateBytes _ := s
    exact ⟨l, l, rfl, by show _ = stateBytes (lanes _); rw [stateBytes_lanes (by rw [s]; simp)]⟩

omit [Perm] in
theorem take_blocks (s : Nat → Byte) (n m : Nat) : take s (n + m) = take s n ++ take (fun i => s (n + i)) m := by
  simp [take, List.range_add, Function.comp_def]

theorem blocksFrom_ok (h : Ok T τ S) {k} : ∀ {x : Str} {n : Num} {b}, blocksFrom S k n x = true → Mt τ x b →
    b = take (fun i => stream τ k (168 * n.val τ + i)) x.len
  | [], _, b, _, m => List.length_eq_zero_iff.1 m.length
  | p :: r, n, b, e, m => by
    unfold blocksFrom at e
    split at e
    · cases ‹_ = []›
    · rename_i a r' c
      cases c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      obtain ⟨l, _, _, s⟩ := stateOf_ok h e.1
      have m1 : Mt τ [.seg ⟨a, 0, 168⟩] (b.take 168) := by
        obtain ⟨f, _⟩ := Fit.split m.fit
        exact ⟨by simp [Str.below, l], by simpa [Piece.len] using f⟩
      have m2 : Mt τ r (b.drop 168) := ⟨by simpa [Str.below, l] using m.below, by have := (Fit.split m.fit).2; rwa [Piece.length_opt] at this⟩
      have g : Mt τ [.seg ⟨a, 0, 168⟩] _ := (Mt.seg l (n := 200) (by rw [s]; simp)).take 168
      rw [← List.take_append_drop 168 b, m1.eq rfl, ← g.eq rfl, s, take_state (by decide), blocksFrom_ok h e.2 m2, Str.len, Piece.len, take_blocks]
      congr 1
      · refine List.map_congr_left fun i hi => ?_
        have := List.mem_range.1 hi
        simp only [stream, squeeze]; congr 2 <;> omega
      · congr 1; funext i; simp only [Num.val]; congr 1; omega
    · cases e

omit [Perm] in
theorem found_add (s : Nat → Byte) (n m : Nat) :
    found s (n + m) = found s n ++ (Sample.kemSample false).accepted (take (fun i => s (168 * n + i)) (168 * m)) := by
  rw [found, Nat.mul_add, take_blocks, Sample.Shape.accepted_append (n := 112 * n) (by decide) (by decide) _ _ (by simp [take, Sample.kemSample]; omega)]; rfl

omit [Perm] in
theorem firsts_add (s : Nat → Byte) (n m : Nat) :
    firsts s (n + m) = (firsts s n ++ (Sample.kemSample false).accepted (take (fun i => s (168 * n + i)) (168 * m))).take 256 := by
  rw [firsts, found_add, firsts, List.take_append, List.take_append, List.take_take, List.length_take, Nat.min_self]
  congr 2; omega

omit [Perm] in
theorem firsts_le (s n) : (firsts s n).length ≤ 256 := by simp [firsts]; omega

omit [Perm] in
theorem word_little {w : Bytes} (h : w.length = 8) : word (little w) = w :=
  eq_of_little (by simp [word, h]) (little_of_word (by simpa [h] using little_lt w))

theorem sampled_ok (h : Ok T τ S) {k} {n : Num} (lk : k < τ.length) (bn : n.below τ.length = true) {o : List Bytes}
    (len : o.map (·.length) = [512, 8])
    (p : little o[1]! = (firsts (stream τ k) (n.val τ)).length ∧
      (entries o[0]!).take (firsts (stream τ k) (n.val τ)).length = firsts (stream τ k) (n.val τ)) :
    ∃ ρ, Ok T (τ ++ ρ) (sampled S k n).1 ∧ Mts (τ ++ ρ) (sampled S k n).2 o := by
  obtain ⟨b, w, rfl, len'⟩ := two_outs len
  replace len := len'
  have bl : (KX.begun k n).below τ.length = true := by simp [KX.below, lk, bn]
  have h1 := h.push (entry_ok bl (b := b) ⟨len.1, p.2⟩)
  have s : (KX.count k n).Sat T (τ ++ [b]) w := ((sem T).mono (n := .count k n) _ _ bl).2 (by
    show w = _; rw [← show little w = _ from p.1, word_little len.2])
  obtain ⟨ρ, h2, m⟩ := h1.internMt (entry_ok (x := .count k n) ((sem T).le (n := .count k n) (k := τ.length) (by simp) bl) s)
    (fun _ e => Eq.trans e (Eq.symm s)) len.2
  exact ⟨[b] ++ ρ, List.append_assoc .. ▸ h2, List.append_assoc .. ▸ ⟨h.n ▸ (Mt.new len.1).mono _, m, trivial⟩⟩

theorem fewer_ok (h : Ok T τ S) {c k n v} (e : S.ext c = some (.inr (.count k n))) (kn : (fewer c).value S.known = some v) :
    (firsts (stream τ k) (n.val τ)).length < 256 ↔ v = true := by
  obtain ⟨l, _, s⟩ := h.x e
  have s : τ.getD c [] = word _ := s
  have := h.known.value kn
  rwa [fewer, Cond.Holds, nat_const, Str.nat, atom, ← (Mt.seg l (n := 8) (by rw [s]; simp [word])).eq rfl, s,
    little_of_word (by have := firsts_le (stream τ k) (n.val τ); omega)] at this

theorem sampleRule_ok (a64 : Bool) (b : Nat) : Sound (sem T).sponge (sampleRule b) (sample a64 b) := by
  intro a S S' outs τ i e h k
  unfold sampleRule at e
  split at e
  case h_2 => cases e
  obtain ⟨⟨kk, n⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, lk, bn, _⟩ := stateOf_ok h e1
  match i, k with
  | [i0, i1, i2, i3], k =>
    dsimp only at e
    split at e
    case isFalse => cases e
    rename_i c
    have x1 := blocksFrom_ok h c.1 k.2.1
    rw [c.2] at x1
    have m0 := k.1
    have m3 := k.2.2.2.1
    split at e
    · split at e <;> cases e
      subst n
      have z : little i3 = 0 := by rw [Mt.eq m3 rfl]; exact nat_const 0 8
      refine ⟨show little i3 < 256 by omega, fun o p len => sampled_ok h lk rfl len ?_⟩
      have := firsts_add (stream τ kk) 0 b
      simp only [sample, List.getElem!_cons_succ, List.getElem!_cons_zero, z, x1, List.take_zero] at p
      rw [Nat.zero_add] at this
      simp only [Num.val, Option.map_none, Option.getD_none, Nat.add_zero] at p ⊢
      rw [this, show firsts (stream τ kk) 0 = [] by simp [firsts, found, take, Sample.Shape.accepted, Sample.Shape.verdicts]]; exact p
    · split at e <;> cases e
      have c : _ ∧ _ ∧ Cond.value _ _ = _ := ‹_›
      obtain ⟨lu, _, su⟩ := Ok.x h c.1
      obtain ⟨lv, _, sv⟩ := Ok.x h c.2.1
      have sv : τ.getD _ [] = word _ := sv
      have le := firsts_le (stream τ kk) (n.val τ)
      have z : little i3 = (firsts (stream τ kk) (n.val τ)).length := by
        rw [Mt.atom m3 lv (by rw [sv]; simp [word]), sv, little_of_word (by omega)]
      refine ⟨show little i3 < 256 from z ▸ (fewer_ok h c.2.1 c.2.2).2 rfl, fun o p len => sampled_ok h lk (n := ⟨n.ghost, n.c + b⟩) bn len ?_⟩
      simp only [sample, List.getElem!_cons_succ, List.getElem!_cons_zero, z, x1, Mt.atom m0 lu su.1, su.2] at p
      rw [show Num.val τ ⟨n.ghost, n.c + b⟩ = n.val τ + b by simp only [Num.val]; omega, firsts_add]; exact p
    · cases e

theorem callRule_ok (s : Nat) : ∀ c : Call, Sound (sem T).sponge (callRule T c) (c.meaning T s)
  | .common c => commonRule_ok s c
  | .jobs Js => jobsRule_ok s Js
  | .riding Js r r' => fun e => by
    simp only [callRule, Option.ite_none_left_eq_some, Bool.not_eq_true] at e
    exact ridingRule_ok (jobsRule_ok s Js) e.1 r r' e.2
  | .select n => selectRule_ok n s
  | .sample b => sampleRule_ok _ b

omit [Perm] in
theorem found_eq (s : Nat → Byte) (n : Nat) : (found s n).map (Fin.ofNat q) = Math.Kem.accepted s (2 * (56 * n)) := by
  rw [← Sample.kem_accepted false, found, show 3 * (56 * n) = 168 * n by omega]

omit [Perm] in
theorem signed_small {b : Bytes} {j : Nat} (h : digit 16 (little b) j < 3329) : signed 16 b j = digit 16 (little b) j := by
  rw [digit] at h ⊢
  rw [signed, BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]

omit [Perm] in
theorem holds_entry {s n b} (h : Begins b (firsts s n)) (f : ¬(firsts s n).length < 256) : (T.form (.plain 0 3328)).Holds b (entryOf s) := by
  have l : (firsts s n).length = 256 := by have := firsts_le s n; omega
  have e : entryOf s = (firsts s n).map (Fin.ofNat q) := by
    rw [firsts, List.map_take, found_eq]
    exact entryOf_eq (Math.Kem.sample_of (by rw [← found_eq]; simp [firsts] at l ⊢; omega))
  have he : entries b = firsts s n := by rw [← h.2, l, List.take_of_length_le (by simp [entries, digits])]
  refine ⟨by simp [e, l], fun j hj => ?_⟩
  have hj : j < 256 := hj
  have d : digit 16 (little b) j = (firsts s n)[j] := by simp [← he, entries, digits]
  have lt : (firsts s n)[j] < 3329 := Sample.kem_accepted_lt false _ _ (List.mem_of_mem_take (List.getElem_mem _))
  have : signed 16 b j = (firsts s n)[j] := by rw [signed_small (d ▸ lt), d]
  show 0 ≤ signed 16 b j ∧ signed 16 b j ≤ 3328 ∧ (q : Int) ∣ signed 16 b j - sum _ [(1, j)]
  rw [this, e]
  refine ⟨by omega, by omega, ?_⟩
  simp [sum, l, hj, q, Nat.mod_eq_of_lt lt]

omit [Perm] in
theorem find_ok {x a} (e : find S x = some a) : S.ext a = some (.inr x) := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2

theorem facts_ok : facts.Ok (sem T).sponge where
  below := by funext n; cases n <;> rfl
  decide e h := h.known.value (c := .sat _) e
  holds {S n x τ b} e h m := by
    unfold facts at e
    dsimp only at e
    split at e
    case h_2 => cases e
    have e := of_decide_eq_true e
    unfold full at e
    split at e
    case h_2 => cases e
    split at e
    case h_2 => cases e
    obtain ⟨c, e1, e⟩ := Option.bind_eq_some_iff.1 e
    split at e <;> cases e
    obtain ⟨l, _, s⟩ := Ok.x h ‹_›
    rw [Mt.atom m l s.1]
    exact ⟨s.1, holds_entry s fun c => Bool.noConfusion ((fewer_ok h (find_ok e1) ‹_›).1 c)⟩

/-! ## The loop -/

omit [Perm] in
theorem rename_ok {τ' : List Bytes} {a p c base l b} (m : Mt τ l b) (lt : base + 2 < τ'.length) (ea : τ'.getD base [] = τ.getD a [])
    (ep : τ'.getD (base + 1) [] = τ.getD p []) (ec : τ'.getD (base + 2) [] = τ.getD c []) : Mt τ' (rename a p c base l) b := by
  refine Mt.norm ?_
  have f := m.fit
  clear m
  induction l generalizing b with
  | nil => obtain rfl : b = [] := List.length_eq_zero_iff.1 f.1; exact .nil
  | cons x r ih =>
    obtain ⟨f1, f2⟩ := Fit.split f
    rw [← List.take_append_drop (x.opt τ).length b]
    refine Mt.append (l := [_]) ?_ (ih f2)
    have junk := Mt.junk (τ := τ') (n := x.len) (f1.1.trans (by simp))
    have same : ∀ (s : Seg) k, k < τ'.length → τ'.getD k [] = τ.getD s.a [] → x = .seg s →
        Mt τ' [.seg { s with a := k }] (b.take (x.opt τ).length) := fun s k hk e hx => by
      subst hx
      refine ⟨by simp [Str.below, hk], ?_⟩
      rw [Str.opt_cons, Str.opt_nil, List.append_nil, show Piece.opt τ' (.seg { s with a := k }) = Piece.opt τ (.seg s) from
        List.map_congr_left fun i _ => by simp only [Piece.byte, e]]
      exact f1
    cases x
    case seg s =>
      dsimp only
      repeat' split
      · exact same s _ (by omega) (‹s.a = a› ▸ ea) rfl
      · exact same s _ (by omega) (‹s.a = p› ▸ ep) rfl
      · exact same s _ (by omega) (‹s.a = c› ▸ ec) rfl
      · exact junk
    all_goals exact junk

omit [Perm] in
theorem covers_ok : ∀ {l x : Str} {b}, covers l x = true → Mt τ x b → Mt τ l b
  | [], x, b, e, m => by obtain rfl : b = [] := List.length_eq_zero_iff.1 (m.length.trans (Nat.eq_of_beq_eq_true e)); exact .nil
  | p :: r, x, b, e, m => by
    simp only [covers, Bool.and_eq_true, Nat.ble_eq] at e
    obtain ⟨⟨le, e1⟩, e⟩ := e
    rw [← List.take_append_drop p.len b]
    refine Mt.append (l := [p]) ?_ (covers_ok e1 (m.drop _))
    split at e
    · exact Mt.junk (by rw [List.length_take, m.length]; exact Nat.min_eq_left le)
    · exact beq_iff_eq.1 e ▸ (m.take p.len).norm

omit [Perm] in
theorem allCover_ok {τ' : List Bytes} {f : Str → Str} (hf : ∀ l b, Mt τ l b → Mt τ' (f l) b) :
    ∀ {l x v}, allCover l (x.map f) = true → Mts τ x v → Mts τ' l v
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, e, m => by
    simp only [List.map_cons, allCover, Bool.and_eq_true] at e
    exact ⟨covers_ok e.1 (hf _ _ m.1), allCover_ok hf e.2 m.2⟩

omit [Perm] in
theorem Mts.image {τ' : List Bytes} {f : Str → Str} (hf : ∀ l b, Mt τ l b → Mt τ' (f l) b) : ∀ {x v}, Mts τ x v → Mts τ' (x.map f) v
  | [], [], _ => trivial
  | _ :: _, _ :: _, m => ⟨hf _ _ m.1, Mts.image hf m.2⟩

theorem three_ok (h : Ok T τ S) {k n vals a p c} (e : three S k n vals = some (a, p, c)) :
    k < τ.length ∧ τ.getD a [] = stateBytes (Nat.repeat permute (n.val τ) (lanes (τ.getD k []))) ∧
      Begins (τ.getD p []) (firsts (stream τ k) (n.val τ + 1)) ∧ τ.getD c [] = word (firsts (stream τ k) (n.val τ + 1)).length := by
  simp only [three, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, e1, _, e2, _, e3, rfl, rfl, rfl⟩ := e
  have e1 := List.find?_some e1
  have e2 := List.find?_some e2
  have e3 := List.find?_some e3
  obtain ⟨_, lk, _, s⟩ := stateOf_ok h (of_decide_eq_true e1)
  have v : Num.val τ ⟨n.ghost, n.c + 1⟩ = n.val τ + 1 := by simp only [Num.val]; omega
  exact ⟨lk, s, v ▸ (h.x (of_decide_eq_true e2)).2.2, v ▸ (h.x (of_decide_eq_true e3)).2.2⟩

/-- The atoms at the head of the loop, after `t + 1` blocks. -/
def head (τ : List Bytes) (k t : Nat) (b : Bytes) : List Bytes :=
  [List.replicate t 0, stateBytes (Nat.repeat permute t (lanes (τ.getD k []))), b, word (firsts (stream τ k) (t + 1)).length]

omit [Perm] in
theorem found_mono (s : Nat → Byte) {n m : Nat} (h : n ≤ m) : (found s n).length ≤ (found s m).length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [found_add]

theorem rules_ok {table : List Nat → Option Call} {M : List Nat → Meaning} (hM : ∀ tag c, table tag = some c → ∃ s, M tag = c.meaning T s) :
    (rules T table).Ok (sem T).sponge M where
  call e h k := by
    obtain ⟨c, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨s, hs⟩ := hM _ c e1
    exact hs ▸ callRule_ok s c e h k
  upTo e := nomatch e
  join e := joinBy_ok facts_ok (guess := fun S => shared full S.n) e
  loop {S init S' φ l τ v} e h m := by
    simp only [rules, enter, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨⟨k, n⟩, _, ⟨a, p, c⟩, e2, z, e3, rfl, rfl, rfl⟩ := e
    obtain ⟨lk, sa, sp, sc⟩ := three_ok h e2
    obtain ⟨N, hN⟩ : ∃ n, 256 ≤ (found (stream τ k) n).length := (Ok.x h (find_ok e3)).2.2
    have at' : ∀ t b j, (τ ++ head τ k t b).getD (τ.length + j) [] = (head τ k t b).getD j [] := fun t b j => by
      simp [List.getElem?_append_right]
    have hn := h.n
    dsimp only at *
    refine ⟨fun w j => ∃ t b, j = N - t ∧ Begins b (firsts (stream τ k) (t + 1)) ∧
      Mts (τ ++ head τ k t b) (init.map (rename a p c (S.n + 1))) w, N - n, ⟨n, _, rfl, sp, Mts.image (fun l b m => ?_) m⟩, ?_⟩
    · exact rename_ok m (by simp [head, hn]) (by rw [hn, at', sa]; rfl) (by rw [hn, Nat.add_assoc, at']; rfl) (by rw [hn, Nat.add_assoc, at', sc]; rfl)
    rintro w _ ⟨t, b, rfl, sb, mw⟩
    have val : ∀ c ρ, Num.val (τ ++ List.replicate t 0 :: ρ) ⟨some S.n, c⟩ = c + t := fun c ρ => by simp [Num.val, hn]
    refine ⟨_, ?_, mw, fun S'' u ρ' w' e h'' mu => ?_⟩
    · have h1 := h.push (e := ⟨.free, none⟩) (x := List.replicate t 0) ⟨rfl, trivial, nofun⟩
      have h2 := h1.push (e := ⟨.ext (.inl (.after k ⟨some S.n, 0⟩)), none⟩) (x := stateBytes (Nat.repeat permute t (lanes (τ.getD k []))))
        ⟨by simp [Node.below, Sem.sponge, KN.below, Num.below, hn]; omega, by
          show _ = stateBytes (KN.val _ _); rw [KN.val, val, getD_old lk, Nat.zero_add], nofun⟩
      rw [List.append_assoc] at h2
      have h3 := h2.push (entry_ok (x := .begun k ⟨some S.n, 1⟩) (b := b) (by simp [KX.below, Num.below, hn]; omega) (by
        show Begins _ _; rw [List.cons_append, val, stream_mono lk, Nat.add_comm]; exact sb))
      rw [List.append_assoc] at h3
      have h4 := h3.push (entry_ok (x := .count k ⟨some S.n, 1⟩) (b := word (firsts (stream τ k) (t + 1)).length)
        (by simp [KX.below, Num.below, hn]; omega) (by show _ = _; rw [List.cons_append, List.cons_append, val, stream_mono lk, Nat.add_comm]))
      rwa [List.append_assoc] at h4
    · simp only [rules, again, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at e
      obtain ⟨kn, ⟨a', p', c'⟩, e4, cov⟩ := e
      obtain ⟨_, ta, tp, tc⟩ := three_ok h'' e4
      have big : τ ++ head τ k t b ++ ρ' = τ ++ List.replicate t 0 :: ((head τ k t b).tail ++ ρ') := by simp [head]
      have v1 : Num.val (τ ++ head τ k t b ++ ρ') ⟨some S.n, 1⟩ = t + 1 := by rw [big, val, Nat.add_comm]
      have st : stream (τ ++ head τ k t b ++ ρ') k = stream τ k := by rw [List.append_assoc, stream_mono lk]
      have few : (firsts (stream τ k) (t + 1)).length < 256 := by
        have := (h''.known.value kn).2 rfl
        have g : (τ ++ head τ k t b ++ ρ').getD (S.n + 3) [] = word (firsts (stream τ k) (t + 1)).length := by
          rw [getD_old (by simp [head, hn]), hn, at']; rfl
        rwa [fewer, Cond.Holds, nat_const, Str.nat, atom, ← (Mt.seg (n := 8) (by simp [head, hn]) (by rw [g]; simp [word])).eq rfl, g,
          little_of_word (by have := firsts_le (stream τ k) (t + 1); omega)] at this
      rw [v1, st] at tp tc
      rw [v1, List.append_assoc, getD_old lk, ← List.append_assoc] at ta
      refine ⟨N - (t + 1), ?_, t + 1, _, rfl, tp, allCover_ok (fun l b m => ?_) cov mu⟩
      · have : ¬N ≤ t + 1 := fun c => by have := found_mono (stream τ k) c; simp [firsts] at few; omega
        omega
      · exact rename_ok m (by simp [head, hn]) (by rw [hn, at', ta]; rfl) (by rw [hn, Nat.add_assoc, at']; rfl) (by rw [hn, Nat.add_assoc, at', tc]; rfl)

end PQ.Kem
