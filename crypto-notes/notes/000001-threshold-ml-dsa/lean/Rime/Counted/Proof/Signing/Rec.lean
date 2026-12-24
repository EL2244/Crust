import Rime.Counted.Proof.Samplers.Sets
import Rime.Counted.Proof.Signing.Log
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog PK call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {v w : Val} {c c' : Code} {b j m m' : ℕ}

theorem boundOn_cons (i : Party x.G) (n : Note x.G) (l : Records x) : boundOn ((i, n) :: l) =
    (bindOf n).elim (boundOn l) fun y => Function.update (boundOn l) y.2.2 ((y.1, y.2.1) :: boundOn l y.2.2) := funext fun z => by
  cases n with
  | bind S ct y =>
    by_cases e : z = y
    · simp [boundOn, bindOf, e]
    · simp [boundOn, bindOf, e, Ne.symm e]
  | _ => simp [boundOn, bindOf]
def gives (i : Party x.G) (y : Dig × List (ℕ × Bytes)) (s : Set (Bytes × Dig × ℕ × Party x.G)) : Set (Bytes × Dig × ℕ × Party x.G) :=
  y.2.foldl (fun s p => insert (p.2, y.1, p.1, i) s) s
theorem mem_gives {i : Party x.G} {ct z} : ∀ {pts : List (ℕ × Bytes)} {s}, z ∈ gives i (ct, pts) s ↔
    z ∈ s ∨ z.2.1 = ct ∧ z.2.2.2 = i ∧ (z.2.2.1, z.1) ∈ pts
  | [], _ => by simp [gives]
  | p :: l, s => by
    have := mem_gives (i := i) (ct := ct) (z := z) (pts := l) (s := insert (p.2, ct, p.1, i) s)
    simp only [gives, List.foldl_cons] at this ⊢
    rw [this]; obtain ⟨a, b, c, d⟩ := z; obtain ⟨e, f⟩ := p; simp; tauto
theorem gave_cons (i : Party x.G) (n : Note x.G) (l : Records x) : gave ((i, n) :: l) = (giveOf n).elim (gave l) (gives i · (gave l)) := by
  ext z
  cases n with
  | answer ct pts =>
    simp only [giveOf, Option.elim, mem_gives]; simp only [gave, Set.mem_ofPred_eq, List.mem_cons, Prod.mk.injEq, Note.answer.injEq]
    exact ⟨fun ⟨p, a, b⟩ => a.elim (fun a => .inr ⟨a.2.1, a.1, a.2.2 ▸ b⟩) fun a => .inl ⟨p, a, b⟩,
      fun a => a.elim (fun ⟨p, a, b⟩ => ⟨p, .inr a, b⟩) fun a => ⟨pts, .inl ⟨a.2.1, a.1, rfl⟩, a.2.2⟩⟩
  | _ => simp [gave, giveOf]
def FairNote (b : ℕ) (n : Note x.G) : Prop := (code n).size ≤ b ∧
  ∀ ct pts, n = .answer ct pts → pts.length ≤ x.ρ.K ∧ ∀ p ∈ pts, p.1 < x.ρ.K ∧ p.2.length = 832
theorem gives_made : Made 100 fun c => ∀ (x : Caps) E (i : Party x.G) y s t u w, sized 4 i t → asSet s u →
    both (sized 514) (many (both (sized 9) (sized 6658)) 244) y w → Ev E (pair (pair t u) w) (gives i y s) asSet c 3600000 :=
  ⟨_, fun x E i y s t u w h g p => by
    have : Has _ i t := ⟨h⟩; have : Has _ y w := ⟨p⟩
    have h1 : Ev E (pair (pair t u) w) s asSet (.comp .snd .fst) 3 := ⟨_, _, rfl, g, le_rfl⟩
    exact (Ev.foldl asSet inferInstance h1 fun z => Ev.insert (s := z.a.1) (x := (z.a.2.2, y.1, z.a.2.1, i)) inferInstance
      Ev.wantCode (by simp)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem record_made : Made 500 fun c => ∀ (x : Caps), x.ρ ∈ Rime.rows → ∀ E j b i (n : Note x.G) (l : Records x) t s u, exact i t →
    FairNote b n → exact n u → recordAt j l s →
    Ev E (pair (pair t s) u) ((i, n) :: l) (recordAt (j + 1)) c (3605000 + 4 * b + 3 * wd j) :=
  ⟨_, fun x row E j b i n l t s u e f h p => by
    have : Fact (x.ρ ∈ Rime.rows) := ⟨row⟩
    have K := (row_facts _ row).2.2.2.1
    have h1 := evAfter (E := E) (v := pair (pair t s) u) (c' := .pair (.comp .fst (.comp .snd .fst)) .snd) (k := 7) (ev_tally (i := i) h p.2.1) rfl
    have h2 : Ev E (pair (pair t s) u) (bindOf n) (maybe (both (sized 6) (both (sized 514) (sized b)))) _ _ := ev_underTag 2 (by omega) h
      (by cases n <;> simp [tagOf, bindOf]) (by
        subst h; cases n <;> simp only [tagOf, bindOf, Nat.reduceEqDiff, false_imp_iff]
        exact fun _ => ⟨_, rfl, ⟨rfl, Small.out (α := Sets _ _) _⟩, ⟨rfl, Small.out (α := Dig) _⟩, rfl,
          (le_pair (le_pair (le_pair f.1).2).2).2⟩)
    have h3 : Ev E (pair (pair t s) u) (giveOf n) (maybe (both (sized 514) (many (both (sized 9) (sized 6658)) 244))) _ _ :=
      ev_underTag 3 (by omega) h (by cases n <;> simp [tagOf, giveOf]) (by
        subst h; cases n <;> simp only [tagOf, giveOf, Nat.reduceEqDiff, false_imp_iff]
        obtain ⟨a, g⟩ := f.2 _ _ rfl
        exact fun _ => ⟨_, rfl, ⟨rfl, Small.out (α := Dig) _⟩, (many_code fun y e => ⟨sized_num.2 ⟨rfl, Nat.succ_le_succ
          (Nat.size_le.2 (by have := (g y e).1; omega))⟩, sized_pack.2 ⟨rfl, by rw [(g y e).2]⟩⟩).le (a.trans K)⟩)
    generalize e' : boundOn l = z
    have : Has (table (many (sized 530) j)) z s.snd.fst := ⟨e' ▸ p.2.2.1⟩
    have h4 (o : _root_.Cost.Held (both (sized 6) (both (sized 514) (sized b)) : _root_.Cost.Rep (SignerSet x.G × Dig × Bytes))) :
        Ev E (pair s.snd.fst o.w) (Function.update z o.a.2.2 ((o.a.1, o.a.2.1) :: z o.a.2.2)) (table (many (sized 530) (j + 1))) _ _ :=
      have a : Ev E (pair s.snd.fst o.w) (o.a.1, o.a.2.1) (sized 530) _ _ := Ev.wantCode.into
      have a' : Ev E (pair s.snd.fst o.w) (z o.a.2.2) (many (sized 530) j) _ _ := Ev.want
      have a'' := (a.two a').as (e' := (o.a.1, o.a.2.1) :: z o.a.2.2) fun _ ⟨_, _, e, q, q'⟩ => e ▸ many.cons q q'
      have a₀ : Ev E (pair s.snd.fst o.w) z (table (many (sized 530) (j + 1))) .fst 1 :=
        ⟨_, _, rfl, fun y => (this.out y).le ((this.out y).1.trans (Nat.le_succ j)), le_rfl⟩
      Ev.want
    have h5 := Ev.caseOption (·.elim z fun y => Function.update z y.2.2 ((y.1, y.2.1) :: z y.2.2)) h2
      (⟨_, _, rfl, fun y => (this.out y).le ((this.out y).1.trans (Nat.le_succ j)), le_rfl⟩ :
        Ev E (pair (pair t s) u) z (table (many (sized 530) (j + 1))) (.comp .fst (.comp .snd (.comp .snd .fst))) 7)
      fun o => evAfter (c' := .pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) .snd) (k := 11) (h4 o) rfl
    have h6 := Ev.caseOption (·.elim (gave l) (gives i · (gave l))) h3
      (⟨_, _, rfl, p.2.2.2, le_rfl⟩ : Ev E (pair (pair t s) u) (gave l) asSet (.comp .snd (.comp .snd (.comp .snd .fst))) 7)
      fun o => evAfter (c' := .pair (.pair (.comp .fst (.comp .fst .fst)) (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) .snd)
        (k := 17) (gives_made.spec x E i o.a _ t s.snd.snd o.w ⟨e, e ▸ party_size i⟩ p.2.2.2 o.ok) rfl
    subst e'
    refine ((h1.two (h5.two h6)).as fun _ ⟨_, _, e₁, q₁, _, _, e₂, q₂, q₃⟩ => e₁ ▸ e₂ ▸
      ⟨?_, q₁, boundOn_cons i n l ▸ q₂, gave_cons i n l ▸ q₃⟩).le (by omega)
    rintro z ⟨pts, a, g⟩
    rcases List.mem_cons.1 a with a | a
    exacts [((f.2 _ _ (Prod.mk.inj a).2.symm).2 _ g).1, p.1 z ⟨pts, a, g⟩],
    Sized.out.trans (by decide +kernel)⟩
theorem recorded_made (x : Caps) : Made 1000 fun c => ∀ E φ [Lends E x φ], ∀ j b (z : Party x.G × List (Note x.G) × Records x) w,
    both exact (both (fine b) (recordAt j)) z w →
    Ev E w (z.2.1.map (fun n => (z.1, n)) ++ z.2.2) (recordAt (j + 2)) c (7300000 + 8 * b + 6 * wd j) :=
  ⟨_, fun E φ L j b z w p => (Ev.joined (R := recordAt) (P := FairNote b) (c := .comp .fst .snd) (m := 3) (c' := .comp .snd .snd) (m' := 3)
    ⟨_, _, rfl, Sub.out _ _ p.2.1, le_rfl⟩
    (fun n e => ⟨(part_le e).trans (p.2.1.1.1 ▸ p.2.1.1.2), fun _ _ g => p.2.1.2.2 _ _ (g ▸ e)⟩) ⟨_, _, rfl, p.2.2, le_rfl⟩
    (fun _ _ _ e p => p.mono e) fun k e n l s u f q g => (evAfter (c' := .pair (.pair (.comp .fst (.comp .fst .fst)) (.comp .snd .fst)) .snd)
      (k := 11) (record_made.spec x L.row E k b z.1 n l w.fst s u p.1 f q g) rfl).le
      (show _ ≤ 3605020 + 4 * b + 3 * wd j by have := wd_succ j k e; omega)).le (by omega), Sized.out.trans (by decide +kernel)⟩

theorem mem_boundOn {l : Records x} {y S ct} : (S, ct) ∈ boundOn l y ↔ ∃ i, (i, Note.bind S ct y) ∈ l := by
  simp only [boundOn, List.mem_filterMap]
  refine ⟨fun ⟨⟨i, n⟩, a, e⟩ => ⟨i, ?_⟩, fun ⟨i, a⟩ => ⟨_, a, by simp⟩⟩
  cases n <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e; exact a
theorem weak_iff (l : Records x) (y : Bytes) : (∀ i S ct, (i, Note.bind S ct y) ∉ l) ↔ boundOn l y = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  exact ⟨fun h p a => let ⟨i, a⟩ := mem_boundOn.1 a; h i _ _ a, fun h i S ct a => h (S, ct) (mem_boundOn.2 ⟨i, a⟩)⟩
def cut (s : Set (Bytes × Dig × ℕ × Party x.G)) (z : Bytes) (ct : Dig) : Set (Fin x.ρ.K × Party x.G) := {p | (z, ct, p.1.val, p.2) ∈ s}
def Full (S : SignerSet x.G) (s : Set (Fin x.ρ.K × Party x.G)) : Prop := ∃ k, ∀ i, i ∈ S.1 ∧ Honest i → (k, i) ∈ s
theorem given_iff {l : Records x} (h : ∀ z ∈ gave l, z.2.2.1 < x.ρ.K) (K : 0 < x.ρ.K) (y z : Bytes) :
    x.T.Released l y z ↔ ∃ p ∈ boundOn l y, Full p.1 (cut (gave l) z p.2) := by
  refine ⟨fun ⟨S, ct, k, a, g⟩ => ⟨(S, ct), mem_boundOn.2 a, ?_⟩,
    fun ⟨p, a, k, g⟩ => ⟨p.1, p.2, k, mem_boundOn.1 a, fun i e e' => g i ⟨e, e'⟩⟩⟩
  by_cases e : k < x.ρ.K
  exacts [⟨⟨k, e⟩, fun i u => g i u.1 u.2⟩, ⟨⟨0, K⟩, fun i u => absurd (h (z, ct, k, i) (g i u.1 u.2)) e⟩]
theorem get_append : ∀ (p q : List Bool) (t : Val), t.get (p ++ q) = (t.get p).get q
  | [], _, _ => rfl | _ :: p, q, _ => get_append p q _
theorem get_pair (t a b : Val) : t.get (pair a b).path = (t.snd.get a.path).get b.path := get_append ..
theorem cut_at {s : Set (Bytes × Dig × ℕ × Party x.G)} (h : asSet s w) (z : Bytes) (ct : Dig) :
    asSet (cut s z ct) ((w.snd.get (code z).path).snd.get (code ct).path) := fun k => by
  rw [← get_pair, ← get_pair]; exact h (z, ct, k.1.val, k.2)
theorem full_made (x : Caps) : Made 400 fun c => x.ρ ∈ Rime.rows → ∀ E (S : SignerSet x.G) s u w, sized 6 S u → asSet s w →
    Ev E (pair u w) (Full S s) (sized 2) c 175000 :=
  ⟨_, fun row E S s u w h g => by
    have : Fact (x.ρ ∈ Rime.rows) := ⟨row⟩; have : Has _ S u := ⟨h⟩; have : Has _ s w := ⟨g⟩
    exact (Ev.once (x := (fun i => i ∈ S.1 ∧ Honest i, s)) (r := both (table (sized 2)) asSet)
      (f := fun z : (Fin x.ρ.n → Prop) × Set (Fin x.ρ.K × Party x.G) => ∃ k, ∀ i, z.1 i → (k, i) ∈ z.2) Ev.want
      fun _ => inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem given_made (x : Caps) : Made 600 fun c => x.ρ ∈ Rime.rows → ∀ E j b (l : Records x) (y z : Bytes) s t u, recordAt j l s →
    j < 2 ^ 300 → sized b y t → sized 6658 z u → Ev E (pair (pair s t) u) (x.T.Released l y z) (sized 2) c (14000 + 2 * b + 176500 * j) :=
  ⟨_, fun row E j b l y z s t u p e h g => by
    have K : 0 < x.ρ.K := (by decide : ∀ ρ ∈ Rime.rows, 0 < ρ.K) _ row
    have := Nat.size_le.2 e
    have h1 : Ev E (pair (pair s t) u) () (fun _ w => many (sized 530) j (boundOn l y) w.fst ∧ w.snd = s.snd.snd.snd.get u.path)
        (.pair (ap .get (.comp .fst (.comp .snd (.comp .fst .fst))) (.comp .snd .fst))
          (ap .get (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))) .snd)) (13400 + 2 * b) :=
      ⟨_, _, rfl, ⟨by obtain ⟨rfl, -⟩ := h; exact p.2.2.1 y, rfl⟩, by have := h.2; have := g.2; simp only [fst, snd]; omega⟩
    exact (h1.comp (fun w ⟨q, q'⟩ => by
      have h2 : Ev E w (boundOn l y) (many (sized 530) j) .fst 1 := ⟨_, _, rfl, q, le_rfl⟩
      have h3 (o : _root_.Cost.Held (sized 530 : _root_.Cost.Rep (SignerSet x.G × Dig))) : Ev E (pair w o.w) (Full o.a.1 (cut (gave l) z o.a.2)) (sized 2)
          (.comp (full_made x).code (.pair (.comp .fst .snd) (ap .get (.comp .snd (.comp .snd .fst)) (.comp .snd .snd)))) 176100 := by
        have : Fact (x.ρ ∈ Rime.rows) := ⟨row⟩
        have a : o.w.snd = code o.a.2 := by rw [o.ok.1]; rfl
        have a' : o.w.snd.size ≤ 514 := a ▸ Small.out o.a.2
        refine (evAfter (k := 3 + (5 + 3 + 1 + 2 * o.w.snd.size + 1) + 1) ((full_made x).spec row E _ _ o.w.fst (w.snd.snd.get o.w.snd.path)
          ⟨by rw [o.ok.1]; rfl, by rw [o.ok.1]; exact Small.out (α := Sets _ _) o.a.1⟩ ?_) rfl).le (by omega)
        rw [q', a, g.1]; exact cut_at p.2.2.2 z o.a.2
      have h4 : Ev E w (∃ o ∈ boundOn l y, Full o.1 (cut (gave l) z o.2)) _ _ _ := inferInstance
      exact (h4.test (given_iff p.1 K y z).symm).le (by
        have := Nat.mul_le_mul_left j (show 3 + max (5 + (176100 + max 1 2 + 1) + 1) 1 + 1 + j.size + 23 ≤ 176500 by omega); omega))).le
      (show 13400 + 2 * b + (j * 176500 + 50) + 1 ≤ _ by omega),
    Sized.out.trans (by decide +kernel)⟩
end Rime.Counted
