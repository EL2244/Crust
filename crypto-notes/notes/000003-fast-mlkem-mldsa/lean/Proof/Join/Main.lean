import Proof.Top.Actual
import Proof.Join.Facts
import Proof.Join.Past
/-! # From the claims on contracts to the joined claims -/
namespace PQ.Join
open NistP.Edge PQ.Top Classical
open Spec.Keccak (little)

/-- What is checked of the files of a target and of the functions of an interface. -/
structure Checked (B : Build) (api : String → Meaning → Prop) : Prop where
  separate : Separate B.text
  direct : ∀ F ∈ B.text.funcs, direct F.2.body = true
  labels : ∀ p ∈ B.asm, ∀ f ∈ reserved, p.labels.lookup f = none
  unique : ∀ p ∈ B.asm, ∀ f e, p.labels.lookup f = some e → ∀ p' ∈ B.asm, p'.labels.lookup f ≠ none → p' = p
  named : ∀ f μ, api f μ → f ∉ reserved ++ kinds.map (·.1)
  caller : ∀ f μ g m a, api f μ → Like μ.sig g → B.text.Loaded m → g.Fits m a → B.text.data.length < m.size
  framed : B.Framed

section
variable (R : String → Meaning → Prop) (P : Program) (Λ : Leak)

/-- The results under a contract, for calls whose leakage does not depend on uninitialised memory. -/
def Ruled : Results := fun f a m r => ∃ μ, R f μ ∧ Covers μ m a ∧ (∃ s, Sure μ m a s) ∧ Answer μ m a r

def Helps (f : String) : Prop := f = "spoil" ∨ f = "verify_c"

def All : Results := fun f a m r =>
  if stands f then ∃ i k, kinds[i]? = some (f, k) ∧ (f, k) ∈ called P ∧ Through k i (Ruled R) a m r else ¬Helps f ∧ Ruled R f a m r

noncomputable def index : List Val × List Event → Nat := (Countable.exists_injective_nat' (α := List Val × List Event)).choose
noncomputable def indexed : Nat → List Val × List Event := Function.invFun index
theorem indexed_index (x) : indexed (index x) = x := Function.leftInverse_invFun (Exists.choose_spec _) x

noncomputable def classes : Classes := fun f a m => index (match kinds.lookup f with
  | some k => (shown k a, [])
  | none => (a, Λ f a m))

end

variable {B : Build} {P₀ C} {R api : String → Meaning → Prop} {X₀ : Outside} {Λ₀ : Leak}

theorem lookup_none {f} (h : stands f = false) : kinds.lookup f = none :=
  List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun k => by simp [stands, -List.mem_map, k, List.mem_map_of_mem (f := (·.1)) he] at h

theorem stands_at {i : Nat} {f k} (h : kinds[i]? = some (f, k)) : stands f = true :=
  List.contains_iff_mem.2 (List.mem_map_of_mem (f := (·.1)) (List.mem_of_getElem? h))

theorem obeys_iff {X f μ} : Obeys X f μ ↔ ∀ m a, Covers μ m a → ∃ r, X f a m = some r ∧ Answer μ m a r :=
  forall₂_congr fun _ _ => ⟨fun h c => let ⟨i, o, v, m', a, b, c⟩ := h c.1 c.2.1 c.2.2; ⟨(v, m'), b, i, o, a, c⟩,
    fun h a b c => let ⟨r, e, i, o, x, y⟩ := h ⟨a, b, c⟩; ⟨i, o, r.1, r.2, x, e, y⟩⟩

section
variable (fit : Checked B api) (backs : ∀ f μ, R f μ → B.Backs P₀ C f μ)
  (one : ∀ f μ μ' m m' a, R f μ → R f μ' → μ.sig.Fits m a true → μ'.sig.Fits m' a true → μ = μ')
  (shows : ∀ f μ, R f μ → Shows Λ₀ f μ)
include fit in
theorem unlabelled {f μ} (hf : f ∈ reserved) : ¬B.Has f μ := fun ⟨_, _, p, hp, _, _, e, _⟩ => by cases (fit.labels p hp f hf).symm.trans e

include backs one in
theorem answers {f} {M : Meaning → Prop} (h : ∀ μ, B.Backs P₀ C f μ → M μ) : Answers (Ruled R) f M := fun a m _ ⟨μ, r, c, s, _⟩ =>
  ⟨μ, h μ (backs f μ r), c, fun _ => ⟨fun ⟨μ', r', c', _, x⟩ => one f μ μ' m m a r r' c.1 c'.1 ▸ x, fun x => ⟨μ, r, c, s, x⟩⟩⟩

include fit backs one shows in
theorem runs (st : ∀ e ∈ called B.text, B.Stands P₀ C e.1 e.2) : B.Runs (All R B.text) (classes Λ₀) := by
  have h1 := answers backs one (f := "spoil") (M := fun μ => ∃ n, μ = spoil n) fun μ b => by
    rcases b with b | b | b | b
    exacts [(unlabelled fit (by decide) b).elim, absurd b.1 (by decide), b.2, absurd b.1 (by decide)]
  have h2 := answers backs one (f := "verify_c") (M := (· = readied P₀ C)) fun μ b => by
    rcases b with b | b | b | b
    exacts [(unlabelled fit (by decide) b).elim, absurd b.1 (by decide), absurd b.1 (by decide), b.2]
  refine (skolem (p := fun f (T : Nat → Frame → _) => ∀ a m, f ≠ "memcmp" → (∃ r, All R B.text f a m r) → a.length ≤ (if B.a64 then 8 else 6) ∧
    ∃ p ∈ B.asm, ∃ e, p.labels.lookup f = some e ∧ (∀ p' ∈ B.asm, p'.labels.lookup f ≠ none → p' = p) ∧
      ∀ (ρ : Frame) s u, ρ.Calls B.a64 p m e a s →
      ∃ r, All R B.text f a m r ∧ ρ.Returns B.a64 p m u s (T (classes Λ₀ f a m) ρ) r)).1 fun f => ?_
  by_cases s : ∃ (i : Nat) (k : Kind), kinds[i]? = some (f, k) ∧ (f, k) ∈ called B.text
  · obtain ⟨i, k, hk, c⟩ := s
    obtain ⟨p, hp, e, he, T, h⟩ := stand_returns (st _ c) hk h1 h2
    have all {a m r} : All R B.text f a m r ↔ Through k i (Ruled R) a m r := by
      rw [All, ite_eq_left (stands_at hk)]
      exact ⟨fun ⟨_, _, hk', _, x⟩ => by obtain ⟨rfl, rfl⟩ := kinds_one hk hk'; exact x, fun x => ⟨i, k, hk, c, x⟩⟩
    simp only [all, classes, lookup_at kinds_nodup hk]
    refine ⟨fun n => T (indexed n).1, fun a m _ x => ⟨by have := (h a m x).1; split <;> omega, p, hp, e, he, fit.unique p hp f e he, ?_⟩⟩
    simpa only [indexed_index] using (h a m x).2
  have acts (μ : Meaning) : ∃ T : Frame → List Event → List Bytes → _, B.Has f μ → ∃ p ∈ B.asm, ∃ e, p.labels.lookup f = some e ∧
      ∀ (ρ : Frame) m a s u seen, Covers μ m a → Sure μ m a seen → ρ.Calls B.a64 p m e a s →
        ∃ r, Answer μ m a r ∧ ρ.Returns B.a64 p m u s (T ρ (μ.sig.touched m a) seen) r := by
    by_cases h : B.Has f μ
    · obtain ⟨x, w, p, hp, -, k⟩ := h
      obtain ⟨e, he, T, k⟩ := returns k w
      exact ⟨T, fun _ => ⟨p, hp, e, he, x ▸ k⟩⟩
    · exact ⟨fun _ _ _ => [], fun k => (h k).elim⟩
  obtain ⟨T, acts⟩ := axiomOfChoice acts
  let pick (a : List Val) : Meaning := @epsilon _ ⟨memcmp 0⟩ fun μ => R f μ ∧ ∃ m, μ.sig.Fits m a true
  refine ⟨fun n ρ => T (pick (indexed n).1) ρ (unspell (indexed n).2).2 (unspell (indexed n).2).1, fun a m ne ⟨r, x⟩ => ?_⟩
  have no : stands f = false := Bool.eq_false_iff.2 fun y => by
    rw [All, ite_eq_left y] at x
    obtain ⟨i, k, x⟩ := x; exact s ⟨i, k, x.1, x.2.1⟩
  simp only [All, no, Bool.false_eq_true, ite_false] at x ⊢
  obtain ⟨nh, μ, rμ, c, ⟨seen, sure⟩, -⟩ := x
  have has : B.Has f μ := by
    rcases backs f μ rμ with b | b | b | b
    exacts [b, (ne b.1).elim, (nh (.inl b.1)).elim, (nh (.inr b.1)).elim]
  have pk : pick a = μ :=
    let ⟨x, _, y⟩ := @epsilon_spec _ (fun μ => R f μ ∧ ∃ m, μ.sig.Fits m a true) ⟨μ, rμ, m, c.1⟩; one f _ _ _ _ a x rμ y c.1
  obtain ⟨p, hp, e, he, k⟩ := acts μ has
  refine ⟨?_, p, hp, e, he, fit.unique p hp f e he, fun ρ s u call => ?_⟩
  · have w := has.2.1
    simp only [Sig.wordwise, Bool.and_eq_true, decide_eq_true_eq, has.1] at w
    exact c.1.1 ▸ w.1.1.1.1
  · obtain ⟨r, x, y⟩ := k ρ m a s u seen c sure call
    refine ⟨r, ⟨nh, μ, rμ, c, ⟨seen, sure⟩, x⟩, ?_⟩
    simpa only [classes, lookup_none no, indexed_index, pk, shows f μ rμ m a seen c.1 c.2.1 sure, unspell_eq (touches _ _ _)] using y

include fit backs shows in
theorem compares : Compares (All R B.text) (classes Λ₀) := by
  let at' : List Val → List Nat | [.ptr p, .ptr q, _] => [p.blk, p.off, q.blk, q.off] | _ => []
  refine ⟨fun n => (at' (indexed n).1, (unspell (indexed n).2).1[0]!, (unspell (indexed n).2).1[1]!), fun a m ⟨r, x⟩ => ?_⟩
  simp only [All, helpers_free.2.2, Bool.false_eq_true, ite_false] at x ⊢
  obtain ⟨nh, μ, rμ, c, ⟨seen, sure⟩, -⟩ := x
  obtain ⟨n, rfl⟩ : ∃ n, μ = memcmp n := by
    rcases backs _ μ rμ with b | b | b | b
    exacts [(unlabelled fit (by decide) b).elim, b.2, absurd b.1 (by decide), absurd b.1 (by decide)]
  have sh := shows _ _ rμ m a seen c.1 c.2.1 sure
  obtain ⟨p, q, rfl⟩ : ∃ p q, a = [.ptr p, .ptr q, .int n] := by
    obtain ⟨len, l, e, -⟩ := c.1
    match a, len with
    | [x, y, z], _ =>
      cases x <;> cases y <;> cases z <;> simp [memcmp, Param.input, Param.areas] at e
      cases c.1.const (i := 2) rfl; exact ⟨_, _, rfl⟩
  have ic : (memcmp n).sig.inCells m [.ptr p, .ptr q, .int n] = [m.read p n, m.read q n] := rfl
  have fills {x y} : Fills [m.read p n, m.read q n] [x, y] ↔ Fill (m.read p n) x ∧ Fill (m.read q n) y :=
    ⟨fun h => ⟨h.2 0 (by simp), h.2 1 (by simp)⟩, fun h => ⟨rfl, fun | 0, _ => h.1 | 1, _ => h.2⟩⟩
  obtain ⟨ins, fl⟩ := c.2.1
  obtain ⟨x, y, rfl⟩ : ∃ x y, ins = [x, y] := List.length_eq_two.1 fl.1.symm
  have only {x' y'} (h : Fills [m.read p n, m.read q n] [x', y']) : [x', y'] = seen := sure _ h
  obtain rfl := only fl
  have ⟨fx, fy⟩ := fills.1 fl
  have hx := Fill.only fx fun _ k => (List.cons.inj (only (fills.2 ⟨k, fy⟩))).1
  have hy := Fill.only fy fun _ k => (List.cons.inj (List.cons.inj (only (fills.2 ⟨fx, k⟩))).2).1
  obtain rfl : n = x.length := by simpa [Mem.read] using fx.1
  refine ⟨p, q, x, y, rfl, hx, hy, ?_, fun v lt e => ⟨nh, _, rμ, c, ⟨_, sure⟩, _, [word v], fl, ?_, ?_, ⟨v, by omega, rfl⟩, rfl, fun _ => rfl, fun _ _ => .inl rfl⟩⟩
  · simp only [classes, lookup_none helpers_free.2.2, indexed_index, sh, unspell_eq (touches _ _ _)]; rfl
  · show little (word v) = 0 ↔ x = y
    rw [little_word (by omega)]; exact e
  · exact congrArg ([·]) (encode_word v)

end

theorem recording {P} : Recording (All R P) := fun f a m v m₁ x => by
  have ruled f a m v m₁ m₂ : Ruled R f a m (v, m₁) → Same m₁ m₂ → m₂.cell = m₁.cell → Ruled R f a m (v, m₂) :=
    fun ⟨μ, a, b, d, e⟩ s c => ⟨μ, a, b, d, answer_past e s c⟩
  unfold All at *
  split at x <;> rename_i h <;> simp only [h, ite_true, Bool.false_eq_true, ite_false]
  · obtain ⟨i, k, hk, cl, x⟩ := x
    exact (through_past ruled x).imp (fun y => ⟨fun r ⟨_, _, hk', _, z⟩ => by obtain ⟨rfl, rfl⟩ := kinds_one hk hk'; exact y.1 r z, y.2⟩)
      fun y m₂ s c => ⟨i, k, hk, cl, y m₂ s c⟩
  · exact .inr fun _ s c => ⟨x.1, ruled _ _ _ _ _ _ x.2 s c⟩

theorem derived {P} : Derived (All R P) := fun f a m r x => by
  have ruled f a m r : Ruled R f a m r → Same m r.2 ∧ ∀ Q, Changes a Q m r.2 :=
    fun ⟨_, _, c, _, h⟩ => ⟨let ⟨_, _, k⟩ := h; k.2.2.2.2.2.1, fun _ => answer_changes c.1 h⟩
  unfold All at x
  split at x
  · obtain ⟨_, _, -, -, x⟩ := x; exact through_changes ruled x
  · exact (ruled _ _ _ _ x.2).2 _

theorem call_vars {P X Λ f a v m e v' m' l} (D : Ev P X Λ (.call f a) v m e v' m' l) : Ev P X Λ (.call f a) #[] m e #[] m' l := by
  cases D with
  | outside a b => exact .outside a b
  | inside a b c d e => exact .inside a b c d e

theorem call_form {P X Λ f a v m e v' m' l} (h : Shaped X) (D : Ev P X Λ (.call f a) v m e v' m' l) (b) : form m' b = form m b := by
  by_cases lt : b < m.size
  · exact keeps h D b lt
  cases D with
  | outside _ x => exact h _ _ _ _ x b
  | inside => simp only [form]; rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by omega)]

theorem ruled_shaped {Y : Outside} (h : ∀ f a m r, Y f a m = some r → Ruled R f a m r) : Shaped Y := fun f a m r e =>
  let ⟨_, _, _, _, _, _, x⟩ := h f a m r e; x.2.2.2.2.2.1

theorem calm (fit : Checked B api) (con : Consistent R)  (obeys : ∀ f μ, R f μ → Obeys X₀ f μ ∧ Shows Λ₀ f μ)
    (top : ∀ X Λ, (∀ f μ, R f μ → Obeys X f μ ∧ Shows Λ f μ) → ∀ f μ, api f μ → ∀ g, Like μ.sig g → Steady (linked B.text) X Λ f { μ with sig := g })
    {X : Outside} (picks : ∀ f a m, (∃ r, All R B.text f a m r) → ∃ r, All R B.text f a m r ∧ X f a m = some r)
    {f μ g} (hf : api f μ) (hg : Like μ.sig g) : Calm B.text X (classes Λ₀) f { μ with sig := g } := by
  have one := con.1
  have zero {f a m μ} (r : R f μ) (c : Covers μ m a) := obeys_iff.1 (obeys f μ r).1 m a c
  -- The results of external calls in stand-ins that lead to the results of `X`.
  let Leads (c : String × List Val × Mem) r₀ := ∃ f i k a m r, ∃ Y : Outside, kinds[i]? = some (f, k) ∧ helper k i a m = some c ∧ X f a m = some r ∧
    (∀ f a m r, Y f a m = some r → Ruled R f a m r) ∧ Gives k i Y a m r ∧ Y c.1 c.2.1 c.2.2 = some r₀
  let G : Outside := fun f a m => if ∃ r, Ruled R f a m r then
    if h : ∃ r, Leads (f, a, m) r then some h.choose else if Helps f ∨ stands f then X₀ f a m else X f a m else none
  have led {c r} (h : Leads c r) : Helps c.1 ∧ Ruled R c.1 c.2.1 c.2.2 r := let ⟨_, _, _, _, _, _, _, _, a, _, b, _, d⟩ := h; ⟨helper_name a, b _ _ _ _ d⟩
  have G1 {f a m} (h : ∃ r, Ruled R f a m r) : ∃ r, G f a m = some r ∧ Ruled R f a m r := by
    simp only [G, ite_eq_left h]
    split
    · exact ⟨_, rfl, (led (Exists.choose_spec ‹_›)).2⟩
    obtain ⟨r, μ, rμ, c, s, x⟩ := h
    split
    · exact (zero rμ c).imp fun _ k => ⟨k.1, μ, rμ, c, s, k.2⟩
    · rename_i no
      simp only [not_or, Bool.not_eq_true] at no
      have := picks f a m
      simp only [All, no.2, Bool.false_eq_true, ite_false] at this
      exact (this ⟨r, no.1, μ, rμ, c, s, x⟩).imp fun _ k => ⟨k.2, k.1.2⟩
  have G2 f a m r (h : G f a m = some r) : Ruled R f a m r := by
    by_cases e : ∃ r, Ruled R f a m r
    · obtain ⟨_, x, y⟩ := G1 e; cases x.symm.trans h; exact y
    · simp only [G, ite_eq_right e] at h; cases h
  let X₁ : Outside := fun f a m => if ∃ r, Ruled R f a m r then G f a m else if ∃ μ, R f μ ∧ Covers μ m a then X₀ f a m else none
  let Known f a m := ∃ μ s, R f μ ∧ μ.sig.Fits m a true ∧ (∃ ins, Fills (μ.sig.inCells m a) ins) ∧ Sure μ m a s
  let Λ₁ : Leak := fun f a m => if Known f a m then Λ₀ f a m else [.touch 0 0 0, .word (m.extent B.text.data.length)]
  have known {f a m} (h : Known f a m) : Λ₁ f a m = Λ₀ f a m ∧ ∃ s t, Touches t ∧ Λ₀ f a m = spelled s ++ t :=
    ⟨ite_eq_left h, let ⟨μ, s, r, x, y, z⟩ := h; ⟨s, _, touches _ _ _, (obeys f μ r).2 m a s x y z⟩⟩
  have ruled {f a m r} (h : Ruled R f a m r) : Known f a m := let ⟨μ, r, c, ⟨s, x⟩, _⟩ := h; ⟨μ, s, r, c.1, c.2.1, x⟩
  have quiet f a m : (Λ₁ f a m).countP mark = 0 := by
    by_cases h : Known f a m
    · obtain ⟨e, s, t, x, y⟩ := known h; rw [e, y, unmarked x]
    · simp only [Λ₁, ite_eq_right h]; rfl
  have X1 {f a m r} (h : X₁ f a m = some r) : ∃ μ, R f μ ∧ Covers μ m a ∧ Answer μ m a r := by
    simp only [X₁] at h
    split at h
    · obtain ⟨μ, a, b, -, c⟩ := G2 _ _ _ _ h; exact ⟨μ, a, b, c⟩
    · split at h
      · obtain ⟨μ, a, b⟩ := ‹∃ _, _ ∧ _›
        obtain ⟨_, x, y⟩ := zero a b; cases x.symm.trans h; exact ⟨μ, a, b, y⟩
      · cases h
  have X2 {f a m r} (h : X₁ f a m = some r) (k : Known f a m) : G f a m = some r := by
    obtain ⟨μ, x, c, y⟩ := X1 h
    obtain ⟨μ', s, x', c', -, z⟩ := k
    cases one f μ μ' m m a x x' c.1 c'
    rwa [show X₁ f a m = _ from ite_eq_left ⟨r, μ, x, c, ⟨s, z⟩, y⟩] at h
  obtain ⟨shown₁, serves⟩ := top X₁ Λ₁ (fun f μ r => ⟨obeys_iff.2 fun m a c => by
    by_cases e : ∃ r, Ruled R f a m r
    · obtain ⟨x, e1, μ', r', c', -, y⟩ := G1 e
      cases one f μ μ' m m a r r' c.1 c'.1
      exact ⟨x, (ite_eq_left e).trans e1, y⟩
    · simpa only [X₁, ite_eq_right e, ite_eq_left (⟨μ, r, c⟩ : ∃ μ, R f μ ∧ Covers μ m a)] using zero r c,
    fun m a s x y z => (known ⟨μ, s, r, x, y, z⟩).1.trans ((obeys f μ r).2 m a s x y z)⟩) f μ hf g hg
  let Inner f a m l := ∃ e m', Ev (linked B.text) G Λ₁ (.call f a) #[] m e #[] m' (l ++ [.call f []])
  let X₂ : Outside := fun f a m => if (∃ r, All R B.text f a m r) ∧ (stands f → ∃ l, Inner f a m l) then X f a m else none
  let Λ₂ : Leak := fun f a m => if stands f then epsilon (Inner f a m) else Λ₁ f a m
  have free {h} (k : h ∈ reserved ++ kinds.map (·.1)) : B.text.funcs.lookup h = none :=
    List.lookup_eq_none_iff.2 fun F hF => bne_iff_ne.2 fun e => (fit.separate.1 F hF).1 (e ▸ k)
  have h1 : (linked B.text).funcs.lookup "spoil" = none := (linked_else helpers_free.1).trans (free (by decide))
  have h2 : (linked B.text).funcs.lookup "verify_c" = none := (linked_else helpers_free.2.1).trans (free (by decide))
  have place {f} (s : stands f = true) : ∃ (i : Nat) (k : Kind), kinds[i]? = some (f, k) := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 s)
    exact (List.mem_iff_getElem?.1 he).imp fun _ x => ⟨e.2, x⟩
  have X3 {f a m r} (h : X₂ f a m = some r) : X f a m = some r ∧ All R B.text f a m r ∧ (stands f → Inner f a m (Λ₂ f a m)) := by
    simp only [X₂] at h
    split at h
    · obtain ⟨x, y⟩ := ‹_ ∧ _›
      obtain ⟨_, x, z⟩ := picks f a m x
      cases z.symm.trans h
      exact ⟨h, x, fun s => by simpa only [Λ₂, ite_eq_left s] using epsilon_spec (y s)⟩
    · cases h
  have shaped : Shaped X₂ := fun f a m r h => by
    have x := (X3 h).2.1
    unfold All at x
    split at x
    · obtain ⟨_, _, _, _, Y, y, _, D⟩ := x; exact call_form (ruled_shaped y) D
    · obtain ⟨_, _, _, _, _, _, x⟩ := x.2; exact x.2.2.2.2.2.1
  let N f := (∃ F ∈ B.text.funcs, names f F.2.body = true) ∨ f ∉ reserved ++ kinds.map (·.1)
  have unlinked {a m e m' l} (D : Ev (linked B.text) G Λ₁ (.call f a) #[] m e #[] m' l) := unlink (P := B.text) (X' := X₂) (Λ' := Λ₂) (S := stands) (N := N)
    (fun F hF => ⟨fit.direct F hF, fun _ n => .inl ⟨F, hF, n⟩⟩)
    (fun f => by
      split
      · exact free (List.mem_append_right _ (List.contains_iff_mem.1 ‹_›))
      · exact linked_else (Bool.eq_false_iff.2 ‹_›))
    (fun f a m r n s e => by
      have no : ¬Helps f := by
        rintro (rfl | rfl) <;> rcases n with ⟨F, hF, n⟩ | n
        exacts [by simp [(fit.separate.1 F hF).2.1] at n, n (by decide), by simp [(fit.separate.1 F hF).2.2] at n, n (by decide)]
      have x := G2 _ _ _ _ e
      have y : ¬∃ r, Leads (f, a, m) r := fun ⟨_, k⟩ => no (led k).1
      simp only [G, ite_eq_left (⟨r, x⟩ : ∃ r, Ruled R f a m r), y, no, s, dite_false, or_self, Bool.false_eq_true, ite_false] at e
      simp only [X₂, Λ₂, All, s, Bool.false_eq_true, ite_false, false_imp_iff, and_true]
      rwa [ite_eq_left ⟨r, no, x⟩])
    (fun f a v m e v' m' l n s D => by
      obtain ⟨i, k, hk⟩ := place s
      have cl : (f, k) ∈ called B.text := by
        rcases n with ⟨F, hF, n⟩ | n
        · exact List.mem_filter.2 ⟨List.mem_of_getElem? hk, List.any_eq_true.2 ⟨F, hF, n⟩⟩
        · exact (n (List.mem_append_right _ (List.contains_iff_mem.1 s))).elim
      obtain ⟨r, l₀, rfl, rfl, rfl, -, -, -, -, gives⟩ := stand_run (linked_at hk) h1 h2 quiet D
      have dom : ∃ r, All R B.text f a m r := ⟨(r, m'), by rw [All, ite_eq_left s]; exact ⟨i, k, hk, cl, G, G2, gives G fun _ _ => rfl⟩⟩
      have inner : Inner f a m l₀ := ⟨_, _, call_vars D⟩
      obtain ⟨x, all, ex⟩ := picks f a m dom
      rw [All, ite_eq_left s] at all
      obtain ⟨_, _, hk', -, Y, y, gy⟩ := all
      obtain ⟨rfl, rfl⟩ := kinds_one hk hk'
      have same : ∃ Y, Gives k i Y a m x ∧ ∀ c, helper k i a m = some c → Y c.1 c.2.1 c.2.2 = G c.1 c.2.1 c.2.2 := by
        rcases hc : helper k i a m with _ | c
        · exact ⟨Y, gy, nofun⟩
        obtain ⟨_, D⟩ := gy
        obtain ⟨-, -, -, -, -, -, -, -, some, -⟩ := stand_run (k := k) (i := i) rfl rfl rfl (fun _ _ _ => rfl) D
        obtain ⟨r₀, e₀⟩ := Option.isSome_iff_exists.1 (some c hc)
        have ld : ∃ r, Leads c r := ⟨r₀, f, i, k, a, m, x, Y, hk, hc, ex, y, ⟨_, D⟩, e₀⟩
        obtain ⟨f', i', k', a', m₂, x', Y', hk', hc', ex', y', gy', e'⟩ := ld.choose_spec
        obtain ⟨rfl, eq⟩ := helper_inj hc hc'
        cases hk.symm.trans hk'
        obtain ⟨rfl, rfl⟩ := eq rfl
        cases ex.symm.trans ex'
        refine ⟨Y', gy', fun _ e => ?_⟩
        cases e
        simp only [G, ite_eq_left (⟨_, y' _ _ _ _ e'⟩ : ∃ r, Ruled R c.1 c.2.1 c.2.2 r), dite_eq_left ld]
        exact e'
      obtain ⟨Y, ⟨_, D₁⟩, agree⟩ := same
      obtain ⟨_, D₂⟩ := gives Y agree
      obtain ⟨e₁, -, e₂, -⟩ := D₁.det D₂
      obtain ⟨_, _, D₃⟩ := epsilon_spec (p := Inner f a m) ⟨_, inner⟩
      refine ⟨r, rfl, rfl, ?_, ?_⟩
      · simp only [X₂, ite_eq_left (⟨dom, fun _ => ⟨_, inner⟩⟩ : _ ∧ (stands f → ∃ l, Inner f a m l)), ex]
        cases x; cases e₁; cases e₂; rfl
      · simp only [Λ₂, ite_eq_left s]; exact ((call_vars D).det D₃).2.2.2)
    (.inr (fit.named f μ hf)) D
  have inner {f a m r} (h : X₂ f a m = some r) (s : stands f = true) : ∃ k, kinds.lookup f = some k ∧ (Λ₂ f a m).countP mark = 1 ∧
      told k (Λ₂ f a m) = shown k a ∧ (Λ₂ f a m).map (dim stands) = Λ₂ f a m := by
    obtain ⟨i, k, hk⟩ := place s
    obtain ⟨_, _, D⟩ := (X3 h).2.2 s
    obtain ⟨_, l₀, -, -, e, x, y, z, -⟩ := stand_run (linked_at hk) h1 h2 quiet D
    rw [List.append_cancel_right e]
    exact ⟨k, lookup_at kinds_nodup hk, x, y, dim_id fun g b c => by rcases z g b c with rfl | rfl; exacts [helpers_free.1, helpers_free.2.1]⟩
  have pair {a₁ m₁ e₁ m₁' l₁ a₂ m₂ e₂ m₂' l₂} (D₁ : Ev B.text X₂ Λ₂ (.call f a₁) #[] m₁ e₁ #[] m₁' l₁)
      (D₂ : Ev B.text X₂ Λ₂ (.call f a₂) #[] m₂ e₂ #[] m₂' l₂) := lock (S := stands) (X' := X₂) (Λ' := fun f a m => [.word (classes Λ₀ f a m)])
    (J := fun _ _ => True) (n := fun f => if stands f then 1 else 0) shaped (fun _ _ _ _ _ _ _ => trivial)
    (fun f a m r h => by
      split
      · obtain ⟨_, -, x, -⟩ := inner h ‹_›; exact x
      · simp only [Λ₂, ite_eq_right ‹_›, quiet])
    (fun f a₁ m₁ r₁ a₂ m₂ r₂ x₁ x₂ _ ea el => ⟨x₁, x₂, by
      cases s : stands f
      · obtain rfl := ea s
        have y₁ := (X3 x₁).2.1
        have y₂ := (X3 x₂).2.1
        simp only [All, Λ₂, s, Bool.false_eq_true, ite_false, dim_unmarked (quiet ..)] at y₁ y₂ el
        rw [(known (ruled y₁.2)).1, (known (ruled y₂.2)).1] at el
        simp only [classes, lookup_none s, el]
      · obtain ⟨k, hk, -, t₁, d₁⟩ := inner x₁ s
        obtain ⟨_, hk', -, t₂, d₂⟩ := inner x₂ s
        cases hk.symm.trans hk'
        rw [d₁, d₂] at el
        simp only [classes, hk, ← t₁, ← t₂, el]⟩) D₁ D₂ trivial
  let Seen n a s k := ∃ m e m' l, Ev B.text X₂ Λ₂ (.call f a) #[] m e #[] m' l ∧ l.map (dim stands) = (shown₁ n a s).map (dim stands) ∧
    Ev B.text X₂ (fun f a m => [.word (classes Λ₀ f a m)]) (.call f a) #[] m e #[] m' k
  refine ⟨fun n a s => (epsilon (Seen n a s)).map bare, fun m a ins ld fits plain inc pre => ?_⟩
  obtain ⟨v, m', l, D, rfl, rest⟩ := serves m a ins ld fits plain inc pre
  have lt := fit.caller f μ g m a hf hg ld fits
  obtain ⟨_, _, _, D', e, -⟩ := serves (grow m B.text.data.length) a ins (loaded_grow (P := B.text) ld) (fits_grow fits) (by simpa only [Sig.Plain, cell_grow] using plain)
    ((inCells_grow ..).trans inc) pre
  have sz : (grow m B.text.data.length).size = m.size := by simp [grow]
  obtain ⟨l, _, D₁, -⟩ := lock (S := fun _ => false) (X' := G) (Λ' := Λ₁) (n := fun _ => 0)
    (J := fun m₁ m₂ => B.text.data.length < m₁.size ∧ B.text.data.length < m₂.size ∧ m₁.extent B.text.data.length ≠ m₂.extent B.text.data.length)
    (fun _ _ _ _ h => let ⟨_, _, _, _, _, x⟩ := X1 h; x.2.2.2.2.2.1)
    (fun _ _ _ _ j k₁ k₂ => ⟨(k₁.extent j.1).1, (k₂.extent j.2.1).1, by rw [(k₁.extent j.1).2, (k₂.extent j.2.1).2]; exact j.2.2⟩)
    (fun f a m _ _ => quiet f a m)
    (fun f a₁ m₁ r₁ a₂ m₂ r₂ x₁ x₂ j _ el => by
      rw [dim_unmarked (quiet ..), dim_unmarked (quiet ..)] at el
      by_cases k₁ : Known f a₁ m₁ <;> by_cases k₂ : Known f a₂ m₂
      · exact ⟨X2 x₁ k₁, X2 x₂ k₂, by rw [el]⟩
      · obtain ⟨e, s, t, x, y⟩ := known k₁; exact (spelled_ne x ((e.trans y).symm.trans (el.trans (ite_eq_right k₂)))).elim
      · obtain ⟨e, s, t, x, y⟩ := known k₂; exact (spelled_ne x ((e.trans y).symm.trans (el.symm.trans (ite_eq_right k₁)))).elim
      · simp only [Λ₁, ite_eq_right k₁, ite_eq_right k₂] at el; simp [j.2.2] at el)
    D D' ⟨lt, sz ▸ lt, by rw [extent_grow lt]; omega⟩ (by rw [e, sz])
  cases D.det (mono (fun _ _ _ _ h => ⟨(ite_eq_left ⟨_, G2 _ _ _ _ h⟩).trans h, rfl⟩) D₁) |>.2.2.2
  obtain ⟨k, D₂, ek⟩ := unlinked D₁
  obtain ⟨_, _, D₃, -⟩ := pair D₂ D₂ rfl
  obtain ⟨_, _, _, _, D₄, ek', D₅⟩ := epsilon_spec (p := Seen m.size a _) ⟨_, _, _, _, _, D₂, ek, D₃⟩
  obtain ⟨_, _, D₆, D₇, eq⟩ := pair D₂ D₄ (ek.trans ek'.symm)
  exact ⟨v, m', _, mono (fun _ _ _ _ h => ⟨(X3 h).1, rfl⟩) D₆, eq.trans (congrArg _ (D₇.det D₅).2.2.2), rest⟩

theorem joined (fit : Checked B api) (h : B.Real api) : B.Joined api :=
  let ⟨_, _, _, backs, st, con, top⟩ := h
  let ⟨_, _, obeys⟩ := con.2
  ⟨fit.framed, _, _, runs fit backs con.1 (fun f μ r => (obeys f μ r).2) st, compares fit backs fun f μ r => (obeys f μ r).2, derived, recording,
    fun _ picks _ _ hf _ hg => calm fit con obeys top picks hf hg⟩

end PQ.Join
