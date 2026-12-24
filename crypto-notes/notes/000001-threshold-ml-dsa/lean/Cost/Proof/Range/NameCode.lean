import Cost.Proof.Range.NameBits
import Cost.Proof.Range.ListPlan
import Cost.Proof.Range.Plain
import RangeKeys.Proof.HashedPlain
/-! # Names and moved labels as programs -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open Circuit Shape
open RangeKeys.Hashed.Plain (number)
variable {P : Pool} {Q : Type} {R : Q → Type} {J : Port Q R} {v : Val}

/-! ## The code -/
abbrev padC (j : ℕ) (c : Code) : Code := .comp .ask (.pair (.num 1) (.pair (.num 6) (.pair (.num j) c)))
/-- On a digest or a name: the number of the places that it shows. -/
def showsC (N j : ℕ) : Code := .comp (.comp (mask (N - 1)) (.pair .snd (ap .low .fst (.num N)))) (.pair .id (padC j (ap .shr (ap .low .id (.num 512)) (.num N))))
/-- On (a name, the number of places): the digest. The code `c` gives that number again, beside the first part. -/
def hidesC (N j : ℕ) (c : Code) : Code := .comp (.comp (ap .add (ap .add (ap .shl (.comp .snd .fst) (.num N)) (.comp (mask (N - 1)) (.pair .snd (.comp c .fst)))) (.num (2 ^ 512)))
  (.pair .id (padC j .snd))) (.pair .id (.comp .ask (.pair (.num 1) (.pair (.num 5) .fst))))
abbrev kept : Code := .comp .snd .fst
abbrev zero (N : ℕ) : Code := ap .low (ap .sub .snd .snd) (.num N)
def nameC (N : ℕ) : Code := .ite .fst (.ite (.comp .fst .snd) (.comp (hidesC N 0 (zero N)) (.pair .id (.num 0)))
  (.comp (hidesC N 0 kept) (.pair .id (.comp (bads (N - 1)) (.comp .fst (.comp .snd .snd)))))) (.comp (hidesC N 1 kept) (.pair .id (.comp (showsC N 0) (.comp .fst .snd))))
def movedC (N : ℕ) : Code := .comp (.pair (.comp .fst .fst) (.pair (.comp (rankC (N - 1)) (.pair .snd (.comp .fst (.comp .snd .fst)))) (.comp .snd (.comp .snd .fst))))
  (.pair .id (.comp (showsC N 1) .fst))
abbrev kindIs (k : ℕ) : Code := ap .eq (.comp .fst .fst) (.num k)
abbrev lotAt (N : ℕ) : Code := .pair (.comp (movedC N) (.comp .fst (.comp .snd .fst))) (.comp .snd (.comp .snd .fst))
/-- On (the code of a query, (the state of the layer, the state below)). -/
def lateAns (N : ℕ) (ans : Code) : Code := .ite (.comp .fst .fst) (.ite (kindIs 3) (.comp (nameC N) (.comp .snd .fst))
  (.comp ans (.pair (.ite (kindIs 1) (.pair (.num 0) (.pair (.num 1) (lotAt N))) (.pair (.num 1) (lotAt N))) (.comp .snd .snd))))
  (.comp ans (.pair (.pair (.num 0) .fst) (.comp .snd .snd)))
theorem big_size : Nat.size (2 ^ 512) = 513 := Nat.size_pow
theorem sizes {N : ℕ} (h : N ≤ 128) : (nameC N).size ≤ 2 ^ 16 ∧ (movedC N).size ≤ 2 ^ 15 := by
  have := mask_size (N - 1) (by omega); have := bads_size (N - 1) (by omega); have := count_size (N - 1); have := Nat.size_le.2 (show N < 2 ^ 8 by omega)
  simp only [nameC, movedC, hidesC, showsC, rankC, Code.size, big_size, Nat.size_zero, Nat.size_one, show Nat.size 5 = 3 by decide, show Nat.size 6 = 3 by decide,
    show Nat.size 7 = 3 by decide, show Nat.size 512 = 10 by decide +kernel]
  omega
theorem late_size {N : ℕ} (h : N ≤ 128) (ans : Code) : (lateAns N ans).size ≤ 2 * ans.size + 2 ^ 18 := by
  have := sizes h; simp only [lateAns, Code.size, Nat.size_zero, Nat.size_one, show Nat.size 3 = 2 by decide]; omega
theorem late_simple (N : ℕ) {ans : Code} (h : ans.simple) : (lateAns N ans).simple := by
  simp only [lateAns, nameC, movedC, hidesC, showsC, rankC, Code.simple, mask_simple, bads_simple, count_simple, h]; rfl
theorem late_plain (N : ℕ) {ans : Code} (h : Cost.Plain anyCall ans 2) : Cost.Plain anyCall (lateAns N ans) 3 :=
  Plain.mono (by unfold lateAns lotAt nameC movedC hidesC showsC; infer_instance) (by decide)

theorem run_pair {E : Library} {c c' : Code} {x y : Val} {i j : ℕ} (h : run E c v = pure (x, i)) (h' : run E c' v = pure (y, j)) : run E (.pair c c') v = pure (pair x y, i + j + 1) := by
  rw [run, h, h']; rfl
theorem hide_number {G : Setting} (h : G.N ≤ 512) (r : Fin (Hashed.Plain.cut G h).M) (b : Bits G) {S : Finset (Party G)} {s : ℕ} (hS : Marks S s) :
    number ((Hashed.Plain.cut G h).hide (fun _ => b) S r) = r.val * 2 ^ G.N + packs G.N fun i => (((List.ofFn b).getD i 0).val + s / 2 ^ i) % 2 := by
  refine (Hashed.Plain.parts_symm h r _).trans (congrArg _ ?_)
  rw [packs_sum]
  refine sum_congr rfl fun i _ => congrArg (· * _) ?_
  have all : ∀ (z : ZMod 2) (p : Prop) [Decidable p] (y : ℕ), y % 2 = (if p then 1 else 0) → (z + if p then 1 else 0).val = (z.val + y) % 2 := fun z p _ y e => by
    have := ZMod.val_lt z
    split_ifs at * <;> (revert z; simp only [Nat.add_mod _ y, e]; decide)
  rw [show (List.ofFn b).getD i 0 = b i by simp]
  exact all _ _ _ (hS.2 i)

/-! ## The programs -/
variable [h : Sound P]
abbrev Spotted (P : Pool) := Prog (Spots P) Spots.Ans
def showsP (j : Bool) (d : Dig) : Spotted P (Finset (Party P.G)) := (fun b : Bits P.G => P.cut.show (fun _ => b) d) <$> call (R := Spots.Ans) (.pad j (P.cut.parts d).1)
def hidesP (j : Bool) (x : Name P.B) (S : Finset (Party P.G)) : Spotted P Dig :=
  call (R := Spots.Ans) (.first x) >>= fun r => (fun b : Bits P.G => P.cut.hide (fun _ => b) S r) <$> call (R := Spots.Ans) (.pad j r)
def nameP : Name P.B → Spotted P Dig
  | .session x => showsP false x.1 >>= hidesP true (.session x) | .list x => hidesP false (.list x) (x.elim Members.bad fun _ => ∅)
def movedP (e : Label P.inner.G) : Spotted P (Label P.inner.G) := (fun S => RangeKeys.Lists.label (P.B.inner e.1 S) e) <$> showsP true (P.B.index.symm e.1)
abbrev lowered (z : Spots P) : Prog (Down P ⊕ Spots P) (Lower P) z.Ans := call (R := Lower P) (.inr z)
theorem answers_eq (x : Name P.B) : (Hashed.Lazy.answers (X := P.X) P.cut x).via spot = (nameP x).via lowered := by cases x <;> rfl
theorem moved_eq (e) : (Hashed.Lazy.moved (B := P.B) (X := P.X) P.cut e).via spot = (movedP e).via lowered := rfl
include h in
theorem parties : 1 ≤ P.N ∧ P.N ≤ 128 := ⟨h.out.1.2.1, h.out.1.2.2.1⟩
omit h in
theorem number_lt (d : Dig) : number d < 2 ^ 512 := (Hashed.Plain.index_val d).symm.trans_lt ((Hashed.Plain.index d).isLt.trans_eq (pow_mul 2 8 64).symm)
omit h in
theorem code_dig (d : Dig) : code d = num (number d + 2 ^ 512) := by
  have digits : ∀ {n : ℕ} (f : Fin n → ℕ), Nat.ofDigits 256 (List.ofFn f) = ∑ i, f i * 256 ^ i.val := fun {n} => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro f; rw [List.ofFn_succ, Nat.ofDigits_cons, ih, Fin.sum_univ_succ, mul_sum]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]; congr 1; exact sum_congr rfl fun _ _ => by ring
  refine congrArg num ((pack_eq (List.ofFn d)).trans ?_)
  rw [List.length_ofFn, body, List.map_ofFn, digits]; rfl
theorem bits_ev (b : Bits P.G) {s : ℕ} (hs : s.size ≤ 128) : Num (pair (code b) (num s)) (packs P.N fun i => (((List.ofFn b).getD i 0).val + s / 2 ^ i) % 2) P.N (mask (P.N - 1)) 102400 := by
  have := parties (P := P)
  have e := mask_ev (P.N - 1) (by omega) (List.ofFn b) s (by rw [List.length_ofFn]; change _ < P.N; omega) hs
  rw [show P.N - 1 + 1 = P.N by omega] at e
  exact e.le (by omega)
omit h in
theorem getD_ofFn {α : Type} {n : ℕ} (b : Fin n → α) (i : Fin n) (x : α) : (List.ofFn b).getD i x = b i := by simp
omit h in
theorem pad_size (j : Bool) (r) : (code (Spots.pad (P := P) j r)).size ≤ 521 := by
  have := Nat.size_le.2 r.isLt; have : j.toNat.size ≤ 1 := by cases j <;> decide
  change Nat.size 6 + 1 + (j.toNat.size + 1 + (r.val.size + 1) + 1) + 1 ≤ _; rw [show Nat.size 6 = 3 by decide]; omega
variable {lo : (z : Spots P) → Prog Q R z.Ans} {π : ℕ} {φ : Name P.B → ℕ}
theorem shows_ex (hp : ∀ j r, Ex lib 0 J (pair (num 1) (code (Spots.pad (P := P) j r))) (lo (.pad j r)) asCode .ask π) (j : Bool) (d : Dig) {x : ℕ} (hx : x % 2 ^ 512 = number d) (l : x.size ≤ 513) :
    Ex lib 0 J (num x) ((showsP j d).via lo) (fun S w => ∃ s, w = num s ∧ Marks (N := P.N) S s) (showsC P.N j.toNat) (π + 104200) := by
  have ⟨n₁, n₂⟩ := parties (P := P)
  have sN : P.N.size ≤ 8 := Nat.size_le.2 (by omega)
  obtain ⟨_, i, e₁, ⟨rfl, -⟩, i₁⟩ := (((num_at (v := num x) .id l).low (num_const (p := 10) 512 (by decide +kernel))).shr (num_const _ sN)).out
  have r : (P.cut.parts d).1.val = x % 2 ^ 512 / 2 ^ P.N := hx ▸ Hashed.Plain.parts_high _ d
  have sj : j.toNat.size ≤ 1 := by cases j <;> decide
  have ask := (hp j (P.cut.parts d).1).after (v := num x) (c' := .pair (.num 1) (.pair (.num 6) (.pair (.num j.toNat) (ap .shr (ap .low .id (.num 512)) (.num P.N)))))
    (k := Nat.size 1 + 1 + (Nat.size 6 + 1 + (j.toNat.size + 1 + i + 1) + 1) + 1) (run_pair rfl (run_pair rfl (run_pair rfl (e₁.trans (by rw [← r]; rfl)))))
  rw [showsP, Common.via_map, Common.via_call]
  refine (Ex.mapBy ask (m' := 102950) fun ⟨b, w, e⟩ => ?_).mono (fun _ _ => id) (by rw [Nat.size_one, show Nat.size 6 = 3 by decide]; omega)
  obtain rfl : w = code b := e
  obtain ⟨_, k, e₂, ⟨rfl, k₂⟩, k₁⟩ := ((num_at (v := pair (num x) (code b)) .fst l).low (num_const _ sN)).out
  refine (((bits_ev b (k₂.trans (by omega))).at (c' := .pair .snd (ap .low .fst (.num P.N))) (k := 1 + k + 1) (run_pair rfl e₂)).as fun _ u =>
    ⟨_, u.1, packs_lt _ fun _ => Nat.mod_lt _ two_pos, fun i => ?_⟩).le (by omega)
  rw [packs_bit _ (fun _ => Nat.mod_lt _ two_pos) _ i.isLt, getD_ofFn]
  have low : ((P.cut.parts d).2 i).val = x % 2 ^ P.N / 2 ^ i.val % 2 := by
    rw [Hashed.Plain.parts_low, ← hx, ← Nat.toNat_testBit, ← Nat.toNat_testBit, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    have := i.isLt
    simp [show i.val < 512 by omega]
  have all : ∀ y z : ZMod 2, (z.val + y.val) % 2 = if y - z = 1 then 1 else 0 := by decide
  change (_ + _) % 2 = if i ∈ filter _ univ then 1 else 0
  simp only [mem_filter, mem_univ, true_and, Pi.sub_apply]
  rw [← all, low]; omega
theorem hides_ex (hp : ∀ j r, Ex lib 0 J (pair (num 1) (code (Spots.pad (P := P) j r))) (lo (.pad j r)) asCode .ask π)
    (hf : ∀ x, Ex lib 0 J (pair (num 1) (code (Spots.first x))) (lo (.first x)) asCode .ask (φ x)) (j : Bool) (x : Name P.B) {S : Finset (Party P.G)} {s : ℕ} {c : Code} {u : Val}
    (hS : Marks (N := P.N) S s) (hc : ∀ r : ℕ, r.size ≤ 512 → Num (pair (pair (code x) u) (num r)) s 128 c 2200) :
    Ex lib 0 J (pair (code x) u) ((hidesP j x S).via lo) asCode (hidesC P.N j.toNat c) (φ x + π + 108000) := by
  have ⟨n₁, n₂⟩ := parties (P := P)
  have sN : P.N.size ≤ 8 := Nat.size_le.2 (by omega)
  have sj : j.toNat.size ≤ 1 := by cases j <;> decide
  rw [hidesP, Common.via_bind, Common.via_call]
  refine (Nilas.ex_bind' ((hf x).after (k := Nat.size 1 + 1 + (Nat.size 5 + 1 + 1 + 1) + 1) rfl) (m' := π + 107900) fun ⟨r, w, e⟩ => ?_).mono (fun _ _ => id)
    (by rw [Nat.size_one, show Nat.size 5 = 3 by decide]; omega)
  obtain rfl : w = num r.val := e
  have lr : r.val.size ≤ 512 - P.N := Nat.size_le.2 r.isLt
  let v := pair (pair (code x) u) (num r.val)
  have ask := (hp j r).after (v := v) (c' := .pair (.num 1) (.pair (.num 6) (.pair (.num j.toNat) .snd))) (k := Nat.size 1 + 1 + (Nat.size 6 + 1 + (j.toNat.size + 1 + 1 + 1) + 1) + 1) rfl
  rw [Common.via_map, Common.via_call]
  refine (Ex.mapBy ask (m' := 107800) fun ⟨b, w, e⟩ => ?_).mono (fun _ _ => id) (by rw [Nat.size_one, show Nat.size 6 = 3 by decide]; omega)
  obtain rfl : w = code b := e
  obtain ⟨_, k, e₂, ⟨rfl, k₂⟩, k₁⟩ := ((hc r (by omega)).at (v := pair v (code b)) (c' := .fst) rfl).out
  refine (((((num_at (v := pair v (code b)) (.comp .snd .fst) lr).shl (num_const _ sN)).add ((bits_ev b k₂).at (c' := .pair .snd (.comp c .fst)) (k := 1 + k + 1)
    (run_pair rfl e₂))).add (num_const (p := 513) _ big_size.le)).as fun _ u => u.1.trans ?_).le (by omega)
  rw [code_dig]
  exact congrArg (fun n => num (n + 2 ^ 512)) (hide_number (G := P.G) _ r b hS).symm
theorem name_ex (hp : ∀ j r, Ex lib 0 J (pair (num 1) (code (Spots.pad (P := P) j r))) (lo (.pad j r)) asCode .ask π)
    (hf : ∀ x, Ex lib 0 J (pair (num 1) (code (Spots.first x))) (lo (.first x)) asCode .ask (φ x)) (x : Name P.B) :
    Ex lib 0 J (code x) ((nameP x).via lo) asCode (nameC P.N) (φ x + 2 * π + 213000) := by
  have ⟨n₁, n₂⟩ := parties (P := P)
  have sN : P.N.size ≤ 8 := Nat.size_le.2 (by omega)
  have keep {S : Finset (Party P.G)} {s : ℕ} (hS : Marks (N := P.N) S s) (y : Val) (r : ℕ) (_ : r.size ≤ 512) : Num (pair (pair y (num s)) (num r)) s 128 kept 2200 :=
    (num_at kept ((Nat.size_le.2 hS.1).trans n₂)).le (by decide)
  rcases x with ⟨d, x⟩ | L | y
  · have l : (number d + 2 ^ 512).size ≤ 513 := Nat.size_le.2 (by have := number_lt d; omega)
    have a := (shows_ex hp false d (x := number d + 2 ^ 512) (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (number_lt d)]) l).after
      (v := code (Name.session (d, x) : Name P.B)) (c' := .comp .fst .snd) (k := 3) (by rw [← code_dig]; rfl)
    rw [nameP, Common.via_bind]
    exact (ex_zero (k := 1) rfl (Nilas.ex_bind' a fun ⟨S, _, s, e, hS⟩ => e ▸ hides_ex hp hf true _ hS (keep hS _))).mono (fun _ _ => id) (by omega)
  · have m := bads_ev (P.N - 1) (by omega) (List.ofFn L.1) (by rw [List.length_ofFn]; change _ < P.N; omega)
    rw [show P.N - 1 + 1 = P.N by omega] at m
    obtain ⟨_, k, e, ⟨rfl, -⟩, hk⟩ := (m.at (v := code (Name.list (.inl L) : Name P.B)) (c' := .comp .fst (.comp .snd .snd)) rfl).out
    have hS : Marks (N := P.N) L.bad (packs P.N fun i => if (List.ofFn L.1).getD i none = none then 1 else 0) := ⟨packs_lt _ fun _ => by split_ifs <;> decide, fun i => by
      rw [packs_bit _ (fun _ => by split_ifs <;> decide) _ i.isLt, getD_ofFn]; simp [Members.bad]⟩
    exact (ex_pos (w := num 1) (k := 1) rfl (by simp) (ex_zero (k := 3) rfl ((hides_ex hp hf false _ hS (keep hS _)).after (k := 1 + k + 1)
      (run_pair rfl e)))).mono (fun _ _ => id) (by omega)
  · exact (ex_pos (w := num 1) (k := 1) rfl (by simp) (ex_pos (w := num 1) (k := 3) rfl (by simp) ((hides_ex hp hf false (.list (.inr y)) (S := ∅) (s := 0) (u := num 0)
      ⟨Nat.two_pow_pos _, fun _ => by simp⟩ fun r l => (((num_at .snd l).sub (num_at .snd l)).low (num_const _ sN)).cast (by simp) (by omega) (by omega)).after (k := 3) rfl))).mono
      (fun _ _ => id) (by omega)
theorem perm_rank (κ : Fin P.G.U) {S : Finset (Party P.G)} {s : ℕ} (hS : Marks (N := P.N) S s) (i : Party P.G) : ((P.B.inner κ S).perm i).val = rank P.N s i := by
  have bad : (P.B.inner κ S).bad = S := Finset.ext fun j => by by_cases u : j ∈ S <;> simp [Listing.bad, Book.mark, u]
  unfold Listing.perm
  rw [bad, show RangeKeys.Lists.leading (RangeKeys.Lists.bare P.G).C = Equiv.refl _ from leading_first _, Equiv.trans_refl]
  exact leading_rank hS i
theorem moved_ex (hp : ∀ j r, Ex lib 0 J (pair (num 1) (code (Spots.pad (P := P) j r))) (lo (.pad j r)) asCode .ask π) (e : Label P.inner.G) :
    Ex lib 0 J (code e) ((movedP e).via lo) asCode (movedC P.N) (π + 187300) := by
  have ⟨n₁, n₂⟩ := parties (P := P)
  have n : number (P.B.index.symm e.1) = e.1.val := (Hashed.Plain.index_val _).symm.trans (congrArg Fin.val (Hashed.Plain.index.apply_symm_apply e.1))
  have lt : e.1.val < 2 ^ 512 := n ▸ number_lt _
  have a := (shows_ex hp true (P.B.index.symm e.1) (x := e.1.val) ((Nat.mod_eq_of_lt lt).trans n.symm) ((Nat.size_le.2 lt).trans (by decide))).after (v := code e) (c' := .fst) (k := 1) rfl
  rw [movedP, Common.via_map]
  refine (Ex.mapBy a (m' := 83030) fun ⟨S, _, s, u, hS⟩ => ?_).mono (fun _ _ => id) (by omega)
  subst u
  have p := perm_rank e.1 hS e.2.1
  refine (rank_ev (n := P.N - 1) (by omega) ((Nat.size_le.2 hS.1).trans n₂) (Nat.size_le.2 (e.2.1.isLt.trans_le n₂))
    (by rw [show P.N - 1 + 1 = P.N by omega, ← p]; exact (Fin.isLt _).trans_le n₂)).out.elim fun _ o => o.elim fun k o => ?_
  have f := o.1; have hk := o.2.2
  rw [o.2.1.1, show P.N - 1 + 1 = P.N by omega, ← p] at f
  have f' : run lib (.comp (rankC (P.N - 1)) (.pair .snd (.comp .fst (.comp .snd .fst)))) (pair (code e) (num s)) = pure (num ((P.B.inner e.1 S).perm e.2.1).val, 7 + k + 1) := by
    rw [run]; change Prog.bind (run lib (rankC _) (pair (num s) (num e.2.1.val))) _ = _; rw [f]; rfl
  exact ⟨pair (code e.1) (pair (num ((P.B.inner e.1 S).perm e.2.1).val) (code e.2.2)), 3 + (7 + k + 1 + 5 + 1) + 1, run_pair rfl (run_pair f' rfl), rfl, by omega⟩
theorem nameCode (P : Pool) [Sound P] : NameCode P := ⟨nameC P.N, fun W f f' f'' γ α δ Γ x => by
  have ⟨n₁, n₂⟩ := parties (P := P)
  have ask (z : Spots P) : Ex lib 0 (spotPort P W f f' f'' γ α δ Γ) (pair (num 1) (code z)) (lowered z) asCode .ask ((code z).size + 3 + (toll γ (code z).size + 50)) :=
    ⟨Sim.ask (J := spotPort P W f f' f'' γ α δ Γ) (x := .inr z) ⟨rfl, nofun⟩ fun r u hu => Sim.ret ⟨hu, by change 2 + (code z).size + 1 + (0 + (toll γ (code z).size + 50)) ≤ _; omega⟩⟩
  have s (x : Name P.B) : (code (Spots.first x)).size = (code x).size + 5 := by change Nat.size 5 + 1 + (code x).size + 1 = _; rw [show Nat.size 5 = 3 by decide]; omega
  rw [answers_eq]
  refine (name_ex (π := 2 * γ + 600) (φ := fun x => toll γ ((code x).size + 16) + (code x).size + 60) (fun j r => (ask _).mono (fun _ _ => id) ?_)
    (fun x => (ask _).mono (fun _ _ => id) ?_) x).mono (fun _ _ => id) (by omega)
  · have := pad_size j r; rw [toll_short (by omega)]; omega
  · have := toll_mono γ (show (code x).size + 5 ≤ (code x).size + 16 by omega); rw [s]; omega, (sizes (parties (P := P)).2).1⟩
end Cost.Range.Lists
