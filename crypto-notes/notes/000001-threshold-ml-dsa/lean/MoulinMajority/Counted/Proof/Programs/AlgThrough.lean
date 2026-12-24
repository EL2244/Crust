import MoulinMajority.Counted.Proof.Programs.AlgVals
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}
variable {ι V : Type}

instance evProdList [CommMonoid β] {l : List β} {r t : _root_.Cost.Rep β} [h : Ev E v l (many r n) c m] [A : Muls r t c' m' g k] :
    Ev E v l.prod t (walk c c' (.comp (.comp g .snd) (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd))))
      (m + m' + n * (9 + (1 + k + 1) + 1 + n.size + 23) + 16) :=
  List.prod_eq_foldl (xs := l) ▸ h.foldl t (A.one E v) fun z =>
    (ev_snd z.ok).comp fun u p => A.mul E ⟨z.a, u, p.1, A.sub.out _ _ p.2⟩

abbrev node [Data ι] : _root_.Cost.Rep (ι × ℕ) := _root_.Cost.both cnt (sized 32)
def apart (l : List (ι × ℕ)) (p : ι) (e : ℕ) : Twin := (l.map fun b => if b.1 = p then 1 else (e : Twin) - b.2).prod
def weightOn (l : List (ι × ℕ)) (p : ι × ℕ) (e : ℕ) : Twin := apart l p.1 e * (apart l p.1 p.2)⁻¹
structure Lists (L : List ι) (s : Finset ι) : Prop where (nodup : L.Nodup) (mem : ∀ a, a ∈ L ↔ a ∈ s)
theorem Lists.sort [LinearOrder ι] (s : Finset ι) : Lists (s.sort (· ≤ ·)) s := ⟨sort_nodup .., fun _ => mem_sort _⟩
section
variable {L : List ι} {S : Finset ι} {x : ι → ℕ}
theorem Lists.set (h : Lists L S) : L.toFinset = S := by ext; simp [h.mem]
theorem Lists.prod [CommMonoid β] (h : Lists L S) (f : ι → β) : (L.map f).prod = ∏ a ∈ S, f a := by
  rw [← List.prod_toFinset f h.nodup, h.set]
theorem Lists.sum [AddCommMonoid β] (h : Lists L S) (f : ι → β) : (L.map f).sum = ∑ a ∈ S, f a := by
  rw [← List.sum_toFinset f h.nodup, h.set]
theorem Lists.length (h : Lists L S) : L.length = #S := by rw [← h.set, List.toFinset_card_of_nodup h.nodup]
theorem apart_eq (h : Lists L S) (p : ι) (e : ℕ) : apart (L.map fun a => (a, x a)) p e = ∏ b ∈ S.erase p, ((e : Twin) - x b) := by
  rw [apart, List.map_map, h.prod, ← filter_ne', prod_filter]; exact prod_congr rfl fun _ _ => by simp
theorem weight_eq (h : Lists L S) (p : ι) (e : ℕ) : weight x S p e = weightOn (L.map fun a => (a, x a)) (p, x p) e := by
  rw [weightOn, apart_eq h, apart_eq h, weight, prod_mul_distrib, ← prod_inv_distrib]
end
theorem apart_made : Made 1500 fun g => ∀ (ι : Type) [Data ι] [Inj ι] E (z : Held (_root_.Cost.both (many node 256) (_root_.Cost.both cnt (sized 32)) :
    _root_.Cost.Rep (List (ι × ℕ) × ι × ℕ))), Ev E z.w (apart z.a.1 z.a.2.1 z.a.2.2) twin g (2 ^ 23) :=
  ⟨_, fun _ _ _ _ z => Ev.le (by unfold apart; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [Data ι] [Inj ι] {l : List (ι × ℕ)} {p : ι} [h : Ev E v (l, p, n) (_root_.Cost.both (many node 256) (_root_.Cost.both cnt (sized 32))) c m] :
    Ev E v (apart l p n) twin (.comp apart_made.code c) (m + 2 ^ 23 + 1) := h.once (f := fun z => apart z.1 z.2.1 z.2.2) (apart_made.spec ι E)
theorem weight_made : Made 4500 fun g => ∀ (ι : Type) [Data ι] [Inj ι] E (z : Held (_root_.Cost.both (many node 256) (_root_.Cost.both node (sized 32)) :
    _root_.Cost.Rep (List (ι × ℕ) × (ι × ℕ) × ℕ))), Ev E z.w (weightOn z.a.1 z.a.2.1 z.a.2.2) twin g (2 ^ 25) :=
  ⟨_, fun _ _ _ _ z => Ev.le (by unfold weightOn; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [Data ι] [Inj ι] {l : List (ι × ℕ)} {p : ι × ℕ} [h : Ev E v (l, p, n) (_root_.Cost.both (many node 256) (_root_.Cost.both node (sized 32))) c m] :
    Ev E v (weightOn l p n) twin (.comp weight_made.code c) (m + 2 ^ 25 + 1) :=
  h.once (f := fun z => weightOn z.1 z.2.1 z.2.2) (weight_made.spec ι E)
theorem ev_weight [Data ι] [Inj ι] {L : List ι} {S : Finset ι} {x : ι → ℕ} {p : ι} (e : Lists L S)
    (h : Ev E v (L.map fun a => (a, x a), (p, x p), n) (_root_.Cost.both (many node 256) (_root_.Cost.both node (sized 32))) c m) :
    Ev E v (weight x S p n) twin (.comp weight_made.code c) (m + 2 ^ 25 + 1) := weight_eq e p n ▸ inferInstance
instance [Data ι] [Inj ι] [LinearOrder ι] {S : Finset ι} {x : ι → ℕ} {p : ι} {r}
    [h : Ev E v ((S.sort (· ≤ ·)).map fun a => (a, x a), (p, x p), n) r c m] [q : _root_.Cost.Sub r (_root_.Cost.both (many node 256) (_root_.Cost.both node (sized 32)))] :
    Ev E v (weight x S p n) twin (.comp weight_made.code c) (m + 2 ^ 25 + 1) := ev_weight (.sort S) (h.as (q.out _))

def weighted (l : List ((ι × ℕ) × V)) (e : ℕ) : List (Twin × V) := l.map fun y => (weightOn (l.map Prod.fst) y.1 e, y.2)
section
variable [AddCommGroup V] [Module Twin V] {r r' t : _root_.Cost.Rep V}
variable [Data ι] [Inj ι] {y : ι → V}

theorem powT : Made 1000 fun g => ∀ E (z : Held (_root_.Cost.both (sized 32) (sized 8) : _root_.Cost.Rep (ℕ × ℕ))), Ev E z.w ((z.a.1 : Twin) ^ z.a.2) twin g (2 ^ 18) :=
  ⟨_, fun _ z => Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev curveCode (d g : Code) : Code := upToBy (ap .add .fst (.num 1)) (.num 0) (.comp g (.pair .snd (.comp (.comp d (.pair
  (.comp powT.code (.pair (.comp .fst (.comp .snd .fst)) .snd)) (ap .get (.comp .snd (.comp .snd .fst)) .snd))) .fst)))
omit [Data ι] [Inj ι] in
theorem ev_curve {f : ℕ} {y : ℕ → V} (h : Ev E v (f, n, y) (_root_.Cost.both (upto 63) (_root_.Cost.both (sized 32) (lower (f + 1) r))) c m)
    (H : ∀ z : Held (_root_.Cost.both twin r), Ev E z.w (z.a.1 • z.a.2) r' d j) [A : Adds r' t g a] :
    Ev E v (curve f y n) t (.comp (curveCode d g) c) (m + (64 * (j + a + 2 ^ 19) + 100) + 1) :=
  h.comp fun u p => by
    have h0 : Ev E u f (upto 63) .fst 1 := ⟨_, _, rfl, p.1, le_rfl⟩
    have h1 : Ev E u (f + 1) (upto (63 + 1)) (ap .add .fst (.num 1)) _ := Ev.want
    refine (ev_sum (r := r') (m := j + 2 ^ 18 + 40) h1 fun i l => ?_).le ?_
    · have hi : Ev E (pair u i.w) i.a (sized 8) .snd 1 := ev_snd (sized_le (by decide +kernel) (upto_sized i.ok))
      exact (call2 (f := fun (a : Twin) (b : V) => a • b) H (call2 (f := fun a b : ℕ => (a : Twin) ^ b) (powT.spec E)
        (⟨_, 5, rfl, p.2.1, le_rfl⟩ : Ev E (pair u i.w) n (sized 32) (.comp .fst (.comp .snd .fst)) 5) hi)
        (ev_at (b := 8) (⟨_, 5, rfl, p.2.2, le_rfl⟩ : Ev E (pair u i.w) y (lower (f + 1) r) (.comp .snd (.comp .snd .fst)) 5) hi l)).le (by omega)
    · rw [show Nat.size (63 + 1) = 7 from rfl, show wd 63 = 7 by decide +kernel, show wd 1 = 2 by decide +kernel]; omega
end
end MoulinMajority.Counted.Programs
