import Potluck.Spec.BlackBoxGames
import Potluck.Transfer
import Potluck.Single.DetachBase
/-! A program under a fixed hash function, and the mean over the hash function. -/
namespace Faest.BlackBox
open Prog hiding pure bind
open Single.Detach (Det)
variable {m : Nat} {α β ι : Type}

abbrev Hash (m : Nat) := Query → BitVec m

def fix (H : Hash m) (p : Prog (RO m) α) : Prog Sig.empty α := p.lift (S := RO m) fun q => .pure (H q)
def val (H : Hash m) (p : Prog (RO m) α) (f : α → Rat) : Rat := (fix H p).expect f
def ex (p : Prog (RO m) α) (f : α → Rat) : Rat := wp p [] fun r => f r.1

section
variable (H : Hash m)
theorem fix_pure (a : α) : fix H (.pure a) = .pure a := rfl
theorem fix_bind (p : Prog (RO m) α) (g : α → Prog (RO m) β) : fix H (p.bind g) = (fix H p).bind fun a => fix H (g a) :=
  lift_bind ..
theorem fix_bits (n) : fix H (bits n) = bits n := rfl
theorem fix_vec (p : Prog (RO m) α) (n) : fix H (vec p n) = vec (fix H p) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [vec, fix_bind, ih, fix_pure]
theorem val_pure (a : α) (f) : val H (.pure a) f = f a := rfl
theorem val_bind (p : Prog (RO m) α) (g : α → Prog (RO m) β) (f) : val H (p.bind g) f = val H p fun a => val H (g a) f := by
  simp only [val, fix_bind, expect_bind]
theorem val_bits (n f) : val H (bits n) f = avg f := expect_bits ..
theorem val_unif (n) (k : Fin (n + 1) → Prog (RO m) α) (f) : val H (.unif n k) f = avg fun i => val H (k i) f :=
  expect_unif ..
theorem val_query (q) (k : BitVec m → Prog (RO m) α) (f) : val H (.query q k) f = val H (k (H q)) f := rfl
theorem probWith_eq_val (p) : probWith H p = val H p fun b => ind (b = true) := prob_eq _

/-- The output of a program that flips no coins. -/
def ev : Prog (RO m) α → α
  | .pure a => a
  | .unif _ k => ev (k 0)
  | .query q k => ev (k (H q))

theorem ev_pure (a : α) : ev H (.pure a) = a := rfl
theorem ev_ask (q) : ev H (ask (S := RO m) q) = H q := rfl
theorem ev_bind (p : Prog (RO m) α) (g : α → Prog (RO m) β) : ev H (p.bind g) = ev H (g (ev H p)) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact ih 0
  | query q k ih => exact ih _
theorem ev_mapList (f : α → Prog (RO m) β) (l : List α) : ev H (mapList f l) = l.map fun a => ev H (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [mapList, ev_bind, ih, ev_pure, List.map_cons]

theorem fix_det {P} {p : Prog (RO m) α} (h : Det P p) : fix H p = .pure (ev H p) := by
  induction p with
  | pure a => rfl
  | unif n k _ => exact False.elim h
  | query q k ih => exact ih _ (h.2 _)
theorem val_det {P} {p : Prog (RO m) α} (h : Det P p) (f) : val H p f = f (ev H p) := by rw [val, fix_det H h]; rfl
end

theorem ev_congr {P} {p : Prog (RO m) α} (h : Det P p) {H H' : Hash m} (e : ∀ q, P q → H q = H' q) : ev H p = ev H' p := by
  induction p with
  | pure a => rfl
  | unif n k _ => exact False.elim h
  | query q k ih => simp only [ev, e q h.1]; exact ih _ (h.2 _)

/-! ### Means -/

noncomputable def EH : List Query → (Hash m → Rat) → Rat
  | [], F => F fun _ => 0
  | x :: l, F => avg fun b => EH l fun H => F fun q => if q = x then b else H q

theorem EH_mono (l) {F G : Hash m → Rat} (h : ∀ H, F H ≤ G H) : EH l F ≤ EH l G := by
  induction l generalizing F G with
  | nil => exact h _
  | cons x l ih => exact avg_mono fun _ => ih fun _ => h _
theorem EH_add (l) (F G : Hash m → Rat) : EH l (fun H => F H + G H) = EH l F + EH l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons x l ih => simp only [EH, ih, avg_add]
theorem EH_const (l) (c : Rat) : EH (m := m) l (fun _ => c) = c := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [EH, ih, avg_const]

/-- `F` has mean `x` over a random hash function. -/
def Mean (F : Hash m → Rat) (x : Rat) : Prop := ∃ l₀ : List Query, ∀ l, l₀ ⊆ l → EH l F = x

theorem Mean.const (c : Rat) : Mean (m := m) (fun _ => c) c := ⟨[], fun l _ => EH_const l c⟩
theorem Mean.add {F G : Hash m → Rat} {x y} : Mean F x → Mean G y → Mean (fun H => F H + G H) (x + y)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a ++ b, fun l h => by
    rw [EH_add, ha l (List.append_subset.1 h).1, hb l (List.append_subset.1 h).2]⟩
theorem Mean.le {F G : Hash m → Rat} {x y} : Mean F x → Mean G y → (∀ H, F H ≤ G H) → x ≤ y
  | ⟨a, ha⟩, ⟨b, hb⟩, h => by
    rw [← ha (a ++ b) (List.subset_append_left _ _), ← hb (a ++ b) (List.subset_append_right _ _)]
    exact EH_mono _ h
theorem Mean.eq {F G : Hash m → Rat} {x y} (h₁ : Mean F x) (h₂ : Mean G y) (h : ∀ H, F H = G H) : x = y :=
  Rat.le_antisymm (h₁.le h₂ fun H => h H ▸ Rat.le_refl) (h₂.le h₁ fun H => h H ▸ Rat.le_refl)
theorem Mean.lsum {F : ι → Hash m → Rat} {x : ι → Rat} (h : ∀ i, Mean (F i) (x i)) (L : List ι) :
    Mean (fun H => lsum L (F · H)) (lsum L x) := by
  induction L with
  | nil => exact .const 0
  | cons i L ih => exact (h i).add ih

theorem mean_wp (p : Prog (RO m) α) (c : Cache m) (f : α → Rat) :
    Mean (fun H => val (fun q => (c.lookup q).getD (H q)) p f) (wp p c fun r => f r.1) := by
  refine ⟨Transfer.queries p, fun l h => ?_⟩
  replace h : ∀ q ∈ Transfer.queries p, q ∈ l ∨ (c.lookup q).isSome := fun q hq => .inl (h hq)
  induction l generalizing c with
  | nil => exact (Transfer.wp_full p f (by simpa using h)).symm
  | cons x l ih =>
    cases hx : c.lookup x with
    | some a =>
      rw [← ih c (by grind), EH, ← avg_const (α := BitVec m) (EH l _)]
      refine avg_congr fun b => ?_
      congr 1; funext H; congr 1; funext q
      by_cases e : q = x <;> simp [e, hx]
    | none =>
      rw [Transfer.wp_early p f hx]
      refine avg_congr fun b => ?_
      rw [← ih ((x, b) :: c) fun q hq => by
        by_cases e : q = x
        · subst e; simp
        · rw [lookup_cons_ne e]; grind]
      congr 1; funext H; dsimp only; congr 1; funext q
      by_cases e : q = x
      · simp [e, hx]
      · rw [lookup_cons_ne e, ite_eq_right e]

theorem mean_ex (p : Prog (RO m) α) (f : α → Rat) : Mean (fun H => val H p f) (ex p f) := mean_wp p [] f

/-! ### The mixed model -/

def merge (H₀ H : Hash m) : Hash m := fun q => if isRandom q.tag then H q else H₀ q

theorem fix_mixed (H₀ H : Hash m) (p : Prog (RO m) α) : fix H (mixed H₀ p) = fix (merge H₀ H) p := by
  unfold fix mixed merge
  rw [lift_lift]; congr 1; funext q
  split <;> rfl

theorem mean_mixed (H₀ : Hash m) (p : Prog (RO m) α) (f : α → Rat) :
    Mean (fun H => val (merge H₀ H) p f) (ex (mixed H₀ p) f) := by
  simpa only [val, fix_mixed] using mean_ex (mixed H₀ p) f

theorem probMixed_eq (H₀ : Hash m) (p) : probMixed H₀ p = ex (mixed H₀ p) fun b => ind (b = true) := probROM_eq _

theorem val_congr {H H' : Hash m} {p : Prog (RO m) α} (h : ∀ q ∈ Transfer.queries p, H q = H' q) (f) :
    val H p f = val H' p f := by
  induction p with
  | pure a => rfl
  | unif n k ih =>
    simp only [val_unif]
    exact avg_congr fun i => ih i fun q hq => h q (List.mem_flatMap.2 ⟨i, List.mem_finRange i, hq⟩)
  | query q k ih =>
    rw [val_query, val_query, h q List.mem_cons_self]
    exact ih _ fun q' hq => h q' (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, Enum.complete _, hq⟩))

def graph (H : Hash m) (l : List Query) : Cache m := l.map fun q => (q, H q)

theorem lookup_graph (H : Hash m) (l q) : (graph H l).lookup q = if q ∈ l then some (H q) else none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [graph, List.map_cons]
    by_cases e : q = x
    · simp [e]
    · rw [lookup_cons_ne e]; simpa [e, graph] using ih

/-- The mixed model is a random oracle whose cache starts with the fixed values. -/
theorem ex_mixed (H₀ : Hash m) {p : Prog (RO m) α} {l} (h : Transfer.queries p ⊆ l) (f) :
    ex (mixed H₀ p) f = wp p (graph H₀ (l.filter (!isRandom ·.tag))) fun r => f r.1 :=
  (mean_mixed H₀ p f).eq (mean_wp p _ f) fun H => val_congr (fun q hq => by
    cases e : isRandom q.tag <;> simp [merge, lookup_graph, h hq, e]) f

end Faest.BlackBox
