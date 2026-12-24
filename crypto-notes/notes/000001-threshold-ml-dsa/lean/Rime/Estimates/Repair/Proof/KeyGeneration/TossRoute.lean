import Common.Hops.Proof.Eval
import Rime.Estimates.Repair.Proof.KeyGeneration.TossTwin
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Toss
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β Z Z' : Type} {V : Z → Type} {V' : Z' → Type}
theorem pr_eval [∀ z, Countable (V' z)] (ν : (z : Z') → PMF (V' z)) {u : Z → Prop} {p : Prog Z V Bool} {r r' : (z : Z) → Prog Z' V' (V z)}
    (h : Uses u p) (n : ∀ z, NoDraw (r z)) (n' : ∀ z, NoDraw (r' z)) (e : ∀ g z, u z → Hop.eval g (r z) = Hop.eval g (r' z)) :
    pr ν (p.via r) = pr ν (p.via r') := pr_fixed ν h fun g z hz => by rw [fixed_eval g (n z), fixed_eval g (n' z), e g z hz]
abbrev Coins (G : Setting) := Party G → Key
abbrev Digs (G : Setting) := Party G → Coin
abbrev Row (G : Setting) := Dig × Coins G
abbrev Spot (G : Setting) := Row G ⊕ Coins G × Digs G
abbrev Low₀ (T : Signer G) := Ora T ⊕ Cell G
abbrev On (T : Signer G) (A : Type) := Tagged (Below T) (Data G) A (Key × Dig)
abbrev low (T : Signer G) : (z : Low₀ T) → PMF (Below T z) := laws Ora.law Cell.law
abbrev law (T : Signer G) (A : Type) : (z : Low₀ T ⊕ A) → PMF (Two (Below T) (fun _ => Key × Dig) z) := laws (low T) fun _ => unif _
abbrev coin (pid : Dig) (j : Party G) (c : Key) : Low₀ T := .inl (.h (.coin pid j c))
def digs (f : Party G → Prog Z V Coin) : List (Party G) → Prog Z V (Digs G)
  | [] => pure 0
  | j :: L => digs f L >>= fun d => (update d j ·) <$> f j
def dval (v : Digs G) : List (Party G) → Digs G | [] => 0 | j :: L => update (dval v L) j (v j)
def mask : List (Party G) → Coins G → Coins G | [], c => c | j :: L, c => update (mask L c) j 0
theorem dval_eq (v : Digs G) (L : List (Party G)) (i) : dval v L i = if i ∈ L then v i else 0 := by
  induction L with
  | nil => rfl
  | cons j L ih => by_cases e : i = j <;> simp [dval, e, ih]
theorem mask_eq (c : Coins G) (L : List (Party G)) (i) : mask L c i = if i ∈ L then 0 else c i := by
  induction L with
  | nil => rfl
  | cons j L ih => by_cases e : i = j <;> simp [mask, e, ih]
theorem eval_digs (g) (f : Party G → Prog Z V Coin) (L) : Hop.eval g (digs f L) = dval (fun j => Hop.eval g (f j)) L := by
  induction L with
  | nil => rfl
  | cons j L ih => simp only [digs, dval, eval_bind, eval_map, ih]
theorem noDraw_digs {f : Party G → Prog Z V Coin} (h : ∀ j, NoDraw (f j)) (L) : NoDraw (digs f L) := by
  induction L with
  | nil => trivial
  | cons j L ih => exact noDraw_bind ih fun _ => noDraw_map _ (h j)
theorem uses_digs {u : Z → Prop} {f : Party G → Prog Z V Coin} (h : ∀ j, Uses u (f j)) (L) : Uses u (digs f L) := by
  induction L with
  | nil => trivial
  | cons j L ih => exact uses_bind ih fun _ => uses_map _ (h j)
def through (L : List (Party G)) : (z : Low₀ T ⊕ Data G × Row G) → Prog _ (On T (Spot G)) (On T (Row G) z)
  | .inl z => call (Sum.inl z)
  | .inr (p, U, c) => if U = p.2.1 then digs (fun j => call (Sum.inl (coin p.1 j (c j)))) L >>= fun d =>
      call (Sum.inr (p, .inr (mask L c, d))) else call (Sum.inr (p, .inl (U, c)))
theorem noDraw_through (L : List (Party G)) (z) : NoDraw (through (T := T) L z) := by
  rcases z with z | ⟨p, U, c⟩
  · exact noDraw_call _
  · simp only [through]; split
    exacts [noDraw_bind (noDraw_digs (by exact fun _ _ => trivial) _) fun _ => noDraw_call _, noDraw_call _]
abbrev Pnt := Dig × Key
abbrev Arg (G : Setting) := Data G × Coins G × Digs G
abbrev Fun (G : Setting) := Arg G → Key × Dig
abbrev Side (T : Signer G) := Low₀ T ⊕ Data G × Spot G
abbrev Toward (T : Signer G) := Prog (Pnt ⊕ Side T) (Two (fun _ => Coin × Fun G) (On T (Spot G)))
abbrev side (z : Side T) : Toward T (On T (Spot G) z) := call (Sum.inr z)
abbrev game (x : Pnt) : Toward T (Coin × Fun G) := call (Sum.inl x)
def toward (j : Party G) (L : List (Party G)) :
    (z : Low₀ T ⊕ Data G × Row G) → Toward T (On T (Row G) z)
  | .inl (.inl (.h (.coin pid i c))) => if i = j then (·.1) <$> game (pid, c) else side (.inl (coin pid i c))
  | .inl z => side (.inl z)
  | .inr (p, U, c) => if U = p.2.1 then digs (fun i => side (.inl (coin p.1 i (c i)))) L >>= fun d =>
      (fun r => r.2 (p, mask (j :: L) c, d)) <$> game (p.1, c j) else side (.inr (p, .inl (U, c)))
theorem cases_low (z : Low₀ T) : (∃ pid i c, z = coin pid i c) ∨ ∀ pid i c, z ≠ coin pid i c := by
  by_cases h : ∃ pid i c, z = coin pid i c
  exacts [.inl h, .inr fun a b c e => h ⟨a, b, c, e⟩]
theorem toward_other (j L) {z : Low₀ T} (h : ∀ pid i c, z ≠ coin pid i c) : toward j L (.inl z) = side (.inl z) := by
  rcases z with (x | _ | _ | _) | _ <;> try rfl
  cases x <;> first | rfl | exact (h _ _ _ rfl).elim
theorem noDraw_toward (j L) (z) : NoDraw (toward (T := T) j L z) := by
  rcases z with z | ⟨p, U, c⟩
  · rcases cases_low z with ⟨pid, i, c, rfl⟩ | h
    · simp only [toward]; split
      exacts [noDraw_map _ (noDraw_call _), noDraw_call _]
    · rw [toward_other j L h]; exact noDraw_call _
  · simp only [toward]; split
    exacts [noDraw_bind (noDraw_digs (by exact fun _ _ => trivial) _) fun _ => noDraw_map _ (noDraw_call _), noDraw_call _]
variable {I : Type}
abbrev Apart' (T : Signer G) (I : Type) : (Side T ⊕ Pnt) ⊕ (_ : I) × Arg G → Type := Two (Two (On T (Spot G)) fun _ => Coin) fun _ => Key × Dig
def place (j : Party G) (key : Arg G → I × Arg G) : (z : Side T) → (z' : (Side T ⊕ Pnt) ⊕ (_ : I) × Arg G) × (Apart' T I z' → On T (Spot G) z)
  | .inl (.inl (.h (.coin pid i c))) => if i = j then ⟨.inl (.inr (pid, c)), id⟩ else ⟨.inl (.inl (.inl (coin pid i c))), id⟩
  | .inr (p, .inr a) => ⟨.inr ⟨(key (p, a)).1, (key (p, a)).2⟩, id⟩
  | z => ⟨.inl (.inl z), id⟩
theorem place_other (j) (key : Arg G → I × Arg G) {z : Low₀ T} (h : ∀ pid i c, z ≠ coin pid i c) :
    place j key (.inl z) = ⟨.inl (.inl (.inl z)), id⟩ := by
  rcases z with (x | _ | _ | _) | _ <;> try rfl
  cases x <;> first | rfl | exact (h _ _ _ rfl).elim
theorem place_cases (j) (key : Arg G → I × Arg G) (z : Side T) : place j key z = ⟨.inl (.inl z), id⟩ ∨
    (∃ pid c, ∃ e : z = .inl (coin pid j c), place j key z = ⟨.inl (.inr (pid, c)), fun v => e ▸ v⟩) ∨
    ∃ p a, ∃ e : z = .inr (p, .inr a), place j key z = ⟨.inr ⟨(key (p, a)).1, (key (p, a)).2⟩, fun v => e ▸ v⟩ := by
  rcases z with z | ⟨p, a | a⟩
  · rcases cases_low z with ⟨pid, i, c, rfl⟩ | h
    · by_cases e : i = j
      · subst e; exact .inr (.inl ⟨pid, c, rfl, if_pos rfl⟩)
      · exact .inl (if_neg e)
    · exact .inl (place_other j key h)
  · exact .inl rfl
  · exact .inr (.inr ⟨p, a, rfl, rfl⟩)
abbrev Three (T : Signer G) (I : Type) : Side T ⊕ Pnt ⊕ I → Type := Two (On T (Spot G)) (Two (fun _ => Coin) fun _ => Fun G)
def assoc : (z : (Side T ⊕ Pnt) ⊕ I) → (z' : Side T ⊕ Pnt ⊕ I) × (Three T I z' → Two (Two (On T (Spot G)) fun _ => Coin) (fun _ => Fun G) z)
  | .inl (.inl z) => ⟨.inl z, id⟩ | .inl (.inr x) => ⟨.inr (.inl x), id⟩ | .inr i => ⟨.inr (.inr i), id⟩
def spread (j : Party G) (key : Arg G → I × Arg G) (z : Side T) : Prog _ (Three T I) (On T (Spot G) z) :=
  (((place j key z).2 <$> call (place j key z).1).via (curried (W := fun _ => Arg G) (U := fun _ _ => Key × Dig))).via
    fun z => (assoc z).2 <$> call (assoc z).1
theorem keeps_curried (tl : Tools) {O W U : Type} {VO : O → Type} (ν : (z : O) → PMF (VO z)) [Fintype W] [Fintype U] [Nonempty U]
    [i : Fintype (W → U)] : Keeps (laws ν fun _ : (_ : I) × W => unif U) (laws ν fun _ : I => unif (W → U))
      (curried (W := fun _ => W) (U := fun _ _ => U)) := fun p => by
  obtain rfl : i = @Pi.instFintype _ _ (fun _ _ => propDecidable _) _ _ := Subsingleton.elim ..
  exact congrArg (fun q : PMF Bool => q true) (tl.tables.2.1 _ I Bool _ _ (fun _ => W) (fun _ _ => U) p)
theorem keeps_spread (tl : Tools) (j : Party G) {key : Arg G → I × Arg G} (inj : Injective key) :
    Keeps (law T _) (laws (law T _) (laws (fun _ => unif Coin) fun _ : I => unif (Fun G))) (spread j key) := by
  refine ((keeps_of tl (ν' := laws (laws (law T _) fun _ => unif Coin) fun _ => unif _) (place j key) (fun z z' e => ?_) fun z => ?_).comp
    (keeps_curried tl _)).comp (keeps_of tl assoc ?_ ?_)
  · dsimp only at e
    rcases place_cases j key z with h | ⟨_, _, rfl, h⟩ | ⟨_, _, rfl, h⟩ <;>
      rcases place_cases j key z' with h' | ⟨_, _, rfl, h'⟩ | ⟨_, _, rfl, h'⟩ <;> rw [h, h'] at e <;> simp at e
    · exact e
    · rw [e.1, e.2]
    · have := inj (Prod.ext e.1 e.2); simp_all
  · rcases place_cases j key z with h | ⟨_, _, rfl, h⟩ | ⟨_, _, rfl, h⟩ <;> rw [h] <;> exact PMF.map_id _
  · rintro ((a | a) | a) ((b | b) | b) e <;> simp_all [assoc]
  · rintro ((a | a) | a) <;> exact PMF.map_id _
theorem noDraw_spread (j : Party G) (key : Arg G → I × Arg G) (z : Side T) : NoDraw (spread j key z) :=
  noDraw_via (noDraw_via (noDraw_map _ (noDraw_call _)) fun | .inl _ => fun _ => trivial | .inr _ => fun _ => trivial)
    fun _ => noDraw_map _ (noDraw_call _)
variable (g : (z : Side T ⊕ Pnt ⊕ I) → Three T I z) (j : Party G) (key : Arg G → I × Arg G)
theorem spread_coin (pid c) : Hop.eval g (spread j key (.inl (coin pid j c))) = g (.inr (.inl (pid, c))) := by
  rw [spread, show place j key (.inl (coin pid j c)) = _ from if_pos rfl]; rfl
theorem spread_ne {i : Party G} (h : i ≠ j) (pid c) : Hop.eval g (spread j key (.inl (coin pid i c))) = g (.inl (.inl (coin pid i c))) := by
  rw [spread, show place j key (.inl (coin pid i c)) = _ from if_neg h]; rfl
theorem spread_other {z : Low₀ T} (h : ∀ pid i c, z ≠ coin pid i c) : Hop.eval g (spread j key (.inl z)) = g (.inl (.inl z)) := by
  rw [spread, place_other j key h]; rfl
end Rime.Estimates.Repair.Still.Keygen.Toss
