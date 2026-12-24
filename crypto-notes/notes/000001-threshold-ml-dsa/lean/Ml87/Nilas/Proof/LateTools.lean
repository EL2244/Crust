import ShortLived.Proof.Veiled
import Ml87.Nilas.Proof.Labels
import Ml87.Nilas.Proof.Eval
import Ml87.Nilas.Proof.Calls
import Ml87.Common.Hops.Main
import Ml87.ShortLived.Proof.Late
import Ml87.ShortLived.Proof.Until
import Ml87.Common.Tools.RingRot
import Ml87.ShortLived.Proof.Kept
import Ml87.ShortLived.Proof.Commit
-- A copy of `Nilas.Proof.LateTools` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The late box and the one-signer game on one family of oracles

Both games run on the protocol's points with the digest of each opening and the pad of each digest. At a fixed table,
code on the protocol's points reads the written cells and the table. -/
noncomputable section
namespace Nilas.Plan
open Common Common.Hop ShortLived Classical Function
open scoped ENNReal
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

abbrev LateZ := Point I.PK P.b ⊕ (Label × Seed ⊕ Label × Dig)
abbrev LateV : LateZ P I → Type := Two Point.Ans (Veiled.Cell Seed Dig (Label.Pd P.b))
abbrev Table := (z : LateZ P I) → LateV P I z
instance : (z : LateZ P I) → Countable (LateV P I z)
  | .inl (.h _) | .inl (.list _) | .inl (.share ..) | .inl (.key ..) | .inl (.turn _) | .inl (.nonce ..) | .inl (.spin ..)
  | .inr (.inl _) | .inr (.inr (.share .., _)) | .inr (.inr (.nonce .., _)) => inferInstance
/-- The state of the one-signer game, with the seed and the matrix. -/
abbrev CoreState := (Rho × Mat) × ShortLived.State (signer P)
def coreStep (x : ShortLived.Move (Pad P.b) (Mat × Pad P.b)) (t : CoreState P) : Prg (x.Reply × CoreState P) :=
  (fun r => (r.1, t.1, r.2)) <$> lateStep (signer P) t.1 x t.2
def coreFirst : Prg ((Rho × Mat) × CoreState P) := do
  let a ← sample (unif (Rho × Mat)); pure (a, a, ⟨0, none, 0, fun _ => none⟩)
def coreLast (out : Bytes × List Sig) (t : CoreState P) : Prg Bool :=
  (fun p : Prop => decide p) <$> winsWith (signer P) call t.1 out t.2.t t.2.sessions
variable {P} in
theorem core_chance (𝒜 : ShortLived.Adversary (signer P)) :
    ShortLived.chance (signer P) 𝒜 = (Game.on (fun _ => unif Out) (coreFirst P) (coreStep P) (coreLast P)).chance 𝒜 := by
  rw [chance_late, chance_on, Pr, Ladder.law_eq_lazy, ← lazy_decide]
  refine congrArg (fun p => (lazy (fun _ => unif Out) p (fun _ => none) true).toReal) ?_
  unfold lateGame play coreFirst
  simp only [_root_.map_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine congrArg (sample (unif (Rho × Mat)) >>= ·) (funext fun a => ?_)
  have e := serve_const (fun (c : Rho × Mat) x st => lateStep (signer P) c x st) a (𝒜 a) ⟨0, none, 0, fun _ => none⟩
  exact ((congrArg (· >>= fun r => coreLast P r.1 r.2) e).trans (bind_map_left ..)).symm

/-- The points of `toCore` and of the one-signer game, as points of the common family. -/
def place : Priv I.PK P.b ⊕ Bytes → LateZ P I
  | .inl (.list L) => .inl (.list L) | .inl (.key h S ds salt τ) => .inl (.key h S ds salt τ) | .inl (.turn k) => .inl (.turn k)
  | .inl (.spin k mu salt ds) => .inl (.spin k mu salt ds)
  | .inl (.shareDig h i op) => .inr (.inl (.share h i, op)) | .inl (.sharePad h i d) => .inr (.inr (.share h i, d))
  | .inl (.nonceDig h i op) => .inr (.inl (.nonce h i, op)) | .inl (.noncePad h i d) => .inr (.inr (.nonce h i, d))
  | .inr y => .inl (.h y)
def cast' : (z : Priv I.PK P.b ⊕ Bytes) → LateV P I (place P I z) → Two Priv.Ans (fun _ => Out) z
  | .inl (.list _) | .inl (.key ..) | .inl (.turn _) | .inl (.spin ..) | .inl (.shareDig ..) | .inl (.sharePad ..)
  | .inl (.nonceDig ..) | .inl (.noncePad ..) | .inr _ => id
theorem place_injective : Injective (place P I) := by
  rintro (x | x) (y | y) e
  · cases x <;> cases y <;> simp only [place, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Point.list.injEq, Point.key.injEq,
      Point.turn.injEq, Point.spin.injEq, Prod.mk.injEq, Label.share.injEq, Label.nonce.injEq, false_and] at e <;> simp_all
  · cases x <;> simp [place] at e
  · cases y <;> simp [place] at e
  · simpa [place] using e
def moved (z : Priv I.PK P.b ⊕ Bytes) : Prog (LateZ P I) (LateV P I) (Two Priv.Ans (fun _ => Out) z) :=
  cast' P I z <$> call (place P I z)

variable {P I} (g : Table P I)
/-- The table as `toCore` and the one-signer game read it. -/
def seenRight (z : Priv I.PK P.b ⊕ Bytes) : Two Priv.Ans (fun _ => Out) z := cast' P I z (g (place P I z))
theorem fixed_moved {α : Type} (p : Prog (Priv I.PK P.b ⊕ Bytes) (Two Priv.Ans fun _ => Out) α) :
    fixed g (p.via (moved P I)) = fixed (seenRight g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
/-- The pad of a digest, and the protocol's points given the written cells. -/
def padAt (x : Label) (d : Dig) : x.Pd P.b := g (.inr (.inr (x, d)))
def cellAt (cells : (p : Label × Seed) → Option (Dig × p.1.Pd P.b)) (p : Label × Seed) : Dig × p.1.Pd P.b :=
  (cells p).getD (g (.inr (.inl p)), padAt g p.1 (g (.inr (.inl p))))
def seen (cells : (p : Label × Seed) → Option (Dig × p.1.Pd P.b)) : (x : Point I.PK P.b) → x.Ans
  | .share h i op => cellAt g cells (.share h i, op)
  | .nonce kid i op => cellAt g cells (.nonce kid i, op)
  | x => g (.inl x)
def hashAt (y : Bytes) : Out := g (.inl (.h y))

/-! ## The left side -/
variable {α β : Type}
theorem fixed_second {Z₀ Z γ : Type} {V₀ : Z₀ → Type} {V : Z → Type} (g : (z : Z₀ ⊕ Z) → Two V₀ V z) (p : Prog Z V γ) :
    fixed g (second p) = fixed (fun z => g (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _

/-! ## The right side -/
def right' (p : Low P I α) (t : CoreState P) : PMF (α × CoreState P) :=
  fixed (seenRight g) (p.serve (under Priv.Ans (coreStep P)) t)
theorem right_pure (a : α) (t) : right' g (pure a) t = .pure (a, t) := rfl
theorem right_bind (p : Low P I α) (f : α → Low P I β) (t) :
    right' g (p >>= f) t = (right' g p t).bind fun y => right' g (f y.1) y.2 :=
  (congrArg (fixed _) (Law.serve_bind p f t)).trans (fixed_bind ..)
theorem right_map (p : Low P I α) (f : α → β) (t) : right' g (f <$> p) t = (right' g p t).map fun y => (f y.1, y.2) :=
  right_bind g p _ t
theorem right_sample (q : PMF α) (t) : right' g (sample q : Low P I α) t = q.map (·, t) := rfl
theorem right_core (x) (t) : right' g (core P I x) t = fixed (hashAt g) (coreStep P x t) :=
  (congrArg (fixed _) (bind_pure _)).trans (fixed_second ..)
end Nilas.Plan

namespace Nilas.Plan
open Common Common.Hop ShortLived Classical Function Finset
open scoped ENNReal

/-! ## The other parties' pads -/
/-- The sum of the turned pads of the digests at the other places. -/
def othersOf {S : Type} [CommRing S] (pad : ℕ → Dig → Vec 8 S) (seats : List ℕ) (ds : List Dig) (r : Fin 128 → ZMod 512)
    (place : ℕ) : Vec 8 S :=
  ((seats.zip ds).zipIdx.map fun x => if x.2 = place then 0 else rot (turn r x.2) (pad x.1.1 x.1.2)).sum
theorem sum_at {α M : Type} [AddCommMonoid M] (l : List α) (c : M) (k j : ℕ) (h : k ≤ j) (h' : j < k + l.length) :
    ((l.zipIdx k).map fun x => if x.2 = j then c else 0).sum = c := by
  have none' (l : List α) (k : ℕ) (h : j < k) : ((l.zipIdx k).map fun x => if x.2 = j then c else 0).sum = 0 := by
    induction l generalizing k with
    | nil => rfl
    | cons a l ih => rw [List.zipIdx_cons, List.map_cons, List.sum_cons, if_neg (by omega), ih _ (by omega), add_zero]
  induction l generalizing k with
  | nil => simp at h'; omega
  | cons a l ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons]
    by_cases e : k = j
    · rw [if_pos e, none' _ _ (by omega), add_zero]
    · rw [if_neg e, ih _ (by omega) (by simp at h'; omega), zero_add]
/-- If the openings give the digests, each other place gives the pad of its digest and the own place gives `own`, then the
turned pads add up to the others' sum and the turned own pad. -/
theorem turned_eq {S : Type} [CommRing S] {val : ℕ → Seed → Dig × Vec 8 S} {pad : ℕ → Dig → Vec 8 S} {seats : List ℕ}
    {ops : List Seed} {ds : List Dig} {i : ℕ} {own : Vec 8 S} (r : Fin 128 → ZMod 512) (rise : seats.Pairwise (· < ·))
    (mem : i ∈ seats) (len : ops.length = seats.length) (hd : ((seats.zip ops).map fun x => val x.1 x.2).map (·.1) = ds)
    (other : ∀ j op, j ≠ i → (val j op).2 = pad j (val j op).1)
    (mine : ∀ op, ops[seats.idxOf i]? = some op → (val i op).2 = own) :
    turned r (((seats.zip ops).map fun x => val x.1 x.2).map (·.2)) =
      othersOf pad seats ds r (seats.idxOf i) + rot (turn r (seats.idxOf i)) own := by
  have lt : seats.idxOf i < seats.length := List.idxOf_lt_length_of_mem mem
  have nd : seats.Nodup := rise.imp fun h => h.ne
  have c := sum_at (seats.zip ds) (rot (turn r (seats.idxOf i)) own) 0 (seats.idxOf i) (Nat.zero_le _)
    (by subst hd; simp [len, lt])
  rw [othersOf, ← c, ← List.sum_map_add, turned]
  subst hd
  refine congrArg List.sum (List.ext_getElem (by simp [len]) fun j h1 h2 => ?_)
  have hj : j < seats.length := by simpa [len] using h1
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, zero_add]
  by_cases e : j = seats.idxOf i
  · subst e
    rw [if_pos rfl, if_pos rfl, zero_add, List.getElem_idxOf, mine _ (List.getElem?_eq_getElem _)]
  · rw [if_neg e, if_neg e, add_zero, other _ _ fun c => e (by rw [← c, nd.idxOf_getElem])]

variable {P : Params} {I : SigScheme Bytes fun _ => Out} (g : Table P I)
theorem right_mapM {ι α : Type} (l : List ι) {f : ι → Low P I α} {v : ι → α} (h : ∀ x t, right' g (f x) t = .pure (v x, t)) (t) :
    right' g (l.mapM f) t = .pure (l.map v, t) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.mapM_cons, right_bind, h, ih, PMF.pure_bind, right_pure, List.map_cons]

/-! ## The relation -/
def Label.place : Label → ℕ | .share _ i | .nonce _ i => i
/-- The table with no written cell, for the points that have none. -/
abbrev bare : (x : Point I.PK P.b) → x.Ans := seen g fun _ => none

variable {g} {u : ℕ} {a : Rho × Mat} {ρ : Type}
theorem avg_bind' {α β : Type} (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ :=
  avg_bind p f φ
theorem leaves_fixed {Z α : Type} {V : Z → Type} (o : (z : Z) → V z) {X : α → Prop} {p : Prog Z V α} (h : Leaves X p) :
    ∀ y ∈ (fixed o p).support, X y := by
  induction p with
  | ret a => intro y hy; rw [fixed, PMF.mem_support_pure_iff] at hy; exact hy ▸ h
  | draw q k ih =>
    intro y hy; rw [fixed, PMF.mem_support_bind_iff] at hy
    obtain ⟨b, -, hb⟩ := hy; exact ih b (h b) y hb
  | ask z k ih => exact ih _ (h _)
end Nilas.Plan

namespace Nilas.Plan
open Common Common.Hop ShortLived Classical Function Finset
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {g : Table P I} {u : ℕ} {a : Rho × Mat}


theorem put_some {α : Type} {f : ℕ → Option α} {k : ℕ} {x y : α} (h : update f k (some x) k = some y) : x = y := by
  rw [update_self] at h; exact Option.some.inj h

variable {r : Run I.PK P.b}
end Nilas.Plan

namespace Nilas.Plan
open Common Common.Hop ShortLived Classical Function Finset
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {g : Table P I} {u : ℕ}

theorem fixed_draw' {Z α : Type} {V : Z → Type} (o : (z : Z) → V z) (p : PMF α) : fixed o (sample p : Prog Z V α) = p :=
  PMF.bind_pure p

theorem fixed_mu (pk m) : fixed (hashAt g) (digest call pk m : Prg _) = .pure (muAt (bare g) pk m) := rfl
theorem fixed_challenge (mu w1) : fixed (hashAt g) (challengeOf call mu w1 : Prg _) =
    .pure (take 64 (hashAt g (mu ++ w1Encode w1)), chAt (bare g) mu w1) := rfl
theorem mu_bare (c pk m) : muAt (seen g c) pk m = muAt (bare g) pk m := rfl
theorem ch_bare (c mu w) : chAt (seen g c) mu w = chAt (bare g) mu w := rfl
theorem light_chAt (o : (x : Point I.PK P.b) → x.Ans) (mu w) : Light (chAt o mu w) := by unfold chAt; exact light_ball _
theorem count_put (msgs : ℕ → Bytes) (k : ℕ) (m m' : Bytes) :
    #{i ∈ range (k + 1) | update msgs k m i = m'} = #{i ∈ range k | msgs i = m'} + if m = m' then 1 else 0 := by
  have e : {i ∈ range k | update msgs k m i = m'} = {i ∈ range k | msgs i = m'} :=
    filter_congr fun i hi => by rw [update_of_ne (mem_range.1 hi).ne]
  rw [range_add_one, filter_insert, update_self, e]
  split_ifs
  · exact card_insert_of_notMem (by simp)
  · rfl
end Nilas.Plan

namespace Nilas.Plan
open Common Common.Hop ShortLived Classical Function Finset
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {g : Table P I} {u : ℕ}

theorem zip_own {S : List ℕ} {i : ℕ} {ops : List Seed} {op} (mem : i ∈ S) (c : ops[S.idxOf i]? = some op) :
    (S.zip ops)[S.idxOf i]? = some (i, op) := by
  have lt : S.idxOf i < S.length := List.idxOf_lt_length_of_mem mem
  exact List.getElem?_zip_eq_some.2 ⟨(List.getElem?_eq_getElem lt).trans (congrArg some (List.getElem_idxOf lt)), c⟩

end Nilas.Plan

namespace Nilas.Plan
open Common Common.Hop ShortLived Classical Function Finset
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {g : Table P I} {u : ℕ}

/-! ## The verdicts -/
theorem noDraw_accepts {Z : Type} {V : Z → Type} {H : Bytes → Prog Z V Out} (h : ∀ y, NoDraw (H y)) (pk m sg) :
    NoDraw (recompute H pk m sg) ∧ NoDraw (accepts H 75 pk m sg) := by
  have e : NoDraw (recompute H pk m sg) := noDraw_bind (noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial)
    fun _ => noDraw_bind (h _) fun _ => trivial
  exact ⟨e, noDraw_bind (noDraw_bind e fun _ => noDraw_bind (h _) fun _ => trivial) fun _ => trivial⟩
theorem hash_accepts (c pk m sg) : eval (hashAt g) (accepts call 75 pk m sg : Prg _) = eval (seen g c) (accepts hashH 75 pk m sg) := rfl
theorem hash_recompute (c pk m sg) : eval (hashAt g) (recompute call pk m sg : Prg _) = eval (seen g c) (recompute hashH pk m sg) := rfl
theorem hash_digest (pk m) : eval (hashAt g) (digest call pk m : Prg _) = muAt (bare g) pk m := rfl

end Nilas.Plan
