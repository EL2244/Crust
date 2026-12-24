import Quantum.Proof.BaseServe
import Rime.Mldsa87.Proof.Stamped.Eval
import Rime.Mldsa87.Proof.ToolSpec
noncomputable section
namespace Rime.Mldsa87.Share.Open
open Classical Common Rime.Kit
open Function hiding eval
open Shared.Games Shared.GamesRime
variable {ρ : Row} {W : World ρ.n}

def toDig (b : Bytes) : Dig := fun i => b.getD i 0
theorem length_bytes {n : ℕ} (d : B n) : d.bytes.length = n := List.length_ofFn
theorem toDig_bytes {b : Bytes} (h : 64 ≤ b.length) : (toDig b).bytes = b.take 64 := by
  apply List.ext_getElem
  · rw [length_bytes, List.length_take]; omega
  · intro i h₁ h₂
    rw [length_bytes] at h₁
    simp only [B.bytes, toDig, List.getElem_ofFn, List.getElem_take]
    exact List.getD_eq_getElem _ _ (by omega)
theorem take_iff {b : Bytes} (h : 64 ≤ b.length) (d : Dig) : b.take 64 = d.bytes ↔ d = toDig b :=
  ⟨fun e => bytes_injective (e.symm.trans (toDig_bytes h).symm), fun e => e ▸ (toDig_bytes h).symm⟩
def Shaped (ρ : Row) (y : Bytes) : Prop := 130 ≤ y.length ∧ y.length ≤ longest ρ
def Short (ρ : Row) (y : Bytes) : Prop := 64 ≤ y.length ∧ y.length ≤ longest ρ
theorem length_blanked {y : Bytes} (h : Shaped ρ y) : (blanked y).length = y.length - 64 := by
  have := h.1; simp only [blanked, List.length_append, List.length_take, List.length_drop]; omega
theorem Shaped.short {y : Bytes} (h : Shaped ρ y) : Short ρ (blanked y) := by
  have := h.1; have := h.2; unfold Short; rw [length_blanked h]; omega
theorem take_blanked {y : Bytes} (h : Shaped ρ y) : (blanked y).take 64 = y.take 64 := by
  have := h.1
  rw [blanked, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take]; rfl
theorem toDig_blanked {y : Bytes} (h : Shaped ρ y) : toDig (blanked y) = toDig y :=
  (take_iff (by have := h.1; omega) _).1 ((take_blanked h).symm.trans (toDig_bytes h.short.1).symm)
theorem rebuilt {y : Bytes} (h : Shaped ρ y) : (toDig y).bytes ++ ((blanked y).drop 64).take 2 ++ (toDig (y.drop 66)).bytes ++
    ((blanked y).drop 64).drop 2 = y := by
  have := h.1
  have l : (y.take 66).length = 66 := by rw [List.length_take]; omega
  have a : ((blanked y).drop 64).take 2 = (y.take 66).drop 64 := by
    rw [blanked, List.drop_append_of_le_length (by omega), List.take_left' (by rw [List.length_drop]; omega)]
  have b : ((blanked y).drop 64).drop 2 = y.drop 130 := by rw [List.drop_drop, blanked, List.drop_left' l]
  have c : y.take 64 = (y.take 66).take 64 := by rw [List.take_take]; rfl
  have d : y.drop 130 = (y.drop 66).drop 64 := by rw [List.drop_drop]
  rw [a, b, toDig_bytes (by omega), toDig_bytes (by rw [List.length_drop]; omega), c, List.take_append_drop, d, List.append_assoc,
    List.take_append_drop, List.take_append_drop]

abbrev Tail (ρ : Row) := {b : Bytes // b.length ≤ longest ρ}
instance : Finite (Tail ρ) := (List.finite_length_le (Fin 256) (longest ρ)).to_subtype
instance : Fintype (Tail ρ) := .ofFinite _
abbrev Rest (ρ : Row) := Tail ρ ⊕ Dig × (Unit ⊕ Fin ρ.K ⊕ Fin ρ.K)
abbrev Rest.Ans : Rest ρ → Type
  | .inl _ => Out | .inr (_, .inl _) => Dig | .inr (_, .inr (.inl _)) => Digits ρ | .inr (_, .inr (.inr _)) => Offsets
instance : (w : Rest ρ) → Fintype w.Ans
  | .inl _ | .inr (_, .inl _) | .inr (_, .inr (.inl _)) | .inr (_, .inr (.inr _)) => inferInstance
instance : (w : Rest ρ) → Nonempty w.Ans
  | .inl _ | .inr (_, .inl _) | .inr (_, .inr (.inl _)) | .inr (_, .inr (.inr _)) => inferInstance
abbrev Ask (ρ : Row) (W : World ρ.n) := Activate.Call (Fin W.qC) (Option Dig) Dig (Rest ρ)
abbrev Reply (ρ : Row) (W : World ρ.n) : Ask ρ W → Type := Activate.Call.Reply Rest.Ans
abbrev Cell (ρ : Row) (W : World ρ.n) := (Option Dig × Dig ⊕ Fin W.qC × Option Dig) × Rest ρ
abbrev Cell.Ans : Cell ρ W → Type := fun z => z.2.Ans
abbrev Log (W : World ρ.n) := List (Fin W.qC × Dig × List (Option Dig))
abbrev rest (y : Bytes) (h : Short ρ y) : Rest ρ := .inl ⟨y.drop 64, by rw [List.length_drop]; exact (Nat.sub_le ..).trans h.2⟩
abbrev Wide (ρ : Row) (W : World ρ.n) := Two (Low.Ans (ρ := ρ) (W := W)) (Cell.Ans (W := W))
def place : (z : Low ρ W) → (c : Low ρ W ⊕ Cell ρ W) × (Wide ρ W c → z.Ans)
  | .f y => if h : Shaped ρ y then ⟨.inr (.inl (some (toDig y), toDig (y.drop 66)), rest (blanked y) h.short), id⟩ else ⟨.inl (.f y), id⟩
  | .mu n y => if h : Short ρ y then ⟨.inr (.inr (n, some (toDig y)), rest y h), id⟩ else ⟨.inl (.mu n y), id⟩
  | .s (.session D mu) => ⟨.inr (.inl (none, D), .inr (mu, .inl ())), id⟩
  | .s (.digits D mu k) => ⟨.inr (.inl (none, D), .inr (mu, .inr (.inl k))), id⟩
  | .s (.offset D mu k) => ⟨.inr (.inl (none, D), .inr (mu, .inr (.inr k))), id⟩
  | .ct n mu => ⟨.inr (.inr (n, none), .inr (mu, .inl ())), id⟩
  | .digits n mu k => ⟨.inr (.inr (n, none), .inr (mu, .inr (.inl k))), id⟩
  | .offset n mu k => ⟨.inr (.inr (n, none), .inr (mu, .inr (.inr k))), id⟩
  | z => ⟨.inl z, id⟩
def back : Low ρ W ⊕ Cell ρ W → Low ρ W
  | .inl z => z
  | .inr (.inl (some tr, D), .inl w) => .f (tr.bytes ++ w.1.take 2 ++ D.bytes ++ w.1.drop 2)
  | .inr (.inr (n, some tr), .inl w) => .mu n (tr.bytes ++ w.1)
  | .inr (.inl (_, D), .inr (mu, .inl _)) => .s (.session D mu)
  | .inr (.inl (_, D), .inr (mu, .inr (.inl k))) => .s (.digits D mu k)
  | .inr (.inl (_, D), .inr (mu, .inr (.inr k))) => .s (.offset D mu k)
  | .inr (.inr (n, _), .inr (mu, .inl _)) => .ct n mu
  | .inr (.inr (n, _), .inr (mu, .inr (.inl k))) => .digits n mu k
  | .inr (.inr (n, _), .inr (mu, .inr (.inr k))) => .offset n mu k
  | .inr (_, .inl _) => .f []
theorem back_place (z : Low ρ W) : back (place z).1 = z := by
  rcases z with x | y | _ | _ | _ | _ | ⟨n, y⟩ | _ | _ | _ | _
  · cases x <;> rfl
  · rw [place]; split_ifs with h
    exacts [congrArg Low.f (rebuilt h), rfl]
  rotate_left 4
  · rw [place]; split_ifs with h
    exacts [congrArg (Low.mu n) (by show _ ++ y.drop 64 = y; rw [toDig_bytes h.1, List.take_append_drop]), rfl]
  all_goals rfl
theorem law_place (ev : Bool) (z : Low ρ W) :
    (laws (Low.law ev) (fun c : Cell ρ W => unif c.2.Ans) (place z).1).map (place z).2 = Low.law ev z := by
  rcases z with x | y | _ | _ | _ | _ | ⟨n, y⟩ | _ | _ | _ | _
  · cases x <;> exact PMF.map_id _
  · by_cases h : Shaped ρ y
    · rw [place, dif_pos h]; exact PMF.map_id _
    · rw [place, dif_neg h]; exact PMF.map_id _
  rotate_left 4
  · by_cases h : Short ρ y
    · rw [place, dif_pos h]; exact PMF.map_id _
    · rw [place, dif_neg h]; exact PMF.map_id _
  all_goals exact PMF.map_id _

section
variable {T P N X : Type} {U : X → Type}
def addr (new : Bool) (l : List (T × N × List P)) (p : P) (d : N) : P × N ⊕ T × P :=
  (l.find? fun r => new ∧ r.2.1 = d ∧ p ∈ r.2.2).elim (.inl (p, d)) fun r => .inr (r.1, p)
variable [Fintype N] [Nonempty N]
def host (new : Bool) : (c : Activate.Call T P N X) → List (T × N × List P) →
    Prog ((P × N ⊕ T × P) × X) (fun z => U z.2) (c.Reply U × List (T × N × List P))
  | .ask p d w, l => .ask (addr new l p d, w) fun y => .ret (y, l)
  | .open t ps, l => if t ∈ l.map (·.1) then .ret (none, l) else .draw (unif N) fun d => .ret (some d, (t, d, ps) :: l)
theorem game_eq [∀ w, Fintype (U w)] [∀ w, Nonempty (U w)] (new : Bool) :
    Activate.game T P N U new = Common.Hop.box (fun z : (P × N ⊕ T × P) × X => unif (U z.2)) [] (host new) fun _ => True := by
  unfold Activate.game; congr 1
end
def view (l : List (Plan ρ W)) : Log W := l.map fun P => (P.n, P.D, [some P.tr, none])
theorem addr_view (new : Bool) (l : List (Plan ρ W)) (p d) (q : Plan ρ W → Bool) (h : ∀ P, q P ↔ P.D = d ∧ p ∈ [some P.tr, none]) :
    addr new (view l) p d = (if new then l.find? q else none).elim (.inl (p, d)) fun P => .inr (P.n, p) := by
  unfold addr view
  cases new
  · rw [List.find?_eq_none.2 (by simp)]; rfl
  · rw [List.find?_map, if_pos rfl]
    generalize e : (_ ∘ _ : Plan ρ W → Bool) = f
    obtain rfl : f = q := e ▸ funext fun P => Bool.eq_iff_iff.2 (by simp [h])
    cases l.find? f <;> rfl
theorem addr_under (new : Bool) (b : Book ρ W) (D : Dig) :
    addr new (view b.plans) none D = (if new then b.under D else none).elim (.inl (none, D)) fun P => .inr (P.n, none) :=
  addr_view _ _ _ _ _ fun P => by simp
theorem addr_over (new : Bool) (b : Book ρ W) {y : Bytes} (h : Shaped ρ y) : addr new (view b.plans) (some (toDig y)) (toDig (y.drop 66)) =
    (if new then b.over y else none).elim (.inl (some (toDig y), toDig (y.drop 66))) fun P => .inr (P.n, some (toDig y)) :=
  addr_view _ _ _ _ _ fun P => by
    have := h.1
    rw [decide_eq_true_iff, take_iff (by omega), take_iff (by rw [List.length_drop]; omega)]
    simp only [h.2, and_true, List.mem_cons, Option.some.injEq, reduceCtorEq, List.not_mem_nil, or_false]
    exact ⟨fun e => ⟨e.2, e.1.symm⟩, fun e => ⟨e.2.symm, e.1⟩⟩
theorem over_none (b : Book ρ W) {y : Bytes} (h : ¬ Shaped ρ y) : b.over y = none := List.find?_eq_none.2 fun P _ e => by
  rw [decide_eq_true_iff] at e
  have := congrArg List.length e.2.1
  rw [length_bytes, List.length_take, List.length_drop] at this
  exact h ⟨by omega, e.2.2⟩
end Rime.Mldsa87.Share.Open
