import GyreHelped.Engine.Proof.Lazy.Near
import GyreHelped.Engine.Proof.Lazy.Tools
/-! # The simulator on cells has the distribution of the simulator on the whole table -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common
open Quantum (fixSide)
variable {p : Setup} {L : Layer.LockField}

/-- A batch's name as a triple. -/
def ridEquiv (p : Setup) : Rid p ≃ Run p × TaskNo p × (Fin p.M → Nonce p) where
  toFun r := (r.run, r.task, r.nonces)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype (Rid p) := Fintype.ofEquiv _ (ridEquiv p).symm
instance : (c : Cell p) → Fintype (c.Value L) | .inl _ => inferInstanceAs (Fintype (Seat p → Fq)) | .inr _ => inferInstanceAs (Fintype (Keys p L))
instance : (c : Cell p) → Nonempty (c.Value L) | .inl _ => ⟨(0 : Seat p → Fq)⟩ | .inr _ => ⟨(0 : Keys p L)⟩

/-- The place of the table lies in a cell. -/
def Inside : Slot p → Prop
  | (_, .inl _, _, .inl _, .inl _, i) => Low i
  | (_, .inl _, _) => False
  | (_, .inr _, _, _, _, i) => Near p i
/-- The places of the table outside the cells. -/
abbrev Far (p : Setup) := {s : Slot p // ¬ Inside s} → Fq
/-- The value of a place in a cell. -/
def inCell (g : (c : Cell p) → c.Value L) : (s : Slot p) → Inside s → Fq
  | (r, .inl d, k, .inl a, .inl b, i), h => (g (.inl ⟨r, d.1, d.2⟩) : Seat p → Fq) (k, a, b, ⟨i, h⟩)
  | (_, .inl _, _, .inl _, .inr _, _), h => h.elim
  | (_, .inl _, _, .inr _, _), h => h.elim
  | (r, .inr _, k, a, b, i), h => (g (.inr r) : Keys p L).1 (k, a, b, ⟨i, h⟩)
/-- The table with the cells `g` and the rest `f`. -/
def whole (g : (c : Cell p) → c.Value L) (f : Far p) : Table p L :=
  (fun s => if h : Inside s then inCell g s h else f ⟨s, h⟩,
    fun s => (g (.inr s.1) : Keys p L).2.1 s.2, fun s => (g (.inr s.1) : Keys p L).2.2 s.2)
/-- The cells of a table. -/
def cells (ω : Table p L) : (c : Cell p) → c.Value L
  | .inl rid => fun x => ω.1 (rid.run, .inl (rid.task, rid.nonces), x.1, .inl x.2.1, .inl x.2.2.1, x.2.2.2.1)
  | .inr r => (fun x => ω.1 (r, .inr (), x.1, x.2.1, x.2.2.1, x.2.2.2.1), fun y => ω.2.1 (r, y), fun y => ω.2.2 (r, y))
/-- A table is its cells and the rest. -/
def split (p : Setup) (L : Layer.LockField) : ((c : Cell p) → c.Value L) × Far p ≃ Table p L where
  toFun x := whole x.1 x.2
  invFun ω := (cells ω, fun s => ω.1 s.1)
  left_inv x := by
    obtain ⟨g, f⟩ := x
    refine Prod.ext (funext fun c => ?_) (funext fun s => ?_)
    · rcases c with rid | r
      · exact funext fun y => dif_pos y.2.2.2.2
      · exact Prod.ext (funext fun y => dif_pos y.2.2.2.2) rfl
    · exact dif_neg s.2
  right_inv ω := by
    refine Prod.ext (funext fun s => ?_) rfl
    simp only [whole]
    split
    · rename_i h
      obtain ⟨r, d | ⟨⟨⟩⟩, k, a | a, b | b, x⟩ := s <;> first | rfl | exact h.elim
    · rfl

theorem near_batch (g : (c : Cell p) → c.Value L) (f : Far p) (rid : Rid p) (k : Keys p L) :
    NearBatch rid (tableOf (g (.inl rid)) k) (whole g f) := by
  intro j a b x hx
  unfold Table.streams
  split
  · rename_i h
    refine .trans ?_ (dif_pos (c := Inside (rid.run, .inl (rid.task, rid.nonces), ⟨j, h.1⟩, .inl a, .inl b, ⟨x, h.2⟩)) hx).symm
    exact dif_pos hx
  · rfl
theorem near_key (g : (c : Cell p) → c.Value L) (f : Far p) (r : Run p) (b : Seat p → Fq) :
    NearKey r (tableOf b (g (.inr r))) (whole g f) := by
  refine ⟨fun j a b x hx => ?_, rfl, rfl⟩
  unfold Table.streams
  split
  · rename_i h
    refine .trans ?_ (dif_pos (c := Inside (r, .inr (), ⟨j, h.1⟩, a, b, ⟨x, h.2⟩)) hx).symm
    rcases a with a | a <;> rcases b with b | b <;> exact dif_pos hx
  · rfl

variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
theorem fix_answer (hL : Local) (hp : p.Ok) (hsl : L.ℓ * sl.d ≤ 3124) (n₀ n : ℕ) (pk) (g : (c : Cell p) → c.Value L) (f : Far p)
    (mv : Move p L) (z : SimState p L) (hz : Tidy z.s) :
    fixSide g (answer H expandA sl n₀ n pk mv z) = simAnswer H expandA sl n₀ n pk (whole g f) mv z := by
  unfold answer
  cases hb : batchOf z.s mv <;> cases hr : runOf z.s mv <;>
    refine Eq.trans (fix_via g _) (hL p L sl H expandA n₀ n pk _ _ mv z hp hsl hz (fun rid e => ?_) fun r e => ?_) <;>
    first
      | (rw [hb] at e; cases e; exact near_batch g f _ _)
      | (rw [hr] at e; cases e; exact near_key g f _ _)
      | (rw [hb] at e; cases e)
      | (rw [hr] at e; cases e)

theorem law_eq : (Cell.law : (c : Cell p) → PMF (c.Value L)) = fun c : Cell p => unif (c.Value L) := by
  funext c
  rcases c with c | c <;> rfl
theorem tidy_empty : Tidy (State.empty : State p L) := ⟨nofun, nofun, nofun⟩

theorem same_of (hL : Local) (hK : Keeps) : Same := by
  intro p L sl H expandA 𝒜 g n hp hsl pk
  let P (ω : Table p L) := (·.1.2) <$> 𝒜.serve (simAnswer H expandA sl g n pk ω) ⟨State.empty, false, 0, fun _ => none⟩
  have h : (aside Cell.law (code H expandA sl g n 𝒜 pk)).Same (sample (unif (Table p L)) >>= P) := by
    rw [law_eq]
    refine same_cells (split p L) P _ fun c f => ?_
    unfold code
    rw [fix_map, fix_serve c (I := fun z => Tidy z.s) (h := simAnswer H expandA sl g n pk (whole c f))
      (fun mv z hz => fix_answer H expandA sl hL hp hsl g n pk c f mv z hz)
      (fun mv z hz => hK p L sl H expandA g n pk _ mv z hp hsl hz) 𝒜 tidy_empty]
    rfl
  refine (same_aside Oracle.law h).trans (.of_eq ?_)
  unfold Engine.toBare
  refine congrArg (Prog.draw _) (funext fun ω => ?_)
  show aside Oracle.law (P ω) = aside Oracle.law _ >>= _
  simp only [P, aside, serve_map, Functor.map_map, bind_map_left]
  exact (bind_pure_comp _ _).symm

theorem reads : Reads := by
  intro p L sl H expandA 𝒜 g n a ha pk
  refine Prog.Calls.map (Prog.Calls.serve (k := 2) (fun mv z => ?_) ha _)
  have one {γ : Type} (o : Option γ) {β : Type} (b : β) (c : γ → Code H expandA p L β) (h : ∀ x, (c x).Calls Sum.isRight 1) :
      (o.elim (pure b) c).Calls Sum.isRight 1 := by cases o; exacts [trivial, h _]
  by_cases hm : acts mv
  · rw [hm]
    exact Prog.Calls.bind_le (one _ _ _ fun _ => Prog.Calls.call_one _)
      (fun _ => Prog.Calls.bind (one _ _ _ fun _ => Prog.Calls.call_one _) fun _ => via_reads _) le_rfl
  · cases mv <;> first | exact absurd rfl hm | exact via_reads _

theorem card_places {n a b : ℕ} {P : ℕ → Prop} (h : ∀ x, P x → x.unpair.1 < a ∧ x.unpair.2 < b) :
    Fintype.card {x : Fin n // P x} ≤ a * b := by
  rw [← Fintype.card_fin a, ← Fintype.card_fin b, ← Fintype.card_prod]
  refine Fintype.card_le_of_injective (fun x => (⟨x.1.val.unpair.1, (h _ x.2).1⟩, ⟨x.1.val.unpair.2, (h _ x.2).2⟩)) ?_
  intro x y e
  simp only [Prod.mk.injEq, Fin.mk.injEq] at e
  refine Subtype.ext (Fin.ext ?_)
  rw [← Nat.pair_unpair x.1.val, ← Nat.pair_unpair y.1.val, e.1, e.2]
theorem card_seat (p : Setup) : Fintype.card (Seat p) ≤ batchSize p.M := by
  have h := card_places (n := p.len) (a := 3) (b := 2 ^ 27) (P := Low) fun x hx => ⟨Nat.lt_succ_of_le hx.1, hx.2⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc _ = 8 * p.M ^ 2 * Fintype.card {x : Fin p.len // Low x} := by ring
    _ ≤ 8 * p.M ^ 2 * (3 * 2 ^ 27) := Nat.mul_le_mul_left _ h
    _ = _ := by unfold batchSize; ring
theorem card_spot (p : Setup) : Fintype.card (Spot p) ≤ 8 * (p.M + p.N) ^ 2 * ((p.M + 8) * 2 ^ 30) := by
  have h := card_places (n := p.len) (a := p.M + 8) (b := 2 ^ 30) (P := Near p) fun x hx => ⟨Nat.lt_succ_of_le hx.1, hx.2⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  calc _ = 8 * (p.M + p.N) ^ 2 * Fintype.card {x : Fin p.len // Near p x} := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h
theorem small : Small := by
  refine ⟨fun p L sl hs c => ⟨inferInstance, ?_⟩, by simp only [batchSize, runSize]; decide⟩
  have hq : Nat.card Fq = q := by rw [Nat.card_eq_fintype_card]; exact ZMod.card q
  have hF : Nat.card L.F = q ^ sl.d := by rw [Nat.card_congr sl.basis.equivFun.toEquiv, Nat.card_fun, hq, Nat.card_fin]
  have q1 : 1 ≤ q := by norm_num [q]
  rcases c with c | c
  · show Nat.card (Seat p → Fq) ≤ q ^ batchSize p.M
    rw [Nat.card_fun, hq, Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_right q1 (card_seat p)
  · show Nat.card (Keys p L) ≤ q ^ runSize p.M p.N
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun, hq, hF, ← pow_mul, ← pow_add, ← pow_add]
    refine Nat.pow_le_pow_right q1 ?_
    have := card_spot p
    rw [← Nat.card_eq_fintype_card] at this
    simp only [Nat.card_prod (Fin p.N), Nat.card_prod (Fin p.M), Nat.card_fin, runSize]
    have : sl.d * (p.N * L.ℓ) ≤ 3124 * p.N := by nlinarith
    omega
end GyreHelped.Engine.Lazy
