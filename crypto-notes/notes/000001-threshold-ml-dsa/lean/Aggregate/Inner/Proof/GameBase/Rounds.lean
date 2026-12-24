import Aggregate.Inner.Proof.Verifier.Reg
import Aggregate.Inner.Statement.BoolHalf
import Aggregate.Inner.Statement.Link
import Aggregate.Inner.Statement.Machine
import Aggregate.Inner.Statement.Opening
import Aggregate.Inner.Statement.RingCheckBase
import Aggregate.Outer.Proof.Opening.Stream
/-! # Counts of rounds of the inner verifier

This module defines `Runs p m`, which says that each path of the protocol `p` that does not refuse has exactly `m`
draws and that a path that refuses has at most `m`. It also says that some map of a uniform stream of 118 words gives
each draw its distribution, and that each type of prover message has an element. The lemmas give this count for parts
of the inner verifier: the round forms of section 1, the rounds of the ring check up to the draw of phi (section 5),
the arithmetic table, the link, the Boolean half, and the sumcheck and query rounds of the opening (sections 6 to 9 of
specs/aggregate-inner-proof.md). The counts serve the bound on the number of rounds in section 11 there. -/
open Aggregate.Iop.Inner

set_option linter.unusedSectionVars false

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.InnerGame

open Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees

/-- The random source of one round: a tuple of 118 words, which is 7,552 bits. `Takes` reads the challenge of a round as a
function of a uniform such tuple. -/
abbrev Stream : Type := Fin 118 → Word

def Takes (C : Type) (μ : PMF C) : Prop :=
  ∃ take : Stream → C, (PMF.uniformOfFintype Stream).map take = μ

def Runs {S : Type} : Prot S → ℕ → Prop
  | .done none, _ => True
  | .done (some _), m => m = 0
  | .send M k, m => Nonempty M ∧ ∀ x, Runs (k x) m
  | .chal C μ k, m => Takes C μ ∧ ∃ l, m = l + 1 ∧ ∀ c, Runs (k c) l

def Bits (C : Type) (b : ℕ) : Prop := Nat.card C = 2 ^ b

theorem Bits.prod {A B : Type} {a b : ℕ} (ha : Bits A a) (hb : Bits B b) : Bits (A × B) (a + b) := by
  unfold Bits at *; rw [Nat.card_prod, ha, hb, pow_add]

theorem Bits.pi {A ι : Type} [Finite ι] {a : ℕ} (ha : Bits A a) : Bits (ι → A) (a * Nat.card ι) := by
  unfold Bits at *; rw [Nat.card_fun, ha, pow_mul]

theorem Bits.fin {A : Type} {a : ℕ} (ha : Bits A a) (n : ℕ) : Bits (Fin n → A) (a * n) := by
  simpa using ha.pi (ι := Fin n)

theorem bits_fin (b : ℕ) : Bits (Fin (2 ^ b)) b := by simp [Bits]

theorem takes {C : Type} [Fintype C] [Nonempty C] {b : ℕ} (h : Bits C b) (hb : b ≤ 7552) :
    Takes C (PMF.uniformOfFintype C) := by
  have h1 : Bits Stream (64 * 118) := (bits_fin 64).fin 118
  have h2 : Bits (C × Fin (2 ^ (7552 - b))) (b + (7552 - b)) := h.prod (bits_fin _)
  have e : b + (7552 - b) = 64 * 118 := by omega
  rw [e] at h2
  have hc : Fintype.card Stream = Fintype.card (C × Fin (2 ^ (7552 - b))) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact h1.trans h2.symm
  exact ⟨_, StreamProof.keeps_fst.comp (StreamProof.keeps_equiv (Fintype.equivOfCardEq hc))⟩

section Frame
variable {S T : Type}

theorem runs_ret (s : S) : Runs (ret s) 0 := rfl

theorem runs_send {M : Type} [Nonempty M] {k : M → Prot S} {m : ℕ} (h : ∀ x, Runs (k x) m) :
    Runs (send M k) m := ⟨inferInstance, h⟩

theorem runs_check {b : Prop} {_ : Decidable b} {k : Prot S} {m : ℕ} (h : Runs k m) :
    Runs (check b k) m := by
  unfold check; split
  · exact h
  · trivial

theorem runs_draw {C : Type} [Fintype C] [Nonempty C] {b : ℕ} (hC : Bits C b) (hb : b ≤ 7552)
    {k : C → Prot S} {m : ℕ} (h : ∀ c, Runs (k c) m) : Runs (draw C k) (m + 1) :=
  ⟨takes hC hb, m, rfl, h⟩

theorem runs_ground {C : Type} [Fintype C] [Nonempty C] {b : ℕ} (hC : Bits C b) (hb : b ≤ 7488)
    {g : ℕ} {k : C → Prot S} {m : ℕ} (h : ∀ c, Runs (k c) m) : Runs (ground g C k) (m + 1) :=
  runs_draw ((bits_fin 64).prod hC) (by omega) fun c => runs_check (h c.2)

theorem Runs.bind {q : S → Prot T} {n : ℕ} (hq : ∀ s, Runs (q s) n) :
    ∀ {p : Prot S} {m : ℕ}, Runs p m → Runs (p.bind q) (n + m)
  | .done none, _, _ => trivial
  | .done (some s), _, h => by obtain rfl : _ = 0 := h; exact hq s
  | .send _ _, _, h => ⟨h.1, fun x => Runs.bind hq (h.2 x)⟩
  | .chal _ _ _, _, ⟨h1, l, e, h2⟩ => ⟨h1, n + l, by omega, fun c => Runs.bind hq (h2 c)⟩

theorem Runs.then {p : Prot S} {m : ℕ} (h : Runs p m) {q : S → Prot T} {n : ℕ}
    (hq : ∀ s, Runs (q s) n) : Runs (p.bind q) (n + m) := Runs.bind hq h

theorem Runs.cast {p : Prot S} {m n : ℕ} (h : Runs p m) (e : m = n) : Runs p n := e ▸ h

theorem Runs.map {p : Prot S} {m : ℕ} (h : Runs p m) (f : S → T) : Runs (p.map f) m :=
  (h.then fun _ => runs_ret _).cast (by omega)

end Frame

variable {E : Type} [Field E] [Fintype E] (hE : Bits E 256)
include hE

theorem runs_one {S : Type} {k : E → Prot S} {m : ℕ} (h : ∀ c, Runs (k c) m) :
    Runs (draw E k) (m + 1) := runs_draw hE (by norm_num) h

theorem runs_two {S : Type} {k : E × E → Prot S} {m : ℕ} (h : ∀ c, Runs (k c) m) :
    Runs (draw (E × E) k) (m + 1) := runs_draw (hE.prod hE) (by norm_num) h

theorem runs_many {S : Type} {n : ℕ} (hn : n ≤ 29) {k : (Fin n → E) → Prot S} {m : ℕ}
    (h : ∀ c, Runs (k c) m) : Runs (draw (Fin n → E) k) (m + 1) :=
  runs_draw (hE.fin n) (by omega) h

theorem runs_plain (c : E) : Runs (plainRound c) 1 :=
  runs_send fun _ => runs_one hE fun _ => runs_ret _

theorem runs_poly (d : ℕ) (c : E) : Runs (polyRound d c) 1 :=
  runs_send fun _ => runs_one hE fun _ => runs_ret _

theorem runs_eq (d : ℕ) (p c : E) : Runs (eqRound d p c) 1 :=
  runs_send fun _ => runs_one hE fun _ => runs_ret _

theorem runs_diff (p c : E) : Runs (eqRoundDiff p c) 1 :=
  runs_send fun _ => runs_one hE fun _ => runs_ret _

theorem runs_end2 (c : E) : Runs (layerEnd2 c) 1 :=
  runs_send fun _ => runs_one hE fun _ => runs_check (runs_ret _)

theorem runs_end4 (c : E) : Runs (layerEnd4 c) 1 :=
  runs_send fun _ => runs_many hE (by norm_num) fun _ => runs_check (runs_ret _)

omit hE in
theorem runs_over {round : E → E → Prot (E × E)} (h : ∀ p c, Runs (round p c) 1) :
    ∀ (ks : List ℕ) (st : E × (ℕ → E)), Runs (overCoords round ks st) ks.length
  | [], _ => runs_ret _
  | _ :: ks, _ => (h _ _).then fun _ => runs_over h ks _

theorem runs_plains (n : ℕ) (c : E) : Runs (plainRounds n c) n :=
  (runs_over (fun _ c => runs_plain hE c) _ _).cast List.length_range

omit hE [Field E] [Fintype E] in
theorem length_coords {nr : ℕ} (h : 3 ≤ nr) (np : ℕ) : (layerCoords nr np).length = nr + np := by
  simp [layerCoords]; omega

theorem runs_layer {nr : ℕ} (h : 3 ≤ nr) (np a : ℕ) (st : E × (ℕ → E)) :
    Runs (layer nr np a st) (nr + np + 1) := by
  refine ((runs_over (runs_eq hE _) _ _).then (n := 1) fun o => ?_).cast
    (by rw [length_coords h]; omega)
  split
  · exact (runs_end2 hE _).map _
  · exact (runs_end4 hE _).map _

def layerRounds (nr : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: rest, np => nr + np + 1 + layerRounds nr rest (np + a)

theorem runs_layers {nr : ℕ} (h : 3 ≤ nr) : ∀ (as : List ℕ) (np : ℕ) (st : E × (ℕ → E)),
    Runs (layersFrom nr as np st) (layerRounds nr as np)
  | [], _, _ => runs_ret _
  | a :: as, np, st => ((runs_layer hE h np a st).then fun _ => runs_layers h as _ _).cast
      (by simp only [layerRounds]; omega)

theorem runs_dense {nr : ℕ} (h : 3 ≤ nr) (np ht : ℕ) (st : E × (ℕ → E)) :
    Runs (dense nr np ht st) (layerRounds nr (layers ht) np) := runs_layers hE h _ _ _

theorem runs_denseWith {nr : ℕ} (h : 3 ≤ nr) (st : E × (ℕ → E)) :
    Runs (denseWith E nr 0 5 st) (layerRounds nr (layers 5) 0) :=
  ((runs_dense hE h _ _ _).then fun _ => (runs_over (runs_eq hE _) _ _).then fun _ =>
    runs_send fun _ => runs_draw ((hE.fin 2).prod hE) (by norm_num) fun _ =>
      runs_check (runs_ret _)).cast
    (by rw [length_coords h]; simp [layers, layerRounds, List.replicate]; omega)

theorem runs_bot (nr w : ℕ) (st : E × (ℕ → E)) :
    Runs (bot nr w st) (w + 8 + 2 * (nr + w + 4) + 2) :=
  ((runs_plains hE _ _).then fun _ => runs_send fun _ => runs_check <|
    (runs_over (runs_diff hE) _ _).then fun _ => (runs_end2 hE _).then fun _ =>
    (runs_over (runs_diff hE) _ _).then fun _ => runs_send fun _ => runs_check <|
    runs_many hE (by norm_num) fun _ => runs_ret _).cast (by simp only [List.length_range]; omega)

theorem runs_bases (n : ℕ) (rb tp rt : ℕ → E) (dv : E) : Runs (XLink.bases n rb tp rt dv) (n + 3) :=
  runs_check <| ((runs_over (runs_eq hE _) _ _).then fun _ => runs_send fun _ => runs_check <|
    runs_many hE (by norm_num) fun _ => runs_send fun _ => runs_check (runs_ret _)).cast
    (by simp only [List.length_range]; omega)

theorem runs_roots (n : ℕ) (g : Inner.Group) (u pp : ℕ → E) (y P : E) : Runs (XLink.roots n g u pp y P)
    (layerRounds 10 (layers n) 6 + (n + 2 + 8 + 2 * (10 + (n + 2) + 4) + 2) + (n + 3)) :=
  ((runs_dense hE (by norm_num) _ _ _).then fun _ => (runs_bot hE _ _ _).then fun _ =>
    runs_send fun _ => runs_check ((runs_bases hE _ _ _ _ _).map _)).cast (by omega)

theorem runs_xlink (n : ℕ) (g : Inner.Group) (xi : ℕ → E) (ll nl : E) : Runs (XLink.xlink n g xi ll nl)
    (1 + layerRounds 6 (layers 5) 7 + 28 + layerRounds 10 (layers n) 6 +
      (n + 2 + 8 + 2 * (10 + (n + 2) + 4) + 2) + (n + 3)) :=
  (runs_one hE fun _ => (runs_dense hE (by norm_num) _ _ _).then fun _ => runs_send fun _ =>
    runs_check <| runs_two hE fun _ => (runs_plains hE _ _).then fun _ => runs_send fun _ =>
    runs_check ((runs_roots hE _ _ _ _ _ _).map _)).cast (by omega)

omit hE in
theorem runs_mach {round : E → Prot (E × E)} (h : ∀ c, Runs (round c) 1) (ks : List ℕ) (c : E) :
    Runs (machRounds round ks c) ks.length := runs_over (fun _ c => h c) _ _

theorem runs_cell (nr np la : ℕ) (hla : la ≤ 29) (st : E × (ℕ → E)) :
    Runs (cellLayer nr np la st) (nr + np + 1) :=
  ((runs_over (runs_eq hE _) _ _).then fun _ => runs_send fun _ => runs_check <|
    runs_many hE hla fun _ => runs_ret _).cast (by simp; omega)

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K)

theorem runs_r1 (a b : E) : Runs (M.r1 a b) (M.lr + 1) :=
  ((runs_mach (runs_poly hE _) _ _).then fun _ => runs_send fun _ =>
    runs_check (runs_ret _)).cast (by simp)

theorem runs_r2 (h : 3 ≤ M.lmc) (x : ℕ → E) (lt : E) :
    Runs (M.r2 x lt) (layerRounds (M.lmc + 1) (layers 5) 0 + M.lc + 1) :=
  runs_send fun _ => ((runs_denseWith hE (by omega) _).then fun _ =>
    (runs_mach (runs_plain hE) _ _).then fun _ => runs_send fun _ =>
    runs_check (runs_ret _)).cast (by simp only [List.length_range]; omega)

theorem runs_r3 (pc : ℕ → E) (u : E) : Runs (M.r3 pc u) (7 * (M.lc + 1) + 31 + (M.l3 + 2)) :=
  ((runs_cell hE _ _ _ (by norm_num) _).then fun _ =>
    (runs_cell hE _ _ _ (by norm_num) _).then fun _ =>
    (runs_cell hE _ _ _ (by norm_num) _).then fun _ =>
    (runs_cell hE _ _ _ (by norm_num) _).then fun _ =>
    (runs_cell hE _ _ _ (by norm_num) _).then fun _ =>
    (runs_over (runs_eq hE _) _ _).then fun _ => runs_send fun _ => runs_check <|
    runs_one hE fun _ => (runs_mach (runs_plain hE) _ _).then fun _ => runs_send fun _ =>
    runs_check <| runs_one hE fun _ => (runs_mach (runs_plain hE) _ _).then fun _ =>
    runs_send fun _ => runs_check (runs_ret _)).cast
    (by simp only [List.length_reverse, List.length_range]; omega)

theorem runs_r45 (h : M.lck = 2) (b lo c) : Runs (M.r45 (E := E) b lo c) (M.lv1 + 2) :=
  (runs_many hE (by omega) fun _ => (runs_mach (runs_plain hE) _ _).then fun _ =>
    runs_send fun _ => runs_check (runs_ret _)).cast (by simp only [List.length_range]; omega)

theorem runs_r6 (h : 3 ≤ M.lm) (η px : ℕ → E) (uv : E) : Runs (M.r6 η px uv)
    (layerRounds M.lm (layers 7) (M.cut + 1) +
      (M.cut + 4 + 8 + 2 * (M.lm + (M.cut + 4) + 4) + 2) + 1) := by
  have e : M.cut + 4 + 4 - (M.cut + 1) = 7 := by omega
  refine (((runs_dense hE h _ _ _).then fun _ => runs_bot hE _ _ _).then fun _ => runs_check <|
    runs_send fun _ => runs_one hE fun _ => runs_check (runs_ret _)).cast ?_
  rw [e]; omega

attribute [local irreducible] Rm.r6

variable [Algebra K E]

theorem runs_r7 (a b c : E) : Runs (M.r7 a b c) M.n :=
  runs_check <| ((runs_mach (runs_poly hE _) _ _).then fun _ => runs_send fun _ =>
    runs_check (runs_ret _)).cast (by simp)

theorem runs_machine_of {xlink : (ℕ → E) → E → E → Prot (LinkOut E)} {x a b c d : ℕ}
    (hx : ∀ u v w, Runs (xlink u v w) x) (h2 : ∀ (u : ℕ → E) v, Runs (M.r2 u v) a)
    (h3 : ∀ (u : ℕ → E) v, Runs (M.r3 u v) b) (h4 : ∀ u v w, Runs (M.r45 (E := E) u v w) c)
    (h6 : ∀ (u v : ℕ → E) w, Runs (M.r6 u v w) d) (t : Items K) :
    Runs (M.machine xlink t) (1 + (M.lr + 1) + x + a + b + c + d + M.n) := by
  unfold Rm.machine
  refine Runs.cast (runs_ground (m := M.n + d + c + b + a + x + (M.lr + 1)) (hE.fin 14)
    (by norm_num) fun dr => runs_check ?_) (by omega)
  refine Runs.then (runs_r1 hE M _ _) fun _ => ?_
  refine Runs.then (hx _ _ _) fun _ => ?_
  refine Runs.then (h2 _ _) fun _ => ?_
  refine Runs.then (h3 _ _) fun _ => ?_
  refine Runs.then (h4 _ _ _) fun _ => ?_
  refine Runs.then (h6 _ _ _) fun _ => ?_
  exact Runs.cast (Runs.then (runs_r7 hE M _ _ _) fun _ => runs_ret _) (Nat.zero_add _)

theorem runs_machine (h1 : 3 ≤ M.lm) (h2 : 3 ≤ M.lmc) (h3 : M.lck = 2)
    {xlink : (ℕ → E) → E → E → Prot (LinkOut E)} {x : ℕ} (hx : ∀ a b c, Runs (xlink a b c) x)
    (t : Items K) : Runs (M.machine xlink t)
    (1 + (M.lr + 1) + x + (layerRounds (M.lmc + 1) (layers 5) 0 + M.lc + 1) +
      (7 * (M.lc + 1) + 31 + (M.l3 + 2)) + (M.lv1 + 2) +
      (layerRounds M.lm (layers 7) (M.cut + 1) +
        (M.cut + 4 + 8 + 2 * (M.lm + (M.cut + 4) + 4) + 2) + 1) + M.n) := by
  have := runs_machine_of hE M hx (runs_r2 hE M h2) (runs_r3 hE M) (runs_r45 hE M h3)
    (runs_r6 hE M h1) t
  with_reducible exact this

theorem runs_bool {A σ : Type} [Nonempty A] (step : ℕ → σ → A → E → σ) :
    ∀ (ks : List ℕ) (st : σ × (ℕ → E)), Runs (boolRounds step ks st) ks.length
  | [], _ => runs_ret _
  | _ :: ks, _ => runs_send fun _ => runs_draw hE (by norm_num) fun _ => runs_bool step ks _

omit [Algebra (ZMod 2) K] in
theorem runs_closing (B : Bool8 K E) (n lr0 : ℕ) (l₀ l₁ : Link E) (p1w : ℕ → E) (z : E)
    (rt zo zt zy : ℕ → E) (f : Fin 4 → E) (cb : E) (moved : Fin 3 → E) :
    Runs (B.closing n lr0 l₀ l₁ p1w z rt zo zt zy f cb moved) 41 :=
  (runs_many hE (by norm_num) fun _ => (runs_bool hE _ _ _).then fun _ => runs_send fun _ =>
    runs_check <| (runs_bool hE _ _ _).then fun _ => runs_send fun _ => runs_check <|
    runs_one hE fun _ => runs_ret _).cast (by simp)

omit [Algebra (ZMod 2) K] in
theorem runs_boolean (B : Bool8 K E) {n : ℕ} (hn : n ≤ 12) (lr0 : ℕ) (l₀ l₁ : Link E) (p : ℕ → E)
    (v : E) : Runs (B.boolean n lr0 l₀ l₁ p v) (n + 56) :=
  (runs_many hE (by omega) fun _ => runs_send fun _ =>
    runs_draw (hE.prod (hE.fin 3)) (by norm_num) fun _ => (runs_bool hE _ _ _).then fun _ =>
    runs_send fun _ => runs_check <| (runs_bool hE _ _ _).then fun _ =>
    (runs_bool hE _ _ _).then fun _ => runs_send fun _ => runs_check <|
    runs_closing hE B _ _ _ _ _ _ _ _ _ _ _ _ _).cast
    (by simp only [List.length_reverse, List.length_range]; omega)

theorem runs_link1 (β : Module.Basis (Fin 64) (ZMod 2) K) (l : Decode.InnerStmt) :
    Runs (link1 (E := E) β l) 1 := runs_one hE fun _ => runs_ret _

theorem runs_queries {S : Type} (g : ℕ) {t : ℕ} (ht : t ≤ 300) {k : (ℕ → ℕ) → E → Prot S} {n : ℕ}
    (hk : ∀ a b, Runs (k a b) n) : Runs (Open.queries g t k) (n + 1) :=
  runs_ground (((bits_fin 21).fin t).prod hE) (by omega) fun _ => hk _ _

omit hE [Field E] [Fintype E] [Algebra K E] in
theorem runs_roundsTree [Fintype K] (hK : Bits K 64) (g a b : ℕ) :
    ∀ (k : ℕ) (s : Rounds K), Runs (roundsTree g a b k s) k
  | 0, _ => runs_ret _
  | k + 1, _ => runs_send fun _ => runs_ground (hK.fin 9) (by norm_num) fun _ =>
      runs_roundsTree hK g a b k _

omit hE [Field E] [Fintype E] [Algebra K E] in
theorem runs_frontA [Fintype K] (hK : Bits K 64) (p : FrontPins) (hn : p.n ≤ 12) :
    Runs (frontA (K := K) p) (p.n + 3) :=
  (runs_ground ((hK.fin 9).prod ((hK.fin 9).fin p.n)) (by omega) fun _ => runs_send fun _ =>
    runs_ground (hK.fin 9) (by norm_num) fun _ => (runs_roundsTree hK _ _ _ _ _).then fun _ =>
    runs_send fun _ => runs_ground (hK.fin 9) (by norm_num) fun _ => runs_ret _).cast (by omega)

omit hE in
theorem card_query {t c : ℕ} (h : t < 2 ^ (c + 1)) : Nat.card (Query t c) = t := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range fun f => if t.testBit f then 2 ^ f else 0]
  exact sum_set_bits _ _ h

end Aggregate.Iop.InnerGame
