import ExactSeeds.Robust.Witness.PointsOpenShows
import ExactSeeds.Robust.Witness.EngineRows
/-! # The controls on `x₀` at the sizes of the design -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof Open
open SeedEngine (Meets)
open Shares (Rg Seat Place Product Wire)
open Shares.Witness (products_two products_short card_K)
variable {Γ : Profile} {G : Engine Γ}

/-- An engine at the sizes of the design that meets all premises with `f` corrupt holders, admits all layouts, and checks bits in a field
of `2^256` elements. -/
structure AtSize (G : Engine Γ) : Prop where
  (fits : G.Fits) (sized : G.Sized) (corrupt : #G.corrupt = Γ.f) (admits : ∀ L, G.admits L) (bits : Fintype.card (G.K .two) = 2 ^ 256)
theorem atSize {f : ℕ} (few : f ≤ 12) : ∃ G : Engine (holders f), AtSize G := by
  let X : Recipe (holders f) :=
    { m := 8, deg := dvd_rfl, fit := by show 3 * f + 1 + (f + 1) ≤ 256; omega, most := 2 ^ 16, deep := 5, cap := 0, span := 0, blocks, levels }
  have good : X.Good := fun mode c hc => by
    dsimp only [X]
    cases c
    · rw [products_two]; cases mode <;> decide
    · rw [products_short]; cases mode <;> decide
    · exact absurd rfl hc
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (3 * f + 1)))) (n := f) (by simp; omega)
  obtain ⟨U, fits⟩ := X.fits C (holders_valid (by omega)) good hC.le
  exact ⟨X.engine C U, fits, X.sized _ _ le_rfl, hC, fun _ => trivial, card_K .two⟩
/-- A reply of the run has closed the attempt for an audit, whatever the challenges are. -/
def Refused (y : Refusal Γ) : Prop := ∃ v x, y.view = v ++ [x] ∧ ∀ e', y.req.Refuses e' v x y.a
/-- A party that has closed the attempts `l` for an audit and has audited none. -/
def waiting (l : List (Refusal Γ)) : Local Γ := ⟨[], fun _ _ => .gone, fun _ => false, fun _ => none, [], l, []⟩
/-- A request on `k` attempts of one batch and one gate, all in the first slot. -/
def onBatch (O : Finset (Fin Γ.N)) (k : ℕ) : Request Γ := ⟨[], O, (List.range k).map ((0, ·)), [(1, 0)], 0, 0⟩
/-- What a party holds on attempt `a`, with all wires in the first slot, the weights `w` and the coins `z`. -/
def seenOn (all : ∀ L, G.admits L) (w : (c : Rg) → G.Wt c) (z : (c : Rg) → ℕ → G.K c) (a : ℕ) : G.Seen :=
  ⟨(0, a), (2, a), (3, a), (1, 0), (Classical.arbitrary _, a), ⟨⟨0, 0, 0, 0, 0⟩, all _⟩, 0, [], 0, ∅, 0, w, z⟩
/-- Some coins give a row of Shift a weight other than zero. -/
theorem weight_ne (V : G.Valid) (z : G.Sized) (i : Fin 5) (x : Seat Γ.σ) : ∃ w, G.weight .short w i (.shift x) ≠ 0 := by
  by_contra! all
  have := V.weights .short (Pi.single i (Pi.single (.shift x) 1)) fun e => by simpa using congrFun₂ e i (.shift x)
  rw [funext fun w => ind_pos (sum_eq_zero fun j _ => sum_eq_zero fun y _ => ?_), mean_const,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), one_mul, z.short] at this
  · exact absurd this (by norm_num)
  · by_cases e : j = i
    · by_cases e' : y = .shift x
      · rw [e, e', all, zero_mul]
      · rw [e, Pi.single_eq_same, Pi.single_eq_of_ne e', map_zero, map_zero, mul_zero]
    · rw [Pi.single_eq_of_ne e, Pi.zero_apply, map_zero, map_zero, mul_zero]
/-- Some coin modulo `p` meets no node. -/
theorem coin_exists (z : G.Sized) : ∃ y, ¬ Meets (G.node .short) y := by
  by_contra! all
  have := (card_le_card (show univ ⊆ (range 15).image (G.node .short) from fun y _ => by
    obtain ⟨m, hm, e⟩ := all y
    exact mem_image.2 ⟨m, mem_range.2 hm, (sub_eq_zero.1 (by simpa using e)).symm⟩)).trans card_image_le
  rw [card_univ, z.short] at this
  exact absurd this (by norm_num)
/-- Values that are zero but for the vectors `a` on the low part of the second attempt. -/
def secondOnly : Dealt G := ⟨fun | .short => (fun | .a x .low .. => if x = (0, 1) then 1 else 0 | _ => 0) | _ => 0, 0⟩
theorem left_same {x : G.Test} {n : G.Sl} {p : Fin 5 × Product Γ.σ .short} (h : x.Has p.1 .short p.2 n → (x.seen p.1).name ≠ (0, 1))
    (k : x.Has p.1 .short p.2 n) : left x .short n (Dealt.values ⟨0, 0⟩) p = left x .short n secondOnly.values p := by
  obtain ⟨i, _ | ⟨⟨_ | _ | _, j⟩, m⟩⟩ := p
  exacts [rfl, congrArg (_ * G.embP ·) (if_neg (h k)).symm, rfl, rfl]
theorem left_ne {x : G.Test} {n : G.Sl} {i : Fin 5} {j} (m : Fin 24) (h : (x.seen i).name = (0, 1))
    (w : G.weight .short ((x.seen 0).wt .short) i (.shift ⟨.low, j⟩) ≠ 0) :
    left x .short n (Dealt.values ⟨0, 0⟩) (i, .inr ⟨⟨.low, j⟩, m⟩) ≠ left x .short n secondOnly.values (i, .inr ⟨⟨.low, j⟩, m⟩) := fun e =>
  haveI : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
  (zero_ne_one : (0 : ZMod 1021) ≠ 1) ((G.embP.injective (mul_left_cancel₀ w e)).trans (if_pos h))

section Views
variable (all : ∀ L, G.admits L) (w : (c : Rg) → G.Wt c) (z : (c : Rg) → ℕ → G.K c) (t₀ : Vec 6 Fq)
/-- The view of an audit on the list `l` in the round of Open. -/
def auditAtOpen (l : List (Refusal Γ)) (T : ℕ) : G.Sight :=
  ⟨.audit l, [], G.levels T .audit, 0, Classical.arbitrary _, Classical.arbitrary _, w, seenOn all w z⟩
variable {O : Finset (Fin Γ.N)} (small : #O ≤ 3 * Γ.f) (j : Fin (Γ.σ.count .low))
include small
/-- An audit among `3f` or fewer opens modulo `p` if an attempt of its list closed at the marks of its low part. -/
theorem audit_opens {y : Refusal Γ} {ys} (o : y.req.O = O) {i : Fin 5} {r a b φ k} (e : (y :: ys)[i.val]? = some ⟨r, [a, b, .marks φ], k⟩) :
    (auditAtOpen all w z (y :: ys) #O).Sends t₀ (.opened 0 : G.Elem .short) ∧
      ∀ m : Fin 24, ((auditAtOpen all w z (y :: ys) #O).folding t₀).Has i .short (.inr ⟨⟨.low, j⟩, m⟩) 0 := by
  have has (m : Fin 24) : ((auditAtOpen all w z (y :: ys) #O).folding t₀).Has i .short (.inr ⟨⟨.low, j⟩, m⟩) 0 := ⟨⟨_, e, rfl⟩, rfl⟩
  subst o
  refine ⟨⟨0, rfl, rfl, ⟨?_, nofun, i, _, (has 0).1⟩, i, _, has 0⟩, has⟩
  exact (Bool.not_eq_true' _).mpr (decide_eq_false (Nat.not_le.2 (Nat.lt_succ_of_le small)))
end Views

variable {f : ℕ} (one : 1 ≤ f) (few : f ≤ 12)
include one few
theorem open_data : ∃ (G : Engine (holders f)) (e : AtSize G) (O : Finset G.H) (j : Fin (design.count .low)) (w : (c : Rg) → G.Wt c)
    (z : (c : Rg) → ℕ → G.K c), #O = 2 * f + 1 ∧ G.weight .short (w .short) 1 (.shift ⟨.low, j⟩) ≠ 0 ∧
      ∀ i, ¬ Meets (G.node .short) (z .short i) := by
  obtain ⟨G, e⟩ := atSize few
  obtain ⟨O, -, hO⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (3 * f + 1)))) (n := 2 * f + 1) (by simp; omega)
  obtain ⟨w, hw⟩ := weight_ne e.fits.engine e.sized 1 ⟨.low, 0, (by decide : 0 < design.count .low)⟩
  obtain ⟨z, hz⟩ := coin_exists e.sized
  exact ⟨G, e, O, _, update (Classical.arbitrary _) .short w, fun | .short => fun _ => z | _ => 0, hO, by simpa using hw, fun _ => hz⟩
/-- **The premises of the control on a second audit can be met.** Among `3f + 1` holders with `1 ≤ f ≤ 12` there are an engine at the sizes of the
design and two attempts of one run among `2f + 1` that closed at marks. A party that has audited nothing may accept the list of the first and
the list of both. Views of these two audits open one slot modulo `p` under one label of `x₀`, and meet the premises on values. -/
theorem audited_twice_met : ∃ G : Engine (holders f), AtSize G ∧ ∀ t₀, ∃ (y y' : Refusal (holders f)) (u u' : G.Sight) (d d' : Dealt G)
    (p : Fin 5 × Product design .short), Refused y ∧ Refused y' ∧ #y.req.O = 2 * f + 1 ∧ (waiting [y, y']).MayAudit [y] ∧
      (waiting [y, y']).MayAudit [y, y'] ∧ u.task = .audit [y] ∧ u'.task = .audit [y, y'] ∧ (u.seen 0).name = y.name ∧
      (u'.seen 0).name = y.name ∧ (u'.seen 1).name = y'.name ∧ maskLabel t₀ u 0 = maskLabel t₀ u' 0 ∧
      TwoOpenings t₀ u u' .short 0 d d' p := by
  obtain ⟨G, e, O, j, w, z, hO, hw, hz⟩ := open_data one few
  let y (a : ℕ) : Refusal (holders f) := ⟨onBatch O 2, [.tops 0, .shifts 0, .marks 1], a⟩
  have small : #O ≤ 3 * f := by omega
  have r (a) : Refused (y a) := ⟨[.tops 0, .shifts 0], .marks 1, rfl, fun _ => ⟨fun k => by simpa using congrFun₂ k .low 0, nofun⟩⟩
  refine ⟨G, e, fun t₀ => ⟨y 0, y 1, auditAtOpen e.admits w z [y 0] #O, auditAtOpen e.admits w z [y 0, y 1] #O, ⟨0, 0⟩, secondOnly,
    (1, .inr ⟨⟨.low, j⟩, (0 : Fin 24)⟩), r 0, r 1, hO, by simp [Local.MayAudit, waiting], ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨(audit_opens e.admits w z t₀ small j rfl (i := 0) rfl).1, (audit_opens e.admits w z t₀ small j rfl (i := 1) rfl).1⟩,
    ⟨show f < #O by omega, show f < #O by omega⟩, fun i _ => hz i, fun p => left_same fun k => ?_,
    (audit_opens e.admits w z t₀ small j rfl (i := 1) rfl).2 0, left_ne 0 rfl hw⟩⟩
  · simp [Local.MayAudit, waiting, y, Refusal.name, Request.name, onBatch]
  · obtain ⟨i, p⟩ := p
    have : ∃ c x, ((auditAtOpen e.admits w z [y 0] #O).folding t₀).covers i c x := by
      rcases p with ⟨_, _⟩ | ⟨_, _⟩
      exacts [let ⟨_, _, k, _⟩ := k; ⟨_, _, k⟩, ⟨_, _, k.1⟩]
    obtain ⟨_, _, _, k, -⟩ := this
    obtain rfl : i = 0 := Fin.ext (by simpa using (List.getElem?_eq_some_iff.1 k).1)
    exact nofun
/-- **The premises of the control on the masks of check 1 can be met.** With the same engine there is a run on two attempts among `2f + 1`. The
second closes at marks, and the first opens in check 1 and closes at the count. A party may accept the list of both. The view of check 1 at
Open and a view of this audit at Open have one first attempt and two labels of `x₀`, and meet the premises on values. -/
theorem check_masks_met : ∃ G : Engine (holders f), AtSize G ∧ ∀ t₀, ∃ (y y' : Refusal (holders f)) (u u' : G.Sight) (d d' : Dealt G)
    (p : Fin 5 × Product design .short), Refused y ∧ Refused y' ∧ #y.req.O = 2 * f + 1 ∧ (waiting [y, y']).MayAudit [y, y'] ∧
      (∃ l, u.task = .run y.req l) ∧ u.view <+: y.view ∧ u'.task = .audit [y, y'] ∧ (u.seen 0).name = y.name ∧ (u'.seen 0).name = y.name ∧
      (u'.seen 1).name = y'.name ∧ (maskLabel t₀ u 0).1 = (maskLabel t₀ u' 0).1 ∧ maskLabel t₀ u 0 ≠ maskLabel t₀ u' 0 ∧ Clear t₀ u' .short ∧
      TwoOpenings t₀ u u' .short 0 d d' p := by
  obtain ⟨G, e, O, j, w, z, hO, hw, hz⟩ := open_data one few
  let r : Request (holders f) := onBatch O 2
  let φ : ℕ → PerSlot (ZMod 2) := fun a => if a = 1 then 1 else 0
  let v : List Reply := [.tops 0, .shifts 0, .marks φ, .shifts 0, .marks 0]
  let y : Refusal (holders f) := ⟨r, v ++ [.tick, .tick, .pass] ++ [.low 0], 0⟩
  let y' : Refusal (holders f) := ⟨r, [.tops 0, .shifts 0, .marks φ], 1⟩
  have small : #O ≤ 3 * f := by omega
  have full : r.full = false := decide_eq_false (Nat.not_le.2 (Nat.lt_succ_of_le small))
  have n1 : (1 : PerSlot (ZMod 2)) ≠ 0 := fun k => by simpa using congrFun₂ k .low 0
  have un : r.unmarked [φ, 0] = [0] := by simp [Request.unmarked, r, onBatch, List.range_succ, φ, n1]
  have step (e' s) : r.step e' (v ++ s) = r.tail 0 e' [0] [0] s := by simp only [v, List.cons_append, Request.step, un]; rfl
  have short : r.short = false := by simp [Request.short, full]
  have gate : [0].find? (fun g => decide (r.gateSlot g = r.slot 0)) = some 0 := by simp [r, onBatch]
  have lev (e') : r.step e' v = .levels 0 0 := by
    have := step e' []
    rw [List.append_nil] at this
    simp only [this, Request.tail, gate, short]; rfl
  let u : G.Sight := ⟨.run r [], v, G.levels #O .several, 0, Classical.arbitrary _, Classical.arbitrary _, w, seenOn e.admits w z⟩
  have clock (t₀) : u.clock t₀ = some (0, u.levels + 1) := by
    simp only [Sight.clock, show u.step t₀ = .levels 0 0 from lev _]; rfl
  have fold (t₀) : u.folding t₀ = u.test .first 0 := by rw [Sight.folding, clock]; rfl
  have has : (u.test .first 0).Has 0 .short (.inr ⟨⟨.low, j⟩, (0 : Fin 24)⟩) 0 := ⟨⟨rfl, trivial⟩, rfl⟩
  refine ⟨G, e, fun t₀ => ⟨y, y', u, auditAtOpen e.admits w z [y, y'] #O, ⟨0, 0⟩, secondOnly, (1, .inr ⟨⟨.low, j⟩, (0 : Fin 24)⟩),
    ⟨_, _, rfl, fun e' => ?_⟩, ⟨[.tops 0, .shifts 0], .marks φ, rfl, fun _ => ⟨n1, nofun⟩⟩, hO, ?_, ⟨_, rfl⟩, ⟨_, (List.append_assoc ..).symm⟩,
    rfl, rfl, rfl, rfl, by rw [maskLabel, fold]; rfl, fun k => Bool.false_ne_true (congrArg (·.2.1) k), fun i _ => hz i,
    ⟨⟨0, rfl, clock t₀, ?_⟩, (audit_opens e.admits w z t₀ small j rfl (i := 1) rfl).1⟩, ⟨show f < #O by omega, show f < #O by omega⟩,
    fun i _ => by rw [fold]; exact hz i, fun p => left_same fun _ => by rw [fold]; exact nofun,
    (audit_opens e.admits w z t₀ small j rfl (i := 1) rfl).2 0, left_ne 0 rfl hw⟩⟩
  · have a : r.step e' (v ++ [.tick, .tick, .pass]) = .low 0 0 := by simp only [step, Request.tail, gate, short]; rfl
    have shut : Shut (holders f).setting.B ((0 : ℕ → Tops) 0) (e' 0) (lift 0) := .inl ⟨0, fun k => by simpa [lift] using k.1⟩
    simp only [y, Request.Refuses, a, List.append_assoc, step, List.cons_append, List.nil_append, Request.tail, gate, short, if_pos shut]
    exact ⟨trivial, nofun⟩
  · simp [Local.MayAudit, waiting, y, y', r, Refusal.name, Request.name, onBatch]
  · rw [fold]
    exact ⟨⟨⟨(Bool.not_eq_true' _).mpr full, rfl⟩, nofun, 0, _, has.1⟩, 0, _, has⟩
end ExactSeeds.Robust.Witness.Controls
