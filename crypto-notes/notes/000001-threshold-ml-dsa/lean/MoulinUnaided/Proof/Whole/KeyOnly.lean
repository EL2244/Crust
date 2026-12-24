import MoulinUnaided.Proof.Whole.Flat.OneFrom
import MoulinUnaided.Proof.Whole.Flat.QuTop
import MoulinUnaided.Proof.Whole.Signer.Box
import MoulinUnaided.Statement.Whole
open Moulin.Proof Moulin.Proof.Box MoulinUnaided.Engine.Shared MoulinUnaided.Layout MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.Real MoulinUnaided.Whole.Real.BothHops MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.Parts
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.CrsLayer (marks)
open Common (Gains Sends)
open Common.Hop (tools)
variable {G : Setup} {D : Finset (Fin 256)} {nb N : ℕ} {u : Gains} {B : Inner G Claim}
attribute [local irreducible] layoutOf placing Game.chance Layer.run
abbrev boxCaller (D : Finset (Fin 256)) (nb : ℕ) (B : Inner G Claim) := (ownOf D fun o m => pure (Sim.last o m)).run (boxedOf D nb B)
theorem unmet_box (ok : G.Ok) : chance D (Box.verdict Unmet) (boxedOf D nb B) ≤
    checks G + 2 * hides G + (Moulin.Proof.Box.signs G.caps).chance (boxCaller D nb B) := by
  linarith [low.hidden G _ _ _ _ _ _ _ _ _ (good D low ok) (low.covers.out G _ D nb B) (low.binds G Claim _ _ Store.ring (withTrapdoors D)).2.2.1,
    (low.simulated G _ _ _ _ _ _ ok (good D low ok)).1 _ (low.covers.out G _ D nb B), show hides G = CheckKeys.hides G _ from rfl]
variable (hv : u.Bounds (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B) (hs : Sends (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B N)
include hv hs
theorem unsigned_box (ok : G.Ok) : chance D (Box.verdict Unsigned) (boxedOf D nb B) ≤
    checks G + 2 * hides G + (Moulin.Proof.Box.signs G.caps).chance (boxCaller D nb B) +
      ((behind u N).under id (2 * (5 * N + 16))).collide 1 (1024 * (1300 * N + 4424)) (1 / 2 ^ 512) := by
  have w := low.pads G Claim
  have a := low.hidden G _ _ _ _ _ _ _ _ _ (good D low ok) (low.covers.out G _ D nb B) (low.binds G Claim _ _ Store.ring (withTrapdoors D)).2.2.2.1
  have b := (low.simulated G _ _ _ _ _ _ ok (good D low ok)).1 _ (low.covers.out G _ D nb B)
  rw [ideal_eq low (serves G).2.1 w.2.2.2.2.1] at a
  rw [ideal_eq low (serves G).1 w.2.2.2.1] at b
  have i := ideals tools low hv hs (D := D) (nb := nb)
  have c := clash_le tools _ _ _ i.1 i.2
  linarith [Box.split tools (ideal (boxedOf D nb B)), show hides G = CheckKeys.hides G _ from rfl]
theorem caller_bounds : ((behind u N).under id (131 * 1024 * (5 * N + 16))).Bounds Moulin.Proof.Box.Call.isOra (boxCaller D nb B) ∧
    Sends Moulin.Proof.Box.Call.isOra (boxCaller D nb B) (131 * 32 * (5 * N + 16)) := by
  obtain ⟨v1, s1⟩ := backs tools low hv hs (D := D) (nb := nb)
  obtain ⟨a1, a2, a3⟩ := (low.binds G Claim _ _ _ _).2.1 (fun o m => pure (Sim.last o m)) out_calls
  exact step tools (ownOf D _) (blank D, [], CheckLayer.start (([], fun _ => (∅, 0)), .init)) a1 a2 a3 v1 s1
end MoulinUnaided.Whole.Parts

namespace MoulinUnaided.Whole
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws MoulinUnaided.Whole.Real _root_.Real
open MoulinUnaided.Whole.Parts (boxCaller unmet_box unsigned_box caller_bounds coinsOf ownOf Keyed rules hides)
open Moulin.Engine (Task)
open MoulinUnaided.Whole (Places)
open MoulinUnaided.Whole.Lines (lines but)
open MoulinUnaided.Whole.Marking (onClaim)
open Common (Gains Sends)
open Common.Hop (tools)
open Common.Gains (quantum)
open Shared.Gauss (joint Tabled)
open Moulin.Proof.Chain (toOne toCore eCell)
set_option exponentiation.threshold 6000
variable {G : Setup} {l : Places} {k : Setting.Kit G} {idle : Fin 128 → Party G × Moulin.Engine.Task (eng G)} {n d h : ℕ}
theorem bound_of {α : Type} {last : α → State G → X Bool} {name ok e solved P}
    (h : BothHops.Figure l k last idle name e P) (hP : ∀ (S : Coins l k last) (F : S.T.Machine) Y, (∀ i, Common.Leaves ok (F.shadow i)) →
      (∀ x ∈ lines l, ∀ r < G.R, solved (S.behind F) x r ≤ Y) → P (S.behind F) fun _ => Part.signing G Y) :
    Bound l k last idle name ok e solved := fun S F Y c o hY => by
  have := h S F _ c (hP S F Y o hY)
  have n : (#(lines l) : ℝ) = l.val + 1 := by exact_mod_cast l.card
  simp only [Hops.Under, Setting.Under, priced, sum_const, nsmul_eq_mul] at this
  refine this.trans_eq ?_
  rw [readings, ← n, show Part.signing G Y = signer G.R Y from rfl]
  ring
theorem search_le (t : Tabled n d h) {J : ℕ} (hJ : J ≤ 2 ^ 120) : max 0 ((quantum n d h).search 2 J (1 / 2 ^ 512)) ≤ 1 / 2 ^ 290 := by
  obtain ⟨a, b, c⟩ := t
  have a' : (n : ℝ) ≤ 2 ^ 180 := by exact_mod_cast a
  have b' : (d : ℝ) ≤ 2 ^ 32 := by exact_mod_cast b
  have c' : (h : ℝ) ≤ 2 ^ 180 := by exact_mod_cast c
  have j' : (J : ℝ) ≤ 2 ^ 120 := by exact_mod_cast hJ
  have x : √(((J : ℝ) + (2 : ℕ) * h) * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 147 := sqrt_le_iff.2 ⟨by positivity,
    (mul_le_mul_of_nonneg_right (show (J : ℝ) + (2 : ℕ) * h ≤ 2 ^ 182 by push_cast; linarith [show (2 : ℝ) ^ 120 + 2 * 2 ^ 180 ≤ 2 ^ 182 by norm_num])
      (by positivity)).trans (by norm_num)⟩
  have y : √(((2 : ℕ) : ℝ) * d * n * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 148 := sqrt_le_iff.2 ⟨by positivity,
    (mul_le_mul_of_nonneg_right (show ((2 : ℕ) : ℝ) * d * n ≤ 2 * 2 ^ 32 * 2 ^ 180 by push_cast; gcongr) (by positivity)).trans (by norm_num)⟩
  refine max_le (by positivity) ((pow_le_pow_left₀ (by positivity) (add_le_add x (mul_le_mul_of_nonneg_left y zero_le_two)) 2).trans (by norm_num))
theorem fresh_le' (t : Tabled n d h) {J N : ℕ} (hJ : J ≤ 2 ^ 120) (hN : N ≤ 2 ^ 64) : let E := (quantum n d h).freshE 2 J N eCell
    0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ (quantum n d h).freshX 2 J N eCell ≤ √E := by
  obtain ⟨a, b, c⟩ := t
  have a' : (((2 : ℕ) : ℝ) * n + (J + (2 : ℕ) * h)) ≤ 2 ^ 300 := by exact_mod_cast show 2 * n + (J + 2 * h) ≤ 2 ^ 300 by omega
  have b' : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
  exact ⟨by simp only [quantum]; unfold eCell; positivity, (mul_le_mul_of_nonneg_right (mul_le_mul a' b' (by positivity) (by positivity))
    (by unfold eCell; positivity)).trans (by norm_num [eCell]), le_rfl⟩
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing
variable {New : State G → StoredShare → (m mu : Bytes) → Prop} (A : Player l k (Box.verdict New))
theorem sameAt (x r ω i) : Quantum.Same ((KeyOnly.toCoreAt G.caps ω).run ((toOne G.caps r).run (boxCaller (but x) k.nb (Real.lined idle onClaim A x))) i)
    (((Real.ahead l k _).comp (KeyOnly.programmedAt G.caps (Real.above l k _ idle onClaim forged x r) (Real.Whole l k _) ω)).run A i) := by
  have := KeyOnly.plantsAt G.caps (Real.above l k _ idle onClaim forged x r) (Real.Whole l k _) (fun rho => .inl (Real.ora l k _ (.a rho)))
    (fun _ r => (r.bind (·.1)).elim 0 (·.1.1))
    (fun rho t => ⟨_, fwd_above l k _ idle onClaim forged x r (.a rho) t, fun _ => rfl⟩) ((Real.ahead l k _).run A) ω i
  rw [tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (Real.ahead l k _)]
  simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (toFlat l k _),
    tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (apart l k.nb _ (idle x) x onClaim), tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (Real.toCoins k x),
    tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (simulator _ _),
    tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (keeping _ _),
    tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (CheckKeys.own _ _ forged)] at this
  exact this
attribute [local irreducible] Layer.run
variable {A}
theorem stock_box (hA : ∀ i, Common.Leaves Stock (A i)) (x i) : Common.Leaves KeyOnly.Stock (boxCaller (but x) k.nb (Real.lined idle onClaim A x) i) := by
  let e := Box.verdict (G := G) New
  have a := leaves_run (registering l k e) (P' := Stock) hA fun _ _ e => e
  have b := leaves_run (toKeys l k e) (P' := Stock) a fun _ _ e => e
  have y := leaves_run (toAsks l k e) (P' := Stock) b fun _ _ e => e
  have y : ∀ i, Common.Leaves Stock ((Real.ahead l k e).run A i) := ahead_run A ▸ y
  have z := leaves_run (toMat l k e) (P' := Stock) y fun _ _ e => e
  have u := leaves_run (toFlat l k e) (P' := Stock) z fun _ _ e => e
  have v := leaves_run (apart l k.nb e (idle x) x onClaim) (P' := Stock) u fun o _ h => by cases o <;> exact h
  have w := leaves_run (coinsOf (but x) k.nb) (P' := Stock) v fun _ _ e => e
  have p := leaves_run (simulator (F := coordinator (Parts.Keyed G (but x)))
    (CrsLayer.naming (but x) (eng G)) (rules G k.nb)) (P' := Stock) w fun _ _ e => e
  have q := leaves_run (keeping (Parts.Keyed G (but x)) Claim) (P' := Stock) p fun _ _ e => e
  refine leaves_run (ownOf (but x) fun o m => pure (Sim.last o m)) (P' := KeyOnly.Stock) q (fun o s h f hf => ?_) i
  cases o with
  | forged no m σ => obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hf; exact h
  | found => cases hf
attribute [local irreducible] Game.chance
theorem box_le (P : Lines.Passing) (hk : k.Ok) (z : Sizes.Sized G k) {M : ℕ} {Y : ℝ} (t : Tabled n d h) (hM : M ≤ 2 ^ 76)
    (w : Setting.own k M ≤ 2 ^ 90) (hv : ((Shared.Gauss.joint n d h).under (max · 1) 0).Bounds (Real.mark l k _) A) (hs : Sends (Real.mark l k _) A M)
    (hA : ∀ i, Common.Leaves Stock (A i)) {x} (hY : ∀ r < G.R, keyOnly idle A x r ≤ Y) :
    (Moulin.Proof.Box.signs G.caps).chance (boxCaller (but x) k.nb (Real.lined idle onClaim A x)) ≤ Part.signing G Y := by
  obtain ⟨hR, hh, hb, ho, -⟩ := z
  obtain ⟨b, s⟩ := aheads hk hv hs
  obtain ⟨⟨b', s'⟩, -⟩ := Real.lifts (Late.verdict_calls _) _ _ _ b s
  obtain ⟨b₂, s₂⟩ := flats (A := A) fitting b' s'
  obtain ⟨b₃, s₃⟩ := aparts (idle := idle) (name := onClaim) P x b₂ s₂
  obtain ⟨b₄, s₄⟩ := caller_bounds (D := but x) (nb := k.nb) b₃ s₃
  refine KeyOnly.box_num G.caps hh (show 8 * G.B ≤ 2 ^ 67 by omega) ho (stock_box hA x) b₄ s₄ (e := 1 / 2 ^ 290)
    (fun j hj => search_le t (J := j + 1 * (131 * 1024 * (5 * (24 * M + 148) + 16)) + 1 * (24 * M + 148 + 2) + 1 * (4096 * (12 * M + 74)) +
      1 * (12288 * (2 * M + 12)) + 1 * 0 + 2 * Setting.own k M + 2 * 0) (by omega))
    (fun j hj => fresh_le' t (J := j + 1 * (131 * 1024 * (5 * (24 * M + 148) + 16)) + 1 * (24 * M + 148 + 2) + 1 * (4096 * (12 * M + 74)) +
      1 * (12288 * (2 * M + 12)) + 1 * 0 + 2 * Setting.own k M + 2 * 0) (by have : j ≤ 34 * (G.N + _) + 74 := hj; omega) ho)
    fun r hr => le_of_eq_of_le ?_ (hY r hr)
  rw [keyOnly, KeyOnly.nma_same G.caps (sameAt A x r), KeyOnly.recover_same G.caps (same forged x r A)]
theorem fromKeyOnly_of (S : Lines.Splits) (P : Lines.Passing) : FromKeyOnly := fun G l k idle ok hk hi z => by
  obtain ⟨hR, hh, hb, ho, hc, hnb, hu, hk'⟩ := id z
  obtain ⟨c0, c1⟩ := Committees.Solvers.Wide.checks_le hR hh hb ho
  obtain ⟨i0, i1, -⟩ := Wide.small_terms hc hR hh hb hnb
  let Met {New} (A : Player l k (Box.verdict New)) (T : Fin 128 → ℝ) : Prop := (∀ i, Common.Leaves Stock (A i)) ∧
    ∃ Y, (∀ x ∈ lines l, ∀ r < G.R, keyOnly idle A x r ≤ Y) ∧ T = fun _ => Part.signing G Y
  let y {New} (A : Player l k (Box.verdict New)) (v : Gains) (M : ℕ) (x : Fin 128) : ℝ := checks G + 2 * Parts.hides G +
    if v.Bounds (Real.mark l k _) A ∧ Sends (Real.mark l k _) A M then (Moulin.Proof.Box.signs G.caps).chance (boxCaller (but x) k.nb (Real.lined idle onClaim A x)) else 0
  have sign {New} {A : Player l k (Box.verdict New)} {T n d h M} (p : Met A T) (t : Tabled n d h) (hM : M ≤ 2 ^ 76)
      (w : Setting.own k M ≤ 2 ^ 90) (x) (hx : x ∈ lines l) : let a := y A ((Shared.Gauss.joint n d h).under (max · 1) 0) M x
      0 ≤ a ∧ a ≤ checks G + 2 * Parts.hides G + T x ∧ 0 ≤ T x := by
    obtain ⟨hA, Y, hY, rfl⟩ := p
    have T0 : 0 ≤ Part.signing G Y := by
      rcases Nat.eq_zero_or_pos G.R with e | e
      · simp [Part.signing, e]
      · have : 0 ≤ Y := le_trans (by
          exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (KeyOnly.nma_nonneg _)) (KeyOnly.recover_nonneg _)) (by positivity))
          (hY x hx 0 e)
        unfold Part.signing; positivity
    simp only [y]
    split_ifs with c
    · exact ⟨by linarith [Hop.chance_nonneg (Moulin.Proof.Box.signs G.caps) (boxCaller (but x) k.nb (Real.lined idle onClaim A x))],
        by linarith [box_le P hk z t hM w c.1 c.2 hA (hY x hx)], T0⟩
    · exact ⟨by linarith, by linarith, T0⟩
  have met {New} (S : Coins l k (Box.verdict New)) (F : S.T.Machine) (Y) (o : ∀ i, Common.Leaves Stock (F.shadow i))
      (hY : ∀ x ∈ lines l, ∀ r < G.R, keyOnly idle (S.behind F) x r ≤ Y) : Met (S.behind F) fun _ => Part.signing G Y :=
    ⟨leaves_run (apartG ..) (leaves_run (apartG ..) o fun _ _ e => e) fun _ _ e => e, Y, hY, rfl⟩
  refine ⟨bound_of (BothHops.figure_of Real.host z (by positivity) (P := Met) (y := fun A v M x => y A v M x + twice v M k) (fun A v M b s =>
      within ok hk b s fitting P (S G l k.nb idle ok hi).2.1 (relaxes.2 G).2.1 (Late.verdict_calls _) fun x b' s' => ?_)
      fun A T n d h M p t hM w => ⟨checks G + 2 * Parts.hides G + twice ((Shared.Gauss.joint n d h).under (max · 1) 0) M k,
        by linarith [(twice_le t hM w).1, (twice_le t hM w).2], fun x hx => ?_⟩) met,
    bound_of (BothHops.figure_of Real.host z le_rfl (P := Met) (y := y) (fun A v M b s =>
      within ok hk b s fitting P (S G l k.nb idle ok hi).1 (relaxes.2 G).1 (Late.verdict_calls _) fun x _ _ => ?_)
      fun A T n d h M p t hM w => ⟨_, by linarith, sign p t hM w⟩) met⟩
  · simp only [y, if_pos (And.intro b s)]
    exact (unsigned_box b' s' ok).trans_eq (by rw [twice_eq])
  · obtain ⟨a, b, c⟩ := sign p t hM w x hx
    exact ⟨add_nonneg a (twice_le t hM w).1, by linarith, c⟩
  · simp only [y, if_pos (And.intro b s)]
    exact unmet_box ok
end MoulinUnaided.Whole
