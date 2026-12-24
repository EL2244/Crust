import OutsideTables.Proof.Engine.Over.Basic
import OutsideTables.Proof.Wire.Grid
import MoulinTables.Proof.Engine.CollectMatch

/-! # What a helper learns at a pass is what the named points, the values and the tables give -/
noncomputable section
namespace OutsideTables.Run.Over.Hand
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinTables (Name Item Row Fp)
open MoulinTables.Run.Over.Collect (map_fill map_inverse)

/-! ## The hand-off reads the key and the items of its batch -/
section Congr
variable {p : Profile} {R : Rings p} {m m' : Mine R} {b : Name} {x : Order p}
/-- Two families of points agree on the key and on the items of the batch. -/
structure Same (m m' : Mine R) (b : Name) (x : Order p) : Prop where
  key : m.toKeyPart = m'.toKeyPart
  attempts : ∀ i < x.attempts, m.x₁ (nameOf b i) = m'.x₁ (nameOf b i) ∧ m.x₂ (nameOf b i) = m'.x₂ (nameOf b i) ∧
    m.second (nameOf b i) = m'.second (nameOf b i)
  kits : ∀ i < x.kits, m.wiresP (nameOf b i) = m'.wiresP (nameOf b i) ∧ m.wires2 (nameOf b i) = m'.wires2 (nameOf b i) ∧
    m.bit (nameOf b i) = m'.bit (nameOf b i)
theorem rows_attempt (k : m.toKeyPart = m'.toKeyPart) {n} (e : m.second n = m'.second n) : m.rows 0 (.attempt n) = m'.rows 0 (.attempt n) := by
  have v : m.vectors 0 (.attempt n) = m'.vectors 0 (.attempt n) := by
    funext _ _; simp only [Mine.vectors, k, e]
  funext a S r _; simp only [Mine.rows, Mine.packed, v]
theorem rows_kits (h : Same m m' b x) (t) : m.rows x.kits (.kits b t) = m'.rows x.kits (.kits b t) := by
  have v : m.vectors x.kits (.kits b t) = m'.vectors x.kits (.kits b t) := by
    funext k s
    have e : (if R.κ * t + s < x.kits then (m.wiresP (nameOf b (R.κ * t + s)), m.wires2 (nameOf b (R.κ * t + s)), m.bit (nameOf b (R.κ * t + s))) else 0) =
        if R.κ * t + s < x.kits then (m'.wiresP (nameOf b (R.κ * t + s)), m'.wires2 (nameOf b (R.κ * t + s)), m'.bit (nameOf b (R.κ * t + s))) else 0 :=
      ite_congr rfl (fun c => by rw [(h.kits _ c).1, (h.kits _ c).2.1, (h.kits _ c).2.2]) fun _ => rfl
    simp only [Mine.vectors, h.key, e]
  funext a S r _; simp only [Mine.rows, Mine.packed, v]
theorem hand_congr {Q : Type} {A : Q → Type} (C : Finset p.Helper) (Cs : Finset p.Holder) (h : Same m m' b x) {ν ν' : Named R}
    (t : ν.token = ν'.token) (s : ν.seed = ν'.seed) (M : Mat) (a : p.Helper) {y y' : Name → PMF Pair} (e : ∀ i < x.attempts, y (nameOf b i) = y' (nameOf b i)) :
    (hand C Cs m ν M a y b x : With R Q A _) = hand C Cs m' ν' M a y' b x := by
  have g₁ : gift (Q := Q) (A := A) C Cs m ν = gift C Cs m ν' := by cases ν; cases ν'; cases t; rfl
  have g₂ : sealing (Q := Q) (A := A) Cs ν = sealing Cs ν' := by cases ν; cases ν'; cases s; rfl
  have g : (fun i : Fin p.most => if i < x.attempts then (do gift C Cs m ν M a x.signers (nameOf b i) (← sample (y (nameOf b i))) : With R Q A _) else pure 0) =
      fun i : Fin p.most => if i < x.attempts then (do gift C Cs m' ν' M a x.signers (nameOf b i) (← sample (y' (nameOf b i)))) else pure 0 :=
    funext fun i => ite_congr rfl (fun c => by rw [g₁]; simp only [gift, e _ c, rows_attempt h.key (h.attempts _ c).2.2]) fun _ => rfl
  simp only [hand, g, rows_kits h, g₂]
theorem weights_one {H S V : Type} [DecidableEq H] [CommRing S] [AddCommMonoid V] [One V] (π : Points H S) {a : S} (h : π.Slot a) (pr : S →+ V) (one : pr 1 = 1)
    {C C' O : Finset H} (hC : C ⊆ C') (hO : #C' < #O) : ∑ j ∈ O \ C, pr (π.weight a O j * π.phi a C' (π.x j)) = 1 := by
  have e := (Points.Shares.phi π a a Set.univ C').interpolate (P := O) (Set.subset_univ _) hO
  rw [Points.phi_slot h] at e
  rw [← map_sum, sum_subset sdiff_subset fun j hj n => by rw [Points.phi_mem π a (hC (by simpa [hj] using n)), mul_zero], e, one]
theorem split_sums {ε ε'} (hp : p.Ok) (hR : R.Ok ε ε') {C C' : Finset p.Helper} (hC : C ⊆ C') (hf : #C' = p.h) (ν : Named R) (n : Name) :
    (ν.split C' n).Sums C n := by
  obtain ⟨-, -, t₁, t₂⟩ := hp.base.sizes
  exact ⟨fun i => weights_one _ (hR.apart.2.2.2.1 _) _ hR.one.1 hC (hf.trans_lt ((Nat.lt_of_succ_le t₁).trans_eq ((hp.base.panels n).1 i).symm)),
    fun i => weights_one _ (hR.apart.2.2.2.2 _) _ hR.one.2 hC (hf.trans_lt ((Nat.lt_of_succ_le t₂).trans_eq ((hp.base.panels n).2 i).symm))⟩
end Congr

variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h}
theorem wire_draw (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : (F.setting C C').Replies) (s : Slot F.R) (k : Sort')
    (g : F.Sources → (F.kind k).V) : P.wire (draw s k g) none h e = ∑ U, (F.kind k).up (g (h.t U).1) := by
  simp [Program.wire, draw, MoulinCores.Run.drawn, Wire.drawn, Wire.family, Wire.seeds, Points.at, MoulinCores.Run.val]
/-- Filling over the residues modulo `P` is filling in `L`. -/
theorem fill_up (s : Slot F.R) (B : Finset p.Helper) (v : F.R.L) (y : p.Helper → F.R.L) (a : p.Helper) :
    F.R.gridP.fill s B v y a = F.ptsL.fill (algebraMap Fp _ (F.R.gridP.slots.x s)) B v y a := by
  have e (c : Fp) (z : p.Helper → Fp) := map_fill (algebraMap Fp F.R.L) F.R.gridP.pts F.ptsL (fun _ => rfl) (F.apart.1 s) rfl B c z a
  have := Grid.fill_ring (G := ⟨F.ptsL, ⟨fun s => algebraMap Fp _ (F.R.gridP.slots.x s), fun s t h => by
    simpa using (F.R.gridP.slots.apart s t h).map (algebraMap Fp F.R.L)⟩⟩) s B v y a
  rw [← this]
  simp only [Grid.fill, smul_eq_mul]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun l _ => ?_)
  · rw [Algebra.smul_def, e, map_one]; simp only [Pi.zero_apply, map_zero]; rfl
  · rw [Algebra.smul_def, e, map_zero]; refine congrArg (fun z => F.ptsL.fill _ B 0 z a * y l) (funext fun j => ?_)
    by_cases h : j = l <;> simp [h]

variable {X : F.Rules C C'} {ε ε' : ℝ} {s : Pair} {o : F.Order} {B : (F.setting C C').Record}
  {t : F.Streams} {rid d : F.Dg} {j : p.Helper} {got} {y : (F.setting C C').Outs}
/-- The point that a pass gives for an output. -/
theorem held_of (req : B.req.prog = o.program (X.layout o)) {k : Sort'} {n : F.Made k} {u} (hu : o.out k n = some u) :
    (((B.result t () rid j d got y).held k n).map (·.point)).getD 0 = (F.kind k).pts.fill ((F.kind k).slot u.wire.slot) C'.1
      ((o.program (X.layout o)).wire u.wire none (B.hand t) ((o.program (X.layout o)).run (B.hand t) (B.privs ()) B.named B.stage)) (y k n) j := by
  have e : (o.program (X.layout o)).out k n = some u := hu
  simp only [Record.result, Record.run, req, e, Option.map_some, Option.getD_some]
  rfl
theorem beyond_item {β : Type} [Zero β] (g : Fin p.most → β) (a : Fin p.most) : beyond g a = g a := dif_pos a.2
theorem fill_pi {H σ S V ι : Type} [CommRing S] [AddCommGroup V] [Module S V] (G : Grid H σ S) (s B) (v : ι → V) (y : H → ι → V) (a i) :
    G.fill s B v y a i = G.fill s B (v i) (y · i) a := G.map_fill (LinearMap.proj i) s B v y a
theorem fill_fst {H σ S V W : Type} [CommRing S] [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W] (G : Grid H σ S) (s B) (v : V × W)
    (y : H → V × W) (a) : (G.fill s B v y a).1 = G.fill s B v.1 (y · |>.1) a := G.map_fill (LinearMap.fst S V W) s B v y a
theorem fill_snd {H σ S V W : Type} [CommRing S] [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W] (G : Grid H σ S) (s B) (v : V × W)
    (y : H → V × W) (a) : (G.fill s B v y a).2 = G.fill s B v.2 (y · |>.2) a := G.map_fill (LinearMap.snd S V W) s B v y a

/-- **The points of a pass.** -/
theorem same_learn (vo : ValuesOut) (G : Given X ε ε') (req : B.req.prog = o.program (X.layout o)) (fits : o.toOrder.Fits) {key : Key}
    (fair : Fair key.2 (B.hand t)) (deep : F.depth ≤ B.stage) {V : Vault p} {gk : F.Index → GuardP F.R × Guard2 F.R}
    (hV : ∀ a, V.items.nonces (item rid a) = nonceOf C' t key.2 (V.items.nonces (item rid a)).mask a ∧ V.items.kits (item rid a) = kitOf C' t a ∧
      Keys t a (gk a)) {z : p.Helper → Mine F.R} (hz : ∀ l, { z l with toKeyPart := {} } = learn fun k o => y k o l) (lock : F.R.L × F.R.K)
    {k : KeyPart F.R} (hk : k = ((truth key V lock fun n => beyond gk n.unpair.2).fill C'.1 (fun n => F.nonceSlot n.unpair.2) z j).toKeyPart) :
    Same { learn fun s n => (((B.result t () rid j d got y).held s n).map (·.point)).getD 0 with toKeyPart := k }
      ((truth key V lock fun n => beyond gk n.unpair.2).fill C'.1 (fun n => F.nonceSlot n.unpair.2) z j) (F.number rid) o.toOrder := by
  have few : p.seeds + 1 = Fintype.card (Sets p.Helper p.h) := by rw [G.frame.seeds, Fintype.card_finset_len, Fintype.card_fin]
  have vo (a) := vo p F C C' (X.layout o) o key.2 (B.hand t) (B.privs ()) B.named B.stage G.frame few (fun _ => fair) deep a
  have z₁ (l) : (z l).x₁ = _ := congrArg (·.x₁) (hz l)
  have z₂ (l) : (z l).x₂ = _ := congrArg (·.x₂) (hz l)
  have z₃ (l) : (z l).second = _ := congrArg (·.second) (hz l)
  have z₄ (l) : (z l).wiresP = _ := congrArg (·.wiresP) (hz l)
  have z₅ (l) : (z l).wires2 = _ := congrArg (·.wires2) (hz l)
  have z₆ (l) : (z l).bit = _ := congrArg (·.bit) (hz l)
  refine ⟨hk, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a : F.Index, a.val = i := ⟨⟨i, hi.trans_le fits.2.1⟩, rfl⟩
    obtain ⟨v₁, v₂, v₃⟩ := (vo a).1 hi
    have n := (hV a).1
    simp only [Mine.fill, truth, z₁, z₂, z₃, learn, beyond_item, Nat.unpair_pair]
    refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun c => ?_⟩
    · rw [held_of req (k := .ring 16) (n := (a, .inl i)) (if_pos ⟨hi, rfl⟩), fill_pi, Grid.fill_ring, n]
      exact (map_fill F.down₁ _ _ G.frame.down₁.1 (F.words.isSlot _) (G.frame.down₁.2.1 _) _ _ _ _).trans (congrArg (F.R.grid₁.pts.fill _ _ · _ j) (v₁ i))
    · rw [held_of req (k := .ring 15) (n := (a, .inr i)) (if_pos ⟨hi, rfl⟩), fill_pi, Grid.fill_ring, n]
      exact (map_fill F.down₂ _ _ G.frame.down₂.1 (F.words.isSlot _) (G.frame.down₂.2.1 _) _ _ _ _).trans (congrArg (F.R.grid₂.pts.fill _ _ · _ j) (v₂ i))
    · rw [held_of req (k := .wide) (n := (a, some c)) (if_pos hi), Grid.fill_ring, n]
      exact congrArg (F.R.gridP.pts.fill _ _ · _ j) (v₃ c _ (if_pos hi))
  · obtain ⟨a, rfl⟩ : ∃ a : F.Index, a.val = i := ⟨⟨i, hi.trans_le fits.2.2.1⟩, rfl⟩
    obtain ⟨v₁, v₂⟩ := (vo a).2 hi
    obtain ⟨-, n, keys⟩ := hV a
    have hg (x) : (((B.result t () rid j d got y).held .guard (a, x)).map (·.point)).getD 0 =
        F.R.gridP.fill (slotOf a) C'.1 (guardAt (gk a).1 x) (fun l => y .guard (a, x) l) j := by
      rw [held_of req (k := .guard) (n := (a, x)) (if_pos hi), fill_up, wire_draw, ← (keys x).1]; rfl
    have hK (x) : (((B.result t () rid j d got y).held .key (a, x)).map (·.point)).getD 0 =
        F.R.gridK.fill (slotOf a) C'.1 (keyAt (gk a).2 x) (fun l => y .key (a, x) l) j := by
      rw [held_of req (k := .key) (n := (a, x)) (if_pos hi), Grid.fill_ring, wire_draw, ← (keys x).2]; rfl
    simp only [Mine.fill, truth, z₄, z₅, z₆, learn, beyond_item, Nat.unpair_pair, hg, hK]
    refine ⟨Prod.ext ?_ (Prod.ext ?_ (funext fun u => Prod.ext ?_ ?_)), Prod.ext ?_ (funext fun u => funext fun b => ?_), funext fun b => ?_⟩
    · rw [fill_fst, held_of req (k := .wide) (n := (a, none)) (if_pos hi), Grid.fill_ring, n]
      exact congrArg (F.R.gridP.pts.fill _ _ · _ j) (v₁ _ (if_pos hi))
    · rw [fill_snd, fill_fst]; rfl
    · rw [fill_snd, fill_snd, fill_pi, fill_fst]; rfl
    · rw [fill_snd, fill_snd, fill_pi, fill_snd]; rfl
    · rw [fill_fst]; rfl
    · rw [fill_snd, fill_pi, fill_pi]; rfl
    · rw [held_of req (k := .bit) (n := (a, b)) (if_pos hi), fill_pi, Grid.fill_ring, n]
      exact (map_fill F.embE _ _ F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) _ _ _ _).trans (congrArg (F.R.gridK.pts.fill _ _ · _ j) (v₂ b _ (if_pos hi)))

end OutsideTables.Run.Over.Hand
