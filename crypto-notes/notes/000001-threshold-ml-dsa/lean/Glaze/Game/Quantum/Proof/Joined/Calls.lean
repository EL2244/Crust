import Glaze.Game.Quantum.Proof.Joined.Lifted
import MoulinUnaided.Proof.EngineWire.WholeHost
/-! # The join with the engine: the classical calls of the engine's solvers -/
noncomputable section
namespace Glaze.Game.Quantum.Joining
open Common hiding Vec
open Common.Threshold Common.Hop Function Classical _root_.Quantum OnEngine
open Moulin.Engine (Setup Face After Crs Top Mid Mode inTop)
open MoulinUnaided.EngineWire (Suite naming wire compiling)
open MoulinUnaided.EngineWire.Join (netMark calls_wire calls_compiling)
open MoulinUnaided.Engine.Shared (Naming under trapdoors)
open MoulinUnaided.Joined (Cnt cnt_mode cnt_real ofCoins_bind')
open MoulinUnaided.JoinedReal (cnt_trapdoors)
open OnWire (limits)
open Sess (Costs Pays)
open Sessions (Paid.Flat Paid.Fund Paid.price Paid.Solvent)
open Sessions.Paid (pays_add pays_via costs_via costs_right costs_bind_of_pays)

section
variable {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem costs_zero {o : Q → Bool} {c : Q → ℕ} {p : Prog Q R α} (h : Law.Calls o p 0) (e : ∀ x, o x = false → c x = 0) : Costs c p 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have z : o x = false := by have := h.1; cases e : o x <;> simp_all
    exact ⟨(e x z).le, fun r => by rw [e x z]; exact ih r (by simpa using h.2 r)⟩
theorem pays_by {c : Q → ℕ} {c' : Q' → ℕ} {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, Costs c' (g x) (c x)) {p : Prog Q R α} {n k : ℕ}
    {T : α → ℕ → Prop} (up : ∀ a m m', T a m → m ≤ m' → T a m') (h : Pays c p n T) (le : n ≤ k) : Pays c' (p.via g) k T := by
  induction p generalizing n k with
  | ret a => exact up _ _ _ h le
  | draw l f ih => exact fun b hb => ih b (h b hb) le
  | ask x f ih => exact Pays.cost_bind (b := n - c x) (hg x) (by have := h.1; omega) fun r m e => ih r (h.2 r) e
/-- A layer with a budget, above a layer that needs none. -/
theorem fund_flat {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {c : Q' → ℕ} {c' : Q'' → ℕ} {w : Q → ℕ} {p a : ℕ} {T}
    (u : Paid.Fund L c p w T a) (v : Paid.Flat L' c' p c 0) : Paid.Fund (L.comp L') c' p w (fun s => T s.1) a := by
  have inner (y s) : Costs (Paid.price c' p) (L'.inner L.V y s) (Paid.price c p y) := by
    rcases y with x | z
    exacts [costs_right (v.host x s), ⟨le_rfl, fun _ => trivial⟩]
  refine ⟨fun i => Pays.free_bind (costs_right (v.first i)) fun y m le => Pays.map ((Pays.serve_costs inner (u.first y.1) le _).imp ?_),
    ⟨fun s => u.host.up s.1, fun x s m t => Pays.map ((Pays.serve_costs inner (u.host.pays x s.1 m t) le_rfl _).imp ?_)⟩,
    fun r s m t => ((u.last r s.1 m t).serve inner _).bind_free fun y => costs_right (v.last ..)⟩
  all_goals exact fun _ _ ⟨_, le, t⟩ => u.host.up _ _ _ t le
end

section
variable {G : Setup} {F : Face G} (Φ : Suite G) {α : Type} (c : F.Q → ℕ)
/-- The weight `c` on the calls of the later game, read at each level. -/
def topCost : Top F → ℕ | .base y => c y | _ => 0
def netCost : Moulin.Engine.Move F → ℕ | .base y => c y | _ => 0
def opCost' : MoulinUnaided.EngineWire.Op F ⊕ MoulinUnaided.EngineWire.Prim Φ → ℕ | .inl (.base y) => c y | _ => 0
def wireCost : MoulinUnaided.EngineWire.Move F Φ → ℕ | .base y => c y | _ => 0
def costly : Top F → Bool | .base y => decide (c y ≠ 0) | _ => false
variable {c}
theorem costs_top {β : Type} {p : Mid F β} (h : Cnt (costly c) p 0) : Costs (topCost c) (ofCoins p) 0 :=
  costs_zero h fun x e => by cases x <;> simp_all [costly, topCost]
theorem costs_wire (W x w) : Costs (opCost' Φ c) (wire limits W x w) (wireCost Φ c x) := by
  have := (calls_wire (b := fun y => decide (c y ≠ 0)) (t := false) limits W x w).law
  cases x
  case base y => exact ⟨le_rfl, fun _ => trivial⟩
  all_goals exact costs_zero this fun y e => by rcases y with (_ | _ | _ | _ | _) | _ <;> first | rfl | simpa [MoulinUnaided.EngineWire.Join.mark, opCost'] using e
theorem costs_compiling (S x z) : Costs (netCost c) (compiling (Γ := Φ) limits S x z) (opCost' Φ c x) := by
  have := (calls_compiling (b := fun y => decide (c y ≠ 0)) (t := false) limits S x z).law
  have zero (e : (MoulinUnaided.EngineWire.Join.mark (fun y => decide (c y ≠ 0)) false x).toNat = 0) : Costs (netCost c) (compiling (Γ := Φ) limits S x z) 0 :=
    costs_zero (by rwa [e] at this) fun y e => by cases y <;> first | rfl | simpa [netMark, netCost] using e
  rcases x with (y | _ | _ | _ | _) | (_ | _ | _ | _ | (_ | _ | _ | _) | _)
  · exact ⟨le_rfl, fun _ => trivial⟩
  all_goals exact zero rfl
theorem flat_compiled (p : ℕ) : Paid.Flat (plain (compiler (α := α) Φ)) (netCost c) p (wireCost Φ c) 0 :=
  flat_plain (fun _ => trivial) (fun _ _ => Costs.map (Costs.serve (costs_compiling Φ _) (costs_wire ..) _)) fun _ _ => trivial
/-- The later game starts with the budget `a`, pays for each call from its weight and the budget, and judges within it. -/
structure Backed (K : After F α) (c : F.Q → ℕ) (T : K.σ → ℕ → Prop) (a : ℕ) : Prop where
  first : Pays (fun _ => 1) K.init a fun y => T y.2
  around : Paid.Solvent (fun _ => 1) K.around (topCost c) T
  last : ∀ f s m, T s m → Costs (fun _ => 1) (K.last f s) m
/-- The mode passes a session by calls that weigh nothing. -/
def Light (c : F.Q → ℕ) (μ : Mode F) : Prop := ∀ w i a v, Cnt (costly c) (μ.pass w i a v) 0
variable (ρ : Moulin.Engine.Rules G) (box : ∀ v x, Cnt (costly c) (inTop F (F.box v x)) 0)
theorem light_real : Light c (MoulinUnaided.Engine.Shared.real ρ) := fun w i a v => cnt_real (fun _ _ => rfl) ρ _ w i a v
include box
theorem light_hybrid (S π i own back) : Light c (MoulinUnaided.Engine.Shared.hybrid ρ S π i own back) := fun w j a v => by
  show Cnt _ ((if _ then _ else _ : F.W → _) v) 0
  split
  · unfold Moulin.Engine.World.finalCall
    split
    · split
      exacts [box _ _, trivial]
    · trivial
  · exact light_real ρ w j a v
theorem costs_answer (S) {μ : Mode F} (l : Light c μ) (x w) : Costs (topCost c) (ofCoins (MoulinUnaided.Engine.Shared.answer ρ S μ x w)) (netCost c x) := by
  have mode (s) (x : Moulin.Engine.Move F) (hx : ∀ y, x ≠ .base y) := costs_top
    (cnt_mode (e := costly c) (fun _ _ => rfl) (fun _ _ => box _ _) ρ s l x (fun y h => absurd h (hx y)) w)
  cases x with
  | base y => simp only [MoulinUnaided.Engine.Shared.answer, Moulin.Engine.answer]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  | coin e d => simp only [MoulinUnaided.Engine.Shared.answer]; split_ifs; exacts [trivial, mode _ _ nofun]
  | start j t => exact mode (S t) (.start j t) nofun
  | audit k => exact mode MoulinUnaided.Engine.Shared.noStr (.audit k) nofun
  | look => exact mode MoulinUnaided.Engine.Shared.noStr .look nofun
  | pass k v => exact mode MoulinUnaided.Engine.Shared.noStr (.pass k v) nofun
  | reply k r h o => exact mode MoulinUnaided.Engine.Shared.noStr (.reply k r h o) nofun
variable {K : After F α} {T : K.σ → ℕ → Prop} {a : ℕ} (u : Backed K c T a)
include u
attribute [local irreducible] trapdoors MoulinUnaided.Engine.Shared.answer Light in
theorem fund_under (N : Naming G) {ι β : Type} (pre : ι → Moulin.Engine.M β) {post : β → Mid F (Crs N.N × Mode F)} (accept)
    (hp : ∀ b, ∃ f : Moulin.Engine.Trapdoor N.N → Crs N.N × Mode F, post b = (trapdoors N >>= fun π => pure (f π)) ∧ ∀ π, Light c (f π).2) :
    Paid.Fund (under N ρ K pre post accept) (fun _ => 0) 1 (netCost c) (fun s m => Light c s.1.2 ∧ T s.2.2 m) a := by
  have low {γ : Type} {p : Prog K.Z K.V γ} {n} {P : γ → ℕ → Prop} (up : ∀ a m m', P a m → m ≤ m' → P a m') (h : Pays (fun _ => 1) p n P) :
      Pays (Paid.price (fun _ => 0) 1) (lower p) n P := pays_by (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) up h le_rfl
  have up := u.around.up
  refine ⟨fun i => low (fun y _ _ t le => ⟨t.1, up _ _ _ t.2 le⟩) ?_, ⟨fun s _ _ t le => ⟨t.1, up _ _ _ t.2 le⟩, fun x s m t =>
    low (fun y _ _ t le => ⟨t.1, up _ _ _ t.2 le⟩) (Pays.map ((u.around.serve (costs_answer ρ box _ t.1 x _) t.2).imp fun _ _ e => ⟨t.1, e⟩))⟩,
    fun f s m t => (low (P := fun _ _ => True) (fun _ _ _ _ _ => trivial)
      ((Pays.of_costs (b := 0) (Costs.map (u.last f _ m t.2)) le_rfl).imp fun _ _ _ => trivial)).costs⟩
  refine Pays.free_bind ((Costs.free _).via fun | .hash _ => trivial | .gauss .. | .pick _ => fun _ _ => trivial) fun b m le => ?_
  have := pays_add u.first (m - a)
  rw [Nat.add_sub_cancel' le] at this
  refine this.bind ?_
  rintro y _ ⟨m', t, rfl⟩
  obtain ⟨f, e, hf⟩ := hp b
  rw [e]
  erw [ofCoins_bind', serve_seq, LawfulMonad.bind_assoc]
  have := u.around.serve (costs_top (cnt_trapdoors (e := costly c) (fun _ _ => rfl) N)) (up _ _ _ t (Nat.le_add_right _ (m - a)))
  rw [Nat.zero_add] at this
  exact this.bind fun r _ t => ⟨hf _, t⟩
omit box in
attribute [local irreducible] MoulinUnaided.EngineWire.parties MoulinUnaided.EngineWire.primitives wire Moulin.Engine.crs in
theorem fund_opened (p : ℕ) : Paid.Fund (plain (opened Φ ρ K)) (fun y => y.isLeft.toNat) p (wireCost Φ c) (fun s => T s.2.2.1.2) a := by
  have up := u.around.up
  have left {γ : Type} {q : Prog K.Z K.V γ} {n} {P : γ → ℕ → Prop} (up : ∀ a m m', P a m → m ≤ m' → P a m') (h : Pays (fun _ => 1) q n P) :
      Pays (fun y => y.isLeft.toNat) (q.via fun y => .ask (R := Unhashed Φ K) (.inl y) .ret) n P :=
    pays_by (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) up h le_rfl
  have below (s) : Paid.Solvent (fun y => y.isLeft.toNat) (MoulinUnaided.EngineWire.below (Γ := Φ) ρ s K) (opCost' Φ c) fun z => T z.1.2 := by
    refine ⟨fun z => up z.1.2, fun x z m t => ?_⟩
    rcases x with x | x
    · refine Pays.map (left (fun y => up y.2) (u.around.serve ?_ t))
      have := MoulinUnaided.JoinedWhole.cnt_parties (Γ := Φ) ρ s (e := costly c) (fun _ _ => rfl) (fun _ _ => rfl) x z.1.1
      cases x
      case base y =>
        unfold MoulinUnaided.EngineWire.parties
        simp only [Moulin.Engine.answer]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      all_goals exact costs_top this
    · exact Pays.map ((Pays.of_costs (b := m) ((Costs.free _).via fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) le_rfl).imp fun _ _ => up _ _ _ t)
  refine ⟨fun _ => pays_via (Pays.free_bind ?_ fun s m le => ?_), ⟨fun s => up _, fun x s m t =>
    pays_via (Pays.map ((below s.1).serve (costs_wire ..) t))⟩, fun f s m t => costs_via (Costs.map ((u.last f _ m t).via
      fun _ => by exact ⟨le_rfl, fun _ => trivial⟩))⟩
  · exact Costs.free_bind ((Costs.free _).via fun | .hash _ => trivial | .gauss .. | .pick _ => fun _ _ => trivial) fun _ _ _ => trivial
  · have := pays_add u.first (m - a)
    rw [Nat.add_sub_cancel' le] at this
    refine (left (P := fun y => T y.2) (fun y => up y.2) (this.imp ?_)).bind fun _ _ t => by exact t
    rintro y _ ⟨m', t, rfl⟩
    exact up _ _ _ t (Nat.le_add_right ..)
omit u box
theorem flat_hashing (p : ℕ) : Paid.Flat (plain (hashing Φ K)) (fun y => y.isLeft.toNat) p (fun y => y.isLeft.toNat) 0 :=
  flat_plain (fun _ => trivial) (fun | .inl _, _ | .inr _, _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial
theorem flat_finding (p : ℕ) : Paid.Flat (plain (finding Φ K)) (fun _ => 1) p (fun y => y.isLeft.toNat) 0 := by
  refine flat_plain (fun _ => trivial) (fun x s => ?_) fun _ _ => trivial
  rcases x with x | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [finding, keeps]; split
    exacts [trivial, fun _ _ => trivial]
end

variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R b a : ℕ} {J : Config P.scheme → ℕ → Prop}
/-- The weight of a call of the ideal game. -/
def callCost (b : ℕ) : (rest C R M).Call → ℕ | .inl x => moveCost b x | .inr _ => 0
attribute [local irreducible] layout named store in
theorem backed (u : Thrifty M C R b a J) : Backed ((rest C R M).after layout) (callCost b) (fun w => J w.1) a ∧
    Backed ((draw (C := C) (R := R) (M := M)).after layout) (callCost b) (fun w => J w.1) a := by
  have hand (v e w m) (t : J w.1 m) : Pays (fun _ => 1) ((rest C R M).handOver v e w) (0 + m) fun y => J y.2.1 := by
    rw [Nat.zero_add, show (rest C R M).handOver v e w = _ from if_pos trivial]
    exact u.store _ _ _ _ _ t
  have real (x w m) (t : J w.1 m) : Pays (fun _ => 1) ((rest C R M).functionality layout x w) (callCost b x + m) fun y => J y.2.1 := by
    rcases x with x | ⟨_ | v, _ | _⟩
    · exact Pays.map (u.host.pays x _ m t)
    · simp only [MoulinUnaided.Engine.Rest.functionality]; split_ifs
      exacts [fun _ _ => (Nat.zero_add m).symm ▸ t, (Nat.zero_add m).symm ▸ t]
    · exact (Nat.zero_add m).symm ▸ t
    · exact (Nat.zero_add m).symm ▸ t
    · simp only [MoulinUnaided.Engine.Rest.functionality]; split_ifs
      exacts [fun _ _ => hand _ _ _ _ t, (Nat.zero_add m).symm ▸ t]
  refine ⟨⟨Pays.map u.first, ⟨fun w => u.host.up w.1, fun x w m t => ?_⟩, fun f w => u.last f w.1⟩,
    ⟨Pays.map u.first, ⟨fun w => u.host.up w.1, fun x w m t => ?_⟩, fun f w => u.last f w.1⟩⟩
  · cases x
    exacts [real _ _ _ t, fun _ _ => (Nat.zero_add m).symm ▸ t, hand _ _ _ _ t]
  · rcases x with x | _ | _
    · rcases x with x | ⟨_ | v, _ | ⟨y, s, out⟩⟩
      · exact real (.inl x) _ _ t
      · exact real (.inr (none, .toss ..)) _ _ t
      · exact (Nat.zero_add m).symm ▸ t
      · exact (Nat.zero_add m).symm ▸ t
      show Pays _ ((draw (M := M)).functionality layout (.inr (some v, .final y s out)) w) (0 + m) _
      simp only [MoulinUnaided.Engine.Draw.functionality, draw, Nat.zero_add]; split_ifs
      exacts [fun _ _ => u.store _ _ _ _ _ t, t]
    exacts [fun _ _ => (Nat.zero_add m).symm ▸ t, hand _ _ _ _ t]
attribute [local irreducible] unfolded Law.Calls Sess.Costs in
theorem spends {Φ : Suite (setup Γ C R)} {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {𝒜 : Networked M Φ V} {q d h l : ℕ} (u : 𝒜.Counts q d h l)
    {ι G β : Type} {RG : G → Type} {L : Surround M Φ ι RG β} {o : G → Bool} {k : ℕ → ℕ} (pr : L.Profile OnWire.isOracle o k) (one : k 1 ≤ 1) {T}
    (f : Paid.Fund L (fun y => (o y).toNat) 1 (wireCost (F := (rest C R M).face) Φ (callCost b)) T a) : 𝒜.Spends ν L o q d (a + (h + b * l)) := by
  refine through_caps (pointwise_held ν pr one) u.1 fun j => Costs.calls ?_
  have := costs_unfolded ((flat_holding ν _ 1).comp f) (fun i => costs_of_counts (b := b) (u.1.2 i).skel (u.2 i) fun x => by
    rcases x with (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _ <;> first | exact Nat.zero_le _ | exact le_rfl | exact (by simp : b ≤ 0 + b * 1)) j
  rw [Nat.zero_add] at this
  exact this.of_le fun | .inl _ => le_rfl | .inr _ => le_rfl
section
variable {Φ : Suite (setup Γ C R)} {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {𝒜 : Networked M Φ V} {q d h l r : ℕ} (u : 𝒜.Counts q d h l)
  (t : Thrifty M C R b a J)
theorem box_free (v x) : Cnt (costly (F := (rest C R M).face) (callCost b)) (inTop _ ((rest C R M).face.box v x)) 0 := ⟨le_rfl, fun _ => trivial⟩
include u t
attribute [local irreducible] trapdoors Light Networked.Spends
theorem spends_under {ι β : Type} (pre : ι → Moulin.Engine.M β) {post} (accept) (hp : ∀ y, ∃ f : Moulin.Engine.Trapdoor _ → Crs _ × Mode _,
      post y = (trapdoors (naming limits _) >>= fun π => pure (f π)) ∧ ∀ π, Light (F := (rest C R M).face) (callCost b) (f π).2) :
    𝒜.Spends ν ((plain (compiler Φ)).comp (under (naming limits _) (rules r) ((draw (C := C) (R := R) (M := M)).after layout) pre post accept))
      (fun _ => false) q d (a + (h + b * l)) :=
  spends ν u (Pass.profile_comp profile_compiler (profile_under pre post accept)) le_rfl
    (Nat.zero_add a ▸ (flat_compiled Φ 1).comp (fund_under (rules r) box_free (backed t).2 _ pre accept hp))
theorem spends_solving {ι : Type} (i back) (pre : ι → _) : 𝒜.Spends ν ((plain (compiler Φ)).comp
    (MoulinUnaided.Engine.Shared.solving (naming limits _) (rules r) ((draw (C := C) (R := R) (M := M)).after layout) i back pre)) (fun _ => false) q d (a + (h + b * l)) :=
  spends_under ν u t pre (i ∈ ·.passed) fun _ => ⟨_, rfl, fun _ => light_hybrid _ box_free ..⟩
theorem each_spends : EachSolver M Φ r fun L o => 𝒜.Spends ν L o q d (a + (h + b * l)) :=
  ⟨fun _ => spends_under ν u t _ _ fun _ => ⟨_, rfl, fun _ => light_real _⟩, fun i back => ⟨spends_solving ν u t i back _,
    fun _ => spends_solving ν u t i back _, spends_solving ν u t i back _, spends_solving ν u t i back _⟩,
    spends ν u (Pass.profile_comp profile_opened (profile_hashing Φ _)) le_rfl (fund_flat (fund_opened Φ _ (backed t).1 1) (flat_hashing Φ 1)),
    spends ν u (Pass.profile_comp profile_opened (profile_finding Φ _)) le_rfl (fund_flat (fund_opened Φ _ (backed t).1 1) (flat_finding Φ 1))⟩
end
theorem engineCalls_of (hF : Frugal) : EngineCalls := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V _ ν 𝒜 q d h l m g _ u _ row cap
  obtain ⟨J, t⟩ := hF Γ P.draws oneKey k C R n Qr row cap
  rw [show h + k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 22 * (l + 1) + 2 ^ 17 * n.Qa = k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 22 + 2 ^ 17 * n.Qa + (h + 2 ^ 22 * l) by ring]
  exact each_spends ν u t
end Glaze.Game.Quantum.Joining
