import Ml87.Glaze.Centred.Game.Statement.EngineWire
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Top
-- A copy of `Glaze.Centred.Game.Proof.Engine.Wire` at the constants of ML-DSA-87.
/-! # From real messages to the engine's network, with the constant matrices from the start -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.From
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
open scoped ENNReal
variable {G : Setup} {Γ : Suite G} {F : Face G} {α β : Type} (ρ : Rules G) (L : Limits) (K : After F α) (W : F.I × Crs G → Code F Γ α)

def openGame : Open K Γ Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, z) ← (W (i, s)).serve (below ρ s K) ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _)
  (· = true) <$> (K.last a z.1.2).via fun y => .ask (.inl y) .ret
def midGame : Prog K.Z K.V Prop := do
  let s ← constants
  let (i, k) ← K.init
  let (a, z) ← (W (i, s)).serve (mid ρ s K) ((⟨[], [], 0⟩, k), ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
  (· = true) <$> K.last a z.1.2
def whole : Prog (Prim Γ) (Prim.Ans Γ) Prop :=
  .draw strings fun s => .draw (lawWith (ro K.ν) K.init fun _ => none) fun y =>
    inside (ops ρ K s) (verdict K) (W (y.1.1, s)) ((⟨[], [], 0⟩, y.1.2), y.2)
theorem mid_whole : mean (lawWith (ro K.ν) (midGame ρ K W) fun _ => none) (fun r => ind r.1) =
    win gadgets (whole ρ K W) (.init Γ) := by
  rw [midGame, mean_lawWith_seq, lawWith_constants, mean_map, whole, win_draw]
  refine mean_congr _ fun s _ => ?_
  rw [mean_lawWith_seq, win_draw]
  refine mean_congr _ fun y _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_serve]
  refine win_inside (ops ρ K s) (verdict K) gadgets (under (ro K.ν) (mid ρ s K)) (fun a b => ((a.1, b), a.2)) (fun x a b => ?_) (fun x a b => ?_) _ (fun x a b => ?_) _
    ((⟨[], [], 0⟩, y.1.2), y.2) (.init Γ)
  · simp only [under, mid, ops, lawWith_map, PMF.map_comp]; rfl
  · simp only [under, mid, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [verdict, mean_map]
theorem open_whole : mean (lawWith (ro K.ν) (aside (fun _ => unif _) (openGame ρ K W)) fun _ => none) (fun r => ind r.1) =
    win (under (streamHost Γ) primitives) (whole ρ K W) ((fun _ _ _ => default, .init _), fun _ => none) := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve, openGame, mean_lawWith_seq, lawWith_constants, mean_map, whole, win_draw]
  refine mean_congr _ fun s _ => ?_
  erw [mean_lawWith_seq, both_left, mean_map, win_draw]
  refine mean_congr _ fun y _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_serve]
  refine win_inside (ops ρ K s) (verdict K) (under (streamHost Γ) primitives) (under (both K Γ) (below ρ s K))
    (fun a b => ((a.1, b.1), b.2, a.2)) (fun x a b => ?_) (fun x a b => ?_) _ (fun x a b => ?_) _
    ((⟨[], [], 0⟩, y.1.2), y.2) ((fun _ _ _ => default, .init _), fun _ => none)
  · rw [under, below, lawWith_map]; erw [both_left]; simp only [ops, PMF.map_comp]; rfl
  · rw [under, below, lawWith_map]; erw [both_right]; simp only [under, PMF.map_comp]; rfl
  · dsimp only; rw [mean_lawWith_map]; erw [both_left]; rw [verdict, mean_map, mean_map, mean_lawWith_map]
theorem calls_from {o : Prim Γ → Bool} {a b c : ℕ} (h : Weighs o a b c) {A : Attacker F Γ α} {n q : ℕ} (hA : Bounded A n q) (x D) :
    (Prod.fst <$> (A x).serve (wire L x.2.W) D).Calls (onPrim o) ((256 * a + 4 * c) * n + b * q) := by
  have := Prog.Calls.serve_sum (o' := onPrim o) (univ : Finset Bool) (fun i => if i then isMessage else isG)
    (fun i => if i then 256 * a + 4 * c else b) (h := wire L x.2.W) (fun y s => by simpa using calls_wire h L _ y s)
    (p := A x) (m := fun i => if i then n else q) (fun i _ => by
      cases i
      · exact (hA.hashes x).of_le fun y => by cases y <;> exact id
      · exact (hA.messages x).of_le fun y => by cases y <;> exact id) D
  exact Prog.Calls.map (by simpa using this)
theorem reals {n q : ℕ} (hW : ∀ {o : Prim Γ → Bool} {a b c}, Weighs o a b c → ∀ x, (W x).Calls (onPrim o) ((256 * a + 4 * c) * n + b * q)) :
    let D := openGame ρ K W
    (Env.random K.ν).Pr (Prod.fst <$> (toPrf K D).serve (underKeys Γ.F) fun _ => none) ≤ (Env.random K.ν).Pr (midGame ρ K W) +
      (prfMany (.random K.ν) Γ.F (toPrf K D) + collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K D) + guesses Γ n q) := by
  intro D
  have calls {o : Prim Γ → Bool} {a b c} (w : Weighs o a b c) : (whole ρ K W).Calls o ((256 * a + 4 * c) * n + b * q) :=
    fun s y => calls_inside _ _ (hW w _) _
  have c := prims_le committed_tosses (calls (o := isTest) (a := 1) (b := 0) (c := 0) fun x => by simp)
    (calls (o := isHash) (a := 0) (b := 1) (c := 0) fun x => by simp) (calls (o := isStep) (a := 0) (b := 0) (c := 1) fun x => by simp)
  rw [← open_whole, ← mid_whole] at c
  have fin (x : ℝ≥0∞) (hx : x ≠ ⊤) : x / Fintype.card Piece ≠ ⊤ := ENNReal.div_ne_top hx (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have f1 := fin (2 * (((256 * 0 + 4 * 0) * n + 1 * q + ((256 * 0 + 4 * 1) * n + 0 * q) * 130 : ℕ) : ℝ≥0∞) ^ 2) (by finiteness)
  have f2 : (((256 * 1 + 4 * 0) * n + 0 * q : ℕ) : ℝ≥0∞) * (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)
  have r := toReal_le_add (mean_ne_top _ fun _ => ind_le_one _) (ENNReal.add_ne_top.2 ⟨f2, by
    unfold Tosses.guesses; exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f1⟩, f1⟩⟩) c
  unfold Tosses.guesses at r
  rw [ENNReal.toReal_add f2 (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f1⟩, f1⟩),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨f1, f1⟩) f1, ENNReal.toReal_add f1 f1] at r
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_inv, card_cast card_piece] at r
  have d := hashed_le K (openGame ρ K W)
  have p (x : Prog K.Z K.V Prop) : (Env.random K.ν).Pr x = (mean (lawWith (ro K.ν) x fun _ => none) fun r => ind r.1).toReal := by
    rw [Env.pr_eq_mean]; exact congrArg _ (mean_pure ..)
  rw [← p, ← p] at r
  have g : guesses Γ n q = 256 * n * (Fintype.card Γ.Tag : ℝ)⁻¹ + 3 * (2 * (q + 520 * n : ℝ) ^ 2 / 2 ^ 512) := by
    rw [guesses]; generalize (2 : ℝ) ^ 512 = y; ring
  rw [prfMany, g]
  push_cast at r
  rw [show (0 * n + 1 * q + (4 * n + 0 * q) * 130 : ℝ) = q + 520 * n by ring, zero_mul, add_zero] at r
  linarith

attribute [local irreducible] crs
def hybFrom (s : Crs G) (T : Rows G) : Prog K.Z K.V Prop := K.init >>= fun y =>
  (W (y.1, s)).serve (hyb ρ s L K) ((⟨[], [], [], []⟩, y.2), fresh Γ, T) >>= fun r => (· = true) <$> K.last r.1 r.2.1.2
def hybGame : Prog K.Z K.V Prop := draws crs >>= fun s : Crs G => sample (each 128 fun _ => matrix) >>= fun c : Matrices =>
  hybFrom ρ L K W { s with W := fun j => nth c (G.point j - 1) }
    fun y => if y.1 = 0 ∧ (y.2.2 ↔ Marked L G y.2.1) then some (nth c y.2.1) else none
def compile (x : F.I × Crs (naming L G).N) : Net F α :=
  Prod.fst <$> (W (x.1, (naming L G).str x.2 ⟨.make L.first⟩)).serve (compiling L x.2)
    (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
theorem hybFrom_early (s T q) : (sample (value matrix T q) >>= fun y => hybFrom ρ L K W s y.2).Same (hybFrom ρ L K W s T) := by
  unfold hybFrom
  refine (Prog.Same.sample_comm (value matrix T q) K.init fun y i => _).trans (Prog.Same.right _ fun i => ?_)
  rw [← LawfulMonad.bind_assoc]
  refine ((early_serve _ _ _ T).left _).trans ?_
  rw [LawfulMonad.bind_assoc]
  refine Prog.Same.right _ fun r => ?_
  rw [bind_map_left]
  dsimp only
  exact Prog.Same.sample_const _ _
def idlFrom (S : Crs (naming L G).N) : Prog K.Z K.V Prop := K.init >>= fun y =>
  (W (y.1, base₀ S)).serve (idl S K ρ) ((fun _ => none, fresh Γ), ⟨[], [], [], []⟩, y.2) >>= fun r =>
    (· = true) <$> K.last r.1 r.2.2.2
theorem link_from (hG : G.Ok) (hρ : ρ.Ok) (S) : Link Eq (hybFrom ρ L K W (base₀ S) (filled S)) (idlFrom ρ L K W S) :=
  .right _ fun _ => (Link.run (link_hyb hG hρ) _ ⟨⟨rfl, fun _ _ _ _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩, rfl, rfl, rfl⟩).bind fun _ _ h => by
    rw [h.1, h.2.2.1]; exact .refl _
theorem play_shared : (Engine.Shared.game (naming L G) ρ K).play (compile L W) =
    (decide ·) <$> ((draws crs : Prog K.Z K.V _) >>= idlFrom ρ L K W) := by
  simp only [Game.play, Hop.play, Engine.Shared.game, Engine.Shared.under, (Hop.plays.1 _ _ _).1]
  refine (LawfulMonad.bind_assoc (m := Prog K.Z K.V) _ _ _).trans ?_
  rw [_root_.map_bind]
  refine congrArg _ (funext fun S => ?_)
  rw [idlFrom, LawfulMonad.bind_assoc, _root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  have e (p : Net F α) (w k) : p.serve (fun x (t : (Crs (naming L G).N × Mode F) × World G × K.σ) =>
      (fun r : (x.Reply × World G) × K.σ => (r.1.1, t.1, r.1.2, r.2)) <$>
        (ofCoins (Engine.Shared.answer ρ ((naming L G).str t.1.1) t.1.2 x t.2.1)).serve K.around t.2.2) ((S, Engine.Shared.real ρ), w, k) =
      (fun r => (r.1.1, (S, Engine.Shared.real ρ), r.1.2, r.2)) <$> (p.serve (net ρ ((naming L G).str S)) w).serve K.around k := by
    induction p generalizing w k with
    | ret a => rfl
    | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b w k)
    | ask x f ih =>
      show (_ <$> _ >>= _) = _ <$> Prog.serve _ (net ρ _ x w >>= _) k
      rw [serve_seq, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih ..)
  have e' (p : Code F Γ α) (z w k) : ((p.serve (compiling L S) z).serve (net ρ ((naming L G).str S)) w).serve K.around k =
      (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$> p.serve (idl S K ρ) (z, w, k) := by
    induction p generalizing z w k with
    | ret a => rfl
    | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b z w k)
    | ask x f ih =>
      show Prog.serve _ (Prog.serve _ (compiling L S x z >>= _) w) k = _ <$> (idl S K ρ x (z, w, k) >>= _)
      rw [serve_seq, serve_seq, idl, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih ..)
  erw [pure_bind]
  dsimp only
  erw [e]
  simp only [compile, Common.serve_map, _root_.map_bind, Functor.map_map, decide_true, Bool.and_true, Bool.decide_eq_true]
  erw [e', bind_map_left, bind_map_left]
  rfl
theorem chance_decide {ν : Engine.Shared.Naming G} (B) (p : Prog K.Z K.V Prop) (h : (Engine.Shared.game ν ρ K).play B = (decide ·) <$> p) :
    (Engine.Shared.game ν ρ K).chance B = (Env.random K.ν).Pr p := (chance_of ρ K B _ (.of_eq h)).trans (lazy_decide K.ν p)
theorem ideals (hG : G.Ok) (hρ : ρ.Ok) :
    (Env.random K.ν).Pr (hybGame ρ L K W) ≤ (Engine.Shared.game (naming L G) ρ K).chance (compile L W) := by
  rw [chance_decide ρ K _ _ (play_shared ρ L K W), hybGame]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_draws, law_draws]
  simp only [law_sampled]
  rw [mean_crs (L := L) hG (fun s T => (Env.random K.ν).law (hybFrom ρ L K W s T) True) fun s T q => ?_]
  · refine mean_mono _ fun S _ => ?_
    rw [← Env.ofReal_pr, ← Env.ofReal_pr]
    exact ENNReal.ofReal_le_ofReal ((link_from ρ L _ W hG hρ S).pr _)
  · rw [← (hybFrom_early ρ L K W s T q).env_law, law_sampled]
attribute [local irreducible] Tosses.opening plant matrix Common.each PMF.uniformOfFintype PMF.map PMF.bind PMF.pure ZMod answer World.settle logged Parties.run in
/-- The middle step, from a state of the channel code whose matrices are the constants. -/
theorem middle (K : Rest G α) (A : Attacker K.face Γ α) {n q} (hG : G.Ok) (hρ : ρ.Ok) (hK : Blind K) (hA : Bounded A n q)
    (seeded : Crs G → ℕ × ℕ → Option Matrices) (hs : ∀ (s : Crs G) h a m, seeded s (h, a) = some m → h = L.first ∧ a = 0 ∧
      ∀ j ∈ G.on h, nth m (G.point j - 1) = s.W j) :
    let W (x : K.face.I × Crs G) : Code K.face Γ α := Prod.fst <$> (A x).serve (wire L x.2.W) ⟨fun _ => none, fun _ => {}, fun _ => [], seeded x.2⟩
    (Env.random K.ν).Pr (midGame ρ (K.after ρ.lay) W) ≤ (Env.random K.ν).Pr (hybGame ρ L (K.after ρ.lay) W) := by
  intro W
  unfold midGame constants
  erw [LawfulMonad.bind_assoc]
  refine Cp.pr (V := K.V) ((Cp.refl _).bind ?_) _
  rintro s₀ _ rfl
  refine Cp.same _ fun c _ => ?_
  let s : Crs G := { s₀ with W := fun j => nth c (G.point j - 1) }
  refine Cp.bind (Cp.map (f := fun r : K.I × K.σ => (r.1, r.2, ([] : Tossed G))) (f' := fun r : K.I × K.σ => (r.1, r.2, ([] : Tossed G)))
    (Rel₂ := fun a b => a = b ∧ a.2.2 = []) ((Cp.refl K.init).mono ?_)) ?_
  · rintro r _ rfl; exact ⟨rfl, rfl⟩
  rintro ⟨i, k, _⟩ _ ⟨rfl, rfl⟩
  let u : St K Γ := ⟨0, fun _ => none, ⟨[], [], [], []⟩, fun _ => none, .init _, fun y => if y.1 = 0 ∧ (y.2.2 ↔ Marked L G y.2.1) then some (nth c y.2.1) else none,
    fun _ _ _ => default, k, [], []⟩
  have := (tri_all (s := s) (L := L) hG hρ hK shapes nevers plants (fun _ _ _ _ _ => rfl) (A (i, s)) n ⟨fun _ => none, fun _ => {}, fun _ => [], seeded s⟩ u (hA.messages _)
    ⟨nofun, fun _ _ => rfl, nofun, nofun, fun _ _ _ _ _ h => absurd rfl h, nofun, nofun, nofun, nofun, nofun, fun h a m e j hj => by
        obtain ⟨rfl, rfl, q⟩ := hs s h a m e
        refine (if_pos ⟨rfl, fun b => ⟨j, mem_inter.2 ⟨hj, b⟩, rfl⟩, fun ⟨i, hi, e⟩ => ?_⟩).trans (congrArg some (q j hj).symm)
        exact index_inj hG (mem_inter.1 hi).1 hj (congrArg _ e) ▸ (mem_inter.1 hi).2,
      fun a z h => absurd (if_neg fun e => z e.1) h⟩ (by simpa [u] using hA.tosses)).mono (Q' := fun a b _ => a.1 = b.1) fun _ _ _ h => h ▸ rfl
  refine Cp.bind (Tri.map (Q := fun a b _ => a = b) this) ?_
  rintro ⟨a, _⟩ ⟨_, _⟩ ⟨u', rfl, rfl, rfl⟩
  exact Cp.refl _
end MoulinUnaided.EngineWire.From
