import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Core
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Tags
import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Common.Tools.Calls
-- A copy of `MoulinUnaided.Proof.EngineWire.RealPrims`, cut to what is used here, with no constant changed.
/-! # The primitives, from random streams to ideal tags, ciphertexts and tosses -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open scoped ENNReal

section
variable {Q Q' σ σ' τ : Type} {R : Q → Type} {R' : Q' → Type}
/-- A host that is a translation in front of another host. -/
theorem win_through (h : (x : Q) → σ → PMF (R x × σ)) (g : (y : Q') → τ → PMF (R' y × τ))
    (tr : (x : Q) → σ' → Prog Q' R' (R x × σ')) (put : σ' → τ → σ)
    (he : ∀ x u t, h x (put u t) = (lawWith g (tr x u) t).map fun r => (r.1.1, put r.1.2 r.2)) (Z : Prog Q R Prop) (u t) :
    win h Z (put u t) = win g (Prod.fst <$> Z.serve tr u) t := by
  induction Z generalizing u t with
  | ret a => exact (win_ret ..).trans (win_ret ..).symm
  | draw p k ih => exact (win_draw ..).trans (.trans (mean_congr _ fun b _ => ih b u t) (win_draw ..).symm)
  | ask x k ih =>
    rw [win_ask, he, mean_map, show (Prog.ask x k).serve tr u = tr x u >>= fun r => (k r.1).serve tr r.2 from rfl,
      _root_.map_bind, win, mean_lawWith_seq]
    exact mean_congr _ fun r _ => ih ..
end
variable {G : Setup} {Γ : Suite G}

/-- Tags and tosses in either form, over ideal ciphertexts. -/
def forms (a b : Bool) : (x : Prim Γ) → Gadgets Γ → PMF (x.Ans × Gadgets Γ)
  | .tag e i j d x, z => let y := .inl (e, i, j, between i j d, x)
    if j ∈ G.C then .pure ((z.named.read i j y).1, z) else
      (Tags.host a (.make y) z.tags).map fun r => (r.1, { z with tags := r.2 })
  | .test e j i d x t, z => let y := .inl (e, j, i, between j i d, x)
    if j ∈ G.C then .pure ((z.named.read i j y).1 = t, z) else
      (Tags.host a (.test y t) z.tags).map fun r => (r.1, { z with tags := r.2 })
  | .toss x, z => (Tosses.host b x z.toss).map fun r => (r.1, { z with toss := r.2 })
  | x, z => gadgets x z
theorem forms_false : forms (Γ := Γ) false false = gadgets := by
  funext x z
  cases x <;> try rfl
  simp only [forms, gadgets, Tags.host]
  split_ifs <;> simp_all [PMF.pure_map]
def isTest : Prim Γ → Bool | .test .. => true | _ => false
def isHash : Prim Γ → Bool | .toss (.G _) => true | _ => false
def isStep : Prim Γ → Bool | .toss (.G _) => false | .toss _ => true | _ => false

/-! ## Tags -/
def toTags (b : Bool) : (x : Prim Γ) → Gadgets Γ →
    Prog (Tags.Call (Input G (Digest G) (Name G)) Γ.Tag) Tags.Call.Ans (x.Ans × Gadgets Γ)
  | .tag e i j d x, z => let y := .inl (e, i, j, between i j d, x)
    if j ∈ G.C then pure ((z.named.read i j y).1, z) else .ask (.make y) fun r => .ret (r, z)
  | .test e j i d x t, z => let y := .inl (e, j, i, between j i d, x)
    if j ∈ G.C then pure ((z.named.read i j y).1 = t, z) else .ask (.test y t) fun r => .ret (r, z)
  | x, z => sample (forms true b x z)
theorem forms_tags (a b : Bool) (Z : Prog (Prim Γ) (Prim.Ans Γ) Prop) (z : Gadgets Γ) (T) :
    win (forms a b) Z { z with tags := T } = win (Tags.host a) (Prod.fst <$> Z.serve (toTags b) z) T := by
  refine win_through _ _ _ (fun z T => { z with tags := T }) (fun x z T => ?_) Z z T
  cases x <;> simp only [forms, toTags, gadgets, lawWith_sample, PMF.map_comp, PMF.pure_map] <;> (try split_ifs) <;>
    first | rfl | simp only [lawWith, PMF.pure_map, PMF.map_comp, Prog.pure_eq, PMF.map_bind] <;> rfl
theorem tags_le (b : Bool) {Z : Prog (Prim Γ) (Prim.Ans Γ) Prop} {n : ℕ} (hZ : Z.Calls isTest n) (z : Gadgets Γ) :
    win (forms true b) Z z ≤ win (forms false b) Z z + n * (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹ := by
  have := forms_tags true b Z z z.tags; have h := forms_tags false b Z z z.tags
  rw [this, h]
  refine Tags.win_le _ (((Prog.Calls.serve (k := 1) (fun x s => ?_) hZ z).mono (by omega)).map) _
  cases x <;> simp only [toTags] <;> (try split_ifs) <;> first | trivial | exact fun _ => trivial | exact ⟨le_rfl, fun _ => trivial⟩

/-! ## Tosses -/
def toTosses : (x : Prim Γ) → Gadgets Γ → Prog (Tosses.Call Γ.plan) (Tosses.Call.Ans _) (x.Ans × Gadgets Γ)
  | .toss x, z => .ask x fun r => .ret (r, z)
  | x, z => sample (forms false true x z)
theorem forms_tosses (b : Bool) (Z : Prog (Prim Γ) (Prim.Ans Γ) Prop) (z : Gadgets Γ) (T) :
    win (forms false b) Z { z with toss := T } = win (Tosses.host b) (Prod.fst <$> Z.serve toTosses z) T := by
  refine win_through _ _ _ (fun z T => { z with toss := T }) (fun x z T => ?_) Z z T
  cases x <;> simp only [forms, toTosses, gadgets, lawWith_sample, PMF.map_comp, PMF.pure_map] <;> (try split_ifs) <;>
    first | rfl | simp only [lawWith, PMF.pure_map, PMF.map_comp, Prog.pure_eq, PMF.map_bind] <;> rfl
theorem tosses_le (h : Tosses.Claim) {Z : Prog (Prim Γ) (Prim.Ans Γ) Prop} {q n : ℕ} (hq : Z.Calls isHash q) (hn : Z.Calls isStep n)
    (z : Gadgets Γ) (hz : z.toss = .init _) :
    win (forms false true) Z z ≤ win (forms false false) Z z + Tosses.guesses Γ.plan (q + n * 130) := by
  have e (b) := forms_tosses b Z z z.toss
  rw [e true, e false, hz, ← wins_eq_r, ← wins_eq_r]
  refine h _ _ q n (((Prog.Calls.serve (k := 1) (fun x s => ?_) hq z).mono (by omega)).map)
    (((Prog.Calls.serve (k := 1) (fun x s => ?_) hn z).mono (by omega)).map)
  all_goals rcases x with _ | _ | _ | _ | (_ | _ | _ | _) | _ <;> first | exact fun _ => trivial | exact ⟨le_rfl, fun _ => trivial⟩
end MoulinUnaided.EngineWire
