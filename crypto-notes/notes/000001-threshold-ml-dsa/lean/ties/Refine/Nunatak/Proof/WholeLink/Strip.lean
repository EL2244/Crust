import Refine.Nunatak.Statement.WholeLink
import Nunatak.Engine.Proof.Wire.Natural
import Refine.Nunatak.Proof.Game.Sim
/-! # The engine reads the key of signing's link only to show it -/
noncomputable section
namespace Refine.Nunatak.Whole
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine

abbrev Sd := Seed gfField etaMac
/-- A seed without the key of signing's link. -/
def strip (v : Sd) : Sd := { v with onlineMac := 0 }
def strips (a : Piece → Sid → Sd) : Piece → Sid → Sd := fun J s => strip (a J s)
section Pure
variable (A : Mat) (c : Corruption) (r : Run gfField etaMac) (rq : Request) (sd : Sid) (a : Piece → Sid → Sd) (z : RState gfField etaMac)
set_option maxRecDepth 4000
theorem dealer_strips (kA kB) : dealer A rq sd (strips a 0) (strips a 1) kA kB = dealer A rq sd (a 0) (a 1) kA kB := rfl
theorem take_strips (P st b) : (Run.inputs _ _ A r rq sd (strips a)).take P st b = (Run.inputs _ _ A r rq sd a).take P st b := rfl
theorem send_strips (P st) : (Run.inputs _ _ A r rq sd (strips a)).send P st = (Run.inputs _ _ A r rq sd a).send P st := rfl
theorem digests_strips (P) : (Run.inputs _ _ A r rq sd (strips a)).digests P = (Run.inputs _ _ A r rq sd a).digests P := rfl
theorem keep_strips (r') : z.keep r' (Run.inputs _ _ A r rq sd (strips a)) = z.keep r' (Run.inputs _ _ A r rq sd a) := rfl
theorem dealerAt_strips (r' P) : falseDealerAt c A z (strips a) rq sd r' P = falseDealerAt c A z a rq sd r' P := rfl
theorem signerAt_strips (r') : falseSignerAt c A (strips a) rq sd r' = falseSignerAt c A a rq sd r' := rfl
theorem link_strips (s) : ((Run.inputs _ _ A r rq sd (strips a)).seedD s).linkMac = ((Run.inputs _ _ A r rq sd a).seedD s).linkMac := rfl
theorem one_strips (s) : ((Run.inputs _ _ A r rq sd (strips a)).seedD s).padOne = ((Run.inputs _ _ A r rq sd a).seedD s).padOne := rfl
theorem two_strips (s) : ((Run.inputs _ _ A r rq sd (strips a)).seedD s).padTwo = ((Run.inputs _ _ A r rq sd a).seedD s).padTwo := rfl
theorem seen_strips : z.seen c rq (Run.inputs _ _ A r rq sd (strips a)) = z.seen c rq (Run.inputs _ _ A r rq sd a) := rfl
theorem known_strips : z.known c rq sd (strips a) = z.known c rq sd a := rfl
theorem records_strips (k piece st) : records c k piece (strips a) rq sd z st = records c k piece a rq sd z st := rfl
end Pure
section Bare
variable {Q σ : Type} {R : Q → Type} (H : Hook gfField etaMac Wire.world Q R σ)
/-- The hook with that key taken out of each seed. -/
def shorn : Hook gfField etaMac Wire.world Q R σ :=
  { H with src := fun p rq sd s => (fun r => (strip r.1, r.2)) <$> H.src p rq sd s }
theorem fetch_shorn (p rq sd s) : (shorn H).fetch p rq sd s = (fun r => (fun x => strip (r.1 x), r.2)) <$> H.fetch p rq sd s := by
  have fold : ∀ (l : List (Sid × Fin cap)) (acc : List (Sid × Sd)) (s : σ),
      l.foldlM (fun (acc : List (Sid × Sd) × σ) (x : Sid × Fin cap) => do
        let (v, s) ← (shorn H).src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) (acc.map fun y => (y.1, strip y.2), s) =
      (fun r => (r.1.map fun y => (y.1, strip y.2), r.2)) <$> l.foldlM (fun (acc : List (Sid × Sd) × σ) (x : Sid × Fin cap) => do
        let (v, s) ← H.src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) (acc, s) := by
    intro l
    induction l with
    | nil => intro acc s; simp only [List.foldlM_nil, map_pure]
    | cons x l ih =>
      intro acc s
      simp only [List.foldlM_cons, shorn, bind_map_left, map_bind, bind_assoc, pure_bind]
      refine congrArg _ (funext fun r => ?_)
      simpa only [shorn, List.map_append, List.map_cons, List.map_nil, bind_map_left] using ih (acc ++ [(x.1, r.1)]) r.2
  unfold Hook.fetch
  have e := fun s => fold rq.plan.old [] s
  simp only [List.map_nil] at e
  simp only [e, bind_map_left, map_bind, map_pure]
  simp only [shorn, bind_map_left]
  refine congrArg _ (funext fun r => congrArg _ (funext fun y => congrArg (fun f => pure (f, y.2)) (funext fun s' => ?_)))
  split
  · rfl
  · rw [List.find?_map]
    have e : ((fun x : Sid × Sd => decide (x.1 = s')) ∘ fun y : Sid × Sd => (y.1, strip y.2)) = fun x => decide (x.1 = s') :=
      funext fun _ => by simp only [Function.comp_apply]
    rw [e]
    generalize List.find? _ y.1 = o
    cases o <;> simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some]
theorem seedsZ_shorn (c rq sd z s) :
    (shorn H).seedsZ c rq sd z s = (fun r => (strips r.1, r.2)) <$> H.seedsZ c rq sd z s := by
  have e (a b d : Sid → Sd) : ![fun x => strip (a x), fun x => strip (b x), fun x => strip (d x)] = strips ![a, b, d] := by
    funext J; fin_cases J <;> rfl
  unfold Hook.seedsZ Hook.seeds
  simp only [fetch_shorn, bind_map_left, map_bind, bind_assoc, pure_bind, map_pure, e, known_strips]
  rfl
theorem run_shorn {α : Type} (p : Nunatak.Engine.Ask gfField etaMac α) (s) : (shorn H).run p s = H.run p s := rfl
variable (hs : ∀ a rq sd z s, H.settle (strips a) rq sd z s = H.settle a rq sd z s)
include hs
theorem take_shorn (z : RState gfField etaMac) (A c piece i r b s) :
    z.takeBody (shorn H) A c piece i r b s = z.takeBody H A c piece i r b s := by
  unfold RState.takeBody
  split
  · split
    · rw [seedsZ_shorn, bind_map_left]
      refine congrArg _ (funext fun x => ?_)
      simp only [run_shorn, take_strips, dealerAt_strips, signerAt_strips, keep_strips, show (shorn H).settle = H.settle from rfl, hs]
      rfl
    · rfl
  · rfl
/-- The asks that do not show the key. -/
def Keyless : (Wire.world.Q ⊕ Call gfField etaMac) ⊕ RAsk gfField etaMac → Prop
  | .inr (.onlineKey _) => False
  | _ => True
theorem engine_shorn (A c piece x) (k : Keyless x) (u) : engine (shorn H) A c piece x u = engine H A c piece x u := by
  obtain ⟨z, s⟩ := u
  rcases x with y | x
  · rfl
  cases x with
  | onlineKey => exact k.elim
  | sign x => cases x <;> rfl
  | start | spoil | view => rfl
  | body | relay => simp only [engine, take_shorn H hs]
  | join | adopt => simp only [engine, seedsZ_shorn, bind_map_left]; rfl
  | deal => simp only [engine, seedsZ_shorn, bind_map_left, dealer_strips, run_shorn]; rfl
  | part i x mac =>
    cases x
    all_goals
      simp only [engine, seedsZ_shorn, bind_map_left]
      split; swap; · rfl
      split; swap; · rfl
      split; swap; · rfl
      refine congrArg _ (funext fun y => ?_)
      simp only [digests_strips, send_strips, run_shorn, link_strips, one_strips, two_strips, seen_strips]
      refine congrArg _ (funext fun w => ?_)
      congr 1
omit hs in
theorem key_shorn (A c piece i u) : engine (shorn H) A c piece (.inr (.onlineKey i)) u =
    (fun r => (r.1.map fun _ => 0, r.2)) <$> engine H A c piece (.inr (.onlineKey i)) u := by
  obtain ⟨z, s⟩ := u
  simp only [engine]
  split
  · split
    · simp only [seedsZ_shorn, bind_map_left, map_bind, map_pure]; rfl
    · rfl
  · rfl
theorem host_shorn {L : ℕ} (C : Wire.Code gfField etaMac L) (hash pad A c piece) (x)
    (k : ∀ i h, x ≠ .inr (.pass (.onlineKey i) h)) (u) :
    Wire.host C (shorn H) hash pad A c piece x u = Wire.host C H hash pad A c piece x u := by
  have an (i y v) : Wire.answer C (shorn H) hash pad i y v = Wire.answer C H hash pad i y v := by
    unfold Wire.answer
    split
    · simp only [shorn, bind_map_left]; rfl
    · rfl
  obtain ⟨⟨z, s⟩, f⟩ := u
  rcases x with y | y | ⟨x, hx⟩ | ⟨i, x, mac⟩ | ⟨i, x⟩
  · rfl
  · rfl
  · have : Keyless (.inr x) := by cases x <;> first | trivial | exact k _ _ rfl
    simp only [Wire.host, engine_shorn H hs A c piece (.inr x) this]
  · simp only [Wire.host, an, engine_shorn H hs A c piece (.inr (.part i x mac)) trivial]
  · simp only [Wire.host, an, take_shorn H hs]
    simp only [shorn, bind_map_left]; rfl
end Bare

end Refine.Nunatak.Whole
