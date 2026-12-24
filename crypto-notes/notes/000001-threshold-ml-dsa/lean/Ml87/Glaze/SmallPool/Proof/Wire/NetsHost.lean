import Ml87.Glaze.Joined.Proof.Wire.NetsHost
import Ml87.Glaze.SmallPool.Proof.Wire.Names
import Ml87.Glaze.SmallPool.Proof.Wire.NetsMove
-- At the constants of ML-DSA-87.
/-! # The compiler as a host of the channel code

The steps of the same file of the joined form that read the layout, for both families. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire.Squares
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin.Engine (World Crs Trapdoor Account Secrets Results)
open MoulinUnaided.EngineWire (Suite prim tested hear emit compiling tossing wire)
open MoulinUnaided.EngineWire.Join (calls_mapM)
open Glaze.Game.OnWire (limits)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} {α : Type}

/-! ## Code that makes looks and calls of primitives alone -/
variable (r : ℕ) (S : Crs (Names Γ C)) (π : Trapdoor (Names Γ C)) (f f' : Account (setup Γ C) → Secrets → Results → Pools Γ → PMF (Pools Γ))
def host : (y : MoulinUnaided.EngineWire.Op (boxed (setup Γ C)) ⊕ MoulinUnaided.EngineWire.Prim Φ) → Held Φ → PMF (Two (MoulinUnaided.EngineWire.Op.Ans _) (MoulinUnaided.EngineWire.Prim.Ans Φ) y × Held Φ) := Common.under (moving r S π f) (compiling limits S)
theorem netting_eq (x : Act Φ) (u : Links Φ) (l) : netting r S π f x u l = (lawWith (host r S π f) ((x.on (F := boxed _) ()).serve (wire limits (shown S).W) u.1.1) (u.1.2, u.2.2, u.2.1, l)).map
    fun y => (y.1.1, ((y.1.2, y.2.1), y.2.2.2.1, y.2.2.1), y.2.2.2.2) := by
  rw [netting, lawWith_serve, PMF.map_comp]; rfl
theorem law_op (x : MoulinUnaided.EngineWire.Op (boxed (setup Γ C))) (u : Held Φ) : lawWith (host r S π f) (MoulinUnaided.EngineWire.op x) u = host r S π f (.inl x) u := lawWith_call ..
theorem host_look (u : Held Φ) : host r S π f (.inl .look) u = .pure (u.2.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), u) := by
  simp only [host, Common.under, compiling, MoulinUnaided.EngineWire.relay, lawWith_map, MoulinUnaided.EngineWire.move, lawWith_call, moving_look, PMF.pure_map]
theorem host_pass (c) (u : Held Φ) : host r S π f (.inl (.pass c ())) u = (moving r S π f (.pass c ()) u.2).map fun y => (y.1, u.1, y.2) := by
  simp only [host, Common.under, compiling, MoulinUnaided.EngineWire.relay, lawWith_map, MoulinUnaided.EngineWire.move, lawWith_call, PMF.map_comp]; rfl
theorem host_start (j t W n tb w T l) : host (Φ := Φ) r S π f (.inl (.start j t W)) ((n, tb), w, T, l) =
    (acted (rules r) ((MoulinUnaided.EngineWire.naming limits _).str S t) (mode r S π (bare _)) (fun _ _ u => .pure (none, u)) (.start j t) w ()).map fun y =>
      (Option.map (fun m : _ × _ => ⟨m.1, none, m.2⟩) y.1, (update n w.runs.length (if j ∈ t.old then none else some 8), tb), y.2.1, T, l) := by
  simp only [host, Common.under, compiling, MoulinUnaided.EngineWire.relay, lawWith_map, lawWith_seq, MoulinUnaided.EngineWire.move, lawWith_call, moving_look, PMF.pure_bind, moving_start, PMF.bind_map, lawWith_pure,
    List.length_map, PMF.map_bind, comp_def, PMF.pure_map]
  rfl
theorem host_step (c x held v y) (u : Held Φ) : host r S π f (.inl (.step c x held v y)) u =
    (moving r S π f (.reply c x held y) u.2).map fun b => ((stepped u.1.1 c b.1 b.2.1).1, ((stepped u.1.1 c b.1 b.2.1).2, u.1.2), b.2) := by
  simp only [host, Common.under, compiling, MoulinUnaided.EngineWire.relay, lawWith_map, lawWith_seq, MoulinUnaided.EngineWire.move, lawWith_call, moving_look, PMF.pure_bind, PMF.map_bind, List.getElem?_map]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  simp only [stepped, comp]
  cases b.2.1.runs[c]? <;> simp only [Option.map_none, Option.map_some, lawWith_pure, PMF.pure_map] <;> rfl
theorem law_look (u : Held Φ) : lawWith (host r S π f) (MoulinUnaided.EngineWire.op .look) u = .pure (u.2.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), u) := (law_op ..).trans (host_look ..)
theorem law_pass (c) (u : Held Φ) : lawWith (host r S π f) (MoulinUnaided.EngineWire.op (.pass c ())) u = host r S π f (.inl (.pass c ())) u := law_op ..
theorem law_start (j t W) (u : Held Φ) : lawWith (host r S π f) (MoulinUnaided.EngineWire.op (.start j t W)) u = host r S π f (.inl (.start j t W)) u := law_op ..
theorem law_step (c x held v y) (u : Held Φ) : lawWith (host r S π f) (MoulinUnaided.EngineWire.op (.step c x held v y)) u = host r S π f (.inl (.step c x held v y)) u := law_op ..
theorem host_calm {n w l l'} {p : MoulinUnaided.EngineWire.Code (boxed (setup Γ C)) Φ α} (hp : p.Calls loud 0) {u u' : Held Φ} (h : Calm n w l l' u u') :
    Tied (fun a b => a.1 = b.1 ∧ Calm n w l l' a.2 b.2) (lawWith (host r S π f) p u) (lawWith (host r S π f') p u') := by
  refine Tied.calm (fun y u u' m h => ?_) hp h
  obtain ⟨z, v, T, l⟩ := u; obtain ⟨_, _, _, l'⟩ := u'; obtain ⟨rfl, rfl, rfl, rfl, rfl, e, q⟩ := h
  rcases y with y | y
  · cases y <;> first | cases m | skip
    rw [host_look, host_look]; exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, e, q⟩
  simp only [host, Common.under, compiling, lawWith_map]
  refine .map (.map ((Tied.calm (I := fun (a b : World (setup Γ C) × _ × Pools Γ) => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = l ∧ b.2.2 = l' ∧ ∃ q, a.1 = { w with fours := q })
    (fun y a b m t => ?_) (calm_simulated S y z.2) (s := (v, T, l)) (s' := (v, T, l')) ⟨rfl, rfl, rfl, rfl, q⟩).mono fun a _ b _ t => ⟨by rw [t.1], by rw [t.1], t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, e, t.2.2.2.2.2⟩))
  obtain ⟨v, T, _⟩ := a; obtain ⟨_, _, _⟩ := b; obtain ⟨rfl, rfl, rfl, rfl, q, rfl⟩ := t
  cases y <;> first | cases m | skip
  · exact (moving_coin r S π f f' _ _ _ _ _ _).mono fun _ _ _ _ t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  · rw [moving_look, moving_look]; exact .pure ⟨rfl, rfl, rfl, rfl, rfl, _, rfl⟩
end Glaze.Game.Joined.OnEngine.Wire.Squares
