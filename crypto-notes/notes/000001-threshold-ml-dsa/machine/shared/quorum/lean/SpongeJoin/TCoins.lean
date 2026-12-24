import Moulin.TCoins
import SpongeJoin.JRelDef
import SpongeJoin.JCoins
/-! What depends on ML-KEM or on the pad in Moulin/TCoins, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO Fields MM Classical
attribute [local irreducible] envLaw Orc.goodPads

namespace Blk
open Threshold.Moulin.Blk
theorem coins_step {code : Entry → Lang.Proc} {W : Num → Com} (hW : ∀ d, (W d).Fit) (E : Env) (pad : Tbl) (q : Cmd XQ) (w : World Lang.Store)
    (τ τ' : Table Pt Big) (h : ∀ z, ¬ Own z → look τ z = look τ' z) (hf : Free W w τ') (F F' : (Threshold.Ans × World Lang.Store) × Table Pt Big → Rat)
    (ih : ∀ a t t', (∀ z, ¬ Own z → look t z = look t' z) → Free W a.2 t' → F (a, t) ≤ F' (a, t')) :
    ((onto (askE E pad) (step (codeMachine code) W w q)).run (lazy (univ Big)) τ).E F ≤ ((stepP code W E pad w q).run (lazy (univ Big)) τ').E F' := by
  by_cases c : ∃ p, q = .make p ∧ Honest W p ∧ w.ek p = none
  case neg =>
    have e : stepP code W E pad w q = onto (askE E pad) (step (codeMachine code) W w q) := by
      cases q with
      | make p => simp only [stepP, step, if_neg fun h => c ⟨p, rfl, h⟩, onto]
      | _ => rfl
    rw [e]
    exact run_pub _ (asks_onto _ (asks_askE E pad) _) (rets_onto _ (step_keeps _ W w q)) τ τ' h _ _ fun a t t' pa h1 h2 =>
      ih a t t' h1 fun p hp hn => by rw [h2 (.key _) trivial, h2 (.hedge _) trivial]; exact hf p hp (pa p hn)
  case pos =>
    obtain ⟨p, rfl, c⟩ := c
    obtain ⟨f1, f2⟩ := hf p c.1 c.2
    simp only [stepP, step, if_pos c, onto, run, E_bind, iid, E_map, E_pure, onto_map]
    rw [E_lazy_none f1, ← E_y]
    refine E_mono _ fun x => ?_
    rw [E_lazy_none (by simp only [look, reduceCtorEq, if_false]; exact f2), ← E_y]
    refine E_mono _ fun y => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine run_pub (p := fun r => ∃ e, r.2.ek = E2E.upd w.ek p (some e)) _ (LazyTools.asks_map (asks_onto _ (asks_askE E pad) _) _)
      (LazyTools.rets_map _ fun _ => ⟨_, rfl⟩) _ _ (fun z hz => ?_) _ _ fun a t t' ⟨e, pa⟩ h1 h2 => ih a t t' h1 fun p' hp hn => ?_
    · simp only [look]
      rw [if_neg fun (c : Pt.hedge _ = z) => hz (c ▸ trivial), if_neg fun (c : Pt.key _ = z) => hz (c ▸ trivial)]
      exact h z hz
    · rw [pa] at hn
      have ne : p' ≠ p := fun c => by simp [E2E.upd, c] at hn
      have np : party p ≠ party p' := fun z => ne (party_inj hW c.1 hp z).symm
      have := hf p' hp (by simpa only [E2E.upd, if_neg ne] using hn)
      rw [h2 (.key _) trivial, h2 (.hedge _) trivial]
      simpa only [look, reduceCtorEq, if_false, Pt.key.injEq, Pt.hedge.injEq, np] using this
end Blk
end Threshold.Moulin.Ora
