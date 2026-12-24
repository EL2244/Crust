import MoulinUnaided.Proof.Whole.Flat.KeyMissInv
open _root_.Common Moulin.Engine MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.CrsLayer.Fourth MoulinUnaided.Whole.CrsLayer.Fourth.Watch
noncomputable section
namespace Shared.Circuit
namespace Stock
namespace Moulin
namespace Four
namespace On
namespace Strung
namespace Fourth
namespace Watch
open Classical
open Finset hiding val
open scoped ENNReal
open MoulinUnaided.Whole.LatticeCommit (Reply piece)
open MoulinUnaided.Whole.SeedLayer (place Taking)
open MoulinUnaided.Whole.KeyStore (Store place_inj)
open MoulinUnaided.Whole.KeyStore.Chain (Sure sure_pure sure_bind sure_map sure_call sure_sample look_cons)
open MoulinUnaided.Whole.CrsLayer.Chain (seenOf seen_some head_seen)
open MoulinUnaided.Whole.CrsLayer.Fourth.Close (Full Tied sure_look sure_still)
open MoulinUnaided.Whole.Lines.Key (pattern)
variable {G : Setup} {F : Face G} {α : Type} {D : Finset (Fin 256)} {name : Digest G → Piece} {K : Taking F α} {ρ : Rules G}
  {k : Supply D G} {π : Trapdoor (naming D G).N} {gate : ℕ → ℕ} {nb : ℕ} {u : MoulinUnaided.Whole.CrsLayer.Book G (MoulinUnaided.Whole.CrsLayer.Slot G)} {z : Base K × Fourth.Coins G}
variable {τ : Watched G} {x : Fin 128} (hG : G.Ok)

theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Watch.sure_and {Q β σ : Type} {R : Q → Type} {h : (y : Q) → σ → PMF (R y × σ)} {p : Prog Q R β} {t P P'}
    (a : Sure h p t P) (b : Sure h p t P') : Sure h p t fun r s => P r s ∧ P' r s := fun r hr => ⟨a r hr, b r hr⟩
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Watch.sure_seen (μ) {P} (e : P (((seenOf z.1.1.1).map fun y => (y.1, y.2.1.back, y.2.2), []), u) z) :
    Sure (plainH name K ρ k π) (MoulinUnaided.Whole.CrsLayer.layer (X := Store D G) D name gate nb μ (.move .look) u) z P := sure_map (sure_look e)
include hG in
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Watch.sure_base (μ) (y : Act (upper F)) (h : Watch.Inv F ρ k π τ u z.1.1.1 x) :
    Sure (plainH name K ρ k π) (MoulinUnaided.Whole.CrsLayer.layer (X := Store D G) D name gate nb μ y u) z fun r z' =>
      (Reached F ρ k π z'.1.1.1 ∧ Stays z.1.1.1 z'.1.1.1) ∧ Tied ρ r.2 z'.1.1.1 :=
  sure_and (sure_grows _ h.reach) (Close.sure_layer hG μ y h.tied)
def _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Watch.behind (x : Fin 128) (p : Prog (Act (upper F)) Reply Unit) (τ : Watched G)
    (T : (e : Empty) → Option (Nothing e)) :
    Prog (Act (upper F)) Reply (Unit × List ℕ) :=
  Prod.fst <$> (p.serve (watch F x).host τ >>= fun r => (watch F x).last r.1 r.2).serve (keeps (watch F x).ν) T
include hG in
attribute [local irreducible] MoulinUnaided.Whole.CrsLayer.layer in
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Watch.sure_behind (p : Prog (Act (upper F)) Reply Unit) (T) (h : Watch.Inv F ρ k π τ u z.1.1.1 x) :
    Sure (plainH name K ρ k π) ((behind x p τ T).serve (MoulinUnaided.Whole.CrsLayer.layer (X := Store D G) D name gate nb pledges) u) z
      fun r z' => ∃ τ' : Watched G, r.1.2 = τ'.2.2 ∧ Watch.Inv F ρ k π τ' r.2 z'.1.1.1 x := by
  induction p generalizing τ u z with
  | ret a => exact sure_pure ⟨τ, rfl, h⟩
  | draw q f ih => exact sure_bind (p := sample q) (sure_sample fun b => ih b h)
  | ask y f ih =>
    by_cases h1 : ∃ c r held off, y = .move (.reply c r held off)
    · obtain ⟨c, r, held, off, rfl⟩ := h1
      refine sure_bind (p := MoulinUnaided.Whole.CrsLayer.layer D name gate nb pledges (.move (.reply c r held off)) u)
        ((sure_and (sure_and (sure_base hG _ _ h) (sure_passed (fine_reply _ c r held off))) (sure_reply _ c r held off)).mono
          fun o z' e => ?_)
      exact sure_bind (p := MoulinUnaided.Whole.CrsLayer.layer D name gate nb pledges (.move .look) o.2)
        (sure_seen _ (ih o.1 (h.heard e.1.1.1.1 e.1.1.1.2 e.1.1.2 e.1.2.2 e.2)))
    by_cases h2 : ∃ c v, y = .move (.pass c v)
    · obtain ⟨c, v, rfl⟩ := h2
      refine sure_bind (p := MoulinUnaided.Whole.CrsLayer.layer D name gate nb pledges (.move .look) u) (sure_seen _ ?_)
      refine sure_bind (p := MoulinUnaided.Whole.CrsLayer.layer D name gate nb pledges (.move (.pass c v)) u)
        ((sure_and (sure_base hG _ _ h) (sure_gate _ c v)).mono fun o z' e => ih o.1 ?_)
      obtain ⟨⟨⟨r, g⟩, t⟩, s, ⟨a, b⟩ | ⟨a, b, run, a₁, a₂⟩⟩ := e
      · rw [if_neg (by rw [a]; nofun)]
        exact h.same r g t s (by rw [b])
      · rw [if_pos a]
        exact h.passed hG r g t s b a₁ a₂
    have step : Sure (plainH name K ρ k π) (MoulinUnaided.Whole.CrsLayer.layer (X := Store D G) D name gate nb pledges y u) z
        fun o z' => Watch.Inv F ρ k π τ o.2 z'.1.1.1 x :=
      (sure_and (sure_base hG _ _ h) (sure_passed (fine_other _ (fun c v e => h2 ⟨c, v, e⟩) fun c r a b e => h1 ⟨c, r, a, b, e⟩))).mono
        fun _ _ e => h.same e.1.1.1 e.1.1.2 e.1.2 e.2.1 e.2.2
    rcases y with (_ | _ | _ | _ | ⟨c, v⟩ | ⟨c, r, held, off⟩ | _) | _
    case move.pass => exact absurd ⟨_, _, rfl⟩ h2
    case move.reply => exact absurd ⟨_, _, _, _, rfl⟩ h1
    all_goals exact sure_bind (step.mono fun o _ e => ih o.1 e)
end Watch
open Classical Shared.Gauss.Tool.Hyb in
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.partsWatch : PartsWatch := fun G F D name gate K ρ k π B x bad hG hρ => by
  unfold atTold atPlain MoulinUnaided.Whole.SeedLayer.start
  rw [← Finset.sum_coe_sort, ← avg_sum]
  refine avg_mono _ fun y => (Hop.avg_le_avg fun r hr => ?_).trans_eq (avg_sum ..)
  obtain ⟨τ, e, i⟩ := Watch.sure_behind (τ := ([], 0, [])) (u := .empty) (z := (first K k y.1.2 y.2, fun _ => none))
    (x := x) hG (B _) (fun _ => none) ⟨.empty hρ,
    ⟨Chain.tame_empty hρ, fun _ _ h => nomatch h⟩, fun _ h => (nomatch h), rfl, rfl, fun _ _ h => nomatch h⟩ r hr
  dsimp only
  split_ifs with m
  · obtain ⟨c, hc, hit⟩ := i.part hG (e ▸ m)
    exact (if_pos hit).ge.trans (Finset.single_le_sum (f := fun c : Fourth.around x =>
      if HitAt ρ bad c r.1.2 (strs k) r.2.1.1.1 then (1 : ENNReal) else 0) (fun _ _ => zero_le) (Finset.mem_univ ⟨c, hc⟩))
  · exact zero_le
end Fourth
end Strung
end On
end Four
end Moulin
end Stock
end Shared.Circuit
