import RobustTables.Proof.Chain.Over.Spare
import RobustTables.Proof.Chain.Over.Own
import RobustTables.Proof.Batches.Over.Cover.Pass

/-! # Own points give the messages and entries of the run, under the relation -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
namespace Values
variable {X : Rules F C C'} {ε : ℝ} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}
  {s : Home Y} {e : Eng E} {k : Copy Y E} {G : Y.firm.Front} {W : Y.firm.Held} {V : Vault p} {j : p.Party} {a b : Name}
/-- The point of the mask, from all pieces, is the point that the value and the points of the known pieces give. -/
theorem cover_fill (ok : F.Ok) (r r' : Name → Sets p.Party p.f → Fin 256 → Short) (n : Nonce p.seeds) (hn : n.known = Frame.spread (C' := C') (r a))
    (hr : r' a = update (r a) C' n.hidden) (i : Fin 256) :
    coverAt R r' a i j = F.R.pts₁.fill (F.R.slot₁ (R.slotOf a)) C'.1 (F.R.up₁ ((∑ U, n.known U + n.hidden) i)) (coverAt R r a i) j := by
  refine (Points.point_eq_fill (R.isSlot (R.slotOf a)) C' _ j).trans ?_
  refine (congrFun (Points.fill_congr _ _ _ (y' := coverAt R r a i) fun l hl => F.R.pts₁.point_congr _ fun U hU => by
    rw [hr, update_of_ne fun d : U = C' => hU (d ▸ hl)]) j).trans ?_
  refine congrArg (F.R.pts₁.fill _ C'.1 · _ j) ?_
  rw [hr, Cover.sum_pieces ok fun v : Fin 256 → Short => F.R.up₁ (v i), hn]
  simp only [Pi.add_apply, Finset.sum_apply, map_add, map_sum]
/-- What was named for an attempt lies in the slot of the layout, and the party holds the points that it gives. -/
theorem held (T : Tied E R X ε) (L : Rel X g key c υ ω (s, e) (k, G, W, V)) (h : .attempt a ∈ s.has j) :
    (G.at' (some (.attempt a))).slot = R.slotOf a ∧ Matches C' g.right V j (s.mine j (some (.attempt a))) (G.at' (some (.attempt a))) (.attempt a) := by
  obtain ⟨-, -, -, -, n, hn, M, -⟩ := L.fronts.has j _ h
  obtain ⟨rid, o, i, B, d, z, -, -, -, at', nm, -⟩ := L.fronts.named _ n hn
  obtain ⟨rid', o', ⟨B', t, -, -, rq⟩, i', at'', lt⟩ := L.noted.has j _ h
  have : G.at' (some (.attempt a)) = n := by rw [Front.at', show G.names _ = some n from hn]; rfl
  rw [this]
  refine ⟨?_, M⟩
  obtain ⟨-, -, rfl⟩ := T.joined.names.names _ _ _ _ _ _ ((Cover.at_attempt at').symm.trans (Cover.at_attempt at''))
  rw [nm, Cover.at_attempt at'', T.slots t o' rid' i rq lt]
  rfl
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem fill_zero {H S : Type} [CommRing S] (π : Points H S) (a : S) (B : Finset H) (j : H) : π.fill a B 0 0 j = 0 := by simp [Points.fill]
theorem cover_zero {r : Name → Sets p.Party p.f → Fin 256 → Short} (h : r a = 0) (i : Fin 256) : coverAt R r a i = 0 := by
  funext j; simp [coverAt, h, Points.point]
end Values
open Values

theorem grounds : Grounds := by
  rintro p F Y C C' E R _ _ X code N ε T g key c υ ω ⟨s, e⟩ ⟨k, G, W, V⟩ j b kn o u D L h cuts cut
  have me := mem_singleton_self j
  have ok : F.R.Ok ε := T.joined.fine.ok.rings
  refine Alike.both u (alike_own (fun a ha => ?_) fun a ha i => ?_)
  all_goals obtain ⟨l₁, l₂⟩ := Spare.left_iff T.joined L h.2 cuts cut ha
  all_goals by_cases m : .attempt a ∈ s.has j
  · obtain ⟨sl, -, x₁, x₂, -⟩ := held T L m
    rw [sl] at x₁ x₂
    have own : readPoints s j (some (.attempt a)) = s.mine j (some (.attempt a)) := if_pos fun z hz => Option.some.inj hz ▸ m
    have no : ¬ Omitted Y.firm D a := fun q => l₁.1 q m
    simp only [Ground.nonce, ground, own, Front.at', unnamed, if_neg no]
    exact Prod.ext (funext fun i => (Points.fill_mem (R.isSlot _) _ _ me).trans (x₁ i))
      (funext fun i => congrArg R.twice ((Points.fill_mem (ok.slots _).2.2 _ _ me).trans (x₂ i)))
  · have own : readPoints s j (some (.attempt a)) = {} := if_neg fun q => m (q _ rfl)
    simp only [Ground.nonce, ground, own, Front.at', unnamed, if_pos (l₁.2 m), Option.getD_some, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, fill_zero]
  · obtain ⟨n₁, n₂, -⟩ := Cover.nonce_facts L m
    have no : ¬ Omitted Y.firm D a := fun q => l₁.1 q m
    simp only [if_neg no]
    exact cover_fill T.joined.frame _ _ (V.nonces a) (n₁.trans (by rw [if_neg fun q => l₂.1 q m]))
      ((if_pos m).trans ((if_pos ha).trans (by rw [n₂, if_neg fun q => l₂.1 q m]))) i
  · rw [cover_zero (if_neg m), cover_zero (if_pos (l₂.2 m))]
    simp only [if_pos (l₁.2 m), Pi.zero_apply, map_zero, fill_zero]

end RobustTables.Chain.Onto
