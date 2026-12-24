import MoulinMajority.Witness.OnBytes.Sec
import MoulinMajority.Witness.PackedOnBytes.PassMachTable
import MoulinMajority.Witness.PackedOnBytes.PassPlan
import MoulinMajority.Witness.PackedOnBytes.ReachWMachArc
import MoulinMajority.Witness.PackedOnBytes.ReachWMachT
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Mach
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit Plain Mute namedOf machTab arc_mapM machs_vwalk_bind)
variable (T₁ T₂ : Table Tri) (b₂ : Fin 256) (v : Sit → Fin 4 → Stream) (g : Oracles) (h : Bytes → Dig)

set_option maxHeartbeats 4000000 in
theorem dith_point (z : GameState Tri) (lo : (Lows kit).σ) (n : ℕ) (y : List Bytes) (r : Row) :
    VWalk kit (machTab (streams2 T₁ T₂ b₂ v) g h) (z, lo) (safely (.dither n y r)) (d₀ r) (z, lo) := by
  refine vwalk_ask kit _ (r := d₀ r) (st' := (z, lo)) ?_ (vwalk_ret kit _ _ _)
  refine (PMF.mem_support_pure_iff _ _).2 ?_
  simp only [machTab, streams2, gs2_dither, Prod.mk.injEq]
  refine ⟨?_, rfl⟩
  unfold d₀
  congr 2
  funext j
  fin_cases j <;> rfl

theorem vault_two (l : Link Tri) (e : ℕ) (he : l.runBelow = .inl e) (r : Broadcast Tri) (p : Private Tri) (hn : l.n = 2) :
    Vault.answer false (.step l r p) = (l.seeds.zipIdx.mapM fun x => safely (.dither x.1 (l.dither x.2) l.task.roundingRow)) >>= fun d =>
      bare (.reply e r { p with named := fun _ => none } (d.getD · 0) 0) := by
  obtain ⟨seat, t, parts, at', first, keys, nonce, rid, dg, nu, seeds, sent, runs, apart, n, start, tries, live, taken, last,
    audited, open'⟩ := l
  dsimp only at he hn
  subst he hn
  simp only [Vault.answer, Sum.elim_inl, show ((2 : ℕ) = 1) = False from eq_false (by decide),
    show ((2 : ℕ) = 23) = False from eq_false (by decide), false_and, if_false, decide_false, List.filter_false,
    List.mapM_nil, pure_bind, Bool.false_eq_true, not_false_eq_true, and_true, if_true]
  rfl

theorem getD_const {α : Type} (L : List α) (a : Pair) (c : ℕ) : ((L.map fun _ => a).getD c 0) = if c < L.length then a else 0 := by
  split_ifs with hc
  · rw [List.getD_eq_getElem _ _ (by simpa using hc)]; simp
  · rw [List.getD_eq_default _ _ (by simpa using hc)]

theorem machs_step_two (l : Link Tri) (e : ℕ) (he : l.runBelow = .inl e) (r : Broadcast Tri) (p : Private Tri) (hn : l.n = 2)
    (z : GameState Tri) (lo : (Lows kit).σ) (y : Response Tri) (z' : GameState Tri)
    (hd : (y, z') ∈ (fixed g ((StepCall.reply e r { p with named := fun _ => none } (dithAt l) 0).answer z)).support) :
    (y, (((), z'), lo)) ∈ (fixed (machTab (streams2 T₁ T₂ b₂ v) g h) (raise (Wit.handler kit (.step l r p) (((), z), lo)))).support := by
  apply handler_of_vwalk
  rw [vault_two l e he r p hn]
  refine machs_vwalk_bind _ (arc_mapM z lo _ _ (fun _ => d₀ l.task.roundingRow) _ fun x _ => dith_point T₁ T₂ b₂ v g h z lo _ _ _) ?_
  refine vwalk_ask kit _ (r := y) (st' := (z', lo)) ?_ (vwalk_ret kit _ _ _)
  apply lowH_bare_point
  have e : (fun c => ((l.seeds.zipIdx.map fun _ => d₀ l.task.roundingRow).getD c 0)) = dithAt l := by
    funext c; rw [getD_const, List.length_zipIdx]; rfl
  rw [e]
  exact hd

theorem arc_wide2 {wd : Sit → Vals} (hw : ∀ j, ∃ c : Fin 64 → Fin 256, ∀ a b : Bytes, wideOf (fun x => gs2 T₁ T₂ b₂ v (label "draw")
      (encode [(gs2 T₁ T₂ b₂ v (label "source") (encode [List.ofFn c, a, b])).read 0 64, text "wide", le 2 x])) = wd j)
    (z : GameState Tri) (lo : (Lows kit).σ) (j : Sit) : ∃ lo' : (Lows kit).σ, lo'.2 = lo.2 ∧ lo'.1.names = lo.1.names ∧
      (wd j, (z, lo')) ∈ (fixed (machTab (streams2 T₁ T₂ b₂ v) g h) (raise (lowH kit (.inr .wideMask) (z, lo)))).support := by
  obtain ⟨c, hc⟩ := hw j
  let u := gs2 T₁ T₂ b₂ v (label "source") (encode [List.ofFn c, lo.1.hedge.1, le 8 lo.1.hedge.2])
  refine ⟨({ sourced lo.1 u with pos := 64 }, lo.2), rfl, rfl, (PMF.mem_support_bind_iff _ _ _).2 ⟨c, by simp, ?_⟩⟩
  refine (PMF.mem_support_pure_iff _ _).2 ?_
  rw [← hc lo.1.hedge.1 (le 8 lo.1.hedge.2)]
  dsimp only [Function.comp]
  refine Prod.ext (congrArg wideOf (funext fun x => ?_)) rfl
  fin_cases x <;> rfl
end MoulinMajority.ByteMove.PkWit.Pass.Mach
