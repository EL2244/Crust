import MoulinUnaided.Proof.Shared.RareCopy
import MoulinUnaided.Proof.Shared.RareLawBase
import MoulinUnaided.Proof.Whole.Crs.Count
open Common Common.Hop MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg Tab)
open Common.Hop (val)
open Common (Layer)
open Shared.Gauss.Tool.Hyb (avg_comm avg_map avg_bind' val_ret val_pure val_draw val_bind val_bind' val_map val_sample val_aside)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Whole.Relaxed (keeping)
open Moulin.Engine.Maj.Com (val_call val_below val_table val_left val_under avg_under)
open MoulinUnaided.Whole.SeedLayer (Taking start)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.KeyStore.Chain (join join_none tab_left tab_right pure_both)
open MoulinUnaided.Whole.CrsLayer.Chain (seenOf)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α κ : Type} {D : Finset (Fin 256)} (name : Moulin.Engine.Digest G → Moulin.Engine.Piece) (K : Taking F α) (ρ : Moulin.Engine.Rules G)
  (k : Supply D G) (π : Moulin.Engine.Trapdoor (naming D G).N)
attribute [local irreducible] Moulin.Engine.crs trapdoors answer CrsLayer.layer

theorem run_seen (z : Ground K) : run K ρ k π .look z = .pure (seenOf z.1, z) := by
  rw [run, answer_look, Moulin.Engine.answer, Moulin.Engine.lawU_pure, PMF.pure_map]; rfl
theorem run_name (g : Moulin.Engine.Coin) (z : Ground K) : run K ρ k π (.base (.inr (some g))) z = .pure (some none, z.1, (z.2.1.1, some g), z.2.2) := by
  rw [run, answer_base, Moulin.Engine.answer, if_pos (show (coordinator (Named F D)).outer (.inr (some g)) from rfl), Moulin.Engine.lawU_map, Moulin.Engine.lawU_base, PMF.map_comp]
  exact (congrArg (PMF.map _) ((Moulin.Engine.Bridge.lawM_ofLaw 0 _).trans (PMF.pure_map _ _))).trans (PMF.pure_map _ _)
theorem run_peek {e : Moulin.Engine.Echo} (he : e ≠ .four) (d : Moulin.Engine.Digest G) (z : Ground K) : run K ρ k π (.coin e d) z = .pure (peek z.1 e d, z) := by
  rw [run, peek]
  split_ifs with h
  · rw [answer_early _ _ _ h, Moulin.Engine.lawU_pure, PMF.pure_map]
  rw [answer_late _ _ _ (show ¬ Peeks z.1 (.coin e d) from h), Moulin.Engine.answer, if_neg fun q => h ⟨he, ?_⟩, Moulin.Engine.lawU_pure, PMF.pure_map]
  have o : e.pieces d.1 = d.1.old := by cases e <;> first | rfl | exact absurd rfl he
  rw [o] at q
  obtain ⟨i, hi⟩ := q.1
  have ne : Moulin.Engine.honest d.1.old ≠ [] := List.ne_nil_of_mem ((mem_sort _).2 hi)
  rw [List.head?_eq_some_head ne, Option.bind_some]
  exact q.2.1 _ ((mem_sort _).1 (List.head_mem ne))
abbrev belowH := Moulin.Engine.Maj.Com.beside (run K ρ k π) (cellLaw G)
def gather (z : Base K × Coins G) : (Coins G × Written) × Ground K × Tab (Cell2 G) :=
  ((z.1.2.2, z.1.2.1.1), z.1.1, KeyStore.Chain.join (V := fun _ => Moulin.Engine.Val G) (V' := fun _ => Block) z.2 z.1.2.1.2)
theorem val_hub (y : Moulin.Engine.Move (Named F D)) (hy : ∀ c v, y ≠ .pass c v) (t T) (g : y.Reply → Ground K × Tab (Cell2 G) → ℝ≥0∞) :
    val (belowH K ρ k π) g ((coordinatorMove y).via fun z => call (Sum.inl z)) (t, T) =
      avg (step K ρ k π y t) fun r => g r.1 (r.2, T) := by
  refine (val_left ..).trans ?_
  cases y with
  | base y => exact val_call (run K ρ k π) (.base (.inl y)) _ t
  | start j a => exact val_call (run K ρ k π) (.start j a) _ t
  | audit c => exact val_call (run K ρ k π) (.audit c) _ t
  | coin e d => exact val_call (run K ρ k π) (.coin e d) _ t
  | pass c v => exact absurd rfl (hy _ _)
  | reply c r held off => exact val_call (run K ρ k π) (.reply c r held off) _ t
  | look => exact val_call (run K ρ k π) .look _ t
theorem plain_step (x : Land.Call F D) (hx : Mild x) (z g) : avg (Moulin.Engine.Maj.Com.under (belowH K ρ k π) (plainT name k) x (gather K z)) g =
    avg (plainH name K ρ k π x z) fun r => g (r.1, gather K r.2) := by
  refine (avg_under ..).trans ?_
  rcases x with y | ⟨j, t, s⟩ | p | ⟨e, d, v⟩ | ⟨d, l⟩ | s | s | m
  · by_cases hy : ∀ c v, y ≠ .pass c v
    · have e (T) : plainT name k (.move y) T = (·, T) <$> (coordinatorMove y).via fun z => call (Sum.inl z) := by
        cases y <;> first | exact absurd rfl (hy _ _) | rfl
      rw [e, val_map, plainH, host, Shared.Gauss.Tool.Hyb.avg_map]
      exact val_hub K ρ k π y hy _ _ _
    obtain ⟨c, v, rfl⟩ : ∃ c v, y = .pass c v := by simpa only [not_forall, not_not] using hy
    simp only [plainT, plainH, host, step, Shared.Gauss.Tool.Hyb.avg_map]
    refine (val_bind ..).trans ((val_below _ _ _ _ Moulin.Engine.Move.look _).trans ?_)
    rw [run_seen, avg_pure]
    dsimp only
    split
    · exact (val_map ..).trans ((val_left ..).trans (val_call (run K ρ k π) (.pass c v) _ _))
    · exact pure_both rfl
  · simp only [plainT, plainH, host, step, val_map, Shared.Gauss.Tool.Hyb.avg_map]
    exact val_below _ _ _ _ (Moulin.Engine.Move.start j t) _
  · simp only [plainT, plainH, host, timely, Land.drawn, val_map, gather]
    cases z.1.2.2 p with
    | some v => exact pure_both rfl
    | none =>
      refine (val_table _ _ _ _ (Sum.inl p) _).trans (Eq.trans ?_ (Shared.Gauss.Tool.Hyb.avg_map ..).symm)
      exact tab_left (V := fun _ => Moulin.Engine.Val G) (V' := fun _ => Block) ..
  · simp only [plainT, plainH, host]
    split
    · refine (val_map ..).trans ((val_below _ _ _ _ (Moulin.Engine.Move.base (F := Below F D) (Sum.inr (some v.2))) _).trans ?_)
      rw [run_name]
      exact pure_both rfl
    · exact pure_both rfl
  · exact pure_both rfl
  · simp only [plainT, plainH, host, Land.block, val_map, Shared.Gauss.Tool.Hyb.avg_map, gather]
    cases z.1.2.1.1.1 s with
    | some v => exact pure_both rfl
    | none =>
      refine (val_table _ _ _ _ (Sum.inr s) _).trans (Eq.trans ?_ (Shared.Gauss.Tool.Hyb.avg_map ..).symm)
      exact tab_right (V := fun _ => Moulin.Engine.Val G) (V' := fun _ => Block) ..
  · exact pure_both rfl
  · simp only [plainT, plainH, host, Land.write, avg_bind', Shared.Gauss.Tool.Hyb.avg_map, val_bind, val_sample]
    refine (val_below _ _ _ _ (Moulin.Engine.Move.coin m.e m.d) _).trans ?_
    rw [run_peek K ρ k π (hx m rfl), avg_pure]
    refine congrArg _ (funext fun v => ?_)
    by_cases h : m.Keys
    · simp only [if_pos h, val_bind, val_pure, val_sample, Shared.Gauss.Tool.Hyb.avg_map]; rfl
    · simp only [if_neg h, val_bind, val_pure, avg_pure]; rfl
variable (gate : ℕ → ℕ) (A : F.I → Prog (Moulin.Engine.Act (upper F)) Reply α) (E : Event G)
def showing : Layer F.I (Reply (F := upper F)) α ((Store D G × F.I) × Moulin.Engine.Crs (naming D G).N) (Moulin.Engine.Move.Reply (F := coordinator (Named F D)))
    (Book G (Slot G)) :=
  let L := plain (F := F) (α := α) D name gate ρ.nb
  ⟨L.σ, L.Z, L.V, L.ν, L.first, L.host, fun _ t => pure t.2.1⟩
theorem showing_eq (i w T) : val (run K ρ k π) (fun u t => if E u (strs k) t.1 then 1 else 0)
      ((showing name ρ gate).run A ((k.1, i), k.2)) (.empty, (w, none), T) =
    val (plainH name K ρ k π) (fun r z => if E r.2 (strs k) z.1.1.1 then 1 else 0)
      ((A i).serve (CrsLayer.layer (X := Store D G) D name gate ρ.nb pledges) .empty) (first K k w T, fun _ => none) := by
  let L := plain (F := F) (α := α) D name gate ρ.nb
  refine (val_aside ..).trans ((val_bind _ _ ((A i).serve L.host _) _ _).trans ?_)
  have stack (B : Prog (Moulin.Engine.Act (upper F)) Reply α) (u S t) : val (belowH K ρ k π) (fun r t => val (belowH K ρ k π)
      (fun u t => if E u (strs k) t.1.1 then 1 else 0) (pure r.2.2.1) t) (B.serve L.host (k, u, S)) t =
      val (Moulin.Engine.Maj.Com.under (belowH K ρ k π) (plainT name k)) (fun r z => if E r.2 (strs k) z.2.1.1 then 1 else 0)
        (B.serve (CrsLayer.layer (X := Store D G) D name gate ρ.nb pledges) u) (S, t) := by
    induction B generalizing u S t with
    | ret a => exact (Shared.Gauss.Tool.Hyb.val_ret ..).trans ((val_pure ..).trans (Eq.symm (Shared.Gauss.Tool.Hyb.val_ret ..)))
    | draw p f ih => exact (Shared.Gauss.Tool.Hyb.val_draw ..).trans ((congrArg _ (funext fun b => ih b u S t)).trans (Shared.Gauss.Tool.Hyb.val_draw ..).symm)
    | ask x f ih =>
      refine (val_bind' ..).trans (Eq.trans ?_ (val_bind' _ _ (CrsLayer.layer (X := Store D G) D name gate ρ.nb pledges x u) _ (S, t)).symm)
      rw [show L.host x (k, u, S) = _ from plain_host x (k, u, S), ← val_under]
      exact (val_map ..).trans (congrArg (val (belowH K ρ k π) · _ t) (funext fun r => funext fun t => ih _ _ _ t))
  refine (stack ..).trans ?_
  have e := (serve_like (name := name) (gate := gate) (nb := ρ.nb) (μ := pledges) (A i) .empty).embed (gather K)
    (plain_step name K ρ k π) (fun r z => if E r.2 (strs k) z.2.1.1 then (1 : ℝ≥0∞) else 0) (first K k w T, fun _ => none)
  simp only [gather, first, join_none] at e
  exact e
section
variable {I Q a I' Q' a' I'' Q'' a'' b b' b'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
def relast (L : Layer I R a I' R' a') (l : b → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) b') : Layer I R b I' R' b' :=
  ⟨L.σ, L.Z, L.V, L.ν, L.first, L.host, l⟩
theorem comp_relast (L : Layer I R a I' R' a') (L' : Layer I' R' a' I'' R'' a'') (l : b → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) b')
    (l' : b' → L'.σ → Prog (Q'' ⊕ L'.Z) (Two R'' L'.V) b'') : (relast L l).comp (relast L' l') =
    relast (L.comp L') fun x s => (l x s.1).serve (L'.inner L.V) s.2 >>= fun r => right (l' r.1 r.2) := by
  have e : (relast L' l').inner L.V = L'.inner L.V := by funext y t; rcases y with x | z <;> rfl
  exact congrArg (fun h => (⟨L.σ × L'.σ, L.Z ⊕ L'.Z, Two L.V L'.V, Common.laws L.ν L'.ν,
    fun i => right (L'.first i) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (L.first y.1).serve h y.2, Law.nest L.host h,
    fun x s => (l x s.1).serve h s.2 >>= fun r => right (l' r.1 r.2)⟩ : Layer I R b I'' R'' b'')) e
end
theorem bottom_eq (s : κ → Moulin.Engine.M (Store D G)) : bottom D name gate K ρ E s =
    (showing name ρ gate).comp ((testing ρ E).comp ((keeping (Named F D) Bool).comp (floorOn K s))) := by
  have e1 := comp_relast (keeping (Named F D) α) (boxedOn D K s) (fun (b : Bool) _ => pure b) fun b _ => pure b
  have e2 := comp_relast (simulator (F := coordinator (Named F D)) (α := α) (naming D G) ρ) ((keeping (Named F D) α).comp (boxedOn D K s))
    (fun u t => pure (decide (E u ((naming D G).str t.1.1) t.2))) fun b _ => pure b
  have e3 := comp_relast (plain (F := F) (α := α) D name gate ρ.nb) ((simulator (F := coordinator (Named F D)) (α := α) (naming D G) ρ).comp
    ((keeping (Named F D) α).comp (boxedOn D K s))) (fun (_ : α) t => pure t.2.1)
    fun u t => pure (decide (E u ((naming D G).str t.1.1.1) t.1.2))
  refine Eq.symm (Eq.trans ?_ e3)
  refine congrArg (showing name ρ gate).comp (Eq.trans ?_ e2)
  exact congrArg (testing ρ E).comp e1
theorem laws : Laws := fun G F α κ D name gate K ρ A E k i => by
  rw [bottom_eq, tools.composes, tools.composes, tools.composes, floor_eq, deals, avg_bind']
  refine congrArg _ (funext fun s => ?_)
  refine (congrArg (start K) (funext fun j => funext fun w => funext fun T =>
    (keeping_eq K _ _ _ w T).trans (testing_eq K ρ E _ s j _))).trans ?_
  rw [avg_bind']
  refine (avg_comm (lazyT K.ν K.init fun _ => none) ..).trans (congrArg _ (funext fun y => ?_))
  rw [Shared.Gauss.Tool.Hyb.avg_map]
  refine (avg_comm (lazyT K.ν K.init fun _ => none) ..).trans (congrArg _ (funext fun π => ?_))
  exact congrArg _ (funext fun z => showing_eq name K ρ (s, Moulin.Engine.Crs.withTrapdoor y π) π gate A E _ _ _)
end MoulinUnaided.Whole.CrsLayer.Fourth
