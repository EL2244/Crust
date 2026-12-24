import Moulin.Proof.Majority.Roster.LoneChainLaw
import MoulinUnaided.Proof.Shared.BridgeLaw
import MoulinUnaided.Proof.Whole.Channels.ComCoinLaw
import MoulinUnaided.Proof.Whole.Crs.CoinBase
import MoulinUnaided.Proof.Whole.Crs.Count
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg ofCoins Two Tab lazy lazyT lazyT_bind lazyT_map lazy_bind)
open Common.Hop (val)
open _root_.Common (odds)
open Shared.Gauss.Tool.Hyb (tab avg_comm avg_map avg_bind' val_pure val_bind val_map val_sample val_aside)
open MoulinUnaided.Whole.LatticeCommit (Reply val_call val_below val_table val_left val_stack)
open MoulinUnaided.Whole.SeedLayer (Taking pulled start avg_start)
open MoulinUnaided.Whole.KeyStore (Store Suits)
open MoulinUnaided.Whole.KeyStore.Chain (join join_none tab_left tab_right pure_both val_embed)
variable {G : Setup} {E F : Face G} {α : Type} {D : Finset (Fin 256)}
attribute [local irreducible] crs Engine.Shared.answer layer

section
variable (ν : Naming G) (ρ : Rules G) (V : After E α)
theorem game_run (s : Crs ν.N) (B : Prog (Move E) Move.Reply α) (w : World G) (u : V.σ) (T : Tab V.V) :
    lazy V.ν (B.serve (Engine.Shared.Bridge.host ν ρ V) ((s, Engine.Shared.real ρ), w, u) >>= fun r => Engine.Shared.Bridge.ending ν (fun _ => True) V r.1 r.2) T true =
      gain 0 (Toss.up V) (Engine.Shared.answer ρ (ν.str s) (Engine.Shared.real ρ)) (Toss.pay V) B w (u, T) := by
  induction B generalizing w u T with
  | ret a =>
    rw [gain_ret]
    show lazy V.ν (Engine.Shared.Bridge.ending ν (fun _ => True) V a ((s, Engine.Shared.real ρ), w, u)) T true = _
    simp only [Engine.Shared.Bridge.ending, decide_true, Bool.and_true, id_map', Toss.pay]
  | draw p f ih => rw [gain_draw]; exact (bind_true _ _).trans (congrArg _ (funext fun b => ih b w u T))
  | ask x f ih =>
    refine (congrArg (lazy V.ν · T true) (LawfulMonad.bind_assoc (Engine.Shared.Bridge.host ν ρ V x _) _ _)).trans ?_
    rw [gain_ask, lazy_bind, Engine.Shared.Bridge.host, lazyT_map, PMF.bind_map, bind_true, Toss.lawU_upper, Moulin.Base.mean_map]
    exact congrArg _ (funext fun r => ih _ _ _ _)
theorem under_val (pre : M (Crs ν.N)) (B : E.I × Crs ν.N → Prog (Move E) Move.Reply α) :
    ENNReal.ofReal (Game.chance (Engine.Shared.under ν ρ V (fun _ => pre) (fun s => pure (s, Engine.Shared.real ρ)) fun _ => True) B) =
    avg (distM 0 pre) fun s => avg (lazyT V.ν V.init fun _ => none) fun y =>
      gain 0 (Toss.up V) (Engine.Shared.answer ρ (ν.str s) (Engine.Shared.real ρ)) (Toss.pay V) (B (y.1.1, s)) .empty (y.1.2, y.2) := by
  rw [Game.chance, odds, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine (congrArg (fun p : PMF Bool => p true)
    (Bridge.law_on V.ν _ (Engine.Shared.Bridge.host ν ρ V) (Engine.Shared.Bridge.ending ν (fun _ => True) V) B)).trans ?_
  simp only [play, LawfulMonad.bind_assoc, pure_bind]
  rw [lazy_bind, Bridge.lazyT_draws, PMF.bind_map, bind_true]
  refine congrArg _ (funext fun s => ?_)
  rw [Function.comp_apply, lazy_bind, bind_true]
  exact congrArg _ (funext fun y => game_run ν ρ V s _ _ _ _)
theorem game_val (B : E.I × Crs ν.N → Prog (Move E) Move.Reply α) : ENNReal.ofReal ((game ν ρ V).chance B) =
    avg (distM 0 crs) fun s => avg (lazyT V.ν V.init fun _ => none) fun y =>
      gain 0 (Toss.up V) (Engine.Shared.answer ρ (ν.str s) (Engine.Shared.real ρ)) (Toss.pay V) (B (y.1.1, s)) .empty (y.1.2, y.2) :=
  under_val ν ρ V crs B
end
variable (name : Digest G → Piece) (K : Taking F α) (ρ : Rules G) (k : Supply D G)
theorem run_look (z : Ground K k) : run K ρ k .look z = .pure (seenOf z.1, z) := by
  rw [run, answer_late _ _ _ (show ¬ Peeks z.1 .look from id), Moulin.Engine.answer, lawU_pure, PMF.pure_map]; rfl
abbrev belowH := LatticeCommit.beside (run K ρ k) (cellLaw G)
def gather (z : (Ground K k × Blocks) × Coins G × Coins G) : (Coins G × Written) × Ground K k × Tab (Cell2 G) :=
  ((z.2.1, z.1.2.1), z.1.1, KeyStore.Chain.join (V := fun _ => Val G) (V' := fun _ => Block) z.2.2 z.1.2.2)
theorem val_hub (y : Move (Named F D)) (hy : ∀ c v, y ≠ .pass c v) (t T) (g : y.Reply → Ground K k × Tab (Cell2 G) → ℝ≥0∞) :
    val (belowH K ρ k) g ((coordinatorMove y).via fun z => call (Sum.inl z)) (t, T) =
      avg (step K ρ k y t) fun r => g r.1 (r.2, T) := by
  refine (val_left ..).trans ?_
  cases y with
  | base y => exact val_call (run K ρ k) (.base (.inl y)) _ t
  | start j a => exact val_call (run K ρ k) (.start j a) _ t
  | audit c => exact val_call (run K ρ k) (.audit c) _ t
  | coin e d => exact val_call (run K ρ k) (.coin e d) _ t
  | pass c v => exact absurd rfl (hy _ _)
  | reply c r held off => exact val_call (run K ρ k) (.reply c r held off) _ t
  | look => exact val_call (run K ρ k) .look _ t
theorem plain_step (x : Call F D) (z g) : avg (LatticeCommit.under (belowH K ρ k) (plainT name k) x (gather K k z)) g =
    avg (idealH name K ρ k false x z) fun r => g (r.1, gather K k r.2) := by
  refine (avg_under ..).trans ?_
  rcases x with y | ⟨j, t, s⟩ | p | ⟨e, d, v⟩ | ⟨d, l⟩ | s | s | m
  · by_cases hy : ∀ c v, y ≠ .pass c v
    · have e (T) : plainT name k (.move y) T = (·, T) <$> (coordinatorMove y).via fun z => call (Sum.inl z) := by
        cases y <;> first | exact absurd rfl (hy _ _) | rfl
      rw [e, val_map, idealH, Shared.Gauss.Tool.Hyb.avg_map]
      exact val_hub K ρ k y hy _ _ _
    obtain ⟨c, v, rfl⟩ : ∃ c v, y = .pass c v := by simpa only [not_forall, not_not] using hy
    simp only [plainT, idealH, step, Shared.Gauss.Tool.Hyb.avg_map]
    refine (val_bind ..).trans ((val_below _ _ _ _ Move.look _).trans ?_)
    rw [run_look, avg_pure]
    dsimp only
    split
    · exact (val_map ..).trans ((val_left ..).trans (val_call (run K ρ k) (.pass c v) _ _))
    · exact pure_both rfl
  · simp only [plainT, idealH, step, val_map, Shared.Gauss.Tool.Hyb.avg_map]
    exact val_below _ _ _ _ (Move.start j t) _
  · simp only [plainT, idealH, asked, val_map, Shared.Gauss.Tool.Hyb.avg_map, gather]
    cases z.2.1 p with
    | some v => exact pure_both rfl
    | none =>
      refine (val_table _ _ _ _ (Sum.inl p) _).trans (Eq.trans ?_ (Shared.Gauss.Tool.Hyb.avg_map ..).symm)
      exact tab_left (V := fun _ => Val G) (V' := fun _ => Block) ..
  · simp only [plainT, idealH]
    split
    · rw [Shared.Gauss.Tool.Hyb.avg_map]
      exact (val_map ..).trans (val_below _ _ _ _ (Move.base (F := Below F D) (Sum.inr (some v.2))) _)
    · exact pure_both rfl
  · exact pure_both rfl
  · simp only [plainT, idealH, block, val_map, Shared.Gauss.Tool.Hyb.avg_map, gather]
    cases z.1.2.1.1 s with
    | some v => exact pure_both rfl
    | none =>
      refine (val_table _ _ _ _ (Sum.inr s) _).trans (Eq.trans ?_ (Shared.Gauss.Tool.Hyb.avg_map ..).symm)
      exact tab_right (V := fun _ => Val G) (V' := fun _ => Block) ..
  · exact pure_both rfl
  · simp only [plainT, idealH, Bool.false_eq_true, false_and, if_false, PMF.pure_bind, step, write, avg_bind', Shared.Gauss.Tool.Hyb.avg_map, val_bind,
      val_sample, val_pure]
    refine (val_below _ _ _ _ (Move.coin m.e m.d) _).trans (congrArg _ (funext fun c => congrArg _ (funext fun v => ?_)))
    by_cases h : m.Keys
    · simp only [if_pos h, val_bind, val_pure, val_sample, Shared.Gauss.Tool.Hyb.avg_map]; rfl
    · simp only [if_neg h, val_bind, val_pure, avg_pure]; rfl
theorem plain_host (gate nb) (x) (u : Book G (Slot G)) (T) : (plain (F := F) (α := α) D name gate nb).host x (k, u, T) =
    (fun r => (r.1.1, k, r.1.2, r.2)) <$> (layer (X := Store D G) D name gate nb pledges x u).serve (plainT name k) T :=
  congrArg (fun h => _ <$> Prog.serve h _ T) (funext fun y => funext fun _ => by
    rcases y with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl)
variable (gate : ℕ → ℕ) (A : F.I → Prog (Act (upper F)) Reply α)
theorem plain_run (i w T) : val (run K ρ k) (fun a z => Toss.pay (after K k) a z.2)
      ((plain D name gate ρ.nb).run A ((k.1, i), k.2)) (.empty, ((k.1, w), none), T) =
    val (idealH name K ρ k false) (fun r z => Toss.pay (after K k) r.1 z.1.1.2)
      ((A i).serve (layer (X := Store D G) D name gate ρ.nb pledges) .empty)
      (((.empty, ((k.1, w), none), T), k.first, fun _ => none), fun _ => none, fun _ => none) := by
  refine (val_aside ..).trans ((val_bind _ _ ((A i).serve (plain D name gate ρ.nb).host _) _ _).trans ?_)
  simp only [plain, val_pure]
  refine (val_stack (belowH K ρ k) _ (plainT name k) (plain (α := α) D name gate ρ.nb).host (fun u T => (k, u, T))
    (fun y u T => plain_host name k gate ρ.nb y u T) (fun a _ t => Toss.pay (after K k) a t.1.2)
    (fun a z => Toss.pay (after K k) a z.2.1.2) (fun _ _ _ _ => rfl) _ _ _ _).trans ?_
  have e := val_embed (gather K k) (plain_step name K ρ k) (fun r t => Toss.pay (after K k) r.1 t.2.1.2)
    ((A i).serve (layer (X := Store D G) D name gate ρ.nb pledges) .empty)
    (((.empty, ((k.1, w), none), T), k.first, fun _ => none), fun _ => none, fun _ => none)
  simp only [gather, join_none] at e
  exact e
variable (μ : M (Store D G))
theorem kern_eq : kern 0 (Toss.up (coordinated (pulled K Store.ring μ))) (Engine.Shared.answer ρ ((naming D G).str k.2) (Engine.Shared.real ρ)) =
    run K ρ k := by
  funext y z
  unfold kern run
  rw [Toss.lawU_upper, Toss.lawU_upper, show (coordinated (pulled K Store.ring μ)).around =
    (after K k).around from funext₂ fun x _ => by rcases x with (_ | _ | _) | _ | _ <;> rfl]
  rfl
theorem avg_init (g) : avg (lazyT K.ν (coordinated (pulled K Store.ring μ)).init fun _ => none) g =
    avg (distM 0 μ) fun x => start K fun i w T => g (((x, i), (x, w), none), T) := by
  refine Eq.trans (congrArg (fun p => avg (lazyT K.ν p fun _ => none) g) (show _ = draws μ >>= fun x => K.init >>= fun y =>
    pure ((x, y.1.2), (x, y.2), none) by simp only [coordinated, _root_.map_bind, map_pure])) ((avg_start K μ
    (fun x i w => pure ((x, i), (x, w), (none : Option Coin))) g).trans ?_)
  exact congrArg _ (funext fun x => congrArg _ (funext fun i => funext fun w => funext fun T => avg_pure ..))
attribute [local irreducible] plain in
theorem plain_of : ENNReal.ofReal ((game (naming D G) ρ (coordinated (pulled K Store.ring μ))).chance
    ((plain D name gate ρ.nb).run A)) = avg (distM 0 (supply D μ)) fun k => atIdeal name K ρ k gate A false pledges := by
  rw [game_val, mean_supply, avg_comm (distM 0 μ)]
  refine congrArg _ (funext fun s => (avg_init K μ _).trans (congrArg _ (funext fun x =>
    congrArg _ (funext fun i => funext fun w => funext fun T => ?_))))
  rw [gain, kern_eq K ρ (x, s)]
  exact plain_run name K ρ (x, s) gate A i w T
theorem plain_eq : Plain := fun _ _ _ _ name K ρ gate A => plain_of name K ρ gate A _
end MoulinUnaided.Whole.CrsLayer.Land
