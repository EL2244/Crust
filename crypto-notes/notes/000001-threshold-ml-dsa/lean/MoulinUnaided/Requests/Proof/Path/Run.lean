import MoulinUnaided.Proof.Played.Values
/-! # The run of the path, at each attempt of the first block -/
set_option maxRecDepth 8000
open _root_.Common Moulin.Engine MoulinUnaided.Box MoulinUnaided.Engine.Witness MoulinUnaided.Proof
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Box.Calm MoulinUnaided.Layout MoulinUnaided.Proof.Names MoulinUnaided.Join
open MoulinUnaided.Box.Wit (block0)
open Shared.Games
open Moulin.Engine (Task World Form Scene uncell lawD Face Upper Rules around)
open MoulinUnaided.Engine.Witness (Crew Used plainTape Start Tosses relaysAt)
open MoulinUnaided.Engine.Witness.Calm (keptOf shares)
variable {G : MoulinUnaided.Box.Setup} {z : Engine.Spot → Fp} {σ : Sign → Bool} {t : Engine.Task (eng G)}

variable {e : Entered G} {V : View} {ρ : ℕ}
def TriedAll (e : Entered G) (P : Finset (MoulinUnaided.Box.Party G)) (r : Row) : Prop := let sh := unlisted e.told
  ∃ (f : MoulinUnaided.Layout.Out → Fp) (m α : _), (∀ y, ∑ j ∈ P, unlisted (e.shares j) y = f y) ∧
    entryFrom sh f = (entryFrom sh (0 : MoulinUnaided.Layout.Out → Fp)).plus m α ∧ ∀ j : Fin 4, takenBy sh (0, j) = some 0 ∧ ∃ mw n,
    liveFrom sh f (0, j) = (liveFrom sh (0 : MoulinUnaided.Layout.Out → Fp) (0, j)).plus r (Auth.v m) 0 (2 ^ 41) 0 mw n
theorem tried_all {P no r} (E : Gave z pattern ⟨.batch P ρ no 4⟩ r e V) : TriedAll e P r := by
  obtain ⟨-, e2, e3, e4⟩ := E.task
  obtain ⟨⟨m, α, b, n⟩, f1⟩ := batch_form E.true.1 E.signs.squares e2
  unfold TriedAll
  rw [e4]
  refine ⟨_, m, α, E.sum, (congrArg (·.entry) f1).trans (congrArg (Loading.plus · m α) (entryFrom_map ..)), fun j => ?_⟩
  have hb : V.k.Block ((0, j) : Tn).1 := ⟨1, e2, one_pos⟩
  have tk : V.taken (0, j) = some 0 := if_pos ((E.true.1.2 (.inr (.good (.try (0, j) 0))) ⟨hb, nofun⟩).trans
    (E.signs.good (c := .try (0, j) 0) hb fun _ _ => rfl))
  have tr {S : Type} (f : MoulinUnaided.Layout.Out → S) : (batchFrom V.sh f 1).attempts (0, j) = some (liveFrom V.sh f (0, j)) := by
    rw [batchFrom]; dsimp only; rw [if_pos (show ((0 : Fin 8) : ℕ) < 1 from Nat.one_pos), show takenBy V.sh (0, j) = some 0 from tk]; rfl
  set φ := (cellsOf z V.k).φ V.k ()
  have f2 := congrArg (·.attempts (0, j)) f1
  simp only [Batch.plus, Batch.map, tr, Option.map_some, Option.some.injEq] at f2
  have val (r : RowId) (hr : r ≠ .tag) (i) (hs : V.Shows (.tie (.mask r i))) :
      φ (V.held (.mask r i)) + V.sh (.tie (.mask r i)) = φ (V.masked r i) := by
    rw [View.held, if_neg hr, add_comm]; exact (tied_eq E.true.1.1 hs).symm
  have g1 : gateOn V.r m.v (slice (b 0).1.nonce j) ((b 0).2 j).1.gn ((b 0).2 j).2 =
      fun i => φ (V.masked (.gate (0, j)) (gateIx i)) := funext fun i => by
    rw [← val (.gate (0, j)) nofun _ (shows_gate hb _ fun _ => by rw [tk]; rfl)]
    exact (eq_sub_iff_add_eq.1 ((congrArg (·.test.mask i) f2).trans (mask_plus _ _ _ _))).symm
  have nx (c) : φ (V.nx 0 c) = 0 := (E.signs.nx (i := (0, j)) hb (b := block0) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) c).trans (by simp [Block.nonce, block0, show Nonce.tv (fun k => Nat.testBit 1423 k, fun k => k.val < 3) = 0 by
      decide +kernel])
  obtain ⟨h1, h2⟩ := E.signs.hot (i := (0, j)) hb (c := 0) fun _ _ => rfl
  have x0 : modP (slice (b 0).1.nonce j) = modP 0 := Prod.ext
    (ntts_zero φ (fun _ => nx _) fun i => (gateOn_low ..).symm.trans ((congrFun g1 _).trans (congrArg φ (masked_low ..))))
    (ntts_zero φ (fun _ => nx _) fun i => (gateOn_high ..).symm.trans ((congrFun g1 _).trans (congrArg φ (masked_high ..))))
  have c0 : (((b 0).2 j).1.gn : Fp) + ((b 0).2 j).2 = (Wit.coin True).gn + 0 := by
    refine (congrFun g1 (.inr (.inr (.inr ())))).trans ?_
    rw [View.masked, if_neg (by decide), if_neg (by decide), if_neg (by decide), tk, map_add, Option.getD_some, h1,
      E.signs.gn (i := (0, j)) hb (u := Wit.coin True) (fun _ _ _ => rfl) fun _ => rfl]
  have ht : hots ((b 0).2 j).2 = hots 0 := funext fun i => by
    rw [← h2, comp_apply, ← nth_fin (V.hot (0, j) 0) i, ← Option.getD_some (a := (0 : Fin 2)) (b := 0), ← tk]
    refine Eq.trans ?_ (val (.cell (0, j)) nofun i (shows_mask (r := .cell (0, j)) hb nofun fun t e => by
      rcases e with ⟨e, -⟩ | e <;> cases e; rw [tk]; rfl))
    exact (eq_sub_iff_add_eq.1 ((congrArg (·.cell.mask i) f2).trans (mask_plus _ _ _ _))).symm
  rw [Attempt.plus, gateOn, x0, c0, ht, e3] at f2
  have gn : (Wit.coin True).gn = 2 ^ 41 := by simp only [Wit.coin, true_and]; decide +kernel
  rw [gn] at f2
  exact ⟨tk, _, _, f2⟩
end Moulin.Proof.Wit
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Box.Calm MoulinUnaided.Layout MoulinUnaided.Proof.Names MoulinUnaided.Join
open Moulin.Engine (Task Form Scene uncell lawD Rules)
open MoulinUnaided.Engine.Witness (Crew Start)
open MoulinUnaided.Engine.Witness.Calm (keptOf shares)
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Small
variable {G : MoulinUnaided.Box.Setup} {z : Engine.Spot → Fp} {σ : Sign → Bool} {t : Engine.Task (eng G)} {D : Scene (eng G)}

theorem padded_all (hG : G.Ok) (hE : (eng G).Ok) (ht : t.Ok) (hk : kindOf t ∈ [Kind.keygen, .batch 1]) {ρ : Rules (eng G)} {r}
    (hρ : ρ.lay t = (placing (kindOf t)).layout (kindOf t) r t.to) : let D := scene ρ (pathString G) t
    MoulinUnaided.EngineWire.Played.Ends D fun a out => (∀ j, t = ⟨.make j⟩ → r = (G.cls j).row → MadeZero (entryOf D a out) j) ∧
      ∀ P j no, t = ⟨.batch P j no 4⟩ → TriedAll (entryOf D a out) P r := by
  intro D v hv
  obtain ⟨h, hh⟩ := Small.old_nonempty hE ht
  have hF : (ρ.lay t).Fits t := hρ ▸ Names.fits _ ht (placed t ht) r
  have pl : MoulinUnaided.Engine.Witness.Plain t (ρ.lay t) ((kindOf t).last - 3) := hρ ▸ plain ht (placed t ht) r
  have hD : Start D := ⟨hE, ht, ⟨hF, _, pl⟩, rfl, fun _ _ => In_zero (by norm_num), fun _ _ _ => In_zero (by norm_num)⟩
  have hc : (∀ c i a, pattern (.bit (.cand c) i a) = false) ∧ Ones cells' := ⟨fun _ _ _ => rfl, ones_cells⟩
  obtain ⟨P, h0, cg⟩ : ∃ P : MoulinUnaided.Box.Party G → Engine.O, ∑ j ∈ D.t.old, P j = 0 ∧
      ∀ j, Cong QK (padOf (v j (Calm.opened D fun i => ((loneCrew h).τ i).x))) (P j) :=
    ⟨_, sum_evened ⟨h, hh⟩ _, cong_evened (hv _)⟩
  have val := pad_val (P := P) (D := D) (z := cells') rfl hh
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (live' ht _ D hD rfl hρ val (sign_cells hk) hc).1
  obtain ⟨V, E⟩ := crew_gave (e := entryOf D (keptOf (padCrew h P) D out) out) ht hD rfl hρ (sign_cells hk) hc val (pad_even hD h0) (fun _ => rfl)
    (fun j hj => pad_given hj) ho ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  refine ⟨_, out, pad_calm hD h0 cg ho, fun j hj => by rw [Calm.kept_old out hj], fun j e1 e2 => ?_, fun P j no e1 => ?_⟩
  · subst e1 e2; exact made_zero hG E
  · subst e1; exact tried_all E
end Moulin.Proof.Wit
