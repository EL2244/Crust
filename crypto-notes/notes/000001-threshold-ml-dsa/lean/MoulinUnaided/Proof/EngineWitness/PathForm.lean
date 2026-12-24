import MoulinUnaided.Proof.Box.CalmBaseLines
import MoulinUnaided.Proof.Box.CalmBatchTry
import MoulinUnaided.Proof.EngineWitness.PathRun
open Common MoulinUnaided.Box
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Box.Calm MoulinUnaided.Layout MoulinUnaided.Proof.Names MoulinUnaided.Join
open MoulinUnaided.Box.Wit (key1 signs1 block0 made_member sum_first spread lift)
open Shared.Games
open Moulin.Engine (Task)
variable {G : Setup} {ι : Type} {P : Finset (Party G)} {f : Party G → MoulinUnaided.Layout.Out → Fp} {g : MoulinUnaided.Layout.Out → Fp} {sh : Lab → Fp}

section
variable (hs : ∀ x, ∑ j ∈ P, f j x = g x)
include hs
theorem shared_row {r ix} {tie t v : ι → Fp} {α} (e : rowFrom g r ix tie = (Row.blank t).plus v α) :
    Shared P (fun j => rowFrom (f j) r ix tie) t v α := by
  rw [Row.blank_plus] at e
  obtain ⟨rfl, e2, e3, e4⟩ := MoulinUnaided.Box.Row.mk.inj e
  exact ⟨fun _ _ => rfl, funext fun i => (Finset.sum_apply ..).trans ((hs _).trans (congrFun e2 i)),
    funext fun l => (Finset.sum_apply ..).trans ((hs _).trans (congrFun e3 l)), fun l k => (hs _).trans (congrFun₂ e4 l k)⟩
theorem move_shared {t base mb ω α α'} (e : moveFrom sh g = (Conversion.blank t).plus base mb ω α α') :
    MoveShared P (fun j => moveFrom sh (f j)) base mb ω :=
  ⟨fun i => ⟨_, _, shared_row hs (congrArg (·.tie i) e), fun _ => rfl⟩, fun i => ⟨_, _, shared_row hs (congrArg (·.ω i) e)⟩⟩
theorem entry_shared {t k β} (e : entryFrom sh g = (Loading.blank t).plus k β) : EntryShared P (fun j => entryFrom sh (f j)) k :=
  ⟨funext fun p => (Finset.sum_apply ..).trans (Eq.trans (by rcases p with _ | _ | _ <;> exact hs _)
    ((congrArg (·.k p) e).trans (zero_add _))), fun b => ⟨_, _, shared_row hs (congrArg (·.key b) e)⟩⟩
end
theorem curved_zero (hG : G.Ok) {ρ} {y : Party G → Mv Fq} (h : ∀ j ∈ G.on ρ, y j = 0) : Curved ρ 0 y := fun _ L =>
  (onCurve_const hG 0).congr (by rw [show (0 : Mv ℤ).modq = 0 from Prod.ext (funext fun _ => Int.cast_zero)
    (funext fun _ => Int.cast_zero), map_zero]) fun j hj => by rw [h j (mem_sdiff.1 hj).1, map_zero]
def pattern : Sign → Bool
  | .bit (.U _ j) p a => ((Wit.coin True).1 j).val.testBit (2 * p.val + a.val)
  | .e _ n j => (block0.2 n).1 j
  | .lc _ n j => (block0.2 n).2 j
  | .sg .. => true
  | _ => false
variable {z} {h : Party G} {e : Entered G} {V : View} {key : StoredShare} {k : Pair} {ρ no : ℕ}
theorem Entry.sent {t} (E : Entry z pattern t h e V) (hh : h ∈ t.old) {base mb ω}
    (M : MoveShared t.old (fun j => moveFrom V.sh (unlisted (e.shares j))) base mb ω) :
    ∑ j ∈ t.old, (moveFrom V.sh (unlisted (e.shares j))).sent (Least t.old j) (upMv (e.wide j)) = (base, spread mb) - lift 0 := by
  rw [M.sent ⟨h, hh⟩, sum_eq_zero fun j hj => by rw [E.wide j hj]; rfl]
theorem modP_inj {x y : Pair} (hx : InRange x) (hy : InRange y) (e : modP x = modP y) : x = y := by
  have key {n} {a b : Fin n → ℤ} (ha : size a ≤ 4) (hb : size b ≤ 4) (e : ∀ i, (a i : Fp) = b i) : a = b := funext fun i => by
    have h1 := (le_sup (f := fun i => (a i).natAbs) (mem_univ i)).trans ha
    have h2 := (le_sup (f := fun i => (b i).natAbs) (mem_univ i)).trans hb
    rw [← Calm.centred (x := a i) (by rw [Int.abs_eq_natAbs]; show _ < 16476570255361; omega),
      ← Calm.centred (x := b i) (by rw [Int.abs_eq_natAbs]; show _ < 16476570255361; omega), e]
  exact Prod.ext (key hx.1 hy.1 (congrFun (congrArg Prod.fst e))) (key hx.2 hy.2
    (congrFun (congrArg Prod.snd e)))
theorem mask_plus {S : Type} (r : MoulinUnaided.Box.Row ι S) (v : ι → Fp) (α i) : ((r.map fun _ => (0 : Fp)).plus v α).mask i = v i - r.tie i := by
  simp [Row.plus, Row.put, Row.map]
theorem ntts_zero (φ : Lin →ₗ[Fp] Fp) {n} {v : Vec n Fp} {u : Vec n Lin} (h0 : ∀ i, φ (u i) = 0)
    (e : ∀ i, ntts v i = φ (ntts u i)) : v = fun _ => ((0 : ℤ) : Fp) := by
  rw [← Alg.intts_ntts v, funext e, show (fun i => φ (ntts u i)) = ntts 0 from funext fun i => by simp [ntts, ntt, poly, h0],
    Alg.intts_ntts, Int.cast_zero]
  rfl
theorem gateOn_low (r m x gn gr i) : gateOn r m x gn gr (.inl (.inl i)) = ntts (modP x).1 i := by
  rw [gateOn, tested, Sum.elim_inl, Sum.elim_inl]
theorem gateOn_high (r m x gn gr i) : gateOn r m x gn gr (.inl (.inr i)) = ntts (modP x).2 i := by
  rw [gateOn, tested, Sum.elim_inl, Sum.elim_inr]
theorem masked_low (V : View) (t : Tn) (i) : V.masked (.gate t) (gateIx (.inl (.inl i))) = ntts (slice (V.nx t.1) t.2).1 i := by
  rw [View.masked, if_pos (by show i.val < 2816; omega)]; exact whole_low _ i
theorem masked_high (V : View) (t : Tn) (i) : V.masked (.gate t) (gateIx (.inl (.inr i))) = ntts (slice (V.nx t.1) t.2).2 i := by
  rw [View.masked, if_pos (by show 1280 + i.val < 2816; omega)]; exact whole_high _ i
theorem tried (E : Entry z pattern ⟨.batch P ρ no 4⟩ h e V) : ∃ m mw n, EntryShared P (fun j => (batchOf 1 e j).entry) m ∧
    let y (j : Party G) := liveFrom V.sh (unlisted (e.shares j)) (0, 0); let tie := tiesOf V.sh (.gate (0, 0)) gateIx
    (∀ j, (batchOf 1 e j).attempts (0, 0) = some (y j)) ∧ SharedTry P y tie (G.cls ρ).row m.v 0 (Wit.coin True).gn 0 mw n := by
  obtain ⟨-, e2, e3, e4⟩ := E.task
  have hb : V.k.Block ((0, 0) : Tn).1 := ⟨1, e2, one_pos⟩
  have tk : V.taken (0, 0) = some 0 := if_pos ((E.true.1.2 (.inr (.good (.try (0, 0) 0))) ⟨hb, nofun⟩).trans
    (E.signs.good (c := .try (0, 0) 0) hb fun _ _ => rfl))
  have tr {S : Type} (f : MoulinUnaided.Layout.Out → S) : (batchFrom V.sh f 1).attempts (0, 0) = some (liveFrom V.sh f (0, 0)) := by
    rw [batchFrom]; dsimp only; rw [if_pos (by decide), show takenBy V.sh (0, 0) = some 0 from tk]; rfl
  obtain ⟨⟨m, α, b, n⟩, f1⟩ := batch_form E.true.1 E.signs.squares e2
  set φ := (cellsOf z V.k).φ V.k ()
  have f2 := congrArg (·.attempts (0, 0)) f1
  simp only [Batch.plus, Batch.map, tr, Option.map_some, Option.some.injEq] at f2
  have val (r : RowId) (hr : r ≠ .tag) (i) (hs : V.Shows (.tie (.mask r i))) :
      φ (V.held (.mask r i)) + V.sh (.tie (.mask r i)) = φ (V.masked r i) := by
    rw [View.held, if_neg hr, add_comm]; exact (tied_eq E.true.1.1 hs).symm
  have g1 : gateOn V.r m.v (slice (b 0).1.nonce 0) ((b 0).2 0).1.gn ((b 0).2 0).2 =
      fun i => φ (V.masked (.gate (0, 0)) (gateIx i)) := funext fun i => by
    rw [← val (.gate (0, 0)) nofun _ (shows_gate hb _ fun _ => by rw [tk]; rfl)]
    exact (eq_sub_iff_add_eq.1 ((congrArg (·.test.mask i) f2).trans (mask_plus _ _ _ _))).symm
  have nx (c) : φ (V.nx 0 c) = 0 := (E.signs.nx (i := (0, 0)) hb (b := block0) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) c).trans (by simp [Block.nonce, block0, show Nonce.tv (fun k => Nat.testBit 1423 k, fun k => k.val < 3) = 0 by
      decide +kernel])
  obtain ⟨h1, h2⟩ := E.signs.hot (i := (0, 0)) hb (c := 0) fun _ _ => rfl
  have x0 : modP (slice (b 0).1.nonce 0) = modP 0 := Prod.ext
    (ntts_zero φ (fun _ => nx _) fun i => (gateOn_low ..).symm.trans ((congrFun g1 _).trans (congrArg φ (masked_low ..))))
    (ntts_zero φ (fun _ => nx _) fun i => (gateOn_high ..).symm.trans ((congrFun g1 _).trans (congrArg φ (masked_high ..))))
  have c0 : (((b 0).2 0).1.gn : Fp) + ((b 0).2 0).2 = (Wit.coin True).gn + 0 := by
    refine (congrFun g1 (.inr (.inr (.inr ())))).trans ?_
    rw [View.masked, if_neg (by decide), if_neg (by decide), if_neg (by decide), tk, map_add, Option.getD_some, h1,
      E.signs.gn (i := (0, 0)) hb (u := Wit.coin True) (fun _ _ _ => rfl) fun _ => rfl]
  have ht : hots ((b 0).2 0).2 = hots 0 := funext fun i => by
    rw [← h2, comp_apply, ← nth_fin (V.hot (0, 0) 0) i, ← Option.getD_some (a := (0 : Fin 2)) (b := 0), ← tk]
    refine Eq.trans ?_ (val (.cell (0, 0)) nofun i (shows_mask (r := .cell (0, 0)) hb nofun fun t e => by
      rcases e with ⟨e, -⟩ | e <;> cases e; rw [tk]; rfl))
    exact (eq_sub_iff_add_eq.1 ((congrArg (·.cell.mask i) f2).trans (mask_plus _ _ _ _))).symm
  rw [Attempt.plus, gateOn, x0, c0, ht, e3] at f2
  refine ⟨m, (n (0, 0)).1, (n (0, 0)).2, ?_, fun j => by rw [batchOf, e4, tr], shared_row E.sum (congrArg (·.test) f2),
    ⟨_, shared_row E.sum (congrArg (·.cell) f2)⟩, fun g => shared_row E.sum (congrArg (·.digit g) f2),
    fun g => ⟨_, shared_row E.sum (congrArg (·.cover g) f2)⟩, fun l => ?_⟩
  · simp only [batchOf, e4]
    exact entry_shared E.sum (t := fun b => tiesOf V.sh (.key b) (keyIx ∘ .inl)) (congrArg (·.entry) f1)
  · have := shared_row E.sum (congrArg (·.cover (l.castLE (by decide))) f2)
    simp only [liveFrom, Attempt.map, Row.map, rowFrom, if_pos (show (l.castLE (by decide) : Fin 429).val < 3 from l.2)] at this ⊢
    exact this
end Moulin.Proof.Wit
