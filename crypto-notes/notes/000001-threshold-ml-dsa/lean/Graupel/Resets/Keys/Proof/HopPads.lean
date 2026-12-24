import Graupel.Adaptive.Keys.Proof.HopPads
import Graupel.Resets.Keys.Proof.Staged
import Graupel.Resets.Proof.HopPads
/-! # Graupel under copies, after influenced keys: pads show nothing but sums -/
noncomputable section
namespace Graupel.Resets.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Judge
open Graupel.Adaptive.After (drawing lawWith_drawing lazy_rest rest_staged Level still_cell)
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law table_countable)
open Graupel.Resets.Wide (Setting Memory Dealt Waiting Ideal table pads setting waiting_follows still_dealing pads_from)
variable {E : Evaluator} (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool)

/-- The two states before the change agree, and no pad was used. -/
def Kept (s : Waiting (Book (Wide.Input E)) (Toss.Record Wide.coins)) (s' : Waiting (Ideal E) (Toss.Record Wide.coins))
    (w : Tab Table'.Ans × Tab Table'.Ans) : Prop :=
  s.Same s' ∧ s.coins = s'.coins ∧ s.pads = .start ∧ s'.pads = (.start, fun _ => none, 0) ∧ Level w
theorem before_pads (P : Setting E) (κ : Dealt) :
    let toss := Toss.host Wide.coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u)))
    Before (simJudge (drawing Table'.law) (drawing Table'.law)) (Wide.waiting P κ (Pad.realHost (pads P) fun z => table (.pad z)) toss)
      (Wide.waiting (π := Ideal E) P κ (fun x s => (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$>
        Pad.idealHost (pads P) (fun z => table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩) toss) (fun _ => Kept) 0 := by
  intro toss
  let j := simJudge (drawing Table'.law) (drawing Table'.law)
  have ls : ∀ (k k' : ℕ) (w : j.W), k ≤ k' → Level w → Level w := fun _ _ _ _ r => r
  let idle {π : Type} (x : Pad.Call (pads P)) (p : π) : Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) (x.Reply × π) :=
    pure (match x with | .pad .. => 0 | .all _ => 0 | .edge .. => 0 | .mark _ => () | .drop .. => (), p)
  have coin (x c) : j.Still (fun _ => Level) 0 (toss x c) (toss x c) :=
    Still.toss (S := Wide.coins) (base := fun z => table (.coin z)) (base' := fun z => table (.coin z)) (f := fun k u => table (.fresh (k, u)))
      (f' := fun k u => table (.fresh (k, u))) ls (fun z => still_cell (.coin z) rfl) (fun a u => still_cell (.fresh (a, u)) rfl) x c
  clear_value toss
  have f := waiting_follows (P := P) κ (j := j) (o := 0) (pad := idle) (pad' := idle) (toss := toss) (toss' := toss)
    (Low := fun _ (a : Book (Wide.Input E) × Toss.Record Wide.coins) (a' : Ideal E × Toss.Record Wide.coins) w =>
      a.2 = a'.2 ∧ a.1 = .start ∧ a'.1 = (.start, fun _ => none, 0) ∧ Level w) (fun _ _ _ _ _ _ r => r)
    (fun _ _ z h k w r => j.mono (still_cell z (by cases z <;> first | rfl | cases h) k w r.2.2.2) fun _ _ _ e => ⟨e.1, r.1, r.2.1, r.2.2.1, e.2⟩)
    (fun _ _ _ _ _ _ _ r => j.ret ⟨rfl, r⟩) (by
      rintro x k p c p' c' w ⟨e, r⟩
      obtain rfl : c = c' := e
      exact j.mono (coin x c k w r.2.2) fun _ _ _ e => ⟨congrArg Prod.fst e.1, congrArg Prod.snd e.1, r.1, r.2.1, e.2⟩)
  exact .parts (fun _ _ _ _ _ _ r => r) (f.up []) (f.commit []) (f.coin .start) (f.gate [])
/-- The last stage on tables that are drawn as they are read is the game on single attempts from a later start. -/
theorem rest_padded {π : Type} (s₀ : π) (good pad) (h : Digest) (p) (κ : Dealt) (s : Waiting π (Toss.Record Wide.coins)) (T) :
    let L (h : Digest) := Wide.padded (named F h) n N C rel s₀ good pad
    rest (σ := Digest × Dealt × Memory E × Waiting π (Toss.Record Wide.coins)) (drawing Table'.law) (fun b _ => indB b)
      (fun x s => (fun r => (r.1, s.1, r.2)) <$> (L s.1).host x s.2) (fun o s => (L s.1).last o s.2) p (h, κ, .start, s) T =
      .ofReal (Game.chance (started (L h) T (κ.handed C) (κ, .start, s)) fun _ => p) := by
  intro L
  have : ∀ z, Countable ((L h).V z) := table_countable
  exact (rest_kept (σ := Dealt × Memory E × Waiting π (Toss.Record Wide.coins)) _ _
    (fun h : Digest => (Wide.padded (named F h) n N C rel s₀ good pad).host)
    (fun h : Digest => (Wide.padded (named F h) n N C rel s₀ good pad).last) h p (κ, .start, s) T).trans
    ((started_chance (L h) T (κ.handed C) (κ, .start, s) fun _ => p).trans
      (lazy_rest Table'.law (L h).host (L h).last p (κ, .start, s) T)).symm
attribute [local irreducible] Tamper.Change.passes in
theorem padding : Padding := fun S E F n N C rel B _ _ _ => by
  beta_reduce
  let H := drawing Table'.law; let j := simJudge H H
  let L := realPads S F n N C rel; let L' := idealPads S F n N C rel
  let Pre (a : Dealt × Memory E × _) (b : Dealt × Memory E × _) (w : j.W) :=
    ∃ κ s s', a = (κ, .start, s) ∧ b = (κ, .start, s') ∧ Kept (E := E) s s' w
  have form (Γ : Game Wide.Handed (Asked S E) Wide.Output) : ENNReal.ofReal (Γ.chance B) =
      avg (lawWith (drawing Γ.ν) (Γ.first ()) fun _ => none)
        fun r => rest (drawing Γ.ν) (fun b _ => indB b) Γ.host Γ.last (B r.1.1) r.1.2 r.2 := by
    rw [ofReal_chance, Game.play, play, lazy_bind, bind_true, lawWith_drawing]
    exact congrArg _ (funext fun r => lazy_rest ..)
  rw [← ENNReal.ofReal_le_ofReal_iff (chance_nonneg ..), form, form]
  have first : j.J (fun _ => none, fun _ => none) (L.first ()) (L'.first ()) fun a b w =>
      ∃ t t', a = (b.1, .inl (false, t)) ∧ b.2 = .inl (false, t') ∧ Pre t t' w := by
    have s := still_dealing (j := j) (T := fun _ => Level) (fun _ _ _ _ r => r) n (fun z => still_cell (.top z) rfl) 0
      (fun _ => none, fun _ => none) ⟨rfl, fun _ => rfl⟩
    refine j.map (j.map (j.map s (post := fun a b w => a.1 = b.1 ∧ Pre a.2 b.2 w) ?_) (post := fun a b w => a.1 = b.1 ∧ Pre a.2 b.2 w) ?_) ?_
    · rintro κ _ w ⟨rfl, r⟩
      exact ⟨rfl, _, _, _, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, r⟩
    · exact fun _ _ _ r => ⟨by rw [r.1], r.2⟩
    · rintro ⟨_, t⟩ ⟨_, t'⟩ w ⟨rfl, r⟩; exact ⟨t, t', rfl, rfl, r⟩
  refine first _ _ ?_
  rintro ⟨_, T⟩ ⟨⟨i, _⟩, T'⟩ ⟨t, t', rfl, rfl, r⟩
  refine rest_staged H _ Pre (fun _ => rfl) ?_ ?_ ?_ _ _ _ _ _ _ r
  · rintro x _ _ w ⟨κ, s, s', rfl, rfl, r⟩
    refine j.map ((before_pads (setting F n N C κ) κ).serve _ _ x (k := 0) r) ?_
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ w ⟨u, rfl, rfl, r⟩
    exact ⟨u, κ, _, _, rfl, rfl, r⟩
  · rintro c _ _ w ⟨κ, s, s', rfl, rfl, r⟩
    exact j.draw _ fun y _ => j.ret ⟨rfl, _, s, s', rfl, rfl, r⟩
  rintro d _ _ ⟨T, T'⟩ ⟨κ, s, s', rfl, rfl, same, cs, p1, p2, e, hT⟩
  obtain rfl : T = T' := e
  refine j.ret fun u => ⟨u, fun p => ?_⟩
  let h := handle F n N d (d.table (.above κ.keys.table))
  have key := ENNReal.ofReal_le_ofReal (pads_from (named F h) n N C rel (fun _ => p) (moved C d κ) hT Pad.uniform ⟨same, cs, p1, p2⟩)
  have key := ((rest_padded F n N C rel _ _ _ h p (moved C d κ) s T).trans_le key).trans_eq
    (rest_padded F n N C rel _ _ _ h p (moved C d κ) s' T).symm
  exact key
end Graupel.Resets.After
