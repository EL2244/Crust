import MoulinCores.Proof.Engine.Relation
import MoulinCores.Proof.Lift.Basics

/-! # The entry of a signer's terms: what the game on ideal batches does, and the values that tie both sides -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over
namespace Enter
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C')

/-- The calls for one attempt, with the named values `v` and the offset `R`. -/
def calls (n : ℕ) (j : p.Party) (v : F.Index → p.Named) (R : F.Index → Vec 6 Fq) (a : F.Index) : F.Relay C C' (Vec 6 Fq) := do
  (List.finRange p.slots).forM fun b => do let _ ← ideal' (.act n (.block a b (v a)))
  let _ ← ideal' (.act n (.start a))
  (·.getD 0) <$> ideal' (.act n (.enter a j (R a) 0))
/-- New blocks and a dither, the noise, and a uniform term. -/
abbrev Draw (p : Profile) := ((p.Slot → Core p) × Dither) × Pair × Vec 6 Fq
variable (key : Key) (C) (n : ℕ) (j : p.Party) (r : MoulinCores.Request p) (fresh : Prop) (w : Wire.State (R := F.rings))
/-- The plan of attempt `a`. -/
def planOf (a : ℕ) : Plan p :=
  ⟨p.signers r.crew \ C, r.nonce a, (w.1.book.splits (r.nonce a).1).elim ⟨0, 0⟩ (· (r.nonce a).2), fun b => (r.blockAt n a b).1⟩
/-- The attempt before the entry: new if `fresh`. -/
def before (a : ℕ) (x : Draw p) : Try p := if fresh then { plan := planOf C n r w a, dither := x.1.2 } else w.2.1.tries (n, a)
/-- The blocks before the entry. -/
def coreAt (a : ℕ) (x : Draw p) (β : Block p) : Core p :=
  if fresh ∧ β.1 = (n, a) ∧ r.carried a β.2 = none then x.1.1 β.2 else w.2.1.cores β
/-- The term that the vault shows. -/
def termOf (R : Vec 6 Fq) (a : ℕ) (x : Draw p) : Vec 6 Fq :=
  let t := before C n r fresh w a x
  if insert j t.entered = t.plan.honest then
    image key.1.2 (t.noise + x.2.1) + (fun i => (t.dither.modq i - (coreAt n r fresh w a x (t.plan.block i)).residue i) * 16⁻¹) + R - t.terms
  else x.2.2
/-- The draws for one attempt. -/
def drawOf (v : p.Named) (a : ℕ) : PMF (Draw p) := do
  let c ← if fresh then do
      let c ← each p.slots fun b => if r.carried a b = none then coreDraw v else pure ⟨default, 0, default⟩
      pure (c, ← unif Dither)
    else pure (fun _ => ⟨default, 0, default⟩, 0)
  let y ← Draws.law p ((planOf C n r w a).split.share (w.2.1.nonces (r.nonce a)).x j)
  pure (c, y, ← unif (Vec 6 Fq))
/-- The state before the calls. -/
structure Ready : Prop where
  (key : ∃ k, w.1.book.key = some k) (request : w.1.book.requests[n]? = some r) (program : r.program = .attempts) (size : r.size ≤ F.most)
  (going : ∀ l ∈ p.signers r.crew \ C, w.1.book.status l n ≠ .idle) (mem : j ∈ p.signers r.crew \ C)
  carried : ∀ a < r.size, ∀ b z, r.carried a b = some z → z.1 ≠ n ∧ .block (z, b) ∈ w.1.book.made
  unentered : ∀ a < r.size, j ∉ w.1.book.entered (n, a) ∧ w.2.2 (n, a) j = 0
  new : fresh → (∀ a b, .block ((n, a), b) ∉ w.1.book.made) ∧ (∀ a, (n, a) ∉ w.1.book.started ∧ w.1.book.entered (n, a) = ∅) ∧
    w.1.book.tries = w.1.book.started.ncard ∧ w.1.book.started.Finite ∧ w.1.book.tries + r.size ≤ N.tries
  old : ¬ fresh → ∀ a < r.size, (∀ b, r.carried a b = none → .block ((n, a), b) ∈ w.1.book.made) ∧ (n, a) ∈ w.1.book.started ∧
    (w.2.1.tries (n, a)).plan = planOf C n r w a ∧ (w.2.1.tries (n, a)).entered = w.1.book.entered (n, a)
/-- The state after the calls, for the draws `x`. -/
structure After (R : F.Index → Vec 6 Fq) (x : F.Index → Draw p) (w' : Wire.State (R := F.rings)) : Prop where
  book : w'.1.book = graft w.1.book w'.1.book ∧ w'.1.book.splits = w.1.book.splits
  desk : w'.1.named = w.1.named ∧ w'.1.marks = w.1.marks ∧ w'.1.lead = w.1.lead ∧ w'.1.tested = w.1.tested
  made : ∀ y, y ∈ w'.1.book.made ↔ y ∈ w.1.book.made ∨ (y.batch = n ∧ r.New n y)
  started : ∀ a, a ∈ w'.1.book.started ↔ a ∈ w.1.book.started ∨ (a.1 = n ∧ a.2 < r.size)
  entered : ∀ a l, l ∈ w'.1.book.entered a ↔ l ∈ w.1.book.entered a ∨ (a.1 = n ∧ a.2 < r.size ∧ l = j)
  tries : w.1.book.tries = w.1.book.started.ncard → w'.1.book.tries = w'.1.book.started.ncard
  vault : w'.2.1.nonces = w.2.1.nonces ∧ w'.2.1.kits = w.2.1.kits
  cores : (∀ β, β.1.1 ≠ n → w'.2.1.cores β = w.2.1.cores β) ∧
    ∀ (a : F.Index) b, a.val < r.size → w'.2.1.cores ((n, a), b) = coreAt n r fresh w a (x a) ((n, a), b)
  others : ∀ a, a.1 ≠ n → w'.2.1.tries a = w.2.1.tries a
  mine : ∀ a : F.Index, a.val < r.size → let t := before C n r fresh w a (x a)
    w'.2.1.tries (n, a) = { t with
      entered := insert j t.entered, noise := t.noise + (x a).2.1, terms := t.terms + termOf C key n j r fresh w (R a) a (x a) }
  noise : ∀ a l, w'.2.2 a l = if h : a.1 = n ∧ a.2 < r.size ∧ a.2 < F.most ∧ l = j then modq (x ⟨a.2, h.2.2.1⟩).2.1.1 else w.2.2 a l
omit C in
/-- The words of a dealer have its residue, whatever bits were named. -/
theorem tie_enter (ok : F.Ok) (o : F.Order) (t : F.Streams) (a : F.Index) (e : Option F.Values) (g d) :
    (tie ((o.dealt (C' := C') t a e).enter (fun g d => (tot o t).xi (a, g, d)) g d) : Fq) = (tot o t).xi (a, g, d) := by
  have few (g : Fin F.e.groups) : #{d | o.dealer (a, g, d) ∈ C'.1} ≤ F.e.f :=
    (card_le_card_of_injOn (F.dealer o.crew o.turn a g) (fun d hd => (mem_filter.1 hd).2)
      (F.dealer o.crew o.turn a g).injective.injOn).trans (C'.2.le.trans ok.engine.2.1)
  have big (ξ : Fq) : (tie (larger ξ) : Fq) = ξ := by rw [(encodes.1 ξ).1, ZMod.natCast_zmod_val]
  simp only [Order.dealt, dif_pos few, Engine.Dealt.enter]
  split_ifs with c c'
  exacts [by rw [c', ZMod.natCast_zmod_val]; rfl, big _, big _]
omit C in
theorem residues_first (ok : F.Ok) {o : F.Order} {t : F.Streams} {a : F.Index} {named : F.Values} {ω ω' : F.e.Words} {i : Place}
    (h : ω (F.e.seat i).1 = firstWords C' o t a (F.e.seat i).1) (h' : ω' (F.e.seat i).1 = wordsOf C' o t named a (F.e.seat i).1) :
    F.e.residues ω i = F.e.residues ω' i := by
  simp only [Engine.residues, Engine.residue, h, h', firstWords, wordsOf, tie_enter ok]
end Enter
open Enter

/-- **The calls of one entry,** for all attempts of the batch. -/
def EnterWire : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (N : Counts) (key : Key) (n : ℕ)
  (j : p.Party) (r : MoulinCores.Request p) (fresh : Prop) (w : Wire.State (R := F.rings)) (o : F.Order) (v : F.Index → p.Named)
  (R : F.Index → Vec 6 Fq) (T : Tab (ZV F C C')), Ready C N n j r fresh w → o.size = r.size →
  Coupled (fun x z => z.1.1 = (fun a : F.Index => if a.val < r.size then termOf C key n j r fresh w (R a) a (x a) else 0) ∧
      After C key n j r fresh w R x z.1.2 ∧ z.2 = T) 1 0
    (each F.most fun a => if a.val < r.size then drawOf C n j r fresh w (v a) a else pure ((fun _ => ⟨default, 0, default⟩, 0), 0, 0))
    (lawWith (ro ν) (serveWire N key (forEach o (calls (C := C) (C' := C') n j v R)) w) T)

/-- **Shares, residues and dithers agree.** -/
def EnterValues : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts)
  (key : Key) l r' n o rid B (r : MoulinCores.Request p) (a : F.Index), Given X → Rel N X key l r' → At l.1.1 l.1.2 r'.1.1.name n o rid B →
  l.1.1.desk.book.requests[n]? = some r → o.Has .attempts a →
  (∀ j, l.1.1.desk.book.status j n ≠ .idle → l.1.1.share j (p.signers o.crew) (r.nonce a) =
    (planOf C n r r'.1.2 a).split.share (r'.1.2.2.1.nonces (r.nonce a)).x j) ∧
  (∀ i, ¬ o.New a (p.slot i) → B.car .residue (a, i) = (r'.1.2.2.1.cores (r.blockAt n a (p.slot i))).residue i) ∧
  ∀ t : F.Streams, ∀ i, ∑ l ∈ p.signers o.crew \ C, ((∑ h with F.holder o.crew i h = l, number ((tot o t).dither a h i) : ℕ) : Fq) =
    (hiddenDither C' o t a).modq i + (o.others (C' := C') t (· ∉ C) a i : Fq)

end MoulinCores.Run
