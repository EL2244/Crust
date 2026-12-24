import Graupel.Proof.Resharing.KeepBook
import Graupel.Proof.Resharing.OutCoins
import Graupel.Proof.UpTool
import Graupel.Statement.Resharing.TrueShares
open Common.Hop Graupel.Proof Graupel.Proof.Text Graupel.Proof.Two.Weights Graupel.Reshare.Out
/-! # Graupel across resharing: the layer into the box of weights, and the three kinds of steps -/
noncomputable section
namespace Graupel.Reshare.Keep
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Reshare.Out Graupel.Reshare.Runs
open Graupel.Proof.Two.Weights (Drawn decode eps)
open Graupel.Proof.Weights (Entries Ora)
open Common (Layer)
open Common.Hop (val)
open Common (avg avg_pure)
open Graupel.Proof.Up (beside)
open Graupel.Proof.Text (serve_then serve_map map_then then_map)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT α β : Type}
attribute [local irreducible] rings

/-! ## The layer -/
/-- A list that fills the first places is an input of the box's oracle. Other lists go to an oracle beside it. -/
def sorted (c : Cell) : Ora box := if h : ∃ e, spread e = c.2 then .inr (c.1, h.choose) else .inl c
def back : (y : Ora box) → y.Ans box → Two.Weights.Drawn | .inl _, v => v | .inr _, v => v
abbrev Beside (L : Line) (CT : Type) := Oracle ⊕ Spot L CT
abbrev Beside.Ans : Beside L CT → Type := Two Oracle.Ans Spot.Ans
abbrev Under (L : Line) (CT : Type) := Prog (Weights.Call box ⊕ Beside L CT) (Two (Weights.Call.Reply box) Beside.Ans)
def ask (x : Weights.Call box) : Under L CT x.Reply := call (Sum.inl x)
def weigh (test : Bool) : Ora box → Under L CT Two.Weights.Drawn
  | .inl c => ask (.ora (.inl c))
  | .inr c => if test then ask (.test c) else ask (.ora (.inr c))
/-- Honest parties test the weights, and the adversary reads them. -/
def down (test : Bool) : (z : Oracles ⊕ Spot L CT) → Under L CT (Cells L CT z)
  | .inl (.inl z) => call (Sum.inr (Sum.inl z)) | .inl (.inr c) => weigh test (sorted c) | .inr c => call (Sum.inr (Sum.inr c))
variable (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)
abbrev Left := Players F × Out.Lasting L kem
abbrev Input' (L : Line) (kem : Kem) := Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT
/-- The streams of a new party, if the tags pass. -/
def gated (r : ℕ) (a : Role L × Digest × Dealing) : Steps E L kem.CT (Option (Party → Option Point)) :=
  a.1.heard r a.1.q.Old a.2.1 .dealt a.2.1 a.2.2.2 >>= fun y => if y then some <$>
    whenever (· ∈ a.1.q.signers) fun j => keys (.point r a.1.me (oldNo j) a.2.1 (¬ a.1.me.party ∈ low (L.t a.1.q.new))) else pure none
def streams (w : Left F) (i : Seat L) (r : ℕ) (a : Role L × Digest × Dealing) :=
  (gated r a).serve (Out.served F cell (keeping F C 2) i) (w.1.trace, w.2)
def summed (a : Role L × Digest × Dealing) (s : Party → Option Point) : Point :=
  ∑ j ∈ a.1.q.signers, if a.1.me.party ∈ low (L.t a.1.q.new) then (s j).getD 0 else (a.2.2.1 j).getD 0 - (s j).getD 0
def ended (w : Left F) (i : Seat L) (r : ℕ) (x : Input' L kem) (y : Out.Moved E L kem.CT × Trace E L × Out.Lasting L kem) :
    (Move.step (S := scheme F) i r x).Reply × Left F := (some (y.1.1, notes w.1.log.pub.1.pk y.1.1), next F w i r x y)
def joining (w : Left F) (i : Seat L) (r : ℕ) (a : Role L × Digest × Dealing) (p : Point) (b : Digest) : Out.Moved E L kem.CT :=
  (.inr (.bytes b), (w.1.core i).put r (.added a.1 a.2.1 p b))
def dropping (w : Left F) (i : Seat L) (r : ℕ) : Out.Moved E L kem.CT := (.inr .dropped, (w.1.core i).put r .idle)
def noted (pts : Points) (a : Role L × Digest × Dealing) (p : Point) : Points :=
  update pts a.2.1 (update (pts a.2.1) a.1.me.party (some p))
/-- The bytes of a new party. The last honest party of a run takes them from the box, which then knows the bad weights. -/
def bytes (table : Table) (key : RQ) (a : Role L × Digest × Dealing) (p : Party → Option Point) : Under L CT Digest :=
  if a.1.me.party ∈ honest C a.1.q.new ∧ Complete C a.1.q.new p then
    ask (.moment a.2.1 a.1.me.party fun _ => farAt C table key a.1.q.new p) >>= fun u => u.elim (sample (unif _)) pure
  else sample (unif _)
abbrev Right := Left F × RQ × Points
def hosted : (x : Move (scheme F)) → Right F → Under L kem.CT (x.Reply × Right F)
  | .oracle z, s => (·, s) <$> down false (.inl z)
  | .step i r x, (w, key, pts) => if h : Allowed F w.1.log i r x ∧ ∃ a, Adds (w.1.core i) r x a then
      (streams F C w i r h.2.choose).via (down true) >>= fun z => z.1.elim
        (let y := ended F w i r x (dropping F w i r, z.2); pure (y.1, y.2, key, pts)) fun s => let a := h.2.choose; let p := summed a s
        (fun b => let y := ended F w i r x (joining F w i r a p b, z.2); (y.1, y.2, key, noted pts a p)) <$>
          bytes C w.1.log.pub.1 key a (noted pts a p a.2.1)
    else (fun y => (y.1, y.2, key, pts)) <$> (Out.hosting F cell (keeping F C 2) (.step i r x) w).via (down true)
  | .corrupt _, s => pure (none, s)
  | .ideal _ x, _ => x.elim
def toBox : Layer (Given F) (Reshare.Moves F) (Forgery (types L kem.EK)) Unit (Weights.Call.Reply box) Bool where
  σ := Right F
  Z := Beside L kem.CT
  V := Beside.Ans
  ν := laws Oracle.dist fun c => c.2.dist
  first _ := (fun y => (y.1, y.2, opened y.2.1.core 0 {j | j.val < L.t 0}, fun _ _ => none)) <$>
    (Out.opening F C cell (starting C 6)).via (down true)
  host := hosted F C
  last _ s := pure (sound (decide (Forked s.1.1.log.Corrupt s.1.1.log.pub.1 s.1.1.core ∧ Both F s.1.1.trace)) s.1.2.2)

/-! ## Fixed tables -/
abbrev Joint' (L : Line) (CT : Type) : Beside L CT ⊕ Ora box → Type := Two Beside.Ans (Ora.Ans box)
variable {F C moment} (G : (z : Beside L kem.CT ⊕ Ora box) → Joint' L kem.CT z)
def weights (c : Cell) : Two.Weights.Drawn := back (sorted c) (G (.inr (sorted c)))
def pulled : (z : Oracles ⊕ Spot L kem.CT) → Cells L kem.CT z
  | .inl (.inl z) => G (.inl (.inl z)) | .inl (.inr c) => weights G c | .inr c => G (.inl (.inr c))
abbrev Held := Weights.State box
def lower : (y : Weights.Call box ⊕ Beside L kem.CT) → Held → PMF (Two (Weights.Call.Reply box) Beside.Ans y × Held) :=
  Up.beside (fun z => G (.inl z)) fun x t => fixed (fun z => G (.inr z)) (Weights.serve box x t)
theorem val_ask (x t X) : Hop.val (lower G) X (ask x) t =
    avg (fixed (fun z => G (.inr z)) (Weights.serve box x t)) fun r => X r.1 r.2 := Up.val_call ..
def Grows (t t' : Held) : Prop := t'.used = t.used ∧ t'.bad = t.bad ∧ (t.won → t'.won)
theorem Grows.refl (t : Held) : Grows t t := ⟨rfl, rfl, id⟩
theorem Grows.trans {t t' t'' : Held} (h : Grows t t') (h' : Grows t' t'') : Grows t t'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun u => h'.2.2 (h.2.2 u)⟩
theorem val_down (b : Bool) (z t) : ∃ t', Grows t t' ∧ (∀ c e, z = .inl (.inr c) → b → sorted c = .inr e → weights G c ∈ t.bad e → t'.won) ∧
    ∀ X, Hop.val (lower G) X (down b z) t = X (pulled G z) t' := by
  rcases z with (z | c) | c
  · exact ⟨t, .refl t, nofun, fun X => (Up.val_call ..).trans (avg_pure ..)⟩
  swap; exact ⟨t, .refl t, nofun, fun X => (Up.val_call ..).trans (avg_pure ..)⟩
  simp only [down, pulled, weights, Sum.inl.injEq, Sum.inr.injEq]
  rcases e : sorted c with y | y
  · exact ⟨t, .refl t, (by rintro _ _ rfl - v; cases e.symm.trans v), fun X => (val_ask G (.ora (.inl y)) t X).trans (avg_pure ..)⟩
  cases b
  · exact ⟨t, .refl t, nofun, fun X => (val_ask G (.ora (.inr y)) t X).trans (avg_pure ..)⟩
  refine ⟨t.tested y (G (.inr (.inr y))), ⟨rfl, rfl, fun u => by simp [Weights.State.tested, u]⟩, ?_,
    fun X => (val_ask G (.test y) t X).trans (avg_pure ..)⟩
  rintro _ _ rfl - v m
  cases e.symm.trans v
  rw [e] at m
  simpa [Weights.State.tested] using .inr m
/-- Code on the cells runs in the same way under the layer. -/
theorem via_le (b) (q : Prog (Oracles ⊕ Spot L kem.CT) (Cells L kem.CT) α) {Φ : α → ℝ≥0∞} {Φ' : α → Held → ℝ≥0∞} {t}
    (h : ∀ a ∈ (fixed (pulled G) q).support, ∀ t', Grows t t' → Φ a ≤ Φ' a t') :
    avg (fixed (pulled G) q) Φ ≤ Hop.val (lower G) Φ' (q.via (down b)) t := by
  induction q generalizing t with
  | ret a => exact (avg_pure ..).trans_le ((h a (by simp [fixed]) t (.refl t)).trans_eq (Hyb.val_pure ..).symm)
  | draw p k ih => exact (Hyb.avg_bind' ..).trans_le ((avg_le_avg fun y m => ih y fun a u =>
      h a ((PMF.mem_support_bind_iff ..).2 ⟨y, m, u⟩)).trans_eq (Hyb.val_draw ..).symm)
  | ask z k ih =>
    obtain ⟨t', g, -, e⟩ := val_down G b z t
    exact (ih _ fun a u t'' g' => h a u t'' (g.trans g')).trans_eq
      ((Hyb.val_bind' _ Φ' (down b z) (fun y => (k y).via (down b)) t).trans (e _)).symm
theorem paths_support {s : Seat L} (hs : s ∉ C) (g) (p : Steps E L kem.CT α) {P : α → Now E L kem.CT → Prop} :
    ∀ l (t : Out.Lasting L kem), Hid C t.2 → Paths F C s p ⟨l, t.2, []⟩ P →
      ∀ y ∈ (fixed g (p.serve (Out.served F cell (keeping F C 2) s) (l, t))).support, P y.1 ⟨y.2.1, y.2.2.2, []⟩ ∧ Hid C y.2.2.2 := by
  induction p with
  | ret a => intro l t hid h y m; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨h, hid⟩
  | draw q f ih =>
    intro l t hid h y m
    obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih b l t hid (h b mb) y m
  | ask x f ih =>
    intro l t hid h y m
    rcases x with z | x | x
    · exact ih _ l t hid (h _ _ rfl) y m
    · exact ih _ _ t hid (h _ _ ⟨rfl, rfl⟩) y m
    · obtain ⟨u, mu, m⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind g _ _) ▸ m)
      simp only [Out.served, keeping, Text.map_twice, fixed_map] at mu
      obtain ⟨u, mv, rfl⟩ := (PMF.mem_support_map_iff ..).1 mu
      exact ih _ _ (t.1, u.2) (Graupel.Out.leaves_fixed g (hid_vault (level := 6) F (by decide) true _ (s, x) hid) u mv)
        (h _ _ ⟨rfl, Graupel.Out.leaves_fixed g (acts_vault (F := F) _ hs hid x) u mv, nofun⟩) y m

/-! ## Rounds 4 and 5, written out -/
variable {w : Left F} {i : Seat L} {r : ℕ} {x : Input' L kem}
theorem adding_eq {a} (h : Adds (w.1.core i) r x a) : stepping F cell (keeping F C 2) w i r x = streams F C w i r a >>= fun z =>
    z.1.elim (pure (dropping F w i r, z.2)) fun s =>
    (fun b => (joining F w i r a (summed a s) b.1, z.2.1, b.2)) <$> keeping F C 2 (i, .draw a.1.me a.1.fresh .bytes a.2.1) z.2.2 := by
  obtain ⟨run, rfl, ok⟩ := h
  show (Prod.map Sum.inr id <$> advance (w.1.core i) r _).serve _ _ = _
  simp only [advance, run]
  rw [if_pos ok, Text.serve_map, serve_then, then_map, streams, gated, serve_then, Text.then_assoc]
  refine congrArg _ (funext fun y => ?_)
  by_cases pass : y.1
  swap; · rw [if_neg pass, if_neg pass]; rfl
  rw [if_pos pass, if_pos pass, serve_then, then_map, Text.serve_map, map_then]
  refine congrArg _ (funext fun z => ?_)
  show _ <$> (_ <$> keeping F C 2 _ _ >>= _) = _
  rw [map_then, then_map]
  rfl
theorem keeping_bytes (hs : i ∉ C) {t : Out.Lasting L kem} (hid : Hid C t.2) (me fresh d) :
    keeping F C 2 (i, .draw me fresh .bytes d) t = (·, t) <$> sample (unif Digest) := by
  obtain ⟨n, e⟩ := hid.coin hs me
  simp only [keeping, vault, e]
  rfl
theorem weighing_eq {o d p z} (h : Weighs (w.1.core i) r x o d p z) : stepping F cell (keeping F C 2) w i r x =
    cell (.inr (d, z)) >>= fun y => (fun t => ((.inr (.tags t.1), (w.1.core i).put r
      (.weighed o d (F.hash (.inr (.view d z))) p (decode y))), t.2)) <$> (o.tags r o.q.New d .weights (F.hash (.inr (.view d z)))).serve
        (Out.served F cell (keeping F C 2) i) (hashed w.1.trace (.inr (.view d z)), w.2) := by
  obtain ⟨b, run, rfl, ok⟩ := h
  show (Prod.map Sum.inr id <$> advance (w.1.core i) r _).serve _ _ = _
  simp only [advance, run]
  rw [if_pos ok, Text.serve_map]
  refine congrArg (Prog.ask _) (funext fun y => ?_)
  show _ <$> (_ <$> o.tags r o.q.New d .weights _).serve _ _ = _ <$> _
  rw [Text.serve_map, Text.map_twice]
  rfl
end Graupel.Reshare.Keep
