import NunatakCores.Plain.Proof.Late.Room
import NunatakCores.Plain.Proof.Store.Code
import NunatakCores.Proof.Late.Code
import NunatakCores.Proof.Store.Record
/-! # The detached functionality as code over a store, with one cell for each item and one for each attempt -/
noncomputable section
namespace NunatakCores.Plain.Late
open Classical Function Common Common.KeyOnly
open NunatakCores.Late (coupled_both Cell Cells asNonce asCore blank reads sets run run_reads run_reads_pure run_reads_map
  run_sets_late run_sets_early)
open Plain.Store (Turn turned)
open scoped ENNReal
variable {p : Profile} (ω : Widths) {α β γ : Type} (g : Bytes → Out) (key : Key) (t : Turn)

/-- An opening shows the true value under the true challenge alone. -/
def opening {β : Type} [Fintype β] [Nonempty β] (t : Try p) (c : Chal) (v : β) : PMF β := if t.chal = some c then .pure v else unif β
/-- The draw of attempt `a`, given the record. -/
def waiting (s : Seen p) (a : Name) : PMF (Draw p) := (s.start (s.tries a).plan).behind ω key.1.2 (s.tries a).own
/-- The rounding of the nonce in the draw of the attempt that holds it. -/
def arcing (s : Seen p) (n : Name) (v : p.Named) (U : Vec 5 ℤ) : NunatakCores.Late.Code p (Vec 5 (ZMod 8)) :=
  let i := Cell.inr (s.holder n); let L (r) := waiting ω key (s.note (.arc n v U) r) (s.holder n)
  match t with
  | .read => (fun x => arcOf x.items.1 v U) <$> getCell i
  | .drawn => do let r ← sample (unif _); let x ← sample (L r); putCell i (.pure x); pure r
  | .put => do let r ← sample (unif _); putCell i (L r); pure r
/-- The code. -/
def code : (x : Ask p) → Seen p → Unit → NunatakCores.Late.Code p (x.Shows × Unit)
  | .nonce n v v' U, _, _ => sets (unif _) (.inl (.nonce n)) fun y => (turned v v' U y).map asNonce
  | .early n v, _, _ => sets (.pure ()) (.inl (.nonce n)) fun _ => (newNonce v).map asNonce
  | .arc n v U, s, _ => do
    let r ← arcing ω key t s n v U
    putCell (.inl (.nonce n)) ((turned (s.births n).first v U r).map asNonce); pure (r, ())
  | .block b v, _, _ => sets (.pure ()) (.inl (.block b)) fun _ => (newCore v).map asCore
  | .enter a π, s, _ => sets (unif _) (.inr a) ((s.start π).behind ω key.1.2)
  | .showNonce n, _, _ => reads (.inl (.nonce n)) fun x => .pure x.items.1
  | .showBlock b, _, _ => reads (.inl (.block b)) fun x => .pure (x.items.2 b.2)
  | .spoil a, _, _ => reads (.inr a) fun x => .pure x
  | .settle a msg ν, s, _ => reads (.inr a) fun x =>
      .pure ((s.scene ω key.1.2 a ν).top x, chalOf g key.pub.pk msg ((s.scene ω key.1.2 a ν).top x))
  | .low a b c, s, _ => reads (.inr a) fun x =>
      (opening (s.tries a) c ((s.scene ω key.1.2 a (s.tries a).known).low x key.2 c)).map (onSlot b)
  | .resp a c, s, _ => reads (.inr a) fun x => opening (s.tries a) c (x.resp key.2 c)
  | .release a, s, _ => reads (.inr a) fun x => .pure (released ω key s a x)
theorem onStore_code (late : Cell p → Prop) (x : Ask p) (s : Seen p) (u : Unit × Cells p) :
    onStore late (code ω g key t) x s u = run late (code ω g key t x s ()) u.2 := rfl

/-- The answers that draw an attempt when it is settled or spoiled. -/
def lateAns : Answers p (Name → Outcome)
  | .nonce .., _, O | .arc .., _, O => (unif _).map (·, O)
  | .early .., _, O | .block .., _, O => .pure ((), O)
  | .enter .., _, O => (unif _).map (·, O)
  | .showNonce n, s, O => (s.births n).again.map (·, O)
  | .showBlock b, s, O => (newCore (s.named b)).map (·, O)
  | .spoil a, s, O => (waiting ω key s a).map (·, O)
  | .settle a msg ν, s, O => let κ := s.scene ω key.1.2 a ν
    (κ.start.behind ω key.1.2 (κ.own ω key.1.2)).map fun x =>
      ((κ.top x, chalOf g key.pub.pk msg (κ.top x)), update O a (κ.settled ω key.1.2 g key.2 (muOf g key.pub.pk msg) x).1)
  | .low a b c, s, O => (opening (s.tries a) c (O a).1.2.1).map fun v => (onSlot b v, O)
  | .resp a c, s, O => (opening (s.tries a) c (O a).1.2.2).map (·, O)
  | .release a, _, O => .pure ((O a).2, O)

variable {ω} {Q : ℕ} {s : Seen p}
/-- The attempt waits for its settling or its spoil. -/
def Waits (s : Seen p) (a : Name) : Prop := (s.tries a).chal = none ∧ s.hold (.nonce (s.tries a).plan.nonce) = .held a
/-- A call after the entry comes for an attempt that was entered. -/
theorem entered_of_held (w : s.Wf ω Q) {a : Name} (h : s.All a (.held a)) : (s.tries a).number ≠ none := (w.held _ a (h _ (.inl rfl))).1
/-- With `g` drawn first, the nonce and so the draw follow. -/
theorem arc_law (hr : Rounding) (w : s.Wf ω Q) {n a : Name} {v U} (h : s.Allows ω Q (.arc n v U)) (ha : s.hold (.nonce n) = .held a) :
    (waiting ω key s a).map (fun x => (arcOf x.items.1 v U, x)) =
      (unif _).bind fun r => (waiting ω key (s.note (.arc n v U) r) a).map (r, ·) := by
  have pn := (w.holder ha).2
  have e0 : (s.start (s.tries a).plan).born.again = newNonce (s.births n).first := by simp only [Seen.start, pn, Born.again, h.2.1]
  have e1 (r) : ((s.note (.arc n v U) r).start ((s.note (.arc n v U) r).tries a).plan).born.again = turned (s.births n).first v U r := by
    simp only [Seen.start, Seen.note, pn, update_self, turned]
  refine ext_mean fun φ => ?_
  simp only [waiting, Start.behind, Start.solved, mean_map, mean_bind, mean_bind', mean_pure', e0, e1]
  rw [mean_comm (unif _) ω.masks]
  refine congrArg _ (funext fun m => ?_)
  have := congrArg (mean · fun z : Vec 5 (ZMod 8) × Nonce p => mean (unif High) fun u' => mean (planted (s.start (s.tries a).plan).named
    ((16 : Fq) • (key.1.2.app ((8⁻¹ : Fq) • (z.2.xi - up z.2.u)) - image key.1.2 (m.1, -m.2) - (s.tries a).own) + up u')) fun c =>
      φ (z.1, ⟨(z.2, c), m, u'⟩)) (hr p (s.births n).first v U)
  simp only [mean_map, mean_bind] at this
  exact this
end NunatakCores.Plain.Late
