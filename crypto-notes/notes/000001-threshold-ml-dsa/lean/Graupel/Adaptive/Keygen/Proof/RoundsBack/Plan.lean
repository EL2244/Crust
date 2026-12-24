import Graupel.Adaptive.Keygen.Statement.RoundsBack
import Graupel.Adaptive.Keygen.Proof.NetBack.Plan
import Graupel.Adaptive.Keygen.Proof.Wire.Plan
/-! # Part (b) on real messages: the plan -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Moulin.Engine (Crs Trapdoor FirstDraws)
open Graupel.Keygen.Whole (Names Made Point Padded Halves Public Stream handed honest lead)
open Graupel.Keygen.Links (Tools Hosting used guesses)
open Graupel.Keygen.Program (layout rules reduce)
open Net (Seat Base World rivals)
open Wire (Spare Stand Over Notes note noting)
open Rounds (Joint Toss Tag tosses)
open Back.Gather (Low low inCell)
open scoped ENNReal

/-! ## The later rounds over a host below -/
section
variable {Λ : Tools} {T N : ℕ} (h : Party) (loads : Table → Prop) {E : Evaluator} {F : Primitives E} (U : Back.Under T N F)
  (P : Public) (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded) (e : Spare) (y : Tapes)
abbrev Asked (Λ : Tools) (T N : ℕ) (F : Primitives E) := Wire.Call Λ T N F ⊕ Names
abbrev Asked.Ans : Asked Λ T N F → Type := Tamper.Named (Wire.Call.Ans Λ T N F) Names
/-- The host below, with the tables of G and of the secret streams. -/
def sheets : Hosting (Two (Two (After.Reply After.ideal F T N) Stream.Ans) (Wire.Note.Ans Λ)) (Notes Λ × Low U) :=
  under (low U) fun | .inl x, t => (·, t) <$> call x | .inr x, t => noting Λ x t
/-- The layer over the true code of h. -/
def posed (x : Asked Λ T N F) (u : Wire.Desk Λ × Back.Lone) : Lower Λ T N F (x.Ans × Wire.Desk Λ × Back.Lone) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (priming T N loads F Λ h e y x u.1).serve (fun
    | .inl z, l => lower N (Back.alone T N h F P d.made b d.whole o (Back.totalOf d) z l)
    | .inr n, l => (·, l) <$> note n) u.2
/-- The parties hold their true secrets over the key store of the layer, and S holds the true values of the hidden cells. -/
def middle (S : Stand) : (x : Asked Λ T N F) → Wire.Desk Λ → Lower Λ T N F (x.Ans × Wire.Desk Λ)
  | .inr σ, k => pure ((), if k.named then k else { k with named := true, seats := update k.seats h { k.seats h with
      held := handed N (others N h) σ d.whole h, round := 22 } })
  | .inl (.move x), k => (·, k) <$> if Wire.Open Λ T N F k.seats x then lower N (pass T N F x) else pure (refusal T N F x)
  | .inl (.stream z), k => (·, k) <$> lower N (relay T N F P (.inr z))
  | .inl (.hash x), k => (·, k) <$> note (.read (.inl x))
  | .inl (.order i r), k => if i ∉ honest N k.fallen then pure (none, k) else do
      if i ≠ h then primed y k i r
      let a := k.seats i; let z ← k.step T N h loads e (relay T N F P) S i a r; let k' := z.2.2; let a' := k'.seats i
      match z.1, z.2.1 with
      | some m, some p => if k.handle.isSome then pure (some m, k') else do
        let keys ← k.keys N h e (relay T N F P); let v := a.view
        let x ← spread T N (relay T N F P) k (· ≠ h) fun j => coefficientElement fun n => v.opened (.ok n) + (k.seats j).points.1 n
        let x (j : Party) := x j + if j ∈ honest N k.fallen then 0 else
          coefficientElement (Keygen.Whole.through T N h (k.seats h).draw.dealt k.vault.given j).1
        lower N (call (Sum.inl (Sum.inl (Sum.inr (Back.settle d.made b v (Back.totalOf d v) x keys (some p.handle))))))
        pure (some m, { k' with handle := p.handle })
      | some m, none =>
        let g := exacted T (y i).1 a' m
        let m := g.2
        let k' := { k' with seats := update k'.seats i g.1 }
        if i ≠ h then pure (some m, k') else do
        let x ← if a.round = 30 then Wire.searched N h a' else pure k'.commits
        if a.round = 30 then Wire.opening h a' (a.view.check a.held + k'.vault.pad)
        pure (some (if a'.round = 23 then { m with padded := m.padded + used 23 o } else m),
          { k' with commits := x, dealt := k'.dealt || a'.round = 24 })
      | none, _ => pure (none, k')
  | .inl (.fall j), k => if N ≤ j.val ∨ j = h then pure (none, k) else
      lower N (pass T N F (.corrupt j)) >>= (·.elim (pure (none, k)) fun g => do
        let g := (Wire.trim N g.1, g.2.map (Wire.trim N))
        k.shows T N h e j (k.vault.given j) g.1.secrets.share g.1.secrets.keys
        pure (some (k.seats j, if (k.seats j).round = 32 then g else blank T N j), { k with fallen := insert j k.fallen }))
  | .inl (.look z), k => if Wire.Shown k.fallen z then (fun x => (some x, k)) <$> note (.read (.inr z)) else pure (none, k)
  | .inl (.seat j x), k => pure ((), { k with seats := Wire.seated N h false k.fallen k.seats j x })
/-- The real code, where h adds o in round 23 and cannot fall. -/
def owned : (x : Asked Λ T N F) → Stage Λ → Lower Λ T N F (x.Ans × Stage Λ)
  | .inr σ, u => let k := u.desk; pure ((), if k.named then u else { u with desk := { k with
      named := true, seats := update k.seats h { k.seats h with held := handed N (others N h) σ d.whole h, round := 22 } } })
  | .inl (.order i r), u => if i ∉ honest N u.desk.fallen then pure (none, u) else ordered N loads P d b o e y h u i r
  | .inl (.fall j), u => if j = h then pure (none, u) else
      (fun r => (r.1, { r.2 with read := u.read })) <$> acting N loads P d b o e y (.fall j) { u with read := fun _ _ => none }
  | .inl (.seat j x), u => pure ((), { u with desk.seats := Wire.seated N h false u.desk.fallen u.desk.seats j x })
  | .inl x, u => acting N loads P d b o e y x u
/-- The true values for the coins a of h and its streams x. -/
def standing (a : Keygen.Links.Coins × Keygen.Links.Coins) (x : Party → Point) : Stand := ⟨true, a.1.1, a.2.2.1, x, 0, none⟩
end

/-! ## The engine on exact draws, as a caller of the later rounds -/
section
variable (T : ℕ) {N : ℕ} (J : Joint N) {E : Evaluator} (F : Primitives E) (h : Seat N) (real : Bool) (s : Crs (Base N)) (π : Trapdoor (Base N))
/-- The tosses, the tags, the first draws, the fallen parties, and the sum of all rows as h reads it at its own pass. -/
abbrev Porch := Tosses.State (J.plan {h}) × Tab (fun _ : Tag J => Key) × (Seat N → List (Option (FirstDraws (Base N)))) × Option Keygen.Whole.Held
def porch (C : Finset Party) : (x : Calls T F J) → Porch J h → Prog (Asked J.late T N F) Asked.Ans (x.Ans T F J × Porch J h)
  | .inl (.seat j x), u => (·, u) <$> if j = h.party then call (R := Asked.Ans) (.inr fun i => if i = none then u.2.2.2.getD 0 - x else 0)
      else call (R := Asked.Ans) (.inl (.seat j x))
  | .inl x, u => (·, u) <$> call (R := Asked.Ans) (.inl x)
  | .inr (.inl (.inl x)), (t, v) => (fun r => (r.1, r.2, v)) <$> sample (Rounds.tossed J h real x t)
  | .inr (.inl (.inr z)), (t, g, v) => (g z).elim ((fun x => (x, t, update g z x, v)) <$> sample (unif Key)) fun x => pure (x, t, g, v)
  | .inr (.inr (.inl (j, x))), (t, g, f, v) => pure ((), t, g, update f j (f j ++ [x]), v)
  | .inr (.inr (.inr (w, z))), (t, g, f, _) => pure ((), t, g, f, NetBack.total s π (· = h) w f C z)
/-- All parties run the engine on exact draws. The forgery goes on as in the cell, if h had a short reading at its pass. -/
def native (A : Rounds.Adversary T J F) : Prog (Asked J.late T N F) Asked.Ans (Forgery types) :=
  (fun r => if r.2.1.1 ∨ r.2.1.2.1.went h.party = none then { r.1 with sig := ⟨[], 0, fun _ => false⟩ } else r.1) <$>
    (A s).serve (fun x (u : (Prop × Rounds.Front J × Finset Party) × Porch J h) => (fun r => (r.1.1,
      (u.1.1 ∨ x = .late (.fall h.party) ∧ #u.1.2.2 + 1 < T ∨ u.1.2.1.went h.party = none ∧ r.1.2.1.went h.party ≠ none ∧ r.2.2.2.2 = none,
        r.1.2), r.2)) <$> (agreeing (near T F J s u.1.2.1.world) x u.1.2).serve (porch T J F h real s π u.1.2.2) u.2)
      ((False, .start J, ∅), .init _, fun _ => none, fun _ => [], none)
end

/-! ## Steps in the later rounds -/
/-- No call makes the host below forget an answer of the oracles that expand seeds. -/
def Retains {T N : ℕ} {E : Evaluator} {F : Primitives E} (U : Back.Under T N F) : Prop :=
  ∀ x u, ∀ r ∈ (U.answer x u).support, ∀ z a, U.seen u z = some a → U.seen r.2 z = some a
/-- Back.Hosts with this property. -/
def Hosts : Prop := ∀ T N (E : Evaluator) (F : Primitives E) c κ, ∃ (U : Back.Under T N F) (μ : PMF (Table × U.σ)), Retains U ∧
  (∀ y ∈ μ.support, U.fallen y.2 = ∅) ∧ ∀ B, Back.lowered T N F c κ B = mean μ fun y => U.worth (B (y.1, fun _ => none)) y.2
def Setting (p : ∀ (_ : Tools) T N (_ : Party) (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (U : Back.Under T N F),
    Public → Keygen.Whole.Drawn → Halves → Padded → Tapes → Low U → Prop) : Prop :=
  ∀ Λ T N h loads E F U P d b o y l, Retains U → Plays.Fit T N h → o.2.2.2 = 0 → U.fallen l.2 = ∅ → p Λ T N h loads E F U P d b o y l
/-- The layer over the code of h answers as the parties with their true secrets do. -/
def Masks : Prop := Setting fun Λ T N h loads _ F U P d b o y l => ∀ e x (Y : Prog (Asked Λ T N F) Asked.Ans (Forgery types)),
  (mean (lawWith (under (sheets U) (posed h loads P d b o e y)) Y ((.start Λ, false, .start (y h).1 x 0, ∅), fun _ => none, l)) fun r =>
      U.wins (kept N h r.2.1.1.fallen r.1) r.2.2.2.2) ≤
    mean (lawWith (under (sheets U) (middle h loads P d b o e y (standing (y h).2 x))) Y (.start Λ, fun _ => none, l)) fun r =>
      inCell h U r.1 r.2.1.fallen r.2.2.2.2
/-- The points and the commitment of h become real, and the test on the commitments goes. -/
def Guards : Prop := Setting fun Λ T N h loads _ F U P d b o y l => ∀ (Y : Prog (Asked Λ T N F) Asked.Ans (Forgery types)) q M,
  Law.Calls (Wire.isHash Λ T N F) Y q → Law.Calls (Wire.isMessage Λ T N F) Y M →
  (mean Spare.law fun e => mean (unif _) fun x =>
    mean (lawWith (under (sheets U) (middle h loads P d b o e y (standing (y h).2 x))) Y (.start Λ, fun _ => none, l)) fun r =>
      inCell h U r.1 r.2.1.fallen r.2.2.2.2) ≤
    (mean Spare.law fun e => mean (lawWith (under (sheets U) (owned h loads P d b o e y)) Y
      (⟨.start Λ, fun _ _ => none, none⟩, fun _ => none, l)) fun r => inCell h U r.1 r.2.1.desk.fallen r.2.2.2.2) + .ofReal (guesses q M)
/-- Exact draws of the other parties cost a factor near 1, and shares that no honest party holds are not read. -/
def Primes : Prop := ∀ Λ T N h loads (E : Evaluator) (F : Primitives E) c (A : Wire.Adversary Λ T N F), Plays.Fit T N h →
  (solo T N h F c).chance N (others N h) (Wire.wired Λ T N h loads F c false A) ≤
    Real.exp (2 ^ (-70 : ℝ)) * (solo T N h F c).chance N (others N h) (wired T N loads F c Λ h A)

/-! ## Steps in the engine -/
/-- A host for the later rounds that reads a naming through the rows of h alone and refuses the fall of h, with a verdict. -/
structure Later {Λ : Tools} {T N : ℕ} (h : Party) {E : Evaluator} {F : Primitives E} {τ : Type}
    (H : Hosting (Asked.Ans (Λ := Λ) (T := T) (N := N) (F := F)) τ) (φ : Forgery types → τ → ℝ≥0∞) : Prop where
  names : ∀ σ σ' t, (∀ w, handed N (others N h) σ w h = handed N (others N h) σ' w h) → H (.inr σ) t = H (.inr σ') t
  safe : ∀ t, ∀ r ∈ (H (.inl (.fall h)) t).support, r.1 = none
  one : ∀ f t, φ f t ≤ 1
  spoilt : ∀ (f : Forgery types) t, φ { f with sig := ⟨[], 0, fun _ => false⟩ } t = 0
/-- The engine's simulator around the cell gives way to the parties' own code on exact draws. -/
def Natives : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) c (h : Seat N) (A : Rounds.Adversary T J F) τ H φ (t : τ),
  T ≤ N → N ≤ 128 → Later h.party H φ →
  (mean (lawWith H (reduce (Rounds.after T J loads F c h) N N (rivals N h) 0 1 (cell T loads F c J h A) ()) t) fun r => φ r.1 r.2) ≤
    (mean (NetBack.strings N h) fun y => mean (lawWith H (native T J F h false y.1 y.2 A) t) fun r => φ r.1 r.2) + .ofReal (2 ^ (-200 : ℝ))
/-- The tosses become real. -/
def Tosses : Prop := ∀ T N (J : Joint N) (E : Evaluator) (F : Primitives E) (h : Seat N) (A : Rounds.Adversary T J F) qH q M m τ H φ (t : τ) s π,
  N ≤ 128 → Rounds.Counted T J F A qH q M m → Later h.party H φ →
  (mean (lawWith H (native T J F h false s π A) t) fun r => φ r.1 r.2) ≤
    (mean (lawWith H (native T J F h true s π A) t) fun r => φ r.1 r.2) + .ofReal (tosses q m)
/-- The counts of this caller. -/
def Counts : Prop := ∀ T N (J : Joint N) (E : Evaluator) (F : Primitives E) (h : Seat N) (A : Rounds.Adversary T J F) qH q M m real s π,
  Rounds.Counted T J F A qH q M m → Law.Calls (Wire.isHash J.late T N F) (native T J F h real s π A) q ∧
    Law.Calls (Wire.isMessage J.late T N F) (native T J F h real s π A) M
/-- The body of dummy. -/
def carried {T N : ℕ} (loads : Table → Prop) {E : Evaluator} {F : Primitives E} {J : Joint N} (P d b o e y s π who)
    (A : Rounds.Adversary T J F) := ((A s).serve (fun x u => agreeing (near T F J s u.1.world) x u) (.start J, ∅)).serve
    (deck T loads F J P d b o e y s π who) (.init _, fun _ => none, fun _ => [], false, ⟨.start _, fun _ _ => none, none⟩)
/-- In the cell of h, the pads may carry the move and the offset. -/
def Carries : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) (h : Seat N) (U : Back.Under T N F) P d b o e y (l : Low U)
  s π (A : Rounds.Adversary T J F), Retains U → Plays.Fit T N h.party → o.2.2.2 = 0 → U.fallen l.2 = ∅ →
  (mean (lawWith (under (sheets U) (owned h.party loads P d b o e y)) (native T J F h true s π A)
      (⟨.start _, fun _ _ => none, none⟩, fun _ => none, l)) fun r => inCell h.party U r.1 r.2.1.desk.fallen r.2.2.2.2) ≤
    mean (lawWith (sheets U) (carried loads P d b o e y s π (· = h) A) (fun _ => none, l)) fun r =>
      ind (¬ r.1.2.2.2.2.1) * inCell h.party U r.1.1.1 r.1.2.2.2.2.2.desk.fallen r.2.2.2
/-- The split by the party that never falls, with the test on the last echo and exact draws of all other parties in the engine. -/
def Parts : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) c shown A qH q M m,
  2 ≤ T → T ≤ N → N ≤ 128 → ¬ shown default → (∀ s, Discreet T F J shown ∅ (A s)) → Rounds.Counted T J F A qH q M m →
  Rounds.forge T J loads F c 1 A ≤ Real.exp (N * 2 ^ (-75.79 : ℝ)) * ∑ h : Seat N with h.val < T,
    ((((Keygen.Program.rest (Rounds.after T J loads F c h) N N (rivals N h) 0).after layout).real (rules N N (rivals N h) 0 1)).chance
      (cell T loads F c J h A) + tosses q m + 2 * guesses q M)
/-- One cell lies inside the run on dummy secrets that keeps this cell alone. -/
def Gathers : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) c (h : Seat N) (A : Rounds.Adversary T J F) qH q M m κ
  (U : Back.Under T N F) u t, Retains U → Plays.Fit T N h.party → U.fallen u = ∅ → Rounds.Counted T J F A qH q M m →
  U.worth (Back.trueAll T N h.party F c (wired T N loads F c J.late h.party
      (reduce (Rounds.after T J loads F c h) N N (rivals N h) 0 1 (cell T loads F c J h A))) κ (t, fun _ => none)) u ≤
    (mean (NetBack.strings N h) fun y => U.worth (dummy T loads F J y.1 y.2 (· = h) (lead N · = h.party) κ A (t, fun _ => none)) u) +
      .ofReal (tosses q m + guesses q M + 2 ^ (-200 : ℝ))
/-- On a string with no short kernel, any short reading serves as well as that of h. -/
def Widens : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) (h : Seat N) (A : Rounds.Adversary T J F) κ
  (U : Back.Under T N F) u t s π, T ≤ N → N ≤ 128 → h.val < T → U.fallen u = ∅ → NetBack.Kernel s →
  U.worth (dummy T loads F J s π (· = h) (lead N · = h.party) κ A (t, fun _ => none)) u ≤
    U.worth (dummy T loads F J s π (fun _ => True) (lead N · = h.party) κ A (t, fun _ => none)) u
end Graupel.Adaptive.Keygen.RoundsBack
