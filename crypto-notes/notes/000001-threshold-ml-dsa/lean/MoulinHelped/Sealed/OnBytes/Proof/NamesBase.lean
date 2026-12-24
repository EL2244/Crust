import MoulinHelped.Sealed.OnBytes.Proof.Plan
import Common.Hops.Proof.HiddenRelay
/-! # Names: the calls on run keys and seeds, and the games between `lazily false` and `lazily true`

`ser` answers the calls below the game. `numbered` takes the names from a list that is drawn ahead and used in order. `veiled` is the
host of Hide, whose private values lie under the numbers. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Naming
open Classical Finset Function Common Common.Hop
open MoulinHelped.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {M : ℕ} {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

/-! ## The calls below the game -/
inductive Ser (G : Setup) | aid (x : Aid G) | table (rid : Dig) (a b : Party G) | known (x : Sown G) | ora (z : Ora) | side (z : Ora)
  | lane (rid : Dig) (p : Party G × Party G)
abbrev Ser.Ans : Ser G → Type | aid x => x.Ans | table .. => PairStreams | known _ => Bool | ora z => z.Ans | side z => z.Ans | lane .. => Lane
def Ser.marked : Ser G → Bool | ora _ | aid (.ask _) | aid (.cell _) => true | _ => false
def ser (late : Bool) : (x : Ser G) → Shelf G → Low G (x.Ans × Shelf G)
  | .aid x, u => up (x.under late u)
  | .table rid a b, u => (·, u) <$> up (if late ∨ ¬ Shut (pairOf a b) then read (.streams rid a b) else do
      read (.base (.streams (← read (.key rid (pairOf a b))) a b)))
  | .known x, u => pure ((u.sown.lookup x).isSome, u)
  | .ora z, u | .side z, u => .ask (.inr z) fun y => .ret (y, u)
  | .lane rid p, u => .ask (.inl (.lane rid p)) fun y => .ret (y, u)
def serGame (G : Setup) (late : Bool) : Game Unit (Ser.Ans (G := G)) Bool := .on (belowLaw G) (pure ((), {})) (ser late) fun b _ => pure b
/-- The cells that a caller does not read itself. -/
def Barred : Cell G → Prop
  | .key .. | .bindKey .. | .streams .. | .seeds .. | .bindSeed .. | .dither .. | .base (.bindSeed ..) | .base (.dither ..) => True
  | .base (.streams _ a b) => Shut (pairOf a b) | .base (.bindKey _ _ p) => Shut p | _ => False
def Ser.barred : Ser G → Bool | aid (.cell c) => decide (Barred c) | _ => false
def Ser.rid : Ser G → Option Dig | table rid .. | aid (.bindKey rid _) | aid (.showKey rid _) => some rid | _ => none
def Ser.sown : Ser G → Option (Sown G) | aid (.bindSeed x _) => some x | _ => none
structure Plain (B : Caller (Ser.Ans (G := G))) (M : ℕ) : Prop where
  (cells : Law.Calls Ser.barred (B ()) 0) (rids : Few Ser.rid (B ()) ∅ M) (sown : Few Ser.sown (B ()) ∅ M)
/-- The game with its caller is a caller of these calls. -/
def Unrolls : Prop := ∀ (G : Setup) (β : Type) (ver : β → GameState G → X Bool) (B : Unit → Calls G β) (v : Gains) M, v.Bounds Call.marked B → Blind B M →
  ∃ (B' : Caller (Ser.Ans (G := G))) (v' : Gains), (∀ late, (lazilyOn G ver late).chance B = (serGame G late).chance B') ∧ Plain B' M ∧
    v'.Bounds Ser.marked B' ∧ v'.hideX 1 0 = v.hideX 1 0 ∧ v'.hideE 1 0 = v.hideE 1 0

/-! ## Answers with at most one read -/
inductive Op (V : Z → Type) (α : Type) | now (a : α) | one (z : Z) (g : V z → α)
def Op.run : Op V α → Prog Z V α | now a => .ret a | one z g => .ask z fun y => .ret (g y)
def Op.val (μ : (z : Z) → PMF (V z)) (T : Tab V) (F : α → Tab V → ℝ≥0∞) : Op V α → ℝ≥0∞
  | now a => F a T | one z g => Key.cell μ z T fun y T => F (g y) T
/-- The chance that p ends with true under the host h. -/
def worth (μ : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Op V (R x × σ)) (fin : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) (T : Tab V) : ℝ≥0∞ :=
  Key.lv μ (fun x s => (h x s).run) fin p s T
theorem worth_ask (μ : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Op V (R x × σ)) (fin : α → σ → ℝ≥0∞) (x : Q) (k : R x → Prog Q R α) (s T) :
    worth μ h fin (.ask x k) s T = (h x s).val μ T fun r T => worth μ h fin (k r.1) r.2 T := by
  unfold worth
  cases e : h x s with
  | now r => exact Key.lv_now k (by rw [e]; rfl)
  | one z g => exact Key.lv_cell k (by rw [e]; rfl)
theorem worth_ret (μ : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Op V (R x × σ)) (fin : α → σ → ℝ≥0∞) (a : α) (s T) :
    worth μ h fin (.ret a) s T = fin a s := Key.lv_ret a
theorem worth_draw (μ : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Op V (R x × σ)) (fin : α → σ → ℝ≥0∞) (q : PMF β) (k : β → Prog Q R α) (s T) :
    worth μ h fin (.draw q k) s T = avg q fun b => worth μ h fin (k b) s T := Key.lv_draw q k

/-! ## Names by number -/
/-- The run keys of the identifier with a number, and the seeds of the draw and hash with a number. -/
abbrev Handle (G : Setup) (M : ℕ) := (Fin M × Party G × Party G) ⊕ (Fin M × Party G × Fin 64)
abbrev Names (G : Setup) (M : ℕ) := Handle G M → Dig
def enter (M : ℕ) (l : List β) (x : β) : List β := if x ∈ l ∨ M ≤ l.length then l else l ++ [x]
def num (M : ℕ) (l : List β) (x : β) : Option (Fin M) := if h : x ∈ l ∧ l.idxOf x < M then some ⟨_, h.2⟩ else none
structure Held (G : Setup) (M : ℕ) where (f : Names G M) (u : Shelf G := {}) (rids : List Dig := []) (sown : List (Sown G) := [])
def at₁ (c : Cell G) (s : σ) : Op (Below G) (c.Ans × σ) := .one (.inl c) (·, s)
def _root_.MoulinHelped.Sealed.OnBytes.Shelf.meets (u : Shelf G) (s : σ) : (x : Point G) → Op (Below G) (x.Ans × σ)
  | .streams rk a b => (u.keys.find? fun z => z.2 = (pairOf a b, rk)).elim (at₁ (.base (.streams rk a b)) s) fun z => at₁ (.streams z.1 a b) s
  | .bindKey rk rid p => (u.keys.find? fun z => z.2 = (p, rk)).elim (at₁ (.base (.bindKey rk rid p)) s) fun z => at₁ (.bindKey z.1 rid p) s
  | .bindSeed y n i c => (u.seed y i c).elim (at₁ (.base (.bindSeed y n i c)) s) fun x => at₁ (.bindSeed { x with nonce := n } c) s
  | .dither y rid salt i c => (u.seed y i c).elim (at₁ (.base (.dither y rid salt i c)) s) fun x => at₁ (.dither { x with rid := rid } salt c) s
  | x => at₁ (.base x) s
def numbered (late : Bool) : (x : Ser G) → Held G M → Op (Below G) (x.Ans × Held G M)
  | .ora z, s | .side z, s => .one (.inr z) (·, s)
  | .lane rid p, s => at₁ (.lane rid p) s
  | .known x, s => .now ((s.u.sown.lookup x).isSome, s)
  | .table rid a b, s => if Shut (pairOf a b) then let s := { s with rids := enter M s.rids rid }
      (num M s.rids rid).elim (.now (0, s)) fun k =>
        if late then at₁ (.streams rid a b) s else at₁ (.base (.streams (s.f (.inl (k, pairOf a b))) a b)) s
    else at₁ (.streams rid a b) s
  | .aid (.bindKey rid p), s => if Shut p then let s := { s with rids := enter M s.rids rid }
      (num M s.rids rid).elim (.now (0, s)) fun k =>
        if late then at₁ (.bindKey rid rid p) s else at₁ (.base (.bindKey (s.f (.inl (k, p))) rid p)) s
    else .now (0, s)
  | .aid (.showKey rid p), s => if Shut p then let s := { s with rids := enter M s.rids rid }
      (num M s.rids rid).elim (.now (0, s)) fun k => .now (s.f (.inl (k, p)), { s with u.keys := s.u.keys ++ [(rid, p, s.f (.inl (k, p)))] })
    else .now (0, s)
  | .aid (.bindSeed x c), s => if s.u.Free x then (num M (enter M s.sown x) x).elim (.now (0, s)) fun k =>
      let s := { s with sown := enter M s.sown x, u.sown := s.u.sown ++ [(x, fun c => s.f (.inr (k, x.i, c)))] }
      if late then at₁ (.bindSeed x c) s else at₁ (.base (.bindSeed (s.f (.inr (k, x.i, c))) x.nonce x.i c)) s
    else .now (0, s)
  | .aid (.showSeed x c), s => .now ((s.u.sown.lookup x).elim (0, s) fun y => (y c, { s with u.released := (x.i, x.rid, c) :: s.u.released }))
  | .aid (.addSeeds x y c), s => .now (match s.u.sown.lookup x, s.u.sown.lookup y with
      | some a, some b => if (x.i, x.rid) = (y.i, y.rid) then fun k => a c k ^^^ b c k else 0 | _, _ => 0, s)
  | .aid (.dither x salt c), s => (s.u.sown.lookup x).elim (.now (0, s)) fun y =>
      if late then at₁ (.dither x salt c) s else at₁ (.base (.dither (y c) x.rid salt x.i c)) s
  | .aid (.cell c), s => at₁ c s
  | .aid (.ask x), s => if late then s.u.meets s x else at₁ (.base x) s
  | .aid (.setStreams ..), s | .aid (.setDither ..), s => .now ((), s)
/-- The chance with the names f. -/
def byNumber (late : Bool) (B : Caller (Ser.Ans (G := G))) (f : Names G M) : ℝ≥0∞ :=
  worth (belowLaw G) (numbered late) (fun a _ => indB a) (B ()) { f := f } fun _ => none
/-- Names may be drawn ahead and used in order. -/
def Planted : Prop := ∀ (G : Setup) M (B : Caller (Ser.Ans (G := G))) late, Plain B M →
  (serGame G late).chance B = (avg (unif (Names G M)) (byNumber late B)).toReal

/-! ## The host of Hide -/
/-- What a call names beside the run key or the seed. -/
inductive Rest (G : Setup)
  | streams (a b : Party G) | bindKey (rid : Dig) (p : Party G × Party G) | bindSeed (nonce : Dig) (i : Party G) (c : Fin 64)
  | dither (rid salt : Dig) (i : Party G) (c : Fin 64)
abbrev Rest.Ans : Rest G → Type | streams .. => PairStreams | bindKey .. | bindSeed .. => Bind | dither .. => Eight
def Rest.point (n : Dig) : Rest G → Point G
  | streams a b => .streams n a b | bindKey rid p => .bindKey n rid p | bindSeed u i c => .bindSeed n u i c
  | dither rid salt i c => .dither n rid salt i c
theorem Rest.ans (n : Dig) (r : Rest G) : (r.point n).Ans = r.Ans := by cases r <;> rfl
def Rest.law (r : Rest G) : PMF r.Ans := (r.point 0).law.map (cast (r.ans 0))
def may : Handle G M → Rest G → Prop
  | .inl h, .streams a b => h.2 = pairOf a b ∧ Shut h.2
  | .inl h, .bindKey _ p => h.2 = p ∧ Shut h.2
  | .inr h, .bindSeed _ i c | .inr h, .dither _ _ i c => h.2 = (i, c)
  | _, _ => False
abbrev Wide (G : Setup) (M : ℕ) : (Cell G ⊕ Ora) ⊕ Handle G M × Rest G → Type := Two (Below G) fun z => z.2.Ans
def wideLaw (G : Setup) (M : ℕ) : (z : (Cell G ⊕ Ora) ⊕ Handle G M × Rest G) → PMF (Wide G M z) := laws (belowLaw G) fun z => z.2.law
/-- The numbered identifiers and draws, the released places and the keys that were shown. -/
structure Pub (G : Setup) where
  (rids : List Dig := []) (sown : List (Sown G) := []) (released : List (Party G × Dig × Fin 64) := []) (shown : List (Dig × Party G × Party G) := [])
def Pub.Out (u : Pub G) : Handle G M → Prop
  | .inl h => ∃ rid ∈ u.rids[h.1]?, (rid, h.2) ∈ u.shown
  | .inr h => ∃ x ∈ u.sown[h.1]?, x.i = h.2.1 ∧ (x.i, x.rid, h.2.2) ∈ u.released
abbrev Kept (G : Setup) (M : ℕ) := Names G M × Pub G
def reader (b : Bool) (s : Kept G M) (n : Dig) (r : Rest G) : Option (Handle G M) :=
  if u : ∃ h, s.2.Out h ∧ s.1 h = n ∧ may h r then some u.choose else if u : b ∧ ∃ h, s.1 h = n ∧ may h r then some u.2.choose else none
def at₂ (c : Cell G) (s : σ) : Op (Wide G M) (c.Ans × σ) := .one (.inl (.inl c)) (·, s)
def own' (h : Handle G M) (r : Rest G) (s : σ) : Op (Wide G M) (r.Ans × σ) := .one (.inr (h, r)) (·, s)
def rd (n : Dig) (r : Rest G) (s : σ) : Option (Handle G M) → Op (Wide G M) (r.Ans × σ)
  | some h => own' h r s
  | none => .one (.inl (.inl (.base (r.point n)))) fun y => (cast (r.ans n) y, s)
def Pub.Free (u : Pub G) (x : Sown G) : Prop := ∀ z ∈ u.sown, (z.i, z.s, z.th) = (x.i, x.s, x.th) → z = x
def veiled (b : Bool) : (x : Ser G) → Kept G M → Op (Wide G M) (x.Ans × Kept G M)
  | .ora z, s | .side z, s => .one (.inl (.inr z)) (·, s)
  | .lane rid p, s => at₂ (.lane rid p) s
  | .known x, s => .now ((num M s.2.sown x).isSome, s)
  | .table rid a c, s => if Shut (pairOf a c) then let s := (s.1, { s.2 with rids := enter M s.2.rids rid })
      (num M s.2.rids rid).elim (.now (0, s)) fun k => own' (.inl (k, pairOf a c)) (.streams a c) s
    else at₂ (.streams rid a c) s
  | .aid (.bindKey rid p), s => if Shut p then let s := (s.1, { s.2 with rids := enter M s.2.rids rid })
      (num M s.2.rids rid).elim (.now (0, s)) fun k => own' (.inl (k, p)) (.bindKey rid p) s
    else .now (0, s)
  | .aid (.showKey rid p), s => if Shut p then let s := (s.1, { s.2 with rids := enter M s.2.rids rid })
      (num M s.2.rids rid).elim (.now (0, s)) fun k => .now (s.1 (.inl (k, p)), s.1, { s.2 with shown := (rid, p) :: s.2.shown })
    else .now (0, s)
  | .aid (.bindSeed x c), s => if s.2.Free x then (num M (enter M s.2.sown x) x).elim (.now (0, s)) fun k =>
      own' (.inr (k, x.i, c)) (.bindSeed x.nonce x.i c) (s.1, { s.2 with sown := enter M s.2.sown x })
    else .now (0, s)
  | .aid (.showSeed x c), s => .now ((num M s.2.sown x).elim (0, s) fun k =>
      (s.1 (.inr (k, x.i, c)), s.1, { s.2 with released := (x.i, x.rid, c) :: s.2.released }))
  | .aid (.addSeeds x y c), s => .now (match num M s.2.sown x, num M s.2.sown y with
      | some k, some k' => if (x.i, x.rid) = (y.i, y.rid) then fun j => s.1 (.inr (k, x.i, c)) j ^^^ s.1 (.inr (k', y.i, c)) j else 0
      | _, _ => 0, s)
  | .aid (.dither x salt c), s => (num M s.2.sown x).elim (.now (0, s)) fun k => own' (.inr (k, x.i, c)) (.dither x.rid salt x.i c) s
  | .aid (.cell c), s => at₂ c s
  | .aid (.ask (.streams n a c)), s => rd n (.streams a c) s (reader b s n (.streams a c))
  | .aid (.ask (.bindKey n rid p)), s => rd n (.bindKey rid p) s (reader b s n (.bindKey rid p))
  | .aid (.ask (.bindSeed n u i c)), s => rd n (.bindSeed u i c) s (reader b s n (.bindSeed u i c))
  | .aid (.ask (.dither n rid salt i c)), s => rd n (.dither rid salt i c) s (reader b s n (.dither rid salt i c))
  | .aid (.ask x), s => at₂ (.base x) s
  | .aid (.setStreams ..), s | .aid (.setDither ..), s => .now ((), s)
def hidden' (b : Bool) (B : Caller (Ser.Ans (G := G))) (f : Names G M) : ℝ≥0∞ :=
  worth (wideLaw G M) (veiled b) (fun a _ => indB a) (B ()) (f, {}) fun _ => none
/-- With unequal names, the early game is world true, and world false is the late game. -/
def EarlyIs : Prop := ∀ (G : Setup) M (B : Caller (Ser.Ans (G := G))) (f : Names G M), Injective f → Law.Calls Ser.barred (B ()) 0 →
  byNumber false B f ≤ hidden' true B f
def LateIs : Prop := ∀ (G : Setup) M (B : Caller (Ser.Ans (G := G))) (f : Names G M), Injective f → Law.Calls Ser.barred (B ()) 0 →
  hidden' false B f ≤ byNumber true B f
end MoulinHelped.Sealed.OnBytes.Naming
