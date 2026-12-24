import Graupel.Proof.Gauss.Core.SisKeep
import Graupel.Proof.Top.KeyLoop
import Graupel.Proof.WeightsSpec
import Graupel.Statement.LastMessage.Spare
import Graupel.Statement.Reductions.Caller
open Common.Hop Graupel.Proof.Hops Graupel.Proof.Sign
/-! # Graupel: the simulator that rejects in advance, with written and with true values

Attempts that were not rejected in advance write into a first table. Attempts that were rejected in advance write fresh
values into a second table in one game, and read the true hash in the other. -/
noncomputable section
namespace Graupel.LastMessage.End
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Common (Game)
open Graupel.Proof.Figures (coin)
open Graupel.Proof.Hops.Core (muOf highOf)
open Graupel.Proof.Hops.Keygen (leaves_fmap leaves_mono)
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood
variable {Q δ X : Type} {R : Q → Type} (C : Caps) (E : Engine)

abbrev Covers := Cover × Cover
/-- The written values that a call of the hash sees. -/
def vis (s : Covers) : Cover := fun y => (s.1 y).or (s.2 y)
/-- The tables after an attempt with the advance coin d has written o at the points y. -/
def moved (d : Bool) (s : Covers) (y : Fin 16 → Bytes) (o : Fin 16 → Out) : Covers :=
  if d then (s.1.put y o, s.2) else (erase s.1 y, s.2.put y o)
/-- The outcome of an attempt, given its advance coin. -/
def outcome (k : Proof.Sign.Plain) (x : Open) (b : E.Block) (d : Bool) (c : Challenge) : PMF Rejection.Outcome :=
  if d then kept E k.r b x.k c x.dev x.u else E.P0.map (·, none)
section
variable (up : (z : Proof.Sign.Inner) → Prog Q R z.Ans) (k : Proof.Sign.Plain)
abbrev writing := soon C up (fresh C E) (fun x b c => sample (kept E k.r b x.k c x.dev x.u)) k.pk.A k.T
/-- An attempt that was rejected in advance, after its w is drawn. -/
def unwritten (x : Open) (mu : Bytes) (set : Cover) (w : Vec 6 Fq) : Prog Q R (Vec 6 Fq × Option Held × Cover) := do
  let o ← each 16 fun j => up (.inl (.h (x.cells k.pk.A mu w j)))
  let h ← (firstGood (← balls (Proof.Sign.read up set) o)).elim (pure none) fun j =>
    (fun l => some (short (o j), ⟨j, l, fun _ => false⟩, modq 0)) <$> sample E.P0
  pure (w, h, erase set (x.cells k.pk.A mu w))
theorem sparing_opens (x mu b set) : (sparing C E up k).opens x mu b set = sample (coin most) >>= fun d =>
    if d then (writing C E up k).opens x mu b set else sample (unif (Vec 6 Fq)) >>= unwritten E up k x mu set :=
  congrArg (Prog.draw _) (funext fun d => by cases d <;> rfl)
end
def twin (new : Bool) (k : Proof.Sign.Plain) : Code Inner.Ans Inner.Ans E.Block (Fin 8) Unit Covers where
  ora s := reading call (vis s)
  hash s := Proof.Sign.read call (vis s)
  more := fresh C E
  split _ _ := sample (unif _)
  opens x mu b s := if new then do
      let d ← sample (coin most); let o ← sample values; let c ← balls (Proof.Sign.read call (vis s)) o
      (fun r => (r.1, r.2, moved d s (x.cells k.pk.A mu r.1) o)) <$> sample (after k.pk.A k.T o c (outcome E k x b d))
    else (fun r => (r.1, r.2.1, r.2.2, s.2)) <$> (sparing C E (reading call s.2) k).opens x mu b s.1
  closes := unlocked C call true

/-! ## The last step -/
/-- The input of the hash at which a signature is checked. -/
def point (v : Bytes → Out) (pk : PK) (f : Bytes × Sig) : Bytes := muOf v pk f.1 ++ w1Encode (highOf v pk f.2)
/-- The signature is valid, tr is not listed, and P holds at its point. -/
def Won (v : Bytes → Out) (pk : PK) (mus : List Bytes) (P : Bytes → Prop) (o : Output) : Prop :=
  ∃ f ∈ o, Valid v pk f ∧ take 64 (v pk.encode) ∉ mus ∧ P (point v pk f)
def tested (hash : Bytes → Prog Q R Out) (pk : PK) (mus : List Bytes) (P : Bytes → Prop) (o : Output) : Prog Q R Bool :=
  o.elim (pure false) fun f => recompute hash pk f.1 f.2 >>= fun x => hash pk.encode >>= fun e =>
    (fun y => decide ((size (centred f.2.z) < 524288 - 196 ∧ f.2.ct = take 48 y) ∧ take 64 e ∉ mus ∧
      P (x.1 ++ w1Encode x.2.1))) <$> hash (x.1 ++ w1Encode x.2.1)
theorem yields_tested {ev : Prog Q R δ → X} {hash : Bytes → Prog Q R Out} {v : Bytes → Out}
    (h : ∀ y, Yields ev (hash y) (v y)) (pk mus P o) : Yields ev (tested hash pk mus P o) (decide (Won v pk mus P o)) := by
  cases o with
  | none => exact (decide_eq_false (p := Won v pk mus P none) fun ⟨_, e, _⟩ => nomatch e).symm ▸ .pure _
  | some f =>
    refine (congrArg (Yields ev _) (decide_eq_decide.2 ?_)).mp
      ((yields_recompute h pk f.1 f.2).bind ((h _).bind ((h _).map _)))
    exact ⟨fun u => ⟨f, rfl, u⟩, fun ⟨_, e, u⟩ => by cases e; exact u⟩
/-- The test of both games: the point of the signature is not in the first table. -/
def spared (k : Proof.Sign.Plain) (o : Output) (s : Tries E.Block × Covers) : Prog Proof.Sign.Inner Inner.Ans Bool :=
  (· && decide (SetAt.Good k.pk.A)) <$> tested (Proof.Sign.read call (vis s.2)) k.pk s.1.mus (s.2.1 · = none) o
def paired (new : Bool) : Game Given InReply Output := .on Inner.dist
  ((fun k => (k.given, k, Tries.start, fun _ => none, fun _ => none)) <$> sample (Key.keys C))
  (hosting C (twin C E new) (·.pk)) fun o s => spared E s.1 o s.2

/-! ## Laws at a fixed table -/
variable (G : (z : Proof.Sign.Inner) → z.Ans) (k : Proof.Sign.Plain)
theorem seen_vis (s : Covers) (y) : seen G (vis s) y = (s.1 y).getD (seen G s.2 y) := by
  unfold seen vis; cases s.1 y <;> rfl
theorem yields_vis (s : Cover) (y) : Yields (fixed G : Prog Proof.Sign.Inner Inner.Ans δ → _) (Proof.Sign.read call s y) (seen G s y) :=
  yields_read (Yields.call G) s y
/-- The law of a moment with one content, given the advance coin. -/
def opening (x : Open) (mu : Bytes) (b : E.Block) (s : Covers) (d : Bool) : PMF (Vec 6 Fq × Option Held × Covers) :=
  values.bind fun o => (after k.pk.A k.T o (ballsOf (seen G (vis s)) o) (outcome E k x b d)).map fun r =>
    (r.1, r.2, moved d s (x.cells k.pk.A mu r.1) o)
theorem fixed_twin (x mu b s) : fixed G ((twin C E true k).opens x mu b s) = (coin most).bind (opening E G k x mu b s) :=
  congrArg _ (funext fun _ => congrArg _ (funext fun o => (yields_balls (yields_vis G _) o _).trans
    ((fixed_map ..).trans (congrArg _ (Core.Anew.fixed_sample ..)))))
abbrev Board := Tries E.Block × Covers
/-- The answers of the game at the table G. -/
def answers (new : Bool) (x : Call Proof.Sign.Inner (Fin 8)) (s : Board E) : PMF (InReply x × Board E) :=
  fixed G ((twin C E new k).serve C k.pk x s)
theorem twin_opens (new x mu b s) : Leaves (fun r => ∃ o, r.2.2 = moved true s (x.cells k.pk.A mu r.1) o ∨
    r.2.2 = (erase s.1 (x.cells k.pk.A mu r.1), if new then s.2.put (x.cells k.pk.A mu r.1) o else s.2))
    ((twin C E new k).opens x mu b s) := by
  cases new
  · refine leaves_fmap ?_
    rw [sparing_opens]
    rintro (_ | _)
    · intro w
      show Leaves _ (unwritten E _ k x mu s.1 w)
      exact leaves_bind (leaves_true _) fun o _ => leaves_bind (leaves_true _) fun _ _ =>
        leaves_bind (leaves_true _) fun _ _ => ⟨o, .inr rfl⟩
    · exact fun o => leaves_bind (p := balls _ o) (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨o, .inl rfl⟩
  · refine fun d o => leaves_bind (p := balls _ o) (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨o, ?_⟩
    cases d; exacts [.inr rfl, .inl rfl]
/-- What an answer does: it keeps the list and the tables, or it opens an attempt. -/
def Moves (new : Bool) (x : Call Proof.Sign.Inner (Fin 8)) (s : Board E) (r : InReply x × Board E) : Prop :=
  (∀ τ, s.1.stage τ ≠ .new → r.2.1.stage τ ≠ .new) ∧
  ((r.2.1.mus = s.1.mus ∧ r.2.2 = s.2 ∧ ∀ y, x = .use (.moment y) → y.m = none ∨ HEq r.1 (none : InReply (.use (.moment y)))) ∨
  ∃ y m w l o, x = .use (.moment y) ∧ y.m = some m ∧ HEq r.1 (some (w, l) : InReply (.use (.moment y))) ∧ (∃ b, Ready C y s.1 b) ∧
    let mu := muOf (seen G (vis s.2)) k.pk m; let c := y.cells k.pk.A mu w
    r.2.1.mus = mu :: s.1.mus ∧ (r.2.2 = moved true s.2 c o ∨ r.2.2 = (erase s.2.1 c, if new then s.2.2.put c o else s.2.2)))
theorem staged_ne (h : Option Held) : staged h ≠ .new := by cases h <;> exact nofun
theorem update_ne {f : Name → Lock.Stage (Vec 5 Fq)} {τ τ'} {a} (n : a ≠ .new) (h : f τ ≠ .new) : update f τ' a τ ≠ .new := by
  by_cases e : τ = τ'
  · rw [e, update_self]; exact n
  · rw [update_of_ne e]; exact h
theorem answers_moves (new x s) : ∀ r ∈ (answers C E G k new x s).support, Moves C E G k new x s r := by
  obtain ⟨t, s⟩ := s
  unfold answers
  rcases x with z | x | x | x
  · exact Core.support_fixed G (leaves_map _ fun _ => ⟨fun _ h => h, .inl ⟨rfl, rfl, nofun⟩⟩)
  · rw [serve_more]
    refine Core.support_fixed G (leaves_fmap ?_)
    show Leaves _ (fresh C E x _ s)
    unfold fresh; split
    exacts [leaves_map _ fun _ => ⟨fun _ h => h, .inl ⟨rfl, rfl, nofun⟩⟩, ⟨fun _ h => h, .inl ⟨rfl, rfl, nofun⟩⟩]
  · by_cases h : ∃ b, Ready C x t b
    swap
    · rw [serve_refused _ _ _ _ (not_exists.1 h)]
      exact Core.support_fixed G (p := pure _) ⟨fun _ h => h, .inl ⟨rfl, rfl, fun _ e => by cases e; exact .inr .rfl⟩⟩
    obtain ⟨b, h⟩ := h
    cases m : x.m with
    | none =>
      rw [serve_split _ _ _ _ h m]
      exact Core.support_fixed G (leaves_map _ fun _ => ⟨fun _ => update_ne nofun, .inl ⟨rfl, rfl, fun _ e => by cases e; exact .inl m⟩⟩)
    | some m' =>
      rw [serve_opens _ _ _ _ h m, yields_digest (hash := (twin C E new k).hash s) (yields_vis G _)]
      refine Core.support_fixed G (leaves_bind (twin_opens C E k new x _ b s) ?_)
      rintro r ⟨o, e⟩
      exact ⟨fun _ => update_ne (staged_ne _), .inr ⟨x, m', r.1, _, o, rfl, m, .rfl, ⟨b, h⟩, rfl, e⟩⟩
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, h⟩ := h
      rw [serve_lock _ _ _ _ h]
      exact Core.support_fixed G (leaves_map _ fun _ => ⟨fun _ => update_ne nofun, .inl ⟨rfl, rfl, nofun⟩⟩)
    · rw [serve_locked _ _ _ _ fun n a z e => h ⟨n, a, z, e⟩]
      exact Core.support_fixed G (p := pure _) ⟨fun _ h => h, .inl ⟨rfl, rfl, nofun⟩⟩
end Graupel.LastMessage.End
