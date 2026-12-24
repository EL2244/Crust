import Graupel.Moves.Proof.SumBase
import Graupel.Moves.Proof.SumDeal
/-! # Across resharing under adaptive corruption: the rules on sums over one box for sums and shares -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Up (maskOf)
open Graupel.Falls.Sums (nonceOf valueOf responseOf lockOf)
variable {Y : Type} {L : Line} {k : Kind}

/-! ## The requests without their committee -/
def Family.old (y : Family L k) : Falls.Sums.Family k := ⟨y.S, y.who, y.x, y.part⟩
def Moment.old (x : Moment L) : Falls.Sums.Moment := ⟨x.τ, x.no, x.S, x.who, x.m, x.uo, x.sh⟩
def Kept.old (h : Kept L Y) : Falls.Sums.Kept Y := ⟨h.x.old, h.mu, h.α, h.name, h.c, h.y⟩

/-! ## One box for sums and shares -/
/-- Ask for a vector of sums with the plaintexts t, corrupt a machine, make a request on a run, or make the change. -/
inductive Joint (L : Line)
  | close (k : Kind) (y : Family L k) (t : Fin k.n → ℝ) | fall (m : Seat L) | deal (y : Deal.Call L) | change (T : Table) (v : Party → RQ)
abbrev Joint.Reply : Joint L → Type | close k .. => Fin k.n → ℤ | fall _ => RQ × Coins L | deal y => y.Reply | change .. => Unit
/-- The parts read the weighted shares through ℓ, and the plaintexts lie near the phases under the key. -/
def Fits (key : RQ) (y : Family L k) (t : Fin k.n → ℝ) (ℓ : RQ →+ (Fin k.n → ZQ)) : Prop :=
  (∀ j v, y.part j v = ℓ (lagrange y.S j • v) + y.part j 0) ∧
  ∑ i, off k.m (t i - k.m * ((ℓ key i + ∑ j ∈ y.S, y.part j 0 i).val / Q)) ^ 2 ≤ k.room
/-- What the parts of the signers H add to the phase, when their weighted shares differ from the secret by g. -/
def gain (y : Family L k) (ℓ : RQ →+ (Fin k.n → ZQ)) (H : Finset Party) (g : RQ) (i : Fin k.n) : ZQ := ℓ g i - ∑ j ∈ y.S \ H, y.part j 0 i
/-- Draws the remainders, and adds them to the amount a, scaled to the modulus. -/
def near (k : Kind) (H : Finset Party) (a : Fin k.n → ZQ) : PMF ((Party → Fin k.n → ℤ) × (Fin k.n → ℝ)) :=
  (each 128 fun _ => each k.n fun _ => roundCoin k.noise.bits).map fun e =>
    (e, fun i => ∑ j ∈ H, (e j i : ℝ) / 2 ^ k.noise.bits + k.m * ((a i).val / Q))
/-- The state of the box for shares. -/
abbrev Shares (L : Line) := Option Table × Deal.Record L × Deal.Stock L
variable (E : Evaluator) (key : RQ)
/-- The box played on the real values of resharing, over the box for sums. -/
def toVeil : (x : Joint L) → Shares L → Prog (Ask L ⊕ Deal.Cell L) (Two Ask.Reply Deal.Cell.Ans) (x.Reply × Shares L)
  | .close k y t, b => let H := y.S \ b.2.1.fallen y.c; let f j := b.2.2.share (y.c, j)
      if h : (L.t y.c ≤ #y.S ∧ ∀ j ∈ H, b.2.1.held (y.c, j)) ∧ ∃ ℓ, Fits key y t ℓ then (·, b) <$> call (Sum.inl (Ask.close k y H f
        fun i => t i + k.m * ((gain y h.2.choose H (∑ j ∈ H, lagrange y.S j • f j - key) i).val / Q))) else pure (0, b)
  | .fall m, b => if b.2.1.Falls m then (fun W => ((b.2.2.share m, W), b.1, b.2.1.fall m, b.2.2)) <$> call (Sum.inl (Ask.corrupt m))
      else pure ((0, fun _ => none), b)
  | .deal y, b => (Box.host key none (.deal y) b).via fun z => call (Sum.inr z)
  | .change T v, b => (Box.host key none (.change T v) b).via fun z => call (Sum.inr z)
/-- The corrupted parties, the chains and the written coins. -/
abbrev Chains (L : Line) := (L.Place → Finset Party) × List (Chain L) × Coins L
/-- The box played by the simulator of sums, over the box for shares. -/
def toBox : (x : Joint L) → Chains L → Prog (Box.Call L) Box.Call.Reply (x.Reply × Chains L)
  | .close k y t, s => let H := y.S \ s.1 y.c
      call (Box.Call.gap y.c y.S) >>= fun g => g.elim (pure (0, s)) fun g => if h : ∃ ℓ, Fits key y t ℓ then
        sample <| (near k H (gain y h.choose H g)).bind fun e => (each k.n fun i => k.veil (t i + e.2 i)).bind fun c =>
          (each k.n fun i => gauss (left k.width k.hidden #H) (c i)).map fun r =>
            (fun i => r i % k.m, s.1, ⟨k, y, H, e.1, fun i => r i - c i⟩ :: s.2.1, s.2.2)
      else pure (0, s)
  | .fall m, s => call (Box.Call.fall m) >>= fun v => v.elim (pure ((0, fun _ => none), s)) fun v =>
      (fun r => ((v, r.2), update s.1 m.1 (insert m.2 (s.1 m.1)), r)) <$> sample (links E m v s.2.1 s.2.2)
  | .deal y, s => (·, s) <$> call (Box.Call.deal y)
  | .change T v, s => (·, s) <$> call (Box.Call.change T v)
/-- The box over a box for sums, and over the box for shares of the secret x. -/
abbrev veilHost {σ : Type} (h : (x : Ask L) → σ → PMF (x.Reply × σ)) := under (beside Deal.Cell.law h) (toVeil key)
abbrev shareHost (x : RQ) (flood : Option (Table → Weights → PMF Values)) := under (drawn Deal.Cell.law) (Box.host (L := L) x flood)
abbrev boxHost (x : RQ) (flood : Option (Table → Weights → PMF Values)) := under (shareHost (L := L) x flood) (toBox E key)

/-! ## The rules over this box -/
/-- The coins that the box wrote, the unlock strings at their points, and the values μ of attempts that were released. -/
structure Mid (L : Line) where (written : Coins L) (string : Place L → Option Key) (freed : List Bytes)
/-- A string as the coins at a point of unlock strings. -/
def Place.ofKey : (z : Place L) → Key → Option z.Ans | ⟨_, _, _, .unlock, _⟩, k => some k | _, _ => none
abbrev Over (L : Line) := Prog (Joint L ⊕ Place L) (Two Joint.Reply Place.Ans)
def ask (x : Joint L) : Over L x.Reply := call (Sum.inl x)
variable (g : (z : Top) → z.Ans engine) (κ : Up.Keys engine)
/-- The sums come from the box, which is told the plaintexts. -/
def boxed : Code (Two (Joint.Reply (L := L)) (Place.Ans (L := L))) L (Vec 5 Fq) (Mid L) where
  up z := pure (g z)
  piece _ := sample (unif Digest)
  shown x wide narrow α _ s := do
    let y ← ask (.close .wide wide (nonceOf κ α x.τ.2).1); let y' ← ask (.close .narrow narrow (nonceOf κ α x.τ.2).2)
    pure (Common.image κ.table.A (y, y'), modq y, s)
  told h y _ _ s := (fun r => ((r 0 : ValueShare), s)) <$> ask (.close .value y (valueOf κ h.old))
  sealed h y keys H s := do
    let r ← ask (.close .response y (responseOf κ h.old)); let sd ← sample (unif (Party → Key))
    pure (raised h.y + Up.fine r + ∑ j, if j ∈ H then maskOf g h.x.τ j (sd j) else 0,
      { s with string := fun z => if z.j ∈ H ∧ z = h.string keys z.j then some (sd z.j) else s.string z })
  locked h y _ l' B keys H s := (fun r => (fun π => if π.val < lockPlaces #h.x.S then (r π : ZMod (2 ^ 11)) +
      (∑ j ∈ H, encodeString h.x.S j ((s.string (h.string keys j)).getD 0) π : ℕ) else 0, { s with
      freed := if ∀ j ∈ H, Falls.Sums.Holds E (.above κ.table) κ.x' j (E.eval (.above κ.table) h.α) h.x.τ.2 h.c l' then h.mu :: s.freed
        else s.freed })) <$> ask (.close .lock y (lockOf κ h.old l' B))
  fall _ m s := (fun r => (r.1, { s with written := r.2 })) <$> ask (.fall m)
  look z s := (s.written z).elim (((s.string z).bind z.ofKey).elim (call (Sum.inr z)) pure) pure
  deal y s := (fun a => (a, Deal.onward y s.1, s.2)) <$> ask (.deal y)
theorem reads_boxed {τ : Type} (h : (x : Joint L) → τ → PMF (x.Reply × τ)) : Up.Reads g (withCoins h) (boxed E g κ).up := fun _ _ => rfl

/-! ## What the rules keep -/
variable (T : Table)
structure Sound (t : Tries L Y) : Prop where
  few : ∀ c, #(t.deal.fallen c) < L.t c
  kept : ∀ τ h, t.kept τ = some h → h.old.Ok 1 E T ∧ h.x.τ = τ ∧ t.opened τ ∧
    ∀ keys, t.sealed τ = some keys → ∀ j ∈ t.honest h.x, h.string keys j ∈ t.taken
  held : ∀ τ h, t.kept τ = some h → L.t h.x.c ≤ #h.x.S ∧ ∀ j ∈ t.honest h.x, t.deal.held (h.x.c, j)
  shut : ∀ τ, ¬ t.opened τ → t.sealed τ = none
theorem few_fall {r : Deal.Record L} {m} (few : ∀ c, #(r.fallen c) < L.t c) (a : r.Falls m) (c) : #((r.fall m).fallen c) < L.t c := by
  by_cases e : c = m.1
  · subst e; simp only [Deal.Record.fall, update_self]; exact (card_insert_of_notMem a.1).trans_lt a.2
  · simp only [Deal.Record.fall, update_of_ne e]; exact few c
theorem mem_fall {r : Deal.Record L} {m : Seat L} {c j} : j ∈ (r.fall m).fallen c ↔ (c = m.1 ∧ j = m.2) ∨ j ∈ r.fallen c := by
  by_cases e : c = m.1
  · subst e; simp [Deal.Record.fall]
  · simp [Deal.Record.fall, e]
variable {E T} {t : Tries L Y} (s : Sound E T t)
include s
theorem Sound.honest {x : Moment L} (h : L.t x.c ≤ #x.S) : (t.honest x).Nonempty :=
  sdiff_nonempty.2 fun e => absurd ((s.few _).trans_le h) (not_lt.2 (card_le_card e))
theorem Sound.one {x : Moment L} (h : L.t x.c ≤ #x.S) : 1 ≤ #x.S := (Nat.zero_lt_of_lt (s.few _)).trans_le h
theorem Sound.grows {t' : Tries L Y} (f : t'.deal = t.deal) (k : t'.kept = t.kept) (o : t'.opened = t.opened)
    (e : t'.sealed = t.sealed) (m : ∀ z ∈ t.taken, z ∈ t'.taken) : Sound E T t' :=
  ⟨f ▸ s.few, fun τ h a => by
    obtain ⟨a1, a2, a3, a4⟩ := s.kept τ h (k ▸ a)
    exact ⟨a1, a2, o ▸ a3, fun keys b j hj => m _ (a4 keys (e ▸ b) j (by simpa only [Tries.honest, f] using hj))⟩,
    fun τ h a => by simpa only [Tries.honest, f] using s.held τ h (k ▸ a), fun τ a => e ▸ s.shut τ (o ▸ a)⟩
theorem Sound.after {g x α} (a : Ready E T x t α) (w y) : Sound E T (t.after g E T x α w y) := by
  have new {τ h} (b : (t.after g E T x α w y).kept τ = some h) : τ ≠ x.τ ∧ t.kept τ = some h ∨
      τ = x.τ ∧ h.x = x ∧ h.α = α ∧ GoodChallenge h.c := by
    by_cases e : τ = x.τ
    · subst e
      simp only [Tries.after, update_self] at b
      obtain ⟨o, c, rfl⟩ := Option.map_eq_some_iff.1 b
      exact .inr ⟨rfl, rfl, rfl, Up.steer_ok _ c⟩
    · exact .inl ⟨e, (update_of_ne e ..).symm.trans b⟩
  refine ⟨s.few, fun τ h b => ?_, fun τ h b => ?_, fun τ b => s.shut τ fun c => b ?_⟩
  · obtain ⟨e, b⟩ | ⟨rfl, rfl, rfl, c⟩ := new b
    · obtain ⟨a1, a2, a3, a4⟩ := s.kept τ h b
      exact ⟨a1, a2, (update_of_ne e ..).trans a3, fun keys d j hj => mem_taking.2 (.inr (a4 keys d j hj))⟩
    · exact ⟨⟨s.one a.2.2.2.2.2.1, a.2.2.2.2.2.2.1, c⟩, rfl, update_self .., fun keys d => nomatch (s.shut _ a.2.2.1).symm.trans d⟩
  · obtain ⟨-, b⟩ | ⟨-, rfl, -⟩ := new b
    exacts [s.held τ h b, ⟨a.2.2.2.2.2.1, a.2.2.2.2.2.2.2⟩]
  · by_cases e : τ = x.τ
    exacts [e ▸ update_self .., (update_of_ne e ..).trans c]
theorem Sound.sealing {τ x keys h} (a : Seals T t τ x keys h) : Sound E T (t.sealing T τ x keys h) := by
  refine ⟨s.few, fun τ' h' b => ?_, s.held, fun τ' b => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := s.kept τ' h' b
    refine ⟨a1, a2, a3, fun keys' d j hj => mem_taking.2 ?_⟩
    by_cases e : τ' = τ
    · subst e
      obtain rfl := Option.some.inj (a.1.symm.trans b)
      simp only [Tries.sealing, update_self] at d
      obtain rfl := Option.some.inj d
      exact .inl ⟨_, by simp, j, hj, rfl⟩
    · exact .inr (a4 keys' ((update_of_ne e ..).symm.trans d) j hj)
  · exact (update_of_ne (fun e : τ' = τ => b (by subst e; exact (s.kept _ h a.1).2.2.1)) ..).trans (s.shut τ' b)
omit s in
theorem honest_fall (m : Seat L) (x : Moment L) : Tries.honest { t with deal := t.deal.fall m } x ⊆ t.honest x :=
  sdiff_subset_sdiff Subset.rfl fun _ a => mem_fall.2 (.inr a)
theorem Sound.fall {m} (a : t.deal.Falls m) : Sound E T { t with deal := t.deal.fall m } :=
  ⟨few_fall s.few a, fun τ h b => let ⟨a1, a2, a3, a4⟩ := s.kept τ h b
    ⟨a1, a2, a3, fun keys d j hj => a4 keys d j (honest_fall m _ hj)⟩,
    fun τ h b => ⟨(s.held τ h b).1, fun j hj => (s.held τ h b).2 j (honest_fall m _ hj)⟩, s.shut⟩
theorem Sound.deal (y) : Sound E T { t with deal := Deal.onward y t.deal } := by
  refine ⟨?_, ?_, fun τ h b => ⟨(s.held τ h b).1, fun j hj => Deal.onward_held y ((s.held τ h b).2 j ?_)⟩, s.shut⟩
  · simpa only [Deal.onward_fallen] using s.few
  · simpa only [Tries.honest, Deal.onward_fallen] using s.kept
  · simpa only [Tries.honest, Deal.onward_fallen] using hj
end Graupel.Reshare.Moves.Sums
