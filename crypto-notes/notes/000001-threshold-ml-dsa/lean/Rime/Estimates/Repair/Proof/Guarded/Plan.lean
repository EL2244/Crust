import Rime.Estimates.Model.Rows
import Rime.Estimates.Proof.Sessions.Plan
import Rime.Estimates.Repair.Proof.Guarded.Signer
import Rime.Estimates.Repair.Proof.KeyGeneration.Plan
open Common
noncomputable section
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G}

abbrev Spot (T : Signer G) := T.P ⊕ Use
abbrev Spot.Ans : Spot T → Type | .inl x => T.A x | .inr u => u.Ans
def Spot.law : (y : Spot T) → PMF y.Ans | .inl x => T.law x | .inr u => u.law
abbrev Asks (T : Signer G) := (x : Ask G T.P) → x.Reply T.A
def Spot.value (τ : Asks T) : (y : Spot T) → y.Ans | .inl x => τ (.h x) | .inr u => τ (.own u)
inductive Fire (T : Signer G) | draw | points (l : List (Spot T))
abbrev Result (T : Signer G) (x : T.Req) := Option (T.Rep x) × T.Link × List (Note G)
structure Watch (T : Signer G) where
  (M : Type) (empty : M) (step : Group G → Share G → Room → (x : T.Req) → T.Link → M →
    Prog (Ask G T.P) (Ask.Reply T.A) (Result T x × M × Option (Fire T)))
structure State (w : Watch T) where (s : Dealt.State T) (mem : Party G × ℕ × ℕ → w.M) (fire : Option (Party G × Fire T))
variable (w : Watch T) (C' : PieceSet G)
def Watch.answer : (x : Dealt.Call T) → State w → Prog (Dealt.Ora T) Dealt.Ora.Ans (x.Reply × State w)
  | .request i l free x, s => match s.s.group, s.s.shares i with
    | some g, some (E, k) =>
      let r := room (s.s.log.map (g.gid, ·)) g.gid
      (fun r => ((r.1.1, r.1.2.2), ⟨{ s.s with links := update s.s.links (i, l) r.1.2.1, log := r.1.2.2.map (i, ·) ++ s.s.log },
        update s.mem (i, l) r.2.1, s.fire.or (r.2.2.map (i, ·))⟩)) <$>
        (w.step g ⟨i, s.s.ks i, E⟩ { r with offer := free && r.offer } x (s.s.links (i, l)) (s.mem (i, l))).via (Dealt.serves i k)
    | _, _ => pure ((none, []), s)
  | x, s => (fun r => (r.1, { s with s := r.2 })) <$> Dealt.answer C' x s.s
def Watch.first : Prog (Dealt.Ora T) Dealt.Ora.Ans (Dealt.Input G × State w) := do
  let rho ← sample (unif Key); let A ← sample (unif Mat); let ks ← sample (unif (Party G → Key))
  pure ((rho, A, fun i => (G.W.identity.gen (ks i)).1),
    ⟨⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩, fun _ => w.empty, none⟩)
def Watch.game (E : Fire T → Prop) : Game (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output :=
  .on Dealt.Ora.law w.first (w.answer C') fun _ s => pure (decide (∃ y ∈ s.fire, E y.2))
abbrev Player (T : Signer G) := Dealt.Input G → Prog (Dealt.Call T) (Dealt.Call.Reply (T := T)) Dealt.Output

structure Watch.Mirrors {L : Type} (e : L) (st : Group G → Share G → Room → (x : T.Req) → L →
    Prog (Ask G T.P) (Ask.Reply T.A) (Option (T.Rep x) × L × List (Note G))) (R : Asks T → Dig → Party G → L → T.Link → w.M → Prop) : Prop where
  start : ∀ τ gid i, R τ gid i e T.empty w.empty
  same : ∀ τ g a room x s m, fixed τ ((·.1) <$> w.step g a room x s m) = fixed τ (T.step g a room x s)
  step : ∀ τ g a room x s' s m (F F' : _ → ℝ≥0∞), R τ g.gid a.i s' s m →
    (∀ r' r, r.2.2.isSome ∨ (r'.1 = r.1.1 ∧ r'.2.2 = r.1.2.2 ∧ R τ g.gid a.i r'.2.1 r.1.2.1 r.2.1) → F r' ≤ F' r) →
    avg (fixed τ (st g a room x s')) F ≤ avg (fixed τ (w.step g a room x s m)) F'
def Guards : Prop := ∀ (G : Setting) (T : Signer G) (w : Watch T) (L : Type) (e : L) st R c C' B, (∀ x, Countable (T.A x)) →
  w.Mirrors e st R → (dealtGame (T.redo L e st) c C').chance B ≤
    (dealtGame T c C').chance ((toLax T L e st).run B) + (w.game C' fun _ => True).chance ((toLax T L e st).run B)
def Passed : Prop := ∀ (G : Setting) (T : Signer G) (L : Type) (e : L) st B,
  (∀ v : Gains, v.Bounds Dealt.Call.isOra B → v.Bounds Dealt.Call.isOra ((toLax T L e st).run B)) ∧
  ∀ N, Sends Dealt.Call.isOra B N → Sends Dealt.Call.isOra ((toLax T L e st).run B) N
def Watch.Seldom (ε : ℝ) : Prop := ∀ (τ : Asks T) g a room x s m,
  (fixed τ (w.step g a room x s m)).toOuterMeasure {r | r.2.2 = some .draw} ≤ .ofReal ε
def Draws : Prop := ∀ (G : Setting) (T : Signer G) (w : Watch T) C' (B : Player T) (N : ℕ) (ε : ℝ), (∀ x, Countable (T.A x)) →
  0 ≤ ε → w.Seldom ε → Sends Dealt.Call.isOra B N → (w.game C' (· = .draw)).chance B ≤ N * ε
structure Watch.Names {D : Type} (mark : Mat → (y : Spot T) → y.Ans → Option D) (rare : (y : Spot T) → Set y.Ans) (γ ε : ℝ)
    (u : ℕ) : Prop where
  spread : ∀ A (y : Spot T) d, y.law.toOuterMeasure {v | mark A y v = some d} ≤ .ofReal γ
  seldom : ∀ y : Spot T, y.law.toOuterMeasure (rare y) ≤ .ofReal ε
  work : ∀ g a room x s m, Law.Calls (fun _ => true) (w.step g a room x s m) u
  names : ∀ (τ : Asks T) g a room x s m, ∀ r ∈ (fixed τ (w.step g a room x s m)).support, ∀ l, r.2.2 = some (.points l) →
    l.length ≤ u ∧ ((∃ y ∈ l, y.value τ ∈ rare y) ∨
      ∃ y ∈ l, ∃ y' ∈ l, y ≠ y' ∧ ∃ d, mark g.A y (y.value τ) = some d ∧ mark g.A y' (y'.value τ) = some d)
def Points : Prop := ∀ (G : Setting) (T : Signer G) (w : Watch T) C' (B : Player T) (v : Gains) (N : ℕ) (D : Type) mark rare γ ε u,
  (∀ x, Countable (T.A x)) → 0 ≤ γ → 0 ≤ ε → G.n * (G.n + 1) ≤ u → w.Names (D := D) mark rare γ ε u → v.Bounds Dealt.Call.isOra B →
  Sends Dealt.Call.isOra B N → (w.game C' fun f => ∃ l, f = .points l).chance B ≤
    v.collide 1 (u * (N + 2)) γ + max 0 (v.search 1 (u * (N + 2)) ε)

namespace Masked
open Rime.Estimates.Strict Rime.Estimates.Strict.Masked
open Rime.Estimates.Masked
open Rime.Estimates.Repair.Masked
variable {ρ : Row} {W : World ρ.n} (g : Group (setting ρ W)) (a : Share (setting ρ W))
def watchOffer (prev : Option Seed) : Z ρ W ((Seed × Dig) × Option (Fire (Repair.Masked.signer ρ W))) := do
  let r ← sample (unif Seed); let u ← Masked.H (.handle r); let old ← prev.elim (pure 0) fun r' => Masked.H (.handle r')
  pure ((r, u), if r = 0 ∨ prev = some r then some .draw
    else if u = old ∨ u = 0 then some (.points ((r :: prev.toList).map fun x => .inl (.handle x))) else none)
def watchStep (room : Room) : (x : Req ρ W) → Link ρ W → Option Seed →
    Z ρ W (Result (Repair.Masked.signer ρ W) x × Option Seed × Option (Fire (Repair.Masked.signer ρ W)))
  | .offer, s, m => if room.offer then do
      let o ← watchOffer m; pure ((some o.1.2, { s with offer := o.1.2 }, [.offer]), some o.1.1, o.2)
    else pure ((none, s, []), m, none)
  | .commit u salt, s, m => if s.offer = some u ∧ room.offer ∧ room.commit then do
      let v ← values g a u salt
      if ∀ k, (v.nonce k).isSome then do
        let lab ← each ρ.K fun k => Masked.H (.nonce v.token k); let o ← watchOffer m
        pure ((some (v.commit, fun k => (high g.toGroup v k).wrap + v.pad k, o.1.2), ⟨o.1.2, some ((u, salt), .committed)⟩, [.offer, .commit]),
          some o.1.1, if ¬ Hidden g.toGroup v then some (.points (.inr (.sd v.token) :: .inl (.commit g.gid a.i v.sd) ::
            List.ofFn (fun k => .inl (.nonce v.token k)) ++ List.ofFn fun k => .inr (.nonce (lab k)))) else o.2)
      else pure ((none, { s with offer := none }, [.commit]), m, none)
    else pure ((none, s, []), m, none)
  | x, s, m => (·, m, none) <$> Repair.Masked.step g a room x s
variable (ρ W)
def watch : Watch (Repair.Masked.signer ρ W) := ⟨Option Seed, none, watchStep⟩
end Masked
def Light (V : ℕ) : Prop := ∀ (A : Mat) (h : High), (unif Strings).toOuterMeasure
  {X | ∃ x ∈ gaussianSample (32 * V, 1) (V, 1) X, encodeHigh (Common.image A x) = h} ≤ .ofReal (1 / 2 ^ 1500)
def Mass : Prop := ∀ ρ ∈ rows, Light ρ.V
def Masked.Fits : Prop := ∀ (ρ : Row) (W : World ρ.n), ρ.K ≤ 1000 → Light ρ.V →
  (∃ R, (Masked.watch ρ W).Mirrors (⟨none, none⟩, 0) Masked.step R) ∧ (Masked.watch ρ W).Seldom (2 / 2 ^ 384) ∧
  (∃ (D : Type) (mark : _) (rare : _), (Masked.watch ρ W).Names (D := D) mark rare (1 / 2 ^ 512) (1 / 2 ^ 384) (2 * Rest.Share.work ρ)) ∧
  ∀ g a room x s, Law.Calls (fun _ => true) (Masked.step (W := W) g a room x s) (Rest.Share.work ρ) ∧
    Law.Calls (Keygen.Barred a.i) (Masked.step (W := W) g a room x s) 0
end Rime.Estimates.Repair.Strict
