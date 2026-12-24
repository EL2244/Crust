import Common.Hops.Proof.On
import Rime.Mldsa87.Proof.BoxBook
import Rime.Mldsa87.Proof.BoxJoinWait
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Common
open Rime.Core.Join (fixed_bind fixed_pure fixed_map fixed_sample lawWith_bind lawWith_pure)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
abbrev Right (ρ : Row) (W : World ρ.n) := Relay ρ W × Ideal.State ρ W.qC
abbrev rightHost (x : Call ρ W) (u : Right ρ W) : SP W Cn (x.Reply × Right ρ W) :=
  Law.nest (toIdeal C' O).host (Hop.under (toIdeal C' O).V (Ideal.answer O .first)) x u
abbrev RH (g : (z : Sp W) → SV W Cn z) (y : Ideal.Call ρ W.qC ⊕ At W) (t : Ideal.State ρ W.qC) :
    PMF (Two Ideal.Call.Reply (fun _ => Dig) y × Ideal.State ρ W.qC) :=
  fixed g (Hop.under (toIdeal C' O).V (Ideal.answer O .first) y t)
def ih (x : Call ρ W) (k : Relay ρ W) : Y ρ W (x.Reply × Relay ρ W) := (toIdeal C' O).host x k
theorem right_eq (g : (z : Sp W) → SV W Cn z) (x : Call ρ W) (u : Right ρ W) :
    fixed g (rightHost C' O x u) = (lawWith (RH C' O g) (ih C' O x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2) := by
  show fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> ((toIdeal C' O).host x u.1).serve _ u.2) = _
  rw [Core.Join.fixed_map]; exact congrArg _ (fixed_serve _ _ _ _)
section tables
variable (g : (z : Sp W) → SV W Cn z)
abbrev gI : (z : Ideal.Cell ρ W.qC) → z.Ans Cn := fun z => g (.inr z)
theorem RH_side (c : At W) (t : Ideal.State ρ W.qC) : RH C' O g (.inr c) t = pure (g (.inl c), t) := rfl
theorem RH_box (y : Ideal.Call ρ W.qC) (t : Ideal.State ρ W.qC) : RH C' O g (.inl y) t = fixed (gI g) (Ideal.answer O .first y t) :=
  fixed_via (fun _ => rfl) _
def hashAt (y : Bytes) : Out := g (.inr (.f y))
def seedAt (c : At W) : Fin ρ.K → Digits ρ × Offsets := g (.inr (.seed (none, c)))
def coinsAt (c : At W) : Coins ρ := g (.inr (.coins (none, c)))
def digitsAt (c : At W) : Mixes ρ := fun k => (seedAt g c k).1
def pickOf (x : Bytes) : Option Pick :=
  (challenge ρ.filt (hashAt g (take 64 (hashAt g x)))).map (⟨x, take 64 (hashAt g x), ·⟩)
def testAt (c : At W) : Option (Mixes ρ) :=
  if Named c.1 c.2 (g (.inr (.gm (head c.2)))) ∧ low ρ.wb (g (.inl c)) ∧ narrow (digitsAt g c) then some (digitsAt g c) else none
def ptsAt (A : Mat) (total : Parts ρ) (c : At W) (u : Mixes ρ) : Fin ρ.K → Bytes :=
  points A total c.2 (fun k => (seedAt g c k).2) u
theorem fixed_tested (c : At W) : fixed g ((tested c.1 c.2).via route) = pure (testAt g c) := by
  rw [fixed_route]; rfl
theorem fixed_pick (x : Bytes) : fixed (down g) (pick (fun y => deep (.f y)) ρ.filt x) = pure (pickOf g x) := rfl
theorem fixed_picked (A : Mat) (total : Parts ρ) (c : At W) (u : Mixes ρ) :
    fixed g ((picked A total c.1 c.2 u).via route) = pure (ptsAt g A total c u, fun k => pickOf g (ptsAt g A total c u k)) := by
  rw [fixed_route, picked, Core.Join.fixed_bind]
  refine (PMF.pure_bind _ _).trans ?_
  have e := fixed_each (down g) (p := fun k => pick (fun y => deep (.f y)) ρ.filt (ptsAt g A total c u k))
    (v := fun k => pickOf g (ptsAt g A total c u k)) fun k => fixed_pick g _
  rw [Core.Join.fixed_bind]
  show ((fixed (down g) (each ρ.K fun k => pick (fun y => deep (.f y)) ρ.filt (ptsAt g A total c u k))).bind
    fun a => fixed (down g) (pure (ptsAt g A total c u, a))) = _
  rw [e]
  exact PMF.pure_bind _ _
end tables

def cover (s : Pair) (i : Fin ρ.n) (E : Pieces ρ W) : Pieces ρ W := if i ∈ C'.1 then E else update E C' s
def dataOf (s : Front ρ W (Wait ρ W)) (sh : Fin ρ.n → Option (Pieces ρ W)) (tk : Fin W.qC) (a : Slot ρ W) (i : Fin ρ.n) :
    Ideal.Data ρ :=
  ⟨s.k.A, image s.k.A s.k.s, ⟨(a.full s.x.img tk).isSome, honest a.S, i, a.total, (a.full s.x.img tk).getD 0,
    fun k => a.sum fun n => (s.x.img n).images k, ∑ j ∈ honest a.S, shareOf (update ((sh j).getD 0) C' 0) j a.S⟩⟩
def usedOf (s : Front ρ W (Wait ρ W)) (tk : Fin W.qC) (j : Fin ρ.n) : Option (Option Dig) :=
  match s.book.slots tk with
  | none => none
  | some a => if (a.full s.x.img tk).isSome then
      match a.mates j with
      | none => none
      | some n => if n ∈ s.book.asked then
          match s.book.said n with
          | some (.inl c, _) => if c.1 = tk then some (some c.2) else none
          | _ => if Leads j a.S then some none else none
        else none
    else none
def PlanOk (g : (z : Sp W) → SV W Cn z) (s : Front ρ W (Wait ρ W)) (c : At W) (q : Open ρ) : Prop :=
  ∃ a u, s.book.slots c.1 = some a ∧ (a.full s.x.img c.1).isSome ∧ testAt g c = some u ∧ ∀ k,
    let o := one O s a k (u k) (pickOf g (ptsAt g s.k.A a.total c u k)) (coinsAt g c k)
    (q k).1 = o.1 ∧ (¬ s.book.Released a (.inl c) k → (q k).2 = o.2)
structure Rel (g : (z : Sp W) → SV W Cn z) (s : Front ρ W (Wait ρ W)) (u : Right ρ W) : Prop where
  live : s.lost = false
  lost : u.2.lost = false
  rho : u.2.rho = s.k.rho
  A : u.2.A = s.k.A
  kA : u.1.A = s.k.A
  star : u.2.star = fun _ => image s.k.A s.k.s
  r : u.1.r = s.k.r
  asked : u.1.asked = s.asked
  dealt : u.2.dealt = s.img.map fun img => (image s.k.A s.k.s, ∑ C, img C)
  dealt' : u.1.dealt = s.img.isSome
  shares : s.shares = fun i => (u.1.shares i).map (cover C' s.k.s i)
  had : s.img = none → ∀ i, u.1.shares i = none
  full : s.book.next ≠ 0 → ∀ i ∉ W.C, (u.1.shares i).isSome
  book : u.1.book = { s.book with given := [] }
  img : u.1.x = s.x.img
  ok : s.book.Ok
  kinds : ∀ n i S, s.book.toks n = some (i, S) → ¬ Leads i S → ∃ R w, s.x.img n = .plain R w
  served : ∀ n R d, s.x.img n = .lead R d → ∀ k, O.serves (d k)
  slots : ∀ tk a, s.book.slots tk = some a → ∃ i S, s.book.toks tk = some (i, S) ∧ u.2.slots tk = some (dataOf C' s u.1.shares tk a i)
  noslot : ∀ tk, s.book.slots tk = none → u.2.slots tk = none
  used : ∀ tk j, u.2.used tk j = usedOf s tk j
  given : u.2.given = s.book.given
  plans : ∀ c q, s.x.plan c = some q → PlanOk O g s c q
  leadAsked : ∀ n i S, s.book.toks n = some (i, S) → Leads i S → n ∈ s.book.asked → (s.book.slots n).isSome
  said : ∀ n c f, s.book.said n = some (.inl c, f) → ∀ a, s.book.slots c.1 = some a → (a.full s.x.img c.1).isSome →
    ∃ q, s.x.plan c = some q ∧ ∃ j, a.mates j = some n ∧ f = fun k => (q k).1 j
end Rime.Mldsa87.Box.Join
