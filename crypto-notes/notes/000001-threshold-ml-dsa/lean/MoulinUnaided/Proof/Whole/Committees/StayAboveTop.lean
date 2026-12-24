import Moulin.Proof.Chain.TopJoin
import Moulin.Proof.Chain.TopSecret
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Box.Gadget
import MoulinUnaided.Proof.Join.Boxed
import MoulinUnaided.Proof.Whole.Channels.DrawTop
import MoulinUnaided.Proof.Whole.Committees.Reuse
import MoulinUnaided.Whole.Parts.KitOk
open Common.Hop Moulin.Proof MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.DigestLayer.OnHosts MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Committees.OneWorld
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Pairwise.OnHosts (Up given table_one pair_one)
open Moulin.Engine
open _root_.Common (Layer Game Gains Nothing Sends onBelow)
open Common.Hop (Tools)
variable {G : Box.Setup} {α β σ₀ Q : Type} {R : Q → Type} {n : ℕ} (k : Kit G) (Φ : Family G n R α σ₀)

def forward : (x : Call k Φ) → Prog (OnHosts.Up (net k Φ) k.N ⊕ Empty) (Two (OnHosts.Up.Reply (net k Φ) k.N) Nothing) (Call.Reply k Φ x)
  | .take _ => pure none
  | .act x => call (Sum.inl x)
theorem taking_reads : (taking (β := β) k Φ).Reads (isOra k Φ) Up.isOra (fun _ => ()) (fun _ => forward k Φ) id where
  host s x hx := by
    rcases x with b | x
    · cases hx
    · cases x <;> first | rfl | cases hx
  weigh t x n hx := by
    rcases x with b | x
    · cases hx
    · cases x <;> first | exact ⟨rfl, le_rfl, fun _ => trivial⟩ | cases hx
theorem taking_steps (c : OnHosts.Up (net k Φ) k.N ⊕ Empty → Bool) (w : ℕ) (hc : ∀ y, Up.isOra y = false → (c (.inl y)).toNat ≤ w) :
    (taking (β := β) k Φ).Steps (isOra k Φ) c (fun _ => True) w where
  first _ := trivial
  host x s hx _ := by
    rcases x with b | x
    · simp only [taking]
      split
      · exact ⟨hc _ rfl, fun _ => trivial⟩
      · trivial
    · cases x with
      | go y e =>
        rcases y with ⟨l, y⟩
        · cases y <;> simp only [taking] <;> (try split) <;> first | trivial | exact ⟨hc _ rfl, fun _ => trivial⟩
      | _ => first | exact (hx rfl).elim | exact ⟨hc _ rfl, fun _ => trivial⟩ | trivial
  last _ _ _ := trivial
theorem taking_calls : (taking (β := β) k Φ).Steps (isOra k Φ) (Sum.elim Up.isOra fun _ => true) (fun _ => True) 0 :=
  taking_steps k Φ _ 0 fun _ h => (congrArg Bool.toNat h).le
theorem taking_sends : (taking (β := β) k Φ).Steps (isOra k Φ) (onBelow (!Up.isOra ·)) (fun _ => True) 1 :=
  taking_steps k Φ _ 1 fun _ _ => Bool.toNat_le _

theorem game_eq (A : Player k Φ) : Game.chance (game k Φ) A = (linked k Φ).chance (taken A) :=
  chance_comp _ _ A
abbrev drawnGame := Lines.Stay.drawn Φ.B (drawn k) (·.pk) (digests k Φ)
theorem first_drawn (T) : lazyT (digests k Φ).ν (raise ((OnHosts.given k.N k.K (digests k Φ)).first ())) T =
    lazyT (digests k Φ).ν (raise ((drawnGame k Φ).first ())) T := by
  change PMF.bind _ _ = PMF.bind (PMF.map _ _) _
  symm
  refine (PMF.bind_map _ _ _).trans ?_
  rfl
theorem given_eq (X) : (OnHosts.given k.N k.K (digests k Φ)).chance X = (drawnGame k Φ).chance X := by
  have h1 := Hop.valued _ _ _ _ (OnHosts.given k.N k.K (digests k Φ)) X
  have h2 := Hop.valued _ _ _ _ (drawnGame k Φ) X
  refine (ENNReal.ofReal_eq_ofReal_iff (chance_nonneg _ _) (chance_nonneg _ _)).1 (h1.trans (Eq.trans ?_ h2.symm))
  exact congrArg (avg · _) (first_drawn k Φ _)
theorem unreused {k : Kit G} (hk : k.Fine) (p) (l) : ¬ (k.A p).Reused l := fun ⟨_, _, c, _, y, _, _, e⟩ =>
  (hk.2.1 p).2.2 y c (by rw [e])
theorem reuse_zero {k : Kit G} {Φ : Family G n R α σ₀} (hk : k.Fine) (A : Player k Φ) :
    reuse k.A (forTable A) = 0 ∧ reuse k.A (forPair A) = 0 :=
  ⟨OnHosts.reuse_zero (unreused hk)
      (table_one k.N k.K ((n + 1) * k.nb) (through k) (digests k Φ) (seen k Φ) (taken A)),
    OnHosts.reuse_zero (unreused hk)
      (pair_one k.N k.K ((n + 1) * k.nb) (through k) (digests k Φ) (seen k Φ) (taken A))⟩

structure Parts : Prop where
  (linked : Linked) (keys : Passing) (coded : Coded) (net : Lines.Stay.Netted)
  (split : Lines.Stay.Parts) (plays : Lines.Stay.Passing)
attribute [local irreducible] Game.chance Layer.run
theorem step (T : Tools) {I I' Q Q' β β' D : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R β I' R' β') (s : L.σ) {o o' c w m}
    {data : L.σ → D} (r : ∃ ans, L.Reads o o' data ans c) (a : L.Steps o (Sum.elim o' fun _ => true) (fun _ => True) w)
    (b : L.Steps o (onBelow (!o' ·)) (fun _ => True) m) {B v N} (hv : Gains.Bounds v o B) (hs : Sends o B N) :
    (v.under c (w * (N + 2))).Bounds o' (L.run B) ∧ Sends o' (L.run B) (m * (N + 2)) := by
  obtain ⟨ans, r⟩ := r
  have p := T.passes _ _ _ _ _ _ _ _ L _ _ c (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
  exact ⟨p.1 ⟨s⟩ B v _ ((T.owns _ _ _ _ _ _ _ _ L _ _ B N hs).1 _ _ (Chain.steps_below a)) hv,
    p.2.1 B _ ((T.owns _ _ _ _ _ _ _ _ L _ _ B N hs).1 _ _ b)⟩
theorem fronts_of (T : Tools) (P : Parts) : Fronts := fun G α σ₀ Q R n k Φ c ⟨b1, b2, b3, b4, b5⟩ A x => by
  refine ⟨fun v M hv hs => ?_, fun F h => ?_⟩
  · obtain ⟨c1, c2, c3, c4⟩ := P.plays (eng G) _ _ _ _ _ _ α _ _ n _ Φ.B k.A k.nb Φ.route Φ.Λ (drawn k) (·.pk) Φ.ask x 2 c b1 b2 b3 b4 b5
    obtain ⟨d1, d2, d3⟩ := (P.keys (eng G) _ _ _ α _ k.N k.K ((n + 1) * k.nb) (through k)).1 (net k Φ) 0 1 c4
    obtain ⟨v1, s1⟩ := step T (taking k Φ) (fun _ => [], []) ⟨_, taking_reads k Φ⟩ (taking_calls k Φ) (taking_sends k Φ) hv hs
    obtain ⟨v2, s2⟩ := step T (toKeys k Φ) (.of k.K 0 0, .init, fun _ => [], .empty) d1 d2 d3 v1 s1
    obtain ⟨v3, s3⟩ := step T (toLine k Φ x) (fun _ => [], ⟨[], Lines.start Φ.Λ⟩) c1 c2 c3 v2 s2
    refine ⟨?_, fun i => Law.calls_mono (s3 i) (by omega)⟩
    refine (congrArg (Gains.Bounds · _ _) ?_).mp v3
    have e : 3 * 2 * c * (2 * 1 * (1 * (M + 2) + 2) + 2) + ((2 * 0 + 1024) * (1 * (M + 2) + 2) + 0 * (M + 2)) =
        1024 * (M + 4) + 6 * c * (2 * M + 10) := by ring
    rw [front, ← e]
    simp only [Gains.under, id, add_assoc, mul_add]
  · exact Chain.leaves_run (toLine k Φ x) (Chain.leaves_run (toKeys k Φ) (P' := F)
      (Chain.leaves_run (taking k Φ) (P' := F) h fun _ _ e => e) fun _ _ e => e) fun _ _ e => e
theorem above_of (P : Parts) : Above := fun G α σ₀ Q R n k Φ ok hk ⟨sp, law, sh⟩ A ι L d g => by
  have e := (serves G).2.2.2 ok
  have hp : ∀ p, (k.A p).Ok ∧ DigestLayer.Splits (k.A p) Φ.B := fun p => ⟨(hk.2.1 p).1, sp p⟩
  have gh := P.net _ _ _ _ _ _ _ _ _ n _ Φ.B k.A k.nb Φ.route Φ.Λ Φ.S e hp law
  have h2 := P.linked _ _ _ _ _ _ k.N (digests k Φ) (net k Φ) (seen k Φ) k.K ((n + 1) * k.nb) (through k) (taken A) gh
  have h3 : (drawnGame k Φ).chance (keyless A) ≤ Lines.Stay.finds Φ.B k.A k.nb Φ.route Φ.Λ (drawn k) (·.pk) (keyless A) +
        (n + 1) * k.nb ^ 2 / 2 ^ 512 + ∑ x, (Φ.Λ.at x).chance (hashless A x) :=
    P.split _ _ _ _ _ _ _ _ _ n _ Φ.B k.A k.nb Φ.route Φ.Λ Φ.S e hp law _ (drawn k) (·.pk) Φ.ask (keyless A) sh
  have c1 : prf (joint k.N (through k)) (forTable A) ≤ prf k.f (coded k.A (forTable A)) +
      OnHosts.coll k.A (forTable A) + reuse k.A (forTable A) :=
    P.coded _ _ _ _ _ _ _ k.A k.f (forTable A) fun p => (hp p).1
  have c2 : prf (joint k.N (through k)) (forPair A) ≤ prf k.f (coded k.A (forPair A)) +
      OnHosts.coll k.A (forPair A) + reuse k.A (forPair A) :=
    P.coded _ _ _ _ _ _ _ k.A k.f (forPair A) fun p => (hp p).1
  have z := reuse_zero hk A
  have h0 := game_eq k Φ A
  have hg := given_eq k Φ (keyless A)
  obtain ⟨c, e2, h2'⟩ : ∃ c, links A = c + prf k.f (coded k.A (forTable A)) +
      prf k.f (coded k.A (forPair A)) + (n + 1) * k.nb / 2 ^ 256 + (n + 1) * k.nb ^ 2 / 2 ^ 512 ∧
      (linked k Φ).chance (taken A) ≤ c + prf (joint k.N (through k)) (forTable A) +
      prf (joint k.N (through k)) (forPair A) + ((n + 1) * k.nb : ℕ) / 2 ^ 256 +
      (OnHosts.given k.N k.K (digests k Φ)).chance (keyless A) := ⟨_, rfl, h2⟩
  rw [Nat.cast_mul, Nat.cast_succ] at h2'
  rw [coll]
  linarith [Draws.seeds_hold _ _ _ _ _ _ _ d g A]
end MoulinUnaided.Whole.Committees.OneWorld
