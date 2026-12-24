import Potluck.Single.Defs
import Faest.Proof.RealG1Tail
/-! The real signer against one that samples the grinding answers itself and writes them into the cache. -/
namespace Faest.Single.RealTree
open Prog hiding pure bind
open Ctx
variable {C : Ctx}

def gq' (ch2 : C.Ch2) (a : List C.K) (mu : C.Mu) (ctr : Nat) : Query :=
  ⟨.H23, C.z3' ch2 a mu (BitVec.ofNat 32 ctr)⟩

theorem gq'_inj {ch2 : C.Ch2} {a mu} {i j : Nat} (hi : i < 2 ^ 32) (hj : j < 2 ^ 32)
    (h : gq' ch2 a mu i = gq' ch2 a mu j) : i = j :=
  ofNat32_inj hi hj (toBits_injective (List.append_cancel_left (Query.mk.inj h).2))

theorem wp_grind' (ch2 : C.Ch2) (as : List C.K) (mu : C.Mu) (f) : ∀ (fuel ctr : Nat) (c : Cache C.P.M),
    ctr + fuel ≤ 2 ^ 32 → (∀ j, ctr ≤ j → j < ctr + fuel → c.lookup (gq' ch2 as mu j) = none) →
    wp (C.grind' ch2 as mu fuel ctr) c f = (C.sampleUntil (S := Sig.empty) fuel).expect fun l =>
      f (C.gres ctr l, ((l.zipIdx ctr).map fun p => (gq' ch2 as mu p.2, p.1)).reverse ++ c)
  | 0, _, _, _, _ => rfl
  | fuel + 1, ctr, c, hb, hf => by
    rw [grind', sampleUntil, Ctx.hash, wp_bind, wp_bind,
      wp_ask_miss (q := ⟨.H23, C.z3' ch2 as mu (BitVec.ofNat 32 ctr)⟩) (hf ctr (Nat.le_refl _) (by omega)),
      expect_bind, expect_bits]
    refine avg_congr fun a => ?_
    simp only [wp_pure]
    split
    · next h => simp [gres, h, gq']
    · next h =>
      rw [expect_bind, wp_grind' ch2 as mu f fuel (ctr + 1) _ (by omega)]
      · simp [gres, h, gq']
      · intro j h1 h2
        rw [lookup_cons_ne, hf j (by omega) (by omega)]
        intro e
        have := gq'_inj (i := j) (j := ctr) (by omega) (by omega) e
        omega

def draftOf (p : C.Presig) (δ : C.Chal) : Draft C := ⟨p.pub, p.a, (C.revealed δ).map fun α => p.keys.getD α 0⟩
def tokenOf (p : C.Presig) (ans : List C.Ans) : Token C := (draftOf p (openingOf C ans), ans)

def entries (t : Token C) (mu : C.Mu) : Cache C.P.M :=
  t.2.zipIdx.map fun e => (gq' t.1.pub.ch2 t.1.a.toList mu e.2, e.1)

/-- `entries` in the order in which the real loop caches them. The other branch is never taken. -/
def table (t : Token C) (mu : C.Mu) : Cache C.P.M :=
  if t.2.length ≤ 2 ^ 32 then (entries t mu).reverse else entries t mu

def Used (ch2 : C.Ch2) (a : Vector C.K 7) (c : Cache C.P.M) : Prop :=
  ∃ q : Query, q.tag = .H23 ∧ (toBits ch2 ++ bitsK a.toList).isPrefixOf q.inp = true ∧ c.lookup q ≠ none

theorem wp_finish (p : C.Presig) (mu : C.Mu) {c : Cache C.P.M} (h : ¬ Used p.pub.ch2 p.a c) (f) :
    wp (C.finish p mu) c f = (C.sampleUntil (S := Sig.empty) (2 ^ 32)).expect fun l =>
      f (sigOf C (tokenOf p l) mu, table (tokenOf p l) mu ++ c) := by
  unfold Ctx.finish challenge
  rw [bind_eq, wp_bind, wp_grind' _ _ _ _ _ _ _ (by omega)]
  · refine expect_congr_on ((sampleUntil_gres _ _).and (sampleUntil_length _ _)) fun l hl => ?_
    have e : table (tokenOf p l) mu = (entries (tokenOf p l) mu).reverse := ite_eq_left hl.2
    rw [e, hl.1.2 (hl.1.1 (by decide)), show C.lastCh l = lastOf C l from rfl]
    by_cases ha : C.admissible (lastOf C l) = true
    · simp only [pure_eq, wp_pure, sigOf, tokenOf, draftOf, openingOf, entries, ite_eq_left ha, Option.map_some, Nat.zero_add]
    · rw [ite_eq_right ha, show sigOf C (tokenOf p l) mu = none from ite_eq_right ha]; rfl
  · refine fun j _ _ => Classical.not_not.1 fun hn => h ⟨_, rfl, ?_, hn⟩
    exact List.isPrefixOf_iff_prefix.2 ⟨_, (List.append_assoc _ _ _).symm⟩

/-- The cache, and whether programming met a used prefix. -/
abbrev MidSt (C : Ctx) := Cache C.P.M × Prop

def midFin (t : Token C) (mu : C.Mu) (s : MidSt C) : (Vector C.K 7 × Option (Signature C.P)) × MidSt C :=
  ((t.1.a, sigOf C t mu), table t mu ++ s.1, s.2 ∨ Used t.1.pub.ch2 t.1.a s.1)

def midRun {α : Type} (p : Prog C.O α) (s : MidSt C) : Prog Sig.empty (α × MidSt C) :=
  (Faest.run p s.1).bind fun r => .pure (r.1, r.2, s.2)

theorem expect_midRun {α : Type} (p : Prog C.O α) (s : MidSt C) (f) :
    (midRun p s).expect f = wp p s.1 fun r => f (r.1, r.2, s.2) := expect_bind _ _ _

def draw (p : C.Presig) : Prog Sig.empty (Token C) := (C.sampleUntil (2 ^ 32)).bind fun ans => .pure (tokenOf p ans)

def lateH (k : C.Key) (pk : PK C.P) : Handler (SignerSig C C.Presig) Sig.empty (MidSt C)
  | .ro q, s => midRun (ask (S := C.O) q) s
  | .pre, s => midRun ((C.freshPresig k pk).bind fun p => .pure (p.pub, p)) s
  | .fin p mu, s => (draw p).bind fun t => .pure (midFin t mu s)

theorem simLe_midRun {α : Type} (p : Prog C.O α) (s : MidSt C) :
    SimLe (fun x y => x.1 = y.1 ∧ x.2 = y.2.1) (fun y => y.2.2) (Faest.run p s.1) (midRun p s) := by
  intro f₁ f₂ _ _ hR _
  rw [expect_midRun]
  exact wp_mono p s.1 fun r => hR _ _ ⟨rfl, rfl⟩

theorem simLe_lateFin (p : C.Presig) (mu : C.Mu) (s : MidSt C) :
    SimLe (fun x y => x.1 = y.1 ∧ x.2 = y.2.1) (fun y => y.2.2)
      (Faest.run ((C.finish p mu).bind fun σ => .pure (p.a, σ)) s.1)
      ((draw p).bind fun t => .pure (midFin t mu s)) := by
  by_cases h : Used p.pub.ch2 p.a s.1
  · refine SimLe.of_bad _ ?_
    rw [draw, all_bind, all_bind]
    exact all_of_forall (fun _ => Or.inr h) _
  · intro f₁ f₂ _ _ hR _
    change wp _ s.1 f₁ ≤ _
    rw [wp_bind, wp_finish p mu h, draw, expect_bind, expect_bind]
    exact expect_mono _ fun l => hR _ _ ⟨rfl, rfl⟩

theorem real_le_late (k : C.Key) (pk : PK C.P) {α : Type} (X : Prog (SignerSig C C.Presig) α) (W : α → Prop) :
    wp (X.lift (realSigner C k pk)) [] (fun r => ind (W r.1)) ≤
      (X.simulate (lateH k pk) ([], False)).expect fun r => ind (W r.1 ∨ r.2.2) := by
  have e : wp (X.lift (realSigner C k pk)) [] (fun r => ind (W r.1)) =
      (X.simulate (fun q c => Faest.run (realSigner C k pk q) c) []).expect fun r => ind (W r.1) :=
    congrArg (fun p : Prog Sig.empty (α × Cache C.P.M) => p.expect fun r => ind (W r.1))
      (simulate_lift (S' := C.O) (realSigner C k pk) lazyRO X [])
  rw [e]
  refine (SimLe.simulate (h₂ := lateH k pk) (R := fun c s => c = s.1) (bad := fun s => s.2) ?_ ?_ X
    (t := ([], False)) rfl).ind_le (fun a b h w => .inl (h.1 ▸ w)) fun _ => .inr
  · intro q s hs
    cases q with
    | ro q => exact all_bind.2 (all_of_forall (fun _ => hs) _)
    | pre => exact all_bind.2 (all_of_forall (fun _ => hs) _)
    | fin p mu => exact all_bind.2 (all_of_forall (fun _ => Or.inl hs) (draw p))
  · rintro q c s rfl -
    cases q with
    | ro q => exact simLe_midRun (ask (S := C.O) q) s
    | pre => exact simLe_midRun ((C.freshPresig k pk).bind fun p => .pure (p.pub, p)) s
    | fin p mu => exact simLe_lateFin p mu s

end Faest.Single.RealTree
