import Rime.Counted.Proof.Signing.Step
open Cost
noncomputable section
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.Signing
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog PK call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {δ : ℝ≥0∞} {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {v w : Val} {c : Code} {m : ℕ}

theorem guard {Q α : Type} {R : Q → Type} {J : Port Q R} {P : Prop} {d : Decidable P} {p q : Prog Q R α} {r c' c'' m' m''}
    (h : Ev E v P (sized 2) c m) (h' : _root_.Cost.Ex E δ J v p r c' m') (h'' : _root_.Cost.Ex E δ J v q r c'' m'') :
    _root_.Cost.Ex E δ J v (if P then p else q) r (.ite c c' c'') (m + m' + m'' + 1) := (test h h' h'').mono (fun _ _ => id) (by omega)

def signing (z : Base x) (y : Dig × (Fin x.ρ.n → Seed)) (k : Dig × Key) (c : Masked.Session x.ρ x.W) :
    Masked.Z x.ρ x.W (Option (Fin x.ρ.K → Option (Vec 5 Fq)) × Masked.Link x.ρ x.W × List (Note x.G)) :=
  if k.1 = y.1 then do
    let o ← each x.ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit z.1.gid j (y.2 j)) else pure (c.commits j, 0)
    if ∀ j, (o j).1 = c.commits j then do
      let p ← Masked.picks z.1 Masked.fips c (∑ j, (o j).2)
      if ∃ m, (p m).isSome then do
        let X ← Masked.H (.challenges c.ssid (Share.cts p)); let v ← Masked.values z.1 z.2.1 y.1 k.2
        let N ← pure (shareOf z.2.1.E z.2.1.i c.S)
        let s ← each x.ρ.K fun m => (p m).elim (pure none) fun a => shareAt (z.2.1, c.S, v, X, m, a.c, N)
        pure (some s, ⟨z.2.2.2.offer, none⟩, [.answer c.ssid (Share.given p s)])
      else pure (none, ⟨z.2.2.2.offer, none⟩, [])
    else pure (none, ⟨z.2.2.2.offer, none⟩, [])
  else pure (none, z.2.2.2, [])
theorem sign_eq (z : Base x) (u d) : Masked.step z.1 z.2.1 z.2.2.1 (.sign u d) z.2.2.2 =
    z.2.2.2.other.elim (pure (none, z.2.2.2, [])) fun k => k.2.elim (pure (none, z.2.2.2, [])) (signing z (u, d) k.1) := by
  obtain ⟨g, a, r, o, _ | ⟨k, _ | c⟩⟩ := z <;> rfl
theorem shares_made (x : Caps) : Made 100 fun c => x.ρ ∈ Rime.rows → ∀ E (s : Fin x.ρ.K → Option (Vec 5 Fq)) w, table (maybe five') s w →
    Ev E w s (sized 7809221) c 25500 :=
  ⟨_, fun row E s w p => by
    have : Fact (x.ρ ∈ Rime.rows) := ⟨row⟩
    have K := (row_facts _ row).2.2.2.1
    refine ((ev_id p).unload.as fun _ ⟨g, e, q⟩ => ?_).le (by decide +kernel)
    have a := listed_sized (b := 32004) ⟨g, e, fun i => maybe_sized (q i)⟩
    have := size_list (f := s) (b := 32004) fun i => (maybe_sized (q i)).1 ▸ (maybe_sized (q i)).2
    exact ⟨a, a ▸ by omega⟩, Sized.out.trans (by decide +kernel)⟩
abbrev signSteps (ρ : Row) (φ : Fees) : ℕ := valueSteps ρ.K φ + ρ.K * (sharedSteps (mates ρ) φ + Steering.steerSteps + 1660000 + 16 * φ.call + 56803 * φ.bit) +
  ρ.t * (1200 + φ.big + 915 * φ.bit) + 626000000 + shareSteps + φ.big + 525 * φ.bit
theorem signing_made (x : Caps) : Made 107000 fun c => ∀ E φ [Lends E x φ], ∀ δ (θ : Ghost x) (z : Base x) y k a u w t t',
    base z u → both (sized 514) (table (sized 386)) y w → both (sized 514) (sized 258) k t → content a t' →
    _root_.Cost.Ex E δ (askPort θ φ) (pair (pair (pair u w) t) t') (signing z y k a) (result 7809221 1640000) c (signSteps x.ρ φ) :=
  ⟨_, fun E φ L δ θ z y k a u w t t' p q q' q'' => by
    have : Has _ z u := ⟨p⟩; have : Has _ y w := ⟨q⟩; have : Has _ k t := ⟨q'⟩; have : Has _ a t' := ⟨q''⟩
    refine Ex.mono (by
      unfold signing
      exact guard Ev.want (next (Ex.members (r := both (sized 514) wraps) upParties (fun _ => Ev.want) (fun _ => inferInstance) fun _ => leaf)
        fun o => guard Ev.want (next (exPicks (H := viaFips) (h' := inferInstance) (h'' := Ev.want (r := wraps)) (e := ⟨by omega⟩)) fun s =>
          guard Ev.want (next inferInstance fun X => next inferInstance fun v => next (Ex.pure (h := Ev.want (r := pairs 17))) fun N =>
            next (exTries (s := fun _ => maybe five') (h := fun i => (orNot (r := coded Fine) Ev.want leaf
              fun _ => inferInstance).mono (fun _ _ => id) (show _ ≤ sharedSteps (mates x.ρ) φ + 150 by omega))) fun r =>
              have := (ev_snd (v := pair (pair (pair (pair (pair (pair (pair (pair u w) t) t') o.w) s.w) X.w) v.w) N.w) r.ok).comp
                ((shares_made x).spec L.row E r.a)
              Ex.pure (h := Ev.want)) leaf) leaf) leaf) (fun _ _ => id) ?_
    rw [a.S.2]
    simp only [signSteps, picksSteps, wd_eq, show Nat.size 5 = 3 by decide, show Nat.size 244 = 8 by decide]; norm_num; ring_nf; omega,
    Sized.out.trans (by decide +kernel)⟩
end Rime.Counted.Signing
