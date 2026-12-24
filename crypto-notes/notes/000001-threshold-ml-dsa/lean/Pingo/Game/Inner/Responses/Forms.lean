import Pingo.Game.Inner.Responses.Dress
import Pingo.Game.Inner.Ledger.Host

/-! # Pingo: responses, parts and guesses at a key in stages 9 and 10, and what stage 10 keeps -/
noncomputable section
namespace Pingo.Game.Resp
open Classical Finset Function
open Common Pads
open Coin (rows)
variable {Γ : Family}

section Defs
variable (C : Finset (Party Γ)) (part : Parts Γ) (l : Ledger Γ) (s : St Γ) (vw : Dig) (y : Site Γ) (j : Place Γ) (p : Slot Γ)
/-- The true value of a response. -/
def val : Vec 5 Fq := modq (JointTest.parts ((s.late y.2.1 y.2.2.1 y.1.k j).elim 0 (·.nonce))).1 +
  scale ((l.scored y.2.1 y.2.2.1 y.1.k j).elim 0 (·.1)) (part (y.2.2.2.S j) (y.2.2.2.team y.2.2.1)).share
def valued (v : Vec 5 Fq) : St Γ := { s with value := fun w q => if (w, q) = (vw, j) then v else s.value w q }
def locked (u : Vec 5 Fq) : St Γ := { s with lock := fun w q => if (w, q) = (vw, j) then some u else s.lock w q }
/-- The part closes and the check clears. -/
def Frees (T : Tapes Γ) : Prop := l.Closes C y.2.2.2 vw j p ∧ y.1.Clears T y.2.2.2 C
def keyLaw (T : Tapes Γ) : PMF F :=
  if y.2.2.2.S (Γ.seat j y.2.2.1 p) ∈ C then .pure (keyAt T y.2.2.2 vw (Γ.seat j y.2.2.1 p)) else unif F
def lastPart (T : Tapes Γ) (ξ : F) : F :=
  ξ - ∑ q, if y.2.2.2.S q ∈ C then y.1.partAt T y.2.2.2 vw (Γ.seat j y.2.2.1 p) q else (l.got (.part vw q p)).getD 0
def freed (ξ : F) (u : Place Γ → Vec 5 Fq) : St Γ :=
  { s with
    key := if y.2.2.2.S (Γ.seat j y.2.2.1 p) ∈ C then s.key
      else update s.key vw (update (s.key vw) (y.2.2.2.S (Γ.seat j y.2.2.1 p)) (some ξ))
    locks := update s.locks vw (some u) }
/-- The locks that a release sets, from uniform ones. -/
def settle (u : Place Γ → Vec 5 Fq) (i : Place Γ) : Vec 5 Fq :=
  if (kep C y).min = i then ∑ j ∈ hon C y, gap C l s.tapes vw (s.value vw) y j - ∑ j ∈ (kep C y).erase i, u j else u i
/-- The answer to a guess at a key. -/
def tried (i : Party Γ) (x : F) : Option (Vec 5 Fq) := if s.key vw i = some x then ((l.scene vw).bind (l.place ·.ct)).bind fun y =>
  (s.locks vw).bind fun u => if e : ∃ p, y.2.2.S p = i then some (u e.choose) else none else none
end Defs

variable {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {s : St Γ} {vw : Dig} {y : Site Γ} {j : Place Γ}
  {p : Slot Γ} {t : Fips}
section Forms
variable (e : site l vw = some y)
include e
theorem respond_late : lawWith fipsRo (stage C key part 10 l (.respond vw j) s) t =
    (unif (Vec 5 Fq)).map fun z => ((z, valued s vw j (val part l s y j)), t) := by
  rw [site] at e
  simp only [stage, Nat.reduceLT, if_false, responds, e, Option.elim_some, lawWith_map, lawWith_sample, PMF.map_comp]
  rfl
theorem respond_early : lawWith fipsRo (stage C key part 9 l (.respond vw j) s) t =
    (if j ∈ Γ.keepers y.2.2.1 then unif (Vec 5 Fq) else .pure 0).map fun u => ((val part l s y j +
      Seeds.pads (Γ := Vec 5 Fq) (Γ.actives y.2.2.1) (pairAt (s.at C y.2.2.2) y.2.2.2 (.mask vw)) j + u, locked s vw j u), t) := by
  rw [site] at e
  simp only [stage, Nat.reduceLT, if_false, if_true, e, Option.elim_some, Seeds.response]
  split_ifs
  · simp only [lawWith_sample_seq, lawWith_pure, PMF.map, St.nonce, Nat.reduceLT, if_false]; rfl
  · simp only [pure_bind, lawWith_pure, St.nonce, Nat.reduceLT, if_false]; rw [PMF.pure_map]; rfl
theorem setLocks_eq : setLocks C l s.tapes y.2.2.2 y.2.2.1 vw (∑ q ∈ Γ.actives y.2.2.1 with y.2.2.2.S q ∉ C, s.value vw q) =
    (unif _).map (settle C l s vw y) := by
  refine congrArg (PMF.map · _) (funext fun u => funext fun i => ?_)
  simp only [settle, gap, sum_sub_distrib]; rfl
theorem part_late : lawWith fipsRo (stage C key part 10 l (.part vw j p) s) t = if Frees C l vw y j p s.tapes then
    (keyLaw C vw y j p s.tapes).bind fun ξ => ((s.locks vw).elim ((unif _).map (settle C l s vw y)) .pure).map fun u =>
      ((lastPart C l vw y j p s.tapes ξ, freed C s vw y j p ξ u), t) else (unif F).map fun a => ((a, s), t) := by
  rw [← setLocks_eq e]
  rw [site] at e
  simp only [stage, Nat.reduceLT, if_false, parts, e, Option.elim_some, keyLaw]
  refine ext_mean fun φ => ?_
  by_cases h : Frees C l vw y j p s.tapes
  · rw [if_pos h, if_pos (show _ ∧ _ from h)]
    split_ifs <;> cases s.locks vw <;> simp only [Option.elim_none, Option.elim_some, pure_bind, mean_lawWith_sample_seq,
      mean_lawWith_pure, mean_bind, mean_map, mean_pure, freed, lastPart, *, if_true, if_false]
  · rw [if_neg h, if_neg (show ¬ (_ ∧ _) from h), mean_lawWith_map, mean_lawWith_sample, mean_map]
theorem part_early : lawWith fipsRo (stage C key part 9 l (.part vw j p) s) t = if Frees C l vw y j p s.tapes then
    (keyLaw C vw y j p s.tapes).map fun ξ => ((lastPart C l vw y j p s.tapes ξ, freed C s vw y j p ξ fun q => (s.lock vw q).getD 0), t)
    else (unif F).map fun a => ((a, s), t) := by
  rw [site] at e
  simp only [stage, Nat.reduceLT, if_false, if_true, parts, e, Option.elim_some, keyLaw]
  refine ext_mean fun φ => ?_
  by_cases h : Frees C l vw y j p s.tapes
  · rw [if_pos h, if_pos (show _ ∧ _ from h)]
    split_ifs <;> simp only [pure_bind, mean_lawWith_sample_seq, mean_lawWith_pure, mean_map, mean_pure, freed, lastPart, *,
      if_true, if_false]
  · rw [if_neg h, if_neg (show ¬ (_ ∧ _) from h), mean_lawWith_map, mean_lawWith_sample, mean_map]
end Forms
theorem try_eq {n : ℕ} (h : ¬ n < 9) (i x) : lawWith fipsRo (stage C key part n l (.tryKey vw i x) s) t = .pure ((tried l s vw i x, s), t) := by
  simp only [stage, if_neg h]; rfl
theorem site_of_part {T pick} (h : l.Allows C T pick (.part vw j p)) : ∃ y, site l vw = some y :=
  let ⟨_, _, s, e, _, z, e', _⟩ := h; ⟨(s, z), site_some.2 ⟨e, e'⟩⟩

/-! ## Stage 10 keeps `Good` -/
section Keep
variable {x : Inner Γ} {a : x.Ans} {s' : St Γ} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge}
theorem Good.skip (g : Good C l s) (h : l.Allows C T pick x) (n : ∀ w j, .respond w j ≠ x) : Good C (⟨x, a⟩ :: l) s where
  legal := g.legal.cons a h
  locks w u e := let ⟨y, f, b, c⟩ := g.locks w u e; ⟨y, site_cons h f, fun j m => (b j m).cons, by rw [gap_skip (n w)]; exact c⟩
  key w i ξ e := let ⟨y, f, b⟩ := g.key w i ξ e; ⟨y, site_cons h f, b⟩
theorem Good.of_extra (g : Good C l s) (e : extra s' = extra s) : Good C l s' := by
  have a : s'.tapes = s.tapes := congrArg Extra.tapes e
  have b : s'.value = s.value := congrArg Extra.value e
  have c : s'.locks = s.locks := congrArg Extra.locks e
  have d : s'.key = s.key := congrArg Extra.key e
  exact ⟨g.legal, by rw [a, b, c]; exact g.locks, by rw [d]; exact g.key⟩
/-- No lock is set while an honest active signer has not responded. -/
theorem Good.unset (g : Good C l s) (e : site l vw = some y) (m : j ∈ hon C y) (n : ¬ l.Has (.respond vw j)) : s.locks vw = none := by
  rcases f : s.locks vw with _ | u
  · rfl
  · obtain ⟨y', e', b, -⟩ := g.locks vw u f
    cases e.symm.trans e'; exact (n (b j m)).elim
theorem valued_other {w : Dig} (n : w ≠ vw) (v) : (valued s vw j v).value w = s.value w := funext fun q => if_neg fun e => n (congrArg Prod.fst e)
theorem respond_ne {w : Dig} (n : w ≠ vw) (q : Place Γ) : Inner.respond w q ≠ .respond vw j := fun e => n (Inner.respond.inj e).1
theorem Good.respond (g : Good C l s) (h : l.Allows C T pick (.respond vw j)) (z v) : Good C (⟨.respond vw j, z⟩ :: l) (valued s vw j v) where
  legal := g.legal.cons z h
  locks w u e := by
    obtain ⟨y, f, m, n⟩ := of_respond g.legal h
    have ne : w ≠ vw := by rintro rfl; cases (g.unset f m n).symm.trans e
    obtain ⟨y, f, b, c⟩ := g.locks w u e
    exact ⟨y, site_cons h f, fun j m => (b j m).cons, by rw [gap_skip (respond_ne ne), valued_other ne]; exact c⟩
  key w i ξ e := let ⟨y, f, b⟩ := g.key w i ξ e; ⟨y, site_cons h f, b⟩
theorem Good.freed (g : Good C l s) (e : site l vw = some y) (k : Keeps p) (r : ∀ q ∈ hon C y, l.Has (.respond vw q)) (ξ : F) {u}
    (hu : u ∈ ((s.locks vw).elim ((unif _).map (settle C l s vw y)) .pure).support) : Good C l (freed C s vw y j p ξ u) where
  legal := g.legal
  locks w u' f := by
    by_cases n : w = vw
    · subst n
      cases (update_self ..).symm.trans f
      refine ⟨y, e, r, fun k hk => ?_⟩
      rcases o : s.locks w with _ | u₀ <;> simp only [o, Option.elim_none, Option.elim_some, PMF.mem_support_map_iff,
        PMF.mem_support_pure_iff] at hu
      · obtain ⟨u₀, -, rfl⟩ := hu
        rw [settle, if_pos hk]
        refine congrArg _ (sum_congr rfl fun q hq => (if_neg fun b => ?_).symm)
        exact ne_of_mem_erase hq (WithTop.coe_injective (b.symm.trans hk))
      · obtain ⟨y', e', -, c⟩ := g.locks w u₀ o
        cases e.symm.trans e'; exact hu ▸ c k hk
    · exact g.locks w u' ((update_of_ne n ..).symm.trans f)
  key w i ξ' f := by
    simp only [Resp.freed] at f
    split_ifs at f with c
    · exact g.key w i ξ' f
    by_cases n : w = vw
    · subst n
      rw [update_self] at f
      by_cases n' : i = y.2.2.2.S (Γ.seat j y.2.2.1 p)
      · exact ⟨y, e, _, mem_filter.2 ⟨(mem_keepers j).2 ⟨p, k, rfl⟩, c⟩, n'.symm⟩
      · exact g.key w i ξ' ((update_of_ne n' ..).symm.trans f)
    · rw [update_of_ne n] at f; exact g.key w i ξ' f
theorem other_ne (o : Other x) (w j) : .respond w j ≠ x := by rintro rfl; exact o
theorem Good.step (g : Good C l s) (h : l.Allows C s.tapes s.pick x) :
    ∀ r ∈ (lawWith fipsRo (stage C key part 10 l x s) t).support, Good C (⟨x, r.1.1⟩ :: l) r.1.2 := fun r hr => by
  by_cases o : Other x
  · exact (g.skip h (other_ne o)).of_extra (stage_keeps o r hr)
  cases x <;> try exact (o trivial).elim
  case part vw j p =>
    obtain ⟨y, e⟩ := site_of_part h
    rw [part_late e] at hr
    split_ifs at hr with c
    · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
      obtain ⟨ξ, -, u, hu, rfl⟩ := hr
      exact (g.freed e h.2.1 (of_closes g.legal h e c.1) ξ hu).skip h (by simp)
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact g.skip h (by simp)
  case respond vw j =>
    obtain ⟨y, e, -⟩ := of_respond g.legal h
    rw [respond_late e] at hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact g.respond h ..
  case tryKey vw i x =>
    rw [try_eq (by decide), PMF.mem_support_pure_iff] at hr
    subst hr; exact g.skip h (by simp)
end Keep
end Pingo.Game.Resp
