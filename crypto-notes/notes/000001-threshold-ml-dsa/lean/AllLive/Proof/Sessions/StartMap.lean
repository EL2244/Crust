import AllLive.Proof.Sessions.StartTr
import Common.Tools.Rounding
/-! # The state of the protocol that a state of the session game stands for: Deal, Load and Commit -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (Key gaussianSample)
variable {G : Setting} (seeds : G.Party → Dig) (v : Vals G) (M : Mat) (g : (z : Low G) → z.Ans)

def signerAt (i : G.Party) (gid : Dig) : Signer G.r :=
  ⟨⟨gid, (startOf v M).pk, (startOf v M).t⟩, i, (startOf v M).x i, (fixB seeds v M).key i⟩
def tokenAt (i : G.Party) (gid : Dig) (fresh : Seed) : Dig := g (.s (.token gid i ((fixB seeds v M).key i i) fresh))
def tokOf (i : G.Party) (gid : Dig) (a : Tok G.r) : Committed G.r := ⟨tokenAt seeds v M g i gid a.fresh, a.y, a.sd, a.cm⟩
def stageOf (i : G.Party) (gid : Dig) : Phase G.r → Stage G.r
  | .committed a => .committed (tokOf seeds v M g i gid a)
  | .revealed a e => .revealed (tokOf seeds v M g i gid a) e
  | .flagged a _ lb picks bits => .flagged ⟨lb, a.y, picks, bits⟩
  | .spent => .spent
def entryOf (s : G.Party × Dig × Phase G.r) : Signer G.r × Stage G.r :=
  (signerAt seeds v M s.1 s.2.1, stageOf seeds v M g s.1 s.2.1 s.2.2)
def toState (fr : Front G) : State G :=
  ⟨fr.asked, fr.dealt.map fun d => ⟨d.1, d.2, (startOf v M).x, (fixB seeds v M).key⟩,
    fun i => (fr.loaded i).map (signerAt seeds v M i), fr.states.map (entryOf seeds v M g), fr.bound⟩
def both {ρ : Type} (y : ρ × Front G) : ρ × State G := (y.1, toState seeds v M g y.2)
/-- The record has the head of the start, and only honest parties hold states. -/
structure Tidy (fr : Front G) : Prop where
  head : ∀ d ∈ fr.dealt, d.1.toHead = ⟨v.rho, high (startOf v M).t, low (startOf v M).t⟩
  fresh : ¬ fr.asked → fr.dealt = none
  loaded : ∀ i, (fr.loaded i).isSome → i ∉ G.C
  states : ∀ s ∈ fr.states, s.1 ∉ G.C
/-- The answer of the protocol's game to a request, on the drawn values. -/
abbrev replied (x : Req G) (fr : Front G) : G.Code (x.Rep × State G) :=
  answer (eks seeds) (dealVals v) loadDealt x (toState seeds v M g fr)
abbrev Matched (x : Req G) (fr : Front G) : Prop :=
  Tr v M g (both seeds v M g) (step mK (fixB seeds v M) x fr) (replied seeds v M g x fr)
theorem toState_put (fr : Front G) (n i gid ph) : toState seeds v M g (fr.put n i gid ph) =
    { toState seeds v M g fr with states := (toState seeds v M g fr).states.set n (entryOf seeds v M g (i, gid, ph)) } := by
  simp only [toState, Front.put, List.map_set]
variable {seeds v M g}

theorem matched_deal (whole : ∀ i, (v.x i).isSome) (ek : G.Party → G.κ.EK) {fr : Front G} (tidy : Tidy v M fr) :
    Matched seeds v M g (.deal ek) fr := by
  unfold Matched replied; rw [step, answer]
  refine .ite .rfl (fun _ => .pure' rfl) fun a => ?_
  rw [dealVals]
  by_cases f : G.κ.Fit (merged (eks seeds) ek)
  · rw [if_pos f, if_pos (show G.κ.Fit (merged (fixB seeds v M).ek ek) from f), if_pos whole]
    refine .rmap (.lmap (ψ := fun d => some ⟨d.1, d.2, (startOf v M).x, (fixB seeds v M).key⟩) ?_ fun _ => rfl)
    refine .left (b := M) (congrArg PMF.pure (if_pos rfl)) ?_
    refine .bind (.each fun i => .bind (.up (q := sample (unif Key)) (by rw [fix_sample, fix_sample])) fun c => ?_) fun _ =>
      .bind (.each fun _ => .ask _) fun _ => .pure' rfl
    refine .ite .rfl (fun _ => .bind (.ask _) fun _ => .bind (.ask _) fun _ => .pure' rfl) fun _ => ?_
    exact .rmap (.lmap (.up (by rw [fix_sample, fix_sample])) fun _ => rfl)
  · rw [if_neg f, if_neg (show ¬ G.κ.Fit (merged (fixB seeds v M).ek ek) from f)]
    exact .pure' (by simp only [both, toState, tidy.fresh a, Option.map])
theorem matched_load (i p) {fr : Front G} (tidy : Tidy v M fr) : Matched seeds v M g (.load i p) fr := by
  obtain ⟨asked, dealt, loaded, states, bound⟩ := fr
  unfold Matched replied; rw [step, answer]
  cases dealt with
  | none => exact .pure' rfl
  | some d =>
    dsimp only [toState, Option.map]
    by_cases c : i ∉ G.C ∧ loaded i = none
    · have c' : i ∉ G.C ∧ Option.map (signerAt seeds v M i) (loaded i) = none := ⟨c.1, by rw [c.2]; rfl⟩
      refine Tr.congr ?_ (congrArg _ (if_pos c').symm)
      rw [loadDealt]
      by_cases q : p = d.2 i
      · rw [if_pos (show i ∉ G.C ∧ loaded i = none ∧ p = d.2 i from ⟨c.1, c.2, q⟩), if_pos q]
        obtain ⟨h1, h2, h3⟩ := Head.mk.inj (show Head.mk d.1.rho d.1.t1 d.1.t0 = _ from tidy.head d rfl)
        refine .rmap (.lmap (ψ := fun gid => some (signerAt seeds v M i gid)) (.lmap (ψ := fun gid => (signerAt seeds v M i gid).g)
          ?_ fun _ => rfl) fun gid => ?_)
        · refine Tr.congr (Tr.lmap (χ := fun gid : Dig => (signerAt seeds v M i gid).g) (.ask (.group d.1)) fun _ => rfl) ?_
          show PMF.pure _ = PMF.pure (⟨g (.s (.group d.1)), ⟨d.1.rho, if d.1.rho = v.rho then M else _, d.1.t1⟩,
            scaleUp d.1.t1 + modq d.1.t0⟩ : Group)
          rw [if_pos h1, h1, h2, h3, scaleUp_high_add_low]; rfl
        · simp only [both, toState, Option.isSome_some, Prod.mk.injEq, State.mk.injEq, true_and, and_true, Option.map]
          funext j; by_cases e : j = i
          · subst e; simp
          · simp [update_of_ne e]
      · rw [if_neg (show ¬ (i ∉ G.C ∧ loaded i = none ∧ p = d.2 i) from fun h => q h.2.2), if_neg q]
        refine .pure' ?_
        simp only [both, toState, Option.isSome_none, Prod.mk.injEq, State.mk.injEq, true_and, and_true, Option.map]
        funext j; by_cases e : j = i
        · subst e; simp [c.2]
        · simp [update_of_ne e]
    · rw [if_neg (show ¬ (i ∉ G.C ∧ loaded i = none ∧ p = d.2 i) from fun h => c ⟨h.1, h.2.1⟩)]
      refine Tr.congr (.pure' rfl) (congrArg _ (if_neg fun h => c ⟨h.1, Option.map_eq_none_iff.1 h.2⟩).symm)

variable (seeds v M g) in
/-- The state that a Commit makes from its fresh bytes. -/
def closedTok (i : G.Party) (gid : Dig) (n : ℕ) (fresh : Seed) : Option (Tok G.r) :=
  let tk := tokenAt seeds v M g i gid fresh; let sd := g (.s (.seed tk))
  (whole fun k => gaussianSample (32 * G.r.V, 1) (G.r.V, 1) (g (.s (.nonce tk k)))).map fun y =>
    ⟨n, fresh, y, sd, g (.s (.commit gid i sd)), cellsOf M y + fun k => g (.s (.commitPad gid i sd k))⟩
theorem fix_close (i gid n) : fixed g (mK.close (fixB seeds v M) gid i n) = (unif Seed).map (closedTok seeds v M g i gid n) := by
  show fixed g (sample (unif Seed) >>= _) = _
  rw [fix_bind, fix_sample]
  refine congrArg _ (funext fun fresh => ?_)
  have e : fixed g (nonces byKey (fixB seeds v M) gid i n fresh) = PMF.pure (whole fun k => gaussianSample (32 * G.r.V, 1) (G.r.V, 1)
      (g (.s (.nonce (tokenAt seeds v M g i gid fresh) k)))) := fix_then g (fix_each_pure g fun _ => rfl) _
  rw [fix_then g e, comp, closedTok]
  generalize whole (fun k => gaussianSample (32 * G.r.V, 1) (G.r.V, 1) _) = o
  cases o with
  | none => rfl
  | some y => exact fix_then g (fix_each_pure g fun _ => rfl) _
theorem matched_commit (i) (fr : Front G) : Matched seeds v M g (.commit i) fr := by
  unfold Matched replied; rw [step, answer]
  cases hd : fr.loaded i with
  | none => simp only [toState, hd, Option.map]; exact .pure' rfl
  | some gid =>
    have e : (toState seeds v M g fr).signers i = some (signerAt seeds v M i gid) := by simp only [toState, hd, Option.map]
    simp only [e]
    refine .ite (by simp only [toState, List.length_map]) (fun _ => .draw (fix_close i gid _) fun fresh => ?_) fun _ => .pure' rfl
    refine .left (b := (closedTok seeds v M g i gid fr.states.length fresh).map fun a => (tokOf seeds v M g i gid a, a.sw)) ?_ ?_
    · refine (fix_then _ (fix_each_pure _ fun _ => rfl) _).trans ((fix_then _ (fix_each_pure _ fun _ => rfl) _).trans ?_)
      rw [closedTok, Option.map_map]; rfl
    · cases closedTok seeds v M g i gid fr.states.length fresh with
      | none => exact .pure' (by simp only [both, toState, List.map_append]; rfl)
      | some a => exact .modify' (.pure' (by simp only [both, toState, List.map_append]; rfl))
end AllLive.Proof
