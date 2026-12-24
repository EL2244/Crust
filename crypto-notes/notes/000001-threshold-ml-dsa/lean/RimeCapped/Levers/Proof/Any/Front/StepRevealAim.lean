import RimeCapped.Levers.Proof.Any.Front.Rules
import RimeCapped.Proof.Basics
/-! # Any T of N: the challenges that Reveal fixes, and its two laws -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (nearest Tag Masked)
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
open Levers.Mid (redraw_reveal)
open Levers.Front (found)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {b h N Q : ℕ} {t : St G} {ω : Hidden G.ρ} {T T' : Table D} {g : Dig} {u : Rec G}
  {S : Signers G} {n : Fin G.ρ.T} {msg mu : Bytes} {live : Fin G.ρ.K → Option G.ρ.Fine} {others : Option (Fin G.ρ.T → Seed × HighPads G.ρ)}
  {j : Fin G.ρ.K}
namespace Reveal

theorem found_some {β : Type} [Zero β] {P : Fin G.ρ.T → Seed → β → Prop} {sd : Seed} {o} (e : found n sd P = some o) :
    o n = (sd, 0) ∧ ∀ m, m ≠ n → P m (o m).1 (o m).2 := by
  unfold found at e
  split at e
  · rename_i c
    cases e
    exact ⟨dif_pos rfl, fun l hl => by simp only [dif_neg hl]; exact (c l hl).choose_spec⟩
  · cases e
theorem found_none {β : Type} [Zero β] {P : Fin G.ρ.T → Seed → β → Prop} {sd : Seed} (e : found n sd P = none) :
    ∃ m, m ≠ n ∧ ∀ x p, ¬ P m x p := by
  by_contra c
  push Not at c
  rw [found, dif_pos fun l hl => let ⟨x, p, q⟩ := c l hl; ⟨(x, p), q⟩] at e
  cases e

/-! ## The candidates of one attempt -/
/-- The vector a that Reveal fixes, from the image x of the offset. -/
def bits (a : Rho × Mat) (u : Rec G) (n : Fin G.ρ.T) (o : Fin G.ρ.T → Seed × HighPads G.ρ) (S' : G.ρ.Fine) (x : Vec 6 Fq) (I : G.ρ.Places) (j : Fin G.ρ.K) :
    Vec 6 ℤ := position x I (u.sums j - (u.sent j - idx a.2 (u.y j)) - ∑ m ∈ univ.erase n, pad (u.lows m j) ((o m).2 j).1)
    (S' - u.fine j - ∑ m, ((o m).2 j).2)
theorem aim_some {o S' v J e} (ho : others = some o) (hl : live j = some S') (hk : u.kept j = some v) (hJ : t.joined u.vw = some J) (he : u.es j = some e) :
    (aim (D := D) a t u n mu live others j).run = listed D mu v.I (bits a u n o S' (J.os e (beta (J.x j))) v.I j) >>= fun hs =>
      pure (some (chosen u.pk mu v.I (bits a u n o S' (J.os e (beta (J.x j))) v.I j) hs)) := by
  subst ho
  simp only [aim, hl, hk, hJ, he, need]
  exact bind_assoc (listed D mu v.I (bits a u n o S' (J.os e (beta (J.x j))) v.I j)) _ _
theorem aim_none (h : others = none ∨ live j = none ∨ u.kept j = none ∨ t.joined u.vw = none ∨ u.es j = none) :
    (aim (D := D) a t u n mu live others j).run = pure none := by
  rcases others with _ | o
  · rfl
  rcases hl : live j with _ | S'
  · simp only [aim, hl]; rfl
  rcases hk : u.kept j with _ | v
  · simp only [aim, hl, hk]; rfl
  rcases hJ : t.joined u.vw with _ | J
  · simp only [aim, hl, hk, hJ]; rfl
  rcases he : u.es j with _ | e
  · simp only [aim, hl, hk, hJ, he]; rfl
  simp [hl, hk, hJ, he] at h
theorem aim_cases (others : Option (Fin G.ρ.T → Seed × HighPads G.ρ)) (j : Fin G.ρ.K) :
    (others = none ∨ live j = none ∨ u.kept j = none ∨ t.joined u.vw = none ∨ u.es j = none) ∨
    ∃ o S' v J e, others = some o ∧ live j = some S' ∧ u.kept j = some v ∧ t.joined u.vw = some J ∧ u.es j = some e := by
  rcases others with _ | o <;> rcases live j with _ | S' <;> rcases u.kept j with _ | v <;> rcases t.joined u.vw with _ | J <;>
    rcases u.es j with _ | e <;> simp
/-- The calls for the candidates of all attempts. -/
def aims (D : Draws G) (a : Rho × Mat) (t : St G) (u : Rec G) (n : Fin G.ρ.T) (mu : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine)
    (others : Option (Fin G.ρ.T → Seed × HighPads G.ρ)) : Code D (Fin G.ρ.K → Option (Fin G.ρ.k → Option (Bytes × Bytes × Challenge))) :=
  each G.ρ.K fun j => (aim (D := D) a t u n mu live others j).run
theorem aims_calls {o : Spot G → Bool} {c : ℕ} (h : ∀ y, (Code.hash D y).Calls o c) :
    (aims D a t u n mu live others).Calls o (G.ρ.K * (G.ρ.G * (2 * c))) := by
  refine Prog.Calls.each fun j => ?_
  rcases aim_cases (t := t) (u := u) (live := live) others j with c | ⟨o, S', v, J, e, h1, h2, h3, h4, h5⟩
  · rw [aim_none c]; trivial
  · rw [aim_some h1 h2 h3 h4 h5]; exact (calls_listed h _ _ _).bind_le (fun _ => .pure _ 0) le_rfl
/-- What the calls leave for the attempt j. -/
def Fixed (a : Rho × Mat) (t : St G) (u : Rec G) (n : Fin G.ρ.T) (mu : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine)
    (others : Option (Fin G.ρ.T → Seed × HighPads G.ρ)) (j : Fin G.ρ.K) (x : Option (Fin G.ρ.k → Option (Bytes × Bytes × Challenge))) (U : Table D) : Prop :=
  ∀ o S' v J e, others = some o → live j = some S' → u.kept j = some v → t.joined u.vw = some J → u.es j = some e →
    let w := bits a u n o S' (J.os e (beta (J.x j))) v.I j
    ∃ hs : Fin G.ρ.G → Bytes × Challenge, (∀ m, Challenged U (mu ++ w1Encode (candidate v.I w m)) (hs m).1 (hs m).2) ∧ x = some (chosen u.pk mu v.I w hs)
theorem mem_aims : ∀ r ∈ (run (aims D a t u n mu live others) T).support, ∀ j, Fixed a t u n mu live others j (r.1 j) r.2 := by
  refine mem_run_each (P := Fixed a t u n mu live others) (fun j v U U' hg h o s k J e h1 h2 h3 h4 h5 => ?_) fun j U _ r hr o s k J e h1 h2 h3 h4 h5 => ?_
  · obtain ⟨hs, hc, e⟩ := h o s k J e h1 h2 h3 h4 h5
    exact ⟨hs, fun m => (hc m).grows hg, e⟩
  · rw [aim_some h1 h2 h3 h4 h5] at hr
    obtain ⟨y, hy, hr⟩ := mem_run_bind.1 hr
    rw [mem_run_pure.1 hr]
    exact ⟨_, mem_listed hy, rfl⟩
/-- The vector a of Sign is the one that Reveal fixed. -/
theorem bits_eq {o S' v x} {f : Fin G.ρ.K → G.ρ.Fine} (hl : u.lows n = lowPads a.2 u.sent u.y) (ho : (o n).2 = 0) (hk : u.kept j = some v) :
    let pads := update (fun l => (o l).2) n (highPads a.2 u.sent u.y (u.fines f))
    position x v.I (u.sums j - ∑ l, pad (u.lows l j) (pads l j).1) (S' - ∑ l, (pads l j).2) = bits a u n o S' x v.I j := by
  intro pads
  have e (l) (h : l ∈ univ.erase n) : pads l = (o l).2 := update_of_ne (mem_erase.1 h).1 _ _
  have e' : pads n = highPads a.2 u.sent u.y (u.fines f) := update_self ..
  unfold bits
  congr 1
  · rw [← add_sum_erase _ _ (mem_univ n), sum_congr rfl fun l h => by rw [e l h], e', hl, sub_sub]
    simp only [lowPads, highPads, ← Levers.Mid.low_sub, Levers.Mid.pad_low_top]
  · rw [← add_sum_erase _ _ (mem_univ n), ← add_sum_erase _ (fun l => ((o l).2 j).2) (mem_univ n), sum_congr rfl fun l h => by rw [e l h], e', ho,
      sub_sub]
    simp [highPads, Rec.fines, hk]
theorem offer_fst {os : G.ρ.Offsets} {x keys e v} (h : offer os x keys e = some v) : v.1 = os e (beta x) := by
  obtain ⟨I, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
theorem rank_inj (vw : Dig) (sds : Fin G.ρ.T → Seed) : Injective fun j : Fin G.ρ.K => cell (G := G) (.rank vw sds j) := fun _ _ e => by simpa using e
/-- The seed that a cell of the rank holds at the place n. -/
def seedAt (n : Fin G.ρ.T) : Spot G → Option Seed | .inr (.inl (.rank _ sds _)) => some (sds n) | _ => none
def isRank : Spot G → Bool | .inr (.inl (.rank ..)) => true | _ => false

/-! ## The two laws -/
theorem run_real {k} {s : State G} {i : Party G} {U : Refined G} (hk : s.key = some k) : (Direct.onReveal D a h msg live s i (.refined U)).run =
    if ∀ j, (live j).isSome → (U.kept j).isSome then digest (Code.hash D) (.of a k) msg >>= fun mu => Code.ask D (.view3 U.vw mu live) >>= fun vw =>
      (each G.N fun l => if l ∈ U.S.honest.erase i then Code.seal D (.tag vw i l) else pure 0) >>= fun τ => pure (some ((U.sd', τ),
        { s.put h i (.revealed ⟨{ U with vw := vw }, mu, live⟩) (s.books i) with approved := msg :: s.approved }))
    else pure none := by
  simp only [Direct.onReveal, Direct.reveal, hk, need_bind, Option.elim_some, bind_assoc, test_bind, lift_bind, pure_bind]
  rfl
/-- The step of the middle game, with the seed and the spare pads drawn by ξ. -/
def stepWith (a : Rho × Mat) (t : St G) (T : Table D) (h : ℕ) (u : Rec G) (g : Dig) (S : Signers G) (n : Fin G.ρ.T) (k : Vec 6 Fq) (msg : Bytes)
    (live : Fin G.ρ.K → Option G.ρ.Fine) (ξ : PMF Seed) (ξ' : PMF (Fin G.ρ.K → G.ρ.Fine)) : PMF (Done D (Seed × (Party G → Tag))) :=
  (run (digest (Code.hash D) (.of a k) msg) T).bind fun m => (run (Code.ask D (.view3 u.last m.1 live)) m.2).bind fun w => ξ.bind fun sd =>
    (run (aims D a t u n m.1 live (completes t w.2 u g S n w.1 sd)) w.2).bind fun r => (each G.ρ.K fun _ => residue G.ρ.k).bind fun ns => ξ'.bind fun spare =>
      (each G.N fun _ => unif Tag).bind fun τ =>
        pure (revealed a t r.2 h u g S msg m.1 live w.1 sd (completes t w.2 u g S n w.1 sd) (fun j => (r.1 j).bind (· (ns j))) ns spare τ)
theorem mid_eq {k} (hS : u.S = some S) (hn : S.at n = u.i) (hk : t.key = some k) : reveal a t T' h u g msg live =
    if ∀ j, (live j).isSome → (u.kept j).isSome then stepWith a t T' h u g S n k msg live (unif _) (unif _) else pure (none, T') := by
  simp only [reveal, hS, place_eq_some.2 hn, hk, Option.elim_some, stepWith, ← unif_pi]
  rfl
/-- The seed and the spare pads of the party are uniform, and what stays hidden is untouched. -/
theorem late {k} (hs : t.Shape) (hu : t.sessions[h]? = some u) (Φ : Done D (Seed × (Party G → Tag)) → Hidden G.ρ → ℝ≥0∞) (hΦ : Stable Φ) :
    mean (hidden D.toDraws a.2 t.count) (fun ω =>
      mean (stepWith a t T' h u g S n k msg live (pure (ω u.run).sd') (pure (ω u.run).fine)) (Φ · ω)) =
    mean (stepWith a t T' h u g S n k msg live (unif _) (unif _)) fun r => mean (hidden D.toDraws a.2 t.count) (Φ r) := by
  simp only [stepWith, mean_bind, mean_pure']
  rw [mean_comm]
  refine congrArg _ (funext fun m => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun w => ?_)
  rw [redraw_reveal (hs.lt u (St.mem_all (List.mem_of_getElem? hu)))]
  refine congrArg _ (funext fun sd => ?_)
  simp only [update_self]
  simp only [mean_comm (each G.ρ.K fun _ => residue G.ρ.k) (unif (Fin G.ρ.K → G.ρ.Fine))]
  rw [mean_comm (run _ _)]
  refine congrArg _ (funext fun f => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun r => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun ns => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun τ => congrArg _ (funext fun ω => hΦ _ _ _ _ ?_))
  exact agree_put (u' := u.revealed m.1 live w.1 sd f) hs hu rfl rfl (by simp [Rec.Same, Rec.nonces, Rec.pads, Rec.revealed])
end Reveal
end RimeCapped.Levers.Any.Middle
