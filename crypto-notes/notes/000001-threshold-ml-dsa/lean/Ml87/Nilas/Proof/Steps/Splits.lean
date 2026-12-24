import Ml87.Nilas.Proof.Splits
import Ml87.Nilas.Proof.Steps.SplitEnds
-- A copy of `Nilas.Proof.Steps.Splits` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The split for the stronger win: a forged vouch, two signatures at one point, or an honest win -/
noncomputable section
namespace Nilas.Split
open Common ShortLived Classical Function Plan
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) {a : Rho × Mat} {p : ℕ}

variable [Inhabited I.Sig]
/-- The chance of a win of `p` on a vouch that no run of `p` made: the vouch at the first place of `p`'s key passes. -/
def jforged (p : ℕ) (x : (Rho × Mat) × Output I × State P I) : ℝ≥0∞ := match x.2.2.keys[p]? with
  | some k => ind (TestsOK γ x.1 x.2.1 ∧ Winner x.2.1 x.2.2 (vouchOf γ x.1 x.2.1) p ∧
      ¬ ∃ ℓ, FinishedOn x.1 x.2.2 p (vouchOf γ x.1 x.2.1) ℓ) *
      fixed γ (onH P I (I.verify k.1 (formatted vouchContext (vouchOf γ x.1 x.2.1).bytes) (firstVouch I k.1 x.2.1))) True
  | none => 0
theorem jforged_end {out : Output I} {g : State P I} {K : List (I.PK × I.SK)} {k : I.PK × I.SK} (hk : K[p]? = some k)
    (G : g.Good) {log} (hl : ∀ m ∈ log.map Prod.fst, Asked a p g m) :
    jforged γ p (a, out, withKeys K g) ≤ fixed γ (eufEnd P I k.1 a out log) True := by
  unfold jforged
  have hk' : (withKeys K g).keys[p]? = some k := hk
  simp only [hk']
  by_cases hc : TestsOK γ a out ∧ Winner out (withKeys K g) (vouchOf γ a out) p ∧
    ¬ ∃ ℓ, FinishedOn a (withKeys K g) p (vouchOf γ a out) ℓ
  swap
  · rw [ind_neg hc, zero_mul]; exact zero_le
  obtain ⟨T, W, no⟩ := hc
  have fresh := fun h => not_asked γ (formed_of_tests γ T) G no (hl _ h)
  rw [ind_pos ⟨T, W, no⟩, one_mul]
  rw [← mean_ind_true (fixed γ _), ← mean_ind_true (fixed γ (eufEnd ..))]
  simp only [eufEnd, certVouch, Nilas.G, fixed_seq, fixed_call, PMF.pure_bind, fixed_pure, mean_bind, mean_pure]
  exact mean_mono _ fun ok _ => ind_mono fun h : ok => ⟨h, fresh⟩

/-- From the same public keys, a forged vouch in Nilas's game is a forgery in the forger's game. -/
theorem jforged_run (a : Rho × Mat) (A : Prog (Move P I) Move.Reply (Output I)) {K K' : List (I.PK × I.SK)} {k}
    (hk : K[p]? = some k) (pub : ∀ q : ℕ, K[q]?.map (·.1) = K'[q]?.map (·.1)) (same : ∀ q ≠ p, K[q]? = K'[q]?) :
    mean (fixed γ ((A.serve (host P I a) ⟨K, [], fun _ => none, 0, []⟩).via (signing P I K)))
      (fun r => jforged γ p (a, r.1, r.2)) ≤
    mean (fixed γ ((A.serve (refusing P I p a) ⟨K', [], fun _ => none, 0, []⟩).serve (logging P I p k.2 K') []))
      fun r => fixed γ (eufEnd P I k.1 a r.1.1 r.2) True := by
  rw [via_serve, fixed_serve, serve_serve_pair, fixed_map, mean_map, fixed_serve]
  refine until_bad (fun t : State P I × List (Bytes × Option I.Sig) => withKeys K t.1)
    (fun t => t.1.keys = K' ∧ t.1.Good ∧ ∀ m ∈ t.2.map Prod.fst, Asked a p t.1 m) (fun g => g.Good ∧ p ∈ g.corrupt)
    (fun x t ⟨hK, G, hl⟩ => ?_) (fun x g ⟨G, hp⟩ r hr => ?_) (fun out t ⟨_, G, hl⟩ => jforged_end γ hk G hl)
    (fun out g hg => ?_) A (⟨K', [], fun _ => none, 0, []⟩, []) ⟨rfl, good_start K', fun _ h => nomatch h⟩
  · by_cases hx : x = .corrupt p
    · subst hx
      refine .inr fun r hr => ?_
      simp only [host, hk, via_pure, fixed_pure, PMF.mem_support_pure_iff] at hr
      exact hr ▸ ⟨G, List.mem_cons_self⟩
    · have e : refusing P I p a x t.1 = host P I a x t.1 := by
        cases x <;> try rfl
        rename_i q
        exact if_neg fun c : q = p => hx (c ▸ rfl)
      refine .inl ⟨?_, ?_⟩
      · rw [← fixed_map, e, host_keys (hK ▸ pub) (hK ▸ same) x hx, via_map, via_eq_serve (signing_eq hk same) _ t.2]
        simp only [Functor.map_map]
      · refine fixed_leaves γ (Leaves.map _ ?_)
        rw [e]
        refine ((leaves_served (onward_host x t.1) _ t.2).and (host_log x t.1 t.2)).mono fun r ⟨h1, h2⟩ => ?_
        exact ⟨(h1 G).1.keys.trans hK, (h1 G).2, fun m hm => (h2 m hm).elim (fun h => (hl m h).later (h1 G).1) id⟩
  · have := fixed_leaves γ (leaves_via (onward_host (a := a) x g) (signing P I K)) r hr G
    exact ⟨this.2, this.1.corrupt p hp⟩
  · unfold jforged
    split
    · exact mul_eq_zero_of_left (ind_neg fun ⟨_, ⟨_, _, _, _, h, _⟩, _⟩ => h hg.2) _
    · rfl
/-- With the key of `p` drawn first, the two games start from the same public keys. -/
theorem jforged_le {n : ℕ} (hp : p < n) (𝒜 : Adversary P I) :
    mean (fixed γ (run P I n 𝒜)) (jforged γ p) ≤ fixed γ (eufGame P I n p 𝒜) True := by
  rw [← mean_ind_true]
  simp only [run, eufGame, fixed_seq, fixed_sample, fixed_each, fixed_pure, mean_bind, mean_pure, mean_ind_true]
  rw [mean_comm (fixed γ _)]
  refine mean_mono _ fun a _ => ?_
  rw [mean_each_update _ ⟨p, hp⟩]
  refine mean_mono _ fun k _ => mean_mono _ fun made _ => ?_
  have same (q : ℕ) (h : q ≠ p) : (List.ofFn (update made ⟨p, hp⟩ k))[q]? = (forgerKeys I p k.1 made)[q]? := by
    simp only [forgerKeys, List.getElem?_ofFn]
    split_ifs with c
    · rw [update_of_ne fun e => h (congrArg Fin.val e)]
    · rfl
  have hk : (List.ofFn (update made ⟨p, hp⟩ k))[p]? = some k := by simp [hp]
  have pub (q : ℕ) : (List.ofFn (update made ⟨p, hp⟩ k))[q]?.map (·.1) = (forgerKeys I p k.1 made)[q]?.map (·.1) := by
    by_cases h : q = p
    · rw [h, hk]; simp [forgerKeys, hp]
    · rw [same q h]
  have keys : (List.ofFn (update made ⟨p, hp⟩ k)).map (·.1) = (forgerKeys I p k.1 made).map (·.1) :=
    List.ext_getElem? fun q => by rw [List.getElem?_map, List.getElem?_map, pub]
  rw [keys]
  exact jforged_run γ a _ hk pub same

/-- The split at fixed oracles. -/
theorem jsplit_fixed {n w : ℕ} {𝒜 : Adversary P I} (hw : ∀ i, Leaves (fun o => o.sigs.length ≤ w) (𝒜 i)) :
    fixed γ (Nilas.game P I n 𝒜) True ≤ ∑ p ∈ Finset.range n, fixed γ (eufGame P I n p 𝒜) True +
      fixed γ (if 1 < w then run P I n 𝒜 >>= msisEnd P I else pure False) True +
      fixed γ (run P I n 𝒜 >>= Steps.passesIf P I (honest P I)) True := by
  have eg : Nilas.game P I n 𝒜 = run P I n 𝒜 >>= fun x => Nilas.wins P I x.1 x.2.1 x.2.2 := by
    simp only [Nilas.game, run, LawfulMonad.bind_assoc, pure_bind]
  have seq (f : _ → Code I.PK P.b Prop) : fixed γ (run P I n 𝒜 >>= f) True =
      mean (fixed γ (run P I n 𝒜)) fun x => fixed γ (f x) True := by
    rw [← mean_ind_true, fixed_seq, mean_bind]; simp only [mean_ind_true]
  have hm : mean (fixed γ (run P I n 𝒜)) (fun x => if 1 < w then fixed γ (msisEnd P I x) True else 0) ≤
      fixed γ (if 1 < w then run P I n 𝒜 >>= msisEnd P I else pure False) True := by
    split_ifs
    · exact (seq _).ge
    · simp
  rw [eg, seq, seq]
  refine le_trans ?_ (add_le_add (add_le_add (Finset.sum_le_sum fun p hp => jforged_le γ (Finset.mem_range.1 hp) 𝒜) hm) le_rfl)
  rw [← mean_sum, ← mean_add, ← mean_add]
  refine mean_mono _ fun x hx => ?_
  obtain ⟨hn, hs⟩ := fixed_leaves γ (leaves_run (n := n) hw) _ hx
  obtain ⟨a, out, g⟩ := x
  dsimp only at hn hs ⊢
  rw [fixed_jwins, fixed_passes_honest]
  by_cases T : TestsOK γ a out ∧ out.sigs.Nodup
  swap
  · exact (mean_le _ fun vs _ => (ind_neg fun h => T ⟨h.1, h.2.1⟩).le).trans zero_le
  obtain ⟨T, nd⟩ := T
  have one : mean (vouchTests γ g a out) _ ≤ 1 := mean_ind_le_one _ fun vs => TestsOK γ a out ∧ out.sigs.Nodup ∧
    ∃ p k, g.keys[p]? = some k ∧ p ∉ g.corrupt ∧ Passed out k.1 vs ∧
      g.approvals p (vouchOf γ a out) (formatted out.ctx out.M) < out.sigs.length
  by_cases run : ∃ ℓ, WinningRun a out g (vouchOf γ a out) ℓ
  · refine one.trans ?_
    by_cases np : (pointsOf γ a out).Nodup
    · rw [ind_pos ⟨T, nd, np, run⟩]; exact le_add_self
    · have : 1 < w := by
        by_contra c
        refine np ?_
        have l : (pointsOf γ a out).length ≤ 1 := by rw [pointsOf, List.length_map]; omega
        match pointsOf γ a out, l with
        | [], _ => exact List.nodup_nil
        | [_], _ => exact List.nodup_singleton _
      obtain ⟨ℓ, p, -, r, -, -, hv⟩ := run
      rw [if_pos this, twice_solves γ g (formed_of_tests γ T) nd np (Run.vouch_pk hv).2]
      exact le_add_self.trans le_self_add
  · refine le_trans ?_ (le_self_add.trans le_self_add)
    refine le_trans (b := mean (vouchTests γ g a out) fun vs => ind (∃ p ∈ Finset.range n, ∃ k, g.keys[p]? = some k ∧
      Winner out g (vouchOf γ a out) p ∧ Passed out k.1 vs)) (mean_ind_mono _ fun vs hv h => ?_)
      ((mean_ind_exists_le _ _ _).trans (Finset.sum_le_sum fun p _ => ?_))
    · obtain ⟨_, _, p, k, hk, hc, hp, ha⟩ := h
      obtain ⟨j, hj, hL⟩ := Passed.place γ hv hp
      exact ⟨p, Finset.mem_range.2 (hn ▸ (List.getElem?_eq_some_iff.1 hk).1), k, hk, ⟨j, hj, k, hk, hc, hL, ha⟩, hp⟩
    · unfold jforged
      dsimp only
      cases hk : g.keys[p]? with
      | none => exact (mean_le _ fun vs _ => (ind_neg fun ⟨_, h, _⟩ => nomatch h).le)
      | some k =>
        dsimp only
        by_cases W : Winner out g (vouchOf γ a out) p
        swap
        · exact (mean_le _ fun vs _ => (ind_neg fun ⟨_, _, h, _⟩ => W h).le).trans zero_le
        rw [ind_pos ⟨T, W, fun ⟨ℓ, h⟩ => run ⟨ℓ, p, W, h⟩⟩, one_mul]
        obtain ⟨j, hj, k', hk', -, hL, -⟩ := W
        obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
        obtain ⟨x, hx⟩ := first_place γ T hj hL
        refine (mean_ind_mono _ fun vs _ ⟨_, e, _, h⟩ => Option.some.inj e ▸ h).trans (mean_passed γ T hk hx).le |>.trans_eq ?_
        simp only [firstVouch, hx, Option.elim]
end Nilas.Split

namespace Nilas.Steps
open Common Plan Split
theorem splits : Splits := by
  intro P I _ n qS U w qI 𝒜 giv
  let q : Option (Option ℕ) → Code I.PK P.b Prop := fun
    | none => run P I n 𝒜 >>= passesIf P I (honest P I)
    | some none => if 1 < w then run P I n 𝒜 >>= msisEnd P I else pure False
    | some (some p) => eufGame P I n p 𝒜
  have := le_sum_of_fixed Point.law (Finset.insertNone (Finset.insertNone (Finset.range n))) (game P I n 𝒜) q fun γ => by
    simp only [Finset.sum_insertNone, q]
    refine (jsplit_fixed γ fun i => (giv.2 i).2.2).trans_eq ?_
    ac_rfl
  simp only [Finset.sum_insertNone, q] at this
  have top (p : Code I.PK P.b Prop) : lazy Point.law p (fun _ => none) True ≠ ⊤ := PMF.apply_ne_top _ _
  have sum := ENNReal.sum_ne_top.2 fun p (_ : p ∈ Finset.range n) => top (eufGame P I n p 𝒜)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top _, ENNReal.add_ne_top.2 ⟨top _, sum⟩⟩) this
  rw [ENNReal.toReal_add (top _) (ENNReal.add_ne_top.2 ⟨top _, sum⟩), ENNReal.toReal_add (top _) sum,
    ENNReal.toReal_sum fun p _ => top _] at this
  have hm : (lazy Point.law (if 1 < w then run P I n 𝒜 >>= msisEnd P I else pure False) (fun _ => none) True).toReal =
      if 1 < w then World.rom.msis87 (toMsis P I n 𝒜) else 0 := by
    split_ifs
    · exact (msis_eq P I n 𝒜).symm
    · show (PMF.pure False True).toReal = 0
      simp
  simp only [outside, euf_eq, chance, World.prob, real, via_self, ← hm]
  linarith
end Nilas.Steps
