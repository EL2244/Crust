import Nilas.Proof.LeakTop
import Nilas.Statement.Late
import Nilas.Proof.Eval
import Nilas.Proof.Collides
/-! # Forged vouches, for the wins at Answer -/
noncomputable section
namespace Nilas.LateSteps
open Common ShortLived Classical Function Nilas.Plan Nilas.Split Nilas.Late
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) {a : Rho × Mat} {out : Output I}
  {p : ℕ}

/-- The digest of the output's message at fixed oracles. -/
abbrev muF (a : Rho × Mat) (out : Output I) : Bytes := muAt γ (out.c.pk a) (formatted out.ctx out.M)
/-- Party `p` is named at a place of the signer set and was never corrupted. -/
def Named (out : Output I) (g : State P I) (p : ℕ) : Prop :=
  ∃ j ∈ out.c.S, ∃ k, g.keys[p]? = some k ∧ p ∉ g.corrupt ∧ out.L.key j = some k.1 ∧ True

variable [Inhabited I.Sig]
/-- The chance of a win of `p` on a vouch that no run of `p` made: the vouch at the first place of `p`'s key passes. -/
def lforged (p : ℕ) (x : (Rho × Mat) × Output I × State P I) : ℝ≥0∞ := match x.2.2.keys[p]? with
  | some k => ind (TestsOK γ x.1 x.2.1 ∧ Named x.2.1 x.2.2 p ∧
      ¬ ∃ ℓ, Plan.FinishedOn x.1 x.2.2 p (vouchOf γ x.1 x.2.1) ℓ) *
      fixed γ (onH P I (I.verify k.1 (formatted vouchContext (vouchOf γ x.1 x.2.1).bytes) (firstVouch I k.1 x.2.1))) True
  | none => 0
theorem lforged_end {out : Output I} {g : State P I} {K : List (I.PK × I.SK)} {k : I.PK × I.SK} (hk : K[p]? = some k)
    (G : g.Good) {log} (hl : ∀ m ∈ log.map Prod.fst, Asked a p g m) :
    lforged γ p (a, out, withKeys K g) ≤ fixed γ (eufEnd P I k.1 a out log) True := by
  unfold lforged
  have hk' : (withKeys K g).keys[p]? = some k := hk
  simp only [hk']
  by_cases hc : TestsOK γ a out ∧ Named out (withKeys K g) p ∧ ¬ ∃ ℓ, Plan.FinishedOn a (withKeys K g) p (vouchOf γ a out) ℓ
  swap
  · rw [ind_neg hc, zero_mul]; exact zero_le
  obtain ⟨T, W, no⟩ := hc
  have fresh := fun h => not_asked γ (formed_of_tests γ T) G no (hl _ h)
  rw [ind_pos ⟨T, W, no⟩, one_mul]
  rw [← mean_ind_true (fixed γ _), ← mean_ind_true (fixed γ (eufEnd ..))]
  simp only [eufEnd, certVouch, Nilas.G, fixed_seq, fixed_call, PMF.pure_bind, fixed_pure, mean_bind, mean_pure]
  exact mean_mono _ fun ok _ => ind_mono fun h : ok => ⟨h, fresh⟩
theorem lforged_run (a : Rho × Mat) (A : Prog (Move P I) Move.Reply (Output I)) {K K' : List (I.PK × I.SK)} {k}
    (hk : K[p]? = some k) (pub : ∀ q : ℕ, K[q]?.map (·.1) = K'[q]?.map (·.1)) (same : ∀ q ≠ p, K[q]? = K'[q]?) :
    mean (fixed γ ((A.serve (host P I a) ⟨K, [], fun _ => none, 0, []⟩).via (signing P I K)))
      (fun r => lforged γ p (a, r.1, r.2)) ≤
    mean (fixed γ ((A.serve (refusing P I p a) ⟨K', [], fun _ => none, 0, []⟩).serve (logging P I p k.2 K') []))
      fun r => fixed γ (eufEnd P I k.1 a r.1.1 r.2) True := by
  rw [via_serve, Split.fixed_serve, serve_serve_pair, fixed_map, mean_map, Split.fixed_serve]
  refine until_bad (fun t : State P I × List (Bytes × Option I.Sig) => withKeys K t.1)
    (fun t => t.1.keys = K' ∧ t.1.Good ∧ ∀ m ∈ t.2.map Prod.fst, Asked a p t.1 m) (fun g => g.Good ∧ p ∈ g.corrupt)
    (fun x t ⟨hK, G, hl⟩ => ?_) (fun x g ⟨G, hp⟩ r hr => ?_) (fun out t ⟨_, G, hl⟩ => lforged_end γ hk G hl)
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
  · unfold lforged
    split
    · exact mul_eq_zero_of_left (ind_neg fun ⟨_, ⟨_, _, _, _, h, _⟩, _⟩ => h hg.2) _
    · rfl
theorem lforged_le {n : ℕ} (hp : p < n) (𝒜 : Adversary P I) :
    mean (fixed γ (run P I n 𝒜)) (lforged γ p) ≤ fixed γ (eufGame P I n p 𝒜) True := by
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
  exact lforged_run γ a _ hk pub same

omit [Inhabited I.Sig] in
theorem fixed_lwins (g : Leak.Seen P I) : fixed γ (Late.wins P I a out g) True = mean (vouchTests γ g.1 a out) fun vs =>
    ind (TestsOK γ a out ∧ out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ p k, g.1.keys[p]? = some k ∧ p ∉ g.1.corrupt ∧ Passed out k.1 vs ∧
      Unanswered a g p (vouchOf γ a out) (muF γ a out)) := by
  rw [← mean_ind_true]
  have hd : fixed γ (digest (hashH (IK := I.PK) (b := P.b)) (out.c.pk a) (formatted out.ctx out.M)) = .pure (muF γ a out) :=
    Hop.fixed_eval γ (noDraw_digest _ _)
  simp only [Late.wins, G, fixed_seq, fixed_tests, fixed_call, hd, PMF.pure_bind, fixed_pure, mean_bind, mean_pure]
  rfl
end Nilas.LateSteps

namespace Nilas.Leak
open Common ShortLived Classical Function Nilas.Plan Nilas.Split Nilas.LateSteps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans)
theorem fixed_gameOfL (wins : Rho × Mat → Output I → Seen P I → Code I.PK P.b Prop) (n : ℕ) (𝒜 : Adversary P I) :
    fixed γ (Late.gameOf P I wins n 𝒜) True = mean (fixed γ (run P I n 𝒜)) fun x => fixed γ (wins x.1 x.2.1 x.2.2) True := by
  have e : Late.gameOf P I wins n 𝒜 = run P I n 𝒜 >>= fun x => wins x.1 x.2.1 x.2.2 := by
    simp only [Late.gameOf, run, LawfulMonad.bind_assoc, pure_bind]
  rw [e, ← mean_ind_true, fixed_seq, mean_bind]
  simp only [mean_ind_true]
variable [Inhabited I.Sig] {a : Rho × Mat} {p : ℕ}
theorem lforged_runL (a : Rho × Mat) (A : Prog (Call P I) (Reply P I) (Output I)) {K K' : List (I.PK × I.SK)} {k}
    (hk : K[p]? = some k) (pub : ∀ q : ℕ, K[q]?.map (·.1) = K'[q]?.map (·.1)) (same : ∀ q ≠ p, K[q]? = K'[q]?) :
    mean (fixed γ ((A.serve (host P I a) (⟨K, [], fun _ => none, 0, []⟩, [])).via (signing P I K)))
      (fun r => lforged γ p (a, r.1, r.2.1)) ≤
    mean (fixed γ ((A.serve (refusing P I p a) (⟨K', [], fun _ => none, 0, []⟩, [])).serve (logging P I p k.2 K') []))
      fun r => fixed γ (eufEnd P I k.1 a r.1.1 r.2) True := by
  rw [via_serve, Split.fixed_serve, serve_serve_pair, fixed_map, mean_map, Split.fixed_serve]
  refine until_bad (fun t : Seen P I × List (Bytes × Option I.Sig) => (withKeys K t.1.1, t.1.2))
    (fun t => t.1.1.keys = K' ∧ t.1.1.Good ∧ ∀ m ∈ t.2.map Prod.fst, Asked a p t.1.1 m) (fun g => g.1.Good ∧ p ∈ g.1.corrupt)
    (fun x t ⟨hK, G, hl⟩ => ?_) (fun x g ⟨G, hp⟩ r hr => ?_) (fun out t ⟨_, G, hl⟩ => lforged_end γ hk G hl)
    (fun out g hg => ?_) A ((⟨K', [], fun _ => none, 0, []⟩, []), []) ⟨rfl, good_start K', fun _ h => nomatch h⟩
  · rcases x with x | ℓ
    swap
    · have e : refusing P I p a (.inr ℓ) t.1 = host P I a (.inr ℓ) t.1 := rfl
      simp only [e, host, via_pure, serve_pure, map_pure, fixed_pure, PMF.pure_map, PMF.mem_support_pure_iff]
      exact .inl ⟨by first | trivial | rfl, fun r hr => hr ▸ ⟨hK, G, hl⟩⟩
    by_cases hx : x = .corrupt p
    · subst hx
      refine .inr fun r hr => ?_
      simp only [host, Nilas.host, hk, map_pure, via_pure, fixed_pure, PMF.mem_support_pure_iff] at hr
      exact hr ▸ ⟨G, List.mem_cons_self⟩
    · have e : refusing P I p a (.inl x) t.1 = host P I a (.inl x) t.1 := by
        cases x <;> try rfl
        rename_i q
        exact if_neg fun c : q = p => hx (c ▸ rfl)
      refine .inl ⟨?_, ?_⟩
      · rw [← fixed_map, e]
        simp only [host]
        rw [host_keys (hK ▸ pub) (hK ▸ same) x hx, via_map, via_map, via_eq_serve (signing_eq hk same) _ t.2]
        simp only [Functor.map_map, serve_map]
      · refine fixed_leaves γ (Leaves.map _ ?_)
        rw [e]
        simp only [host, serve_map]
        refine Leaves.map _ (((leaves_served (onward_host x t.1.1) _ t.2).and (host_log x t.1.1 t.2)).mono fun r ⟨h1, h2⟩ => ?_)
        exact ⟨(h1 G).1.keys.trans hK, (h1 G).2, fun m hm => (h2 m hm).elim (fun h => (hl m h).later (h1 G).1) id⟩
  · have := fixed_leaves γ (Nilas.leaves_via (onward (a := a) x g) (signing P I K)) r hr G
    exact ⟨this.2, this.1.corrupt p hp⟩
  · unfold lforged
    split
    · exact mul_eq_zero_of_left (ind_neg fun ⟨_, ⟨_, _, _, _, h, _⟩, _⟩ => h hg.2) _
    · rfl
theorem lforged_leL {n : ℕ} (hp : p < n) (𝒜 : Adversary P I) :
    mean (fixed γ (run P I n 𝒜)) (fun x => lforged γ p (bare x)) ≤ fixed γ (eufGame P I n p 𝒜) True := by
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
  exact lforged_runL γ a _ hk pub same
end Nilas.Leak
