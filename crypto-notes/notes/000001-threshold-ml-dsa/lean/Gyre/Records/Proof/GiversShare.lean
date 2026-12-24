import Gyre.Records.Proof.GiversTop
/-! # Agreement alone, and the share that a newcomer stores -/
noncomputable section
namespace Gyre.Records.Givers
open Common Classical Finset Function
open Gyre.Circuit (nth)
open Gyre.Engine (Setup Party Suite Poly Members)
open Gyre.Reshare (slice pick)
open Gyre.Keyed (Key Nil Long)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {α : Type}
  {g : (x : In p π) → x.Out} {z : Seeds p.N π} {s s' : State p π} {b b' : Book p.N π} {gf gf' : ℕ → Party p → Vec 5 Fq} {𝒜 : Adversary p π}

/-- Under the name of an honest party, a newcomer reads the noted share of a process that has sent. -/
theorem arrive_read (G : Good (whole g z) enc s b) (W : Wrapped g z enc gf b) {j old R r M V links gifts got}
    (run : (whole g z).Runs (arrive enc s.seeds j (.reshare old R r, M) V links gifts) b (some got) b') {i} (hi : i ∉ p.C) {v} (hv : got i = some v) :
    ∃ n, Gave s n i old R r M V ∧ ∀ k : Fin (5 * 256), v.getD k 0 = gf n j k := by
  obtain ⟨_, _, _, -, ⟨⟩, -, hj, hm, -⟩ := arrive_runs G run
  obtain ⟨a, u, sl, r2, back⟩ := arrive_gather run
  obtain ⟨-, c, σ, hg, -, sg⟩ := gather_runs r2 i (by rw [hv]; rfl)
  have sg := back _ _ (sg hi)
  obtain ⟨n, _, _, _, e, ⟨⟩, gave, all⟩ := gave_of (G.signed i (.gift _ V c) sg)
  obtain ⟨w, hw, sec⟩ := all j hm hj
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 sec
  refine ⟨n, gave, fun k => ?_⟩
  rw [gather_value r2 hv hg hw ((G.secret_seed sl _).symm.trans hK), W _ _ _ _ sg j hj w hw K hK]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.2, dif_pos, Option.getD_some]
  rw [show M i = some n from e]
  exact add_sub_cancel_right _ _
/-- Each moved share is the value at 0 of polynomials through the noted shares of more than `f` honest givers. -/
def Backs (s : State p π) (gf : ℕ → Party p → Vec 5 Fq) : Prop := ∀ j old R r M V v, (j, .moved old R r M V, v) ∈ s.disk →
  old.record.com.Ok ∧ ∃ S ⊆ old.record.com.members \ p.C, old.record.com.f < #S ∧ ∃ P : Fin (5 * 256) → Poly p,
    (∀ k, old.record.com.cut (P k) = P k ∧ P k 0 = v k) ∧ ∀ i ∈ S, ∃ n, Gave s n i old R r M V ∧ ∀ k, old.record.com.at (P k) i = gf n j k
/-- Each call keeps the invariant and the notes of those that have sent. -/
theorem sound_later (inj : Injective enc) (S : Sound g z enc Γ H E s b gf) {x o} (run : (whole g z).Runs (answer enc Γ H E x s) b o b') :
    ∃ gf', Sound g z enc Γ H E o.2 b' gf' ∧ s.Later o.2 ∧ ∀ n i old R r M V, Gave s n i old R r M V → gf' n = gf n := by
  rcases x with x | mv
  · obtain ⟨v, run', rfl⟩ := run.map
    clear run; have run := run'
    exact ⟨gf, ⟨S.good.quiet (.ask _) run, S.lined, S.noted, fun i sid V a m => S.wrapped i sid V a ((Quiet.ask _).old run m)⟩, .refl _,
      fun _ _ _ _ _ _ _ _ => rfl⟩
  rcases deal_or mv with hd | ⟨n, M, e, a, c, rfl⟩
  swap
  · obtain ⟨S', l⟩ := sound_deal inj S run
    exact ⟨gf, S', l, fun _ _ _ _ _ _ _ _ => rfl⟩
  have hk : mv.kind ≠ 3 := fun h => by obtain ⟨_, _, _, _, _, rfl⟩ := Move.of_three h; exact hd rfl
  obtain ⟨G, l⟩ := drive_good inj S.good hk run
  exact ⟨noted Γ H E s gf mv, ⟨G, lined_runs S.good S.lined run, run.leaves (drive_noted (S.noted.note mv) hd (noted_noted ..)
    fun n x h => (S.good.procs n x h).holds) l.disk, wrapped_runs inj S.good (S.wrapped.note S.good S.noted mv) hd (noted_noted ..) run⟩,
    l, fun _ _ _ _ _ _ _ => noted_gave S.noted mv⟩
/-- A new share on a disk is backed by the notes before the call. -/
theorem backs_new (S : Sound g z enc Γ H E s b gf) (B : Backs s gf) {x o} (run : (whole g z).Runs (answer enc Γ H E x s) b o b') :
    Backs { s with disk := o.2.disk } gf := by
  rcases x with x | mv
  · obtain ⟨v, -, rfl⟩ := run.map; exact B
  rcases receive_or mv with hm | ⟨j, sid, V, links, gifts, rfl⟩
  · intro j old R r M V v hx
    rcases run.leaves (drive_born mv hm s) _ hx with h | h
    · exact B _ _ _ _ _ _ _ h
    · simp at h
  rw [answer, drive_receive] at run
  obtain ⟨got, run', rfl⟩ := run.map
  clear run; have run := run'
  rcases settle_cases s j sid V got with e | ⟨got, old, R, r, v, rfl, hs, hp, e⟩ <;> rw [e]
  · exact B
  intro _ _ _ _ _ _ _ hx
  rcases List.mem_append.1 hx with h | h
  · exact B _ _ _ _ _ _ _ h
  cases List.mem_singleton.1 h
  obtain ⟨job, M⟩ := sid
  cases hs
  obtain ⟨_, _, _, -, ⟨⟩, -, -, -, ok, fit, -, all⟩ := arrive_runs S.good run
  obtain ⟨D, hD, many, -, ex, rfl⟩ := Reshare.pick_some hp
  have P := epsilon_spec ex
  have mem : D ⊆ old.record.com.members := fun i hi => (all i (mem_filter.1 (hD hi)).2).1
  refine ⟨ok, D \ p.C, sdiff_subset_sdiff mem Subset.rfl, ?_, _, fun k => ⟨(P k).1, rfl⟩, fun i hi => ?_⟩
  · have := card_sdiff_add_card_inter D p.C
    have := (card_le_card fun i hi => mem_inter.2 ⟨(mem_inter.1 hi).2, mem (mem_inter.1 hi).1⟩ : #(D ∩ p.C) ≤ _).trans fit
    omega
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (mem_filter.1 (hD (mem_sdiff.1 hi).1)).2
    obtain ⟨n, gave, val⟩ := arrive_read S.good S.wrapped run (mem_sdiff.1 hi).2 hw
    exact ⟨n, gave, fun k => by rw [(P k).2 i (mem_sdiff.1 hi).1, ← val k]; simp only [hw, Option.getD_some]⟩
theorem Backs.later (l : s.Later s') (k : ∀ n i old R r M V, Gave s n i old R r M V → gf' n = gf n) (h : Backs { s with disk := s'.disk } gf) :
    Backs s' gf' := fun j old R r M V v hx =>
  let ⟨ok, S, a, c, P, d, e⟩ := h j old R r M V v hx
  ⟨ok, S, a, c, P, d, fun i hi => let ⟨n, gave, val⟩ := e i hi; ⟨n, Gave.later (s := s) l gave, k _ _ _ _ _ _ _ gave ▸ val⟩⟩
/-- With the invariants, a share is unbacked only if honest givers disagree. -/
theorem Backs.disagree (S : Sound g z enc Γ H E s b gf) (B : Backs s gf) (h : s.Unbacked Γ H E) : s.Disagree Γ H E := by
  obtain ⟨j, old, R, r, M, V, v, hx, no⟩ := h
  obtain ⟨ok, D, hD, many, P, hP, all⟩ := B _ _ _ _ _ _ _ hx
  have fit := S.lined _ hx _ _ _ _ _ rfl
  refine ⟨old, R, r, M, V, j, fit, fun ⟨P', hP'⟩ => no ⟨fit, ok, many.trans_le (card_le_card fun i hi => ?_), P', fun k =>
    ⟨(hP' k).1, ?_, fun x c => (hP' k).2 x c.1 c.2.1 c.2.2.1 c.2.2.2⟩⟩⟩
  · obtain ⟨n, ⟨x, hn, rfl, a, c, d⟩, -⟩ := all i hi
    exact mem_filter.2 ⟨hD hi, (S.good.procs n x hn).holds old (by rw [a]; rfl), x, ⟨List.mem_of_getElem? hn, a, c, d⟩, rfl⟩
  · rw [← (hP k).2, ok.poly_unique (hD.trans sdiff_subset) many (hP k).1 (hP' k).1 fun i hi => ?_]
    obtain ⟨n, ⟨x, hn, rfl, a, c, d⟩, val⟩ := all i hi
    obtain ⟨-, w, _, pl, gn⟩ := S.noted n x hn old R r a V d
    rw [val, (hP' k).2 x (List.mem_of_getElem? hn) a c d, pl, gn j (S.good.disk _ hx).honest]; rfl
theorem unbacked_le (inj : Injective enc) (ap : z.Apart) (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) (W : α → State p π → Prop) :
    mean (fixed g (within z .empty (A.serve (answer enc Γ H E) ⟨[], [], [], []⟩))) (fun r => ind (r.1.2.Unbacked Γ H E)) ≤
      mean (fixed g (within z .empty (A.serve (answer enc Γ H E) ⟨[], [], [], []⟩))) fun r => ind (W r.1.1 r.1.2 ∨ r.1.2.Disagree Γ H E) := by
  rw [fixed_within, mean_lawWith_serve, mean_lawWith_serve]
  refine mean_mono _ fun r hr => ind_mono fun h => .inr ?_
  obtain ⟨gf, S, B⟩ := lawWith_inv (Inv := fun u : State p π × Book p.N π => ∃ gf, Sound g z enc Γ H E u.1 u.2 gf ∧ Backs u.1 gf)
    (fun x u ⟨gf, S, B⟩ r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      have run : (whole g z).Runs (answer enc Γ H E x u.1) u.2 y.1 y.2 := hy
      obtain ⟨gf', S', l, k⟩ := sound_later inj S run
      exact ⟨gf', S', (backs_new S B run).later l k⟩) A
    ⟨0, ⟨good_start ap rfl, fun _ h => (by cases h), fun _ _ h => by simp at h, fun _ _ _ _ h => by cases h⟩, fun _ _ _ _ _ _ _ h => by cases h⟩ r hr
  exact B.disagree S h
theorem split_unbacked (inj : Injective enc) : chance p.C True (watched enc Γ H E (State.Unbacked Γ H E) 𝒜) ≤
    (Shape.endIn enc Γ H E (Ends Γ H E 0 0) 𝒜 0).toReal + π.slots ^ 2 * π.clash := by
  have e : chance p.C True (watched enc Γ H E (State.Unbacked Γ H E) 𝒜) = (mean (Env.closed.law (seeds π)) fun z => mean (Env.closed.law
      ((((𝒜 z.public).serve (answer enc Γ H E) ⟨[], [], [], []⟩).serve (keeps In.law) fun _ => none).serve (service p.C True True z) .empty))
      fun r => ind (r.1.1.2.Unbacked Γ H E)).toReal := by
    have l {α : Type} (c : Prog Empty Keyed.Nil α) : Env.closed.law c = dist c := Env.law_fixed _ _
    simp only [l, chance, watched, aside, pr_closed, dist_bind, mean_bind, serve_map, Functor.map_map, dist_map, mean_map]
  rw [e]
  refine toReal_le_add_ofReal (Shape.endIn_ne_top _ _ _ _ _ _ _) (mul_nonneg (by positivity) (Env.pr_nonneg _ _)) ?_
  refine le_trans ?_ (add_le_add le_rfl (seeds_apart p π))
  rw [Shape.endIn, ← mean_add]
  refine mean_mono _ fun z _ => ?_
  by_cases hz : z.Apart
  swap; · exact le_add_left ((mean_ind_le_one _ _).trans (ind_pos hz).ge)
  refine le_add_right ?_
  rw [keeps_service z _ _ _ fun y : (Label p π × Bytes × Sig) × State p π => ind (y.2.Unbacked Γ H E), ← Shape.end_split hz]
  have (x : In p π) : Countable x.Out := by cases x <;> infer_instance
  have := lazy_le_of_fixed In.law _ _ _ _ fun g => unbacked_le (g := g) (Γ := Γ) (H := H) (E := E) inj hz (𝒜 z.public) (Wins H E 0 0)
  rwa [lazy_eq_lawWith, mean_map, mean_map] at this
set_option exponentiation.threshold 600 in
/-- With no key generation, the wider event in the first game costs the terms of the oracle alone. -/
theorem ends_le (hC : Reshare.Carries) (G : Γ.Good) {Q a} (ok : Fair p π enc 𝒜 Q a) :
    (Shape.endIn enc Γ H E (Ends Γ H E 0 0) 𝒜 0).toReal + π.slots ^ 2 * π.clash ≤ oracleTerms p π Q a := by
  have ⟨_, hr, _, hc, inj, c, _⟩ := ok
  let φ : _ → State p π → Prop := Ends Γ H E 0 0
  have := Shape.end_conceal (Γ := Γ) (H := H) (E := E) (φ := φ) inj fun k => (c k).1
  have := Shape.end_scrub (enc := enc) (Γ := Γ) (H := H) (E := E) (φ := φ) fun k => (c k).2
  have := Shape.end_redraw (Γ := Γ) (H := H) (E := E) (φ := φ) (𝒜 := 𝒜) hr inj
  have := Shape.end_relabel (Γ := Γ) (H := H) (E := E) (φ := φ) (𝒜 := 𝒜) hr inj
  have := deep_split (Γ := Γ) enc H E 𝒜 (fun y m => φ y m.shadow.state) fun _ m => m.Bad
  have := rare Γ p π enc H E 𝒜 0 0 Q a ok
  have := follows (H := H) (E := E) (NG := 0) (N := 0) G ok
  have := Reshare.Givers.toMiddle (H := H) (E := E) hC G (simulator enc Γ H E 𝒜) 0 0
  have := Reshare.luckBound p Γ H E _ _ a (counts Γ p π enc H E 𝒜 0 0 Q a ok)
  rw [luck_eq] at this
  rw [oracleTerms, guesses, add_div]; dsimp only [φ] at *; rw [sum_range_zero] at *; linarith
theorem trueShare (hC : Reshare.Carries) (G : Γ.Good) : TrueShare Γ := fun p π _ enc H E 𝒜 Q a ok => by
  have := provides p.N π p.C (watched enc Γ H E (State.Unbacked Γ H E) 𝒜)
  have := split_unbacked (Γ := Γ) (H := H) (E := E) (𝒜 := 𝒜) ok.2.2.2.2.1
  have := ends_le (H := H) (E := E) hC G ok
  dsimp only; rw [linkTerms]; linarith
theorem agree (hC : Reshare.Carries) (G : Γ.Good) : Agree Γ := fun p π _ enc H E 𝒜 Q a ok => by
  have := provides p.N π p.C (observed enc Γ H E (fun s => s.1.Disagree Γ H E ∨ s.2) 𝒜)
  have : chance p.C True (observed enc Γ H E (fun s => s.1.Disagree Γ H E ∨ s.2) 𝒜) ≤ chance p.C True (client enc Γ H E 0 0 𝒜) := by
    simp only [chance, observed, client_eq, pr_closed, dist_bind, mean_bind, serve_map, Functor.map_map, dist_map, mean_map]
    exact ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun _ _ => mean_mono _ fun _ _ => ind_mono .inr)
  have := split (Γ := Γ) (H := H) (E := E) (𝒜 := 𝒜) (NG := 0) (N := 0) ok.2.2.2.2.1
  have := ends_le (H := H) (E := E) hC G ok
  dsimp only; rw [linkTerms]; linarith
theorem ofKey : OfKey := fun p π Γ H E s backed kept i old R r M V u hx => by
  obtain ⟨fit, -, many, -⟩ := not_not.1 fun h => backed ⟨i, old, R, r, M, V, u, hx, h⟩
  have many : old.record.com.f < #{j | (s.stored j old).isSome} :=
    many.trans_le (card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2.1⟩)
  exact ⟨many, not_not.1 fun h => kept ⟨old, fit, many, h⟩⟩
end Gyre.Records.Givers
