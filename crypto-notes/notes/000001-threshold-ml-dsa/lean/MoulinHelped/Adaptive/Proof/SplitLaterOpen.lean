import MoulinHelped.Adaptive.Proof.SplitLaterBase
/-! # The first message that opens the coin of a test -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags
open scoped ENNReal
variable {G : Setup} {β : Type} {g : Oracles} {i i₀ : Kin G} {s s' : State G} {Γ : Ghost G} {w : World G} {ds : List (Due G)} {C : Crowd G}
  {F F' : β × Z3 G → ℝ≥0∞} {a b : OnlineRun G} {c : ℕ} {r : Broadcast G} {p : Private G} {but : Option (ℕ × ℕ)}

attribute [local irreducible] Check.instFintypeF4 instFintypeF8
/-- The family in which the coin of C has moved by ε. -/
abbrev Kin.turn (i : Kin G) (C : Crowd G) (ε : Elt) : Kin G := let S := shift i.w (Pi.single C.no (row (Pi.single C.coinAt ε)))
  { i with s := S.state i.s, w := S.world i.w }
theorem weight_coined (h : Weighed i) (n : Noise G) (j : Fin G.maxRuns) (ε : Elt) : i.W (coined n j ε) ↔ i.W n :=
  (h.keys n _ fun _ _ _ _ c hc => by rw [nth_coined, if_neg fun x => by rw [x.2] at hc; exact absurd hc (by decide)]).symm
theorem follows_turn (ε : Elt) : Follows none i (i.turn C ε) := ⟨rfl, rfl, world_rids .., fun b hb => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact .inl ⟨a, ha, rfl, rfl⟩⟩
section
variable (hG : G.Ok) (fine : Fine g i) (hC : i.cs[C.no]? = some C) (sh : Shut i.s C i.Γ) (ε : Elt)
include fine in
theorem turn_mem {C'} (h : C' ∈ (i.turn C ε).cs) : ∃ C₀ ∈ i.cs, ∃ v, C' = turned v C₀ := by
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 h
  rw [Kin.cs, crowds_turn fine.good] at hm
  obtain ⟨C₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hm
  exact ⟨C₀, List.mem_of_getElem? h₀, _, rfl⟩
include hG fine hC sh
theorem fine_turn (logs : Logs) : Fine g (i.turn C ε) := by
  refine ⟨⟨good_turn hG fine.good hC sh ε, ?_, ⟨fun n n' h => fine.weighed.keys n n' fun C₀ h₀ t d => ?_, fine.weighed.mass⟩⟩, fun C' h' => ?_⟩
  · refine (logs G g _ _ _ hG fine.good.well fine.logged).2.2.2 _ _ ?_ rfl ?_
    · exact (world_rids ..).trans ((world_rids ..).trans (world_rids ..).symm)
    · exact (List.map_map ..).trans rfl
  · exact h (turned _ C₀) (List.mem_of_getElem? ((crowds_turn fine.good _ C₀.no).trans (by rw [fine.good.at h₀]; rfl))) t d
  · obtain ⟨C₀, h₀, v, rfl⟩ := turn_mem fine ε h'
    exact fine.told C₀ h₀
theorem unrooted_turn (un : ¬ i.Rooty) : ¬ (i.turn C ε).Rooty := by
  rintro ⟨C', h', t, ns, j, d, re, lt, rt⟩
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 h'
  rcases turn_cases fine.good hC _ hm with ⟨-, rfl⟩ | ⟨-, h⟩
  · exact sh.2.2 (some_tag hG (good_turn hG fine.good hC sh ε).well.tidy h' t re (k := 2) (by decide) lt)
  · exact un ⟨C', List.mem_of_getElem? h, t, ns, j, d, re.mono fun _ => id, lt, rt⟩
end
/-- After the opening the members keep their gaps, and the coin is no longer masked. -/
theorem opened_gap (hG : G.Ok) (good : Good s Γ g w ds) (T : s'.Tidy g (crowds s w ds)) (hC : (crowds s w ds)[C.no]? = some C)
    (h : Calm s Γ w ds s' (some C.no)) (op : Opened s' C) (n : Noise G) :
    realGap s' Γ (crowds s' w ds) n = realGap s Γ (crowds s w ds) n ∧ mask s' Γ (crowds s' w ds) n = update (mask s Γ (crowds s w ds) n) C.no 0 := by
  have idx {m : ℕ} {C : Crowd G} (e : (crowds s w ds)[m]? = some C) : C.no = m := (good.well.tidy.crowds.2 m C e).1
  rw [crowds_same h.1 rfl]
  refine ⟨realGap_same hG good T h n, funext fun m => ?_⟩
  by_cases c : m = C.no
  · subst c; rw [update_self, mask, hC]; exact if_neg fun x => x.2.2 op
  rw [update_of_ne c]
  unfold mask
  rcases e : (crowds s w ds)[m]? with _ | C'
  · rfl
  · simp only [Option.elim, h.shut (List.mem_of_getElem? e) fun x => c ((idx e).symm.trans (Option.some.inj x))]
theorem opening' (blinds : Blinds') (logs : Logs) (hG : G.Ok) (B : Lower g none i F F') (fine : Fine g i) (un : ¬ i.Rooty) (f : Response G → β)
    (hb : i.s.runs[c]? = some b) (hC : i.cs[b.own.1]? = some C) (sh : Shut i.s C i.Γ) (x : AtStep C (b.took r).transcript 2)
    (m : b.party ∈ C.t.testers) (fl : Flies g C b.party (b.took r).transcript)
    (tk : b.take i.s.tags (fun _ => False) r p = some (.inr (C.flow g b.party (b.took r).transcript))) :
    i.mean (onMove g (.next c r p) f F) ≤ i.mean (onMove g (.next c r p) f F') := by
  have good := fine.good
  have no := crowd_no good hC
  have hC₀ : i.cs[C.no]? = some C := no ▸ hC
  have lt : C.no < G.maxRuns := good.no_lt (List.mem_of_getElem? hC)
  obtain ⟨T, -⟩ := turns G g i.s i.Γ i.w i.ds C (b.took r).transcript hG good hC₀ sh
  set S := fun ε : Elt => shift i.w (Pi.single C.no (row (Pi.single C.coinAt ε))) with hS
  let j : Fin G.maxRuns := ⟨C.no, lt⟩
  have mem (ε n) : member i.s i.Γ i.w i.ds (coined n j ε) = member ((S ε).state i.s) i.Γ ((S ε).world i.w) i.ds (coined n j 0) := by
    have e : ideal i.s i.Γ i.w i.ds (coined n j ε) = ideal ((S ε).state i.s) i.Γ ((S ε).world i.w) i.ds (coined n j 0) := by
      have h := ((T ε).2.2.2 (coined n j 0)).2
      dsimp only at h
      simp only [ideal, h]
      simp only [shift_world, hS, shift_add, state_add, j, (mask_coined hC₀ lt n).2 sh ε]
    simp only [member, e, ((T ε).2.2.2 _).1, realGap_coined]
  unfold Kin.mean
  rw [mean_coined j, mean_coined j fun n => if i.W n then onMove g (.next c r p) f F' (i.at n) else 0]
  refine Up.mean_mono _ fun ε _ => ?_
  simp only [weight_coined fine.weighed, Kin.at, mem]
  obtain ⟨good₁, -, ⟨C', hC', base, no', sh', -⟩, -⟩ := T ε
  have fine₁ := fine_turn hG fine hC₀ sh ε logs
  have un₁ := unrooted_turn hG fine hC₀ sh ε un
  have K := keeps_next (c := c) (r := r) (p := p) logs hG fine₁.toEven
  change Keeps g _ (nextOf g ((S ε).state i.s) c r p).2 at K
  change ¬ Rooty ((S ε).state i.s) i.Γ ((S ε).world i.w) i.ds at un₁
  have fam := fun y h => (B.later (follows_turn (C := C) ε)).fam y _ h (follows_on K.among)
  have done := fun no calm => fine_on hG fine₁.toEven fine₁.told K (no := no) calm fun _ _ _ e => nomatch e
  have T₂ : (nextOf g ((S ε).state i.s) c r p).2.Tidy g (crowds ((S ε).state i.s) ((S ε).world i.w) i.ds) := K.well.tidy
  set s₁ := (S ε).state i.s
  set w₁ := (S ε).world i.w
  have hb₁ : s₁.runs[c]? = some ((S ε).run b) := (state_get ..).trans (by rw [hb]; rfl)
  have same {b' C''} (h1 : s₁.runs[c]? = some b') (h2 : (crowds s₁ w₁ i.ds)[b'.own.1]? = some C'') : b' = (S ε).run b ∧ C'' = C' := by
    obtain rfl := Option.some.inj (hb₁.symm.trans h1)
    exact ⟨rfl, Option.some.inj (h2.symm.trans (by rw [show ((S ε).run b).own.1 = C.no from no.symm]; exact hC'))⟩
  have at' (k) : AtStep C' (b.took r).transcript k ↔ AtStep C (b.took r).transcript k := by
    simp only [AtStep, Crowd.Under, Crowd.at, Crowd.len, Crowd.lag, Crowd.t, base]
  have far (k) (hk : k ∈ Icc 3 5) : ¬ AtStep C' (b.took r).transcript k := fun y => by
    have e := ((at' k).1 y).2.symm.trans x.2; have := mem_Icc.1 hk; unfold Crowd.lag at e; split at e <;> omega
  have calm := calm_next (c := c) (r := r) (p := p) (no := some C'.no) truth hG good₁ fun b' C'' h1 h2 _ _ _ => by
    obtain ⟨rfl, rfl⟩ := same h1 h2
    exact ⟨fun _ _ _ _ => rfl, fun k hk y => absurd y (far k hk)⟩
  have tags : ∃ v, (nextOf g s₁ c r p).2.tags = (b.party, (b.took r).transcript, v) :: s₁.tags := by
    obtain ⟨f', k, hf⟩ := fl
    have ok := (crowd_facts good.well.tidy (List.mem_of_getElem? hC)).1
    have he : b.party ∈ f'.echo := by rw [echo_of ok hf, x.2, Hand.echo_lag ok sh.1 (by decide)]; exact m
    have t : ((S ε).run b).take s₁.tags (fun _ => False) r p = _ := tk
    simp only [nextOf, hb₁, t, State.ends, hf, State.sends, Run.send]
    exact ⟨_, (if_pos he).trans (congrArg (_ :: ·) (called_tags _).1)⟩
  obtain ⟨v, tags⟩ := tags
  have e := opened_gap hG good₁ T₂ (no' ▸ hC') calm ⟨_, tags ▸ List.mem_cons_self, (at' 2).2 x⟩
  have mk (n) : mask s₁ i.Γ (crowds s₁ w₁ i.ds) (coined n j 0) = update (mask s₁ i.Γ (crowds s₁ w₁ i.ds) n) C'.no 0 := by
    have := (mask_coined (s := s₁) (Γ := i.Γ) (no' ▸ hC') (no' ▸ lt) n).1
    simpa only [no'] using this
  have step (F : β × Z3 G → ℝ≥0∞) (n) : onMove g (.next c r p) f F (member s₁ i.Γ w₁ i.ds (coined n j 0)) =
      F (f (nextOf g s₁ c r p).1, member (nextOf g s₁ c r p).2 i.Γ w₁ i.ds n) := by
    refine (next_real f F _ (next_blind' blinds hG good₁ un₁ (coined n j 0) fun b' C'' h1 h2 _ _ => ?_)).trans ?_
    · obtain ⟨rfl, rfl⟩ := same h1 h2
      exact ⟨fun k hk _ y => absurd y (far k hk), fun _ _ _ _ => by rw [nth_coined, if_pos ⟨no', rfl⟩]⟩
    · simp only [member, ideal, Tags.above, coins, (e n).1, (e n).2, mk, realGap_coined]; rfl
  simp only [step]
  exact fam _ (done _ calm)
end MoulinHelped.Adaptive.Rift
