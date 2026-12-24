-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TidyFacts`.
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTerms
import MoulinHelped.Adaptive.Static.Proof.Simulation.ShapeTidy
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} {g : Oracles} {s : State G} {cs : List (Crowd G)} {C : Crowd G} {d d' : Transcript G} {i j j' : Party G}
  {a : OnlineRun G} {n τ : ℕ} {key : KeyInfo} {k : Broadcast G → (Party G → Vals) → PostCommit G Unit}

theorem Crowd.Short.of_pre (h : C.Short d) (p : d.Pre d') : C.Short d' :=
  ⟨h.1.of_pre p, by rw [← Crowd.rep_pre p h.1.2 (by decide)]; exact h.2⟩
theorem Crowd.Short.pre_of (h : C.Short d') (p : d.Pre d') (w : C.Wave d) : C.Short d :=
  ⟨w, by rw [Crowd.rep_pre p w.2 (by decide)]; exact h.2⟩
theorem Crowd.c'_pre (p : d.Pre d') (h : 4 ≤ C.at d) : C.c' g d key = C.c' g d' key ∧ C.live' g d key = C.live' g d' key := by
  have e := Crowd.rep_pre p (h.trans' (by decide : 3 ≤ 4)) (by decide)
  have c : C.c' g d key = C.c' g d' key := by
    funext τ; rw [Crowd.c', Crowd.c', Crowd.pick', Crowd.pick', Crowd.mu_congr g key e, Crowd.ts_congr e, Crowd.rep_pre p h (by decide)]
  exact ⟨c, by rw [Crowd.live', Crowd.live', c, Crowd.ts_congr e]⟩
theorem Crowd.brief_cases (g : Oracles) (C : Crowd G) (i : Party G) (d : Transcript G) (key : KeyInfo) : let p := C.brief g i d key
    (C.at d = 3 ∧ p.asks g = [.spend key (g (.a key.rho)) (C.msg d)] ∧ p.head g = .send (C.briefSent g i d key) fun r _ =>
      shortGv C.t i (C.pool g key) (C.ts d) (C.mu g d key) r.sum) ∨
    (C.at d = 4 ∧ C.live' g d key ≠ [] ∧ (∀ x ∈ p.asks g, x matches .offsets ..) ∧ p.head g = .send (C.briefSent g i d key) fun r _ =>
      shortAcc C.t i (C.c' g d key) (C.live' g d key) r.sum) ∨
    (C.at d = 5 ∧ p.asks g = [] ∧ p.head g = .send (C.briefSent g i d key) fun r _ =>
      shortShut C.t i (C.c' g d key) (C.live' g d key) (C.rep d 5).sum r.sum) ∨
    (C.at d = 6 ∧ p.asks g = [] ∧ p.head g = .send (C.briefSent g i d key) fun _ _ => .fail) ∨
    ((∀ x ∈ p.asks g, x matches .offsets ..) ∧ p.head g = .fail) := by
  unfold Crowd.brief Crowd.briefSent
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | _ | n
  any_goals exact .inr (.inr (.inr (.inr ⟨nofun, rfl⟩)))
  · exact .inl ⟨rfl, by rw [short_eq]; exact ⟨rfl, rfl⟩⟩
  · by_cases h : C.live' g d key ≠ []
    · refine .inr (.inl ⟨rfl, h, ?_, ?_⟩)
      · show ∀ x ∈ _ :: PartySteps.asks g (if C.live' g d key ≠ [] then _ else _), _
        rw [if_pos h]; simp [PartySteps.asks]
      · show PartySteps.head g (if C.live' g d key ≠ [] then _ else _) = _
        rw [if_pos h]; rfl
    · refine .inr (.inr (.inr (.inr ⟨?_, ?_⟩)))
      · show ∀ x ∈ _ :: PartySteps.asks g (if C.live' g d key ≠ [] then _ else _), _
        rw [if_neg h]; simp [PartySteps.asks]
      · show PartySteps.head g (if C.live' g d key ≠ [] then _ else _) = _
        rw [if_neg h]; rfl
  · exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
theorem Crowd.brief_fly {f} (h : (C.brief g i d key).head g = .send f k) : f = C.briefSent g i d key ∧ 3 ≤ C.at d ∧ C.at d ≤ 6 ∧
    (C.at d < 6 → ∀ v, f.holds v) := by
  have hs (h6 : C.at d < 6) (h3 : 3 ≤ C.at d) (v) : (C.briefSent g i d key).holds v := by
    unfold Crowd.briefSent; interval_cases C.at d <;> trivial
  rcases C.brief_cases g i d key with ⟨n, -, e⟩ | ⟨n, -, -, e⟩ | ⟨n, -, e⟩ | ⟨n, -, e⟩ | ⟨-, e⟩ <;> rw [e] at h <;> cases h
  all_goals exact ⟨rfl, by omega, by omega, fun h => hs h (by omega)⟩
theorem Crowd.brief_next {f} (u : C.Under d) (h : (C.brief g i d key).head g = .send f k) (r : Broadcast G) (l : Party G → Vals) :
    k r l = C.brief g i ⟨d.task, r :: d.past⟩ key := by
  have nx := u.at_cons r; have r0 := u.rep_cons r; have p := d.pre_cons r
  generalize (⟨d.task, r :: d.past⟩ : Transcript G) = d' at nx r0 p
  rcases C.brief_cases g i d key with ⟨n, -, e⟩ | ⟨n, -, -, e⟩ | ⟨n, -, e⟩ | ⟨n, -, e⟩ | ⟨-, e⟩ <;> rw [e] at h <;> cases h <;>
    rw [n] at nx r0 <;> unfold Crowd.brief <;> rw [nx]
  · have e := Crowd.rep_pre p n.ge (by decide)
    simp only [r0, Crowd.ts_congr e, Crowd.mu_congr g key e]
  · simp only [r0, (Crowd.c'_pre (g := g) (key := key) p n.ge).1, (Crowd.c'_pre (g := g) (key := key) p n.ge).2]
  · have c := Crowd.c'_pre (C := C) (g := g) (key := key) p (by omega)
    simp only [r0, c.1, c.2, Crowd.rep_pre p n.ge (by decide)]
  · rfl
theorem Crowd.brief_asks : ∀ x ∈ (C.brief g i d key).asks g,
    x matches .offsets .. ∨ C.at d = 3 ∧ x = .spend key (g (.a key.rho)) (C.msg d) := fun x h => by
  rcases C.brief_cases g i d key with ⟨n, e, -⟩ | ⟨-, -, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨e, -⟩
  exacts [.inr ⟨n, List.mem_singleton.1 (e ▸ h)⟩, .inl (e x h), absurd (e ▸ h) List.not_mem_nil, absurd (e ▸ h) List.not_mem_nil,
    .inl (e x h)]

theorem Crowd.echo_honest (hG : G.Ok) (ok : C.t.Ok) (nb : ¬ C.t matches .batch ..) (h1 : 1 ≤ n) (h6 : n ≤ C.lag 6) :
    C.echo n = C.t.testers ∧ (C.t.testers \ G.corrupt).Nonempty := by
  rcases Crowd.plain_cases nb with ⟨ρ, h⟩ | ⟨S, key, ρ, h⟩
  · rw [Crowd.lag_make h] at h6
    have := honest_nonempty hG ok
    unfold Crowd.echo; rw [h] at this ⊢; rw [testers_make]; exact ⟨if_pos ⟨h1, h6⟩, this⟩
  · rw [Crowd.lag_hand h] at h6
    rw [h] at ok
    have ne : (G.members ρ).Nonempty := ok.2.2.2.2.2
    have e : (Task.reshare S key ρ : Task G).testers = G.members ρ := if_neg ne.ne_empty
    have b := roster_bounds hG ne
    have := card_sdiff_add_card_inter (G.members ρ) G.corrupt
    unfold Crowd.echo; rw [h, e]
    refine ⟨?_, card_pos.1 (by unfold Setup.minBatch at b; omega)⟩
    dsimp only; split_ifs with a c
    exacts [rfl, rfl, by omega]
theorem held_eq (h : ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = n) : ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = n ∧ s.sharesOf n j = b.own.2 := by
  obtain ⟨b, hb, e⟩ := h
  unfold State.sharesOf
  cases hx : s.runs.find? fun b => b.party = j ∧ b.own.1 = n with
  | none => exact absurd (decide_eq_true e) (List.find?_eq_none.1 hx b hb)
  | some x =>
    have := List.find?_some hx
    simp only [decide_eq_true_eq] at this
    exact ⟨x, List.mem_of_find?_eq_some hx, this.1, this.2, rfl⟩

namespace State.Tidy
variable (T : s.Tidy g cs) (hC : cs[C.no]? = some C)
include T hC

theorem testers_in (hG : G.Ok) (nb : ¬ C.t matches .batch ..) (re : s.Reached C j d) (h : C.lag 2 < C.at d) :
    ∀ i ∈ C.t.testers \ G.corrupt, ∃ b ∈ s.runs, b.party = i ∧ b.own.1 = C.no := fun i hi => by
  have l : 1 ≤ C.lag 2 ∧ C.lag 2 ≤ C.lag 6 := by unfold Crowd.lag; split <;> omega
  obtain ⟨b, hb, e, nb', -⟩ := T.has_run hC (re.vouched _ h i ((Crowd.echo_honest hG (T.ok hC) nb l.1 l.2).1 ▸ hi)) (re.under.upto _)
  exact ⟨b, hb, e, nb'⟩

theorem held_alike (h : ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no) : Alike' (s.sharesOf C.no j) (C.E j) := by
  obtain ⟨b, hb, rfl, nb, e⟩ := held_eq h
  exact e ▸ (T.fine hC hb nb).alike
theorem ready_of (ha : a ∈ s.runs) (na : a.own.1 = C.no) (p : C.Past a) :
    ∃ b ∈ s.runs, b.party = a.party ∧ b.own.1 = C.no ∧ ∃ p, b.result = some (some p) :=
  p.elim (fun w => na ▸ (T.fine hC ha na).born w) fun k => ⟨a, ha, rfl, na, k⟩
theorem all_entered (hb : C.t matches .batch ..) (ha : a ∈ s.runs) (na : a.own.1 = C.no) (p : C.Past a) :
    ∀ j ∈ C.t.parties \ G.corrupt, ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no := fun j hj => by
  obtain ⟨b, hb', -, nb, q, k⟩ := T.ready_of hC ha na p
  obtain ⟨re, h2, -⟩ := (T.fine hC hb' nb).kept q k
  obtain ⟨x, hx, e, nx, -⟩ := T.has_run hC (re.vouched 0 (by omega) j (by rwa [Crowd.echo_batch hb (by decide) (by decide)]))
    (re.under.upto 0)
  exact ⟨x, hx, e, nx⟩

variable (S : s.Shorts g cs)
include S
theorem mark_run (h : s.Marked j d) (u : C.Under d) : ∃ a ∈ s.runs, a.party = j ∧ a.own.1 = C.no ∧ C.Had a d ∧ C.Short a.transcript ∧
    j ∈ C.t.signers \ G.corrupt ∧ C.Tries d ∧ ∃ k, C.Forms g j d k := by
  obtain ⟨a, ha, C', hC', e, had, k, f⟩ := S.marks j d h
  obtain ⟨C₁, h₁, F⟩ := T.runs a ha
  obtain rfl : C' = C₁ := Option.some.inj (hC'.symm.trans h₁)
  obtain ⟨na, rfl⟩ := T.crowd_eq hC' hC F.under.1 (u.of_pre had.pre)
  have sh := f.1.of_pre had.pre
  refine ⟨a, ha, e, na, had, sh, e ▸ mem_sdiff.2 ⟨(S.runs a ha _ hC' sh).2.2.1, (mem_sdiff.1 F.under.2.1).2⟩, fun w => ?_, k, f⟩
  rw [Crowd.ts_pre had.pre w.2]; exact F.under.2.2 sh.1
theorem mark_before (h : s.Marked j d) (u : C.Under d) (h3 : 3 ≤ n) (hn : n < C.at d) : s.Marked j (d.upto (C.len + n)) := by
  obtain ⟨a, ha, rfl, na, had, sh, -, -, k, -, _, key, _, -, f⟩ := T.mark_run hC S h u
  have := (Crowd.brief_fly f).2.2.1
  have le := Crowd.at_mono (C := C) had.pre
  rw [had.pre.upto (by rw [u.length]; omega)]
  exact (S.runs a ha C (na ▸ hC) sh).2.2.2 n (mem_Icc.2 ⟨h3, by omega⟩) (by omega)
theorem short_long (h : s.Marked j d) (u : C.Under d) (re : s.Reached C j' d') (h4 : 4 ≤ C.at d') (hτ : τ ∈ C.ts d)
    (hτ' : τ ∈ C.ts d') : False := by
  obtain ⟨a, ha, e, na, had, sh, hj, -, k, f, -⟩ := T.mark_run hC S h u
  obtain ⟨-, b, hb, e', nb, -, w, r⟩ := T.wave_run hC sh.1.1 re h4 (sdiff_subset_sdiff (Task.keepers_old _) subset_rfl hj)
  obtain rfl := T.run_eq hC ha hb (e.trans e'.symm) na nb
    (.inr ⟨sh.1, w, τ, Crowd.ts_pre had.pre f.1.2 ▸ hτ, Crowd.ts_congr r ▸ hτ'⟩)
  exact re.long ⟨⟨w.1, by omega⟩, r ▸ sh.2⟩
omit hC in
theorem spent_card (hG : G.Ok) (O : Finset (ℕ × ℕ)) (h : ∀ x ∈ O, ∃ C ∈ cs[x.1]?, C.t matches .batch .. ∧ ∃ d, x.2 ∈ C.ts d ∧
    ((∃ j, s.Reached C j d ∧ 4 ≤ C.at d) ∨ C.Under d ∧ ∀ j ∈ C.t.signers \ G.corrupt, s.Marked j d)) : #O ≤ G.maxAttempts := by
  refine T.spent_runs O fun x hx => ?_
  obtain ⟨C, hC, hb, d, hτ, h⟩ := h x hx
  obtain ⟨_, key, K, ht⟩ : ∃ S key K, C.t = .batch S key K := by rcases e : C.t with _ | _ | _ <;> simp_all
  obtain ⟨i, lead⟩ := min_of_nonempty (keepers_card hG (T.ok hC) ht).2.2.2
  have hi := mem_of_min lead
  rcases h with ⟨j, re, h4⟩ | ⟨u, h⟩
  · obtain ⟨-, b, hb', e, nb, -, w, r⟩ := T.wave_run (T.at_no hC) hb re h4 (sdiff_subset_sdiff (Task.keepers_old _) subset_rfl hi)
    exact ⟨C, hC, b, hb', e ▸ lead, nb, w, Crowd.ts_congr r ▸ hτ⟩
  · obtain ⟨a, ha, e, na, had, sh, -, -, k, f, -⟩ := T.mark_run (T.at_no hC) S (h i hi) u
    exact ⟨C, hC, a, ha, e ▸ lead, na, sh.1, Crowd.ts_pre had.pre f.1.2 ▸ hτ⟩
end State.Tidy
end MoulinHelped.Adaptive
