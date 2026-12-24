import ExactSeeds.SlotSpecified.Proof.CoreNear
import ExactSeeds.SlotBatch.Proof.Joined.KeysGood
/-! # Many keys: the facts on the world with true keys last -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.Many
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash)
open Joined.Proof.Keys (Desk Tape Upper Sane Kept On Passed base layers layers_quiet layers_draw layers_start layers_result started_quiet
  inv_quiet)
open Joined.Proof.Keys.Acts (quiet_run after_draw after_start sane_more kept_shut points_true base_result)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  {N : Finset S.E.Name} {F : Family Z} {o : Option (Rho × Pair)} {k : ℕ} {φ : Type} {Φ : Filter Z P RB φ}

/-- A call of the engine, read on the ideal step alone. -/
theorem mem_engine {c : S.E.Call} {z : Upper S × Ground F} {r} (hr : r ∈ (eng (low F o k) c z).support) :
    ∃ y ∈ (lawWith (base o k) (layers c z.1) z.2.1).support, r.1 = y.1.1.1 ∧ r.2.2.1 = y.2 := by
  rw [eng, under_upper, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  refine ⟨(y.1, y.2.1), ?_, rfl, rfl⟩
  rw [← lawWith_abs (h := fun x => low F o k (.inl x)) (fun γ : Ground F => γ.1) (fun x γ => ?_), PMF.mem_support_map_iff]
  · exact ⟨y, hy, rfl⟩
  · exact (PMF.map_comp _ _ _).trans (PMF.map_id _)
theorem mid_quiet {c : Above Z P B} (hc : Above.loud c = false) {z : φ × Upper S × Ground F} {m : S.Memory}
    (h : Sane N z.2.2.1 ∧ Kept m z.2.2.1.1) : ∀ r ∈ (lawWith (mid (low F o k) Φ) (call (R := Below.Ans RB) (.inl c)) z).support,
      Sane N r.2.2.2.1 ∧ Kept m r.2.2.2.1.1 := by
  intro r hr
  rw [lawWith_call, mid_up, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  refine inv_quiet (o := loud) (Inv := fun u : Upper S × Ground F => Sane N u.2.1 ∧ Kept m u.2.1.1) (fun x u q h r hr => ?_)
    (Φ.quiet c _ hc) h y hy
  obtain ⟨v, hv, -, e⟩ := mem_engine hr
  exact e ▸ quiet_run (layers_quiet x _ (by rintro _ rfl; cases q) (by rintro _ _ _ rfl; cases q) (by rintro _ _ rfl; cases q)) h v hv

theorem good_stays {E C k'} (fit : S.Fits E C k') (f₀ : φ) : Good F ∅ (Left.start F f₀) ∧
    ∀ (x : Act Z P B) (u : Left φ F) N, Good F N u →
      ∀ r ∈ (left Φ C F o k x u).support, Good F (N ∪ (Act.taken x r.1).toFinset) r.2 := by
  refine ⟨⟨⟨fun _ _ e => (by cases e), fun _ _ _ _ _ _ _ e => (by cases e), List.nodup_nil, fun _ e => (by cases e),
    fun _ e => absurd rfl e⟩, fun _ => rfl, fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩, ?_⟩
  rintro x ⟨⟨m, ⟨⟩⟩, f, z⟩ N h r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have done {N' : Finset S.E.Name} {u : Left φ F} (g : Good F N u) : Good F (N ∪ N') u := ⟨sane_more g.1 subset_union_left, g.2⟩
  have sends (c : Above Z P B) (hc : Above.loud c = false) (i n) {g : c.Ans RB → S.Answer × S.Memory × Unit}
      (hg : ∀ a, (g a).2.1 = m ∨ (g a).2.1 = { m with runs := update m.runs i ((m.runs i).modify n fun y => (y.1, y.2.1, false)) }) :
      ∀ y ∈ (lawWith (mid (low F o k) Φ) (g <$> call (R := Below.Ans RB) (.inl c)) (f, z)).support, Good F N (y.1.2, y.2) := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    have t := mid_quiet hc h w hw
    refine ⟨t.1, ?_⟩
    obtain e | e := hg w.1 <;> simp only [e]
    exacts [t.2, kept_shut t.2 i n]
  cases x with
  | setup c =>
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact done (mid_quiet (c := .inl c) rfl h w hw)
  | admit i a =>
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact done (mid_quiet (c := .inr (.admit _ a)) rfl h w hw)
  | hash a =>
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact done (mid_quiet (c := .inr (.hash a)) rfl h w hw)
  | clock i n a =>
    refine done ?_
    simp only [atop, parties] at hy
    cases e : (m.runs i)[n]? with
    | none => rw [e] at hy; obtain rfl := mem_lawWith_pure.1 hy; exact h
    | some v =>
      rw [e] at hy
      obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
      exact mid_quiet (c := .inr (.clock _ v.1 a)) rfl h w hw
  | draw i a =>
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    refine done ?_
    replace hw : w ∈ (mid (low F o k) Φ (.inl (.inr (.draw (S.holder i) a))) (f, z)).support :=
      lawWith_call (h := mid (low F o k) Φ) (.inl (.inr (.draw (S.holder i) a))) (f, z) ▸ hw
    rw [mid_up, PMF.mem_support_map_iff] at hw
    obtain ⟨w, hw, rfl⟩ := hw
    obtain e | ⟨_, e⟩ := Φ.draw (S.holder i) a f <;> rw [e] at hw
    · obtain rfl := mem_lawWith_pure.1 hw; exact h
    obtain ⟨w, hw', rfl⟩ := mem_lawWith_map.1 hw
    rw [lawWith_call] at hw'
    obtain ⟨v, hv, a, e⟩ := mem_engine hw'
    rw [layers_draw] at hv
    obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hv
    rw [lawWith_call] at hb
    have t := after_draw h b hb
    obtain ⟨a', w⟩ := w
    dsimp only at a e
    subst a
    rcases c : b.1 with _ | g <;> rw [c] at t <;> exact ⟨e ▸ t.1, e ▸ t.2⟩
  | start i x =>
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    replace hw : w ∈ (mid (low F o k) Φ (.inl (.inr (.run (.start (S.holder i) x ())))) (f, z)).support :=
      lawWith_call (h := mid (low F o k) Φ) (.inl (.inr (.run (.start (S.holder i) x ())))) (f, z) ▸ hw
    rw [mid_up, PMF.mem_support_map_iff] at hw
    obtain ⟨w, hw, rfl⟩ := hw
    obtain ⟨_, e⟩ := Φ.start (S.holder i) x f
    rw [e] at hw
    obtain ⟨w, hw', rfl⟩ := mem_lawWith_map.1 hw
    rw [lawWith_call] at hw'
    obtain ⟨v, hv, a, e⟩ := mem_engine hw'
    rw [layers_start] at hv
    obtain ⟨b, hb, hv⟩ := mem_lawWith_seq.1 hv
    rw [lawWith_call] at hb
    have t := after_start h b hb
    obtain ⟨a', w⟩ := w
    dsimp only at a e
    subst a
    obtain ⟨_ | ⟨rid, n⟩, b⟩ := b
    · obtain rfl := mem_lawWith_pure.1 hv
      exact done ⟨e ▸ t.1, e ▸ t.2⟩
    · have t' := quiet_run (started_quiet _ x z.1 (some (rid, n))) t v hv
      obtain ⟨b', -, rfl⟩ := mem_lawWith_map.1 hv
      exact ⟨e ▸ t'.1, e ▸ t'.2⟩
  | join i n a =>
    refine done ?_
    simp only [atop, parties, host] at hy
    split at hy
    · exact sends (.inr (.run (.join ..))) rfl i n (fun a => by cases a <;> simp) y hy
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
  | round i n a =>
    refine done ?_
    simp only [atop, parties, host] at hy
    split at hy
    · exact sends (.inr (.run (.reply ..))) rfl i n (fun a => by cases a <;> simp) y hy
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
  | verdict i n a =>
    refine done ?_
    simp only [atop, parties, host] at hy
    split at hy
    swap
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
    rename_i run rid hn
    obtain ⟨w, hw, hy⟩ := mem_lawWith_seq.1 hy
    have t := mid_quiet (c := .inr (.run (.verdict (S.holder i) run a))) rfl h w hw
    obtain ⟨w', hw', hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨_, f₁, u₁, z₁⟩ := w
    rw [lawWith_call] at hw'
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ((congrArg (w' ∈ ·.support)
      (left_result (k := k) Φ o (S.holder i) run f₁ u₁ z₁)).mp hw')
    have along := (t.2.runs i _ (List.mem_of_getElem? hn)).1
    dsimp only at along hy t
    split at hy
    · rename_i out ho
      obtain rfl := mem_lawWith_pure.1 hy
      have p : Passed z₁.1.1 (S.holder i) rid out := by
        unfold Joined.Proof.Keys.resultOf at ho
        unfold On at along
        split at ho <;> cases ho
        rename_i hs
        simpa only [hs] using along
      have s := kept_shut t.2 i n
      refine ⟨t.1, s.salts, s.runs, fun j kid q hq => ?_⟩
      dsimp only at hq
      by_cases c : j = i
      · subst c
        rw [update_self] at hq
        by_cases c' : kid = (rid, (S.K.decode out.shown).rho, (S.K.decode out.shown).t.getD 0)
        · subst c'
          rw [update_self] at hq
          obtain rfl := Option.some.inj hq
          exact points_true fit t.1 p
        · rw [update_of_ne c'] at hq; exact t.2.keys _ _ _ hq
      · rw [update_of_ne c] at hq; exact t.2.keys _ _ _ hq
    · obtain rfl := mem_lawWith_pure.1 hy
      exact ⟨t.1, kept_shut t.2 i n⟩
  | under kid a =>
    refine done ?_
    simp only [atop, parties] at hy
    split at hy
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
      obtain ⟨w', hw', rfl⟩ := mem_lawWith_map.1 hw
      obtain ⟨u, z⟩ := z
      rw [lawWith_call] at hw'
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((congrArg (fun p : PMF _ => w' ∈ p.support)
        (mid_key (low F o k) Φ kid _ a f u z)).mp hw')
      obtain ⟨b', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
      exact h
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
end ExactSeeds.SlotBatch.Joined.Specified.Proof.Many
