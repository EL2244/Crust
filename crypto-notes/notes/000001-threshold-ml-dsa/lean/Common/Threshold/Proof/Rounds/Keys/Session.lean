import Common.Threshold.Proof.Rounds.Keys.Deal
/-! # The toy of keys: adoption, signing, and the claim on blame -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {g : Hash G → F}
variable {s : ℕ} {l : List (Rec Φ)} {k : Book F G N} {u : Post Φ} {c : State Φ} {mobile : Prop}
  {rule : Log (scheme Φ .none) → Fin N → ℕ → Command (types F G N) ⊕ In G N → Prop}

theorem first_of_suffix {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (pub : τ.Pub) {e : Event S} {l₀ l : List (Event S)}
    {P : Log S → Prop} (h : e :: l₀ <:+ l) (p : P ⟨pub, e :: l₀⟩) (n : ∀ u, u <:+ l₀ → ¬ P ⟨pub, u⟩) :
    (Log.mk pub l).first P = some ⟨pub, e :: l₀⟩ := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rcases List.suffix_cons_iff.1 h with q | q
    · rw [← q]; exact first_last pub e l₀ P p n
    · rw [first_cons, ih q]; rfl
/-- A party that shows a view holds that sharing. -/
theorem shown {j h x C} {c c' : State Φ} {r} (d : Did g s j (here s l, .inl (.other (x, ∅))) c c' r) (o : r.1.1 = .view h C) :
    Holder s c' j h x C ∧ (Got c'.log h j fun i run _ => c'.log.Noted i run (.token x)) ∧
      ∀ i ∈ h.com.parties, ¬ c'.log.Corrupt j → Arrived c' i j (.echo x C) := by
  obtain ⟨a, y, n, -, -, cj, fr, rfl, g₂, d₂⟩ := d
  have g₁ := (grow_step n cj fr (result_effect (g := g) j (here s l) (.inl (.other (x, ∅))) y)).trans g₂
  rcases (react_other (Φ := Φ) (i := j) (run := here s l) (a := y) (e := 0) (s := reading a j) (v := (x, ∅))).2 with
    ⟨h', C', p₁, p₂, p₃⟩ | ⟨p, -⟩
  · cases p₃.symm.trans o
    obtain ⟨y', D, k, C', z, q₁, q₂, q₃, q₄, -, q₅, q₆⟩ := (n.sound j cj).held _ _ p₁
    obtain rfl := Option.some.inj (q₃.symm.trans p₂)
    obtain ⟨_, _, _, _, r₁, r₂, -, r₄, -⟩ := (n.sound j cj).view _ _ p₂
    obtain rfl := Option.some.inj (q₁.symm.trans r₁)
    obtain ⟨-, -, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Option.some.injEq, Prod.mk.injEq] using q₂.symm.trans r₂
    refine ⟨⟨g₁.view _ _ _ p₂, d₂.holds (.inl ?_)⟩, ⟨j, rfl, x, y', plan_shape q₂ fun X hX => q₄ ▸ r₄ X hX,
      started_suffix' g₁.log ((n.sound j cj).job _ _ q₁), noted_suffix g₁.log q₅.1, noted_suffix g₁.log q₅.2⟩,
      fun i hi cj' => g₁.arrived _ _ _ cj' (.inr (q₆ i hi))⟩
    rw [stepped_self]
    exact (step_held n cj (result_effect ..) p₁).resolve_right nofun
  · cases p.symm.trans o

variable (free : ∀ w i run x, run.unpair.1 = s → rule w i run x) (i : Inv s k u l c)
include free i
theorem ends_adopt (h P x) : Leads g (Lead Φ) s (model Φ .none mobile rule) (.adopt h P x) l
    (session true (here s l) { k with count := k.count + 1 } (.adopt h P x)) (u, [], c) (Ends g s l (.adopt h P x) mobile rule) := by
  unfold session
  dsimp only
  split_ifs with q
  · refine ⟨i.same i.within .refl rfl, fun sf _ => ⟨nofun, fun d hs _ => ?_⟩⟩
    have : h.com.T ≤ #P := by simpa using hs.1 _ rfl
    have := safe_pos sf rfl
    rcases q with q | q | rfl
    exacts [absurd (d.1 _ rfl) q, by omega, by simp_all]
  push Not at q
  obtain ⟨inc, big, ne⟩ := q
  have sub : P ⊆ (Task.adopt h P x).parties := by intro x; simp [Task.parties, Task.old, Task.new]
  rw [leads_bind]
  refine leads_ask (x := .inl (.other (x, ∅))) free i.within sub (fun y q => ⟨by cases q; trivial, i.first⟩) nofun fun o z w a => ?_
  have see : ∀ j ∈ P, Fair l z j → ∀ C, o j = some (.view h C) → Holder s z.2.2 j h x C ∧
      (Got z.2.2.log h j fun i run _ => z.2.2.log.Noted i run (.token x)) ∧
      ∀ i ∈ h.com.parties, ¬ z.2.2.log.Corrupt j → Arrived z.2.2 i j (.echo x C) := fun j hj fa C e => by
    obtain ⟨r, o₁, d, -⟩ := a.heard hj fa (by rw [e]; nofun)
    exact shown d (Option.some.inj (o₁.symm.trans e))
  split_ifs with hf
  · refine ⟨i.same w a.later.grow rfl, fun sf af => ⟨fun f m => ⟨?_, nofun⟩, fun _ _ e => absurd e hf⟩⟩
    generalize hv : ({ found := _ } : Verdict (types F G N)) = v
    refine Blamed.stands (S := P) (Ex := fun j => ¬ (Lead Φ).Able s z.2.2.log ⟨.adopt h P x, z.2.1, v⟩ l j) ?_ sub fun _ _ => id
    rcases List.mem_append.1 m with m | m
    · refine blamed_silent two_pos (filter_subset ..) (fun j hj cj mj ab => ?_) f m
      obtain ⟨hj, no⟩ := mem_filter.1 hj
      obtain ⟨fr, hfr, e₁, e₂, -, kp⟩ := a.did j hj cj
      obtain ⟨r, o₁, -, b, y, n, g₁, d₁, cb, new, rfl, g₂, -⟩ := kp (not_not.1 fun q => mj ⟨fr, hfr, e₁, q⟩)
      obtain ⟨-, early, unmoved⟩ := ab.2.1 (h, P) rfl hj
      have ro := react_other (Φ := Φ) (i := j) (run := here s l) (a := y) (e := 0) (s := reading b j) (v := (x, ∅))
      obtain ⟨run, y', ⟨v', sh⟩, st, nk, nt⟩ := (party_iff _ _ _).1 <| early fr hfr e₁ (by rw [e₂]; rfl) _ (first_of_suffix () g₂.log
        ⟨j, rfl, _, by rw [e₂]; exact (started_step ..).2 (.inl ⟨rfl, rfl, rfl⟩)⟩ fun u hu ⟨_, e, t, q⟩ => by
          rw [e₂] at q; exact new rfl t (e ▸ started_suffix () _ hu q))
      have none : ∀ t, t ∉ (result Φ .none g j (here s l) (.inl (.other (x, ∅))) y (b.state j) b.shared.2).1.2 := fun t q => by
        rw [show (result Φ .none g j (here s l) (.inl (.other (x, ∅))) y (b.state j) b.shared.2).1.2 = [] from ro.1] at q; cases q
      replace st : b.log.Started j run y' := ((started_step ..).1 st).resolve_left fun q => by
        cases q.2.2; rcases sh with sh | ⟨_, sh⟩ <;> cases sh
      replace nk : b.log.Noted j run (.key h.key) := ((noted_step ..).1 nk).resolve_left fun q => none _ q.2.2
      replace nt : b.log.Noted j run (.token x) := ((noted_step ..).1 nt).resolve_left fun q => none _ q.2.2
      obtain rfl := (n.sound j cb).token _ _ nt
      obtain ⟨y'', D, a', k', p₁, p₂, p₃⟩ := (n.sound j cb).key _ _ nk
      obtain rfl := n.once _ _ _ _ st ((n.sound j cb).job _ _ p₁)
      obtain rfl : a' = h.com := by rcases sh with rfl | ⟨_, rfl⟩ <;> cases p₂ <;> rfl
      rcases p₃ with p₃ | ⟨run, new', v'', -, q₁, q₂, q₃⟩
      · obtain ⟨_, _, _, C, _, -, -, r₃, r₄, -⟩ := (n.sound j cb).held _ _ p₃
        rcases ro.2 with ⟨h', C', t₁, t₂, t₃⟩ | ⟨-, t | t⟩
        · cases t₁.symm.trans p₃; cases t₂.symm.trans r₃
          exact no C ⟨o₁.trans (congrArg some t₃), r₄⟩
        · cases t.symm.trans p₃
        · cases t.symm.trans r₃
      · by_cases own : run.unpair.1 = s
        · obtain ⟨q, hq, tq, kq⟩ := i.core.erased j run h own ((a.later.fair (af j cj)).2) (d₁.noted _ _ own q₂)
          obtain ⟨⟨X, D'⟩, kq⟩ := Option.isSome_iff_exists.1 kq
          obtain ⟨h', -, md, -⟩ := ((i.fine q hq).suffix a.later.grow.log fun _ => id).made
            (fun j n => (a.later.fair (af j n)).2) kq
          exact unmoved q hq tq h' D' md
        · exact gone_unable (c := z.2.2) (x := (h, P)) rfl hj
            (Erased.suffix (P := (·.unpair.1 ≠ s)) (stepped_suffix.trans g₂.log) ⟨run, new', v'', own, q₁, q₂, q₃⟩ fun _ => id) ab
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
      obtain ⟨hy, C, C', p, p', ne⟩ := mem_filter.1 (Finset.mem_toList.1 hy)
      obtain ⟨h₁, h₂⟩ := mem_product.1 hy
      refine blamed_pair h₁ h₂ fun c₁ c₂ => ne (Option.some.inj (Eq.trans ?_ (see _ h₂ (af _ c₂) C' p'.1).1.1))
      exact ((w.net.sound _ c₂).echo _ _ _ (.inr ((see _ h₁ (af _ c₁) C p.1).2.2 _ (inc h₂) c₁))).symm
  simp only [ne_eq, not_not, List.append_eq_nil_iff, silent_nil, List.map_eq_nil_iff, Finset.toList_eq_nil, filter_eq_empty_iff,
    mem_product, not_forall, not_exists, not_and] at hf
  have all : ∃ C, ∀ j ∈ P, o j = some (.view h C) ∧ C 0 = h.key := by
    obtain ⟨j, hj⟩ := ne
    obtain ⟨C, p, p'⟩ := hf.1 hj
    refine ⟨C, fun d hd => ?_⟩
    obtain ⟨C', q, q'⟩ := hf.1 hd
    rw [@hf.2 (j, d) ⟨hj, hd⟩ C C' ⟨p, p'⟩ ⟨q, q'⟩]
    exact ⟨q, q'⟩
  have all := epsilon_spec all
  generalize (epsilon fun C => ∀ j ∈ P, o j = some (.view h C) ∧ C 0 = h.key) = C at all ⊢
  have fine : Fine ⟨.adopt h P x, z.2.1, { key := some (h.key, P) }⟩ z.2.2.log (Auth (seen l z)) := fun X D e => by
    cases e
    exact ⟨h, rfl, .inr ⟨x, rfl⟩, by rintro _ ⟨⟩; rfl, big, inc, fun j hj au cj => (see j hj ⟨cj, au⟩ C (all j hj).1).2.1⟩
  refine ⟨i.close (w.put fun j hj fa => ⟨(see j hj fa C (all j hj).1).1, a.closed j hj (by rw [(all j hj).1]; nofun)⟩) a.later.grow rfl
    (fun _ => moved_cons _) (entry_update i.entry fun _ _ _ e => by cases e; exact ⟨(all _ ne.choose_spec).2, inc⟩) (fun h => ?_) fine,
    fun _ af => ⟨nofun, fun _ _ _ => ?_⟩⟩
  · rw [update_listed i.listed]; simp [listed, eq_comm]
  · obtain ⟨h', -, m, e, -, -, tk⟩ := fine.made (fun j n => (af j n).2) rfl
    have wh := whole_of (s := s) (l := l) m e tk
    obtain ⟨_, ⟨⟩⟩ := e.resolve_left nofun
    exact sure_pure ⟨h, _, wh, by rintro - _ ⟨⟩ n; exact absurd rfl n⟩

theorem ends_sign (h P m) : Leads g (Lead Φ) s (model Φ .none mobile rule) (.sign h P m) l
    (session true (here s l) { k with count := k.count + 1 } (.sign h P m)) (u, [], c) (Ends g s l (.sign h P m) mobile rule) := by
  unfold session
  dsimp only
  refine leads_using (t := .sign h P m) i rfl nofun fun old C many ent => ?_
  have sub : P ⊆ (Task.sign h P m).parties := by intro x; simp [Task.parties, Task.old, Task.new]
  have hold : ∀ z, Within s l k.entry (Moved l) z → ∀ j ∈ P, Fair l z j → Holder s z.2.2 j h old C := fun z w j hj fa =>
    let ⟨D, e, m⟩ := ent j hj; w.core.holder _ _ _ D j e m fa.2 fa.1
  have stands : ∀ {z : Spot Φ} {v f}, Blamed z P (fun j => Gone s z.2.2 j h) 1 f →
      (Lead Φ).Stands s z.2.2.log ⟨.sign h P m, z.2.1, v⟩ l 2 f ∧ ((∃ h' P' m', Task.sign h P m = .sign h' P' m') →
        (Lead Φ).Stands s z.2.2.log ⟨.sign h P m, z.2.1, v⟩ l 1 f) := fun b =>
    ⟨(b.mono one_le_two).stands sub fun j hj => gone_unable (x := (h, P)) rfl hj,
      fun _ => b.stands sub fun j hj => gone_unable (x := (h, P)) rfl hj⟩
  rw [leads_bind]
  refine leads_ask (x := .inl (.sign ⟨h, P, m, old, ∅⟩)) free i.within sub (fun y q => ⟨by
    cases q; exact ⟨rfl, rfl, fun j hj => let ⟨D, e, m⟩ := ent j hj; (i.entry _ _ _ _ e).2 m⟩, i.first⟩) nofun fun o z₁ w₁ a₁ => ?_
  have one : ∀ j ∈ P, Fair l z₁ j → ∀ r, Did g s j (here s l, .inl (.sign ⟨h, P, m, old, ∅⟩)) c z₁.2.2 r →
      (∃ d, r.1.1 = .commit (d • Φ.b) ∧ (z₁.2.2.state j).job (here s l) = some (.sign ⟨h, P, m, old, ∅⟩) ∧
        (z₁.2.2.state j).nonce (here s l) = some d) ∨ r.1.1 = .quiet ∧ Gone s z₁.2.2 j h := by
    rintro j hj fa r ⟨b, x, n, -, d₁, cj, -, rfl, g₂, d₂⟩
    obtain ⟨p₁, -, p₃, -⟩ := d₂.own (here s l) here_link
    rw [stepped_self] at p₁ p₃
    exact (react_sign (s := reading b j)).imp (fun ⟨q₁, q₂, q₃⟩ => ⟨_, q₁, p₁.trans q₂, p₃.trans q₃⟩) fun ⟨q₁, q₂⟩ =>
      ⟨q₁, ((d₁.holds (hold _ i.within j hj (a₁.later.fair fa)).2).resolve_left fun p => q₂ ⟨p, hj⟩).suffix
        (stepped_suffix.trans g₂.log) fun _ => id⟩
  split_ifs with hf
  · refine ⟨i.same w₁ a₁.later.grow rfl, fun _ af => ⟨fun f hm => stands (blamed_silent one_pos (filter_subset ..)
      (fun j hj cj mj => ?_) f hm), fun _ _ e => absurd (silent_nil.1 e) hf⟩⟩
    obtain ⟨hj, no⟩ := mem_filter.1 hj
    obtain ⟨r, o₁, d⟩ := a₁.timely hj cj mj
    exact ((one j hj (af j cj) r d).resolve_left fun ⟨d, e, _⟩ => no _ (e ▸ o₁)).2
  obtain ⟨R, hR'⟩ : ∃ R : Fin N → G, ∀ c, (epsilon fun R => o c = some (.commit R)) = R c := ⟨_, fun _ => rfl⟩
  have hR : ∀ j ∈ P, o j = some (.commit (R j)) := fun j hj => hR' j ▸ epsilon_spec (p := fun R => o j = some (.commit R))
    (Classical.not_forall_not.1 fun n => hf (ne_empty_of_mem (mem_filter.2 ⟨hj, n⟩)))
  simp only [hR']
  rw [leads_bind]
  refine leads_ask (x := .inr (.challenge R)) free w₁ sub nofun nofun fun o' z₂ w₂ a₂ => ?_
  generalize he : g (query ⟨h, P, m, old, ∅⟩ R) = e
  have he' : g (query ⟨h, P, m, old, ∅⟩ fun c => epsilon fun R => o c = some (.commit R)) = e := by rw [funext hR', he]
  have two : ∀ j ∈ P, Fair l z₂ j → ∀ r, Did g s j (here s l, .inr (.challenge R)) z₁.2.2 z₂.2.2 r →
      (∃ v, r.1.1 = .share v ∧ v • Φ.b = R j + (Φ.weight P j * e) • valueAt h.com.T C (Φ.point j)) ∨
        r.1.1 = .quiet ∧ Gone s z₂.2.2 j h := by
    rintro j hj fa r ⟨b, x, n, g₁, d₁, cj, -, rfl, g₂, -⟩
    have fa := a₂.later.fair fa
    obtain ⟨r, o₁, d, -⟩ := a₁.heard hj fa (by rw [hR j hj]; nofun)
    have eo := Option.some.inj ((hR j hj).symm.trans o₁)
    obtain ⟨d, p₁, p₂, p₃⟩ := (one j hj fa r d).resolve_right fun p => by rw [p.1] at eo; cases eo
    obtain ⟨q₁, -, q₃, -⟩ := d₁.own (here s l) here_link
    have eR : R j = d • Φ.b := Out.commit.inj (eo.trans p₁)
    have hash : hashOf g (here s l) (.inr (.challenge R)) (b.state j) = e := by simp only [hashOf, q₁.trans p₂, he]
    obtain ⟨t₁, t₂⟩ := hold _ w₁ j hj fa
    refine (react_challenge (s := reading b j) (q₁.trans p₂) (q₃.trans p₃) eR).imp (fun ⟨v, u₁, u₂, u₃⟩ => ⟨_, u₃, ?_⟩)
      fun ⟨u₁, u₂⟩ => ⟨u₁, ((d₁.holds t₂).resolve_left fun p => ?_).suffix (stepped_suffix.trans g₂.log) fun _ => id⟩
    · obtain ⟨_, _, _, _, _, r₁, r₂, -⟩ := (n.sound j cj).held _ _ u₂
      obtain ⟨_, _, _, _, v₁, v₂, -, -, v₅⟩ := (n.sound j cj).view _ _ (g₁.view _ _ _ t₁)
      obtain rfl := Option.some.inj (r₁.symm.trans v₁)
      obtain ⟨-, rfl, -⟩ : _ ∧ _ ∧ _ := by simpa only [Option.some.injEq, Prod.mk.injEq] using r₂.symm.trans v₂
      rw [hash, add_smul, mul_smul, v₅ v u₁, eR]
    · obtain ⟨_, _, _, _, _, -, -, -, -, r, -⟩ := (n.sound j cj).held _ _ p
      exact absurd (r.symm.trans (u₂ p)) nofun
  refine ⟨i.same w₂ (a₁.later.trans a₂.later).grow rfl, fun sf af => ⟨fun f hm => stands ?_, fun _ _ nil => ?_⟩⟩
  · rcases List.mem_append.1 hm with hm | hm
    · refine blamed_silent one_pos (filter_subset ..) (fun j hj cj mj => ?_) f hm
      obtain ⟨hj, no⟩ := mem_filter.1 hj
      obtain ⟨r, o₁, d⟩ := a₂.timely hj cj mj
      exact ((two j hj (af j cj) r d).resolve_left fun ⟨d, e, _⟩ => no _ (e ▸ o₁)).2
    · refine blamed_guilty one_pos (filter_subset ..) (fun j hj => not_not.1 fun cj => ?_) f hm
      obtain ⟨hj, p, no⟩ := mem_filter.1 hj
      obtain ⟨r, o₁, d, -⟩ := a₂.heard hj (af j cj) (by rw [p]; nofun)
      have eo := Option.some.inj (p.symm.trans o₁)
      rcases two j hj (af j cj) r d with ⟨v, q₁, q₂⟩ | ⟨q, -⟩
      · exact no (by rw [Out.share.inj (eo.trans q₁)]; exact he' ▸ q₂)
      · rw [q] at eo; cases eo
  · simp only [List.append_eq_nil_iff, silent_nil, guilty_nil, filter_eq_empty_iff, ne_eq, not_forall, not_not, not_and] at nil
    intro b hb
    obtain rfl : b = ((∑ c ∈ P, epsilon fun z => o' c = some (.share z)) • Φ.b = ∑ c ∈ P, R c + e • h.key) := by
      simpa [Coordinator.done, Pg.map_eq, ← he, query] using hb
    obtain ⟨j, hj⟩ := card_pos.1 ((safe_pos sf rfl).trans_le many)
    obtain ⟨D, q, -⟩ := ent j hj
    rw [Finset.sum_smul, sum_congr rfl fun j hj => nil.2 hj (epsilon_spec (nil.1 hj)), sum_add_distrib, he',
      ← (i.entry _ _ _ _ q).1, ← interpolates (Φ := Φ) (safe_pos sf rfl) many C, Finset.smul_sum]
    simp only [mul_comm, mul_smul]
/-- **One session.** -/
theorem ends (t) : Leads g (Lead Φ) s (model Φ .none mobile rule) t l ((Lead Φ).lead () s t k) (u, [], c) (Ends g s l t mobile rule) := by
  show Leads g _ s _ t l (session true (Nat.pair s k.count) _ t) _ _
  rw [show Nat.pair s k.count = here s l by rw [i.count]]
  cases t with
  | keygen a Q => exact ends_keygen free i a Q
  | reshare h P a Q => exact ends_reshare free i h P a Q
  | adopt h P x => exact ends_adopt free i h P x
  | prepare h P => exact ⟨i.same i.within .refl rfl, fun _ _ => ⟨nofun, fun _ _ _ => sure_pure trivial⟩⟩
  | sign h P m => exact ends_sign free i h P m
end Common.Threshold.Rounds.Keys
