import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.MidReply
-- A copy of `MoulinUnaided.Proof.EngineWire.MidHear`, cut to what is used here, with no constant changed.
/-! # What a reply that passed the tests gives on both sides -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α : Type} {Γ : Suite G} {K : Rest G α} {ρ : Rules G} {s : Crs G} {L : Limits} {u : St K Γ} {D : Desk G}
  {c : ℕ} {a : Run G} {e : Echo} {w : World G} {d : Digest G}

theorem tag_some {j τ} (h : w.tag e d j = some τ) : τ ∈ w.tags ∧ τ.party = j ∧ τ.echo = e ∧ τ.dg.held j = d.held j :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem nearTag_some {j τ} (h : w.nearTag e d j = some τ) : τ ∈ w.tags ∧ τ.party = j ∧ τ.echo = e ∧ τ.dg.near = d.near :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem tag_isSome {j} : (w.tag e d j).isSome ↔ ∃ τ ∈ w.tags, τ.party = j ∧ τ.echo = e ∧ τ.dg.held j = d.held j := by simp [World.tag]
theorem nearTag_isSome {j} : (w.nearTag e d j).isSome ↔ ∃ τ ∈ w.tags, τ.party = j ∧ τ.echo = e ∧ τ.dg.near = d.near := by
  simp [World.nearTag]
theorem four_iff (ok : d.1.Ok) : (∀ j ∈ d.1.new \ G.C, (w.tag .four d j).isSome) ↔ Near w.tags d.1.new .four d :=
  forall₂_congr fun j hj => tag_isSome.trans (exists_congr fun τ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨near_of_held, fun h => by
      have t := task_of_near h
      rw [held_new ok (mem_sdiff.1 hj).1, held_new (t ▸ ok) (t ▸ (mem_sdiff.1 hj).1), h]⟩)
theorem between_fst (i j) : (between i j d).1 = d.1 := by unfold between; split_ifs <;> simp
theorem tests (I : Inv L (u.core D)) (fill : a.party ∈ a.dg.1.old → Γ.Filled a.dg) {x : Party G → List ℕ}
    (own : a.party ∈ e.senders a.dg.1 → ∃ τ ∈ u.w.tags, τ.party = a.party ∧ τ.echo = e ∧ τ.dg = a.dg)
    (h : ∀ j ∈ (e.senders a.dg.1).erase a.party, j ∉ G.C → u.tags (.inl (e, j, a.party, between j a.party a.dg, x j)) ≠ none) :
    u.w.Tests a.party e a.dg ∧ Near u.w.tags (e.senders a.dg.1) e a.dg := by
  have key (j) (hj : j ∈ e.senders a.dg.1 \ G.C) : ∃ τ ∈ u.w.tags, τ.party = j ∧ τ.echo = e ∧ τ.dg.near = a.dg.near ∧
      (a.party ∈ a.dg.1.old → τ.dg.held j = a.dg.held j) := by
    by_cases k : j = a.party
    · obtain ⟨τ, m, p, e, dg⟩ := own (k ▸ (mem_sdiff.1 hj).1)
      exact ⟨τ, m, p.trans k.symm, e, by rw [dg], fun _ => by rw [dg]⟩
    obtain ⟨τ, m, p, e', b⟩ := I.table _ _ _ _ _ (h j (mem_erase.2 ⟨k, (mem_sdiff.1 hj).1⟩) (mem_sdiff.1 hj).2)
    have t : τ.dg.1 = a.dg.1 := by rw [← between_fst j a.party, b, between_fst]
    unfold between at b
    rw [t] at b
    split_ifs at b with o
    · have f := (I.tags τ m).filled (by rw [p, t]; exact o.1)
      have f' := fill o.2
      have : τ.dg = a.dg := Prod.ext t (by
        rw [← f, ← f', t, show (fun r => Γ.fill a.dg.1 (bare r)) = Γ.fill a.dg.1 ∘ bare from rfl, ← List.map_map, ← List.map_map,
          (Prod.mk.inj b).2])
      exact ⟨τ, m, p, e', by rw [this], fun _ => by rw [this]⟩
    · exact ⟨τ, m, p, e', b, fun i => by
        have : j ∉ a.dg.1.old := fun c => o ⟨c, i⟩
        rw [Digest.held, Digest.held, if_neg this, if_neg (t ▸ this), b]⟩
  refine ⟨?_, fun j hj => (key j hj).imp fun τ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩
  unfold World.Tests; split_ifs with o
  · exact fun j hj => tag_isSome.2 ((key j hj).imp fun τ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2 o⟩)
  · exact fun j hj => nearTag_isSome.2 ((key j hj).imp fun τ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
theorem coin_eq (I : Inv L (u.core D)) {i} (hi : i ∈ d.1.old \ G.C) (he : e ∈ [Echo.one, .two, .three]) (h : u.w.Tagged e d) :
    ∃ v, u.toss.done (nameOf d, e) = some (d, v) ∧ u.w.coin e d = v.1.1 ∧ ∀ c, (honest d.1.old).head? = some i → (nameOf d).2 i = .inl c →
      e = .two → ∀ j ∈ d.1.new, u.rows (row (cnt u.w.runs c + 1) j) = some (nth v.2 (G.point j - 1)) := by
  obtain ⟨i₀, h₀⟩ : ∃ i₀, (honest d.1.old).head? = some i₀ := by
    rcases k : honest d.1.old with _ | ⟨i₀, _⟩
    exacts [absurd ((mem_sort (· ≤ ·)).2 hi) (by rw [← Moulin.Engine.honest, k]; simp), ⟨i₀, rfl⟩]
  have m₀ := mem_sdiff.1 (head_mem h₀)
  obtain ⟨τ, ht⟩ := Option.isSome_iff_exists.1 (h i₀ (mem_sdiff.2 ⟨by simp at he; rcases he with rfl | rfl | rfl <;> simp [Echo.senders, m₀.1], m₀.2⟩))
  obtain ⟨m, p, e', hd⟩ := tag_some ht
  have dg := eq_of_held hd m₀.1
  obtain ⟨v, h1, h2, h3⟩ := (I.tags τ m).coin (e' ▸ he) (by rw [dg, p, h₀])
  rw [dg, e'] at h1 h3
  refine ⟨v, h1, by simp [World.coin, h₀, ht, h2], fun c l n => h3 c ?_⟩
  rw [p, Option.some.inj (h₀.symm.trans l), n]
theorem four_eq (I : Inv L (u.core D)) (ne : (d.1.new \ G.C).Nonempty) (h : Near u.w.tags d.1.new .four d) :
    ∃ v, u.w.fours.lookup d.near = some v.1.2 ∧ u.toss.done (nameOf d, .four) = some (d.near, v) := by
  obtain ⟨j, hj⟩ := ne
  obtain ⟨τ, m, -, e, nr⟩ := h j hj
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 ((I.tags τ m).four e (task_of_near nr ▸ h.congr nr.symm))
  obtain ⟨-, v, h1, h2⟩ := I.fours _ _ hg
  rw [nr] at hg h1
  exact ⟨v, h2 ▸ hg, nameOf_near d ▸ h1⟩
theorem given_eq (I : Inv L (u.core D)) {i} (hi : i ∈ d.1.new \ G.C) (h : Near u.w.tags (d.1.old ∪ d.1.new) .one d) {y : Dealt}
    (own : ∃ τ ∈ u.w.tags, τ.party = i ∧ τ.echo = .one ∧ τ.dg = d ∧ y = τ.dealing i) :
    let m (j : Party G) := (u.w.nearTag .one d j).elim 0 (·.dealing i)
    (∀ j ∈ d.1.old.erase i \ G.C, ∃ c, u.seals (nameOf d, j, i) = some (c, m j)) ∧
      ∑ j ∈ d.1.old.erase i \ G.C, m j + (if i ∈ d.1.old then y else 0) = ∑ j ∈ d.1.old \ G.C, m j := by
  intro m
  have get (j) (hj : j ∈ d.1.old \ G.C) : ∃ τ ∈ u.w.tags, τ.party = j ∧ τ.echo = .one ∧ τ.dg.near = d.near ∧ m j = τ.dealing i := by
    obtain ⟨τ, ht⟩ := Option.isSome_iff_exists.1 (nearTag_isSome.2 (h j (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩)))
    obtain ⟨a, b, c, e⟩ := nearTag_some ht
    exact ⟨τ, a, b, c, e, by simp only [m, ht, Option.elim]⟩
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨hj, hc⟩ := mem_sdiff.1 hj
    obtain ⟨τ, mt, rfl, e, nr, eq⟩ := get j (mem_sdiff.2 ⟨mem_of_mem_erase hj, hc⟩)
    have t := task_of_near nr
    have := (I.tags τ mt).sealed e (t ▸ mem_of_mem_erase hj) i (by
      rw [t]; exact mem_sdiff.2 ⟨mem_erase.2 ⟨(ne_of_mem_erase hj).symm, (mem_sdiff.1 hi).1⟩, (mem_sdiff.1 hi).2⟩)
    rw [name_of_near nr] at this
    obtain ⟨⟨c, y⟩, hy⟩ := Option.ne_none_iff_exists'.1 this
    obtain ⟨τ', mt', p, e', nm, dl⟩ := I.sealed _ _ _ _ hy
    cases I.uniq τ' mt' τ mt p (e'.trans e.symm) (by simp [e']) (nm.trans (name_of_near nr).symm)
    exact ⟨c, hy.trans (by rw [eq, dl])⟩
  · split_ifs with o
    · have mi := mem_sdiff.2 ⟨o, (mem_sdiff.1 hi).2⟩
      obtain ⟨τ, mt, p, e, nr, eq⟩ := get i mi
      obtain ⟨τ', mt', p', e', dg, rfl⟩ := own
      cases I.uniq τ' mt' τ mt (p'.trans p.symm) (e'.trans e.symm) (by simp [e']) (dg ▸ (name_of_near nr).symm)
      rw [← eq, erase_sdiff_comm, sum_erase_add _ _ mi]
    · rw [erase_eq_of_notMem o, add_zero]

/-- The values that a run reads agree on both sides. -/
structure Heard (u : St K Γ) (c : ℕ) (a : Run G) (e : Option Echo) (v : Value G) (y y' : Dealt) : Prop where
  tests : ∀ n ∈ e, u.w.Tests a.party n a.dg
  past : e = some .one → Near u.w.tags (a.dg.1.old ∪ a.dg.1.new) .one a.dg
  four : e = some .four → u.w.fours.lookup a.dg.near = some v.1.2
  coin : a.party ∈ a.dg.1.old ∧ e ∈ [some .one, some .two, some .three] → u.w.coin (e.getD .final) a.dg = v.1.1
  given : e = some .one → a.party ∈ a.dg.1.new → y + (if a.party ∈ a.dg.1.old then u.own c else 0) =
    y' + ∑ i ∈ a.dg.1.old \ G.C, (u.w.nearTag .one a.dg i).elim 0 (·.dealing a.party)
  seed : e = some .two → a.Leads → ∀ j ∈ a.dg.1.new, u.rows (row (cnt u.w.runs c + 1) j) = some (nth v.2 (G.point j - 1))
theorem tri_hear (hG : G.Ok) (I : Inv L (u.core D)) (r₀ : u.w.runs[c]? = some a) {e f} (hw : a.wait = some (e, f)) (r sum tags) :
    Tri ρ s L u (hear a.party a.dg r sum tags e) (hear a.party a.dg r sum tags e) fun p p' u' => ∃ z, u' = { u with toss := z } ∧
      Tosses.Keeps u.toss z ∧ (p = none ∧ p' = none ∨ ∃ v y y', p = some (v, y) ∧ p' = some (v, y') ∧ Heard u c a e v y y') := by
  have R := I.runs c a r₀
  rcases e with _ | e
  · exact .pure ⟨_, rfl, ⟨rfl, rfl, rfl⟩, .inr ⟨_, _, _, rfl, rfl, nofun, nofun, nofun, by simp, nofun, nofun⟩⟩
  obtain ⟨k, nx, -, -, h4⟩ := R.shape _ _ hw
  obtain ⟨fin, ne, own⟩ := h4 e rfl
  refine Tri.bind (tri_tested a.party e a.dg r.aux tags) ?_
  rintro ok _ u' ⟨rfl, eu, h⟩
  subst u'
  by_cases o : ok
  swap
  · rw [if_neg o]; exact .pure ⟨_, rfl, ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  rw [if_pos o]
  obtain ⟨T, N⟩ := tests I R.filled (fun h => (own h).imp fun τ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) (h o)
  have hc := (mem_sdiff.1 R.mem).2
  have read : Tri ρ s L u (if e = .four ∨ a.party ∈ a.dg.1.old then readToss e a.dg r else pure (some .none))
      (if e = .four ∨ a.party ∈ a.dg.1.old then readToss e a.dg r else pure (some .none)) fun p p' u' => p = p' ∧
      ∃ z, u' = { u with toss := z } ∧ Tosses.Keeps u.toss z ∧ ∀ v ∈ p, ∀ v', (e = .four ∨ a.party ∈ a.dg.1.old) →
        u.toss.done (nameOf a.dg, e) = some (view e a.dg, v') → v = v' := by
    split_ifs with q
    · refine (tri_toss _ (by rintro _ _ _ _ ⟨⟩)).mono ?_
      rintro p _ _ ⟨rfl, z, rfl, m⟩
      exact ⟨rfl, z, rfl, (Tosses.mem_reading m).1, fun v hv v' _ h => (Tosses.mem_reading m).2 v' h v hv⟩
    · exact .pure ⟨rfl, _, rfl, ⟨rfl, rfl, rfl⟩, fun _ _ _ h => absurd h q⟩
  refine Tri.ite read ?_
  rintro (_ | v) _ _ ⟨rfl, z, rfl, kz, hv⟩
  · exact .pure ⟨_, rfl, kz, .inl ⟨rfl, rfl⟩⟩
  have lead (o : a.party ∈ a.dg.1.old) (he : e ∈ [Echo.one, .two, .three]) := by
    have := coin_eq I (mem_sdiff.2 ⟨o, hc⟩) he (by rwa [World.Tests, if_pos o] at T)
    exact this
  have heard (y y') (hy : e = .one → a.party ∈ a.dg.1.new → y + (if a.party ∈ a.dg.1.old then u.own c else 0) =
      y' + ∑ i ∈ a.dg.1.old \ G.C, (u.w.nearTag .one a.dg i).elim 0 (·.dealing a.party)) : Heard u c a (some e) v y y' := by
    have vw (he : e ∈ [Echo.one, .two, .three]) : view e a.dg = a.dg := if_neg (by rintro rfl; simp at he)
    refine ⟨by rintro _ ⟨⟩; exact T, by rintro ⟨⟩; exact N, ?_, fun ⟨o, he⟩ => ?_, fun h => hy (Option.some.inj h), ?_⟩
    · rintro ⟨⟩
      obtain ⟨h, e⟩ := Option.ne_none_iff_exists'.1 fun h => (nx.2 h).1 rfl
      obtain ⟨j, hj⟩ : a.dg.1.new.Nonempty := by
        rw [Task.new, e, ← card_pos]; exact lt_of_lt_of_le (lt_of_lt_of_le two_pos (hG.2 h).2.1) (R.ok.1 h e)
      obtain ⟨v', h1, h2⟩ := four_eq I (honest_new hG R.ok hj) N
      rw [hv v rfl v' (.inl rfl) (view_four _ ▸ h2), h1]
    · have he : e ∈ [Echo.one, .two, .three] := by simpa using he
      obtain ⟨v', h1, h2, -⟩ := lead o he
      rw [hv v rfl v' (.inr o) ((vw he).symm ▸ h1)]; exact h2
    · rintro ⟨⟩ l
      have o := (mem_sdiff.1 (head_mem l)).1
      obtain ⟨v', h1, -, h3⟩ := lead o (by simp)
      obtain ⟨ns, n, nm⟩ := R.named ne
      rw [hv v rfl v' (.inr o) ((vw (by simp)).symm ▸ h1)]
      exact h3 c l (by rw [nm]; exact (R.nonce ns n).1) rfl
  refine Tri.ite (Q := fun y y' u' => u' = { u with toss := z } ∧ Heard u c a (some e) v y y') ?_ ?_
  · split_ifs with q
    · obtain ⟨rfl, q⟩ := q
      obtain ⟨h1, h2⟩ := given_eq I (mem_sdiff.2 ⟨q, hc⟩) N (own (mem_union_right _ q))
      refine (tri_receive (u := { u with toss := z }) (nameOf a.dg) a.party sum _ h1).mono ?_
      rintro _ y _ ⟨rfl, rfl⟩
      exact ⟨rfl, heard _ _ fun _ _ => by rw [add_assoc]; exact congrArg _ h2⟩
    · exact .pure ⟨rfl, heard _ _ fun h h' => absurd ⟨h, h'⟩ q⟩
  · rintro y y' _ ⟨rfl, h⟩
    exact .pure ⟨_, rfl, kz, .inr ⟨_, _, _, rfl, rfl, h⟩⟩
end MoulinUnaided.EngineWire
