import ExactSeeds.Robust.Proof.Join.MissHashTable
/-! # Calls of the oracle and of honest parties -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Miss
open Classical Finset Function Common Setup
open SeedEngine.Setting (Call User Adv Both Hash known user)
open LowerBounds.Exact (law)
open SlotBatch.Joined.Proof.Miss (mem_law_pure mem_law_map mem_law_bind)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

variable {ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop} {want : Option J.E.Dg} {d : J.Desk h}

theorem mem_base_hash {z : J.E.Hash} {y : Hash.Ans J.E z × J.Desk h}
    (hy : y ∈ (law (base (truth J h) ends want (.inr (.hash z)) d)).support) :
    y.2.state = d.state ∧ y.2.went = d.went ∧ Answered ends z d.table d.offers y.1 y.2.table y.2.offers := by
  obtain ⟨⟨s, v⟩, T, o, went⟩ := d
  simp only [base, SlotBatch.Prep.preparing, serve_map, serve_call] at hy
  obtain ⟨_, hx, rfl⟩ := mem_law_map.1 hy
  obtain ⟨x, hx', rfl⟩ := mem_law_map.1 hx
  exact ⟨rfl, rfl, mem_answers hx'⟩
theorem mem_base_user {c : J.E.User} {y : User.Ans J.E c × J.Desk h}
    (hy : y ∈ (law (base (truth J h) ends want (.inl c) d)).support) :
    ∃ x ∈ (law ((user J.X c d.state.1).serve (answers (truth J h) ends) (d.table, d.offers))).support,
      y = (x.1.1, ⟨(x.1.2, d.state.2), x.2.1, x.2.2, d.went⟩) := by
  obtain ⟨⟨s, v⟩, T, o, went⟩ := d
  simp only [base, serve_map] at hy
  obtain ⟨_, hx, rfl⟩ := mem_law_map.1 hy
  obtain ⟨x, hx', rfl⟩ := mem_law_map.1 hx
  exact ⟨x, hx', rfl⟩

section Marks
variable {φ : Flags J} {c : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h)} {a : Two (User.Ans J.E) SlotBatch.Prep.Ask.Ans c} {d' : J.Desk h}
theorem low_new (k : ¬ (φ.low want c d a d').clash) {z : J.E.Hash} {v : Hash.Ans J.E z} (e' : d'.table z = some v)
    (e : d.table z = none) (g : J.E.Dg) (o : outOf z v = some g) : ¬ (Used d g ∨ fieldOf z = some g) :=
  fun u => k (.inr (.inl ⟨z, v, g, e, e', o, u⟩))
theorem low_hit (k : ¬ φ.missed)
    (e : ∀ i n out, d'.state.1.stand i n = .passed out → d.state.1.stand i n = .passed out) : ¬ (φ.low want c d a d').missed := by
  rintro (m | ⟨i, n, rid, r, out, g, p, -⟩)
  · exact k m
  · rw [e i n out p] at g; cases g
end Marks
theorem Answered.last {z : J.E.Hash} {T T' : J.Table} {o o' : J.E.Dg → Option (J.Offer h)} {a : Hash.Ans J.E z}
    (ha : Answered ends z T o a T' o') : T' z = some a := by
  rcases ha with ⟨e, rfl, -⟩ | ⟨-, rfl, -⟩
  exacts [e, update_self ..]

theorem hashStep : HashStep J h := by
  intro l₀ want z l F r hr
  obtain ⟨y, hy, rfl⟩ := mem_adv_hash hr
  obtain ⟨hs, hw, ha⟩ := mem_base_hash hy
  refine or_iff_not_imp_left.2 fun k => ?_
  exact tableStep F rfl hs hw ha (low_new k ha.last) rfl rfl (low_hit F.ok.hit fun _ _ _ e => hs ▸ e)

theorem userStep : UserStep J h := by
  intro l₀ want c l ne F r hr
  obtain ⟨y, hy, rfl⟩ := mem_mid_user hr
  obtain ⟨x, hx, rfl⟩ := mem_base_user hy
  refine .inr ?_
  have still {s' : J.E.Func} {a : User.Ans J.E c} (e : x = ((a, s'), l.desk.table, l.desk.offers))
      (hr : s'.records = l.s.records) (hk : s'.known = l.s.known) (hs : s'.stand = l.s.stand)
      (salt : ∀ i, s'.salt i ≠ none → l.s.known ≠ none ∧ i ∉ J.E.corrupt) :=
    stateStep (l' := ⟨l.pages, ⟨(x.1.2, l.desk.state.2), x.2.1, x.2.2, l.desk.went⟩, l.φ.low want (.inl c) l.desk x.1.1
      ⟨(x.1.2, l.desk.state.2), x.2.1, x.2.2, l.desk.went⟩⟩) F rfl (by rw [e]) (by rw [e]) rfl rfl (by rw [e]; exact hr)
      (by rw [e]; exact hk) (by rw [e]; exact hs) (by rw [e]; exact salt) rfl rfl
      (low_hit F.ok.hit fun _ _ _ p => by rw [e] at p; exact hs ▸ p)
  cases c with
  | start i u p => exact absurd rfl (ne i u p)
  | draw i =>
    simp only [user] at hx
    split at hx
    · rename_i k
      simp only [serve_map, serve_sample] at hx
      obtain ⟨_, hx, e⟩ := mem_law_map.1 hx
      obtain ⟨a, -, rfl⟩ := mem_law_map.1 hx
      refine still e.symm rfl rfl rfl fun j hj => ?_
      by_cases hij : j = i
      · exact ⟨Option.isSome_iff_ne_none.1 k.2, hij ▸ k.1⟩
      · exact F.ok.salt j (by simpa [update_of_ne hij] using hj)
    · exact still (mem_law_pure.1 hx) rfl rfl rfl F.ok.salt
  | store _ _ _ _ | give _ _ _ | result _ _ | peek _ _ _ => exact still (mem_law_pure.1 hx) rfl rfl rfl F.ok.salt
end ExactSeeds.Robust.Join.Proof.Miss
