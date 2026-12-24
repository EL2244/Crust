import MoulinHelped.Adaptive.Proof.SplitBase
/-! # A miss that shows is decided, and the events pass between a state and its mirror -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {t : Task G} {E : Party G → OutputShares} {s s' : State G} {no k of : ℕ} {x : Rec} {sm v : Vals}
  {j : Party G} {C D : Finset (Party G)} {b : OnlineRun G}

theorem Some.each [Bad] (nice : Nice s) (h : Some s k t E of x sm) : Each s k t E of x sm := by
  unfold Some at h
  unfold Each
  split_ifs at h ⊢
  · exact h
  · obtain ⟨D, c, bears, v, bv, m⟩ := h
    exact ⟨D, c, bears, fun v' bv' => nice.born D c bears of v v' bv bv' ▸ m⟩
theorem soon_has {z : Stand G} (h : Has z.s no j) : soon z no j = points z.s no j := if_pos h
theorem shows : Shows := fun G z D nice broken => by
  let _ := Bad.of D
  have c : G.corrupt = D := corrupt_of D
  obtain ⟨a, ha, seat, test, k, hk, of, x, sm, sent, all, miss⟩ := broken
  refine ⟨k, hk, a, ha, c ▸ seat, test, of, x, sm, sent, fun b hb hs e of' x' sm' sent' => ?_, fun j hj => .inl (all.has j (by rwa [c])), ?_⟩
  · exact nice.same a ha b hb (mem_sdiff.1 seat).2 (by rwa [c]) test e k hk of x sm of' x' sm' all sent'
  · exact (each_points fun j hj => soon_has (all.has j hj)).2 (miss.each nice)

section
variable (e : s'.runs = s.runs.filter (·.party ∉ C))
include e
theorem mem_cut : b ∈ s'.runs ↔ b ∈ s.runs ∧ b.party ∉ C := by rw [e, List.mem_filter, decide_eq_true_iff]
theorem points_cut (hj : j ∉ C) : points s' no j = points s no j := by
  unfold points State.sharesOf
  rw [e, List.find?_filter]
  congr 3; funext y
  by_cases h : y.party = j <;> simp [h, hj]
theorem has_cut (hj : j ∉ C) : Has s' no j ↔ Has s no j :=
  ⟨fun ⟨b, hb, r⟩ => ⟨b, ((mem_cut e).1 hb).1, r⟩, fun ⟨b, hb, r⟩ => ⟨b, (mem_cut e).2 ⟨hb, r.1 ▸ hj⟩, r⟩⟩
variable (sub : C ⊆ D)
include sub
theorem all_cut : @All G (Bad.of D) s' no t k of x sm ↔ @All G (Bad.of D) s no t k of x sm := by
  refine forall₂_congr fun j hj => ⟨fun ⟨b, hb, r⟩ => ⟨b, ((mem_cut e).1 hb).1, r⟩, fun ⟨b, hb, r⟩ => ⟨b, (mem_cut e).2 ⟨hb, ?_⟩, r⟩⟩
  rw [corrupt_of] at hj
  exact r.1 ▸ fun c => (mem_sdiff.1 hj).2 (sub c)
theorem points_honest : ∀ j ∈ honestFor (Bad.of D) t, points s' no j = points s no j := fun j hj => by
  rw [honestFor_of] at hj
  exact points_cut e fun c => (mem_sdiff.1 hj).2 (sub c)
theorem born_cut : BornAt D s' of v ↔ BornAt D s of v := by
  refine exists₄_congr fun no ρ x sm => and_congr Iff.rfl (and_congr (all_cut e sub) ?_)
  rw [totT_congr rfl (points_honest e sub)]
omit sub
theorem nice_cut (h : NiceAt C s') : NiceAt C s := by
  let _ := Bad.of C
  have c : G.corrupt = C := corrupt_of C
  refine ⟨fun a ha b hb na nb test no k hk of x sm of' x' sm' all sent => ?_, fun a ha na test new k of x sm sent j hj => ?_,
    fun D sub bears of v v' h1 h2 => ?_⟩
  · exact h.same a ((mem_cut e).2 ⟨ha, c ▸ na⟩) b ((mem_cut e).2 ⟨hb, c ▸ (mem_sdiff.1 nb).2⟩) na nb test no k hk of x sm of' x' sm'
      ((all_cut e subset_rfl).2 all) sent
  · exact (has_cut e (c ▸ (mem_sdiff.1 hj).2)).1 (h.came a ((mem_cut e).2 ⟨ha, c ▸ na⟩) na test new k of x sm sent j hj)
  · exact h.born D sub bears of v v' ((born_cut e (c ▸ sub)).2 h1) ((born_cut e (c ▸ sub)).2 h2)
theorem broken_cut : BrokenAt C s' ↔ BrokenAt C s := by
  let _ := Bad.of C
  have c : G.corrupt = C := corrupt_of C
  refine ⟨fun ⟨a, ha, seat, test, k, hk, of, x, sm, sent, all, miss⟩ => ?_, fun ⟨a, ha, seat, test, k, hk, of, x, sm, sent, all, miss⟩ => ?_⟩
  · exact ⟨a, ((mem_cut e).1 ha).1, seat, test, k, hk, of, x, sm, sent, (all_cut e subset_rfl).1 all,
      miss.mono rfl (points_honest e subset_rfl) subset_rfl fun D sub v => (born_cut e (c ▸ sub)).1⟩
  · exact ⟨a, (mem_cut e).2 ⟨ha, c ▸ (mem_sdiff.1 seat).2⟩, seat, test, k, hk, of, x, sm, sent, (all_cut e subset_rfl).2 all,
      miss.mono rfl (fun j hj => (points_honest e subset_rfl j hj).symm) subset_rfl fun D sub v => (born_cut e (c ▸ sub)).2⟩
end
theorem mirrors : Mirrors := fun G g C s s' h => by
  let _ := Bad.of C
  have c : G.corrupt = C := corrupt_of C
  have e := h.runs
  refine ⟨nice_cut e, (broken_cut e).1, fun p => p.imp h.torn.2 h.guessed.2, fun k I m a ha na => ⟨?_, ?_⟩⟩
  · rintro ⟨a', of, x, sm, co, seat, test, sid, un, has, each⟩
    obtain ⟨h1, P, f, q, h2, h3⟩ := coming_iff.1 co
    obtain rfl : a = a' := Option.some.inj (ha.symm.trans h1)
    refine ⟨a, of, x, sm, coming_iff.2 ⟨h.get ha na, P, f, q, take_more subset_rfl (fun τ hτ nτ => ?_) h2, h3⟩, seat, test, sid,
      fun b hb => un b ((mem_cut e).1 hb).1, fun j hj => (has_cut e (c ▸ (mem_sdiff.1 hj).2)).2 (has j hj),
      each.mono rfl (fun j hj => (points_honest e subset_rfl j hj).symm) subset_rfl fun D sub v => (born_cut e (c ▸ sub)).1⟩
    rw [h.tags]
    exact List.mem_filter.2 ⟨hτ, decide_eq_true (c ▸ nτ)⟩
  · rintro ⟨a', ha', r⟩
    obtain rfl : a = a' := Option.some.inj ((h.get ha na).symm.trans ha')
    exact ⟨a, ha, r⟩
end MoulinHelped.Adaptive.Rift
