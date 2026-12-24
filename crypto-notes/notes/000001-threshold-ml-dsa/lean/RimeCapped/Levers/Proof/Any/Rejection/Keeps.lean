import RimeCapped.Levers.Proof.Any.Rejection.KeepsDraw
/-! # Each plan keeps the records in order -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {t : Shared G} {n : Name G} {u : Try G}

namespace Wf
variable (W : Wf key t) (hu : t.log.attempts n = some u)
include W hu
theorem dropped (s : u.stage = .drawn) : Wf key (t.dropped n u) :=
  W.put hu (by simp [s]) rfl (by simp) (fun _ => rfl) (by simp) (by simp)
    (fun _ _ _ _ a b c => absurd c (W.unaimed hu (by simp [s]) a b)) (by simp)
theorem refined (s : u.stage = .drawn) {how e I} (h : t.log.choose u how = some (some (e, I))) (b : Bool) : Wf key (t.refined κ n u e I b) := by
  refine (W.put hu (by simp [s]) rfl ?_ ?_ ?_ (fun v e' m T a c d f => ?_) (fun _ _ _ _ a b c => absurd c (W.unaimed hu (by simp [s]) a b))
    ?_ (u' := { u with
      stage := if b then .kept else .dropped, kept := if b then some ⟨e, I, 0⟩ else none, val := { u.val with tried := some I } })).same
    rfl rfl rfl fun _ => ⟨le_rfl, fun _ => subset_rfl⟩
  case refine_4 =>
    cases b
    · cases a
    obtain rfl := Option.some.inj a
    obtain rfl : e = some e' := c
    rcases how with e₀ | I₀
    · simp only [Record.choose, d, Option.bind_some, f, Option.map_some, Option.some.injEq, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, p, rfl, rfl⟩ := h
      exact ⟨_, p⟩
    · simp [Record.choose] at h
  all_goals cases b <;> simp
/-- A stage that follows Reveal, with the same kept values. -/
theorem moved {u' : Try G} (hs : u.stage ≠ .answered) (ht : u'.team = u.team) (hk : u'.kept = u.kept)
    (h1 : u'.stage ∈ [.shown, .flagged, .answered, .done]) (h3 : u'.stage ≠ .done → u.kept.isSome)
    (h6 : u'.stage ∈ [.flagged, .answered] → ∃ m T I y, u.team = some m ∧ t.log.teams m = some T ∧ T.aim = some (I, y) ∧ G.ρ.admits I T.val ∧
      nu I T.val (key.rest n.1 T.S) ≤ G.ρ.level G.ρ.Z ∧ u'.val.c = T.val ∧ u'.val.x = key.rest n.1 T.S) :
    Wf key { t with log := t.log.put n u' } := by
  refine W.put hu hs ht (fun e => by simp [e] at h1) (fun e => by simp [e] at h1) (fun e => hk ▸ h3 fun c => by simp [c] at e)
    (fun v e m T a => W.offset n u v e m T hu (hk ▸ a)) (fun m T I y a b c => ?_) h6
  obtain ⟨T', b', p, q⟩ := W.team n u m hu a
  obtain rfl : T = T' := Option.some.inj (b.symm.trans b')
  obtain ⟨u₁, v, x, z, r, -⟩ := W.aimed m T I y b c _ p
  rw [q, hu] at x
  exact ⟨v, hk.trans (Option.some.inj x ▸ z), r, h1⟩
theorem ended (s : u.stage ≠ .answered) : Wf key (t.ended n u) := W.moved hu s rfl rfl (by simp) (by simp) (by simp)
theorem shown (s : u.stage ≠ .answered) (hk : u.kept.isSome) (k r) : Wf key (t.shown n u k r) :=
  W.moved hu s rfl rfl (by simp) (fun _ => hk) (by simp)
theorem revealed (s : u.stage ≠ .answered) {v} (hk : u.kept = some v) (aim k r o) : Wf key (t.revealed g n u aim v.I k r o) := by
  have W' := W.shown hu s (by simp [hk]) k r
  unfold Shared.revealed
  rcases hz : t.log.aims n u aim with _ | z
  · exact W'
  simp only [Option.elim_some]
  split_ifs
  · exact W'.same rfl rfl rfl fun _ => ⟨le_rfl, fun _ => subset_rfl⟩
  obtain ⟨a, b, -, ⟨v', c, -, others⟩, -, no⟩ := aims_eq.1 hz
  obtain rfl : v = v' := Option.some.inj (hk.symm.trans c)
  obtain ⟨T', b', p, q⟩ := W.team n u _ hu a
  obtain rfl : z.2.1 = T' := Option.some.inj (b.symm.trans b')
  rcases hp : chosen g z v.I k r o with _ | p
  · exact W'.same rfl rfl rfl fun _ => ⟨le_rfl, fun _ => subset_rfl⟩
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hp
  refine W'.aim b no (fits_of_mem (among_some hj).2.1) fun l hl => ?_
  by_cases e : l = n.1
  · subst e; rw [q]; exact ⟨_, v, update_self .., hk, rfl, rfl⟩
  · obtain ⟨u', x, st, v', y, -, i⟩ := others l (mem_erase.2 ⟨e, hl⟩)
    exact ⟨u', v', (update_of_ne (fun c => e (congrArg Prod.fst c)) ..).trans x, y, i, st⟩
omit hu
theorem flagged' {T I y} (h : t.Aimed n u .shown T I y) (ad : G.ρ.admits I T.val) (sh : nu I T.val (key.rest n.1 T.S) ≤ G.ρ.level G.ρ.Z) (b : Bool) :
    Wf key (t.flagged κ key n u T I y b) := by
  obtain ⟨hu, s, ⟨m, p, q⟩, a, k⟩ := h
  exact (W.moved hu (by simp [s]) (u' := { u with
      stage := if b then .flagged else .done, val := { u.val with c := T.val, x := key.rest n.1 T.S } }) rfl rfl (by cases b <;> simp) (fun _ => k)
    fun _ => ⟨m, T, I, y, p, q, a, ad, sh, rfl, rfl⟩).same rfl rfl rfl fun _ => ⟨le_rfl, fun _ => subset_rfl⟩
theorem answered {T I y} (h : t.Aimed n u .flagged T I y) : Wf key (t.answered n u T I) := by
  obtain ⟨hu, s, -, -, k⟩ := h
  obtain ⟨T', I', y', ⟨-, -, ⟨m, p, q⟩, a, -⟩, z⟩ := W.flagged n u hu (by simp [s])
  refine (W.moved hu (by simp [s]) (u' := { u with stage := .answered }) rfl rfl (by simp) (fun _ => k)
    fun _ => ⟨m, T', I', y', p, q, a, z⟩).same rfl rfl rfl fun i => ?_
  by_cases e : i = n.1
  · subst e; simp only [Shared.answered, update_self]; exact ⟨le_rfl, fun _ => erase_subset ..⟩
  · simp only [Shared.answered, update_of_ne e]; exact ⟨le_rfl, fun _ => subset_rfl⟩
theorem released {T I y} (h : t.Aimed n u .flagged T I y) (others : t.log.Others T.S T.num n.1 (·.stage = .answered)) :
    Wf key (t.released κ key n u T I) := by
  have me := mem_members.1 (W.aimed_self h).1
  obtain ⟨m, -, q⟩ := h.2.2.1
  refine ((W.answered h).take (m := m) q fun l hl => ?_).same rfl rfl rfl fun _ => ⟨le_rfl, fun _ => subset_rfl⟩
  by_cases e : l = n.1
  · subst e; rw [me.2]; exact ⟨_, update_self .., rfl⟩
  · obtain ⟨u', x, st⟩ := others l (mem_erase.2 ⟨e, hl⟩)
    exact ⟨u', (update_of_ne (fun c => e (congrArg Prod.fst c)) ..).trans x, st⟩
end Wf

theorem keeps : Keeps := by
  intro G κ g key t t' c p W V L
  have early {s : Stage} (h : s ∈ [.drawn, .dropped, .kept]) : s ≠ .answered := fun e => by simp [e] at h
  cases p with
  | calm => obtain rfl := L; exact W.same rfl rfl rfl fun i => ⟨(V i).1.ge, (V i).2.2⟩
  | hash => obtain ⟨_, rfl⟩ := L; exact W.same rfl rfl rfl fun _ => ⟨le_rfl, fun _ => subset_rfl⟩
  | draw => obtain ⟨_, _, rfl⟩ := L; exact W.drawn V
  | drop => obtain rfl := L; exact W.dropped V.1 V.2
  | refine => obtain ⟨_, rfl⟩ := L; exact W.refined V.1 V.2.1 V.2.2 _
  | unkept => obtain rfl := L; exact W.ended V.1 (early V.2.1)
  | reveal => obtain ⟨_, _, _, rfl⟩ := L; exact W.revealed V.1 (early V.2.1) V.2.2 ..
  | refuse =>
    obtain rfl := L
    obtain ⟨_, _, _, h, -⟩ := V
    exact (W.ended h.1 (by simp [h.2.1])).same rfl rfl rfl fun _ => ⟨le_rfl, fun _ => subset_rfl⟩
  | flag => obtain ⟨_, rfl⟩ := L; exact W.flagged' V.1 V.2.2.1 V.2.2.2 _
  | answer => obtain rfl := L; obtain ⟨⟨_, h⟩, -⟩ := V; exact W.answered h
  | release => obtain rfl := L; obtain ⟨⟨_, h⟩, -, o⟩ := V; exact W.released h o
end RimeCapped.Levers.Any.Teams
