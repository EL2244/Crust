import Moulin.Proof.Engine.RedrawKeepState
import MoulinUnaided.Proof.Shared.RarePlan
import MoulinUnaided.Proof.Shared.RareStay
import MoulinUnaided.Proof.Shared.RareTidy
import MoulinUnaided.Proof.Shared.RunCap
open Common MoulinUnaided.Engine.Shared
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical Finset
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.CrsLayer.Chain (seenOf Tame Level Began)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α τ : Type} {D : Finset (Fin 256)} {K : Taking F α} {ρ : Moulin.Engine.Rules G} {k : Supply D G}
  {π : Moulin.Engine.Trapdoor (naming D G).N} {w w' : Moulin.Engine.World G} {z : Ground K} {d : Moulin.Engine.Digest G} {j : Moulin.Engine.Party G} {c : ℕ}

abbrev Goes (F : Moulin.Engine.Face G) (ρ : Moulin.Engine.Rules G) (k : Supply D G) (π : Moulin.Engine.Trapdoor (naming D G).N) (w w' : Moulin.Engine.World G) : Prop :=
  ∃ x, Engine.Shared.Moves ρ (strs k) (mode ρ k π F) x w w'
abbrev Reached (F : Moulin.Engine.Face G) (ρ : Moulin.Engine.Rules G) (k : Supply D G) (π : Moulin.Engine.Trapdoor (naming D G).N) (w : Moulin.Engine.World G) : Prop :=
  Reach ρ (strs k) (mode ρ k π F) w
theorem own_mode : Own (mode ρ k π F) := fun _ => rfl
theorem run_moves {y r} (h : r ∈ (run K ρ k π y z).support) : Engine.Shared.Moves ρ (strs k) (mode ρ k π F) y z.1 r.2.1 := by
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact moves_of_law ha
theorem step_goes {y r} (h : r ∈ (step K ρ k π y z).support) : Goes F ρ k π z.1 r.2.1 := by
  cases y with
  | pass c v =>
    rw [step] at h
    split at h
    · exact ⟨_, run_moves h⟩
    · cases (PMF.mem_support_pure_iff _ _).1 h; exact ⟨.look, .stay _ _⟩
  | _ => exact ⟨_, run_moves h⟩
theorem Goes.tame (m : Goes F ρ k π w w') (h : Tame ρ w) : Tame ρ w' := let ⟨_, m⟩ := m; tidy_moves own_mode h m.base
theorem Goes.grows (m : Goes F ρ k π w w') : w.Grows w' := let ⟨_, m⟩ := m; m.grows
theorem Goes.reached (m : Goes F ρ k π w w') (h : Reached F ρ k π w) : Reached F ρ k π w' := let ⟨_, m⟩ := m; h.step m
theorem Reached.tame (h : Reached F ρ k π w) : Tame ρ w := by
  induction h with
  | empty h => exact Moulin.Engine.tidy_empty h
  | step _ m ih => exact Goes.tame ⟨_, m⟩ ih
theorem step_look (z : Ground K) : step K ρ k π .look z = .pure (seenOf z.1, z) := by
  rw [step, run, answer_look, Moulin.Engine.answer, Moulin.Engine.lawU_pure, PMF.pure_map]; rfl
theorem moves_length {E : Moulin.Engine.Face G} {μ : Moulin.Engine.Mode E} {S x} (hx : ∀ j t, x ≠ .start j t) (m : Engine.Shared.Moves ρ S μ x w w') :
    w'.runs.length = w.runs.length := by
  cases m with
  | stay => rfl
  | start => exact absurd rfl (hx _ _)
  | @reply _ c a e k r held off g v y' ha hw _ h4 =>
    obtain ⟨b, τ, e', -⟩ := Moulin.Engine.after_spec μ v c (v.heard μ a e r off) ‹Moulin.Engine.Halt G _›
    rw [e', List.length_set, (Moulin.Engine.fourth_if h4).1]
  | refuse | audit => exact List.length_set
  | four _ _ _ h4 => rw [h4.frame.1]
  | pass => rfl
theorem step_level {y r} (hy : ∀ j t, y ≠ .start j t) (hz : Tame ρ z.1) (h : r ∈ (step K ρ k π y z).support) :
    Tame ρ r.2.1 ∧ Level z.1 r.2.1 := by
  refine ⟨(step_goes h).tame hz, Chain.level_of_grows (step_goes h).grows ?_⟩
  cases y with
  | start j t => exact absurd rfl (hy j t)
  | pass c v =>
    rw [step] at h
    split at h
    · refine moves_length ?_ (run_moves h); nofun
    · cases (PMF.mem_support_pure_iff _ _).1 h; rfl
  | _ => refine moves_length ?_ (run_moves h); nofun
theorem step_start {t r} (hz : Tame ρ z.1) (h : r ∈ (step K ρ k π (.start j t) z).support) :
    r.1 = none ∧ r.2.1 = z.1 ∨ r.1.isSome ∧ Tame ρ r.2.1 ∧ Began z.1 r.2.1 j t := by
  have tidy := (step_goes h).tame hz
  obtain ⟨a, m, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  by_cases hs : z.1.Starts ρ j t
  swap
  · rw [answer_start_not ρ _ _ hs, Moulin.Engine.lawU_pure, PMF.mem_support_pure_iff] at m
    subst m; exact .inl ⟨rfl, rfl⟩
  rw [answer_start ρ _ _ hs, Moulin.Engine.lawU_bind, Moulin.Engine.lawU_advance_quiet (Moulin.Engine.Quiet.drawn j), PMF.bind_map] at m
  obtain ⟨x, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨y, hy, e⟩ := Moulin.Engine.next_of_settle m
  rw [own_steps own_mode] at hy
  obtain ⟨⟨b, q⟩, rfl⟩ := Chain.first_fly hy
  dsimp only at tidy ⊢
  rw [e] at tidy ⊢
  refine .inr ⟨rfl, tidy, by simp [Moulin.Engine.World.after, Moulin.Engine.World.push], fun c j' t' => ?_, hs.1, hs.2.1⟩
  simp only [Chain.Head, Moulin.Engine.World.after, Moulin.Engine.World.push, Moulin.Engine.getElem?_set_push]
  by_cases q : c = z.1.runs.length
  · simp [q, Moulin.Engine.Run.fresh, eq_comm]
  · simp [q]
theorem step_gate {v r e} (h : r ∈ (step K ρ k π (.pass c v) z).support) (hy : r.1.isSome) (hs : (seenOf z.1)[c]? = some (j, d, e)) :
    (Moulin.Engine.honest d.1.old).head? = some j := by
  rw [step] at h
  split at h
  swap
  · cases (PMF.mem_support_pure_iff _ _).1 h; cases hy
  obtain ⟨y, m, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨a, ha, rfl, rfl, -⟩ := Chain.seen_some hs
  have l := Moulin.Engine.leaf_of_lawU _ _ m
  simp only [answer_gate, Moulin.Engine.answer, ha] at l
  split_ifs at l with q
  · exact q.1
  · rw [show y.1 = _ from Shared.Circuit.leaf_pure.1 l] at hy; cases hy
theorem moves_fours {E : Moulin.Engine.Face G} {μ : Moulin.Engine.Mode E} {S x} (h1 : ∀ d, x ≠ .coin .four d) (h2 : ∀ c q held off, x ≠ .reply c q held off)
    (m : Engine.Shared.Moves ρ S μ x w w') : w'.fours = w.fours := by
  cases m with
  | start => exact Moulin.Engine.Redraw.after_fours ..
  | reply => exact absurd rfl (h2 _ _ _ _)
  | refuse => exact absurd rfl (h2 _ _ _ _)
  | four => exact absurd rfl (h1 _)
  | _ => rfl
theorem law_named (keys) (n v) (u : (K.σ × Option Moulin.Engine.Coin) × Tab K.V) : Moulin.Engine.lawU 0 (Moulin.Engine.Toss.up (closed D K keys))
    (Moulin.Engine.inTop _ ((Relaxed.coordinator (Named F D)).box none (.toss n v))) u = .pure (u.1.2, u) := by
  rw [Moulin.Engine.Toss.lawU_upper]
  exact PMF.pure_map ..
theorem step_fours {y r} (hy : ∀ d, y ≠ .coin .four d) (h : r ∈ (step K ρ k π y z).support) : r.2.1.fours = z.1.fours ∨
    ∃ c q held off j d, y = .reply c q held off ∧ (seenOf z.1)[c]? = some (j, d, some .four) ∧
      z.1.fours.lookup d.near = none ∧ r.2.1.fours = (d.near, z.2.1.2.getD 0) :: z.1.fours := by
  cases y with
  | pass c v =>
    rw [step] at h
    split at h
    · refine .inl (moves_fours ?_ ?_ (run_moves h)) <;> nofun
    · cases (PMF.mem_support_pure_iff _ _).1 h; exact .inl rfl
  | coin e d => refine .inl (moves_fours (fun d' q => ?_) ?_ (run_moves h)); exacts [by cases q; exact hy _ rfl, nofun]
  | reply c q held off =>
    obtain ⟨y, m, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    by_cases hi : ∀ a ∈ z.1.runs[c]?, a.wait = none
    · rw [answer_reply_idle ρ _ _ q held off hi, Moulin.Engine.lawU_pure, PMF.mem_support_pure_iff] at m
      subst m; exact .inl rfl
    push Not at hi
    obtain ⟨a, ha, hw⟩ := hi
    obtain ⟨⟨e, p⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
    rw [answer_reply ρ _ _ q held off ha hw] at m
    split_ifs at m
    swap
    · rw [Moulin.Engine.lawU_pure, PMF.mem_support_pure_iff] at m
      subst m; exact .inl rfl
    rw [Moulin.Engine.lawU_bind] at m
    obtain ⟨v, hv, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    dsimp only
    rw [(Moulin.Engine.Redraw.Keep.settle_state m).2]
    unfold Moulin.Engine.World.fourFor Moulin.Engine.World.four at hv
    split_ifs at hv with h4
    swap
    · rw [Moulin.Engine.lawU_pure, PMF.mem_support_pure_iff] at hv
      subst hv; exact .inl rfl
    split at hv
    · rw [Moulin.Engine.lawU_pure, PMF.mem_support_pure_iff] at hv
      subst hv; exact .inl rfl
    next hn =>
    rw [Moulin.Engine.lawU_map, law_named, PMF.pure_map, PMF.mem_support_pure_iff] at hv
    subst hv
    refine .inr ⟨c, q, held, off, a.party, a.dg, rfl, ?_, hn, rfl⟩
    rw [seenOf, List.getElem?_map, show z.1.runs[c]? = some a from ha, Option.map_some, hw, h4]; rfl
  | _ => refine .inl (moves_fours ?_ ?_ (run_moves h)) <;> nofun
theorem waits_four (hG : G.Ok) (h : Tame ρ w) (hs : (seenOf w)[c]? = some (j, d, some .four)) :
    (d.1.new \ G.C).Nonempty ∧ w.NearTagged .one d.near.rid ∧ (j ∈ d.1.new → (w.nearTag .four d.near j).isSome) ∧ j ∉ G.C ∧
      ∃ r ∈ d.1.to, d.1.new = G.on r := by
  have l := (h.echo hs).2.2.2 nofun
  have c4 := (h.echo hs).1
  obtain ⟨a, ha, rfl, rfl, q⟩ := Chain.seen_some hs
  obtain ⟨⟨e', p⟩, hw, rfl⟩ := Option.bind_eq_some_iff.1 q
  have m := List.mem_of_getElem? ha
  obtain ⟨left, -, -, ht, -, tag⟩ := h.waits a m _ p hw
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (ht rfl)
  have hn : a.dg.1.new = G.on r := by rw [Moulin.Engine.Task.new, hr]; rfl
  refine ⟨hn ▸ Moulin.Engine.honest_of_quorum hG subset_rfl ((h.sane.seat a m).1.1 r hr), (h.late a m l).near.of_near a.dg.near_rid_near.symm,
    fun hj => ?_, c4, r, hr, hn⟩
  rw [Moulin.Engine.World.nearTag_near]
  exact Moulin.Engine.World.nearTag_of_tag (tag .four rfl hj)
theorem Goes.nearTag (m : Goes F ρ k π w w') {e} (h : (w.nearTag e d j).isSome) : (w'.nearTag e d j).isSome := Moulin.Engine.World.nearTag_mono m.grows.tags.subset h
theorem Goes.ripe (m : Goes F ρ k π w w') (h : w.Ripe d) : w'.Ripe d := ⟨h.1, h.2.1.mono m.grows.tags.subset, h.2.2.mono m.grows.tags.subset⟩
theorem Goes.points (m : Goes F ρ k π w w') (t : Tame ρ w) (h : w.Ripe d) (s : Moulin.Engine.Crs G) : w'.points ρ s d = w.points ρ s d :=
  let ⟨_, m⟩ := m; points_stay t m h s
theorem Reached.count (hG : G.Ok) (h : Reached F ρ k π w) {l : List (Moulin.Engine.Digest G)} (hl : l.Nodup)
    (hr : ∀ d ∈ l, w.Ripe d ∧ d.near = d) : l.length ≤ G.R :=
  Moulin.Engine.ripe_le hG h.sane (h.counted (hybrid_shape _ _ _).1 (hybrid_shape _ _ _).2) hl hr

variable {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {S : Coiner G τ} {b : Base K × τ}
theorem host_still {x : Call F D} (h1 : ∀ y, x ≠ .inl (.move y)) (h2 : ∀ j t s, x ≠ .inl (.start j t s)) {r}
    (h : r ∈ (host name K ρ k π S x b).support) : r.2.1.1.1 = b.1.1.1 := by
  rcases x with (y | ⟨j, t, s⟩ | p | ⟨e, d, v⟩ | _ | s | s | m) | o
  · exact absurd rfl (h1 y)
  · exact absurd rfl (h2 j t s)
  · rw [host] at h
    cases e : b.1.2.2 p <;> rw [e] at h
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; rfl
    · cases (PMF.mem_support_pure_iff _ _).1 h; rfl
  · cases (PMF.mem_support_pure_iff _ _).1 h
    dsimp only
    split <;> rfl
  · cases (PMF.mem_support_pure_iff _ _).1 h; rfl
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; rfl
  · cases (PMF.mem_support_pure_iff _ _).1 h; rfl
  · obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; rfl
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; rfl
theorem host_move {y r} (h : r ∈ (host name K ρ k π S (.inl (.move y)) b).support) :
    (r.1, r.2.1.1) ∈ (step K ρ k π y b.1.1).support ∧ r.2.1.2 = b.1.2 ∧ r.2.2 = b.2 := by
  obtain ⟨_, a, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨a, rfl, rfl⟩
theorem host_start {t s r} (h : r ∈ (host name K ρ k π S (.inl (.start j t s)) b).support) :
    (r.1, r.2.1.1) ∈ (step K ρ k π (.start j t) b.1.1).support ∧ r.2.1.2 = b.1.2 ∧ r.2.2 = b.2 := by
  obtain ⟨_, a, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨a, rfl, rfl⟩
theorem host_look (b : Base K × τ) : host name K ρ k π S (.inl (.move .look)) b = .pure (seenOf b.1.1.1, b) := by
  rw [host, step_look, PMF.pure_map]
theorem host_goes {x r} (h : r ∈ (host name K ρ k π S x b).support) : Goes F ρ k π b.1.1.1 r.2.1.1.1 := by
  by_cases h1 : ∀ y, x ≠ .inl (.move y)
  swap
  · obtain ⟨y, rfl⟩ : ∃ y, x = .inl (.move y) := by simpa using h1
    exact step_goes (host_move h).1
  by_cases h2 : ∀ j t s, x ≠ .inl (.start j t s)
  swap
  · obtain ⟨j, t, s, rfl⟩ : ∃ j t s, x = .inl (.start j t s) := by simpa using h2
    exact step_goes (host_start h).1
  rw [host_still h1 h2 h]
  exact ⟨.look, .stay _ _⟩
def Spared (T : Coins G) : Prop := ∀ p : Moulin.Engine.Point G, p.2.1 = .four → T p = none
theorem host_spared {x r} (h : r ∈ (host name K ρ k π S x b).support) (e : Spared b.1.2.2) : Spared r.2.1.2.2 := by
  rcases x with (y | ⟨j, t, s⟩ | p | ⟨e, d, v⟩ | _ | s | s | m) | o
  · rw [(host_move h).2.1]; exact e
  · rw [(host_start h).2.1]; exact e
  · rw [host] at h
    cases q : b.1.2.2 p <;> rw [q] at h
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact e
    · cases (PMF.mem_support_pure_iff _ _).1 h; exact e
  · cases (PMF.mem_support_pure_iff _ _).1 h; assumption
  · cases (PMF.mem_support_pure_iff _ _).1 h; exact e
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact e
  · cases (PMF.mem_support_pure_iff _ _).1 h; exact e
  · obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    intro p hp
    dsimp only [peek]
    split
    · next q => exact (Function.update_of_ne (fun z => q.1 (by rw [z] at hp; exact hp)) _ _).trans (e p hp)
    · exact e p hp
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact e
end MoulinUnaided.Whole.CrsLayer.Fourth
