import Graupel.Flat.Proof.Agree.Peers
/-! # Flat Graupel, from pads to sums: the shares of the gate key and of v -/
noncomputable section
namespace Graupel.Flat.Agree.Ground
open Classical Finset Function Common
variable {E : Evaluator} {G : Ground E} {w : World E} {j : Party} {x : Place E} {c : Context}

theorem kept_opens {msg W} (z : G.Inv w) (a : G.Allows w (.opens j x c msg W)) : G.Kept w (.opens j x c msg W) := by
  obtain ⟨S₀, u, ph⟩ := z.story a.1 nofun
  obtain ⟨one, rfl⟩ := Story.of_fixed ph
  let S := S₀.opens c (G.mu msg) W
  have rank (m : Masked) : m.rank = S.rank ↔ m = .key := by cases m <;> simp [Masked.rank, S, Story.opens]
  have v : G.Ext S₀ S := ⟨by rw [one]; rfl, rfl, rfl, rfl, rfl, fun m h => by
    cases m <;> first | simp [Masked.rank, one] at h; done | exact ⟨rfl, fun _ => rfl⟩, by omega, by omega, by omega⟩
  have next (r) : G.Next w (w.log.note G.top G.table (.opens j S₀.x c msg W) r) j S :=
    z.next u v (Record.grows_note a r) rfl rfl fun g => ⟨Nat.two_pos, g.lot, g.named, g.born, fun _ => ⟨a.2.1, a.2.2.1, a.2.2.2⟩,
      fun h => absurd h (show ¬ 3 ≤ 2 by decide), fun h => absurd h (show ¬ 4 ≤ 2 by decide)⟩
  have all {h} (e : w.t.stage S₀.x.name = .fixed h) (k S') (o : w.story k S₀.x.name = some S') : G.Matches w k S' h :=
    (show G.Staged w k S' (.fixed h) from e ▸ z.boxed.staged _ _ _ o).1
  refine ⟨⟨(next 0).due (m := .key) rfl, fun l => ?_⟩, ?_⟩
  · have st := z.boxed.staged _ _ _ u
    rcases e : w.t.stage S₀.x.name with _ | h | _ | _ | _ <;> rw [e] at st
    · exact (st ((next 0).full_w (m := .key) le_rfl l Nat.one_lt_two :)).elim
    · refine ⟨h, rfl, ?_⟩
      have := (next 0).fits (m := .key) rfl l (fun k => G.onKey k (G.member h k) c) (congrArg (G.onKey j · c) st.1.1)
        fun k S' o _ b => congrArg₂ (G.onKey k) (all e k S' o).1 b
      rw [G.keyed_eq, show h.x.signers = S₀.x.signers by rw [st.1.1]; rfl]; exact this
    exacts [by have := st.2.1; omega, by have := st.2.1; omega, by have := st.1; omega]
  rintro r w' ⟨p, b, l', hr, rfl, mv⟩ alive
  rw [u] at alive ⊢
  have y : G.Sends w (((G.noted w (.opens j S₀.x c msg W) r).send j S₀.x .key c (G.onKey j S₀.x c) p).next j S₀.x.name
      (some S) b l') j S fun _ => p := by
    refine ⟨next r, twice _ _ _ _, twice _ _ _ _, fun m c k => ?_, fun m c P k => ?_,
      ⟨fun _ => id, fun h => absurd h (show ¬ 4 ≤ 2 by decide)⟩, rfl, rfl, rfl, rfl, ?_, rfl, rfl, fun _ => .inl rfl⟩
    · simp only [rank]; exact World.send_sent S.ctx (G.val j S) .key ..
    · simp only [rank]; exact World.send_memo S.ctx .key (G.val j S .key) ..
    · by_cases l : G.Last w j S₀.x .key c
      exacts [let ⟨_, _, e, _⟩ := mv.1 l; e ▸ rfl, (mv.2 l).1 ▸ rfl]
  refine y.inv' alive (z.sound.note a r) ?_
  by_cases l : G.Last w j S₀.x .key c
  swap; · exact y.quiet (mv.2 l).1 (mv.2 l).2 fun m h _ => by obtain rfl := (rank m).1 h; exact l
  obtain ⟨h, e, rfl, rfl⟩ := mv.1 l
  refine y.moved rfl nofun (fun k S' o => ?_) (.inl rfl) (fun _ => .inl) _ rfl (cells_nodup _) fun _ o => ?_
  · obtain ⟨b1, b2⟩ := y.loud (m := .key) rfl l o
    obtain ⟨n, g⟩ := y.now o
    obtain ⟨-, b3, b4⟩ := g.same_first y.toNext.apart y.good n b1 le_rfl (congrArg _ b2)
    exact ⟨y.rematched u (all e) o, b1, b3.symm, b4.symm, y.ahead (m := .value) o (Nat.lt_succ_self 2)⟩
  · obtain ⟨k, rfl⟩ := mem_cells o
    exact ⟨k, _, .key, rfl, rfl, l⟩

theorem kept_tell {r o} (z : G.Inv w) (a : G.Allows w (.tell j x c r o)) : G.Kept w (.tell j x c r o) := by
  obtain ⟨first, μ, W, rs, a1, a2, a3, a4, a5, a6, a7⟩ := id a
  obtain ⟨S₀, u, ph⟩ := z.story a1 nofun
  obtain ⟨two, rfl, rfl, rfl, rfl⟩ := Story.of_opened ph
  let S := S₀.tells c r o
  have rank (m : Masked) : m.rank = S.rank ↔ m = .value := by cases m <;> simp [Masked.rank, S, Story.tells]
  have v : G.Ext S₀ S := ⟨by rw [two]; rfl, rfl, rfl, rfl, rfl, fun m h => by
    cases m <;> first | simp [Masked.rank, two] at h; done | exact ⟨rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl⟩, by omega, by omega⟩
  have note (y) : w.log.note G.top G.table (.tell j S₀.x c r o) y = w.log.put j S₀.x.name S.phase := by
    simp only [Record.note, a1]; rfl
  have next : G.Next w (w.log.put j S₀.x.name S.phase) j S :=
    z.next u v (note 0 ▸ Record.grows_note a 0) rfl rfl fun g => ⟨Nat.succ_pos 2, g.lot, g.named, g.born, fun _ => g.first two.ge,
      fun _ => ⟨a5, ⟨rs, a2, a3, a4, a7⟩, a6⟩, fun h => absurd h (show ¬ 4 ≤ 3 by decide)⟩
  have all {h μ W} (e : w.t.stage S₀.x.name = .opened h μ W) (k S') (o : w.story k S₀.x.name = some S') : G.Matches w k S' h :=
    (show G.Staged w k S' (.opened h μ W) from e ▸ z.boxed.staged _ _ _ o).1
  refine ⟨⟨next.due (m := .value) rfl, fun l => ?_⟩, ?_⟩
  · have st := z.boxed.staged _ _ _ u
    rcases e : w.t.stage S₀.x.name with _ | h | ⟨h, μ, W⟩ | _ | _ <;> rw [e] at st
    · exact (st (next.full_w (m := .value) le_rfl l (by decide : 1 < 3) :)).elim
    · exact (st.2 two.ge (next.full (m := .value) (m' := .key) le_rfl l (Nat.lt_succ_self 2) (by decide) fun k S' g n b d =>
        (g.same_second next.apart next.good n b le_rfl (congrArg _ d)).1.1 :)).elim
    · obtain ⟨mt, -, rfl, rfl, -⟩ := st
      refine ⟨h, _, _, rfl, a3, a7, ?_⟩
      have := next.fits (m := .value) rfl l (fun k => G.onValue k (G.member h k) c o) (congrArg (G.onValue j · c o) mt.1)
        fun k S' o b d => by
          obtain ⟨n, g⟩ := next.other o
          rw [val, (all e k S' o).1, show S'.second = c from d, (g.same_second next.apart next.good n b le_rfl (congrArg _ d)).2.2]
          rfl
      have one (k) (i : k ∈ h.x.signers \ G.C) : E.value k G.table.toTable (G.block h.x h.α) h.x.k o.2 =
          E.value j G.table.toTable S.x.block S.x.k S.o.2 := by
        obtain ⟨S', g, b1, b2, b3⟩ := next.each (m := .value) rfl l mt.1 (all e) i
        have n : S'.x.name = S.x.name := by rw [b1, show S.x = _ from mt.1]; rfl
        rw [← g.same_value next.apart next.good b2 le_rfl b3, b1,
          (g.same_second next.apart next.good n b2 le_rfl (congrArg _ b3)).2.2]
        rfl
      rw [G.told_eq h c o fun k i => (one k i).trans (one _ (lead_mem i)).symm,
        show h.x.signers = S₀.x.signers by rw [mt.1]; rfl]
      exact this
    exacts [by have := st.2.1; omega, by have := st.1; omega]
  rintro q w' ⟨p, b, l', hr, rfl, mv⟩ alive
  rw [u] at alive ⊢
  have y : G.Sends w (((G.noted w (.tell j S₀.x c r o) q).send j S₀.x .value c (G.onValue j S₀.x c o) p).next j S₀.x.name
      (some S) b l') j S fun _ => p := by
    rw [noted, note]
    refine ⟨next, twice _ _ _ _, twice _ _ _ _, fun m c k => ?_, fun m c P k => ?_,
      ⟨fun _ => id, fun h => absurd h (show ¬ 4 ≤ 3 by decide)⟩, rfl, rfl, rfl, rfl, ?_, rfl, rfl, fun _ => .inl rfl⟩
    · simp only [rank]; exact World.send_sent S.ctx (G.val j S) .value ..
    · simp only [rank]; exact World.send_memo S.ctx .value (G.val j S .value) ..
    · by_cases l : G.Last w j S₀.x .value c
      exacts [let ⟨_, _, _, _, e, _⟩ := mv.1 l; e ▸ rfl, (mv.2 l).1 ▸ rfl]
  refine y.inv' alive (z.sound.note a q) ?_
  by_cases l : G.Last w j S₀.x .value c
  swap; · exact y.quiet (mv.2 l).1 (mv.2 l).2 fun m h _ => by obtain rfl := (rank m).1 h; exact l
  obtain ⟨h, μ, W, e, rfl, rfl⟩ := mv.1 l
  refine y.moved rfl nofun (fun k S' o => ?_) (.inl rfl) (fun _ => .inl) _ rfl (cells_nodup _) fun _ o => ?_
  · obtain ⟨b1, b2⟩ := y.loud (m := .value) rfl l o
    obtain ⟨n, g⟩ := y.now o
    obtain ⟨⟨-, b3, -⟩, b4, b5⟩ := g.same_second y.toNext.apart y.good n b1 le_rfl (congrArg _ b2)
    have st : G.Staged w j S₀ (.opened h μ W) := e ▸ z.boxed.staged _ _ _ u
    exact ⟨y.rematched u (all e) o, b1, st.2.2.1.trans b3.symm, b4.symm, b5.symm⟩
  · obtain ⟨k, rfl⟩ := mem_cells o
    exact ⟨k, _, .value, rfl, rfl, l⟩
end Graupel.Flat.Agree.Ground
