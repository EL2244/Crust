import Graupel.Flat.Proof.Agree.Peers
/-! # Flat Graupel, from pads to sums: the lock and the masked share of z -/
noncomputable section
namespace Graupel.Flat.Agree.Ground
open Classical Finset Function Common
variable {E : Evaluator} {G : Ground E} {w : World E} {s : Record E} {j k : Party} {x : Place E} {m : Mark} {S S' : Story E}
  {h : Held}

theorem Good.views (g : G.Good s k S) (r : 4 ≤ S.rank) : S.m.response.view = S.m.lock.view := by
  obtain ⟨-, -, -, _, _, -, -, -, -, e, -⟩ := g.third r; exact e
theorem Closes.all (z : G.Inv w) {τ a} (c : G.Closes w τ h m a) (k S') (o : w.story k τ = some S') : G.Matches w k S' h := by
  have st := z.boxed.staged _ _ _ o
  rcases c.2 with ⟨e, -⟩ | ⟨_, e, -⟩ <;> rw [e] at st <;> exact st.1
namespace Next
variable (z : G.Next w s j S) (four : S.rank = 4)
include z four
/-- The input of the pad on z fixes the view of R2. -/
theorem second (g : G.Good s k S') (n : S'.x.name = S.x.name) (r : 4 ≤ S'.rank) (e : S'.m.response = S.m.response) :
    S'.second.view = S.second.view :=
  (g.same_third z.apart z.good n r four.ge ((g.views r).symm.trans ((congrArg _ e).trans (z.good.views four.ge)))).1
theorem last_response (l : G.Last w j S.x .lock S.m.lock) : G.Last w j S.x .response S.m.response := fun k o => by
  obtain ⟨S', -, a, b, c, -⟩ := z.peer (m := .lock) four.ge (l k o)
  obtain ⟨n, g⟩ := z.other a
  rw [← (g.same_third z.apart z.good n b four.ge (congrArg _ c)).2.2]
  exact z.inv.padded.did _ _ _ .response a b
variable (own : S.x = G.member h j) (all : ∀ k S', w.story k S.x.name = some S' → G.Matches w k S' h)
include own all
theorem fits_lock (l : G.Last w j S.x .lock S.m.lock) : G.Fits w j S.x .lock S.m.lock (G.onLock j S.x S.m) (G.locked h S.m) := by
  have := z.fits (m := .lock) four.symm l (fun k => G.onLock k (G.member h k) S.m) (congrArg (G.onLock j · S.m) own)
    fun k S' o b d => congrArg₂ (G.onLock k) (all k S' o).1
      ((z.other o).2.same_lock z.apart z.good (z.other o).1 b four.ge d).1
  have one (k) (i : k ∈ h.x.signers \ G.C) (n) :
      (E.products G.table (G.block h.x h.α) h.x.k k S.m.pick.2 S.m.report S.m.value n).2 =
        (E.products G.table S.x.block S.x.k j S.m.pick.2 S.m.report S.m.value n).2 := by
    obtain ⟨S', g, b1, b2, b3⟩ := z.each (m := .lock) four.symm l own all i
    obtain ⟨d, -, f⟩ := g.same_lock z.apart z.good (by rw [b1, own]; rfl) b2 four.ge b3
    rw [← f n, b1, d]; rfl
  rw [G.locked_eq h S.m fun k i n => (one k i n).trans (one _ (lead_mem i) n).symm,
    show h.x.signers = S.x.signers by rw [own]; rfl]
  exact this
theorem fits_response (y : h.y = (G.shown h.x h.α).2) (l : G.Last w j S.x .response S.m.response) :
    G.Fits w j S.x .response S.m.response (G.onZ j S.x S.m) (G.answered h S.m) := by
  have := z.fits (m := .response) four.symm l (fun k => G.onZ k (G.member h k) S.m) (congrArg (G.onZ j · S.m) own)
    fun k S' o b d => by
      obtain ⟨n, g⟩ := z.other o
      have e : S'.m.pick = S.m.pick := (g.third b).2.2.1.trans ((g.same_second z.apart z.good n (le_of_lt b) (by omega)
        (z.second four g n b d)).2.2.trans (z.good.third four.ge).2.2.1.symm)
      rw [val, (all k S' o).1]
      unfold onZ
      rw [e, show S'.m.response = S.m.response from d]
  rw [G.answered_eq h S.m y, show h.x.signers = S.x.signers by rw [own]; rfl]
  exact this
end Next

theorem kept_close (z : G.Inv w) (a : G.Allows w (.close j x m)) : G.Kept w (.close j x m) := by
  obtain ⟨first, second, d, vs, hv, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := id a
  obtain ⟨S₀, u, ph⟩ := z.story a1 nofun
  obtain ⟨three, rfl, rfl, rfl, e1, e2, e3⟩ := Story.of_told ph
  let S := S₀.closes m
  have v : G.Ext S₀ S := ⟨by rw [three]; rfl, rfl, rfl, rfl, rfl, fun m h => by
    cases m <;> first | simp [Masked.rank, three] at h; done | exact ⟨rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, by omega⟩
  have next : G.Next w (w.log.put j S₀.x.name .over) j S :=
    z.next u v (Record.grows_note a 0) rfl rfl fun g => ⟨Nat.succ_pos 3, g.lot, g.named, g.born, fun _ => g.first (by omega),
      fun _ => g.second three.ge, fun _ => ⟨e1.symm, e2.symm, e3.symm, d, hv, a2, a3, a4, ⟨vs, a5, a6⟩, a7, a8, a9, a10.2, a11, a12⟩⟩
  refine ⟨⟨next.due (m := .lock) rfl, next.due (m := .response) rfl, next.last_response rfl, fun l => ?_⟩, ?_⟩
  · suffices ∃ h, G.Closes w S₀.x.name h m (G.Last w j S₀.x .lock m.lock) by
      obtain ⟨h, c⟩ := this
      have mt := c.all z j S₀ u
      exact ⟨h, c, next.fits_lock rfl mt.1 (c.all z), next.fits_response rfl mt.1 (c.all z) mt.2.1 l⟩
    have st := z.boxed.staged _ _ _ u
    have str {h} (mt : G.Matches w j S₀ h) : m.streams = h.α := by rw [a3, mt.1]; rfl
    rcases e : w.t.stage S₀.x.name with _ | h | ⟨h, μ, W⟩ | ⟨h, μ, r, o⟩ | _ <;> rw [e] at st
    · exact (st (next.full_w (m := .response) le_rfl l (by decide : 1 < 4) :)).elim
    · exact (st.2 (by omega) (next.full (m := .response) (m' := .key) le_rfl l (by decide : 2 < 4) (by decide) fun k S' g n b d =>
        (g.same_second next.apart next.good n (le_of_lt b) (by decide : 3 ≤ 4) (next.second rfl g n b d)).1.1 :)).elim
    · obtain ⟨mt, -, rfl, rfl, f⟩ := st
      obtain ⟨_, -, b1, -, b2⟩ := ((z.padded.good _ _ _ u).2.second three.ge).2.1
      refine ⟨h, str mt, .inr ⟨S₀.W, e1 ▸ e, e2 ▸ b1, fun l' => f three.ge ?_, e1 ▸ e2 ▸ e3 ▸ b2⟩⟩
      exact (next.full (m := .lock) (m' := .value) le_rfl l' (by decide : 3 < 4) (by decide) fun k S' g n b d =>
        (g.same_lock next.apart next.good n b le_rfl d).2.1 :)
    · obtain ⟨mt, -, rfl, rfl, rfl⟩ := st
      exact ⟨h, str mt, .inl ⟨e1 ▸ e2 ▸ e3 ▸ e, a8⟩⟩
    · have := st.1; omega
  rintro q w' ⟨p, p', b, l', hr, rfl, mv⟩ alive
  rw [u] at alive ⊢
  have y : G.Sends w ((({ G.noted w (.close j S₀.x m) q with closed := (j, S₀.x.signers, m) :: w.closed } : World E).send j S₀.x
      .lock m.lock (G.onLock j S₀.x m) p).send j S₀.x .response m.response (G.onZ j S₀.x m) p' |>.next j S₀.x.name (some S) b l')
      j S fun m => if m = .lock then p else p' := by
    refine ⟨next, twice _ _ _ _, twice _ _ _ _, fun m c k => ?_, fun m c P k => ?_,
      ⟨List.subset_cons_self .., fun _ => List.mem_cons_self⟩, rfl, rfl, rfl, rfl, ?_, rfl, rfl, fun _ => .inl rfl⟩
    · refine (World.send_sent S.ctx (G.val j S) .response ..).trans
        ((congrArg (ite _ _) (World.send_sent S.ctx (G.val j S) .lock ..)).trans ?_)
      cases m <;> simp [Masked.rank, S, Story.closes, noted]
    · refine (World.send_memo S.ctx .response (G.val j S .response) ..).trans
        ((congrArg (ite _ _) (World.send_memo S.ctx .lock (G.val j S .lock) ..)).trans ?_)
      cases m <;> simp [Masked.rank, S, Story.closes, noted]
    · by_cases l : G.Last w j S₀.x .response m.response
      exacts [let ⟨_, _, e, _⟩ := mv.1 l; e ▸ rfl, (mv.2 l).1 ▸ rfl]
  refine y.inv' alive (z.sound.note a q) ?_
  by_cases l : G.Last w j S₀.x .response m.response
  swap; · exact y.quiet (mv.2 l).1 (mv.2 l).2 fun m h h' => absurd (h.ge.trans h') (show ¬ 4 ≤ 3 by decide)
  obtain ⟨h, c, rfl, rfl⟩ := mv.1 l
  refine y.moved rfl nofun (fun k S' o => ⟨(y.loud (m := .response) rfl l o).1, (y.rematched u (c.all z) o).2.2⟩) (.inl rfl)
    (fun m' o => ?_) _ (List.append_assoc ..).symm ?_ fun _ o => ?_
  · by_cases l' : G.Last w j S₀.x .lock m.lock
    swap; · exact .inl (by simpa [World.next, l'] using o)
    refine (List.mem_cons.1 (show m' ∈ m :: w.t.closed by simpa [World.next, l'] using o)).symm.imp_right ?_
    rintro rfl k i
    by_cases d : k = j
    · exact d ▸ List.mem_cons_self
    obtain ⟨S', -, b1, b2, b3, -⟩ := next.peer (m := .lock) le_rfl (l' k (mem_erase.2 ⟨d, (mem_insert.1 i).resolve_left d⟩))
    obtain ⟨n, g⟩ := next.other b1
    have := z.padded.closed _ _ _ b1 b2
    rw [(g.same next.apart next.good n).2.2.1, (g.same_lock next.apart next.good n b2 le_rfl b3).1] at this
    exact List.mem_cons_of_mem _ this
  · refine (cells_nodup _).append (by split_ifs; exacts [cells_nodup _, .nil]) fun _ o o' => ?_
    split_ifs at o'
    · obtain ⟨_, rfl⟩ := mem_cells o
      obtain ⟨_, e⟩ := mem_cells o'
      cases e
    · cases o'
  · rcases List.mem_append.1 o with o | o
    · obtain ⟨k, rfl⟩ := mem_cells o
      exact ⟨k, _, .response, rfl, rfl, l⟩
    · split_ifs at o with l'
      · obtain ⟨k, rfl⟩ := mem_cells o
        exact ⟨k, _, .lock, rfl, rfl, l'⟩
      · cases o
end Graupel.Flat.Agree.Ground
