import Graupel.Flat.Proof.Agree.Peers
/-! # Flat Graupel, from pads to sums: the masked share of w -/
noncomputable section
namespace Graupel.Flat.Agree.Ground
open Classical Finset Function Common
variable {E : Evaluator} {G : Ground E} {w : World E} {s : Record E} {j k : Party} {S S' : Story E} {n : ℕ} {t : Task}
  {L : ByParty Digest} {x : Place E}

section
variable (z : G.Next w s j S) (one : Masked.rank .w = S.rank) (l : G.Last w j S.x .w S.x.first)
include z one l
theorem Next.first_block : G.block (w.ask j S.t S.L S.x) S.x.streams = S.x.block := by
  have o := lead_mem z.good.mem
  by_cases d : Sums.lead G.C S.x.signers = j
  · rw [z.good.born.block]; exact congrArg (E.eval · _ _) d
  · obtain ⟨S', -, a, -⟩ := z.peer one.le (l _ (mem_erase.2 ⟨d, o⟩))
    obtain ⟨e, g⟩ := z.other a
    obtain ⟨-, -, -, -, b, c⟩ := g.same z.apart z.good e
    rw [← c, g.born.block, b]; rfl
theorem Next.first_own : S.x = G.member (G.first w j S.t S.L S.x) j := by
  simp only [member, first, z.first_block one l]; simp [World.ask]
theorem Next.first_peer (a : w.story k S.x.name = some S') : S'.x = G.member (G.first w j S.t S.L S.x) k := by
  obtain ⟨e, g⟩ := z.other a
  obtain ⟨-, -, b1, b2, b3, b4⟩ := g.same z.apart z.good e
  have d : k ≠ j := by
    rintro rfl
    have := (z.old _ a).rank; have := g.pos; simp only [Masked.rank] at one; omega
  obtain ⟨S'', q, a', -, -, -, u⟩ := z.peer one.le (l k (mem_erase.2 ⟨d, b1 ▸ g.mem⟩))
  obtain rfl := Option.some.inj (a.symm.trans a')
  simp only [member, first, z.first_block one l]
  simp only [World.ask, if_neg d, show w.sent .w S.x.first k = _ from u, Option.getD, ← e, ← b1, ← b2, ← b3, ← b4]
omit l in
theorem Next.unstaged : w.t.stage S.x.name = .new := by
  by_contra n
  obtain ⟨i, S₁, v⟩ := z.inv.boxed.begun _ n
  obtain ⟨a, g⟩ := z.other v
  have := (z.inv.boxed.staged _ _ _ v).full n j ((g.same z.apart z.good a).2.2.1 ▸ z.good.mem)
  exact z.fresh one (Next.ctx_w a ▸ this)
end
variable (z : G.Inv w) (a : G.Allows w (.fix n j t L x))
include z a
theorem next_fix (r) : G.Next w (w.log.note G.top G.table (.fix n j t L x) r) j (.start n t L x) := by
  have g := Record.grows_note a r
  refine ⟨z, fun _ e => ?_, fun _ => rfl, ⟨Nat.one_pos, update_self .., mem_insert_self .., (z.sound.born a).mono g,
    fun h => absurd h (show ¬ 2 ≤ 1 by decide), fun h => absurd h (show ¬ 3 ≤ 1 by decide),
    fun h => absurd h (show ¬ 4 ≤ 1 by decide)⟩, g, rfl, fun n' k t' L' d e => ?_⟩
  · cases (z.unborn a.2.2.2.1).symm.trans e
  · by_cases v : n' = n
    · subst v
      rcases a.1 with u | u <;> rw [u] at e
      · cases e
      · exact (update_self ..).trans e
    · exact (update_of_ne v ..).trans e
theorem agreed_fix (l : G.Last w j x .w x.first) : G.Agreed w t L := by
  have y := next_fix z a 0
  refine ⟨⟨j, y.good.born.mem⟩, fun k o => ?_⟩
  by_cases d : k = j
  · exact d ▸ (z.opened (a.1.imp_right fun u => ⟨_, u⟩)).1
  · obtain ⟨S', -, u, -⟩ := y.peer (m := .w) le_rfl (l k (mem_erase.2 ⟨d, a.2.1 ▸ o⟩))
    obtain ⟨e, g⟩ := y.other u
    obtain ⟨b, c, -⟩ := g.same y.apart y.good e
    have := Good.shown z u
    rwa [b, c] at this
/-- The position of the attempt is unused below, since the party binds one batch to its commitment. -/
theorem unused_fix (l : G.Last w j x .w x.first) : (w.base t L + x.name.2 / 7, x.name.2.position) ∉ w.t.used := fun u => by
  have y := next_fix z a 0
  obtain ⟨k, τ, S', e, st, b, v⟩ := z.boxed.used _ u
  obtain ⟨rfl, g⟩ := z.padded.good _ _ _ e
  obtain ⟨v1, v2⟩ := Prod.mk.inj v
  have h1 := a.2.2.1; have h2 := g.born.has
  simp only [Task.Has] at h1 h2
  obtain ⟨rfl, rfl⟩ := z.sealed.bases _ _ _ _ _ _ (agreed_fix z a l) b (by omega) (by omega) v1
  have same : x.name.2 = S'.x.name.2 := by
    have := congrArg Fin.val v2
    simp only [Attempt.position, Fin.val_ofNat] at this
    exact Fin.ext (by omega)
  obtain ⟨_, q⟩ := Option.isSome_iff_exists.1 ((z.boxed.staged _ _ _ e).full st j (g.born.signers ▸ y.good.born.mem))
  obtain ⟨τ, S'', -, e', r, c, -⟩ := z.padded.sent _ _ _ _ q
  obtain ⟨rfl, g'⟩ := z.padded.good _ _ _ e'
  have nm := g.name (m := .w) z.alive.1 g' g.pos r c
  obtain ⟨b1, b2, -⟩ := g.same z.alive.1 g' nm
  have lot := g'.lot
  rw [← b1, ← b2] at lot
  obtain rfl := z.one_lot (a.1.imp_right fun u => ⟨_, u⟩) (.inr ⟨_, lot⟩)
  have rid : x.name.1 = S''.x.name.1 := by
    rcases a.1 with u | u <;> rw [u] at lot
    exacts [(nomatch lot), (Lot.bound.inj lot).2.2.2]
  rw [← show x.name = S''.x.name from Prod.ext rid (nm ▸ same), z.unborn a.2.2.2.1] at e'
  cases e'
theorem kept_fix : G.Kept w (.fix n j t L x) := by
  refine ⟨?_, ?_⟩
  · have y := next_fix z a 0
    refine ⟨y.due (m := .w) rfl, fun l => ⟨z.agreed_block (agreed_fix z a l) (z.sound.born a), y.unstaged rfl, unused_fix z a l, ?_,
      a.2.1 ▸ y.good.born.enough, (y.first_block rfl l).symm ▸ y.good.born.passes, ?_⟩⟩
    · refine z.boxed.count.trans_lt (lt_of_lt_of_le (card_lt_card ⟨(filter_subset ..).trans (subset_insert ..), fun v => ?_⟩)
        a.2.2.2.2.1)
      exact (mem_filter.1 (v (mem_insert_self ..))).2 (y.unstaged rfl)
    · have := y.fits (m := .w) rfl l (fun k => G.onW k (G.member (G.first w j t L x) k))
        (congrArg (G.onW j) (y.first_own rfl l)) fun k S' u _ _ => congrArg (G.onW k) (y.first_peer rfl l u)
      exact (G.shown_eq (G.first w j t L x)).1 ▸ this
  rintro r w' ⟨p, b, c, hr, rfl, mv⟩ alive
  let S : Story E := .start n t L x
  have rank (m : Masked) : m.rank = S.rank ↔ m = .w := by cases m <;> simp [Masked.rank, S, Story.start]
  have y : G.Sends w (((G.noted w (.fix n j t L x) r).send j x .w x.first (G.onW j x) p).next j x.name (some S) b c) j S fun _ => p := by
    refine ⟨next_fix z a r, twice _ _ _ _, twice _ _ _ _, fun m c k => ?_, fun m c P k => ?_, 
      ⟨fun _ => id, fun h => absurd h (show ¬ 4 ≤ 1 by decide)⟩, rfl, rfl, rfl, rfl, ?_, rfl, rfl, fun n' => ?_⟩
    · simp only [rank]; exact World.send_sent S.ctx (G.val j S) .w ..
    · simp only [rank]; exact World.send_memo S.ctx .w (G.val j S .w) ..
    · by_cases l : G.Last w j x .w x.first
      exacts [(mv.1 l).1 ▸ rfl, (mv.2 l).1 ▸ rfl]
    · by_cases v : n' = n
      · subst v
        exact a.1.symm.imp (fun u => (update_self ..).trans u.symm) fun u => ⟨_, _, _, _, u, update_self ..⟩
      · exact .inl (update_of_ne v ..)
  refine y.inv' alive (z.sound.note a r) ?_
  by_cases l : G.Last w j x .w x.first
  swap; · exact y.quiet (mv.2 l).1 (mv.2 l).2 fun m h _ => by obtain rfl := (rank m).1 h; exact l
  obtain ⟨rfl, rfl⟩ := mv.1 l
  refine y.moved rfl nofun (fun k S' e => ?_) (.inr ⟨y.toNext.unstaged rfl, agreed_fix z a l, rfl⟩) (fun _ => .inl) _ rfl
    (cells_nodup _) fun u o => ?_
  · refine ⟨⟨?_, rfl, ?_⟩, y.ahead (m := .key) e Nat.one_lt_two⟩
    · rcases y.cases e with ⟨rfl, -, rfl⟩ | ⟨-, e⟩
      exacts [y.toNext.first_own rfl l, y.toNext.first_peer rfl l e]
    · obtain ⟨u, g⟩ := y.now e
      rw [(g.same y.toNext.apart y.good u).2.2.1]
      exact show G.Full _ .w (S'.ctx .w) _ from (Next.ctx_w u).symm ▸ y.full_last (m := .w) rfl l
  · obtain ⟨k, rfl⟩ := mem_cells o
    exact ⟨k, _, .w, rfl, rfl, l⟩
end Graupel.Flat.Agree.Ground
