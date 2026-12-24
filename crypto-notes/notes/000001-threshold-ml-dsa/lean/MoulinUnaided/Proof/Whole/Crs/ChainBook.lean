import MoulinUnaided.Proof.Whole.Crs.ChainKeep
open Common
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical Finset
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open MoulinUnaided.Whole.KeyStore.Chain (Sure sure_pure sure_bind sure_map sure_call sure_sample)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {ι X τ : Type} {D : Finset (Fin 256)} {ρ : Moulin.Engine.Rules G} {N : ℕ} {k : Supply D G} {u : Book G ι}
  {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {nb : ℕ} {h : (x : Tell F ι X) → τ → PMF (x.Reply × τ)} {world : τ → Moulin.Engine.World G}
  {wr : τ → Written} (H : Hosts ρ N k h world wr) {z : τ}
include H
theorem Hosts.wr_eq {x r} (hr : r ∈ (h x z).support) (hm : Plain x := by nofun) : wr r.2 = wr z := H.same x z hm r hr
theorem Hosts.calm {x r} (hr : r ∈ (h x z).support) (t : Tame ρ (world z)) (hx : ∀ y, x ≠ .move y := by nofun)
    (hs : ∀ j a s, x ≠ .start j a s := by nofun) : Tame ρ (world r.2) ∧ Level (world z) (world r.2) := H.still x z hx hs r hr t

theorem Hosts.look {P} (e : ∀ z', world z' = world z → wr z' = wr z → P (seenOf (world z)) z') : Sure h CrsLayer.look z P :=
  sure_call (x := Tell.move .look) fun r hr => by
    have := moves_look (H.move .look z r hr)
    rw [show r.1 = _ from (Prod.mk.inj this).1]
    exact e _ (congrArg Prod.snd this) (H.wr_eq hr)
theorem Hosts.moved (x : Moulin.Engine.Move (lower F ι X)) (hx : ∀ j t, x ≠ .start j t) (i : Inv ρ N k u (world z) (wr z)) :
    Sure (β := x.Reply) h (call (Tell.move x)) z fun _ z => Inv ρ N k u (world z) (wr z) :=
  sure_call (x := Tell.move x) fun r hr => by
    have := i.tame.moves hx (H.move x z r hr)
    rw [H.wr_eq hr]
    exact i.level this.1 this.2
theorem Hosts.kept (x : Tell F ι X) (hx : ∀ y, x ≠ .move y) (hm : Plain x) (i : Inv ρ N k u (world z) (wr z))
    (hs : ∀ j a s, x ≠ .start j a s := by nofun) :
    Sure h (call x) z fun _ z => Inv ρ N k u (world z) (wr z) :=
  sure_call fun r hr => by
    have := H.still x z hx hs r hr i.tame
    rw [H.same _ z hm r hr]
    exact i.level this.1 this.2
theorem Hosts.opens (hk : Keyed N k) (hG : G.Ok) (c : ℕ) (i : Inv ρ N k u (world z) (wr z)) :
    Sure h (CrsLayer.opens c u) z fun r z => Inv ρ N k r.2 (world z) (wr z) := by
  refine sure_bind (H.look fun z₁ e1 e2 => ?_)
  rw [← e1, ← e2] at i
  rw [← e1]
  split
  swap
  · exact sure_pure i
  next j d e hs =>
  dsimp only
  split
  · exact sure_pure i
  next hj =>
  replace hj := not_not.1 (not_or.1 hj).1
  split
  swap
  · exact sure_pure i
  next y hy =>
  have last (v : Book G ι) (l : List ℕ) (p : Prop) [Decidable p] (d' o) {z} (i : Inv ρ N k v (world z) (wr z)) : Sure h
      ((fun _ => (l, v)) <$> if p then call (Tell.last d' o) else pure ()) z fun r z => Inv ρ N k r.2 (world z) (wr z) := by
    refine sure_map ?_
    split
    exacts [H.kept (.last ..) nofun nofun i, sure_pure i]
  obtain ⟨-, ⟨v, hd, -⟩, hr⟩ := i.kept c _ y hy
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hr
  have e1 : (d.under e).1 = d.1 := by unfold Moulin.Engine.Digest.under; split; exacts [Moulin.Engine.Digest.fst_of_near d.near_near, rfl]
  simp only [hd, hr]
  by_cases key : (e ≠ .four ∧ (Moulin.Engine.honest (d.under e).1.old).head? = some j) ∧ e = .two ∧ (d.under e).1.to.isSome
  swap
  · have key' : ¬ (e = .two ∧ (Moulin.Engine.honest d.1.old).head? = some j ∧ d.1.to.isSome) := fun q =>
      key ⟨⟨by rw [q.1]; nofun, e1 ▸ q.2.1⟩, q.1, e1 ▸ q.2.2⟩
    simp only [if_neg key]
    split
    · next now =>
      refine sure_bind (sure_call fun a ha => last _ _ _ _ _ ?_)
      have := H.calm ha i.tame
      rw [H.wr_eq ha fun m q => by cases q; exact fun z => key ⟨now, z⟩]
      exact (i.opened hs hy hj key' fun q => absurd (e1 ▸ now.2) q).level this.1 this.2
    · exact sure_bind (sure_pure (last _ _ _ _ _ (i.opened hs hy hj key' fun _ => rfl)))
  simp only [if_pos key, if_pos key.1]
  obtain ⟨⟨-, hh⟩, rfl, ht⟩ := key
  rw [under_two] at hh ht ⊢
  rw [rest_eq (i.tame.two hs (mem_sdiff.1 (Moulin.Engine.mem_of_head_honest hh)).1).2.2.2]
  refine sure_bind (sure_call fun a ha => last _ _ _ _ _ ?_)
  have := H.calm ha i.tame
  exact (i.lead (y' := a.1) (x := (v 1).2) hG hk hs hy hh ht hr (H.grows _ _ a ha).1 (H.grows _ _ a ha).2
    fun l => H.writes ⟨_, .two, d, _, _, _, _, y⟩ _ ⟨rfl, ht⟩ l a ha).level this.1 this.2
theorem Inv.step (hk : Keyed N k) (hG : G.Ok) (draw) (x : Moulin.Engine.Act (upper F)) {z : τ} (i : Inv ρ N k u (world z) (wr z)) :
    Sure h (layer D name gate nb draw x u) z fun r z => Inv ρ N k r.2 (world z) (wr z) := by
  rcases x with ((y | s) | ⟨j, t⟩ | c | ⟨e, d⟩ | ⟨c, v⟩ | ⟨c, r, q, off⟩ | _) | p
  · exact sure_map (H.moved (.base (y, none)) nofun i)
  · exact sure_map (H.kept (.block s) nofun nofun i)
  · simp only [layer]
    split
    · exact sure_pure i
    next h0 =>
    split
    swap
    · exact sure_pure i
    next s hs =>
    refine sure_bind (H.look fun z₁ e1 e2 => sure_bind (sure_call (x := Tell.start j _ s) fun a ha => ?_))
    have e3 := (H.wr_eq ha).trans e2
    obtain e | ⟨hy, tame, b⟩ := i.tame.start (e1 ▸ H.start _ _ _ _ a ha)
    · rw [show a.1 = none from (Prod.mk.inj e).1]
      refine sure_pure ?_
      rw [show world a.2 = _ from (Prod.mk.inj e).2, e3]; exact i
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hy
    rw [show a.1 = some y from hy]
    refine sure_bind (sure_call (x := Tell.ring s) fun a₂ h2 => sure_bind (sure_call (x := Tell.ring _) fun a₃ h3 =>
      sure_bind (sure_sample fun o => sure_pure ?_)))
    have s2 := H.calm h2 tame
    have s3 := H.calm h3 s2.1
    rw [H.wr_eq h3, H.wr_eq h2, e3, show (seenOf (world z)).length = (world z).runs.length from
      List.length_map _]
    have src := i.source hk hs (at_ok b.task.1)
    exact (i.start (r := ⟨s, _, _, _⟩) tame b (by rw [at_old, at_to]) (fun q => h0 (.inr (.inr q))) src.1
      (fun f l => at_old t _ ▸ H.ring s _ _ (e3 ▸ src.2 f l) a₂ h2) o _).level s3.1 (s2.2.trans s3.2)
  · exact sure_map (H.moved (.audit c) nofun i)
  · exact sure_pure i
  · refine sure_bind (H.look fun z₁ e1 e2 => ?_)
    rw [← e1, ← e2] at i
    rw [← e1]
    split
    swap
    · exact sure_pure i
    next j d e hs =>
    split
    swap
    · exact sure_pure i
    refine sure_bind (sure_call (x := Tell.move (.pass c _)) fun a ha => sure_pure ?_)
    have m := H.move _ _ a ha
    have := i.tame.moves (x := .pass c _) nofun m
    rw [H.wr_eq ha]
    refine Inv.level ?_ this.1 this.2
    dsimp only
    split
    exacts [i.passed hs (moves_gate m ‹_› hs), i]
  · have go {u : Book G ι} {z} (i : Inv ρ N k u (world z) (wr z)) : Sure h (call (Tell.move (.reply c r q off)) >>=
        fun y : Moulin.Engine.Seen G => (fun z => ((y, z.1), z.2)) <$> opens c u) z fun r z => Inv ρ N k r.2 (world z) (wr z) :=
      sure_bind ((H.moved (.reply c r q off) nofun i).mono fun _ _ i => sure_map (H.opens hk hG c i))
    refine sure_bind (H.look fun z₁ e1 e2 => ?_)
    rw [← e1, ← e2] at i
    rw [← e1]
    have drop := sure_map (P := fun (r : (Moulin.Engine.Seen G × List ℕ) × Book G ι) z => Inv ρ N k r.2 (world z) (wr z))
      (f := fun _ => ((none, []), u)) (H.moved (.audit c) nofun i)
    split
    swap
    · exact go i
    next j d e hs =>
    split
    · exact drop
    split
    swap
    · exact go i
    split
    swap
    · exact drop
    next e _ x hx =>
    by_cases hp : u.notes.Passes (if e = .four then x.four else x.two) j e d r
    swap
    · rw [if_neg hp]; exact drop
    rw [if_pos hp]
    split
    swap
    · exact go i
    next uses =>
    have i' : Inv ρ N k (if e = .two then { u with totals := (c, ∑ i ∈ e.pieces d.1, piece (r.aux i)) :: u.totals } else u)
        (world z₁) (wr z₁) := by
      split
      · next h2 => subst h2; exact i.total hk hs hx (by simpa using hp) (uses.resolve_left nofun)
      · exact i
    refine sure_bind ((H.kept (.ask _) nofun nofun i').mono fun g _ i => ?_)
    exact sure_bind ((H.kept (.fix e d g) nofun nofun i).mono fun _ _ i => go i)
  · exact sure_map (H.look fun z₁ e1 e2 => by rw [e1, e2]; exact i)
  · exact sure_map (H.kept (.ask p) nofun nofun i)
end MoulinUnaided.Whole.CrsLayer.Chain
