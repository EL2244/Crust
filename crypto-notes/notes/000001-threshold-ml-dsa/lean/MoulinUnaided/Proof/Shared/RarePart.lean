import MoulinUnaided.Proof.Shared.RareLive
open Common Shared.Gauss MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.CrsLayer.Fourth MoulinUnaided.Whole.CrsLayer.Fourth.Close MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace Shared.Circuit
namespace Stock
namespace Moulin
namespace Four
namespace On
namespace Strung
namespace Fourth
namespace Close
open Classical
open Finset hiding val
open scoped ENNReal
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (avg_sum val_ret val_draw val_bind')
open MoulinUnaided.Whole.LatticeCommit (Reply piece)
open MoulinUnaided.Whole.SeedLayer (place Taking start)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.KeyStore.Chain (Sure sure_pure sure_bind sure_map sure_call sure_sample look_cons)
open MoulinUnaided.Whole.CrsLayer.Chain (seenOf Tame tame_empty)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α : Type} {D : Finset (Fin 256)} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {K : Taking F α} {ρ : Moulin.Engine.Rules G}
  {k : Supply D G} {π : Moulin.Engine.Trapdoor (naming D G).N} {u : Book G (Slot G)} {z : Base K × Coins G} {w : Moulin.Engine.World G}

variable (ρ) in
structure _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.Tied (u : Book G (Slot G)) (w : Moulin.Engine.World G) : Prop where
  tame : Tame ρ w
  fours : ∀ d g, w.fours.lookup d = some g → (d.1.new \ G.C).Nonempty ∧ Full u.notes.opened d
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.Tied.book (h : Tied ρ u w) {v : Book G (Slot G)} (e : v.notes.sent = u.notes.sent) : Tied ρ v w :=
  ⟨h.tame, by rw [Notes.opened, e]; exact h.fours⟩
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.Tied.sent (h : Tied ρ u w) {v : Book G (Slot G)} {j e d l} (q : v.notes.sent = ((j, e, d), l) :: u.notes.sent) : Tied ρ v w :=
  ⟨h.tame, fun d g m => ⟨(h.fours d g m).1, opened_cons q ▸ (h.fours d g m).2.cons _⟩⟩
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.Tied.step (hG : G.Ok) {b : Ground K} (h : Tied ρ u b.1) {y r} (hc : ∀ d, y ≠ .coin .four d)
    (m : r ∈ (Fourth.step K ρ k π y b).support) (hf : ∀ c q held off j d, y = .reply c q held off →
      (seenOf b.1)[c]? = some (j, d, some .four) → Full u.notes.opened d.near) : Tied ρ u r.2.1 := by
  refine ⟨(step_goes m).tame h.tame, fun d g q => ?_⟩
  rcases step_fours hc m with e | ⟨c, q', held, off, j, d', e, hs, -, e'⟩
  · exact h.fours d g (e ▸ q)
  rw [e', look_cons] at q
  split_ifs at q with a
  · subst a; exact ⟨d'.near_fst.symm ▸ (waits_four hG h.tame hs).1, hf _ _ _ _ _ _ e hs⟩
  · exact h.fours d g q
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.sure_look {P} (e : P (seenOf z.1.1.1) z) : Sure (plainH name K ρ k π) MoulinUnaided.Whole.CrsLayer.look z P :=
  sure_call (x := MoulinUnaided.Whole.CrsLayer.Tell.move .look) fun r hr => by
    rw [plainH, host_look] at hr
    cases (PMF.mem_support_pure_iff _ _).1 hr
    exact e
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.sure_still (x : Land.Call F D) {P : Moulin.Engine.World G → Prop} (i : P z.1.1.1) (h1 : ∀ y, x ≠ .move y := by nofun)
    (h2 : ∀ j t s, x ≠ .start j t s := by nofun) : Sure (plainH name K ρ k π) (call x) z fun _ z => P z.1.1.1 :=
  sure_call fun r hr => by
    rw [host_still (fun y e => h1 y (Sum.inl.inj e)) (fun j t s e => h2 j t s (Sum.inl.inj e)) hr]; exact i
variable (hG : G.Ok)
include hG
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.sure_move (x : Moulin.Engine.Move (Fourth.Named F D)) (i : Tied ρ u z.1.1.1) (hc : ∀ d, x ≠ .coin .four d)
    (hf : ∀ c q held off j d, x = .reply c q held off → (seenOf z.1.1.1)[c]? = some (j, d, some .four) → Full u.notes.opened d.near) :
    Sure (β := x.Reply) (plainH name K ρ k π) (call (MoulinUnaided.Whole.CrsLayer.Tell.move x)) z fun _ z => Tied ρ u z.1.1.1 :=
  sure_call (x := MoulinUnaided.Whole.CrsLayer.Tell.move x) fun _ hr => i.step hG hc (host_move hr).1 hf
omit hG in
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.sure_opens (c : ℕ) (i : Tied ρ u z.1.1.1) : Sure (plainH name K ρ k π) (MoulinUnaided.Whole.CrsLayer.opens c u) z fun r z => Tied ρ r.2 z.1.1.1 := by
  refine sure_bind (sure_look ?_)
  split
  swap
  · exact sure_pure i
  next j d e hs =>
  dsimp only
  split
  · exact sure_pure i
  split
  swap
  · exact sure_pure i
  have last (v : Book G (Slot G)) (l : List ℕ) (p : Prop) [Decidable p] (d' o) {z : Base K × Coins G} {l'}
      (e2 : v.notes.sent = ((j, e, d.under e), l') :: u.notes.sent) (i : Tied ρ u z.1.1.1) : Sure (plainH name K ρ k π)
      ((fun _ => (l, v)) <$> if p then call (MoulinUnaided.Whole.CrsLayer.Tell.last d' o) else pure ()) z fun r z => Tied ρ r.2 z.1.1.1 := by
    refine sure_map ?_
    split
    exacts [sure_still (.last ..) (i.sent e2), sure_pure (i.sent e2)]
  split
  · split
    · exact sure_bind ((sure_still (.lead _) i).mono fun _ _ i => last _ _ _ _ _ rfl i)
    · exact sure_bind (sure_pure (last _ _ _ _ _ rfl i))
  · exact sure_bind (sure_pure (last _ _ _ _ _ rfl i))
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.sure_layer {gate : ℕ → ℕ} {nb : ℕ} (μ) (x : Moulin.Engine.Act (upper F)) (i : Tied ρ u z.1.1.1) :
    Sure (plainH name K ρ k π) (MoulinUnaided.Whole.CrsLayer.layer (X := Store D G) D name gate nb μ x u) z fun r z => Tied ρ r.2 z.1.1.1 := by
  rcases x with ((y | s) | ⟨j, t⟩ | c | ⟨e, d⟩ | ⟨c, v⟩ | ⟨c, r, held, off⟩ | _) | p
  · exact sure_map (sure_move hG (.base (y, none)) i nofun nofun)
  · exact sure_map (sure_still (.block s) i)
  · simp only [MoulinUnaided.Whole.CrsLayer.layer]
    split
    · exact sure_pure i
    split
    swap
    · exact sure_pure i
    next s hs =>
    refine sure_bind (sure_look (sure_bind (sure_call (x := Tell.start j _ s) fun a ha => ?_)))
    have i' := i.step (y := .start j _) hG nofun (host_start ha).1 nofun
    rcases a with ⟨_ | y, b⟩
    · exact sure_pure i'
    exact sure_bind ((sure_still (.ring s) i').mono fun _ _ i => sure_bind ((sure_still (.ring _) i).mono fun _ _ i =>
      sure_bind (sure_sample fun o => sure_pure (i.book rfl))))
  · exact sure_map (sure_move hG (.audit c) i nofun nofun)
  · exact sure_pure i
  · refine sure_bind (sure_look ?_)
    split
    swap
    · exact sure_pure i
    split
    swap
    · exact sure_pure i
    refine sure_bind ((sure_move hG (.pass c _) i nofun nofun).mono fun _ _ i => sure_pure ?_)
    dsimp only
    split
    exacts [i.book rfl, i]
  · have go {u : Book G (Slot G)} {z : Base K × Coins G} (i : Tied ρ u z.1.1.1)
        (h : ∀ j d, (seenOf z.1.1.1)[c]? = some (j, d, some .four) → Full u.notes.opened d.near) :
        Sure (plainH name K ρ k π) (call (MoulinUnaided.Whole.CrsLayer.Tell.move (.reply c r held off)) >>= fun y : Moulin.Engine.Seen G =>
          (fun z => ((y, z.1), z.2)) <$> MoulinUnaided.Whole.CrsLayer.opens c u) z fun r z => Tied ρ r.2 z.1.1.1 :=
      sure_bind ((sure_move hG (.reply c r held off) i nofun fun _ _ _ _ j d e => by cases e; exact h j d).mono
        fun _ _ i => sure_map (sure_opens c i))
    refine sure_bind (sure_look ?_)
    have drop := sure_map (P := fun (r : (Moulin.Engine.Seen G × List ℕ) × Book G (Slot G)) (z : Base K × Coins G) => Tied ρ r.2 z.1.1.1)
      (f := fun _ => ((none, []), u)) (sure_move (name := name) (k := k) (π := π) hG (.audit c) i nofun nofun)
    split
    swap
    · next h0 => exact go i fun j d e => absurd e (h0 j d _)
    next j d e hs =>
    split
    · exact drop
    split
    swap
    · next h0 => exact go i fun j d q => by cases hs.symm.trans q; exact absurd rfl (h0 _)
    split
    swap
    · exact drop
    next e _ x hx =>
    by_cases hp : u.notes.Passes (if e = .four then x.four else x.two) j e d r
    swap
    · rw [if_neg hp]; exact drop
    rw [if_pos hp]
    have full (j' d') (q : (seenOf z.1.1.1)[c]? = some (j', d', some .four)) : Full u.notes.opened d'.near := by
      cases hs.symm.trans q
      exact passes_full hp
    split
    swap
    · exact go i full
    refine sure_bind ((sure_still (P := (· = z.1.1.1)) (.ask _) rfl).mono fun v z₁ e1 => sure_bind
      ((sure_still (P := (· = z.1.1.1)) (.fix e d v) e1).mono fun _ z₂ e2 => ?_))
    rw [← e2] at i full
    split
    exacts [go (i.book rfl) full, go i full]
  · exact sure_map (sure_look i)
  · exact sure_map (sure_still (.ask p) i)
omit hG in
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.Tied.part (h : Tied ρ u w) {bad S} (e : Hit ρ bad S w) : ∃ x, HitAt ρ bad x u S w := by
  obtain ⟨d, hd⟩ := e
  obtain ⟨r, -, g, m, -⟩ := id hd
  obtain ⟨⟨i, hi⟩, full⟩ := h.fours d g m
  have := full i hi
  rw [Notes.opened, Moulin.Engine.Maj.Com.lookup_map, Option.isSome_map] at this
  obtain ⟨y, hy, q⟩ := List.lookup_isSome_iff.1 this
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun y => decide (y.1.2 = (Moulin.Engine.Echo.four, d)))).2 ⟨y, hy,
    (decide_eq_true (congrArg Prod.snd (eq_of_beq q)).symm : decide (y.1.2 = (Moulin.Engine.Echo.four, d)) = true)⟩)
  refine ⟨place (half d.1) y'.1.1, d, hd, ?_⟩
  rw [Book.closer, hy']; rfl
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.Close.run_parts {gate : ℕ → ℕ} {bad} (B : Prog (Moulin.Engine.Act (upper F)) MoulinUnaided.Whole.LatticeCommit.Reply α) (u z) (i : Tied ρ u z.1.1.1) :
    val (plainH name K ρ k π) (fun _ z => if Hit ρ bad (strs k) z.1.1.1 then 1 else 0)
      (B.serve (MoulinUnaided.Whole.CrsLayer.layer (X := Store D G) D name gate ρ.nb MoulinUnaided.Whole.CrsLayer.pledges) u) z ≤
    ∑ x, val (plainH name K ρ k π) (fun r z => if HitAt ρ bad x r.2 (strs k) z.1.1.1 then 1 else 0)
      (B.serve (MoulinUnaided.Whole.CrsLayer.layer (X := Store D G) D name gate ρ.nb MoulinUnaided.Whole.CrsLayer.pledges) u) z := by
  induction B generalizing u z with
  | ret a =>
    refine (val_ret ..).trans_le (le_of_le_of_eq ?_ (sum_congr rfl fun x _ => (val_ret _ _ (a, u) z).symm))
    split_ifs with e
    · obtain ⟨x, hx⟩ := i.part e
      exact (if_pos hx).ge.trans (single_le_sum (f := fun x => if HitAt ρ bad x u (strs k) z.1.1.1 then (1 : ℝ≥0∞) else 0)
        (fun _ _ => zero_le) (mem_univ x))
    · exact zero_le
  | draw q f ih =>
    refine (val_draw _ _ q _ z).trans_le (le_of_le_of_eq ?_ (sum_congr rfl fun x _ => (val_draw _ _ q _ z).symm))
    rw [← avg_sum]
    exact Tool.Hyb.avg_mono _ fun b => ih b u z i
  | ask y f ih =>
    refine (val_bind' _ _ (MoulinUnaided.Whole.CrsLayer.layer D name gate ρ.nb MoulinUnaided.Whole.CrsLayer.pledges y u) _ z).trans_le
      (le_of_le_of_eq ?_ (sum_congr rfl fun x _ => (val_bind' _ _ (MoulinUnaided.Whole.CrsLayer.layer D name gate ρ.nb MoulinUnaided.Whole.CrsLayer.pledges y u) _ z).symm))
    refine (Hop.avg_le_avg fun r hr => ih r.1.1 r.1.2 r.2 (sure_layer hG MoulinUnaided.Whole.CrsLayer.pledges y i r hr)).trans_eq ?_
    exact avg_sum _ _
end Close
theorem _root_.MoulinUnaided.Whole.CrsLayer.Fourth.parts : Parts := fun G F α D name gate K ρ k π A bad hG hρ => by
  unfold atPlain MoulinUnaided.Whole.SeedLayer.start
  rw [← Tool.Hyb.avg_sum]
  exact Tool.Hyb.avg_mono _ fun y => Close.run_parts hG _ _ _ ⟨Chain.tame_empty hρ, fun _ _ h => nomatch h⟩
end Fourth
end Strung
end On
end Four
end Moulin
end Stock
end Shared.Circuit
