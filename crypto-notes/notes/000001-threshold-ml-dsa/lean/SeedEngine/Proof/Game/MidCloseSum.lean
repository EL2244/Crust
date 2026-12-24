import SeedEngine.Proof.Game.MidCloseMove
/-! The message that completes Verdict toward a corrupt target. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Close
variable {u : G.Table}

theorem split_sum {A : Type} [AddCommMonoid A] (s t : Finset G.H) (f : G.H → A) :
    ∑ x ∈ s ∩ t, f x + ∑ x ∈ s \ t, f x = ∑ x ∈ s, f x := by
  rw [← sum_union (disjoint_sdiff_inter s t).symm, union_comm, sdiff_union_inter]

/-- The worlds of the preparers: those of corrupt ones from known values, and those of honest ones from their runs. -/
def family (m : Mid G) (Γ : Ghost G) (h : Past G) (T : G.Track) (u : G.Table) (j : G.H) : G.World :=
  if j ∈ G.corrupt then T.world (m.1.table h.P) h.rid (m.2.1.F.store.at (some j)) j else (mate Γ h j).world (tbl m u h.P)

/-- The values of the tested wires. -/
def deltas (m : Mid G) (h : Past G) (B : G.Record) (c : G.Rg) (k : G.Tested) : (G.ring c).Λ :=
  ∑ s, h.P.tested c none (m.2.1.world h.rid B) h.v.seen k s

theorem mates (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (ho : Others h.P.preparers i (m.1.told h.v.now))
    (hj : j ∈ h.P.preparers \ G.corrupt) : ∃ n' h', Γ.hist j n' = some h' ∧ h'.v = h.v ∧ h'.L.req = h.L.req ∧
      mate Γ h j = h'.L ∧ (j ≠ i → h'.sent = h'.P.last + 1) := by
  by_cases e : j = i
  · subst e
    exact ⟨n, h, hh, rfl, rfl, mate_eq hX hs hh rfl, fun k => absurd rfl k⟩
  · obtain ⟨n', h', a, b, c, d, -⟩ := peer hX hs hh (ho j (mem_erase.2 ⟨e, hj⟩))
    exact ⟨n', h', a, b, c, mate_eq hX hs a (congrArg View.rid b), fun _ => d⟩

theorem family_sum (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h)
    (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T) (ho : Others h.P.preparers i (m.1.told h.v.now))
    (c : G.Rg) (b : G.H → G.Sets → G.Tested → (G.ring c).Λ) (b₀ : G.Sets → G.Tested → (G.ring c).Λ)
    (hb : ∀ j, ∀ U : G.Sets, j ∉ U.1 → b j U = b₀ U) :
    ∑ j ∈ h.P.preparers, h.P.blinded c (some j) (family m Γ h T u j) h.v.seen (b j) = ∑ k, (∑ U, b₀ U k) * deltas m h B c k := by
  obtain ⟨B', T', hB', -, hr⟩ := hs.run i n h hh
  obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
  have hq : B'.req = h.L.req := hr.record.2.1
  have sh : h.P.Shape X := by have := (hs.good hX hB).shape; rwa [hq] at this
  have sp := hs.spread_of ok hX hB hT u (family m Γ h T u) h.P.preparers fun j hj => by
    by_cases c : j ∈ G.corrupt
    · exact .inr ⟨ok.within c, m.2.1.F.store.at (some j), by rw [hq]; exact if_pos c, fun _ _ _ => rfl⟩
    · obtain ⟨n', h', a, b, e, d, -⟩ := mates hX hs hh ho (mem_sdiff.2 ⟨hj, c⟩)
      exact .inl ⟨n', h', a, congrArg View.rid b, by rw [family, if_neg c, d, Past.P, Past.P, e]⟩
  rw [hq] at sp
  exact sum_blinded ok sh sp.1 sp.2 subset_rfl c _ b b₀ fun j _ => hb j

theorem completes (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h)
    (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T) (hp : i ∈ h.P.preparers)
    (ho : Others h.P.preparers i (m.1.told h.v.now)) (hu : Matches X m Γ u) {w : G.H} (hw : w ∈ h.P.targets)
    (hw' : w ∈ G.corrupt) {c : G.Rg} (hc : c ∈ X.rings h.P) :
    h.L.toward X (tbl m u h.P) w i c = ∑ k, (∑ U, (tbl m u h.P).blind h.rid U w c k) * deltas m h B c k +
      h.P.offsetTo T (m.1.table h.P) (pointsF m.2.1.F) h.v w c - m.1.toward h.P h.v w i c := by
  obtain ⟨B', T', hB', -, hr⟩ := hs.run i n h hh
  obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
  have sh : h.P.Shape X := by have := (hs.good hX hB).shape; rwa [hr.record.2.1] at this
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hr.honest.2.1
  have tk := (tbl_known hk u (P := h.P)).2
  have hi : i ∈ h.P.preparers \ G.corrupt := mem_sdiff.2 ⟨hp, hr.honest.1⟩
  have others : m.1.toward h.P h.v w i c =
      ∑ l ∈ (h.P.preparers \ G.corrupt).erase i, (mate Γ h l).toward X (tbl m u h.P) w l c := by
    rw [Sim.toward, Finset.sum_apply]
    refine sum_congr rfl fun l hl => ?_
    obtain ⟨ne, hl⟩ := mem_erase.1 hl
    obtain ⟨n', h', a, b, d, e, f⟩ := mates hX hs hh ho hl
    have hP : h'.P = h.P := congrArg Request.prog d
    have := (hu l n' h' a).2.2 (hP ▸ (mem_sdiff.1 hl).1) (f ne)
    rw [b] at this
    rw [this, e]
    show (if w ∈ h'.P.targets ∧ w ≠ l then h'.L.toward X (tbl m u h'.P) w l else 0) c = _
    rw [if_pos ⟨hP ▸ hw, fun k => (mem_sdiff.1 hl).2 (k ▸ hw')⟩, hP]
  have each : ∀ l ∈ h.P.preparers \ G.corrupt, (mate Γ h l).toward X (tbl m u h.P) w l c =
      h.P.blinded c (some l) (family m Γ h T u l) h.v.seen (fun U => (tbl m u h.P).blind h.rid U w c) +
      (∑ l' ∈ h.P.ends w l ∩ G.corrupt, signed l l' ((m.1.table h.P).verdict h.v.now w s(l, l') c) +
        ∑ l' ∈ (h.P.preparers \ G.corrupt).erase l, signed l l' (u.verdict h.v.now w s(l, l') c)) := fun l hl => by
    obtain ⟨n', h', a, b, d, e, -⟩ := mates hX hs hh ho hl
    obtain ⟨l1, l2⟩ := mem_sdiff.1 hl
    have hv : h'.L.view = h.L.view := b
    rw [family, if_neg l2, e]
    simp only [Live.toward, d, hv, if_pos hc]
    rw [if_pos l1, ← split_sum (h.L.req.prog.ends w l) G.corrupt]
    have en : h.P.ends w l \ G.corrupt = (h.P.preparers \ G.corrupt).erase l := by
      rw [Program.ends, if_pos l1]
      ext x
      simp only [mem_sdiff, mem_erase, mem_insert]
      constructor
      · rintro ⟨⟨x1, rfl | x2⟩, x3⟩
        exacts [absurd hw' x3, ⟨x1, x2, x3⟩]
      · exact fun ⟨x1, x2, x3⟩ => ⟨⟨x1, .inr x2⟩, x3⟩
    rw [en]
    congr 2
    · refine sum_congr rfl fun x hx => ?_
      rw [tbl_verdict hk, if_neg fun q => q x (by simp) (mem_inter.1 hx).2, tk]
    · refine sum_congr rfl fun x hx => ?_
      rw [tbl_verdict hk, if_pos]
      intro y hy
      rcases Sym2.mem_iff.1 hy with rfl | rfl
      exacts [l2, (mem_sdiff.1 (mem_of_mem_erase hx)).2]
  have total := family_sum (u := u) ok hX hs hh hB hT ho c
    (fun j U => if j ∈ G.corrupt then (m.1.table h.P).blind h.rid U w c else (tbl m u h.P).blind h.rid U w c)
    (fun U => (tbl m u h.P).blind h.rid U w c) fun j U hU => by
      split_ifs with a
      · rw [tbl_blind hk, if_neg (by rintro rfl; exact hU (ok.within a)), tk]
      · rfl
  rw [← split_sum h.P.preparers G.corrupt] at total
  have t1 : ∑ j ∈ h.P.preparers ∩ G.corrupt, h.P.blinded c (some j) (family m Γ h T u j) h.v.seen
      (fun U => if j ∈ G.corrupt then (m.1.table h.P).blind h.rid U w c else (tbl m u h.P).blind h.rid U w c) =
      ∑ l ∈ h.P.preparers ∩ G.corrupt, h.P.blinded c (some l) (T.world (m.1.table h.P) h.v.rid (pointsF m.2.1.F l) l) h.v.seen
        fun U => (m.1.table h.P).blind h.v.rid U w c := sum_congr rfl fun l hl => by
    simp only [family, pointsF, if_pos (mem_inter.1 hl).2]
  have t2 : ∑ j ∈ h.P.preparers \ G.corrupt, h.P.blinded c (some j) (family m Γ h T u j) h.v.seen
      (fun U => if j ∈ G.corrupt then (m.1.table h.P).blind h.rid U w c else (tbl m u h.P).blind h.rid U w c) =
      ∑ j ∈ h.P.preparers \ G.corrupt, h.P.blinded c (some j) (family m Γ h T u j) h.v.seen
        fun U => (tbl m u h.P).blind h.rid U w c := sum_congr rfl fun l hl => by simp only [if_neg (mem_sdiff.1 hl).2]
  have all := sum_congr rfl each
  rw [← add_sum_erase _ _ hi, mate_eq hX hs hh rfl, ← others, sum_add_distrib, sum_add_distrib,
    Pad.sum_signed _ fun a => u.verdict h.v.now w a c] at all
  have ins : insert w h.P.preparers \ G.corrupt = h.P.preparers \ G.corrupt := by
    ext x
    simp only [mem_sdiff, mem_insert]
    exact ⟨fun ⟨a, b⟩ => ⟨a.resolve_left (by rintro rfl; exact b hw'), b⟩, fun ⟨a, b⟩ => ⟨.inr a, b⟩⟩
  rw [t1, t2] at total
  rw [Program.offsetTo, ins, ← total]
  linear_combination all

end Close
end SeedEngine.Proof.Game
