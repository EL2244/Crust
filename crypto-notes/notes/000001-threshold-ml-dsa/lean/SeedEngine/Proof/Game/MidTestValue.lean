import SeedEngine.Proof.Game.MidTestPass
import SeedEngine.Proof.Game.MidLink
import SeedEngine.Proof.Pads
/-! The value that a target keeps in Verdict, and what it keeps at a pass. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track} {u : G.Table}

theorem ends_eq {P : G.Program} {w : G.H} (hj : j ∈ insert w P.preparers) : P.ends w j = (insert w P.preparers).erase j := by
  unfold Program.ends
  split_ifs with c
  · rfl
  · obtain rfl : j = w := (mem_insert.1 hj).resolve_right c
    rw [erase_insert c]

theorem sum_split {A : Type} [AddCommMonoid A] (S C : Finset G.H) (f : G.H → A) :
    ∑ l ∈ S ∩ C, f l + ∑ l ∈ S \ C, f l = ∑ l ∈ S, f l := by
  rw [← sum_union (disjoint_sdiff_self_right.mono_left inter_subset_right), union_comm, sdiff_union_inter]

theorem live_world_eq (hs : Base X m Γ) (hk : m.1.known.isSome) (L : G.Live) (u u' : G.Table) {P : G.Program} :
    L.world (tbl m u P) = L.world (tbl m u' P) := by
  unfold Live.world
  rw [(tbl_streams hs hk u).1, (tbl_streams hs hk u).2, (tbl_streams hs hk u').1, (tbl_streams hs hk u').2]

theorem not_quiet {l : G.H} (hl : l ∈ G.corrupt) : ¬ Quiet (G := G) s(j, l) := fun q => q l (Sym2.mem_mk_right _ _) hl

theorem quiet_of {l : G.H} (hj : j ∉ G.corrupt) (hl : l ∉ G.corrupt) : Quiet (G := G) s(j, l) := fun a ha => by
  rcases Sym2.mem_iff.1 ha with rfl | rfl <;> assumption

namespace Ripe
variable (k : Ripe X M m Γ i n h B T) (ok : G.Ok) (hX : X.Ok M)
include k ok hX

theorem own_value (hm : Matches X m Γ u) {c : G.Rg} (hc : c ∈ X.rings h.P) :
    h.L.toward X (tbl m u h.P) i i c + m.1.toward h.P h.v i i c =
      ∑ a, (∑ U, (tbl m u h.P).blind h.rid U i c a) * ∑ s, h.P.tested c none (m.2.1.world h.rid B) h.v.seen a s +
        h.P.offsetTo T (m.1.table h.P) (pointsF m.2.1.F) h.v i c := by
  have sh := (k.good hX).shape
  have hP : B.req.prog = h.P := congrArg (·.prog) k.req
  obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.1 k.run.honest.2.1
  obtain ⟨ht, ht'⟩ := tbl_known hk u (P := h.P)
  have hi := k.run.honest.1
  have : Nonempty (Past G) := ⟨h⟩
  choose! N H a1 a2 a3 a4 using fun j (p : j ∈ h.P.preparers ∧ j ∉ G.corrupt) => k.holds hX p.1 p.2
  let D : G.H → G.World := fun j => if j ∈ G.corrupt then T.world (m.1.table h.P) h.rid (m.2.1.F.store.at (some j)) j
    else (H j).L.world (tbl m u h.P)
  let b : G.H → G.Sets → G.Tested → (G.ring c).Λ := fun j U =>
    if j ∈ G.corrupt then (m.1.table h.P).blind h.rid U i c else (tbl m u h.P).blind h.rid U i c
  have sp := k.inv.spread_of ok hX k.record k.track u D h.P.preparers fun j hj => by
    by_cases e : j ∈ G.corrupt
    · exact .inr ⟨ok.within e, m.2.1.F.store.at (some j), by rw [hP]; exact if_pos e, fun _ _ _ => rfl⟩
    · exact .inl ⟨N j, H j, a1 j ⟨hj, e⟩, congrArg View.rid (a2 j ⟨hj, e⟩),
        by rw [show (H j).P = h.P from congrArg (·.prog) (a3 j ⟨hj, e⟩)]; exact if_neg e⟩
  rw [hP] at sp
  have tot := sum_blinded ok sh sp.1 sp.2 subset_rfl c h.v.seen b (fun U => (tbl m u h.P).blind h.rid U i c) fun j _ U hU => by
    by_cases e : j ∈ G.corrupt
    · have : U ≠ G.plus := fun d => hU (d ▸ ok.within e)
      simp only [b, if_pos e, ht, ht', Table.mix, pick, if_neg this]
    · simp only [b, if_neg e]
  let pads : G.H → (G.ring c).Λ := fun j => ∑ l ∈ h.P.ends i j, signed j l ((tbl m u h.P).verdict h.v.now i s(j, l) c)
  let f : G.H → (G.ring c).Λ := fun j => (if j ∈ h.P.preparers then h.P.blinded c (some j) (D j) h.v.seen (b j) else 0) + pads j
  have each : ∀ l, l ∈ h.P.preparers → l ∉ G.corrupt → (H l).L.toward X (tbl m u h.P) i l c = f l := fun l hl hl' => by
    have v : (H l).L.view = h.v := a2 l ⟨hl, hl'⟩
    simp only [Live.toward, a3 l ⟨hl, hl'⟩, v, if_pos hc, f, pads, D, b, if_neg hl']
  have own : h.L.toward X (tbl m u h.P) i i c = f i := by
    by_cases p : i ∈ h.P.preparers
    · obtain ⟨-, e⟩ := k.inv.same_run hX (a1 i ⟨p, hi⟩) k.hist (congrArg View.rid (a2 i ⟨p, hi⟩))
      rw [← each i p hi, e]
    · simp only [Live.toward, if_pos hc, f, pads, if_neg p]
  have rest : m.1.toward h.P h.v i i c = ∑ l ∈ (h.P.preparers \ G.corrupt).erase i, f l := by
    unfold Sim.toward
    rw [Finset.sum_apply]
    refine sum_congr rfl fun l hl => ?_
    obtain ⟨ne, hl⟩ := mem_erase.1 hl
    obtain ⟨p, q⟩ := mem_sdiff.1 hl
    have hP' : (H l).P = h.P := congrArg (·.prog) (a3 l ⟨p, q⟩)
    have := (hm l _ _ (a1 l ⟨p, q⟩)).2.2 (by rw [hP']; exact p) (by rw [hP']; exact a4 l ⟨p, q⟩)
    rw [a2 l ⟨p, q⟩, hP'] at this
    have ti : i ∈ h.P.targets ∧ i ≠ l := ⟨k.run.honest.2.2.1, ne.symm⟩
    simp only [this, Option.map_some, Option.getD_some, if_pos ti, each l p q]
  have hE : insert i h.P.preparers \ G.corrupt = insert i ((h.P.preparers \ G.corrupt).erase i) := by
    ext a; simp only [mem_sdiff, mem_insert, mem_erase]
    by_cases e : a = i
    · simp [e, hi]
    · simp [e]
  rw [own, rest, ← sum_insert (notMem_erase _ _), ← hE, sum_add_distrib, ← tot]
  have s1 : ∑ j ∈ insert i h.P.preparers \ G.corrupt,
      (if j ∈ h.P.preparers then h.P.blinded c (some j) (D j) h.v.seen (b j) else 0) =
      ∑ j ∈ h.P.preparers \ G.corrupt, h.P.blinded c (some j) (D j) h.v.seen (b j) := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext a; simp only [mem_filter, mem_sdiff, mem_insert]; tauto
  have s2 : ∑ j ∈ insert i h.P.preparers \ G.corrupt, pads j = ∑ j ∈ insert i h.P.preparers \ G.corrupt,
      ∑ l ∈ h.P.ends i j ∩ G.corrupt, signed j l ((m.1.table h.P).verdict h.v.now i s(j, l) c) := by
    have z := Pad.sum_signed (insert i h.P.preparers \ G.corrupt) fun a => (tbl m u h.P).verdict h.v.now i a c
    rw [← add_zero (∑ j ∈ _, ∑ l ∈ _ ∩ _, _), ← z, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    simp only [pads]
    rw [← sum_split _ G.corrupt]
    congr 1
    · refine sum_congr rfl fun l hl => ?_
      simp only [ht, ht', Table.mix, if_neg (not_quiet (mem_inter.1 hl).2)]
    · refine sum_congr ?_ fun _ _ => rfl
      rw [ends_eq (mem_sdiff.1 hj).1]
      ext a; simp only [mem_sdiff, mem_erase]; tauto
  have s3 : ∑ l ∈ h.P.preparers ∩ G.corrupt, h.P.blinded c (some l) (D l) h.v.seen (b l) =
      ∑ l ∈ h.P.preparers ∩ G.corrupt, h.P.blinded c (some l) (T.world (m.1.table h.P) h.rid (pointsF m.2.1.F l) l) h.v.seen
        fun U => (m.1.table h.P).blind h.rid U i c := by
    refine sum_congr rfl fun l hl => ?_
    have e := (mem_inter.1 hl).2
    simp only [D, b, pointsF, if_pos e]
  rw [s1, s2, ← sum_split h.P.preparers G.corrupt, s3]
  unfold Program.offsetTo
  ring

theorem result_eq (hs : T.Sound (M h.P) h.P (m.1.table h.P) h.v (m.1.sums h.P T h.v)) (u : G.Table) :
    h.L.result (tbl m u h.P) i = passOut m i h B T := by
  have sh := (k.good hX).shape
  have hP : B.req.prog = h.P := congrArg (·.prog) k.req
  have sp := (k.inv.spread ok hX k.record k.track).1
  have lv := k.inv.live_holder k.hist k.record k.track u
  have tr := fun l (hl : l ∈ G.plus.1) => k.inv.track_holder k.record k.track hl 0
  have si := (k.inv.spread_of ok hX k.record k.track u (fun _ => h.L.world (tbl m u h.P)) {i} fun j hj =>
    .inl ⟨n, h, (Set.mem_singleton_iff.1 hj) ▸ k.hist, rfl, rfl⟩).1
  rw [hP] at sp lv tr si
  unfold passOut Record.result Live.result
  simp only [k.run_eq ok hX hs, show B.hand (m.2.1.F.streams B.req.prog h.rid) = (m.2.1.world h.rid B).toHand from rfl]
  simp only [hP]
  congr 1
  funext s o
  cases hu : h.P.out s o with
  | none => rfl
  | some w =>
    have o' := sh.outputs s o w hu
    simp only [Option.map_some]
    congr 2
    · have a := (wire_shares sp o'.1 (h.P.replies h.v.seen)).1
      rw [← G.plus.2] at a
      have e1 := a.eq_fill ((G.kind s).isSlot _) (Set.subset_univ _) (Set.mem_univ i)
      refine (((lv.1.near fun s c _ => by rw [lv.2.1]).wire o'.1 False.elim _).trans e1).trans ?_
      unfold Points.fill
      congr 1
      refine sum_congr rfl fun l hl => ?_
      congr 1
      have kp := k.kept_eq hu hl fun _ _ e => k.first_now ok hX hs e
      rw [kp.1, kp.2]
      exact (((tr l hl).1.near (tr l hl).2).wire o'.1 False.elim _).symm
    · split_ifs with e
      · exact congrArg some (wire_known si (Set.mem_singleton i) o'.1 (o'.2 i e) (h.P.replies h.v.seen))
      · rfl

end Ripe

end SeedEngine.Proof.Game
