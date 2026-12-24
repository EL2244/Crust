import SeedEngine.Proof.Game.MidPlain
import SeedEngine.Proof.Game.MidStartInv
/-! A party forms a name. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i : G.H} {x : G.Name} {priv : G.Priv} {y : G.Request} {rid : G.Dg}

namespace Start

theorem hashed (hs : Inv X M m Γ none) {r : G.Dg × Tape G} (hr : r ∈ (tape X (.hash (.name x)) m.2.2).support) (hb : ¬ r.2.bad) :
    Inv X M (m.1, m.2.1, r.2) Γ none ∧ r.2.tab (.name x) = some r.1 := by
  refine ⟨hs.hashes (call (Hash.name x)) r ?_ hb, ?_⟩
  · simp only [lift, via_call, lawWith_call]; exact hr
  · rw [(mem_tape_hash hr).1]
    simp only [update_self]

/-- The move of the MACs from `i` under the name `rid`. -/
def move (rid : G.Dg) (i : G.H) (δ : G.H → G.Mac) : G.Table :=
  { (Classical.arbitrary _ : G.Table) with
    blind := 0, pad := 0, verdict := 0, join := fun n j v => if n = rid ∧ j = i then δ v else 0 }

theorem tbl_shifted {k : G.Program → G.Table} (hk : m.1.known = some k) (u d : G.Table) (h1 : d.blind = 0) (h2 : d.pad = 0)
    (h3 : d.verdict = 0) {P : G.Program} : tbl m (shifted u d) P = { tbl m u P with
      join := fun n j v => if Quiet s(j, v) then u.join n j v + d.join n j v else (k P).join n j v } := by
  rw [(tbl_known hk _).1, (tbl_known hk _).1]
  simp only [Table.mix, glue, shifted, h1, h2, h3, add_zero, Pi.add_apply]

theorem tbl_join {k : G.Program → G.Table} (hk : m.1.known = some k) (u : G.Table) (n j v) {P : G.Program} :
    (tbl m u P).join n j v = if Quiet s(j, v) then u.join n j v else (k P).join n j v := by
  rw [(tbl_known hk _).1]; rfl

theorem keeps_shift {k : G.Program → G.Table} (hk : m.1.known = some k) (no : ∀ n h, Γ.hist i n = some h → h.rid ≠ rid) {u d : G.Table}
    (h1 : d.blind = 0) (h2 : d.pad = 0) (h3 : d.verdict = 0) (h4 : ∀ n j, ¬ (n = rid ∧ j = i) → d.join n j = 0)
    (hu : Matches X m Γ u) : Matches X m Γ (shifted u d) := fun j n h hh => by
  obtain ⟨a, b, c⟩ := hu j n h hh
  rw [tbl_shifted hk u d h1 h2 h3]
  refine ⟨fun T z hT hz => (a T z hT hz).trans ?_, b, c⟩
  have : d.join h.rid j = 0 := h4 _ _ fun e => no n h (e.2 ▸ hh) e.1
  funext w
  simp only [tbl_join hk, this, Pi.zero_apply, add_zero]

/-- The MACs in the protocol. -/
def sentBy (m : Mid G) (i : G.H) (y : G.Request) (rid : G.Dg) (u : G.Table) : G.H → G.Mac := fun v =>
  if v ∈ y.prog.targets ∧ v ≠ i then (tbl m u y.prog).join rid i v else 0

theorem macs_law (hm : ∃ u, Matches X m Γ u) (hk : m.1.known.isSome) (hi : i ∉ G.corrupt)
    (no : ∀ n h, Γ.hist i n = some h → h.rid ≠ rid) :
    (post X m Γ).map (sentBy m i y rid) = (unif (G.H → G.Mac)).map (macs m.1 i y rid) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  refine post_moves hm _ (move rid i) (fun δ u hu => ⟨keeps_shift hk no rfl rfl rfl (fun n j e => ?_) hu,
    keeps_shift hk no (by simp [back, move]) (by simp [back, move]) (by simp [back, move]) (fun n j e => ?_) hu⟩) _ fun u _ => ?_
  · funext v; simp [move, e]
  · funext v; simp [back, move, e]
  · have : (fun δ => sentBy m i y rid (shifted u (move rid i δ))) = macs m.1 i y rid ∘ fun δ => u.join rid i + δ := by
      funext δ v
      have q : Quiet s(i, v) ↔ v ∉ G.corrupt := by simp [Quiet, hi]
      unfold sentBy
      rw [tbl_shifted hk u (move rid i δ) rfl rfl rfl]
      simp only [macs, Function.comp, (tbl_known hk u).2, q, move, and_self, if_true, Pi.add_apply, ite_not]
    rw [this, ← PMF.map_comp]
    congr 1
    exact unif_map_add (u.join rid i)

variable {a : G.H → G.Mac}

theorem matches_after (hs : Inv X M m Γ none) (hf : y.Fits i (m.2.1.F.salt i) priv (addr m.2.1.F i) (m.2.1.F.stood i))
    (hb : Blank X M m Γ i x y rid (recordOf m.2.1.F x y rid) (trackOf m.1 y rid)) (u : G.Table) :
    Matches X (after M m i x priv y rid a) (Γ.set i (m.2.1.F.count i) (past m Γ i x priv y rid)) u ↔
      Matches X m Γ u ∧ sentBy m i y rid u = a := by
  have fr := free hs hf
  have t : tbl (after M m i x priv y rid a) u = tbl m u := rfl
  have ne : ∀ {j n h}, Γ.hist j n = some h → h.rid = rid → j ≠ i := fun {j n h} hh e c => by
    have := (hb.started j).1.2 ⟨n, h, hh, e⟩
    rw [c, hb.free.1] at this; cases this
  constructor
  · intro k
    refine ⟨fun j n h hh => ?_, ?_⟩
    · obtain ⟨k1, k2, k3⟩ := k j n h ((hist_set fr).2 (.inr hh))
      rw [t] at k1 k2 k3
      refine ⟨fun T z hT hz => ?_, fun hp B hB => ?_, k3⟩
      · by_cases e : h.rid = rid
        · refine k1 _ z ((after_tracks _).trans (if_pos e)) ?_
          rw [e, (hb.quiet j n h hh e).2.2.2] at hT; cases hT
          simp only [newT, update_of_ne (ne hh e)]; exact hz
        · exact k1 T z (((after_tracks _).trans (if_neg e)).trans hT) hz
      · by_cases e : h.rid = rid
        · intro z _ h1 h2
          rw [(hb.quiet j n h hh e).1] at h2; omega
        · exact k2 hp B (((after_records _).trans (if_neg e)).trans hB)
    · exact ((k i _ _ ((hist_set fr).2 (.inl ⟨rfl, rfl, rfl⟩))).1 _ a ((after_tracks _).trans (if_pos rfl))
        (by simp [newT])).symm
  · rintro ⟨k, e0⟩ j n h hh
    rw [t]
    rcases (hist_set fr).1 hh with ⟨rfl, rfl, rfl⟩ | hh
    · refine ⟨fun T z hT hz => ?_, fun _ B _ z _ h1 h2 => absurd (Nat.le_zero.1 h2) h1, fun _ c => absurd c (by simp [past])⟩
      cases ((after_tracks _).trans (if_pos rfl)).symm.trans hT
      simp only [newT, update_self, Option.some.injEq] at hz
      exact hz.symm.trans e0.symm
    · obtain ⟨k1, k2, k3⟩ := k j n h hh
      refine ⟨fun T z hT hz => ?_, fun hp B hB => ?_, k3⟩
      · rw [after_tracks] at hT
        split_ifs at hT with e
        · cases hT
          simp only [newT, update_of_ne (ne hh e)] at hz
          exact k1 _ z (e ▸ (hb.quiet j n h hh e).2.2.2) hz
        · exact k1 T z hT hz
      · rw [after_records] at hB
        split_ifs at hB with e
        · intro z _ h1 h2
          rw [(hb.quiet j n h hh e).1] at h2; omega
        · exact k2 hp B hB

theorem realRun_after :
    realRun (after M m i x priv y rid a) (Γ.set i (m.2.1.F.count i) (past m Γ i x priv y rid)) =
      put (realRun m Γ) i (m.2.1.F.count i) (.joining (live (Γ.mem i) m.2.1.F.store i priv y rid)) := by
  funext j n
  by_cases e : j = i ∧ n = m.2.1.F.count i
  · obtain ⟨rfl, rfl⟩ := e
    simp only [realRun, after, newS, Ghost.set, put_self, past]
  · simp only [realRun, after, newS, repin, newF, Ghost.set, put_ne _ _ e]

end Start
open Start
variable {n : ℕ}

theorem keeps_start (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ none) (x : G.Name) (priv : G.Priv) :
    Keeps X M (mid X M true (.start i x priv) m) := by
  by_cases hc : ∃ y, X.parse x = some y ∧ y.Fits i (m.2.1.F.salt i) priv (addr m.2.1.F i) (m.2.1.F.stood i)
  · obtain ⟨y, hy, hf⟩ := hc
    rw [mid_some hy hf]
    refine Keeps.bind _ fun r hr => ?_
    by_cases hb : r.2.bad
    · refine Keeps.of_bad fun o ho => ?_
      split_ifs at ho
      · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact hb
      · rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact hb
    · obtain ⟨hs', ht⟩ := hashed hs hr hb
      have hk := blank (priv := priv) hX hs' hy ht hf
      rw [if_pos ⟨hk.name.1, hk.free.1⟩]
      intro o ho _
      obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact ⟨_, inv_after hX hs' hy ht hf _⟩
  · rw [mid_none fun y hy hf => hc ⟨y, hy, hf⟩, repin_self hs]
    exact Keeps.pure fun _ => ⟨Γ, hs⟩

theorem links_start (ok : G.Ok) (hX : X.Ok M) (hs : Backed X M m Γ none) (x : G.Name) (priv : G.Priv) :
    Linked X M m Γ (fun u => realHost X (.start i x priv) (realOf m Γ u)) (mid X M true (.start i x priv) m) 0 := by
  obtain ⟨hs, hm⟩ := hs
  by_cases hc : ∃ y, X.parse x = some y ∧ y.Fits i (m.2.1.F.salt i) priv (addr m.2.1.F i) (m.2.1.F.stood i)
  · obtain ⟨y, hy, hf⟩ := hc
    rw [mid_some hy hf]
    refine Linked.congr_left hm (left' := fun u => (tape X (.hash (.name x)) m.2.2).bind fun r => .pure
      (some (r.1, sentBy m i y r.1 u), { (realOf m Γ u).1 with
        salt := update m.2.1.F.salt i none
        runs := put (realRun m Γ) i (m.2.1.F.count i) (.joining (live (Γ.mem i) m.2.1.F.store i priv y r.1)) }, r.2))
      (Linked.bind _ fun r hr => ?_) fun u _ => real_some hy (by rw [← addr_eq hs i] at hf; exact hf)
    by_cases hb : r.2.bad
    · refine Linked.of_bad fun o ho => .inl ?_
      split_ifs at ho
      · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact hb
      · rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact hb
    · obtain ⟨hs', ht⟩ := hashed hs hr hb
      have hk := blank (priv := priv) hX hs' hy ht hf
      obtain ⟨h1, h2, -⟩ := hs.base.salt i _ hf.2.1
      have no : ∀ n h, Γ.hist i n = some h → h.rid ≠ r.1 := fun n h hh e => by
        have := (hk.started i).1.2 ⟨n, h, hh, e⟩
        rw [hk.free.1] at this; cases this
      rw [if_pos ⟨hk.name.1, hk.free.1⟩]
      have e : ((unif (G.H → G.Mac)).map fun u => (some (r.1, macs m.1 i y r.1 u),
          after M (m.1, m.2.1, r.2) i x priv y r.1 (macs m.1 i y r.1 u))) =
          ((unif (G.H → G.Mac)).map (macs m.1 i y r.1)).bind fun a => PMF.pure ((some (r.1, a) : Option (G.Dg × (G.H → G.Mac))),
            after M (m.1, m.2.1, r.2) i x priv y r.1 a) := by
        rw [PMF.bind_map]; rfl
      rw [e]
      refine Linked.shows hm (sentBy m i y r.1) (macs_law hm h2 h1 no) (l := fun a u => .pure
        (some (r.1, a), { (realOf m Γ u).1 with
          salt := update m.2.1.F.salt i none
          runs := put (realRun m Γ) i (m.2.1.F.count i) (.joining (live (Γ.mem i) m.2.1.F.store i priv y r.1)) }, r.2))
        fun a ha => ⟨_, _, matches_after (m := (m.1, m.2.1, r.2)) (a := a) hs' hf hk, ?_⟩
      refine Linked.pure (ha.imp fun u hu => (matches_after (m := (m.1, m.2.1, r.2)) hs' hf hk u).2 hu) (inv_after hX hs' hy ht hf a)
        (fun _ => Iff.rfl) fun u _ => ?_
      simp only [realOf, realRun_after]
      rfl
  · rw [mid_none fun y hy hf => hc ⟨y, hy, hf⟩, repin_self hs]
    exact Linked.pure hm hs (fun _ => Iff.rfl) fun u _ =>
      real_none fun y hy hf => hc ⟨y, hy, by rw [← addr_eq hs i]; exact hf⟩

end SeedEngine.Proof.Game
