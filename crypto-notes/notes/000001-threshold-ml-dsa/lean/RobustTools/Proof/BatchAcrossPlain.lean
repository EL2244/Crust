import RobustTools.Proof.BatchAcrossFacts
/-! Steps of the wider engine that pass on to the engine, or that only read. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
variable {X : G.Profile} {M : G.Program → G.Matching} {m : Mid G} {Γ : Ghost G} {i j : G.H} {n : ℕ} {h : Past G} {B : G.Record}
  {T : G.Track} {P : G.Program} {rid : G.Dg}
variable {y₀ : G.Entry} {a : Aux G}

theorem linked_state {β γ : Type} {left : G.Table → PMF (β × G.Real × Tape G)} {right : PMF (β × Mid G)} {δ : ℝ≥0∞}
    (k : Linked X M m Γ left right δ) (f : β → G.Real × Tape G → γ) (f' : β → Mid G → γ)
    (e : ∀ b m' Γ' u, Inv X M m' Γ' none → f b (realOf m' Γ' u) = f' b m') :
    Linked X M m Γ (fun u => (left u).map fun r => (f r.1 r.2, r.2)) (right.map fun r => (f' r.1 r.2, r.2)) δ := fun φ ψ p q w => by
  simp only [mean_map]
  exact k (fun b s => φ (f b s) s) (fun b m' => ψ (f' b m') m') (fun _ _ => p _ _) (fun _ _ => q _ _) fun b m' Γ' hb => by
    simp only [e b m' Γ' _ hb.1]; exact w _ _ _ hb

theorem bind_congr_support {β γ : Type} {p : PMF β} {f g : β → PMF γ} (e : ∀ b ∈ p.support, f b = g b) : p.bind f = p.bind g :=
  ext_mean fun φ => by rw [mean_bind, mean_bind]; exact mean_congr _ fun b hb => by rw [e b hb]

theorem shadow_eq {c : Plus G} (hc : ∀ P rid, c ≠ .spoil P rid) : shadow y₀ X M c m a =
    (lawWith (inner X M true) (plusMid y₀ X M c (m.1, a)) m.2).map fun r => ((r.1.1, r.1.2.2), r.1.2.1, r.2) := by
  cases c <;> first | rfl | exact absurd rfl (hc _ _)

theorem shadow_map {c : Plus G} (hc : ∀ P rid, c ≠ .spoil P rid) {β : Type} {p : Plays G (β × G.Sim)} (f : β → G.Sim → c.Ans)
    (e : plusMid y₀ X M c (m.1, a) = (fun r => (f r.1 r.2, r.2, a)) <$> p) :
    shadow y₀ X M c m a = (onInner X M p m.2).map fun r => ((f r.1 r.2.1, a), r.2) := by
  rw [shadow_eq hc, e, lawWith_map, onInner, PMF.map_comp, PMF.map_comp]; rfl

theorem shadow_pure {c : Plus G} (hc : ∀ P rid, c ≠ .spoil P rid) {b : c.Ans} {a' : Aux G}
    (e : plusMid y₀ X M c (m.1, a) = pure (b, m.1, a')) : shadow y₀ X M c m a = .pure ((b, a'), m) := by
  rw [shadow_eq hc, e, lawWith_pure, PMF.pure_map]

theorem shadow_hash (z : G.Hash) : shadow y₀ X M (.hash z) m a = (mid X M true (.hash z) m).map fun r => ((r.1, a), r.2) :=
  shadow_map (c := .hash z) nofun (p := front₀ X M (.hash z) m.1) (fun b _ => b) rfl
theorem shadow_fix (k) : shadow y₀ X M (.fix k) m a = (mid X M true (.fix k) m).map fun r => ((r.1, a), r.2) :=
  shadow_map (c := .fix k) nofun (p := front₀ X M (.fix k) m.1) (fun b _ => b) rfl
theorem shadow_draw (i : G.H) : shadow y₀ X M (.draw i) m a = (mid X M true (.draw i) m).map fun r => ((r.1, a), r.2) :=
  shadow_map (c := .draw i) nofun (p := front₀ X M (.draw i) m.1) (fun b _ => b) rfl
theorem shadow_result (i : G.H) (n : ℕ) :
    shadow y₀ X M (.result i n) m a = (mid X M true (.result i n) m).map fun r => ((r.1, a), r.2) :=
  shadow_map (c := .result i n) nofun (p := front₀ X M (.result i n) m.1) (fun b _ => b) rfl

/-- A start that the functionality takes gives the number of the newest salt. -/
theorem start_count (x : G.Name) (priv : G.Priv) (F : G.Func) : Common.Leaves
    (fun r => ∀ rid n, r.1 = some (rid, n) → n = F.count i ∧ (X.parse x).isSome) (user X (.start i x priv) F) := by
  rw [user]
  split
  · exact fun _ _ e => nomatch e
  · next y hy =>
    split
    · intro rid
      show ∀ _ _, Prod.fst (ite _ _ _) = _ → _
      split
      · intro _ _ e; cases e; exact ⟨rfl, by rw [hy]; rfl⟩
      · exact fun _ _ e => nomatch e
    · exact fun _ _ e => nomatch e

theorem shadow_start (x : G.Name) (priv : G.Priv) : shadow y₀ X M (.start i x priv) m a = (mid X M true (.start i x priv) m).map
    fun r => ((r.1.bind fun o => (X.parse x).map fun y => (m.2.1.F.count i, y, o.1), a), r.2) := by
  have e : plusMid y₀ X M (.start i x priv) (m.1, a) = usr (.start i x priv) >>= fun o => match o, X.parse x with
      | some (rid, n), some y => (fun r => (some (n, y, rid), r.2, a)) <$> plain (Setting.simulator X M (.started i n x rid) m.1)
      | _, _ => pure (none, m.1, a) := by
    show (plusFront y₀ X M (.start i x priv) (m.1, a)).via (fun d => (call (Sum.inl d) : Plays G _)) = _
    rw [plusFront, via_bind, via_call]
    refine congrArg _ (funext fun o => ?_)
    rcases o with _ | ⟨rid, n⟩
    · rfl
    · cases X.parse x with
      | none => rfl
      | some y =>
        show Prog.via _ (_ <$> _) = _
        rw [via_map, acts_via]
  rw [shadow_eq (c := .start i x priv) nofun, e, mid_start, lawWith_seq, PMF.map_bind, PMF.map_bind]
  refine bind_congr_support fun r hr => ?_
  rcases r with ⟨_ | ⟨rid, n⟩, w⟩
  · simp only [lawWith_pure, PMF.pure_map]; rfl
  · have : n = m.2.1.F.count i ∧ (X.parse x).isSome := by
      obtain ⟨S, V, Tp⟩ := m
      rw [run_usr (c := .start i x priv) nofun] at hr
      obtain ⟨w', hw, e'⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact mem_lift_leaves (start_count x priv V.F) Tp w' hw rid n (congrArg Prod.fst e')
    obtain ⟨rfl, hy⟩ := this
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hy
    simp only [hy]
    rw [lawWith_map, onInner, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl

section Links
variable (sure : Sure X M) (hs : Backed X M m Γ none)
include sure hs

theorem links_base {c : Plus G} {d : G.Call} (f : Call.Ans G d → c.Ans) (k : Linked X M m Γ (fun u => realHost X d (realOf m Γ u))
      (mid X M true d m) 0) (l : ∀ u, leftOf y₀ X M c a (realOf m Γ u) = (realHost X d (realOf m Γ u)).map fun r => ((f r.1, a), r.2))
    (r : shadow y₀ X M c m a = (mid X M true d m).map fun r => ((f r.1, a), r.2)) :
    Linked X M m Γ (fun u => leftOf y₀ X M c a (realOf m Γ u)) (shadow y₀ X M c m a) 0 := by
  simp only [l, r]
  exact k.map fun b => (f b, a)

omit sure in
theorem links_read {c : Plus G} {b : c.Ans} {a' : Aux G} (r : shadow y₀ X M c m a = .pure ((b, a'), m))
    (l : ∀ u, Matches X m Γ u → plusReal y₀ X M c (realOf m Γ u, a) = .pure (b, realOf m Γ u, a')) :
    Linked X M m Γ (fun u => leftOf y₀ X M c a (realOf m Γ u)) (shadow y₀ X M c m a) 0 :=
  Plain.same hs.2 (b, a') m Γ (fun u hu => by rw [leftOf, l u hu, PMF.pure_map]) r hs.1 fun _ => Iff.rfl

theorem links_track (P : G.Program) (rid : G.Dg) :
    Linked X M m Γ (fun u => leftOf y₀ X M (.track P rid) a (realOf m Γ u)) (shadow y₀ X M (.track P rid) m a) 0 := by
  refine links_read hs (c := .track P rid) (shadow_pure (c := .track P rid) nofun rfl) fun u _ => ?_
  rw [plusReal, mirrors_real hs.1]
  by_cases ha : AllIn m.1.runs P rid
  · obtain ⟨B, T, k⟩ := here hs.1 ha
    rw [if_pos ha, if_pos ha, k.track_eq sure hs.1 u, k.track]; rfl
  · rw [if_neg ha, if_neg ha]

theorem links_spoil (P : G.Program) (rid : G.Dg) :
    Linked X M m Γ (fun u => leftOf y₀ X M (.spoil P rid) a (realOf m Γ u)) (shadow y₀ X M (.spoil P rid) m a) 0 := by
  by_cases ha : ¬ a.spoiled rid ∧ AllIn m.1.runs P rid
  · obtain ⟨B, T, k⟩ := here hs.1 ha.2
    refine links_read hs (c := .spoil P rid) (b := some (m.2.1.F.streams P rid, B.car, B.priv))
      (a' := { a with spoiled := fun n => a.spoiled n ∨ n = rid }) ?_ fun u _ => ?_
    · rw [shadow, if_pos ha, k.record]; rfl
    · rw [plusReal, mirrors_real hs.1, if_pos ha, k.carOf_eq sure hs.1, k.priv_eq sure hs.1,
        show (realOf m Γ u).1.table P = tbl m u P from rfl, (hs.1.base.tbl_streams (hs.1.known_of_record k.record) u).1]
  · refine links_read hs (c := .spoil P rid) (b := none) (a' := a) (by rw [shadow, if_neg ha]) fun u _ => ?_
    rw [plusReal, mirrors_real hs.1, if_neg ha]

theorem links_probe (hk : Kept X m a) (hb : ¬ Bad X m.2) (P : G.Program) (v : G.View) :
    Linked X M m Γ (fun u => leftOf y₀ X M (.probe i P v) a (realOf m Γ u)) (shadow y₀ X M (.probe i P v) m a) 0 := by
  refine links_read hs (c := .probe i P v) (shadow_pure (c := .probe i P v) nofun rfl) fun u _ => ?_
  rw [plusReal, mirrors_real hs.1]
  refine congrArg (fun ok : Prop => PMF.pure (ok, realOf m Γ u, ({ a with good := fun v' => a.good v' ∨ (ok ∧ v' = v) } : Aux G)))
    (propext (and_congr_right fun _ => and_congr_right fun ha => ?_))
  obtain ⟨B, T, k⟩ := here hs.1 ha
  have live {j n L} (e : (realOf m Γ u).1.runs j n = .live L) : ∃ h, Γ.hist j n = some h ∧ h.L = L ∧ m.1.runs j n = .live (copy L) := by
    obtain ⟨h, hh, rfl⟩ := living_hist (m := m) (Γ := Γ) (i := j) (n := n) (L := L) (by rw [show realRun m Γ j n = _ from e]; rfl)
    exact ⟨h, hh, rfl, by rw [← mirror_real hs.1, show realRun m Γ j n = _ from e]; rfl⟩
  constructor
  · rintro ⟨⟨n, L, e, rfl⟩, len, all, zero⟩
    obtain ⟨h, hh, rfl, hl⟩ := live e
    obtain rfl := k.same hs.1 hh rfl
    have oth : Others h.P.preparers i (m.1.told h.v.now) := fun l hl' => by
      obtain ⟨n', L', e', ev⟩ := all l (mem_of_mem_erase hl')
      obtain ⟨h', hh', rfl, hc⟩ := live e'
      obtain ⟨_, _, _, _, -, -, -, sent⟩ := Reply.live hs.1 hc
      have p := k.same hs.1 hh' (congrArg (·.rid) ev)
      obtain rfl : h' = _ := Option.some.inj (hh'.symm.trans ‹_›)
      exact (hs.1.told _ l).2 ⟨n', h', hh', p ▸ (mem_sdiff.1 (mem_of_mem_erase hl')).1,
        by rw [sent, p, show h'.v = h.v from ev, show h.v.len = _ from len], by rw [show h'.v = h.v from ev]⟩
    refine ⟨⟨n, _, hl, rfl⟩, len, oth, T, k.track, by_contra fun ns => ?_⟩
    obtain ⟨c, hc, t, nz⟩ := hs.1.caught sure.ok sure.profile hb hh ⟨len, oth⟩ k.record k.track ns
    exact nz (k.world_eq sure hs.1 hk.bare u ▸ zero c hc t)
  · rintro ⟨⟨n, c, hl, rfl⟩, len, oth, T', hT', so⟩
    obtain ⟨h, _, _, hh, -, -, hl', -⟩ := Reply.live hs.1 hl
    obtain rfl : c = copy h.L := by rw [hl] at hl'; cases hl'; rfl
    obtain rfl := k.same hs.1 hh rfl
    obtain rfl : T = T' := Option.some.inj (k.track.symm.trans hT')
    refine ⟨⟨n, h.L, Plain.realRun_live hh hl, rfl⟩, len, fun j hj => ?_, fun c hc t => ?_⟩
    · obtain ⟨n₁, h₁, a₁, b₁, -, d₁⟩ := hs.1.all_hold sure.profile hh ⟨len, oth⟩ (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).2
      obtain ⟨n₂, h₂, a₂, b₂, c₂, -⟩ := k.runs j hj
      obtain ⟨rfl, rfl⟩ := hs.1.same_run sure.profile a₁ a₂ ((congrArg (·.rid) b₁).trans b₂.symm)
      have st := (k.run hs.1 a₁ b₂).state
      have d := (k.good sure hs.1).shape.depth.trans (depth_le_last h.P)
      cases q : m.1.runs j n₁ with
      | live c' => exact ⟨n₁, h₁.L, Plain.realRun_live a₁ q, b₁⟩
      | joining c' => rw [q] at st; omega
      | _ => rw [q] at c₂; cases c₂
    · rw [show (realOf m Γ u).1.table h.P = tbl m u h.P from rfl, k.world_eq sure hs.1 hk.bare u]
      exact tested_zero sure.ok (k.good sure hs.1) (hs.1.whole sure.ok sure.profile hh ⟨len, oth⟩ k.record k.track) so c t
end Links

end RobustTools.Proof.Batch
