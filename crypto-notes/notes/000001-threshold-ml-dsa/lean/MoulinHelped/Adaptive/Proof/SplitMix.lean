import MoulinHelped.Adaptive.Proof.SplitMixBase
/-! # An inequality that holds in each family holds in the game -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open Common.Hop MoulinMajority
namespace MoulinHelped.Adaptive.Rift.Mix
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Tags
open MoulinHelped.Adaptive.Queue (stepAt restAt stepAt_eq stepAt_lost kind Kind Does answer_does due queue freed)
open scoped ENNReal
variable {G : Setup} {α β : Type} {g : Oracles} {i : Kin G} {bs : List (Seat G)} {used : List ℕ}

variable (g) in
/-- The left value is 0 after a loss or a miss, no value reads the shadows, and the inequality holds in each family. -/
structure Under (F F' : β × Queue.Stage G → ℝ≥0∞) : Prop where
  dead : ∀ r y, Dead y → F (r, y) = 0
  un : Unseen F
  un' : Unseen F'
  fam : ∀ r (i : Kin G) bs used, Fine g i → Line i.w i.ds i.s bs used →
    i.mean (fun z => F (r, stocked bs used z)) ≤ i.mean fun z => F' (r, stocked bs used z)
theorem Line.follows (L : Line i.w i.ds i.s bs used) {new} {i' : Kin G} (h : Follows new i i') {used' : List ℕ} (sub : used ⊆ used')
    (hn : ∀ y ∈ new, ∃ n ∈ used', ∃ b ∈ bs[n]?, b.j = y.1 ∧ b.no = y.2) : Line i'.w i'.ds i'.s bs used' := by
  refine ⟨fun b hb => ?_, L.apart, fun a ha => ?_⟩
  · rw [h.ds, h.w]; exact L.fits b hb
  · rcases h.runs a ha with ⟨x, hx, e1, e2⟩ | e
    · obtain ⟨n, hn, r⟩ := L.came x hx
      exact ⟨n, sub hn, e1 ▸ e2 ▸ r⟩
    · exact hn _ e
/-- A move after the commit point. -/
theorem late_le (laters : Laters') (frees : Frees) (hG : G.Ok) {F F' : β × Queue.Stage G → ℝ≥0∞} (U : Under g F F') (fine : Fine g i)
    (L : Line i.w i.ds i.s bs used) (y : OnlineMove G) (f : y.Reply → β) :
    let go (F : β × Queue.Stage G → ℝ≥0∞) (z : Z3 G) := avg (fixed g (Held.answer real pure y (stocked bs used z).2)) fun r => F (f r.1, z.1, r.2)
    i.mean (go F) ≤ i.mean (go F') := by
  intro go
  have D (n) := answer_does (g := g) (wide := fun _ => drawWideMask) (pad := State.padded) (h := (stocked bs used (i.at n)).2) y
  generalize kind y = k at D
  cases k with
  | plain y' f' =>
    have e (F : β × Queue.Stage G → ℝ≥0∞) : i.mean (go F) = i.mean (onMove g y' (f ∘ f') fun r => F (r.1, stocked bs used r.2)) :=
      mean_congr i fun n => (congrArg (avg · _) (D n)).trans (Up.mean_map ..)
    rw [e, e]
    exact laters G β g i y' _ _ _ hG fine ⟨fun r z br => U.dead _ _ (.inr br), fun r i' fi fo =>
      U.fam r i' bs used fi (L.follows fo (List.Subset.refl _) nofun)⟩
  | frees m r f' =>
    have dn (n) : due (stocked bs used (i.at n)).2 m = (if m ∈ used then none else bs[m]?).map fun b => (b.entry (i.at n).1).trim := by
      simp only [due, stocked, List.getElem?_map]
      split_ifs <;> rfl
    rcases hb : (if m ∈ used then none else bs[m]?) with _ | b
    · have e (F : β × Queue.Stage G → ℝ≥0∞) : i.mean (go F) = i.mean fun z => F (f (f' .quiet), stocked bs used z) := mean_congr i fun n => by
        refine (congrArg (avg · _) (D n)).trans ?_
        rw [dn, hb]; exact Up.mean_pure ..
      rw [e, e]; exact U.fam _ i bs used fine L
    have hm : m ∉ used := fun c => by rw [if_pos c] at hb; cases hb
    rw [if_neg hm] at hb
    obtain ⟨h1, h2, h3⟩ := L.fits b (List.mem_of_getElem? hb)
    have := frees G β g i b.no b.D b.j r (f ∘ f') (fun r => F (r.1, stocked bs (m :: used) r.2)) (fun r => F' (r.1, stocked bs (m :: used) r.2))
      hG fine h1 (L.fresh hm hb) h2 h3 ⟨fun r z br => U.dead _ _ (.inr br), fun r i' fi fo => U.fam r i' bs _ fi
        (L.follows fo (List.subset_cons_self ..) fun y hy => ⟨m, List.mem_cons_self, b, hb, by cases hy; exact ⟨rfl, rfl⟩⟩)⟩
    have e (F : β × Queue.Stage G → ℝ≥0∞) (n) : go F (i.at n) = avg (fixed g (State.enter real (entryOf b.D b.no b.j r (i.at n).1) (i.at n).2.1))
        fun y => F (f (f' y.1), stocked bs (m :: used) ((i.at n).1, y.2, false)) := by
      refine (congrArg (avg · _) (D n)).trans ?_
      rw [dn, if_neg hm, hb, Option.map_some, Option.elim, Up.mean_map, rehead_trim, enter_trim]
      rfl
    exact (mean_congr i (e F)).trans_le (this.trans_eq (mean_congr i (e F')).symm)
  | idle r =>
    have e {F : β × Queue.Stage G → ℝ≥0∞} (un : Unseen F) : i.mean (go F) = i.mean fun z => F (f r, stocked bs used z) := mean_congr i fun n =>
      (Up.mean_congr _ fun v hv => by obtain ⟨u, rfl⟩ := D n v hv; exact un ..).trans (Up.mean_const ..)
    rw [e U.un, e U.un']; exact U.fam _ i bs used fine L
/-- A move before the commit point keeps the family. -/
theorem moved (hG : G.Ok) (fine : Fine g i) {w' : World G} (h : i.w.Goes i.s.takes w')
    (W : Well { w' with committed := (virt i.w i.s).committed } g i.s i.ds) : Fine g { i with w := w' } ∧
      ∀ n, Kin.at { i with w := w' } n = ({ w' with committed := (i.at n).1.committed }, (i.at n).2) := by
  obtain ⟨g', -, e⟩ := (Tags.stays G g i.s i.s i.Γ i.w w' i.ds hG fine.good (by rwa [← virt_passed h.passed] at W) h.passed h.parted).1 ⟨rfl, .inl rfl⟩
  have cs : crowds i.s w' i.ds = i.cs := crowds_alike h.passed
  refine ⟨⟨⟨g', ?_, ?_, fine.weighed.mass⟩, ?_⟩, fun n => ?_⟩
  · exact (congrArg (Logged i.s) cs).mpr fine.logged
  · intro n n' k; exact fine.weighed.keys n n' (cs ▸ k)
  · intro C hC; exact fine.told C (cs ▸ hC)
  · simp only [Kin.at, member, ideal, (e n).1, (e n).2, shift_congr h.passed, Gap.world, h.passed]
theorem takes_at (i : Kin G) (n : Noise G) : (i.at n).2.1.takes = i.s.takes :=
  (takes_lift _ (fun _ => []) (ideal i.s i.Γ i.w i.ds n).2.1).trans (takes_lift _ id i.s)
theorem ids_at (i : Kin G) (n : Noise G) : (i.at n).1.committed.map (·.1) = i.w.committed.map (·.1) := (world_rids ..).trans (world_rids ..)
theorem turn_le (laters : Laters') (frees : Frees) (passes : Passes') (hG : G.Ok) (x : Move G) {F F' : x.Reply × Queue.Stage G → ℝ≥0∞}
    (U : Under g F F') (fine : Fine g i) (L : Line i.w i.ds i.s bs used) :
    i.mean (fun z => avg (turn g x (stocked bs used z)) F) ≤ i.mean fun z => avg (turn g x (stocked bs used z)) F' := by
  have good := fine.good
  let go (F : x.Reply × Queue.Stage G → ℝ≥0∞) (y : MoveOutcome x) (z : Z3 G) :=
    avg (restAt g (fun _ => drawWideMask) State.padded World.ideal z.1 (stocked bs used z).2 (y.put z.1.committed)) F
  have e (F) : i.mean (fun z => avg (turn g x (stocked bs used z)) F) = avg (i.w.ahead i.s.takes x) fun y => i.mean (go F y) := by
    refine Eq.trans (mean_congr i fun n => ?_) (mean_comm i _ (go F))
    refine (congrArg (avg · F) (stepAt_eq _ x (i.at n).1 (stocked bs used (i.at n)).2)).trans ((Up.mean_bind ..).trans ?_)
    rw [show (stocked bs used (i.at n)).2.s.takes = i.s.takes from takes_at i n]
    exact (congrArg (avg · _) ((MoulinHelped.Adaptive.parts G).2 i.w i.s.takes x (i.at n).1.committed)).trans (Up.mean_map ..)
  rw [e, e]
  refine Up.mean_mono _ fun y hy => ?_
  have sane : i.w.Sane Task.plan := sane_passed good.well.sane (world_rids _ i.w).symm
  have owes : i.w.Owes i.ds := owes_passed good.well.owes (world_rids _ i.w).symm
  have front := (fronts_holds G i.w i.s.takes x hG sane).2 y hy
  have front' := (fronts_holds G (virt i.w i.s) i.s.takes x hG good.well.sane).2 (y.put (virt i.w i.s).committed) (by
    rw [show virt i.w i.s = { i.w with committed := (virt i.w i.s).committed } from rfl, (MoulinHelped.Adaptive.parts G).2]
    exact (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩)
  have kept := (kept_holds G g hG).2 _ _ _ good.well
  cases y with
  | said r w' =>
    obtain ⟨fi, e⟩ := moved hG fine front.2.1 (kept.1 _ front'.1 front'.2.1)
    have := U.fam r { i with w := w' } bs used fi ⟨fun b hb => ⟨(L.fits b hb).1, (L.fits b hb).2.1, front.2.1.entered _ _ (L.fits b hb).2.2⟩,
      L.apart, L.came⟩
    have m (F : x.Reply × Queue.Stage G → ℝ≥0∞) : i.mean (go F (.said r w')) = Kin.mean { i with w := w' } fun z => F (r, stocked bs used z) :=
      congrArg (avg (unif (Noise G))) (funext fun n => by rw [e n]; exact if_congr Iff.rfl (Up.mean_pure ..) rfl)
    rw [m, m]; exact this
  | late y f =>
    have m (F : x.Reply × Queue.Stage G → ℝ≥0∞) : i.mean (go F (.late y f)) = i.mean fun z =>
        avg (fixed g (Held.answer real pure y (stocked bs used z).2)) fun r => F (f r.1, z.1, r.2) := mean_congr i fun n => Up.mean_map ..
    rw [m, m]; exact late_le laters frees hG U fine L y f
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := front
    obtain ⟨I', P'⟩ := front'
    obtain rfl : I = I' := Option.some.inj (P.run.2.2.symm.trans P'.run.2.2)
    have same := P.grows.passed
    have R := kept.2.1 _ a κ I P'
    have look {p : List (SessionId G × (Party G → OutputShares))} (h : p.map (·.1) = i.w.committed.map (·.1)) :
        (p.lookup I).isSome ↔ (i.w.committed.lookup I).isSome := by rw [lookup_isSome, lookup_isSome, h]
    have vw : virt w' i.s = { w' with committed := (virt i.w i.s).committed } := by rw [← virt_passed same]; rfl
    have owes' : w'.Owes i.ds := by rw [World.Owes, same]; exact owes.imp fun _ _ x => ⟨x.1, P.grows.pays _ x.2⟩
    have sane' := P.sane
    have new {b : Seat G} (e : b.j = a.party) (e' : b.D.base.sid = a.transcript.sid) : ¬ i.w.Entered b.D.base b.j := by
      have := P.fresh.1
      unfold World.Entered at this ⊢
      rwa [e, mate_congr e']
    by_cases h : (i.w.committed.lookup I).isSome
    · rw [if_pos ((look (p := (virt i.w i.s).committed) (world_rids ..)).2 h)] at R
      rw [if_pos h] at sane'
      obtain ⟨fi, e⟩ := moved hG fine P.grows R.well
      obtain ⟨b, fit, bj, bs', en⟩ := seat_of hG sane' owes' P.run
      have L' := L.add (ds' := []) P.grows.entered (by rwa [List.append_nil]) (new bj bs')
      rw [List.append_nil] at L'
      have m (F : x.Reply × Queue.Stage G → ℝ≥0∞) : i.mean (go F (.pass w' a κ f)) =
          Kin.mean { i with w := w' } fun z => F (f .quiet, stocked (bs ++ [b]) used z) := by
        refine congrArg (avg (unif (Noise G))) (funext fun n => ?_)
        rw [e n]
        refine if_congr Iff.rfl ?_ rfl
        simp only [go, MoveOutcome.put, restAt, P.run.2.2, Option.elim, if_pos ((look (ids_at i n)).2 h), Up.mean_pure,
          en _ ((ids_at i n).trans (congrArg _ same.symm)), stocked, List.map_append]
        rfl
      rw [m, m]; exact U.fam _ _ _ _ fi L'
    have l1 (n) : ¬ _ := fun c => h ((look (ids_at i n)).1 c)
    rw [if_neg h] at sane'
    obtain ⟨ow, -, index, -⟩ := firsts_holds G w' i.ds a κ I i.s hG sane' owes' P.run.1 P.run.2.1 P.run.2.2
    by_cases sound : w'.Sound Task.plan a.transcript
    swap
    · refine (mean_zero i fun n => ?_).trans_le zero_le
      simp only [go, MoveOutcome.put, restAt, P.run.2.2, Option.elim, if_neg (l1 n),
        if_neg (show ¬ World.Sound Task.plan { w' with committed := (i.at n).1.committed } a.transcript from sound), Up.mean_pure]
      exact U.dead _ _ (.inl rfl)
    obtain ⟨b, fit, bj, bs', en⟩ := seat_of (w := w'.with I 0) hG (sane' 0) (ow 0) P.run
    have eq (n) : Kin.at { i with w := w' } n = ({ w' with committed := (i.at n).1.committed }, (i.at n).2) := by
      simp only [Kin.at, member, ideal, crowds, crowds_passed (virt_passed same i.s), shift_congr same, Gap.world, same]
    have len (n) : (i.at n).1.committed.length = i.ds.length := by
      have := congrArg List.length (ids_at i n)
      rw [List.length_map, List.length_map] at this
      exact this.trans owes.length_eq.symm
    have m (F : x.Reply × Queue.Stage G → ℝ≥0∞) : i.mean (go F (.pass w' a κ f)) = Kin.mean { i with w := w' } fun z =>
        avg (w'.ideal a κ) fun o => avg (unif (Table G)) fun π => F (f .quiet, stocked (bs ++ [b]) used (z.1.with I (w'.added a κ o π), z.2)) := by
      refine congrArg (avg (unif (Noise G))) (funext fun n => ?_)
      rw [eq n]
      refine if_congr Iff.rfl ?_ rfl
      simp only [go, MoveOutcome.put, restAt, P.run.2.2, Option.elim, if_neg (l1 n),
        if_pos (show World.Sound Task.plan { w' with committed := (i.at n).1.committed } a.transcript from sound), Up.mean_map]
      rw [Gap.adds_eq (w := { w' with committed := (i.at n).1.committed }) _ index]
      refine congrArg _ (funext fun o => congrArg _ (funext fun π => ?_))
      rw [show World.added { w' with committed := (i.at n).1.committed } a κ o π = w'.added a κ o π from rfl]
      generalize w'.added a κ o π = v
      have e1 := en ((i.at n).1.committed ++ [(I, v)]) (by simp only [World.with, List.map_append, ids_at, same]; rfl)
      have e2 : bs.map (fun b => (b.entry (World.with { w' with committed := (i.at n).1.committed } I v)).trim) =
          bs.map fun b => (b.entry (i.at n).1).trim := List.map_congr_left fun b hb => by
        rw [entry_with (by rw [show List.length _ = _ from len n]; exact (List.getElem?_eq_some_iff.1 (L.fits b hb).1).1)]; rfl
      simp only [stocked, List.map_append, e2, queue]
      rw [show (World.with { w' with committed := (i.at n).1.committed } I v).entryAt I a κ = _ from e1]
      rfl
    rw [m, m]
    exact passes G g i w' a κ I (fun z => F (f .quiet, stocked (bs ++ [b]) used z)) (fun z => F' (f .quiet, stocked (bs ++ [b]) used z)) hG fine
      (vw ▸ P') same (Option.not_isSome_iff_eq_none.1 h) sound fun Γ' v fi _ => U.fam _ _ _ _ fi (L.add P.grows.entered fit (new bj bs'))
end MoulinHelped.Adaptive.Rift.Mix
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common Mix
open MoulinHelped.Adaptive.Tags
open scoped ENNReal
theorem mixes_of (laters : Laters') (frees : Frees) (passes : Passes') (visible : Visible) (grown : Grown) : Mixes := by
  intro G β g pay pay' B hG dead last
  let V (pay : β → State G → ℝ≥0∞) := Hop.val (turn g) fun o y => heldOf g pay o y.2
  have nil : ∀ B y, Dead y → V pay B y = 0 := Gap.val_dead Dead (fun o y d => by
    unfold heldOf
    split_ifs with l
    · rfl
    · cases o
      exacts [rfl, dead _ _ (d.resolve_left l)]) (dead_stays grown)
  have all (B : Prog (Move G) Move.Reply (Option β)) : ∀ (i : Kin G) bs used, Fine g i → Line i.w i.ds i.s bs used →
      i.mean (fun z => V pay B (stocked bs used z)) ≤ i.mean fun z => V pay' B (stocked bs used z) := by
    induction B with
    | ret o =>
      intro i bs used fine _
      by_cases bad : i.Marred
      · exact (mean_zero i fun n => nil _ _ (.inr ((visible G g i n hG).1 fine bad))).trans_le zero_le
      have e (pay : β → State G → ℝ≥0∞) : i.mean (fun z => V pay (.ret o) (stocked bs used z)) = i.mean fun z => o.elim 0 (pay · z.2.1) :=
        Mix.mean_congr i fun n => (val_ret ..).trans rfl
      rw [e, e]
      cases o
      exacts [le_rfl, last _ i fine bad]
    | draw q k ih =>
      intro i bs used fine L
      simp only [V, val_draw, Mix.mean_comm]
      exact Up.mean_mono _ fun b _ => ih b i bs used fine L
    | ask x k ih =>
      intro i bs used fine L
      simp only [V, val_ask]
      have un (pay : β → State G → ℝ≥0∞) : Unseen fun r : x.Reply × Queue.Stage G => V pay (k r.1) r.2 := fun r =>
        val_unseen (fin := fun o y => heldOf g pay o y.2) (fun _ _ _ _ => rfl) (k r)
      exact turn_le laters frees passes hG x ⟨fun r => nil (k r), un pay, un pay', fun r => ih r⟩ fine L
  let i₀ : Kin G := ⟨(GameState.init (G := G)).2, ⟨0, 0, 0, fun _ => False⟩, World.empty, [], fun _ => True⟩
  have := all B i₀ [] [] ⟨⟨⟨(kept_holds G g hG).1, Nat.zero_le _, ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩, nofun⟩, ⟨nofun, nofun⟩,
    fun _ _ _ => Iff.rfl, ((congrArg _ (funext fun _ => if_pos trivial)).trans (Up.mean_const _ 0)).trans_le zero_le⟩, nofun⟩ ⟨nofun, .nil, nofun⟩
  have e (pay) : i₀.mean (fun z => V pay B (stocked [] [] z)) = worth Task.plan (heldMode g G.maxRuns) (heldOf g pay) B Held.init :=
    Eq.trans (congrArg (avg (unif (Noise G))) (funext fun n => (if_pos trivial).trans
      (congrArg (V pay B) (show stocked [] [] (i₀.at n) = (World.empty, Held.init) from rfl)))) (Up.mean_const ..)
  rwa [e, e] at this
end MoulinHelped.Adaptive.Rift
