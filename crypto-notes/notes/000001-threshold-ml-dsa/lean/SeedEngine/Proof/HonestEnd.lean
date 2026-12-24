import SeedEngine.Proof.HonestView
import SeedEngine.Proof.HonestWorlds
import SeedEngine.Proof.HonestZero
/-! A whole true view passes. -/
noncomputable section
namespace SeedEngine.Proof.Honest
open Common Finset Function Classical Setting Game
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
  {a : G.Replies} {o : G.H → G.Sent}

theorem depth_le_last (P : G.Program) : P.depth ≤ P.last := P.depth_le_span.trans P.span_le_last

theorem when_le {P : G.Program} (hP : P.Shape X) (y : G.Spot) : P.when y ≤ P.last := by
  have hd := depth_le_last P
  have h1 := hP.depth
  have lk (j : G.H) (hj : j ∈ P.dealers) : P.tied + 4 ≤ P.depth := (hP.link ⟨j, hj⟩).2.1
  cases y with
  | prog x =>
    have := hP.round_last x
    simp only [Program.when]
    split <;> omega
  | nbit j t i => simp only [Program.when]; split_ifs <;> omega
  | coin b =>
    simp only [Program.when]
    split_ifs with h
    · have := (hP.link h).2.1; omega
    · have := (hP.link h).2.1; omega
    · omega
  | note j t | kbit j t i =>
    simp only [Program.when]
    split_ifs with h
    · have := lk j (Program.mem_dealing.1 h).1; omega
    · omega
  | part j i =>
    simp only [Program.when]
    split_ifs with h
    · have := lk j h.1; omega
    · omega
  | level c i m =>
    simp only [Program.when]
    split_ifs with h
    · have : (P.blocks c).length ≤ P.height := le_sup (f := fun c => (P.blocks c).length) (mem_univ c)
      have := h.1
      have := P.closing_le_last
      unfold Program.closing at this
      omega
    · omega
  | opened c s => have := P.closing_le_last; simp only [Program.when]; split_ifs <;> omega
  | bundle b => exact (Pack.when_bundle_le hP b).trans hd

theorem replies_last (hP : p.prog.Shape X) (h : Along p hid v a) (e : v.len = p.prog.last) :
    p.prog.replies v.seen = p.prog.inView a := by
  rw [h.replies]
  funext x
  have := hP.round_last x
  exact if_pos (by omega)

theorem plain_true {t : G.Sets → G.Stream} (hP : p.prog.Shape X) (h : p.Follows t a p.prog.span) {x : G.Place}
    (hx : p.prog.role x = .idle ∨ Plain p.prog x) : p.prog.inView a x = p.prog.truth (p.hand t) p.priv (p.prog.inView a) x := by
  obtain ⟨d, -, h⟩ := h
  have := h x (hP.places x).2
  rcases hx with r | ⟨j, b, r⟩ | ⟨S, φ, r⟩ | ⟨how, S, φ, r⟩ <;>
  · simp only [r] at this
    rw [← this]
    exact if_pos (by simp only [Program.target, r])

theorem truth_before {P : G.Program} (h : G.Hand) (x : G.H → G.Priv) (e : G.Replies) (y : G.Place) :
    P.truth h x (P.before (P.round y) e) y = P.truth h x e y := by
  have : P.before (P.round y) (P.before (P.round y) e) = P.before (P.round y) e := funext fun y' => by
    unfold Program.before; split_ifs <;> rfl
  unfold Program.truth
  rw [this]

theorem run_eq {t : G.Sets → G.Stream} (hP : p.prog.Shape X) (h : p.Follows t a p.prog.span) (r : ℕ) :
    p.prog.run (p.hand t) p.priv (p.prog.inView a) r = p.prog.before (r + 1) (p.prog.inView a) := by
  induction r with
  | zero =>
    funext x
    unfold Program.before
    split_ifs with k
    · have hf := (hP.places x).1
      unfold Program.Fitted at hf
      have r : p.prog.role x = .idle := by
        cases e : p.prog.role x <;> rw [e] at hf <;> first | rfl | (have := hf.1; omega)
      rw [plain_true hP h (.inl r)]
      simp only [Program.truth, r]
      rfl
    · rfl
  | succ r ih =>
    funext x
    simp only [Program.run, ih]
    by_cases k : p.prog.round x = r + 1
    · rw [if_pos k, show p.prog.before (r + 1 + 1) (p.prog.inView a) x = p.prog.inView a x from if_pos (by omega)]
      split_ifs with f
      · rw [← k, truth_before]
        refine (plain_true hP h (.inr ?_)).symm
        unfold Program.Formed at f
        cases e : p.prog.role x <;> rw [e] at f
        exacts [f.elim, .inl ⟨_, _, e⟩, f.elim, .inr (.inl ⟨_, _, e⟩), .inr (.inr ⟨_, _, _, e⟩), f.elim, f.elim]
      · rfl
    · rw [if_neg k]
      unfold Program.before
      split_ifs <;> first | rfl | omega

theorem run_span {t : G.Sets → G.Stream} (hP : p.prog.Shape X) (h : p.Follows t a p.prog.span) :
    p.prog.run (p.hand t) p.priv (p.prog.inView a) p.prog.span = p.prog.inView a := by
  rw [run_eq hP h]
  funext x
  have := (hP.places x).2
  exact if_pos (by omega)

/-- On a whole view with true ties each target passes its test. -/
theorem along_verdict (ok : G.Ok) (hP : p.prog.Good N X) (fits : p.Fits X) (h : Along p hid v a) (e : v.len = p.prog.last)
    (gap : p.prog.Linked → p.prog.gap (p.hand ((hid.mix p.known).src v.rid)) (p.prog.inView a) = 0) {w : G.H}
    (hw : w ∈ p.prog.targets) (ho : ∀ j, (o j).toward w =
      if j ∈ p.prog.preparers ∧ w ≠ j then (p.live ν j v).toward X (tab p hid j) w j else 0) (c : G.Rg) :
    (∑ j, (o j).toward w) c + (p.live ν w v).toward X (tab p hid w) w w c = 0 := by
  have sh := hP.shape
  have hr := replies_last sh h e
  have all : (∑ j, (o j).toward w) c + (p.live ν w v).toward X (tab p hid w) w w c =
      ∑ j ∈ insert w p.prog.preparers, (p.live ν j v).toward X (tab p hid j) w j c := by
    rw [← add_sum_erase _ _ (mem_insert_self w _), add_comm, Finset.sum_apply,
      ← sum_subset (subset_univ ((insert w p.prog.preparers).erase w)) fun j _ hj => by
        rw [ho, if_neg fun k => hj (mem_erase.2 ⟨k.2.symm, mem_insert_of_mem k.1⟩)]; rfl]
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    obtain ⟨ne, hj⟩ := mem_erase.1 hj
    rw [ho, if_pos ⟨(mem_insert.1 hj).resolve_left ne, ne.symm⟩]
  rw [all]
  by_cases hc : c ∈ X.rings p.prog
  swap
  · exact sum_eq_zero fun j _ => if_neg hc
  have zero (i : G.Tested) : ∑ s, p.prog.tested c none (vals p hid v.rid) v.seen i s = 0 :=
    true_tested ok hP e (vals_values fits _) (hid.mix p.known) rfl rfl fits.allowed
      (fun y hy hw => h.real y hy hw (e ▸ when_le sh y))
      (fun x hx => by rw [hr]; exact plain_true sh (follows_span sh h e) (.inr hx)) (fun l => by rw [hr]; exact gap l) c i
  have each (j : G.H) (hj : j ∈ insert w p.prog.preparers) : (p.live ν j v).toward X (tab p hid j) w j c =
      (if j ∈ p.prog.preparers then
        p.prog.blinded c (some j) (world p hid ν v j) v.seen fun U => (tab p hid j).blind v.rid U w c else 0) +
      ∑ l ∈ (insert w p.prog.preparers).erase j, signed j l ((hid.mix p.known).verdict v.now w s(j, l) c) := by
    have : p.prog.ends w j = (insert w p.prog.preparers).erase j := by
      unfold Program.ends
      split_ifs with k
      · rfl
      · obtain rfl := (mem_insert.1 hj).resolve_right k
        exact (erase_insert k).symm
    rw [← this]
    simp only [← tab_verdict (p := p) (hid := hid) j]
    exact if_pos hc
  rw [sum_congr rfl each, sum_add_distrib, Pad.sum_signed _ fun b => (hid.mix p.known).verdict v.now w b c, add_zero,
    sum_ite_mem, inter_eq_right.2 (subset_insert _ _),
    sum_blinded ok sh (spread ok fits ν v) (lasts fits ν v) (Set.subset_univ _) c v.seen _ (fun U => (hid.mix p.known).blind v.rid U w c)
      fun j _ U hU => by rw [tab_blind ok hU]]
  simp only [zero, mul_zero, sum_const_zero]

theorem along_passed (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) (h : Along p hid v a) (e : v.len = p.prog.last)
    {out : G.H → Option G.Result}
    (ho : ∀ j, p.Honest j → out j = some (Live.result { p.live ν j v with got := gotOf p a j } (hid.mix p.known) j)) :
    p.Passed ((hid.mix p.known).src v.rid) v.rid a out := by
  have hf := follows_span hP h e
  have hr := replies_last hP h e
  have sp := spread (hid := hid) ok fits ν v
  refine ⟨hf, (run_span hP hf).symm, v.now, fun s o j =>
    ((p.prog.out s o).map fun u => p.prog.wire u.wire (some j) (world p hid ν v j).toHand (p.prog.inView a)).getD 0, ?_, ?_⟩
  · intro s o u hu
    rw [run_span hP hf]
    simp only [hu, Option.map_some, Option.getD_some]
    exact (wire_shares sp (hP.outputs s o u hu).1 _).1
  · intro j hj
    rw [ho j hj, run_span hP hf]
    have hw : Live.world { p.live ν j v with got := gotOf p a j } (hid.mix p.known) = world p hid ν v j := by
      rw [world, tab_honest hj.2]; rfl
    refine congrArg some ?_
    unfold Live.result
    rw [hw]
    show Result.mk v.now (p.prog.showing j (p.prog.replies v.seen) (gotOf p a j)) (fun s o => (p.prog.out s o).map fun u =>
      ⟨_, p.prog.wire u.wire (some j) _ (p.prog.replies v.seen),
        if j ∈ u.knows then some (p.prog.wire u.wire none _ (p.prog.replies v.seen)) else none⟩) = _
    rw [hr]
    congr 1
    · funext x
      unfold Program.showing
      split
      · rfl
      · next S φ w r =>
        split_ifs with k
        · rw [gotOf, if_pos (by simp only [Program.target, r, k])]
        · rfl
      · rfl
    · funext s o
      cases hu : p.prog.out s o with
      | none => rfl
      | some u =>
        simp only [Option.map_some, Option.getD_some]
        congr 2
        · rw [hu]; rfl
        split_ifs with k
        · exact congrArg some (wire_known sp (Set.mem_univ j) (hP.outputs s o u hu).1 ((hP.outputs s o u hu).2 j k) _)
        · rfl

end SeedEngine.Proof.Honest
