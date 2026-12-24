import SeedEngine.Proof.Honest
/-! # An honest batch passes with the points that honest code gives -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Exactly
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Game SeedEngine.Proof.Honest
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
  {a : G.Replies} {o : G.H → G.Sent} {T T₀ : Tb G} {s : G.Real × Tb G}
variable (p hid) in
/-- All honest targets have the results of one last view, which follows the replies `a`. -/
def Exact (rid : G.Dg) (a : G.Replies) (out : G.H → Option G.Result) : Prop := ∃ ν, ∃ v : G.View, v.rid = rid ∧ Along p hid v a ∧
  v.len = p.prog.last ∧ ∀ j, p.Honest j → out j = some (Live.result { p.live ν j v with got := gotOf p a j } (hid.mix p.known) j)
theorem close_exact (ok : G.Ok) (hP : p.prog.Good N X) (fits : p.Fits X) (e : v.len = p.prog.last) (ha : Along p hid v a)
    (gap : p.prog.Linked → p.prog.gap (p.hand ((hid.mix p.known).src v.rid)) (p.prog.inView a) = 0) (hs : Glob p hid T₀ s)
    (rd : Ready X p hid ν v a o s) :
    ∀ r ∈ (lawWith (rh X) (p.close a o) s).support, Exact p hid v.rid a r.1 := by
  intro r hr
  obtain ⟨r1, h1, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g1, b1⟩ := asks _ _ (fun w l => ∃ u, l.2.2 1 = .live { p.live ν w v with sent := u })
    (fun w _ l => ∃ u, l.2.2 1 = .live { p.live ν w v with sent := u, got := gotOf p a w })
    (fun w _ s hs ⟨u, hu⟩ r hr =>
      let ⟨g, b, k⟩ := asides (L := { p.live ν w v with sent := u }) rfl rfl hs hu r hr
      ⟨g, ⟨u, b⟩, k⟩) hs (fun w hw => ((rd w).2 hw).imp fun _ h => h.1) r1 h1
  obtain ⟨r2, h2, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g2, b2⟩ := asks _ _ (fun w l => ∃ u, l.2.2 1 = .live { p.live ν w v with sent := u, got := gotOf p a w })
    (fun w _ l => l.2.2 1 = .passed v.rid (Live.result { p.live ν w v with got := gotOf p a w } (hid.mix p.known) w))
    (fun w hw s hs ⟨u, hu⟩ r hr => by
      have hu : s.1.runs w 1 = _ := hu
      have zero := along_verdict (ν := ν) (o := o) ok hP fits ha e gap hw.1 fun j => by
        have := (rd j).1
        unfold Said at this
        rw [if_neg (show ¬ v.len < p.prog.last by omega)] at this
        split_ifs at this with ht
        · rw [this]; simp only [Sent.toward, hw.1, true_and]
        · rw [this, if_neg fun c => ht (hP.shape.preparers.1 c.1)]; rfl
      rw [tab_honest hw.2, ← hs.table (P := p.prog)] at zero
      obtain ⟨y, hy, rfl⟩ := mem_call hr
      simp only [engine, hu] at hy
      rw [if_pos ⟨e, fun x c => by exact Option.isSome_iff_exists.2 ⟨_, if_pos c⟩, fun c _ => zero c⟩] at hy
      obtain rfl := mem_lawWith_pure.1 hy
      refine ⟨⟨hs.hid, hs.known, hs.store, .refl _⟩, ?_, fun l ne => by simp only [loc, put_ne _ ne]⟩
      rw [← hs.table (P := p.prog)]
      exact put_self ..) g1 (fun w hw => (b1 w).1 hw) r2 h2
  obtain ⟨-, b3⟩ := asks _ _
    (fun w l => l.2.2 1 = .passed v.rid (Live.result { p.live ν w v with got := gotOf p a w } (hid.mix p.known) w))
    (fun w b _ => b = some (Live.result { p.live ν w v with got := gotOf p a w } (hid.mix p.known) w))
    (fun w _ s hs hu r hr => by
      obtain rfl := call_pure (c := .result w 1) rfl hr
      exact ⟨hs.now, congrArg Run.result hu, fun _ _ => rfl⟩) g2 (fun w hw => (b2 w).1 hw) r hr
  exact ⟨ν, v, rfl, ha, e, fun j hj => (b3 j).1 hj⟩

theorem passes_exact (ok : G.Ok) (hP : p.prog.Good N X) (fits : p.Fits X) (hid : G.Table) :
    mean (lawWith (rh X) (p.run X) (Real.first hid, fun _ => none)) (fun r : _ × G.Real × Tb G =>
      ind (¬ (Exact p hid r.1.1 r.1.2.1 r.1.2.2 ∨ p.Refused ((hid.mix p.known).src r.1.1) r.1.2.1))) ≤ p.prog.nodeChance := by
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun r0 h0 => ?_)
  obtain rfl := call_pure (c := .fix fun _ => p.known) rfl h0
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun r1 h1 => ?_)
  have e1 := stores fits rfl r1 h1
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun d hd => ?_)
  obtain ⟨g2, b2⟩ := asks (hid := hid) (T₀ := fun _ => none) _ _ (fun j l => l.1 = 0)
    (fun j b l => ∃ g, b = some g ∧ l.1 = 1 ∧ l.2.1 = (some g, p.lasting))
    (fun j hj s hs (c : s.1.count j = 0) r hr => by
      obtain ⟨y, hy, rfl⟩ := mem_call hr
      simp only [engine] at hy
      rw [if_pos ⟨hj.2, by rw [hs.known]; rfl⟩] at hy
      obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hy
      exact ⟨⟨hs.hid, hs.known, hs.store, (mem_lawWith_sample.1 hx).2 ▸ .refl _⟩, ⟨x.1, rfl, by simp [loc, c], by simp [loc, hs.store]⟩,
        fun l ne => by simp only [loc, update_of_ne ne]⟩)
    (e1 ▸ ⟨rfl, rfl, rfl, .refl _⟩) (fun j _ => by rw [e1]; rfl) d hd
  set ν := fun j => (d.1 j).getD (p.salt j) with hν
  refine (mean_lawWith_call_seq _ _ _ _ _).le.trans ?_
  rw [rh_hash, mean_map]
  refine mean_le _ fun y hy => (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun b hb => ?_)
  obtain ⟨g3, b3⟩ := asks (hid := hid) (T₀ := y.2) (s := (d.2.1, y.2)) _ _ (fun j l => l.1 = 1 ∧ l.2.1 = (some (ν j), p.lasting))
    (fun j b l => b = some (y.1, fun w => if w ∈ p.prog.targets ∧ w ≠ j then (hid.mix p.known).join y.1 j w else 0) ∧
      l.2.2 1 = .joining (p.live ν j ⟨y.1, []⟩))
    (fun j hj s hs ⟨(c : s.1.count j = 1), (sl : (s.1.salt j, s.1.stood j) = _)⟩ r hr => by
      obtain ⟨x, hx, rfl⟩ := mem_call hr
      simp only [engine, fits.parse ν fun l n => by rw [hν]; simp only [(b2 l).2 n, Option.getD_none]] at hx
      rw [if_pos ⟨hj.1, (Prod.mk.inj sl).1, fits.allowed j hj.1, (Prod.mk.inj sl).2 ▸ fits.needs, fun k c a e => by simp [fits.fresh] at e,
        fun k c c' e => by simp [fits.fresh] at e⟩, lawWith_call_seq,
        show orc G _ _ = _ from ro_some _ (hs.keeps.1 _ _ (orc_grows hy).2), PMF.pure_bind] at hx
      obtain rfl := mem_lawWith_pure.1 hx
      refine ⟨⟨hs.hid, hs.known, hs.store, .refl _⟩, ⟨by rw [hs.table], ?_⟩, fun l ne => by
        simp only [loc, update_of_ne ne, put_ne _ ne]⟩
      simp only [loc, c, put_self, fits.fresh, hs.store, Plan.live, Option.bind_none, Option.map_none, Option.getD_none]
      rfl)
    ⟨g2.hid, g2.known, g2.store, .refl _⟩ (fun j hj => by
      obtain ⟨g, e, c, sl⟩ := (b2 j).1 hj
      exact ⟨c, by simp only [hν, e, Option.getD_some]; exact sl⟩) b hb
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun o ho => ?_)
  obtain ⟨g4, rd⟩ := sends_support (v := ⟨y.1, []⟩) (a := 0) _ _ (fun j l => l.2.2 1 = .joining (p.live ν j ⟨y.1, []⟩))
    (fun j hj => by rw [held_known (hid := hid) ok hj]; rfl)
    (fun w hw s hs (hu : s.1.runs w 1 = _) r hr => by
      obtain ⟨x, hx, rfl⟩ := mem_call hr
      simp only [engine, hu] at hx
      rw [if_pos (by
        refine sum_congr rfl fun j hj => ?_
        by_cases c : p.Honest j
        · rw [((b3 j).1 c).1, hs.table]
          exact if_pos ⟨hw.1, (ne_of_mem_erase hj).symm⟩
        · rw [(b3 j).2 c, hs.table]
          exact (mix_join (by_contra fun n => c ⟨mem_of_mem_erase hj, n⟩) _ _).symm)] at hx
      obtain ⟨x1, h1, hx⟩ := mem_lawWith_seq.1 hx
      obtain rfl := mem_lawWith_pure.1 hx
      refine ⟨0, _, x1, ?_, rfl⟩
      rw [entryAt, ← hs.table (P := p.prog)]
      exact h1) g3 (fun j hj => ((b3 j).1 hj).2) o ho
  refine (mean_lawWith_seq _ _ _ _ _).le.trans ((rounds_le ok hP.shape fits (rid := y.1) _ (fun _ => mean_ind_le_one _ _)
    (fun v o a s e ep al hs rd => ?_) (fun a s no => ?_) _ (zero_add _) rfl (along_first hP.shape _) g4.now rd
    fun r g e _ => ?_).trans (le_of_eq ?_))
  · refine (mean_ind_eq_zero _ _).2 fun r hr => not_not.2 ?_
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    dsimp only
    rw [← ep]
    by_cases gap : p.prog.Linked → p.prog.gap (p.hand ((hid.mix p.known).src v.rid)) (p.prog.inView a) = 0
    · exact .inl (close_exact ok hP fits e al gap hs rd x hx)
    · exact .inr (.inr ⟨follows_depth hP.shape al e, by simpa using gap⟩)
  · exact (mean_pure _ _).trans (ind_neg (not_not.2 (.inr no)))
  · rw [g4.keeps.2, (orc_keeps (fun _ _ _ c => by cases c) hy).2, g2.keeps.2]
  · simp only [SeedEngine.Proof.Honest.left, View.len, List.length_nil, Nat.zero_sub, Nat.sub_zero, Program.nodeChance]

end ExactSeeds.Joined.Witness.Exactly
