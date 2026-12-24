import SeedEngine.Proof.HonestRun
import SeedEngine.Proof.HonestEnd
/-! An honest batch passes. -/
noncomputable section
namespace SeedEngine.Proof.Honest
open Common Finset Function Classical Setting Game
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
  {a : G.Replies} {o : G.H → G.Sent}

variable {T T₀ : Tb G} {s : G.Real × Tb G}

/-- A target takes all its private replies. -/
theorem asides {w : G.H} {L : G.Live} (hL : L.req.prog = p.prog) (h0 : L.got = fun _ => none) (hs : Glob p hid T₀ s)
    (hw : s.1.runs w 1 = .live L) : ∀ r ∈ (lawWith (rh X) (inTurn fun x =>
      if p.prog.target x = some w then call (Call.aside w 1 x (a x)) else pure ()) s).support,
      Glob p hid s.2 r.2 ∧ r.2.1.runs w 1 = .live { L with got := gotOf p a w } ∧ ∀ l ≠ w, loc r.2.1 l = loc s.1 l := by
  intro r hr
  obtain ⟨⟨g, k, got, e, -⟩, b⟩ := inTurn_support _ (fun u : G.Real × Tb G => Glob p hid s.2 u ∧ (∀ l ≠ w, loc u.1 l = loc s.1 l) ∧
      ∃ got, u.1.runs w 1 = .live { L with got := got } ∧ ∀ x, p.prog.target x ≠ some w → got x = none)
    (fun x u => ∀ L', u.1.runs w 1 = .live L' → L'.got x = none)
    (fun x _ u => ∀ L', u.1.runs w 1 = .live L' → L'.got x = gotOf p a w x)
    (fun x u ⟨g, k, got, e, z⟩ hx r hr => by
      split_ifs at hr with ht
      · obtain rfl := call_pure (b := ()) (s' := { u.1 with runs := put u.1.runs w 1 (.live { L with got := update got x (some (a x)) }) })
          (by simp only [engine, e]; rw [if_pos ⟨hL ▸ ht, hx _ e⟩]) hr
        refine ⟨⟨⟨g.hid, g.known, g.store, g.keeps⟩, fun l ne => ?_, _, put_self .., fun x' c => ?_⟩, fun L' c => ?_, fun x' ne => ?_⟩
        · rw [← k l ne]; simp only [loc, put_ne _ ne]
        · rw [update_of_ne fun (e : x' = x) => c (by rw [e]; exact ht)]; exact z x' c
        · obtain rfl := Run.live.inj ((put_self ..).symm.trans c)
          simp only [update_self, gotOf, if_pos ht]
        · refine ⟨fun h L' c => ?_, fun _ h L' c => ?_⟩ <;> obtain rfl := Run.live.inj ((put_self ..).symm.trans c) <;>
            exact (update_of_ne ne ..).trans (h _ e)
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨⟨g, k, got, e, z⟩, fun L' c => (hx L' c).trans (if_neg ht).symm, fun _ _ => ⟨id, fun _ => id⟩⟩)
    ⟨hs.now, fun _ _ => rfl, L.got, hw, fun x _ => congrFun h0 x⟩
    (fun x L' c => by obtain rfl := Run.live.inj (hw.symm.trans c); exact congrFun h0 x) r hr
  exact ⟨g, by rw [e, show got = gotOf p a w from funext fun x => b x _ e], k⟩

theorem close_passes (ok : G.Ok) (hP : p.prog.Good N X) (fits : p.Fits X) (e : v.len = p.prog.last) (ha : Along p hid v a)
    (gap : p.prog.Linked → p.prog.gap (p.hand ((hid.mix p.known).src v.rid)) (p.prog.inView a) = 0) (hs : Glob p hid T₀ s)
    (rd : Ready X p hid ν v a o s) :
    ∀ r ∈ (lawWith (rh X) (p.close a o) s).support, p.Passed ((hid.mix p.known).src v.rid) v.rid a r.1 := by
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
  exact along_passed ok hP.shape fits ha e fun j hj => (b3 j).1 hj

/-- All lasting wires are stored. -/
theorem stores (fits : p.Fits X) {u : G.Real} (h0 : u.store = fun _ _ => none) : ∀ r ∈ (lawWith (rh X) (inTurn fun l : (s : G.S) × G.Las s =>
      ((p.lasting l.1 l.2).map fun y => call (Call.store l.1 l.2 y.1 y.2)).getD (pure ())) (u, T)).support,
      r.2 = ({ u with store := p.lasting }, T) := by
  intro r hr
  obtain ⟨⟨t, e⟩, b⟩ := inTurn_support (ι := (s : G.S) × G.Las s) (β := Unit) _
    (fun s : G.Real × Tb G => ∃ t, s = ({ u with store := t }, T))
    (fun l s => s.1.store l.1 l.2 = none) (fun l _ s => s.1.store l.1 l.2 = p.lasting l.1 l.2)
    (by
      rintro ⟨k, l⟩ _ ⟨t, rfl⟩ (hl : t k l = none) r hr
      cases e : p.lasting k l with
      | none =>
        rw [e] at hr
        obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨⟨t, rfl⟩, hl, fun _ _ => ⟨id, fun _ => id⟩⟩
      | some y =>
        rw [e] at hr
        obtain rfl := call_pure (c := .store k l y.1 y.2) rfl hr
        have put : t.put k l y.1 y.2 = update t k (update (t k) l (some y)) := if_pos ⟨hl, fits.shared k l _ _ e⟩
        refine ⟨⟨_, rfl⟩, by simp only [put, update_self], fun ⟨k', l'⟩ ne => ?_⟩
        have : t.put k l y.1 y.2 k' l' = t k' l' := by
          rw [put]
          by_cases c : k' = k
          · subst c
            rw [update_self, update_of_ne fun c => ne (by rw [c])]
          · rw [update_of_ne c]
        dsimp only
        rw [this]
        exact ⟨id, fun _ => id⟩) ⟨u.store, rfl⟩ (fun l => by rw [h0]) r hr
  rw [e] at b ⊢
  rw [show t = p.lasting from funext fun k => funext fun l => b ⟨k, l⟩]

theorem passes : Passes := fun G _ ok X N p hP fits hid => by
  show mean (lawWith (rh X) (p.run X) (Real.first hid, fun _ => none)) (fun r : _ × G.Real × Tb G =>
    ind (¬ (p.Passed ((hid.mix p.known).src r.1.1) r.1.1 r.1.2.1 r.1.2.2 ∨ p.Refused ((hid.mix p.known).src r.1.1) r.1.2.1))) ≤ _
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
    · exact .inl (close_passes ok hP fits e al gap hs rd x hx)
    · exact .inr (.inr ⟨follows_depth hP.shape al e, by simpa using gap⟩)
  · exact (mean_pure _ _).trans (ind_neg (not_not.2 (.inr no)))
  · rw [g4.keeps.2, (orc_keeps (fun _ _ _ c => by cases c) hy).2, g2.keeps.2]
  · simp only [left, View.len, List.length_nil, Nat.zero_sub, Nat.sub_zero, Program.nodeChance]

theorem passesAlways : PassesAlways := fun G _ ok X N p hP fits no => by
  rw [Env.mean_law]
  refine (mean_bind _ _ _).le.trans (mean_le _ fun hid _ => (mean_map _ _ _).le.trans ((mean_pure _ _).le.trans ?_))
  refine le_trans ?_ (passes G ok X N p hP fits hid)
  refine mean_ind_mono _ fun r _ h k => h fun j hj => ?_
  obtain ⟨-, -, g, y, -, out⟩ := k.resolve_right (no _ _)
  rw [out j hj]
  rfl

theorem passesMostly : PassesMostly := fun G _ ok X N p hP fits => by
  rw [Env.mean_law, Plan.refusal, add_comm, ← mean_add_const]
  refine (mean_bind _ _ _).le.trans (mean_mono _ fun hid _ => (mean_map _ _ _).le.trans ((mean_pure _ _).le.trans ?_))
  refine le_trans ?_ (add_le_add_right (passes G ok X N p hP fits hid) _)
  rw [← mean_add]
  refine mean_mono _ fun r _ => ?_
  by_cases no : p.Refused ((hid.mix p.known).src r.1.1) r.1.2.1
  · exact (ind_le_one _).trans (le_add_right (ind_pos no).ge)
  · refine le_add_left (ind_mono fun h k => h fun j hj => ?_)
    obtain ⟨-, -, g, y, -, out⟩ := k.resolve_right no
    rw [out j hj]
    rfl

end SeedEngine.Proof.Honest
