import SeedEngine.Proof.Honest
import SeedEngine.Proof.Game.MendAgreeLayer
/-! The chance that the replies of an honest batch are refused: the name reads no hidden stream, and tools for the first round. -/
noncomputable section
namespace SeedEngine.Proof.Honest
open Common Finset Function Classical Setting Game
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
  {a : G.Replies} {o : G.H → G.Sent} {α β : Type}

/-! ## The name -/

/-- The calls that may read hidden streams. -/
def reads : G.Call → Bool
  | .fix _ | .store .. | .draw _ | .hash _ => false
  | _ => true

/-- The state with other hidden streams. -/
def rehid (h : G.Table) (s : G.Real × Tb G) : G.Real × Tb G := ({ s.1 with hid := h }, s.2)

theorem rh_rehid {c : G.Call} (hc : reads c = false) (s : G.Real × Tb G) :
    rh X c (rehid hid s) = (rh X c s).map fun r => (r.1, rehid hid r.2) := by
  cases c with
  | hash z => rw [rh_hash, rh_hash, PMF.map_comp]; rfl
  | fix k => simp only [rh_eq, engine, lawWith_pure, PMF.pure_map]; rfl
  | store k l w y => simp only [rh_eq, engine, lawWith_pure, PMF.pure_map]; rfl
  | draw i =>
    simp only [rh_eq, engine, rehid]
    split_ifs
    · simp only [lawWith_map, PMF.map_comp]; rfl
    · simp only [lawWith_pure, PMF.pure_map]
  | _ => cases hc

theorem law_rehid {q : Prog G.Call (Call.Ans G) α} (hq : q.Calls reads 0) (s : G.Real × Tb G) :
    lawWith (rh X) q (rehid hid s) = (lawWith (rh X) q s).map fun r => (r.1, rehid hid r.2) := by
  induction q generalizing s with
  | ret b => exact (PMF.pure_map (fun r : α × G.Real × Tb G => (r.1, rehid hid r.2)) (b, s)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b (hq b) s)).trans (PMF.map_bind ..).symm
  | ask c k ih =>
    show (rh X c (rehid hid s)).bind _ = ((rh X c s).bind _).map _
    rw [rh_rehid (by simpa using hq.1), PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 ((hq.2 r.1).mono (Nat.sub_le ..)) r.2)

theorem seq_rehid {q : Prog G.Call (Call.Ans G) α} (hq : q.Calls reads 0) {f : α → Prog G.Call (Call.Ans G) β} {φ : β → ℝ≥0∞}
    (k : ∀ b s, mean (lawWith (rh X) (f b) (rehid hid s)) (fun r => φ r.1) = mean (lawWith (rh X) (f b) s) fun r => φ r.1)
    (s : G.Real × Tb G) :
    mean (lawWith (rh X) (q >>= f) (rehid hid s)) (fun r => φ r.1) = mean (lawWith (rh X) (q >>= f) s) fun r => φ r.1 := by
  rw [mean_lawWith_seq, mean_lawWith_seq, law_rehid hq, mean_map]
  exact mean_congr _ fun r _ => k r.1 r.2

/-- The name has one distribution for all hidden streams. -/
theorem mean_name (φ : G.Dg → ℝ≥0∞) (hid hid' : G.Table) :
    mean (lawWith (rh X) (p.run X) (Real.first hid, fun _ => none)) (fun r => φ r.1.1) =
      mean (lawWith (rh X) (p.run X) (Real.first hid', fun _ => none)) fun r => φ r.1.1 := by
  have turn {ι γ : Type} [Fintype ι] {f : ι → Prog G.Call (Call.Ans G) γ} (h : ∀ i, (f i).Calls reads 0) : (inTurn f).Calls reads 0 :=
    .map (.each (a := 0) fun _ => h _)
  unfold Plan.run
  refine seq_rehid (hid := hid) (φ := fun r : G.Dg × _ => φ r.1) (.call_zero rfl _) (fun _ s => ?_) (Real.first hid', fun _ => none)
  refine seq_rehid (φ := fun r : G.Dg × _ => φ r.1) (turn fun l => ?_) (fun _ s => ?_) s
  · cases p.lasting l.1 l.2
    exacts [trivial, .call_zero rfl _]
  refine seq_rehid (φ := fun r : G.Dg × _ => φ r.1) (turn fun j => ?_) (fun d s => ?_) s
  · exact .ite (.call_zero (x := Call.draw j) rfl _) trivial
  refine seq_rehid (φ := fun r : G.Dg × _ => φ r.1) (.call_zero rfl _) (fun rid s => ?_) s
  · refine ((mean_congr _ fun r hr => ?_).trans (mean_const _ (φ rid))).trans
      ((mean_congr _ fun r hr => ?_).trans (mean_const _ (φ rid))).symm
    all_goals
      obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨⟨⟨e, _ | z⟩, _⟩, -, hr⟩ := mem_lawWith_seq.1 hr
      · obtain rfl := mem_lawWith_pure.1 hr; rfl
      · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; rfl

/-- A bound from an event on the hidden streams and the name that holds at each refusal. -/
theorem refusal_le {E : G.Table → G.Dg → Prop} {δ : ℝ≥0∞}
    (cover : ∀ hid, ∀ r ∈ (lawWith (rh X) (p.run X) (Real.first hid, fun _ => none)).support,
      p.Refused ((hid.mix p.known).src r.1.1) r.1.2.1 → E hid r.1.1)
    (each : ∀ rid, mean (unif G.Table) (fun hid => ind (E hid rid)) ≤ δ) : p.refusal X ≤ δ := by
  refine (mean_mono _ fun hid _ => (mean_ind_mono _ (cover hid)).trans
    (mean_name (fun rid => ind (E hid rid)) hid (Classical.arbitrary _)).le).trans ?_
  rw [mean_comm]
  exact mean_le _ fun r _ => each _

/-- One part of a uniform value may be drawn anew. -/
theorem mean_part {T A : Type} [Fintype T] [Nonempty T] [Fintype A] [Nonempty A] (get : T → A) (set : T → A → T)
    (h1 : ∀ t b, get (set t b) = b) (h2 : ∀ t b, set (set t b) (get t) = t) (g : A → ℝ≥0∞) :
    mean (unif T) (fun t => g (get t)) = mean (unif A) g := by
  let e : T × A ≃ T × A := ⟨fun y => (set y.1 y.2, get y.1), fun y => (set y.1 y.2, get y.1),
    fun y => Prod.ext (h2 ..) (h1 ..), fun y => Prod.ext (h2 ..) (h1 ..)⟩
  have h := mean_unif_equiv e fun y => g y.2
  rw [mean_unif_prod, mean_unif_prod fun y : T × A => g y.2] at h
  simpa only [e, Equiv.coe_fn_mk, mean_const] using h

theorem refusalBound : RefusalBound := fun G _ X p δ h =>
  refusal_le (E := fun hid rid => ∃ e, p.Refused (pick (hid.src rid G.plus) (p.known.src rid)) e) (fun _ _ _ k => ⟨_, k⟩) fun rid =>
    (mean_part (fun t : G.Table => t.src rid G.plus)
      (fun t b => { t with src := update t.src rid (update (t.src rid) G.plus b) }) (fun _ _ => by simp) (fun _ _ => by simp)
      fun b => ind (∃ e, p.Refused (pick b (p.known.src rid)) e)).le.trans (h rid)

/-! ## The first round -/

theorem rounds_keep {x : G.Place} : ∀ (n : ℕ) (v : G.View) (o : G.H → G.Sent) (a : G.Replies) (s : G.Real × Tb G),
    ∀ r ∈ (lawWith (rh X) (p.rounds X ν n v o a) s).support,
      (p.prog.round x ≤ v.len → r.1.1 x = a x) ∧ (n ≠ 0 → p.prog.round x = v.len + 1 → r.1.1 x = sums p v a o (.prog x))
  | 0, _, _, _, _, r, hr => by obtain rfl := mem_lawWith_pure.1 hr; exact ⟨fun _ => rfl, fun k => absurd rfl k⟩
  | n + 1, v, o, a, s, r, hr => by
    have key : p.prog.round x ≤ v.len + 1 → r.1.1 x = more p v a o x := fun le => by
      obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
      rw [hashing_law, PMF.mem_support_map_iff] at hy
      obtain ⟨⟨w, T⟩, hw, rfl⟩ := hy
      have len := lawWith_leaves (Layer.advance_len ..) _ _ hw
      cases w with
      | none => obtain rfl := mem_lawWith_pure.1 hr; rfl
      | some v' =>
        obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
        exact (rounds_keep n _ _ _ _ r hr).1 (len v' rfl ▸ le)
    exact ⟨fun le => (key (by omega)).trans (if_neg (by omega)), fun _ e => (key e.le).trans (if_pos e)⟩

/-- The replies of the first round are the sums of the messages of honest code on the empty view. -/
theorem run_first (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) :
    ∀ r ∈ (lawWith (rh X) (p.run X) (Real.first hid, fun _ => none)).support, ∃ (ν : G.H → G.Dg) (o : G.H → G.Sent) (z : G.H → ℕ → G.K.Λ),
      (∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν ⟨r.1.1, []⟩ 0 j (z j) else 0) ∧
      ∀ x, p.prog.round x = 1 → r.1.2.1 x = sums p ⟨r.1.1, []⟩ 0 o (.prog x) := by
  intro r hr
  obtain ⟨r0, h0, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := call_pure (c := .fix fun _ => p.known) rfl h0
  obtain ⟨r1, h1, hr⟩ := mem_lawWith_seq.1 hr
  have e1 := stores fits rfl r1 h1
  obtain ⟨d, hd, hr⟩ := mem_lawWith_seq.1 hr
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
  obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_call, rh_hash, PMF.mem_support_map_iff] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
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
  obtain ⟨o, ho, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨-, rd⟩ := sends_support (v := ⟨y.1, []⟩) (a := 0) _ _ (fun j l => l.2.2 1 = .joining (p.live ν j ⟨y.1, []⟩))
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
  have pos : 0 < p.prog.last := hP.depth.trans (depth_le_last _)
  obtain ⟨z, hz, -⟩ := rd.coins pos
  obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
  have k (x) (e : p.prog.round x = 1) := (rounds_keep (x := x) _ _ _ _ _ u hu).2 pos.ne' e
  obtain ⟨⟨e, _ | q⟩, _⟩ := u
  · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨ν, o.1, z, hz, k⟩
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨ν, o.1, z, hz, k⟩

/-- A note of the first round is the value of its code on the padded terms of its owner. -/
theorem first_note (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) {x : G.Place} {j value} (e : p.prog.role x = .note j value)
    (one : p.prog.round x = 1) : ∀ r ∈ (lawWith (rh X) (p.run X) (Real.first hid, fun _ => none)).support, ∃ w b,
      r.1.2.1 x = value w b (p.prog.atSums (paddedOf p hid p.salt ⟨r.1.1, []⟩ 0 j)) := fun r hr => by
  obtain ⟨ν, o, z, hz, k⟩ := run_first ok hP fits r hr
  rw [k x one, sums_listed hz ok hP fits ((when_round hP x).trans one) (j := j) (by simp only [Program.owner, e]), listed_note e]
  exact ⟨_, _, rfl⟩

/-- The table with the message `m` added to all pads of one pair. -/
def shifted (u : Sym2 G.H) (m : G.Msg) : G.Table ≃ G.Table where
  toFun t := { t with pad := fun r g w => t.pad r g w + if w = u then m else 0 }
  invFun t := { t with pad := fun r g w => t.pad r g w - if w = u then m else 0 }
  left_inv t := by simp
  right_inv t := by simp

/-- The padded term of an honest sender is uniform, if the place has one more honest sender. -/
theorem padded_uniform {j l : G.H} (hj : j ∉ G.corrupt) (hl : l ∉ G.corrupt) (lt : j < l) {y : G.Spot} (nb : ¬ y.IsBundle)
    (hy : p.prog.when y = v.len + 1) (sj : j ∈ p.prog.senders y) (sl : l ∈ p.prog.senders y) (g : Spot.V G y → ℝ≥0∞) :
    mean (unif G.Table) (fun hid => g (paddedOf p hid ν v a j y)) = mean (unif (Spot.V G y)) g := by
  have q : Quiet s(j, l) := fun i hi => by rcases Sym2.mem_iff.1 hi with rfl | rfl <;> assumption
  have move (t : G.Table) (c : Spot.V G y) : paddedOf p (shifted s(j, l) (Pi.single y c) t) ν v a j y = paddedOf p t ν v a j y + c := by
    have pad : padding p.prog ((shifted s(j, l) (Pi.single y c) t).mix p.known) v j (fun _ => True) y =
        padding p.prog (t.mix p.known) v j (fun _ => True) y + c := by
      simp only [Pack.padding_plain nb, filter_true]
      have mem : l ∈ (p.prog.senders y).erase j := mem_erase.2 ⟨lt.ne', sl⟩
      rw [← add_sum_erase _ _ mem, ← add_sum_erase _ _ mem, add_right_comm]
      congr 1
      · simp [signed, lt, Table.mix, q, shifted]
      · refine sum_congr rfl fun i hi => ?_
        have : s(j, i) ≠ s(j, l) := fun k => (mem_erase.1 hi).1 (Sym2.congr_right.1 k)
        simp only [Table.mix, shifted, Equiv.coe_fn_mk, if_neg this, add_zero]
    simp only [padded_eq, if_pos (And.intro hy sj), world, tab_honest hj, pad]
    rw [← add_assoc, add_right_comm _ c]
    rfl
  calc _ = mean (unif (Spot.V G y)) fun c => mean (unif G.Table) fun t => g (paddedOf p t ν v a j y + c) :=
        (mean_const ..).symm.trans (mean_congr _ fun c _ => by
          rw [← mean_unif_equiv (shifted s(j, l) (Pi.single y c))]; simp only [move])
    _ = _ := by
      rw [mean_comm]
      exact (mean_congr _ fun t _ => mean_unif_equiv (Equiv.addLeft _) g).trans (mean_const ..)

end SeedEngine.Proof.Honest
