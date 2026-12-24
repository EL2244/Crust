import DealtWrap.LowFirst.Proof.Lock
/-! # Step 4: the share of the free key -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] lock check Test Inside stored lockSum
variable {S : Setting} {g : Ctx S} {N n : ℕ} {j : Ideal S} {a : Slot S} {G : Group S} {x : Stored S} {r : Request S} {rq : Dig}
  {c : Fin 256 → ℤ} {psi : Vec 5 (ZMod M)} {κ m : K}

variable (G x m) in
/-- The stored attempt after the star's share `m` of the free key. -/
abbrev freeing : Stored S := { x with mores := update x.mores G.star ((x.mores G.star).1, m), opened := true }
variable (j a G x κ m) in
def freed : Ideal S := ({ j.1 with
  table := match x.settled with
    | some (.signed (_, some mask)) =>
      update j.1.table (.mask a κ (x.more.2 + ∑ l ∈ honest G.members, ((freeing G x m).mores l).2)) (some mask)
    | _ => j.1.table
  stores := update j.1.stores a (some (freeing G x m)) }, j.2)
/-- On a true attempt the star passes step 4 only on the true key, after all locks, and on a pass. -/
def Ripe (j : Ideal S) (a : Slot S) (G : Group S) (x : Stored S) (κ : K) : Prop := ∀ y, x.settled = some (.signed y) →
  ∃ r rq c, Done G x (j.1.log.records a) r rq c ∧ r.dg = x.dg ∧ κ = lockSum G x r rq c ∧ ∀ w ∈ j.2.2 a, y.2 = some w.masks.1
theorem ripe (good : g.Good) (I : Inv g N n j) (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x)
    (old : j.1.log.records a G.star = some ⟨r, rq, .locked c psi⟩) {ct p} (h1 : j.1.table (.digL a κ ct) = some (j.1.log.kept a G.star).1)
    (h2 : j.1.table (.padL a κ) = some p) (test : Test g.A g.t c (j.1.log.kept a G.star).2 psi (ct - p).vals) (u : G.lowFirst) :
    Ripe j a G x κ := fun y e => by
  have t := I.tries a G hG x hx
  obtain ⟨msg, w, hw, al, ey, f⟩ := t.signed y e
  rw [t.keeps y e w hw _ old nofun] at h1 test
  obtain ⟨r', rq', c', y', d, e'⟩ := not_not.1 fun no => t.sealed u no κ ct h1
  cases old.symm.trans (d _ (I.sets _ G hG).star)
  obtain ⟨a1, a2⟩ := t.unlocked u r rq c y d e w hw
  obtain ⟨rfl, rfl⟩ := (a2 _ _).1 h1
  obtain ⟨z, hz, q⟩ := al _ (I.sets _ G hG).star
  cases old.symm.trans hz
  refine ⟨r, rq, c, d, congrArg Request.dg q, rfl, fun w' hw' => ?_⟩
  cases hw.symm.trans hw'
  obtain ⟨e1, e2, ins⟩ := (f _ old).2 _ _ rfl
  rw [Option.some.inj (h2.symm.trans a1), sub_sub_cancel, Lock.textV_vals] at test
  rw [Guard, if_pos u] at ins
  rw [ey, signed_view, u, ← e1] at e2
  obtain ⟨o, ho⟩ := (I.records a _ _ old).2.2.2.2 c (.inr ⟨_, rfl⟩)
  have pass : Passes .L g.A g.t c ((w.drawn g.A).view .L g.s c) := by
    rw [e2] at ins test
    rw [ho] at ins
    unfold Inside at ins
    rw [Passes, show stored .L g.A g.t c ((w.drawn g.A).view .L g.s c) = (w.drawn g.A).V by
      rw [ho]; exact Main.sameStored g.A g.s o _ _ _ good.short.1 ins]
    exact test
  rw [ey, u]
  unfold signedAt
  dsimp only
  rw [← e1, if_pos (by exact pass)]
theorem freed_table (z) : (freed j a G x κ m).1.table z = j.1.table z ∨ (∃ y, x.settled = some (.signed y)) ∧
    z = .mask a κ (x.more.2 + ∑ l ∈ honest G.members, ((freeing G x m).mores l).2) := by
  rcases e : x.settled with _ | ⟨v, _ | mask⟩ | _
  iterate 2 exact .inl (by simp only [freed, e])
  swap; · exact .inl (by simp only [freed, e])
  by_cases q : z = .mask a κ (x.more.2 + ∑ l ∈ honest G.members, ((freeing G x m).mores l).2)
  · exact .inr ⟨⟨_, rfl⟩, q⟩
  · exact .inl (by simp only [freed, e]; exact update_of_ne q ..)
theorem inv_freed (I : Inv g N n j) (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x)
    (old : j.1.log.records a G.star = some ⟨r, rq, .locked c psi⟩) (rp : Ripe j a G x κ) : Inv g N n (freed j a G x κ m) := by
  have tb (z : Oracle S) (h : ∀ κ κ', z ≠ .mask a κ κ') : (freed j a G x κ m).1.table z = j.1.table z :=
    (freed_table z).resolve_right fun q => h _ _ q.2
  have val (z) : (freed j a G x κ m).1.table.value z = j.1.table.value z := by
    cases z <;> first | rfl | exact tb _ (by nofun)
  have here : (freed j a G x κ m).1.stores a = some (freeing G x m) := update_self a _ j.1.stores
  have st {b y} (h : y ∈ (freed j a G x κ m).1.stores b) : (b = a ∧ y = freeing G x m) ∨ (b ≠ a ∧ y ∈ j.1.stores b) := by
    by_cases e : b = a
    · subst e; exact .inl ⟨rfl, (Option.some.inj (here.symm.trans h)).symm⟩
    · exact .inr ⟨e, (update_of_ne e ..).symm.trans h⟩
  have back {b y} (h : y ∈ (freed j a G x κ m).1.stores b) : ∃ y' ∈ j.1.stores b, y'.dg = y.dg ∧ y'.dgV = y.dgV ∧ y'.settled = y.settled :=
    (st h).elim (fun e => ⟨x, e.1 ▸ hx, by rw [e.2], by rw [e.2], by rw [e.2]⟩) fun e => ⟨y, e.2, rfl, rfl, rfl⟩
  have up (b) (h : j.1.stores b ≠ none) : (freed j a G x κ m).1.stores b ≠ none := by
    by_cases e : b = a
    · rw [e, here]; nofun
    · exact (update_of_ne e ..).trans_ne h
  refine ⟨le_trans (add_le_add (Set.encard_le_encard fun d hd => ?_) le_rfl) I.room,
    fun z z' d b b' => by rw [val, val]; exact I.apart z z' d b b', fun n G' h => ?_, I.vectors, I.ready, fun b h => ?_, fun b h => ?_,
    fun b l y h => ?_, fun b G' hG' y hy => ?_, I.spoils, fun b b' n e e' y hy y' hy' s s' => ?_, fun e he => ?_⟩
  · rcases hd with ⟨z, h⟩ | ⟨b, y, h, e⟩
    · exact .inl ⟨z, (val z).symm.trans h⟩
    · obtain ⟨y', a1, a2, a3, -⟩ := back h
      exact .inr ⟨b, y', a1, a2 ▸ a3 ▸ e⟩
  · have := I.sets n G' h
    exact ⟨this.star, this.size, this.loads, this.form, this.sum, fun u v => (tb _ (by nofun)).trans (this.set u v),
      fun u v κ => (tb _ (by nofun)).trans_ne (this.shut u v κ)⟩
  · obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨y', a1, -⟩ := back e
    exact I.stores b (by rw [show j.1.stores b = _ from a1]; nofun)
  · exact I.unstored b (by_contra fun c => up b c h)
  · have := I.records b l y h
    exact ⟨up _ this.1, this.2.1, (tb _ (by nofun)).trans this.2.2.1, this.2.2.2⟩
  · rcases st hy with ⟨rfl, rfl⟩ | ⟨ne, hy⟩
    · cases hG.symm.trans hG'
      have t := I.tries b G hG x hx
      have ls : lockSum G (freeing G x m) = lockSum G x := by funext r rq c; rw [lockSum, lockSum]
      refine ⟨fun u => (tb _ (by nofun)).trans (t.digV u), fun u k ct d => (tb _ (by nofun)).trans_ne (t.shut u k ct d), fun u => ?_,
        t.waiting, t.signed, t.spoiled, fun u r rq c v mask d e => ?_, t.keeps, fun u no κ ct => (tb _ (by nofun)).trans_ne
          (t.sealed u no κ ct), fun u r rq c y d e w hw => ?_, fun _ => ⟨_, old, _, _, rfl⟩, fun _ y e => ?_⟩
      · obtain ⟨w, hw, a1, a2, a3⟩ := t.opened u
        exact ⟨w, hw, (tb _ (by nofun)).trans a1, fun v => (tb _ (by nofun)).trans (a2 v), fun k ct d => by
          rw [tb _ (by nofun)]; exact a3 k ct d⟩
      · rw [ls, tb _ (by nofun)]; exact t.released u r rq c v mask d e
      · rw [ls, tb _ (by nofun)]
        exact ⟨(t.unlocked u r rq c y d e w hw).1, fun κ ct => by rw [tb _ (by nofun)]; exact (t.unlocked u r rq c y d e w hw).2 κ ct⟩
      · obtain ⟨r', rq', c', d, -, rfl, ms⟩ := rp y e
        refine ⟨r', rq', c', d, fun w hw => ?_⟩
        have e' : x.settled = some (.signed (y.1, some w.masks.1)) := by rw [← ms w hw]; exact e
        rw [ls]
        simp only [freed, e']
        exact update_self (Oracle.mask b _ _) _ j.1.table
    · have t := I.tries b G' hG' y hy
      exact t.carry (fun z hz => tb z (by rintro _ _ rfl; exact ne hz.symm)) (fun u => (tb _ (by nofun)).trans (t.digV u)) rfl rfl rfl
        le_rfl (fun _ _ _ => rfl) rfl rfl rfl rfl rfl
  · obtain ⟨z, a1, -, -, a2⟩ := back hy
    obtain ⟨z', a1', -, -, a2'⟩ := back hy'
    exact I.places b b' n e e' z a1 z' a1' (a2.trans s) (a2'.trans s')
  · obtain ⟨b, G', hG', y, hy, r⟩ := I.log e he
    by_cases q : b = a
    · subst q
      cases hx.symm.trans hy
      cases hG.symm.trans hG'
      exact ⟨b, G, hG, _, here, r⟩
    · exact ⟨b, G', hG', y, (update_of_ne q ..).trans hy, r⟩
theorem potential_freed (hx : j.1.stores a = some x) : Ψ (freed j a G x κ m) = Ψ j := by
  have e (b) : (freed j a G x κ m).1.stores b = none ↔ j.1.stores b = none := by
    by_cases c : b = a
    · subst c; simp [freed, hx]
    · simp only [freed, update_of_ne c]
  have early (z) : (freed j a G x κ m).1.Early z ↔ j.1.Early z := by cases z <;> first | exact e _ | rfl
  refine congrArg (fun E : Set (Oracle S) => E.encard * guess S) (Set.ext fun z => ?_)
  simp only [Set.mem_ofPred_eq, early]
  refine and_congr_left fun hz => ?_
  rw [(freed_table z).resolve_right fun q => by rw [q.2] at hz; cases hx.symm.trans hz]
/-- The hidden values with the star's share `m` of the free key. -/
def putFree (a : Slot S) (G : Group S) (h : Hid S) (m : K) : Hid S :=
  h.putTry a ((h.2 a).1, update (h.2 a).2 G.star (((h.2 a).2 G.star).1, m))
theorem real_freed (good : g.Good) (I : Inv g N n j) (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x) (new : ¬ x.opened)
    (u : G.lowFirst) (rp : Ripe j a G x κ) (h) : (freed j a G x κ m).real g h = j.real g (putFree a G h m) := by
  let p' := (freed j a G x κ m).at h a G (freeing G x m)
  let p := j.at (putFree a G h m) a G x
  have ht : p.ht = ((h.2 a).1, update (h.2 a).2 G.star (((h.2 a).2 G.star).1, m)) := update_self a _ h.2
  have w : p'.w = p.w := by simp only [p', p, putFree, Hid.putTry, update_self]; rfl
  have part : p'.part = p.part := funext fun l => by
    rw [Spot.part, Spot.part, ht]
    by_cases q : l = G.star
    · subst q; simp only [update_self]; rfl
    · simp only [update_of_ne q]; rfl
  have raw (l) (q : l ≠ G.star) : p'.raw g l = p.raw g l := by
    have : p'.mask g l = p.mask g l := by
      rw [Spot.mask, Spot.mask, Spot.bare, Spot.bare, part, ht]
      simp only [update_of_ne q]; rfl
    rw [Spot.raw, Spot.raw, part, this]
  have others : p'.others g = p.others g := congrArg (x.outside + ·) (sum_congr rfl fun l hl => raw l (ne_of_mem_erase hl))
  have kw : p'.kw = p.kw := by rw [Spot.kw, Spot.kw, part]
  have total : p'.totalAt = p.totalAt := funext fun κ => by rw [Spot.totalAt, Spot.totalAt, kw, w]; rfl
  have key : p'.key g = p.key g := by rw [Spot.key, Spot.key, others, total, ht]; rfl
  have free : p'.free = p.free := funext fun l => by
    rw [Spot.free, Spot.free, if_neg fun c => c.2 rfl, ht]
    by_cases q : l = G.star
    · subst q; rw [if_pos ⟨rfl, new⟩]; simp only [p', update_self]
    · rw [if_neg fun c => q c.1]; simp only [p', update_of_ne q]; rfl
  have same : p'.view g = p.view g := view_of rfl rfl rfl (funext fun l => by
    rw [Spot.share, Spot.share, key, total, others]
    by_cases q : l = G.star
    · exact (if_pos q).trans (if_pos q).symm
    · exact (if_neg q).trans ((raw l q).trans (if_neg q).symm)) kw rfl w key rfl
    (fun l q => congrArg Prod.fst (update_of_ne q ..)) free
  have here := spot_of (j := freed j a G x κ m) hG (update_self a _ j.1.stores) h
  have sp (b) : ((freed j a G x κ m).spot h b).map (Spot.view g) = (j.spot (putFree a G h m) b).map (Spot.view g) := by
    by_cases q : b = a
    · subst q; rw [here, spot_of hG hx, Option.map_some, Option.map_some, same]
    · simp only [Ideal.spot, freed, putFree, Hid.putTry, update_of_ne q]; rfl
  refine Prod.ext (real_congr (fun _ => rfl) sp) (funext fun z => ?_)
  change ((freed j a G x κ m).dealt g h z).or ((freed j a G x κ m).1.table z) = (j.dealt g (putFree a G h m) z).or (j.1.table z)
  rw [dealt_congr (j := j) (j' := freed j a G x κ m) (h := putFree a G h m) (h' := h) (fun _ => rfl) sp]
  rcases freed_table (j := j) (a := a) (G := G) (x := x) (κ := κ) (m := m) z with e | ⟨⟨y, e⟩, rfl⟩
  · rw [e]
  obtain ⟨r, rq, c, d, dg, k, -⟩ := rp y e
  have k1 : κ = p.key g := by
    rw [k, lockSum]; exact (Spot.key_done good (I.known hG hx _ _ _) d dg).symm
  have k2 : x.more.2 + ∑ l ∈ honest G.members, ((freeing G x m).mores l).2 = p.kappa := by
    rw [Spot.kappa, ← free]
    exact congrArg (x.more.2 + ·) (sum_congr rfl fun l _ => (if_neg fun c => c.2 rfl).symm)
  rw [Ideal.dealt, spot_of hG hx, Option.bind_some, if_pos ⟨⟨k1, u⟩, k2⟩, Option.some_or, Option.some_or]

theorem answers_fourth (rd : Reads) (i : Party S) (a : Slot S) (κ ctV) : Answers (.fourth i a κ ctV) :=
    fun g N good n j I F F' one H => by
  have log (h) : (j.real g h).1.log = j.1.log := rfl
  rcases hG : j.1.sets a.1 with _ | G
  · exact quiet none I H (fun h => by simp only [answer, real_unset hG]) (by simp only [simulate, hG])
  rcases hx : j.1.stores a with _ | x
  · exact quiet none I H (fun h => by simp only [answer, real_sets hG, real_unstored hx]) (by simp only [simulate, hG, hx])
  rcases old : j.1.log.records a i with _ | ⟨r, rq, _ | _ | ⟨c, psi⟩⟩
  iterate 3 exact quiet none I H (fun h => by simp only [answer, real_sets hG, real_entries hG hx, log, old]) (by simp only [simulate, hG, hx, old])
  let p : Prog (Oracle S) Oracle.Answer (Dig × Text 1536 19) := do pure (← call (.digL a κ ctV), ← call (.padL a κ))
  let ok (y : Dig × Text 1536 19) : Prop :=
    y.1 = (j.1.log.kept a i).1 ∧ Test g.A g.t c (j.1.log.kept a i).2 psi (ctV - y.2).vals ∧ G.lowFirst
  let F₁ (y : (Dig × Text 1536 19) × Real S) : ℝ≥0∞ := if ok y.1 then (y.2.1.entries a).elim 0 fun en => F (some (en.more i).2, y.2)
    else F (none, y.2)
  let F₂ (y : (Dig × Text 1536 19) × Table S) : ℝ≥0∞ := if ok y.1 then if i = G.star ∧ ¬ x.opened then
    mean (unif K) fun m => F' (some m, freed (j.withTable y.2) a G x κ m) else F' (some (x.mores i).2, j.withTable y.2)
    else F' (none, j.withTable y.2)
  have e1 (h) : mean (realHost g (.fourth i a κ ctV) (j.real g h)) F =
      mean (lawWith tab p (j.real g h).2) fun y => F₁ (y.1, (j.real g h).1, y.2) := by
    rw [mean_realHost]
    simp only [answer, real_sets hG, real_entries hG hx, log, old, p, mean_lawWith_call_seq, mean_lawWith_pure, F₁, Option.elim_some]
    refine congrArg _ (funext fun y => congrArg _ (funext fun y' => ?_))
    by_cases q : ok (y.1, y'.1)
    · rw [if_pos q, if_pos (by exact q)]
    · rw [if_neg q, if_neg (by exact q)]
  have e2 : mean (idealHost g (.fourth i a κ ctV) j) F' = mean (lawWith tab p j.1.table) F₂ := by
    rw [mean_idealHost]
    simp only [simulate, hG, hx, old, p, mean_lawWith_seq, lawWith_call, mean_lawWith_pure, F₂]
    simp only [low_look g, mean_map]
    refine congrArg _ (funext fun y => congrArg _ (funext fun y' => ?_))
    by_cases q : ok (y.1, y'.1)
    · rw [if_pos q, if_pos q]
      by_cases st : i = G.star ∧ ¬ x.opened
      · rw [if_pos st, if_pos st]
        obtain ⟨rfl, -⟩ := st
        simp only [mean_lawWith_sample_seq, mean_lawWith_pure]; rfl
      · rw [if_neg st, if_neg st, mean_lawWith_pure]
    · rw [if_neg q, if_neg q, mean_lawWith_pure]
  have := rd.run g good (p := p) (k := 2) (n := n) ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    (I.mono _ _ _ (Nat.add_le_add_left (by decide : 2 ≤ 5) n)) (F := F₁) (F' := F₂)
    (fun ⟨y, u⟩ => by
      unfold F₁; split_ifs; swap; · exact one _
      cases u.1.entries a; exacts [zero_le, one _]) fun y hy I' => by
      by_cases q : ok y.1
      swap
      · simp only [F₁, F₂, if_neg q]
        exact H none _ I'
      obtain ⟨y1, h1, hy⟩ := mem_lawWith_seq.1 hy
      obtain ⟨y2, h2, hy⟩ := mem_lawWith_seq.1 hy
      cases mem_lawWith_pure.1 hy
      rw [lawWith_call] at h1 h2
      have hG' : (j.withTable y2.2).1.sets a.1 = some G := hG
      have hx' : (j.withTable y2.2).1.stores a = some x := hx
      simp only [mean_reals, F₁, F₂, if_pos q, real_entries hG' hx', Option.elim_some]
      by_cases st : i = G.star ∧ ¬ x.opened
      · rw [if_pos st, ← mean_add_const]
        obtain ⟨rfl, new⟩ := st
        have rp := ripe good I' hG' hx' old (tab_grows h2 _ _ (q.1 ▸ tab_holds h1)) (tab_holds h2) q.2.1 q.2.2
        rw [mean_redraw (fun h : Hid S => ((h.2 a).2 G.star).2) (putFree a G)
          (fun _ _ => by simp only [putFree, Hid.putTry, update_idem, update_self, update_eq_self])
          (fun _ _ => by simp only [putFree, Hid.putTry, update_self])]
        refine mean_mono _ fun m _ => ?_
        have := H (some m) _ (inv_freed (m := m) I' hG' hx' old rp)
        rw [potential_freed hx', mean_reals] at this
        refine le_of_eq_of_le (congrArg _ (funext fun h => ?_)) this
        rw [real_freed good I' hG' hx' new q.2.2 rp]
        refine congrArg (fun v => F (some v, _)) ((if_pos ⟨rfl, new⟩).trans ?_)
        simp only [putFree, Hid.putTry, update_self]
      · rw [if_neg st]
        have := H (some (x.mores i).2) _ I'
        rw [mean_reals] at this
        exact le_of_eq_of_le (congrArg _ (funext fun h => congrArg (fun v => F (some v, _)) (if_neg st))) this
  rw [mean_reals] at this ⊢
  simp only [e1, e2]
  exact this.trans (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 (by decide : 2 ≤ 5)) le_rfl))
end DealtWrap.LowFirst
