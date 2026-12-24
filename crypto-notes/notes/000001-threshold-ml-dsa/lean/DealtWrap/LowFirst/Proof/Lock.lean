import DealtWrap.LowFirst.Proof.LockSpot
import DealtWrap.Main
/-! # Step 3, in both forms -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] lock check Test Passes Inside stored
namespace Lock
variable {S : Setting} {g : Ctx S} {N n : ℕ} {j : Ideal S} {a : Slot S} {i : Party S} {G : Group S} {x : Stored S} {r : Request S}
  {rq dgV : Dig} {k : Bits} {w1 : Vec 6 (ZMod 16)} {c : Fin 256 → ℤ} {psi : Vec 5 (ZMod M)} {m : K} {T : Table S}

variable (j a i x r rq c psi m T) in
/-- The state after the lock `m`, with the table `T`. -/
def after : Ideal S := ({ j.1 with
  table := T, stores := update j.1.stores a (some { x with sent := update x.sent i m }), log := j.1.log.put a i ⟨r, rq, .locked c psi⟩ }, j.2)
variable (j a i G x r rq c psi) in
/-- The lock completes the attempt on the true view. -/
def Last : Prop :=
  (∀ l ∈ honest G.members, (j.1.log.put a i ⟨r, rq, .locked c psi⟩).records a l = some ⟨r, rq, .locked c psi⟩) ∧ psi = x.psi
variable (i G x r rq c psi m) in
abbrev total : K := ∑ l ∈ honest G.members, update x.sent i m l + lock G.vector rq r.dg c psi G.outside x.outside
variable (j a i G x r rq c psi m T) in
/-- The table changes only if the lock completes a true attempt, and only at the points of its key. -/
def Sets : Prop := ∀ z, T z = j.1.table z ∨ Last j a i G x r rq c psi ∧ (∃ y, x.settled = some (.signed y)) ∧
  (¬ G.lowFirst ∧ z = .stream a (total i G x r rq c psi m) ∨ G.lowFirst ∧ (z = .padL a (total i G x r rq c psi m) ∨
    z = .digL a (total i G x r rq c psi m) x.ctV ∧ T.value z = some x.dgV))
/-- No lock sets a value here. -/
def Plain : Oracle S → Prop | .stream .. | .padL .. | .digL .. => False | _ => True
theorem near (s : Sets j a i G x r rq c psi m T) :
    Near j (after j a i x r rq c psi m T) a i ⟨r, rq, .locked c psi⟩ { x with sent := update x.sent i m } :=
  ⟨rfl, rfl, rfl, fun z hz => (s z).resolve_right (by rintro ⟨-, -, ⟨-, rfl⟩ | ⟨-, rfl | ⟨rfl, -⟩⟩⟩ <;> exact hz rfl), fun _ _ => rfl, le_rfl,
    fun _ _ _ _ _ _ _ => rfl⟩
theorem last_of (mem : i ∈ honest G.members) {r' rq' c'} (d : Done G { x with sent := update x.sent i m }
    ((j.1.log.put a i ⟨r, rq, .locked c psi⟩).records a) r' rq' c') : r' = r ∧ rq' = rq ∧ c' = c ∧ Last j a i G x r rq c psi := by
  cases (put_self ..).symm.trans (d i mem)
  exact ⟨rfl, rfl, rfl, d, rfl⟩
theorem inv_after (I : Inv g N n j) (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x)
    (old : j.1.log.records a i = some ⟨r, rq, .picked k dgV w1 c⟩) (s : Sets j a i G x r rq c psi m T)
    (guard : ∀ w ∈ j.2.2 a, j.1.log.All (honest G.members) a (fun _ => True) → k = x.outside.1.1 + ∑ l ∈ honest G.members, x.key l →
      dgV = x.dgV → w1 = (w.drawn g.A).w1 → Guard g G.lowFirst c (w.drawn g.A) psi)
    (one : ¬ G.lowFirst → Last j a i G x r rq c psi → ∀ v mask, x.settled = some (.signed (v, some mask)) →
      T (.stream a (total i G x r rq c psi m)) = some mask)
    (two : G.lowFirst → Last j a i G x r rq c psi → ∀ y, x.settled = some (.signed y) → ∀ w ∈ j.2.2 a,
      T (.padL a (total i G x r rq c psi m)) = some (x.ctV - w.textV g.A) ∧ T (.digL a (total i G x r rq c psi m) x.ctV) = some x.dgV) :
    Inv g N n (after j a i x r rq c psi m T) := by
  obtain ⟨-, slot, has, mem, ball⟩ := I.records a i _ old
  have t := I.tries a G hG x hx
  have H := near s
  have all (p) := all_same (s := honest G.members) (p := p) (x := ⟨r, rq, .locked c psi⟩) old rfl
  have nd (r' rq' c') := not_done (mem G hG).1 old (fun _ _ e => by cases e) x r' rq' c'
  have tb (z) (h : Plain z) : T z = j.1.table z := (s z).resolve_right (by rintro ⟨-, -, ⟨-, rfl⟩ | ⟨-, rfl | ⟨rfl, -⟩⟩⟩ <;> exact h)
  have star {z} (h : z ∈ (j.1.log.put a i ⟨r, rq, .locked c psi⟩).records a G.star) :
      (G.star = i ∧ z = ⟨r, rq, .locked c psi⟩) ∨ z ∈ j.1.log.records a G.star := by
    by_cases e : G.star = i
    · rw [e, Option.mem_def, put_self] at h; exact .inl ⟨e, (Option.some.inj h).symm⟩
    · exact .inr ((put_ne _ _ e _).symm.trans h)
  have shut := fun u => t.sealed u fun ⟨_, _, _, _, d, _⟩ => nd _ _ _ d
  refine H.inv I hG hx rfl rfl (fun z d hz => ?_) slot has (mem G hG) ?_ (fun y hy => by cases old.symm.trans hy; rfl) (fun _ h => h)
    ⟨fun u => (H.table _ id).trans (t.digV u), fun u k ct d => (tb _ (by trivial)).trans_ne (t.shut (mt (all _).2 u) k ct d),
      fun u => ?_, fun u => ⟨(t.waiting u).1, fun z hz => ?_⟩, fun y u => ?_, fun n e u => ?_, fun u r' rq' c' v mask d e => ?_,
      fun y u w hw z hz nz => ?_, fun u no κ ct => ?_, fun u r' rq' c' y d e w hw => ?_, fun u => ?_,
      fun u y e => let ⟨_, _, _, d, _⟩ := t.freed u y e; (nd _ _ _ d).elim⟩ I.spoils (others_apart (x := x) I hx) fun _ => .inl
  · rcases s z with e | ⟨-, -, ⟨-, rfl⟩ | ⟨-, rfl | ⟨rfl, e⟩⟩⟩
    · left; cases z <;> first | exact hz | exact e.symm.trans hz
    · cases hz
    · cases hz
    · exact .inr (.inr (Option.some.inj (hz.symm.trans e)))
  · rintro c' (⟨_, _, _, e⟩ | ⟨_, e⟩) <;> cases e
    exact ball c (.inl ⟨_, _, _, rfl⟩)
  · obtain ⟨w, hw, a1, a2, a3⟩ := t.opened ((all _).1 u)
    exact ⟨w, hw, (tb _ (by trivial)).trans a1, fun v => (tb _ (by trivial)).trans (a2 v), fun k ct d => by
      rw [← a3 k ct d, ← tb (.dig a k ct d) trivial]; rfl⟩
  · rcases star hz with ⟨e, -⟩ | hz
    · cases ((t.waiting u).2 _ (e ▸ old)).2
    · exact (t.waiting u).2 z hz
  · obtain ⟨msg, w, hw, al, ey, f⟩ := t.signed y u
    refine ⟨msg, w, hw, (all _).2 al, ey, fun z hz => ?_⟩
    rcases star hz with ⟨e, rfl⟩ | hz
    · refine ⟨nofun, fun c' psi' q => ?_⟩
      cases q
      obtain ⟨e1, e2, e3, e4, e5⟩ := (f _ (e ▸ old)).1 _ _ _ _ rfl
      exact ⟨e4, e5, guard w hw al.any e1 e2 e3⟩
    · exact f z hz
  · obtain ⟨a1, a2, a3, w, hw, ee, f⟩ := t.spoiled n e u
    refine ⟨a1, fun msg => mt (all _).1 (a2 msg), a3.imp (fun q => ?_) (all _).2, w, hw, ee, fun z hz => ?_⟩
    · obtain ⟨z, hz, ne⟩ := q
      by_cases e : G.star = i
      · cases (e ▸ old : j.1.log.records a G.star = _).symm.trans hz
        exact ⟨⟨r, rq, .locked c psi⟩, by rw [e]; exact put_self .., ne⟩
      · exact ⟨z, (put_ne _ _ e _).trans hz, ne⟩
    · rcases star hz with ⟨e, rfl⟩ | hz
      · refine ⟨nofun, fun c' q => ?_⟩
        rcases q with ⟨_, _, _, q⟩ | ⟨_, q⟩ <;> cases q
        exact (f _ (e ▸ old)).2 c (.inl ⟨_, _, _, rfl⟩)
      · exact f z hz
  · obtain ⟨rfl, rfl, rfl, l⟩ := last_of (mem G hG).1 d
    have := one u l v mask e
    rwa [l.2] at this
  · rcases star hz with ⟨e, -⟩ | hz
    · exact t.keeps y u w hw ⟨r, rq, .picked k dgV w1 c⟩ (e ▸ old) fun q => Step.noConfusion q
    · exact t.keeps y u w hw z hz nz
  · refine ((s _).resolve_right fun ⟨l, ⟨y, e⟩, _⟩ => no ⟨r, rq, c, y, fun q hq => ?_, e⟩).trans_ne (shut u κ ct)
    exact (l.1 q hq).trans (by rw [l.2])
  · obtain ⟨rfl, rfl, rfl, l⟩ := last_of (mem G hG).1 d
    have := two u l y e w hw
    rw [l.2] at this
    refine ⟨this.1, fun κ ct => ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; exact this.2⟩⟩
    rcases s (.digL a κ ct) with q | ⟨-, -, ⟨-, q⟩ | ⟨-, q | ⟨q, -⟩⟩⟩
    · exact (shut u κ ct (q.symm.trans h)).elim
    · cases q
    · cases q
    · obtain ⟨-, q1, q2⟩ := Oracle.digL.inj q
      exact ⟨by rw [q1, l.2]; rfl, q2⟩
  · obtain ⟨z, hz, e⟩ := t.late u
    by_cases q : G.star = i
    · exact ⟨⟨r, rq, .locked c psi⟩, by rw [q]; exact put_self .., _, _, rfl⟩
    · exact ⟨z, (put_ne _ _ q _).trans hz, e⟩

variable (a i G) in
def putHid (h : Hid S) (b : K) : Hid S := h.putTry a (putPart i G (h.2 a) b)
theorem spot_put (h b) : j.at (putHid a i G h b) a G x = withPart (j.at h a G x) i b := by
  simp only [Ideal.at, putHid, Hid.putTry, update_self, withPart, putPart_coins]
theorem real_after (good : g.Good) (I : Inv g N n j) (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x)
    (old : j.1.log.records a i = some ⟨r, rq, .picked k dgV w1 c⟩) (s : Sets j a i G x r rq c psi m T)
    (I' : Inv g N n (after j a i x r rq c psi m T)) (h b) (hm : m = b + known g (j.at h a G x) i r rq c psi) :
    (after j a i x r rq c psi m T).real g h = ({ (j.real g (putHid a i G h b)).1 with
      log := j.1.log.put a i ⟨r, rq, .locked c psi⟩ }, (j.real g (putHid a i G h b)).2) := by
  have here : (after j a i x r rq c psi m T).at h a G { x with sent := update x.sent i m } = judge (j.at h a G x) i r rq c psi m := by
    simp only [Ideal.at, after, judge, put_same]; rfl
  have same : ((after j a i x r rq c psi m T).at h a G { x with sent := update x.sent i m }).view g =
      (j.at (putHid a i G h b) a G x).view g := by rw [here, spot_put, hm]; exact (view_judge g c psi old b).2
  refine (near s).real hG hx rfl (fun _ q => (update_of_ne q ..).symm) same fun z => (s z).imp id fun ⟨l, ⟨y, e⟩, hz⟩ => ?_
  have d : Done G { x with sent := update x.sent i m } ((after j a i x r rq c psi m T).1.log.records a) r rq c :=
    fun q hq => (l.1 q hq).trans (by rw [l.2])
  have dg : r.dg = x.dg := by
    obtain ⟨_, _, -, al, -⟩ := (I.tries a G hG x hx).signed y e
    obtain ⟨z, hz, q⟩ := al i ((I.records a i _ old).2.2.2.1 G hG).1
    cases old.symm.trans hz
    exact congrArg Request.dg q
  have key : total i G x r rq c psi m = (j.at (putHid a i G h b) a G x).key g := by
    rw [← (view_keys same).2.1]
    refine Eq.trans ?_ (Spot.key_done good (I'.known hG (update_self a _ j.1.stores) (h.2 a).1.2 (h.1 a.1) (h.2 a)) d dg).symm
    rw [total, l.2]
  rcases hz with ⟨u, rfl⟩ | ⟨u, rfl | ⟨rfl, -⟩⟩ <;> rw [Ideal.dealt, spot_of hG hx, Option.bind_some]
  · rw [if_pos ⟨key, u⟩]; rfl
  · rw [if_pos ⟨key, u⟩]; rfl
  · rw [if_pos ⟨⟨key, u⟩, rfl⟩]; rfl
theorem lock_le (good : g.Good) (I : Inv g N n j) (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x)
    (old : j.1.log.records a i = some ⟨r, rq, .picked k dgV w1 c⟩) {T : K → Table S} (s : ∀ m, Sets j a i G x r rq c psi m (T m))
    (I' : ∀ m, Inv g N n (after j a i x r rq c psi m (T m))) {F : Option K × Real S → ℝ≥0∞} {F' : Option K × Ideal S → ℝ≥0∞}
    (H : ∀ r j', Inv g N n j' → mean (j'.reals g) (fun s => F (r, s)) ≤ F' (r, j') + Ψ j') :
    (mean (unif (Hid S)) fun h => F (some (sends g (j.at h a G x) i r rq c psi),
      { (j.real g h).1 with log := j.1.log.put a i ⟨r, rq, .locked c psi⟩ }, (j.real g h).2)) ≤
      (mean (unif K) fun m => F' (some m, after j a i x r rq c psi m (T m))) + Ψ j := by
  rw [← mean_add_const]
  refine le_trans (le_of_eq ?_) (mean_mono _ fun m _ => (near (s m)).potential hx ▸ H (some m) _ (I' m))
  simp only [mean_reals]
  refine Protocol.Lock.mean_shown (fun h : Hid S => Lock.part i G (h.2 a)) (fun h b => putHid a i G h b) (fun h b => ?_) (fun h b => ?_)
    (fun h => known g (j.at h a G x) i r rq c psi) _ _ fun h b => ?_
  · simp only [putHid, Hid.putTry, update_self, update_idem, part_back, update_eq_self]
  · simp only [putHid, Hid.putTry, update_self, part_got]
  · rw [spot_put]
    exact congrArg F (Prod.ext (congrArg some (view_judge g c psi (p := j.at h a G x) old b).1)
      (real_after good I hG hx old (s _) (I' _) h b rfl).symm)

/-! ## The two tables -/
variable (j a i G x r rq c psi m) in
def whole : Table S := match x.settled with
  | some (.signed (_, some mask)) =>
    if (∀ l ∈ honest G.members, (j.1.log.put a i ⟨r, rq, .locked c psi⟩).records a l = some ⟨r, rq, .locked c psi⟩) ∧ psi = x.psi then
      update j.1.table (.stream a (total i G x r rq c psi m)) (some mask) else j.1.table
  | _ => j.1.table
theorem whole_at (l : Last j a i G x r rq c psi) {v mask} (e : x.settled = some (.signed (v, some mask))) :
    whole j a i G x r rq c psi m = update j.1.table (.stream a (total i G x r rq c psi m)) (some mask) := by
  simp only [whole, e]; exact if_pos l
theorem sets_whole (u : ¬ G.lowFirst) : Sets j a i G x r rq c psi m (whole j a i G x r rq c psi m) := fun z => by
  rcases e : x.settled with _ | ⟨v, _ | mask⟩ | _
  iterate 2 exact .inl (by simp only [whole, e])
  swap; · exact .inl (by simp only [whole, e])
  by_cases l : Last j a i G x r rq c psi
  swap; · exact .inl (by simp only [whole, e]; exact congrFun (if_neg l) z)
  by_cases q : z = .stream a (total i G x r rq c psi m)
  · exact .inr ⟨l, ⟨_, rfl⟩, .inl ⟨u, q⟩⟩
  · exact .inl (by rw [whole_at l e, update_of_ne q])
variable (g j a i G x r rq c psi m) in
def lower : Table S := match x.settled with
  | some (.signed y) =>
    if (∀ l ∈ honest G.members, (j.1.log.put a i ⟨r, rq, .locked c psi⟩).records a l = some ⟨r, rq, .locked c psi⟩) ∧ psi = x.psi then
      update (update j.1.table (.padL a (total i G x r rq c psi m)) (some (x.ctV - .of 19 fun l => (stored .L g.A g.t c y.1 l).val / 16)))
        (.digL a (total i G x r rq c psi m) x.ctV) (some x.dgV) else j.1.table
  | _ => j.1.table
theorem lower_at (l : Last j a i G x r rq c psi) {y} (e : x.settled = some (.signed y)) : lower g j a i G x r rq c psi m =
    update (update j.1.table (.padL a (total i G x r rq c psi m)) (some (x.ctV - .of 19 fun l => (stored .L g.A g.t c y.1 l).val / 16)))
      (.digL a (total i G x r rq c psi m) x.ctV) (some x.dgV) := by
  simp only [lower, e]; exact if_pos l
theorem sets_lower (u : G.lowFirst) : Sets j a i G x r rq c psi m (lower g j a i G x r rq c psi m) := fun z => by
  rcases e : x.settled with _ | y | _
  · exact .inl (by simp only [lower, e])
  swap; · exact .inl (by simp only [lower, e])
  by_cases l : Last j a i G x r rq c psi
  swap; · exact .inl (by simp only [lower, e]; exact congrFun (if_neg l) z)
  by_cases q : z = .digL a (total i G x r rq c psi m) x.ctV
  · exact .inr ⟨l, ⟨_, rfl⟩, .inr ⟨u, .inr ⟨q, by
      rw [q, lower_at l e]; exact update_self (Oracle.digL a (total i G x r rq c psi m) x.ctV) _ _⟩⟩⟩
  by_cases q' : z = .padL a (total i G x r rq c psi m)
  · exact .inr ⟨l, ⟨_, rfl⟩, .inr ⟨u, .inl q'⟩⟩
  · exact .inl (by rw [lower_at l e, update_of_ne q, update_of_ne q'])
theorem textV_vals (w : Coins) : (w.textV g.A).vals = fun l => ((w.drawn g.A).V l).val / 16 :=
  Text.vals_of fun l => lt_of_le_of_lt (Nat.div_le_div_right (ZMod.val_lt _).le) (by norm_num [q])
end Lock
open Lock
variable {S : Setting}

theorem answers_third (rd : Reads) (i : Party S) (a : Slot S) (psi ctV) : Answers (.third i a psi ctV) :=
    fun g N good n j I F F' one H => by
  have log (h) : (j.real g h).1.log = j.1.log := rfl
  rcases hG : j.1.sets a.1 with _ | G
  · exact quiet none I H (fun h => by simp only [answer, real_unset hG]) (by simp only [simulate, hG])
  rcases hx : j.1.stores a with _ | x
  · exact quiet none I H (fun h => by simp only [answer, real_sets hG, real_unstored hx]) (by simp only [simulate, hG, hx])
  rcases old : j.1.log.records a i with _ | ⟨r, rq, _ | ⟨k, dgV, w1, c⟩ | _⟩
  rotate_left 3
  iterate 3 exact quiet none I H (fun h => by simp only [answer, real_sets hG, real_entries hG hx, log, old]) (by simp only [simulate, hG, hx, old])
  let p : Prog (Oracle S) Oracle.Answer (Dig × Text 1536 19) := do pure (← call (.digV a ctV), ← call (.padV a k))
  let ok (y : Dig × Text 1536 19) : Prop := y.1 = dgV ∧ Test g.A g.t c w1 psi (ctV - y.2).vals ∧ ¬ G.lowFirst
  let F₁ (y : (Dig × Text 1536 19) × Real S) : ℝ≥0∞ := if ok y.1 then (y.2.1.sets a.1).elim 0 fun gr => (y.2.1.entries a).elim 0 fun en =>
    F (some (lock (j.1.log.vector a.1 i) rq r.dg c psi (gr.share i) (en.share i)),
      { y.2.1 with log := j.1.log.put a i ⟨r, rq, .locked c psi⟩ }, y.2.2) else F (none, y.2)
  let F₂ (y : (Dig × Text 1536 19) × Table S) : ℝ≥0∞ := if ok y.1 then mean (unif K) fun m => F' (some m,
    after (j.withTable y.2) a i x r rq c psi m (whole (j.withTable y.2) a i G x r rq c psi m)) else F' (none, j.withTable y.2)
  have e1 (h) : mean (realHost g (.third i a psi ctV) (j.real g h)) F =
      mean (lawWith tab p (j.real g h).2) fun y => F₁ (y.1, (j.real g h).1, y.2) := by
    rw [mean_realHost]
    simp only [answer, real_sets hG, real_entries hG hx, log, old, p, mean_lawWith_call_seq, mean_lawWith_pure, F₁, Option.elim_some]
    refine congrArg _ (funext fun y => congrArg _ (funext fun y' => ?_))
    by_cases q : ok (y.1, y'.1)
    · rw [if_pos q, if_pos (by exact q)]
    · rw [if_neg q, if_neg (by exact q)]
  have e2 : mean (idealHost g (.third i a psi ctV) j) F' = mean (lawWith tab p j.1.table) F₂ := by
    rw [mean_idealHost]
    simp only [simulate, hG, hx, old, p, mean_lawWith_seq, lawWith_call, mean_lawWith_pure, F₂]
    simp only [low_look g, mean_map]
    refine congrArg _ (funext fun y => congrArg _ (funext fun y' => ?_))
    by_cases q : ok (y.1, y'.1)
    · rw [if_pos q, if_pos q]; simp only [mean_lawWith_sample_seq, mean_lawWith_pure]; rfl
    · rw [if_neg q, if_neg q, mean_lawWith_pure]
  have := rd.run g good (p := p) (k := 2) (n := n) ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    (I.mono _ _ _ (Nat.add_le_add_left (by decide : 2 ≤ 5) n)) (F := F₁) (F' := F₂)
    (fun ⟨y, u⟩ => by
      unfold F₁; split_ifs; swap; · exact one _
      cases u.1.sets a.1; · exact zero_le
      cases u.1.entries a; exacts [zero_le, one _]) fun y hy I' => by
      by_cases q : ok y.1
      · obtain ⟨y1, h1, hy⟩ := mem_lawWith_seq.1 hy
        obtain ⟨y2, h2, hy⟩ := mem_lawWith_seq.1 hy
        cases mem_lawWith_pure.1 hy
        rw [lawWith_call] at h1 h2
        have hG' : (j.withTable y2.2).1.sets a.1 = some G := hG
        have hx' : (j.withTable y2.2).1.stores a = some x := hx
        have t1 : y2.2 (.digV a ctV) = some dgV := tab_grows h2 _ _ (q.1 ▸ tab_holds h1)
        simp only [mean_reals, F₁, F₂, if_pos q, real_sets hG', real_entries hG' hx', Option.elim_some]
        refine lock_le good I' hG' hx' old (fun m => sets_whole q.2.2) (fun m => inv_after I' hG' hx' old (sets_whole q.2.2)
          (fun w hw all b1 b2 b3 => ?_) (fun _ l v mask e => by rw [whole_at l e]; exact update_self _ _ _) fun u => (q.2.2 u).elim) H
        have t := I'.tries a G hG' x hx'
        obtain ⟨w', hw', -, a2, -⟩ := t.opened all
        cases hw.symm.trans hw'
        have ct : (Oracle.digV a ctV : Oracle S) = .digV a x.ctV := I'.apart _ _ dgV trivial trivial t1 (b2 ▸ t.digV q.2.2)
        have test := q.2.1
        cases (Oracle.digV.inj ct).2
        have pad : y2.1 = x.ctV - w.textV g.A := Option.some.inj ((tab_holds h2).symm.trans (b1 ▸ a2 q.2.2))
        rw [show (y1.1, y2.1).2 = _ from pad, sub_sub_cancel, textV_vals, b3] at test
        rw [Guard, if_neg q.2.2]; exact test
      · simp only [F₁, F₂, if_neg q]
        exact H none _ I'
  rw [mean_reals] at this ⊢
  simp only [e1, e2]
  exact this.trans (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 (by decide : 2 ≤ 5)) le_rfl))

theorem answers_thirdLow (i : Party S) (a : Slot S) (psi) : Answers (.thirdLow i a psi) := fun g N good n j I F F' one H => by
  have log (h) : (j.real g h).1.log = j.1.log := rfl
  rcases hG : j.1.sets a.1 with _ | G
  · exact quiet none I H (fun h => by simp only [answer, real_unset hG]) (by simp only [simulate, hG])
  rcases hx : j.1.stores a with _ | x
  · exact quiet none I H (fun h => by simp only [answer, real_sets hG, real_unstored hx]) (by simp only [simulate, hG, hx])
  rcases old : j.1.log.records a i with _ | ⟨r, rq, _ | ⟨k, dgV, w1, c⟩ | _⟩
  rotate_left 3
  iterate 3 exact quiet none I H (fun h => by simp only [answer, real_sets hG, real_entries hG hx, log, old]) (by simp only [simulate, hG, hx, old])
  by_cases ok : G.lowFirst ∧ Inside psi
  swap
  · exact quiet none I H (fun h => by simp only [answer, real_sets hG, real_entries hG hx, log, old]; exact congrArg pure (if_neg ok))
      (by simp only [simulate, hG, hx, old, if_neg ok])
  have I' := I.mono _ _ _ (Nat.le_add_right n _)
  have e1 (h) : mean (realHost g (.thirdLow i a psi) (j.real g h)) F = F (some (sends g (j.at h a G x) i r rq c psi),
      { (j.real g h).1 with log := j.1.log.put a i ⟨r, rq, .locked c psi⟩ }, (j.real g h).2) := by
    rw [mean_realHost]
    simp only [answer, real_sets hG, real_entries hG hx, log, old, mean_lawWith_pure]
    rw [if_pos (by exact ok)]; rfl
  have e2 : mean (idealHost g (.thirdLow i a psi) j) F' = mean (unif K) fun m =>
      F' (some m, after j a i x r rq c psi m (lower g j a i G x r rq c psi m)) := by
    rw [mean_idealHost]
    simp only [simulate, hG, hx, old, if_pos ok, mean_lawWith_sample_seq, mean_lawWith_pure]; rfl
  rw [mean_reals, e2]
  simp only [e1]
  refine le_add_right (lock_le good I' hG hx old (fun m => sets_lower ok.1) (fun m => inv_after I' hG hx old (sets_lower ok.1)
    (fun _ _ _ _ _ _ => by rw [Guard, if_pos ok.1]; exact ok.2) (fun u => (u ok.1).elim) fun _ l y e w hw => ?_) H)
  rw [lower_at l e]
  refine ⟨(update_of_ne (by nofun) ..).trans ((update_self _ _ _).trans ?_), update_self _ _ _⟩
  obtain ⟨msg, w', hw', -, ey, f⟩ := (I.tries a G hG x hx).signed y e
  cases hw.symm.trans hw'
  have star := (I.sets _ G hG).star
  have facts : c = cOf g.H (muOf g.H g.a₀ g.t msg) (w.drawn g.A).w1 ∧ x.psi = y.1.2.1 := by
    by_cases q : G.star = i
    · exact ((f _ (q ▸ old)).1 _ _ _ _ rfl).2.2.2
    · exact ((f _ ((put_ne _ _ q _).symm.trans (l.1 _ star))).2 _ _ rfl).imp id And.left
  have ev : y.1 = (w.drawn g.A).view .L g.s c := by rw [ey, signed_view, ok.1, facts.1]; rfl
  obtain ⟨o, ho⟩ := (I.records a i _ old).2.2.2.2 c (.inl ⟨_, _, _, rfl⟩)
  have ins := ok.2
  rw [l.2, facts.2, ev, ho] at ins
  unfold Inside at ins
  rw [ev, ho, show stored .L g.A g.t (sampleInBall o) ((w.drawn g.A).view .L g.s (sampleInBall o)) = (w.drawn g.A).V from
    Main.sameStored g.A g.s o _ _ _ good.short.1 ins]
  rfl
end DealtWrap.LowFirst
