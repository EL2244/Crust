import SeedEngine.Proof.Honest
import SeedEngine.Proof.Game.MendAgreeLayer
/-! An honest batch with own lists that are not sent back runs as in the real world. -/
noncomputable section
namespace SeedEngine.Proof.Honest
open Common Finset Function Classical Setting Game
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
  {a : G.Replies} {o : G.H → G.Sent} {F fill strip : G.Fill} {α β : Type} {s : G.Real × Tb G}

/-! ## The coordinator that cuts strings -/

/-- The cut and the completion as one rule. -/
def joint (fill strip : G.Fill) : G.Fill := fun P j r sent e => fill P j r sent (strip P j r sent e)

variable (X F) in
/-- The host of the parties that complete strings. -/
def fh : (c : G.Call) → G.Real × Tb G → PMF (Call.Ans G c × G.Real × Tb G) := (realFilled X F).answer

theorem strip_step {d : G.Desk} {u : G.Real} (h : Layer.Knows d u) (c : G.Call) :
    ∃ (c' : G.Call) (g : Call.Ans G c' → Call.Ans G c × G.Desk), desk X strip c d = g <$> call c' ∧
      (fun r => ((g r.1).1, r.2)) <$> filling X fill c' u = filling X (joint fill strip) c u ∧
      Common.Leaves (fun r => Layer.Knows (g r.1).2 r.2) (filling X fill c' u) := by
  by_cases hc : ∃ i n e y, c = .reply i n e y
  · obtain ⟨i, n, e, y, rfl⟩ := hc
    refine ⟨_, _, rfl, (id_map _).trans ?_, ?_⟩ <;> simp only [filling]
    · split
      · next L hL => rw [h.live i n L hL]; rfl
      · next no => simp only [engine]
    · have k (e' : G.Str) : Common.Leaves (fun r : G.Sent × G.Real => Layer.Knows (d.sent i n r.1) r.2)
          (engine X (.reply i n e' y) u) := Layer.knows_reply h ..
      split <;> exact k _
  · obtain ⟨c', g, e, e', k⟩ := Layer.knows_step (X := X) (fill := strip) h c
    obtain rfl : c = c' := by cases c <;> exact (Prog.ask.inj e).1 |> fun z => by first | exact z | exact absurd ⟨_, _, _, _, rfl⟩ hc
    refine ⟨c, g, e, ?_, ?_⟩ <;> cases c <;> first | exact absurd ⟨_, _, _, _, rfl⟩ hc | exact e' | exact k

theorem stripped_eq (A : Prog G.Call (Call.Ans G) α) {d : G.Desk} (h : Layer.Knows d s.1) :
    (lawWith (realStripped X fill strip).answer A (d, s)).map Prod.fst = (lawWith (fh X (joint fill strip)) A s).map Prod.fst := by
  refine Layer.lawWith_abs_inv (h := under (fh X fill) (desk X strip)) Prod.snd (Inv := fun u => Layer.Knows u.1 u.2.1)
    (fun c u hu => ?_) (fun c u hu r hr => ?_) A (s := (d, s)) h
  · obtain ⟨c', g, e, e', -⟩ := strip_step (X := X) (fill := fill) (strip := strip) hu c
    simp only [under, e, lawWith_map, lawWith_call]
    simp only [fh, realFilled, under, ← e', lawWith_map, PMF.map_comp]
    exact (PMF.map_comp ..).trans (PMF.map_comp ..)
  · obtain ⟨c', g, e, -, k⟩ := strip_step (X := X) (fill := fill) (strip := strip) hu c
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rw [e] at hy
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    rw [lawWith_call] at hz
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact lawWith_leaves k _ w hw

/-! ## Two hosts on one program -/

theorem each_same {Q σ : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} (f : Fin n → Prog Q R β)
    (A : Fin n → σ → Prop) (same : ∀ j s, A j s → lawWith h' (f j) s = lawWith h (f j) s)
    (keep : ∀ j s, ∀ r ∈ (lawWith h (f j) s).support, ∀ j' ≠ j, A j' s → A j' r.2) {s : σ} (hA : ∀ j, A j s) :
    lawWith h' (each n f) s = lawWith h (each n f) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [each, lawWith_seq]
    rw [same 0 s (hA 0)]
    refine bind_congr_support _ fun r hr => ?_
    rw [ih (fun j => f j.succ) (fun j => A j.succ) (fun j => same j.succ)
      (fun j s r hr j' ne => keep j.succ s r hr j'.succ fun e => ne (Fin.succ_injective _ e))
      fun j => keep 0 s r hr _ (Fin.succ_ne_zero j) (hA _)]
    rfl

theorem inTurn_same {Q σ ι : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} [Fintype ι] (f : ι → Prog Q R β)
    (A : ι → σ → Prop) (same : ∀ j s, A j s → lawWith h' (f j) s = lawWith h (f j) s)
    (keep : ∀ j s, ∀ r ∈ (lawWith h (f j) s).support, ∀ j' ≠ j, A j' s → A j' r.2) {s : σ} (hA : ∀ j, A j s) :
    lawWith h' (inTurn f) s = lawWith h (inTurn f) s := by
  rw [inTurn, lawWith_map, lawWith_map, each_same _ (fun n => A ((Fintype.equivFin ι).symm n)) (fun n => same _)
    (fun n s r hr n' ne => keep _ s r hr _ ((Fintype.equivFin ι).symm.injective.ne ne)) fun n => hA _]

/-- Replies to a round. -/
def replying : G.Call → Bool
  | .reply .. => true
  | _ => false

theorem free_same {A : Prog G.Call (Call.Ans G) α} (h : A.Calls replying 0) (s : G.Real × Tb G) :
    lawWith (fh X F) A s = lawWith (rh X) A s := by
  induction A generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b (h b) s)
  | ask c k ih =>
    have e : fh X F c s = rh X c s := by cases c <;> first | rfl | exact absurd h.1 (Nat.not_succ_le_zero 0)
    show (fh X F c s).bind _ = (rh X c s).bind _
    rw [e]
    exact congrArg _ (funext fun r => ih r.1 ((h.2 r.1).mono (Nat.sub_le ..)) r.2)

theorem seq_same {A : Prog G.Call (Call.Ans G) α} {f : α → Prog G.Call (Call.Ans G) β}
    (h : lawWith (fh X F) A s = lawWith (rh X) A s)
    (k : ∀ r ∈ (lawWith (rh X) A s).support, lawWith (fh X F) (f r.1) r.2 = lawWith (rh X) (f r.1) r.2) :
    lawWith (fh X F) (A >>= f) s = lawWith (rh X) (A >>= f) s := by
  rw [lawWith_seq, lawWith_seq, h]
  exact bind_congr_support _ k

theorem hashing_free (q : Prog G.Hash (Hash.Ans G) α) : (hashing q).Calls replying 0 := by
  simpa [hashing] using Prog.Calls.via (o := fun _ => false) (o' := replying) (k := 0) (g := fun z => call (Call.hash z))
    (fun z => .call_zero (x := Call.hash z) rfl _) (.none q 0)

theorem inTurn_free {ι : Type} [Fintype ι] {f : ι → Prog G.Call (Call.Ans G) β} (h : ∀ i, (f i).Calls replying 0) :
    (inTurn f).Calls replying 0 := .map (.each (a := 0) fun _ => h _)

theorem ask_free (z : β) {f : G.H → Prog G.Call (Call.Ans G) β} (h : ∀ i, (f i).Calls replying 0) :
    (p.ask z f).Calls replying 0 := inTurn_free fun i => .ite (h i) trivial

theorem sends_free {f : G.H → Prog G.Call (Call.Ans G) G.Sent} (h : ∀ i, (f i).Calls replying 0) (y) :
    (p.sends X ν v f y).Calls replying 0 := inTurn_free fun i => .ite (h i) (.ite (.map (hashing_free _)) trivial)

/-- A reply changes the runs of its party only. -/
theorem reply_others (i n e y) (u : G.Real) :
    Common.Leaves (fun r => ∀ l ≠ i, r.2.runs l = u.runs l) (engine X (.reply i n e y) u) := by
  simp only [engine]
  split
  · split_ifs
    · refine Layer.ends_bind (Layer.ends_any _) fun a _ => ?_
      cases a with
      | none => exact fun l ne => put_ne _ ne ..
      | some w => exact Layer.ends_bind (Layer.ends_any _) fun _ _ l ne => put_ne _ ne ..
    · exact fun l ne => put_ne _ ne ..
  · exact fun _ _ => rfl

theorem sends_same {v' : G.View} {e : G.Str} (y : G.H → G.Entry) (lt : v.len < p.prog.last)
    (back : ∀ j, F p.prog j (v.len + 1) (o j).msg e = e) (rd : ∀ j, p.Honest j → Keeping p ν v j (o j) (s.1.runs j 1)) :
    lawWith (fh X F) (p.sends X ν v' (fun j => call (Call.reply j 1 e (y j))) y) s =
      lawWith (rh X) (p.sends X ν v' (fun j => call (Call.reply j 1 e (y j))) y) s := by
  refine inTurn_same _ (fun j s => p.Honest j → Keeping p ν v j (o j) (s.1.runs j 1)) (fun j s hs => ?_)
    (fun j s r hr l ne hl => ?_) rd
  · split_ifs with hj ht
    · obtain ⟨u, hu, eu⟩ := hs hj
      obtain rfl := eu lt
      rw [lawWith_call, lawWith_call]
      show under _ _ _ _ = under _ _ _ _
      simp only [under, filling, hu]
      rw [show F (p.live ν j v).req.prog j ((p.live ν j v).view.len + 1) (o j).msg e = e from back j]
    · exact free_same (.map (hashing_free _)) s
    · rfl
  · have : r.2.1.runs l = s.1.runs l := by
      split_ifs at hr with hj ht
      · obtain ⟨x, hx, rfl⟩ := mem_call hr
        exact lawWith_leaves (reply_others j 1 e (y j) s.1) _ x hx l ne
      · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
        rw [hashing_law, PMF.mem_support_map_iff] at hx
        obtain ⟨x, -, rfl⟩ := hx
        rfl
      · obtain rfl := mem_lawWith_pure.1 hr; rfl
    rwa [this]

/-- The rule gives each string of honest code back. -/
def Back (p : G.Plan) (F : G.Fill) : Prop := ∀ j r m sent, 1 ≤ r → r ≤ p.prog.last → p.Writes r m →
  (∀ x, p.prog.when x = r → p.prog.owner x = some j → m x = sent x) → F p.prog j r sent (p.write r m) = p.write r m

theorem rounds_same (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) (lead : p.lead ∈ p.prog.preparers) (back : Back p F) (n : ℕ)
    (e : v.len + n = p.prog.last) (ha : Along p hid v a) (hs : Glob p hid s.2 s) (rd : Ready X p hid ν v a o s) :
    lawWith (fh X F) (p.rounds X ν n v o a) s = lawWith (rh X) (p.rounds X ν n v o a) s := by
  induction n generalizing v o a s with
  | zero => rfl
  | succ n ih =>
    have lt : v.len < p.prog.last := by omega
    obtain ⟨z, hz, tz⟩ := rd.coins lt
    set m := p.prog.keep (v.len + 1) (sums p v a o) with hm
    have wr : p.Writes (v.len + 1) m := ⟨keep_keep .., _, _, follows_step ok hP fits ha hz, keep_more hP⟩
    have adv (j : G.H) : advance call X p.prog j v (o j).msg (p.write (v.len + 1) m) =
        call (Hash.chain (v.len + 1) v.now (p.write (v.len + 1) m)) >>= tail p.prog j v m :=
      advance_eq (fits.read _ _ (Nat.le_add_left ..) lt wr) (keep_keep ..) fun x a b => lists_stand hP hz a b
    refine seq_same (free_same (hashing_free _) _) fun w hw => ?_
    rw [hashing_law, adv, PMF.mem_support_map_iff] at hw
    obtain ⟨y, mem, rfl⟩ := hw
    obtain ⟨b, hb, hy⟩ := mem_lawWith_seq.1 mem
    rw [lawWith_call] at hb
    obtain ⟨ky, ex, z', tz', ey⟩ := tail_support _ _ _ _ _ y hy
    have gy : Grows s.2 y.2 := (orc_grows hb).1.trans ky.1
    dsimp only
    split_ifs at ey with stop
    · rw [ey]; rfl
    have mem' (j : G.H) : y ∈ (lawWith (orc G) (call (Hash.chain (v.len + 1) v.now (p.write (v.len + 1) m)) >>=
        tail p.prog j v m) s.2).support :=
      mem_lawWith_seq.2 ⟨b, by rwa [lawWith_call], by rwa [tail_eq (fun k => stop (.inr ⟨lead, k⟩)) p.lead j] at hy⟩
    set v' : G.View := ⟨v.rid, v.steps ++ [(⟨m, p.prog.coins (v.len + 1) b.1.2, ex, z'⟩, b.1.1)]⟩ with hv'
    have len : v'.len = v.len + 1 := by simp [hv', View.len]
    have ent (j : G.H) : p.entry j (v.len + 1 + 1) (p.prog.pub (p.prog.before (v.len + 1 + 1) (more p v a o))) =
        entryAt p hid v'.rid (more p v a o) j (v'.len + 1) := by rw [entryAt, len, if_neg (by omega)]
    rw [ey]
    refine seq_same (sends_same (s := (s.1, y.2)) _ lt
      (fun j => back j _ m _ (Nat.le_add_left ..) lt wr fun x a b => lists_stand hP hz a b) fun j hj => (rd j).2 hj) fun r hr' => ?_
    obtain ⟨g', rd'⟩ := sends_support (T₀ := y.2) (v := v') (a := more p v a o) (hid := hid) (s := (s.1, y.2)) _ _
      (fun j l => Keeping p ν v j (o j) (l.2.2 1)) (fun j _ => ent j)
      (fun j hj s' hs' ⟨u, hu, eu⟩ r hr => by
        obtain ⟨x, hx, rfl⟩ := mem_call hr
        have hu' : s'.1.runs j 1 = .live { p.live ν j v with sent := (o j).msg } := eu lt ▸ hu
        simp only [engine, hu'] at hx
        rw [if_pos (show (p.live ν j v).view.len < (p.live ν j v).req.prog.last from lt)] at hx
        obtain ⟨x1, h1, hx⟩ := mem_lawWith_seq.1 hx
        have := replay (noDraw_bind (c := call _) (fun _ => trivial) (tail_noDraw _ _ _ _)) (mem' j) hs'.keeps.1
        rw [← adv j, ey] at this
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 (this ▸ h1)
        obtain ⟨x2, h2, hx⟩ := mem_lawWith_seq.1 hx
        obtain rfl := mem_lawWith_pure.1 hx
        exact ⟨(o j).msg, s'.1.joined, x2, ent j ▸ h2, rfl⟩)
      ⟨hs.hid, hs.known, hs.store, .refl _⟩ (fun j hj => (rd j).2 hj) r hr'
    refine ih (v := v') (by omega) (along_step ok hP fits ha hz _ _ (fun e4 j hj => ?_) _) g'.now rd'
    have ht := hP.preparers.1 (hP.dealers j hj).1
    obtain ⟨d, w⟩ := tz j ht e4 hj
    obtain ⟨d', w'⟩ := tz' e4 j hj
    refine (w'.unique (w.mono gy) fun i hi => ?_).2
    unfold Msg.part
    split_ifs with hd
    · exact lists_stand hP hz (by simp only [Program.when, hj, hi, and_self, if_true, e4]) rfl
    · rfl

theorem run_same (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) (lead : p.lead ∈ p.prog.preparers) (back : Back p F)
    (hid : G.Table) :
    lawWith (fh X F) (p.run X) (Real.first hid, fun _ => none) = lawWith (rh X) (p.run X) (Real.first hid, fun _ => none) := by
  refine seq_same (free_same (.call_zero rfl _) _) fun r0 h0 => ?_
  obtain rfl := call_pure (c := .fix fun _ => p.known) rfl h0
  refine seq_same (free_same (inTurn_free fun l => ?_) _) fun r1 h1 => ?_
  · cases p.lasting l.1 l.2
    exacts [trivial, .call_zero rfl _]
  have e1 := stores fits rfl r1 h1
  refine seq_same (free_same (ask_free _ fun j => .call_zero (x := Call.draw j) rfl _) _) fun d hd => ?_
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
  refine seq_same (free_same (.call_zero rfl _) _) fun w hw => ?_
  rw [lawWith_call, rh_hash, PMF.mem_support_map_iff] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  refine seq_same (free_same (ask_free _ fun j => .call_zero (x := Call.start j _ _) rfl _) _) fun b hb => ?_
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
  refine seq_same (free_same (sends_free (fun j => .call_zero (x := Call.join j 1 _ _) rfl _) _) _) fun o ho => ?_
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
  refine seq_same (rounds_same ok hP fits lead back _ (zero_add _) (along_first hP _) g4.now rd) fun z _ => free_same ?_ _
  rcases z with ⟨⟨a, _ | z⟩, u⟩
  · trivial
  · exact .map (.bind (a := 0) (b := 0) (ask_free _ fun _ => inTurn_free fun _ => .ite (.call_zero rfl _) trivial)
      fun _ => .bind (a := 0) (b := 0) (ask_free _ fun _ => .call_zero rfl _) fun _ => ask_free _ fun _ => .call_zero rfl _)

theorem filled_same (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) (lead : p.lead ∈ p.prog.preparers)
    (back : p.Restores fill strip) (hid : G.Table) :
    (lawWith (realStripped X fill strip).answer (p.run X) (⟨0, fun _ _ => none⟩, Real.first hid, fun _ => none)).map Prod.fst =
      (lawWith (real X).answer (p.run X) (Real.first hid, fun _ => none)).map Prod.fst :=
  (stripped_eq (s := (Real.first hid, fun _ => none)) _ ⟨rfl, nofun, nofun⟩).trans
    (congrArg (PMF.map Prod.fst) (run_same (F := joint fill strip) ok hP fits lead back hid))

theorem filled_law (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) (lead : p.lead ∈ p.prog.preparers)
    (back : p.Restores fill strip) :
    (realStripped X fill strip).law (p.run X) = (real X).law (p.run X) := by
  refine (PMF.bind_map _ _ _).trans (bind_congr_support _ fun u hu => ?_)
  obtain ⟨t, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hT
  exact filled_same ok hP fits lead back t

theorem passesFilled : PassesFilled := fun G _ ok X N p hP fits _ _ lead back =>
  ⟨filled_same ok hP.shape fits lead back, filled_law ok hP.shape fits lead back ▸ passesMostly G ok X N p hP fits⟩

end SeedEngine.Proof.Honest
