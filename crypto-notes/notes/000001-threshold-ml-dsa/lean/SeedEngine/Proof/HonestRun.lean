import SeedEngine.Proof.HonestTools
import SeedEngine.Proof.HonestView
/-! The rounds of an honest batch in the real world. -/
noncomputable section
namespace SeedEngine.Proof.Honest
open Common Finset Function Classical Setting Game
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
  {a : G.Replies} {o : G.H → G.Sent}

variable {T T₀ : Tb G} {α β : Type} {s : G.Real × Tb G}

variable (X) in
/-- The host of the real world. -/
def rh : (c : G.Call) → G.Real × Tb G → PMF (Call.Ans G c × G.Real × Tb G) := (real X).answer

theorem rh_eq (c : G.Call) (s : G.Real × Tb G) :
    rh X c s = (lawWith (orc G) (engine X c s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := rfl

theorem mem_call {c : G.Call} {r} (hr : r ∈ (lawWith (rh X) (call c) s).support) :
    ∃ y ∈ (lawWith (orc G) (engine X c s.1) s.2).support, (y.1.1, y.1.2, y.2) = r := by
  rwa [lawWith_call, rh_eq, PMF.mem_support_map_iff] at hr

theorem call_pure {c : G.Call} {r b s'} (e : engine X c s.1 = pure (b, s')) (hr : r ∈ (lawWith (rh X) (call c) s).support) :
    r = (b, s', s.2) := by
  obtain ⟨y, hy, rfl⟩ := mem_call hr
  rw [e] at hy
  obtain rfl := mem_lawWith_pure.1 hy
  rfl

theorem rh_hash (z : G.Hash) (s : G.Real × Tb G) : rh X (.hash z) s = (orc G z s.2).map fun r => (r.1, s.1, r.2) :=
  ext_mean fun ψ => (mean_map _ _ _).trans ((mean_bind _ _ _).trans ((mean_congr _ fun _ _ => mean_pure _ _).trans
    (mean_map _ _ _).symm))

theorem hashing_law (q : Prog G.Hash (Hash.Ans G) α) (s : G.Real × Tb G) :
    lawWith (rh X) (hashing q) s = (lawWith (orc G) q s.2).map fun r => (r.1, s.1, r.2) := by
  induction q generalizing s with
  | ret a => exact (PMF.pure_map (fun r : α × Tb G => (r.1, s.1, r.2)) (a, s.2)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    show (rh X (.hash x) s).bind (fun r => lawWith (rh X) (hashing (k r.1)) r.2) = ((orc G x s.2).bind _).map _
    rw [rh_hash, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 _)

variable (p hid) in
/-- The streams and the store stand, and the table has grown at no call of the chain. -/
structure Glob (T₀ : Tb G) (s : G.Real × Tb G) : Prop where
  hid : s.1.hid = hid
  known : s.1.known = some fun _ => p.known
  store : s.1.store = p.lasting
  keeps : Keeps T₀ s.2

theorem Glob.table (h : Glob p hid T₀ s) {P : G.Program} : s.1.table P = hid.mix p.known := by
  rw [Real.table, h.hid, h.known]; rfl
theorem Glob.now (h : Glob p hid T₀ s) : Glob p hid s.2 s := ⟨h.hid, h.known, h.store, .refl _⟩

variable (G) in
/-- The count, the salt with the store at its draw, and the runs of one party. -/
abbrev Loc := ℕ × (Option G.Dg × G.Store) × (ℕ → G.Run)
def loc (s : G.Real) (j : G.H) : Loc G := (s.count j, (s.salt j, s.stood j), s.runs j)

theorem put_self {γ : Type} (r : G.H → ℕ → γ) (i : G.H) (n : ℕ) (b : γ) : put r i n b i n = b := by simp [put]
theorem put_ne {γ : Type} (r : G.H → ℕ → γ) {i l : G.H} (h : l ≠ i) (n : ℕ) (b : γ) : put r i n b l = r l := update_of_ne h ..

theorem turns (f : G.H → Prog G.Call (Call.Ans G) β) (A : G.H → Loc G → Prop) (B : G.H → β → Loc G → Tb G → Prop)
    (mono : ∀ j b l T T', Grows T T' → B j b l T → B j b l T')
    (step : ∀ j s, Glob p hid T₀ s → A j (loc s.1 j) → ∀ r ∈ (lawWith (rh X) (f j) s).support,
      Glob p hid s.2 r.2 ∧ B j r.1 (loc r.2.1 j) r.2.2 ∧ ∀ l ≠ j, loc r.2.1 l = loc s.1 l)
    (hs : Glob p hid T₀ s) (hA : ∀ j, A j (loc s.1 j)) : ∀ r ∈ (lawWith (rh X) (inTurn f) s).support,
      Glob p hid T₀ r.2 ∧ ∀ j, B j (r.1 j) (loc r.2.1 j) r.2.2 :=
  inTurn_support f (Glob p hid T₀) (fun j s => A j (loc s.1 j)) (fun j b s => B j b (loc s.1 j) s.2) (fun j s hs ha r hr => by
    obtain ⟨g, b, k⟩ := step j s hs ha r hr
    refine ⟨⟨g.hid, g.known, g.store, hs.keeps.trans g.keeps⟩, b, fun l ne => ?_⟩
    rw [k l ne]
    exact ⟨id, fun _ => mono _ _ _ _ _ g.keeps.1⟩) hs hA

theorem asks (z : β) (f : G.H → Prog G.Call (Call.Ans G) β) (A : G.H → Loc G → Prop) (B : G.H → β → Loc G → Prop)
    (step : ∀ j, p.Honest j → ∀ s, Glob p hid T₀ s → A j (loc s.1 j) → ∀ r ∈ (lawWith (rh X) (f j) s).support,
      Glob p hid s.2 r.2 ∧ B j r.1 (loc r.2.1 j) ∧ ∀ l ≠ j, loc r.2.1 l = loc s.1 l)
    (hs : Glob p hid T₀ s) (hA : ∀ j, p.Honest j → A j (loc s.1 j)) : ∀ r ∈ (lawWith (rh X) (p.ask z f) s).support,
      Glob p hid T₀ r.2 ∧ ∀ j, (p.Honest j → B j (r.1 j) (loc r.2.1 j)) ∧ (¬ p.Honest j → r.1 j = z) :=
  turns _ (fun j l => p.Honest j → A j l) (fun j b l _ => (p.Honest j → B j b l) ∧ (¬ p.Honest j → b = z))
    (fun _ _ _ _ _ _ h => h) (fun j s hs ha r hr => by
      split_ifs at hr with hj
      · obtain ⟨g, b, k⟩ := step j hj s hs (ha hj) r hr
        exact ⟨g, ⟨fun _ => b, fun n => absurd hj n⟩, k⟩
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨hs.now, ⟨fun n => absurd n hj, fun _ => rfl⟩, fun _ _ => rfl⟩) hs hA

variable (X p hid ν v a) in
/-- The party has sent what its code gives on the view. -/
def Said (T : Tb G) (j : G.H) (m : G.Sent) : Prop :=
  if j ∈ p.prog.targets then
    if v.len < p.prog.last then ∃ z, m = .round (msgOf p hid ν v a j z) ∧ (v.len + 1 = p.prog.tied + 4 → j ∈ p.prog.dealers →
      ∃ d, Grown T v.now j ((msgOf p hid ν v a j z).part j) (parts (p.prog.layers j)) d z)
    else m = .verdict fun w => if j ∈ p.prog.preparers ∧ w ∈ p.prog.targets ∧ w ≠ j then
      (p.live ν j v).toward X (tab p hid j) w j else 0
  else m = .stop

variable (p ν v) in
/-- The run holds the view and the message. -/
def Keeping (j : G.H) (m : G.Sent) (run : G.Run) : Prop :=
  ∃ u, run = .live { p.live ν j v with sent := u } ∧ (v.len < p.prog.last → u = m.msg)

variable (X p hid ν v a o) in
/-- All parties have sent on the view. -/
def Ready (s : G.Real × Tb G) : Prop :=
  ∀ j, Said X p hid ν v a s.2 j (o j) ∧ (p.Honest j → Keeping p ν v j (o j) (s.1.runs j 1))

theorem said_of_send {j : G.H} (hj : j ∈ p.prog.targets) (u : G.Msg) : ∀ r ∈ (lawWith (orc G)
    (Live.send X { p.live ν j v with sent := u } (tab p hid j) j (entryAt p hid v.rid a j (v.len + 1))) T).support,
      Keeps T r.2 ∧ Said X p hid ν v a r.2 j r.1.1 ∧ Keeping p ν v j r.1.1 (.live r.1.2) := by
  intro r hr
  obtain ⟨k, h⟩ := send_support _ _ _ _ r hr
  refine ⟨k, ?_⟩
  rw [Said, if_pos hj]
  by_cases lt : v.len < p.prog.last
  · obtain ⟨z, e, w⟩ := (if_pos lt).mp h
    rw [if_pos lt, e]
    exact ⟨⟨z, rfl, w⟩, _, rfl, fun _ => rfl⟩
  · rw [if_neg lt, (if_neg lt).mp h]
    exact ⟨rfl, u, rfl, fun c => absurd c lt⟩

theorem sends_support (f : G.H → Prog G.Call (Call.Ans G) G.Sent) (y : G.H → G.Entry) (A : G.H → Loc G → Prop)
    (hy : ∀ j ∈ G.corrupt, y j = entryAt p hid v.rid a j (v.len + 1))
    (step : ∀ j, p.Honest j → ∀ s, Glob p hid T₀ s → A j (loc s.1 j) → ∀ r ∈ (lawWith (rh X) (f j) s).support,
      ∃ u jn, ∃ x ∈ (lawWith (orc G) (Live.send X { p.live ν j v with sent := u } (s.1.table p.prog) j
        (entryAt p hid v.rid a j (v.len + 1))) s.2).support,
        r = (x.1.1, { s.1 with runs := put s.1.runs j 1 (.live x.1.2), joined := jn }, x.2))
    (hs : Glob p hid T₀ s) (hA : ∀ j, p.Honest j → A j (loc s.1 j)) :
    ∀ r ∈ (lawWith (rh X) (p.sends X ν v f y) s).support, Glob p hid T₀ r.2 ∧ Ready X p hid ν v a r.1 r.2 :=
  turns _ (fun j l => p.Honest j → A j l)
    (fun j b l T => Said X p hid ν v a T j b ∧ (p.Honest j → Keeping p ν v j b (l.2.2 1)))
    (fun j b l T T' g h => ⟨by
      have := h.1
      unfold Said at this ⊢
      split_ifs at this ⊢
      · exact this.imp fun z k => ⟨k.1, fun a b => (k.2 a b).imp fun _ w => w.mono g⟩
      all_goals exact this, h.2⟩)
    (fun j s hs ha r hr => by
      split_ifs at hr with hj ht
      · obtain ⟨u, jn, x, hx, rfl⟩ := step j hj s hs (ha hj) r hr
        rw [hs.table, ← show tab p hid j = _ from if_neg hj.2] at hx
        obtain ⟨k, sd, kp⟩ := said_of_send hj.1 u x hx
        refine ⟨⟨hs.hid, hs.known, hs.store, k⟩, ⟨sd, fun _ => ?_⟩, fun l ne => ?_⟩
        · simpa only [loc, put_self] using kp
        · simp only [loc, put_ne _ ne]
      · have hc : j ∈ G.corrupt := by_contra fun c => hj ⟨ht, c⟩
        obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
        rw [hashing_law, PMF.mem_support_map_iff] at hx
        obtain ⟨x, hx, rfl⟩ := hx
        rw [hy j hc, ← show tab p hid j = _ from if_pos hc] at hx
        obtain ⟨k, sd, -⟩ := said_of_send ht 0 x hx
        exact ⟨⟨hs.hid, hs.known, hs.store, k⟩, ⟨sd, fun c => absurd c hj⟩, fun _ _ => rfl⟩
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨hs.now, ⟨(if_neg ht).mpr rfl, fun c => absurd c hj⟩, fun _ _ => rfl⟩) hs hA

theorem Ready.coins (h : Ready X p hid ν v a o s) (lt : v.len < p.prog.last) : ∃ z : G.H → ℕ → G.K.Λ,
    (∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) ∧
    ∀ j ∈ p.prog.targets, v.len + 1 = p.prog.tied + 4 → j ∈ p.prog.dealers →
      ∃ d, Grown s.2 v.now j ((o j).msg.part j) (parts (p.prog.layers j)) d (z j) := by
  have (j : G.H) : ∃ z, ((o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j z else 0) ∧
      (j ∈ p.prog.targets → v.len + 1 = p.prog.tied + 4 → j ∈ p.prog.dealers →
        ∃ d, Grown s.2 v.now j ((o j).msg.part j) (parts (p.prog.layers j)) d z) := by
    have := (h j).1
    unfold Said at this
    split_ifs at this ⊢ with ht
    · obtain ⟨z, e, w⟩ := this
      rw [e]
      exact ⟨z, rfl, fun _ => w⟩
    · rw [this]
      exact ⟨0, rfl, fun c => absurd c ht⟩
  choose z h1 h2 using this
  exact ⟨z, h1, h2⟩

theorem rounds_le (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) {rid : G.Dg}
    (φ : (G.Replies × Option (G.View × (G.H → G.Sent))) × G.Real × Tb G → ℝ≥0∞) (h1 : ∀ r, φ r ≤ 1)
    (h0 : ∀ v o a s, v.len = p.prog.last → v.rid = rid → Along p hid v a → Glob p hid s.2 s → Ready X p hid ν v a o s →
      φ ((a, some (v, o)), s) = 0)
    (hr : ∀ a s, p.Refused ((hid.mix p.known).src rid) a → φ ((a, none), s) = 0)
    (n : ℕ) (e : v.len + n = p.prog.last) (ep : v.rid = rid) (ha : Along p hid v a) (hs : Glob p hid s.2 s)
    (rd : Ready X p hid ν v a o s) (new : ∀ r g e, v.len < r → s.2 (.chain r g e) = none) :
    mean (lawWith (rh X) (p.rounds X ν n v o a) s) φ ≤ left p.prog v.len := by
  induction n generalizing v o a s with
  | zero => exact (mean_pure _ _).le.trans ((h0 v o a s e ep ha hs rd).le.trans zero_le)
  | succ n ih =>
    have lt : v.len < p.prog.last := by omega
    obtain ⟨z, hz, tz⟩ := rd.coins lt
    set m := p.prog.keep (v.len + 1) (sums p v a o) with hm
    have adv (j : G.H) : advance call X p.prog j v (o j).msg (p.write (v.len + 1) m) =
        call (Hash.chain (v.len + 1) v.now (p.write (v.len + 1) m)) >>= tail p.prog j v m :=
      advance_eq (fits.read _ _ (Nat.le_add_left ..) lt ⟨keep_keep .., _, _, follows_step ok hP fits ha hz, keep_more hP⟩) (keep_keep ..)
        fun x a b => lists_stand hP hz a b
    have free := new (v.len + 1) v.now (p.write (v.len + 1) m) (Nat.lt_succ_self _)
    refine (mean_lawWith_seq _ _ _ _ _).le.trans ?_
    rw [hashing_law, mean_map, adv, mean_lawWith_call_seq, show orc G _ _ = _ from ro_none _ free, mean_map]
    refine le_trans (mean_mono _ (g' := fun b : G.Dg × G.Coins × G.Tail =>
      ind (Hits p.prog (v.len + 1) (p.prog.coins (v.len + 1) b.2)) + left p.prog (v.len + 1))
      fun b hb => ?_) ((mean_add_const _ _ _).le.trans (mean_hits hP.fair _))
    by_cases k : Hits p.prog (v.len + 1) (p.prog.coins (v.len + 1) b.2)
    · rw [ind_pos k]
      exact (mean_le_one _ fun _ => mean_le_one _ h1).trans le_self_add
    refine le_trans (mean_le _ fun y hy => ?_) le_add_self
    obtain ⟨ky, ex, z', tz', ey⟩ := tail_support _ _ _ _ _ y hy
    have gy : Grows s.2 y.2 := (grows_update fun _ c => by rw [free] at c; cases c).trans ky.1
    split_ifs at ey with stop
    · rw [ey]
      refine (mean_pure _ _).le.trans ((hr _ _ (.inl ⟨v.len + 1, by omega, ?_⟩)).le.trans zero_le)
      obtain ⟨le, no⟩ := stop.resolve_right fun c => k c.2
      exact ⟨le, ep ▸ follows_step ok hP fits ha hz, by rwa [← replies_step hP ha (p.prog.coins (v.len + 1) b.2) ex z' b.1]⟩
    set v' : G.View := ⟨v.rid, v.steps ++ [(⟨m, p.prog.coins (v.len + 1) b.2, ex, z'⟩, b.1)]⟩ with hv'
    have len : v'.len = v.len + 1 := by simp [hv', View.len]
    have mem (j : G.H) : y ∈ (lawWith (orc G) (call (Hash.chain (v.len + 1) v.now (p.write (v.len + 1) m)) >>=
        tail p.prog j v m) s.2).support := by
      rw [lawWith_call_seq, show orc G _ _ = _ from ro_none _ free, PMF.bind_map]
      exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, by rw [tail_eq k p.lead j] at hy; exact hy⟩
    have ent (j : G.H) : p.entry j (v.len + 1 + 1) (p.prog.pub (p.prog.before (v.len + 1 + 1) (more p v a o))) =
        entryAt p hid v'.rid (more p v a o) j (v'.len + 1) := by rw [entryAt, len, if_neg (by omega)]
    rw [ey]
    refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun r hr' => ?_)
    obtain ⟨g', rd'⟩ := sends_support (T₀ := y.2) (v := v') (a := more p v a o) (hid := hid) (s := (s.1, y.2)) _ _
      (fun j l => Keeping p ν v j (o j) (l.2.2 1)) (fun j _ => ent j)
      (fun j hj s' hs' ⟨u, hu, eu⟩ r hr => by
        obtain ⟨x, hx, rfl⟩ := mem_call hr
        have hu' : s'.1.runs j 1 = .live { p.live ν j v with sent := (o j).msg } := eu lt ▸ hu
        simp only [engine, hu'] at hx
        rw [if_pos (show (p.live ν j v).view.len < (p.live ν j v).req.prog.last from lt)] at hx
        obtain ⟨x1, h1, hx⟩ := mem_lawWith_seq.1 hx
        have := replay (noDraw_bind (c := call _) (fun _ => trivial) (tail_noDraw _ _ _ _)) (mem j) hs'.keeps.1
        rw [← adv j, ey] at this
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 (this ▸ h1)
        obtain ⟨x2, h2, hx⟩ := mem_lawWith_seq.1 hx
        obtain rfl := mem_lawWith_pure.1 hx
        exact ⟨(o j).msg, s'.1.joined, x2, ent j ▸ h2, rfl⟩)
      ⟨hs.hid, hs.known, hs.store, .refl _⟩ (fun j hj => (rd j).2 hj) r hr'
    refine (ih (v := v') (by omega) ep (along_step ok hP fits ha hz _ _ (fun e4 j hj => ?_) _) g'.now rd'
      fun k g e lt' => ?_).trans (by rw [len])
    · have ht := hP.preparers.1 (hP.dealers j hj).1
      obtain ⟨d, w⟩ := tz j ht e4 hj
      obtain ⟨d', w'⟩ := tz' e4 j hj
      refine (w'.unique (w.mono gy) fun i hi => ?_).2
      unfold Msg.part
      split_ifs with hd
      · exact lists_stand hP hz (by simp only [Program.when, hj, hi, and_self, if_true, e4]) rfl
      · rfl
    · rw [g'.keeps.2, ky.2]
      exact (update_of_ne (fun c => by cases c; omega) _ _).trans (new _ _ _ (by omega))

end SeedEngine.Proof.Honest
