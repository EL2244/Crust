import SeedEngine.Specified.Witness.PassesPlan
/-! # The honest batch passes under each hash whose coins meet no node -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Setting
open SeedEngine.Proof.Honest SeedEngine.Proof.Game
open Keyed.Proof (IsFix)
variable {G : Setting} [G.Chosen] {X : G.Profile} {I : Intake G} {N : G.Matching} {p : G.Plan} {wrap : G.H → ℕ → G.Msg → G.Str}
  {hid : G.Table} {ν : G.H → G.Dg} {v : G.View} {a : G.Replies} {o : G.H → G.Sent} {σ α β : Type}
  {H : (c : G.Call) → σ → PMF (Call.Ans G c × σ)} {abs : σ → G.Real} {J : σ → Prop} {g : (z : G.Hash) → Hash.Ans G z} {s : σ}

variable (p hid abs J) in
/-- The host keeps its invariant, and the streams and the store stand. -/
structure Stands (s : σ) : Prop where
  inv : J s
  hid : (abs s).hid = hid
  known : (abs s).known = some fun _ => p.known
  store : (abs s).store = p.lasting

theorem Stands.table (h : Stands p hid abs J s) {P : G.Program} : (abs s).table P = hid.mix p.known := by
  rw [Real.table, h.hid, h.known]; rfl

variable (A : Acts X I H abs J p.prog g)
include A

theorem Acts.call {c : G.Call} (hs : J s) (hc : ¬ IsFix c) (hp : ∀ Q, c.program X (abs s) = some Q → Q = p.prog) {r}
    (hr : r ∈ (lawWith H (call c) s).support) :
    J r.2 ∧ ((r.1, abs r.2), full g) ∈ (lawWith (orc G) (taken X I c (abs s)) (full g)).support := by
  rw [lawWith_call] at hr
  exact ⟨A.keep c s hs r hr, mem_full.2 ⟨A.sim c s hs hc hp r hr, rfl⟩⟩

theorem Acts.pure {c : G.Call} (hs : J s) (hc : ¬ IsFix c) (hp : ∀ Q, c.program X (abs s) = some Q → Q = p.prog) {b s'}
    (e : taken X I c (abs s) = pure (b, s')) {r} (hr : r ∈ (lawWith H (Common.call c) s).support) : J r.2 ∧ r.1 = b ∧ abs r.2 = s' := by
  obtain ⟨k, h⟩ := A.call hs hc hp hr
  rw [e] at h
  obtain ⟨h, -⟩ := Prod.mk.inj (mem_lawWith_pure.1 h)
  exact ⟨k, Prod.mk.inj h⟩

theorem Acts.hashing (q : Prog G.Hash (Hash.Ans G) α) (hs : J s) : ∀ r ∈ (lawWith H (hashing q) s).support,
    J r.2 ∧ abs r.2 = abs s ∧ (r.1, full g) ∈ (lawWith (orc G) q (full g)).support := by
  induction q generalizing s with
  | ret a => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨hs, rfl, mem_lawWith_pure.2 rfl⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨x, y, z⟩ := ih b hs r hr
    exact ⟨x, y, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, z⟩⟩
  | ask z k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 (show r ∈ (lawWith H (Common.call (Call.hash z) >>= fun b => Setting.hashing (k b)) s).support from hr)
    obtain ⟨i, h⟩ := A.call hs (fun ⟨_, e⟩ => nomatch e) (fun _ e => by cases e) hb
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 (mem_full.1 h).1)
    obtain ⟨x, y, w⟩ := ih b.1 i r hr
    refine ⟨x, y.trans e₂, mem_full.2 ⟨?_, rfl⟩⟩
    rw [e₁] at w
    exact (mem_full.1 w).1

omit A [G.Chosen] in
theorem turns (f : G.H → Prog G.Call (Call.Ans G) β) (B₀ : G.H → Loc G → Prop) (B : G.H → β → Loc G → Prop)
    (step : ∀ j s, Stands p hid abs J s → B₀ j (loc (abs s) j) → ∀ r ∈ (lawWith H (f j) s).support,
      Stands p hid abs J r.2 ∧ B j r.1 (loc (abs r.2) j) ∧ ∀ l ≠ j, loc (abs r.2) l = loc (abs s) l)
    (hs : Stands p hid abs J s) (h₀ : ∀ j, B₀ j (loc (abs s) j)) : ∀ r ∈ (lawWith H (inTurn f) s).support,
      Stands p hid abs J r.2 ∧ ∀ j, B j (r.1 j) (loc (abs r.2) j) :=
  inTurn_support f (Stands p hid abs J) (fun j s => B₀ j (loc (abs s) j)) (fun j b s => B j b (loc (abs s) j)) (fun j s hs ha r hr => by
    obtain ⟨g, b, k⟩ := step j s hs ha r hr
    refine ⟨g, b, fun l ne => ?_⟩
    rw [k l ne]
    exact ⟨id, fun _ => id⟩) hs h₀

omit A [G.Chosen] in
theorem each_honest (z : β) (f : G.H → Prog G.Call (Call.Ans G) β) (B₀ : G.H → Loc G → Prop) (B : G.H → β → Loc G → Prop)
    (step : ∀ j, p.Honest j → ∀ s, Stands p hid abs J s → B₀ j (loc (abs s) j) → ∀ r ∈ (lawWith H (f j) s).support,
      Stands p hid abs J r.2 ∧ B j r.1 (loc (abs r.2) j) ∧ ∀ l ≠ j, loc (abs r.2) l = loc (abs s) l)
    (hs : Stands p hid abs J s) (h₀ : ∀ j, p.Honest j → B₀ j (loc (abs s) j)) : ∀ r ∈ (lawWith H (p.ask z f) s).support,
      Stands p hid abs J r.2 ∧ ∀ j, (p.Honest j → B j (r.1 j) (loc (abs r.2) j)) ∧ (¬ p.Honest j → r.1 j = z) :=
  turns _ (fun j l => p.Honest j → B₀ j l) (fun j b l => (p.Honest j → B j b l) ∧ (¬ p.Honest j → b = z)) (fun j s hs ha r hr => by
      split_ifs at hr with hj
      · obtain ⟨g, b, k⟩ := step j hj s hs (ha hj) r hr
        exact ⟨g, ⟨fun _ => b, fun n => absurd hj n⟩, k⟩
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨hs, ⟨fun n => absurd n hj, fun _ => rfl⟩, fun _ _ => rfl⟩) hs h₀

variable (p) in
/-- The private replies of a target through round `r`. -/
def gotTo (a : G.Replies) (w : G.H) (r : ℕ) : (x : G.Place) → Option (G.kind (G.sort x)).V := fun x =>
  if p.prog.target x = some w ∧ p.prog.round x ≤ r then some (a x) else none

variable (p ν v a) in
/-- The run holds the view, the message and the private replies so far. -/
def Holding (j : G.H) (m : G.Sent) (run : G.Run) : Prop :=
  ∃ u, run = .live { p.live ν j v with sent := u, got := gotTo p a j v.len } ∧ (v.len < p.prog.last → u = m.msg)

variable (X p hid ν v a o g) in
/-- All parties have sent on the view. -/
def AllSent (x : G.Real) : Prop :=
  ∀ j, Said X p hid ν v a (full g) j (o j) ∧ (p.Honest j → Holding p ν v a j (o j) (x.runs j 1))

omit A in
theorem said_of {j : G.H} (hj : j ∈ p.prog.targets) (u : G.Msg) (γ) {r} (hr : (r, full g) ∈ (lawWith (orc G)
    (Live.send X { p.live ν j v with sent := u, got := γ } (tab p hid j) j (entryAt p hid v.rid a j (v.len + 1))) (full g)).support) :
      Said X p hid ν v a (full g) j r.1 ∧ ∃ u, r.2 = { p.live ν j v with sent := u, got := γ } ∧ (v.len < p.prog.last → u = r.1.msg) := by
  obtain ⟨-, h⟩ := send_support _ _ _ _ _ hr
  rw [Said, if_pos hj]
  by_cases lt : v.len < p.prog.last
  · obtain ⟨z, e, w⟩ := (if_pos lt).mp h
    obtain rfl : r = _ := e
    rw [if_pos lt]
    exact ⟨⟨z, rfl, w⟩, _, rfl, fun _ => rfl⟩
  · obtain rfl : r = _ := (if_neg lt).mp h
    rw [if_neg lt]
    exact ⟨rfl, u, rfl, fun c => absurd c lt⟩

theorem sends_all (f : G.H → Prog G.Call (Call.Ans G) G.Sent) (y : G.H → G.Entry) (B₀ : G.H → Loc G → Prop)
    (hy : ∀ j ∈ G.corrupt, y j = entryAt p hid v.rid a j (v.len + 1))
    (step : ∀ j, p.Honest j → ∀ s, Stands p hid abs J s → B₀ j (loc (abs s) j) → ∀ r ∈ (lawWith H (f j) s).support,
      J r.2 ∧ ∃ u jn x, (x, full g) ∈ (lawWith (orc G) (Live.send X { p.live ν j v with sent := u, got := gotTo p a j v.len }
        ((abs s).table p.prog) j (entryAt p hid v.rid a j (v.len + 1))) (full g)).support ∧
        r.1 = x.1 ∧ abs r.2 = { abs s with runs := put (abs s).runs j 1 (.live x.2), joined := jn })
    (hs : Stands p hid abs J s) (h₀ : ∀ j, p.Honest j → B₀ j (loc (abs s) j)) :
    ∀ r ∈ (lawWith H (p.sends X ν v f y) s).support, Stands p hid abs J r.2 ∧ AllSent X p hid ν v a r.1 g (abs r.2) :=
  turns _ (fun j l => p.Honest j → B₀ j l)
    (fun j b l => Said X p hid ν v a (full g) j b ∧ (p.Honest j → Holding p ν v a j b (l.2.2 1)))
    (fun j s hs ha r hr => by
      split_ifs at hr with hj ht
      · obtain ⟨i, u, jn, x, hx, e₁, e₂⟩ := step j hj s hs (ha hj) r hr
        rw [hs.table, ← show tab p hid j = _ from if_neg hj.2] at hx
        obtain ⟨sd, u', kp, eu⟩ := said_of hj.1 u _ hx
        refine ⟨⟨i, e₂ ▸ hs.hid, e₂ ▸ hs.known, e₂ ▸ hs.store⟩, ⟨e₁ ▸ sd, fun _ => ⟨u', ?_, e₁ ▸ eu⟩⟩, fun l ne => ?_⟩
        · simp only [e₂, loc, put_self, kp]
        · simp only [e₂, loc, put_ne _ ne]
      · have hc : j ∈ G.corrupt := by_contra fun c => hj ⟨ht, c⟩
        obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
        obtain ⟨i, e, hx⟩ := A.hashing _ hs.inv x hx
        rw [hy j hc, ← show tab p hid j = _ from if_pos hc] at hx
        exact ⟨⟨i, e ▸ hs.hid, e ▸ hs.known, e ▸ hs.store⟩, ⟨(said_of ht 0 (fun _ => none) hx).1, fun c => absurd c hj⟩,
          fun _ _ => by rw [e]⟩
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨hs, ⟨(if_neg ht).mpr rfl, fun c => absurd c hj⟩, fun _ _ => rfl⟩) hs h₀

omit A in
theorem AllSent.coins {x : G.Real} (h : AllSent X p hid ν v a o g x) (lt : v.len < p.prog.last) : ∃ z : G.H → ℕ → G.K.Λ,
    (∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) ∧
    ∀ j ∈ p.prog.targets, v.len + 1 = p.prog.tied + 4 → j ∈ p.prog.dealers →
      ∃ d, Grown (full g) v.now j ((o j).msg.part j) (parts (p.prog.layers j)) d (z j) :=
  Ready.coins (s := ({ x with runs := fun j _ => .live { p.live ν j v with sent := (o j).msg } }, full g))
    (fun j => ⟨(h j).1, fun _ => ⟨_, rfl, fun _ => rfl⟩⟩) lt

omit A [G.Chosen] in
theorem program_live {x : G.Real} {j : G.H} {L : G.Live} (h : x.runs j 1 = .live L) (hL : L.req.prog = p.prog) :
    (∀ e y Q, (Call.reply j 1 e y).program X x = some Q → Q = p.prog) ∧ ∀ y Q, (Call.verdict j 1 y).program X x = some Q → Q = p.prog := by
  constructor <;> intros <;> rename_i e <;> simp only [Call.program, h, hL] at e <;> exact (Option.some.inj e).symm

omit A in
/-- An honest target takes its string as the reply with its private replies. -/
theorem taken_reply (hw : Wraps p wrap I) {j : G.H} (hj : p.Honest j) (lt : v.len < p.prog.last)
    (wr : p.Writes (v.len + 1) (p.prog.keep (v.len + 1) (sums p v a o)))
    (own : ∀ x, p.prog.when x = v.len + 1 → p.prog.owner x = some j → p.prog.keep (v.len + 1) (sums p v a o) x = (o j).msg x)
    {x : G.Real} (h : x.runs j 1 = .live { p.live ν j v with sent := (o j).msg, got := gotTo p a j v.len }) (y : G.Entry) :
    taken X I (.reply j 1 (wrap j (v.len + 1) (sums p v a o)) y) x =
      engine X (.reply j 1 (p.write (v.len + 1) (p.prog.keep (v.len + 1) (sums p v a o))) y) { x with runs := put x.runs j 1 (.live
        { p.live ν j v with sent := (o j).msg, got := gotTo p (more p v a o) j (v.len + 1) }) } := by
  obtain ⟨fill, nd, mem⟩ := hw j _ _ hj (Nat.le_add_left ..) lt wr
  obtain ⟨γ, g₁, g₂, e⟩ := asides_eq (X := X) _ h nd fun y hy =>
    ⟨((mem y).1 hy).2.1, if_neg fun c => by have := ((mem y).1 hy).1; have := c.2; omega⟩
  have eγ : γ = gotTo p (more p v a o) j (v.len + 1) := funext fun z => by
    by_cases c : p.prog.round z = v.len + 1 ∧ p.prog.target z = some j
    · rw [g₁ ⟨z, sums p v a o (.prog z)⟩ ((mem _).2 ⟨c.1, c.2, rfl⟩), gotTo, if_pos ⟨c.2, c.1.le⟩]
      simp only [Proof.Honest.more, if_pos c.1]
    · rw [g₂ z fun k => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 k
        exact c ⟨((mem y).1 hy).1, ((mem y).1 hy).2.1⟩]
      show gotTo p a j v.len z = _
      unfold gotTo
      by_cases k : p.prog.target z = some j
      · have ne : p.prog.round z ≠ v.len + 1 := fun e => c ⟨e, k⟩
        simp only [Proof.Honest.more, if_neg ne, k, true_and, show p.prog.round z ≤ v.len + 1 ↔ p.prog.round z ≤ v.len by omega]
      · simp only [k, false_and, if_false]
  simp only [taken, h]
  rw [show (p.live ν j v).req.prog = p.prog from rfl, show (p.live ν j v).view = v from rfl, e, pure_bind, fill _ own, eγ]
  rfl

theorem rounds_all (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) (hw : Wraps p wrap I)
    (miss : ∀ r d e, ¬ Hits p.prog r (p.prog.coins r (g (.chain r d e)).2)) {rid : G.Dg}
    (n : ℕ) (e : v.len + n = p.prog.last) (ep : v.rid = rid) (ha : Along p hid v a) (hs : Stands p hid abs J s)
    (rd : AllSent X p hid ν v a o g (abs s)) : ∀ r ∈ (lawWith H (rounds X p wrap ν n v o a) s).support,
      (r.1.2 = none ∧ p.Refused ((hid.mix p.known).src rid) r.1.1) ∨ ∃ v o, r.1.2 = some (v, o) ∧ v.len = p.prog.last ∧ v.rid = rid ∧
        Along p hid v r.1.1 ∧ Stands p hid abs J r.2 ∧ AllSent X p hid ν v r.1.1 o g (abs r.2) := by
  induction n generalizing v o a s with
  | zero => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact .inr ⟨v, o, rfl, e, ep, ha, hs, rd⟩
  | succ n ih =>
    intro r hr
    have lt : v.len < p.prog.last := by omega
    obtain ⟨z, hz, tz⟩ := rd.coins lt
    set m := p.prog.keep (v.len + 1) (sums p v a o) with hm
    have wr : p.Writes (v.len + 1) m := ⟨keep_keep .., _, _, follows_step ok hP fits ha hz, keep_more hP⟩
    set b := g (.chain (v.len + 1) v.now (p.write (v.len + 1) m))
    have adv (j : G.H) : lawWith (orc G) (advance call X p.prog j v (o j).msg (p.write (v.len + 1) m)) (full g) =
        lawWith (orc G) (tail p.prog p.lead v m b) (full g) := by
      rw [advance_eq (fits.read _ _ (Nat.le_add_left ..) lt wr) (keep_keep ..) fun x a b => lists_stand hP hz a b, lawWith_call_seq,
        show orc G _ _ = _ from ro_some _ rfl, PMF.pure_bind, tail_eq (miss _ _ _) j p.lead]
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨i, ey', hy⟩ := A.hashing _ hs.inv y hy
    have hs₁ : Stands p hid abs J y.2 := ⟨i, ey' ▸ hs.hid, ey' ▸ hs.known, ey' ▸ hs.store⟩
    rw [adv] at hy
    obtain ⟨-, ex, z', tz', ey⟩ := tail_support _ _ _ _ _ _ hy
    dsimp only at ey tz'
    split_ifs at ey with stop
    · rw [ey] at hr
      obtain rfl := mem_lawWith_pure.1 hr
      obtain ⟨le, no⟩ := stop.resolve_right fun c => miss _ _ _ c.2
      exact .inl ⟨rfl, .inl ⟨v.len + 1, by omega, le, ep ▸ follows_step ok hP fits ha hz,
        by rwa [← replies_step hP ha (p.prog.coins (v.len + 1) b.2) ex z' b.1]⟩⟩
    set v' : G.View := ⟨v.rid, v.steps ++ [(⟨m, p.prog.coins (v.len + 1) b.2, ex, z'⟩, b.1)]⟩ with hv'
    have len : v'.len = v.len + 1 := by simp [hv', View.len]
    have ent (j : G.H) : p.entry j (v.len + 1 + 1) (p.prog.pub (p.prog.before (v.len + 1 + 1) (more p v a o))) =
        entryAt p hid v'.rid (more p v a o) j (v'.len + 1) := by rw [entryAt, len, if_neg (by omega)]
    have one := replay (tail_noDraw _ _ _ _ _) hy (.refl _)
    rw [ey] at hr one
    obtain ⟨r', hr', hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨g', rd'⟩ := sends_all A (v := v') (a := more p v a o) (hid := hid) _ _
      (fun j l => Holding p ν v a j (o j) (l.2.2 1)) (fun j _ => ent j)
      (fun j hj s' hs' ⟨u, hu, eu⟩ r hr => by
        have hu' : (abs s').runs j 1 = .live { p.live ν j v with sent := (o j).msg, got := gotTo p a j v.len } := eu lt ▸ hu
        obtain ⟨i, hx⟩ := A.call hs'.inv (fun ⟨_, e⟩ => nomatch e) ((program_live hu' rfl).1 _ _) hr
        rw [taken_reply hw hj lt wr (fun x a b => lists_stand hP hz a b) hu'] at hx
        simp only [engine, put_self] at hx
        rw [if_pos (show (p.live ν j v).view.len < (p.live ν j v).req.prog.last from lt)] at hx
        obtain ⟨x1, h1, hx⟩ := mem_lawWith_seq.1 hx
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 ((adv j).trans one ▸ h1)
        obtain ⟨x2, h2, hx⟩ := mem_lawWith_seq.1 hx
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj (mem_lawWith_pure.1 hx)
        obtain ⟨e₁, e₃⟩ := Prod.mk.inj e₁
        refine ⟨i, (o j).msg, (abs s').joined, x2.1, ?_, e₁, by rw [e₃, put_put]⟩
        rw [← ent j, len]
        rw [show x2 = (x2.1, full g) from Prod.ext rfl e₂.symm] at h2
        exact h2) hs₁ (fun j hj => ey' ▸ (rd j).2 hj) r' hr'
    refine ih (v := v') (by omega) ep (along_step ok hP fits ha hz _ _ (fun e4 j hj => ?_) _) g' rd' r hr
    have ht := hP.preparers.1 (hP.dealers j hj).1
    obtain ⟨d, w⟩ := tz j ht e4 hj
    obtain ⟨d', w'⟩ := tz' e4 j hj
    refine (w'.unique w fun i hi => ?_).2
    unfold Msg.part
    split_ifs with hd
    · exact lists_stand hP hz (by simp only [Program.when, hj, hi, and_self, if_true, e4]) rfl
    · rfl

theorem closing_all (ok : G.Ok) (hP : p.prog.Good N X) (fits : p.Fits X) (e : v.len = p.prog.last) (ha : Along p hid v a)
    (gap : p.prog.Linked → p.prog.gap (p.hand ((hid.mix p.known).src v.rid)) (p.prog.inView a) = 0) (hs : Stands p hid abs J s)
    (rd : AllSent X p hid ν v a o g (abs s)) :
    ∀ r ∈ (lawWith H (closing p o) s).support, p.Passed ((hid.mix p.known).src v.rid) v.rid a r.1 := by
  intro r hr
  have got (w) : gotTo p a w v.len = gotOf p a w := funext fun x => by
    simp only [gotTo, gotOf, e, hP.shape.round_last x, and_true]
  obtain ⟨r2, h2, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g2, b2⟩ := each_honest _ _ (fun w l => ∃ u, l.2.2 1 = .live { p.live ν w v with sent := u, got := gotOf p a w })
    (fun w _ l => l.2.2 1 = .passed v.rid (Live.result { p.live ν w v with got := gotOf p a w } (hid.mix p.known) w))
    (fun w hw s hs ⟨u, hu⟩ r hr => by
      have hu : (abs s).runs w 1 = _ := hu
      have zero := along_verdict (ν := ν) (o := o) ok hP fits ha e gap hw.1 fun j => by
        have := (rd j).1
        unfold Said at this
        rw [if_neg (show ¬ v.len < p.prog.last by omega)] at this
        split_ifs at this with ht
        · rw [this]; simp only [Sent.toward, hw.1, true_and]
        · rw [this, if_neg fun c => ht (hP.shape.preparers.1 c.1)]; rfl
      rw [tab_honest hw.2, ← hs.table (P := p.prog)] at zero
      obtain ⟨i, hy⟩ := A.call hs.inv (fun ⟨_, e⟩ => nomatch e) ((program_live hu rfl).2 _) hr
      simp only [taken, engine, hu] at hy
      rw [if_pos ⟨e, fun x c => by exact Option.isSome_iff_exists.2 ⟨_, if_pos c⟩, fun c _ => zero c⟩] at hy
      have ey := (Prod.mk.inj (Prod.mk.inj (mem_lawWith_pure.1 hy)).1).2
      refine ⟨⟨i, ey ▸ hs.hid, ey ▸ hs.known, ey ▸ hs.store⟩, ?_, fun l ne => by simp only [ey, loc, put_ne _ ne]⟩
      rw [← hs.table (P := p.prog), ey]
      exact put_self ..) hs (fun w hw => ((rd w).2 hw).imp fun _ h => got w ▸ h.1) r2 h2
  obtain ⟨-, b3⟩ := each_honest _ _
    (fun w l => l.2.2 1 = .passed v.rid (Live.result { p.live ν w v with got := gotOf p a w } (hid.mix p.known) w))
    (fun w b _ => b = some (Live.result { p.live ν w v with got := gotOf p a w } (hid.mix p.known) w))
    (fun w _ s hs hu r hr => by
      obtain ⟨i, e₁, e₂⟩ := A.pure (c := .result w 1) hs.inv (fun ⟨_, e⟩ => nomatch e) (fun _ e => by cases e) rfl hr
      exact ⟨⟨i, e₂ ▸ hs.hid, e₂ ▸ hs.known, e₂ ▸ hs.store⟩, e₁.trans (congrArg Run.result hu), fun _ _ => by rw [e₂]⟩)
    g2 (fun w hw => (b2 w).1 hw) r hr
  exact along_passed ok hP.shape fits ha e fun j hj => (b3 j).1 hj

variable (p hid) in
/-- The honest targets have sent their MACs and wait for Join. -/
def Waiting (x : Opened G) (u : G.Real) : Prop := ∀ j, p.Honest j →
  x.2.2 j = some (x.2.1, fun w => if w ∈ p.prog.targets ∧ w ≠ j then (hid.mix p.known).join x.2.1 j w else 0) ∧
    u.runs j 1 = .joining (p.live x.1 j ⟨x.2.1, []⟩)

theorem finishing_all (ok : G.Ok) (hP : p.prog.Good N X) (fits : p.Fits X) (hw : Wraps p wrap I)
    (miss : ∀ r d e, ¬ Hits p.prog r (p.prog.coins r (g (.chain r d e)).2)) (no : ∀ t a, ¬ p.Refused t a) {x : Opened G}
    (hs : Stands p hid abs J s) (b3 : Waiting p hid x (abs s)) :
    ∀ r ∈ (lawWith H (finishing X p wrap x) s).support, ∃ t, p.Passed t r.1.1 r.1.2.1 r.1.2.2 := by
  intro r hr
  obtain ⟨ν, rid, b⟩ := x
  obtain ⟨o, ho, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g4, rd⟩ := sends_all A (v := ⟨rid, []⟩) (a := 0) _ _ (fun j l => l.2.2 1 = .joining (p.live ν j ⟨rid, []⟩))
    (fun j hj => by rw [held_known (hid := hid) ok hj]; rfl)
    (fun w hw s hs (hu : (abs s).runs w 1 = _) r hr => by
      obtain ⟨i, hx⟩ := A.call hs.inv (fun ⟨_, e⟩ => nomatch e)
        (fun Q e => by simp only [Call.program, hu] at e; exact (Option.some.inj e).symm) hr
      simp only [taken, engine, hu] at hx
      rw [if_pos (by
        refine sum_congr rfl fun j hj => ?_
        by_cases c : p.Honest j
        · rw [if_pos c, show b j = _ from (b3 j c).1, hs.table]
          exact if_pos ⟨hw.1, (ne_of_mem_erase hj).symm⟩
        · rw [if_neg c, hs.table]
          exact (mix_join (by_contra fun n => c ⟨mem_of_mem_erase hj, n⟩) _ _).symm)] at hx
      obtain ⟨x1, h1, hx⟩ := mem_lawWith_seq.1 hx
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (mem_lawWith_pure.1 hx)
      obtain ⟨e₁, e₃⟩ := Prod.mk.inj e₁
      refine ⟨i, 0, _, x1.1, ?_, e₁, e₃⟩
      have z : gotTo p (0 : G.Replies) w (View.len (⟨rid, []⟩ : G.View)) = fun _ => none := funext fun y => if_neg fun c => by
        have := idle_of_zero hP.shape (Nat.le_zero.1 c.2)
        simp only [Program.target, this] at c
        cases c.1
      rw [entryAt, ← hs.table (P := p.prog), z]
      rw [show x1 = (x1.1, full g) from Prod.ext rfl e₂.symm] at h1
      exact h1) hs (fun j hj => (b3 j hj).2) o ho
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨-, k⟩ | ⟨v, o', e, el, ep, al, hs, rd⟩ :=
    rounds_all A ok hP.shape fits hw miss (rid := rid) _ (zero_add _) rfl (along_first hP.shape _) g4 rd y hy
  · exact absurd k (no _ _)
  rw [e] at hr
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
  refine ⟨_, ep ▸ closing_all A ok hP fits el al (fun l => by_contra fun c => ?_) hs rd z hz⟩
  exact no _ _ (.inr ⟨follows_depth hP.shape al el, l, c⟩)

theorem opening_all (fits : p.Fits X) (hs : J s) (first : abs s = { Real.first hid with known := some fun _ => p.known }) :
    ∀ r ∈ (lawWith H (opening p) s).support, Stands p hid abs J r.2 ∧ Waiting p hid r.1 (abs r.2) := by
  intro r hr
  obtain ⟨r1, h1, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨⟨i1, t, e1⟩, b1⟩ := inTurn_support (ι := (s : G.S) × G.Las s) (β := Unit) _
    (fun u : σ => J u ∧ ∃ t, abs u = { abs s with store := t })
    (fun l u => (abs u).store l.1 l.2 = none) (fun l _ u => (abs u).store l.1 l.2 = p.lasting l.1 l.2)
    (by
      rintro ⟨k, l⟩ u ⟨i, t, et⟩ (hl : (abs u).store k l = none) r hr
      cases e : p.lasting k l with
      | none =>
        rw [e] at hr
        obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨⟨i, t, et⟩, hl, fun _ _ => ⟨id, fun _ => id⟩⟩
      | some y =>
        rw [e] at hr
        obtain ⟨i', -, e₂⟩ := A.pure (c := .store k l y.1 y.2) i (fun ⟨_, e⟩ => nomatch e) (fun _ e => by cases e) rfl hr
        have put : (abs u).store.put k l y.1 y.2 = update (abs u).store k (update ((abs u).store k) l (some y)) :=
          if_pos ⟨hl, fits.shared k l _ _ e⟩
        refine ⟨⟨i', _, by rw [e₂, et]⟩, by simp only [e₂, put, update_self], fun ⟨k', l'⟩ ne => ?_⟩
        have : (abs u).store.put k l y.1 y.2 k' l' = (abs u).store k' l' := by
          rw [put]
          by_cases c : k' = k
          · subst c
            rw [update_self, update_of_ne fun c => ne (by rw [c])]
          · rw [update_of_ne c]
        dsimp only
        rw [e₂]
        dsimp only
        rw [this]
        exact ⟨id, fun _ => id⟩) ⟨hs, _, rfl⟩ (fun l => by rw [first]; rfl) r1 h1
  obtain ⟨d, hd, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g2, b2⟩ := each_honest (hid := hid) _ _ (fun j l => l.1 = 0)
    (fun j b l => ∃ g, b = some g ∧ l.1 = 1 ∧ l.2.1 = (some g, p.lasting))
    (fun j hj s hs (c : (abs s).count j = 0) r hr => by
      obtain ⟨i, hy⟩ := A.call hs.inv (fun ⟨_, e⟩ => nomatch e) (fun _ e => by cases e) hr
      simp only [taken, engine] at hy
      rw [if_pos ⟨hj.2, by rw [hs.known]; rfl⟩] at hy
      obtain ⟨x, -, e⟩ := mem_lawWith_map.1 hy
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Prod.mk.inj e).1
      exact ⟨⟨i, e₂ ▸ hs.hid, e₂ ▸ hs.known, e₂ ▸ hs.store⟩, ⟨x.1, e₁.symm, by simp [← e₂, loc, c], by simp [← e₂, loc, hs.store]⟩,
        fun l ne => by simp only [← e₂, loc, update_of_ne ne]⟩)
    ⟨i1, by rw [e1, first]; rfl, by rw [e1, first], funext fun k => funext fun l => b1 ⟨k, l⟩⟩ (fun j _ => by rw [e1, first]; rfl) d hd
  set ν := fun j => (d.1 j).getD (p.salt j) with hν
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨i, hy⟩ := A.call g2.inv (fun ⟨_, e⟩ => nomatch e) (fun _ e => by cases e) hy
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 (mem_full.1 hy).1)
  obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hr
  have parse := fits.parse ν fun l n => by rw [hν]; simp only [(b2 l).2 n, Option.getD_none]
  obtain ⟨g3, b3⟩ := each_honest (hid := hid) _ _ (fun j l => l.1 = 1 ∧ l.2.1 = (some (ν j), p.lasting))
    (fun j b l => b = some (y.1, fun w => if w ∈ p.prog.targets ∧ w ≠ j then (hid.mix p.known).join y.1 j w else 0) ∧
      l.2.2 1 = .joining (p.live ν j ⟨y.1, []⟩))
    (fun j hj s hs ⟨(c : (abs s).count j = 1), (sl : ((abs s).salt j, (abs s).stood j) = _)⟩ r hr => by
      obtain ⟨i, hx⟩ := A.call hs.inv (fun ⟨_, e⟩ => nomatch e)
        (fun Q e => by simp only [Call.program, parse] at e; exact (Option.some.inj e).symm) hr
      simp only [taken, engine, parse] at hx
      rw [if_pos ⟨hj.1, (Prod.mk.inj sl).1, fits.allowed j hj.1, (Prod.mk.inj sl).2 ▸ fits.needs, fun k c a e => by simp [fits.fresh] at e,
        fun k c c' e => by simp [fits.fresh] at e⟩, lawWith_call_seq, show orc G _ _ = _ from ro_some _ rfl, PMF.pure_bind] at hx
      obtain ⟨k₁, k₂⟩ := Prod.mk.inj (Prod.mk.inj (mem_lawWith_pure.1 hx)).1
      refine ⟨⟨i, k₂ ▸ hs.hid, k₂ ▸ hs.known, k₂ ▸ hs.store⟩, ⟨by rw [k₁, hs.table, e₁], ?_⟩, fun l ne => by
        simp only [k₂, loc, update_of_ne ne, put_ne _ ne]⟩
      simp only [k₂, e₁, loc, c, put_self, fits.fresh, hs.store, Plan.live, Option.bind_none, Option.map_none, Option.getD_none]
      rfl)
    ⟨i, e₂ ▸ g2.hid, e₂ ▸ g2.known, e₂ ▸ g2.store⟩ (fun j hj => by
      obtain ⟨g, e, c, sl⟩ := (b2 j).1 hj
      rw [e₂]
      exact ⟨c, by simp only [hν, e, Option.getD_some]; exact sl⟩) b hb
  exact ⟨g3, fun j hj => (b3 j).1 hj⟩

end SeedEngine.Specified.Witness
