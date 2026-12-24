import MoulinCores.Witness.Engine.Runs.Post

/-! # A batch on the messages of the engine, beside corrupt parties that run honest code

The driver is that of `Runs/Post`. The state is a pair: the engine of the adversary, on the known streams, and the engine of the game. -/
noncomputable section
namespace MoulinCores.Run.Mixed.Both
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof SeedEngine.Proof.Game SeedEngine.Proof.Honest Post
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View} {a : G.Replies}
  {o : G.H → G.Sent} {hash : (z : G.Hash) → Hash.Ans G z} {α : Type} {n : ℕ} {y : G.Entry}

/-- The engine that holds the party `j`. -/
def side (j : G.H) (s : G.Real × G.Real) : G.Real := if j ∈ G.corrupt then s.1 else s.2
variable (X hash) in
/-- A call of the party `j`, on its engine. -/
def acts (j : G.H) (c : G.Call) (s : G.Real × G.Real) : PMF (Call.Ans G c × G.Real × G.Real) :=
  (fixed hash (engine X c (side j s))).map fun r => (r.1, if j ∈ G.corrupt then (r.2, s.2) else (s.1, r.2))
variable (X hash) in
/-- The host answers the calls of a batch on the engine of each party. -/
def Acts (h : (c : G.Call) → G.Real × G.Real → PMF (Call.Ans G c × G.Real × G.Real)) (y : G.Entry) : Prop := ∀ s,
  (∀ z, h (.hash z) s = .pure (hash z, s)) ∧ (∀ j n m, h (.join j n m fun _ => y) s = acts X hash j (.join j n m fun _ => y) s) ∧
  (∀ j n e, h (.reply j n e y) s = acts X hash j (.reply j n e y) s) ∧ ∀ j n m, h (.verdict j n m) s = acts X hash j (.verdict j n m) s
/-- What a batch leaves. -/
def Same (s s' : G.Real × G.Real) : Prop := Post.Same s.1 s'.1 ∧ Post.Same s.2 s'.2
variable {h : (c : G.Call) → G.Real × G.Real → PMF (Call.Ans G c × G.Real × G.Real)} {s₀ s : G.Real × G.Real}

/-- The pair, with a new engine for `j`. -/
def back (j : G.H) (s : G.Real × G.Real) (t : G.Real) : G.Real × G.Real := if j ∈ G.corrupt then (t, s.2) else (s.1, t)
theorem mem_acts {j c r} (hr : r ∈ (acts X hash j c s).support) : ∃ x ∈ (fixed hash (engine X c (side j s))).support, r = (x.1, back j s x.2) :=
  let ⟨x, hx, e⟩ := (PMF.mem_support_map_iff ..).1 hr; ⟨x, hx, e.symm⟩
omit [G.Chosen] in
theorem side_back (j t) : side j (back j s t) = t := by unfold side back; split_ifs <;> rfl
omit [G.Chosen] in
theorem back_facts {j t} (hs : Same s₀ s) (ht : Post.Same (side j s) t) (k : ∀ l ≠ j, t.runs l = (side j s).runs l) :
    Same s₀ (back j s t) ∧ ∀ l ≠ j, (side l (back j s t)).runs l = (side l s).runs l := by
  have tr {a b c : G.Real} (x : Post.Same a b) (y : Post.Same b c) : Post.Same a c :=
    ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1, y.2.2.2.trans x.2.2.2⟩
  unfold side back at *
  split_ifs at ht k ⊢ with hj
  · exact ⟨⟨tr hs.1 ht, hs.2⟩, fun l ne => by split_ifs; exacts [k l ne, rfl]⟩
  · exact ⟨⟨hs.1, tr hs.2 ht⟩, fun l ne => by split_ifs; exacts [rfl, k l ne]⟩

omit [G.Chosen] in
theorem all_support {β : Type} {z : β} (f : G.H → Prog G.Call (Call.Ans G) β) (A : G.H → G.Run → Prop) (B : G.H → β → G.Run → Prop)
    (step : ∀ j ∈ p.prog.targets, ∀ s, Same s₀ s → A j ((side j s).runs j n) → ∀ r ∈ (lawWith h (f j) s).support,
      ∃ t, r.2 = back j s t ∧ Post.Same (side j s) t ∧ B j r.1 (t.runs j n) ∧ ∀ l ≠ j, t.runs l = (side j s).runs l)
    (hs : Same s₀ s) (hA : ∀ j ∈ p.prog.targets, A j ((side j s).runs j n)) : ∀ r ∈ (lawWith h (toAll p.prog z f) s).support,
      Same s₀ r.2 ∧ ∀ j, (j ∈ p.prog.targets → B j (r.1 j) ((side j r.2).runs j n)) ∧ (j ∉ p.prog.targets → r.1 j = z) :=
  inTurn_support _ (Same s₀) (fun j s => j ∈ p.prog.targets → A j ((side j s).runs j n))
    (fun j b s => (j ∈ p.prog.targets → B j b ((side j s).runs j n)) ∧ (j ∉ p.prog.targets → b = z)) (fun j s hs ha r hr => by
      split_ifs at hr with hj
      · obtain ⟨t, e, g, b, k⟩ := step j hj s hs (ha hj) r hr
        obtain ⟨g', k'⟩ := back_facts hs g k
        rw [e]
        exact ⟨g', ⟨fun _ => by rwa [side_back], fun c => absurd hj c⟩, fun l ne => by rw [k' l ne]; exact ⟨id, fun _ => id⟩⟩
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨hs, ⟨fun c => absurd c hj, fun _ => rfl⟩, fun _ _ => ⟨id, fun _ => id⟩⟩) hs hA

variable (X p hid ν v a) in
/-- All targets have sent on the view. -/
def Sent' (o : G.H → G.Sent) (hash : (z : G.Hash) → Hash.Ans G z) (n : ℕ) (s : G.Real × G.Real) : Prop :=
  ∀ j, Said X p hid ν v a (full hash) j (o j) ∧ (j ∈ p.prog.targets → Keeping p ν v j (o j) ((side j s).runs j n))
variable (ta : s₀.1.table p.prog = p.known) (tb : s₀.2.table p.prog = hid.mix p.known) (ent : ∀ rid a j k, entryAt p hid rid a j k = y)
omit ent in
include ta tb in
theorem Same.table (hs : Same s₀ s) (j) : (side j s).table p.prog = tab p hid j := by
  unfold side tab
  split_ifs
  · rw [Real.table, hs.1.1, hs.1.2.1]; exact ta
  · rw [Real.table, hs.2.1, hs.2.2.1]; exact tb
include ta tb ent in
theorem sends (f : G.H → Prog G.Call (Call.Ans G) G.Sent) (A : G.H → G.Run → Prop)
    (step : ∀ j ∈ p.prog.targets, ∀ s, Same s₀ s → A j ((side j s).runs j n) → ∀ r ∈ (lawWith h (f j) s).support,
      ∃ u jn, ∃ x ∈ (fixed hash (Live.send X { p.live ν j v with sent := u } ((side j s).table p.prog) j y)).support,
        r = (x.1, back j s { side j s with runs := put (side j s).runs j n (.live x.2), joined := jn }))
    (hs : Same s₀ s) (hA : ∀ j ∈ p.prog.targets, A j ((side j s).runs j n)) :
    ∀ r ∈ (lawWith h (toAll p.prog .stop f) s).support, Same s₀ r.2 ∧ Sent' X p hid ν v a r.1 hash n r.2 := fun r hr => by
  obtain ⟨g, b⟩ := all_support f A (fun j b l => Said X p hid ν v a (full hash) j b ∧ Keeping p ν v j b l) (fun j hj s hs ha r hr => by
    obtain ⟨u, jn, x, hx, rfl⟩ := step j hj s hs ha r hr
    rw [hs.table ta tb, ← ent v.rid a j (v.len + 1)] at hx
    obtain ⟨-, sd, kp⟩ := said_of_send hj u _ (mem_full hx)
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨sd, by simpa only [put_self] using kp⟩, fun l ne => put_ne _ ne ..⟩) hs hA r hr
  refine ⟨g, fun j => ?_⟩
  by_cases hj : j ∈ p.prog.targets
  exacts [⟨((b j).1 hj).1, fun _ => ((b j).1 hj).2⟩, ⟨by rw [Said, if_neg hj]; exact (b j).2 hj, fun c => absurd c hj⟩]
theorem Sent'.coins (r : Sent' X p hid ν v a o hash n s) (lt : v.len < p.prog.last) : ∃ z : G.H → ℕ → G.K.Λ,
    (∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) ∧
    ∀ j ∈ p.prog.targets, v.len + 1 = p.prog.tied + 4 → j ∈ p.prog.dealers →
      ∃ d, Grown (full hash) v.now j ((o j).msg.part j) (parts (p.prog.layers j)) d (z j) :=
  Ready.coins (s := ({ s.2 with runs := fun j _ => (side j s).runs j n }, full hash)) (fun j => ⟨(r j).1, fun hj => (r j).2 hj.1⟩) lt

variable (ac : Acts X hash h y) (ok : G.Ok) (hP : p.prog.Good N X) (fits : p.Fits X) {rid : G.Dg}
  (no : ∀ a, ¬ p.Refused ((hid.mix p.known).src rid) a) {Z : ℕ → G.Dg → G.Replies → Prop}
  (off : ∀ r g e a, Z r g a → ¬ Hits p.prog (r + 1) (p.prog.coins (r + 1) (hash (.chain (r + 1) g e)).2))
  (keep : ∀ v a o (z : G.H → ℕ → G.K.Λ) e, v.rid = rid → (∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) →
    Z v.len v.now a → Z (v.len + 1) (hash (.chain (v.len + 1) v.now e)).1 (more p v a o))
include ta tb ent ac ok hP fits no off keep
theorem rounds_both (k : ℕ) (e : v.len + k = p.prog.last) (ep : v.rid = rid) (ha : Along p hid v a) (hz : Z v.len v.now a) (hs : Same s₀ s)
    (rd : Sent' X p hid ν v a o hash n s) : ∀ r ∈ (lawWith h (rounds p.prog p.gather p.write n y k v.len v.now o a) s).support,
      Same s₀ r.2 ∧ ∃ v', v'.len = p.prog.last ∧ v'.rid = rid ∧ v'.now = r.1.1 ∧ Along p hid v' r.1.2.1 ∧ Z v'.len v'.now r.1.2.1 ∧
        Sent' X p hid ν v' r.1.2.1 r.1.2.2 hash n r.2 := by
  induction k generalizing v o a s with
  | zero => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨hs, v, e, ep, rfl, ha, hz, rd⟩
  | succ k ih =>
    intro r hr
    have sh := hP.shape
    have lt : v.len < p.prog.last := by omega
    obtain ⟨z, hm', tz⟩ := rd.coins lt
    set m := p.prog.keep (v.len + 1) (sums p v a o) with hm
    set b := hash (.chain (v.len + 1) v.now (p.write (v.len + 1) m)) with hb
    have adv (j : G.H) : advance call X p.prog j v (o j).msg (p.write (v.len + 1) m) =
        call (Hash.chain (v.len + 1) v.now (p.write (v.len + 1) m)) >>= tail p.prog j v m :=
      advance_eq (fits.read _ _ (Nat.le_add_left ..) lt ⟨keep_keep .., _, _, follows_step ok sh fits ha hm', keep_more sh⟩) (keep_keep ..)
        fun x a b => lists_stand sh hm' a b
    obtain ⟨t, ht⟩ := (fixed hash (tail p.prog p.lead v m b)).support_nonempty
    obtain ⟨-, ex, z', tz', ey⟩ := tail_support _ _ _ _ _ _ (mem_full ht)
    rw [if_neg (not_or.2 ⟨fun ⟨le, bad⟩ => no _ (.inl ⟨v.len + 1, by omega, le, ep ▸ follows_step ok sh fits ha hm',
      by rwa [← replies_step sh ha (p.prog.coins (v.len + 1) b.2) ex z' b.1]⟩), fun c => off _ _ _ _ hz c.2⟩)] at ey
    set v' : G.View := ⟨v.rid, v.steps ++ [(⟨m, p.prog.coins (v.len + 1) b.2, ex, z'⟩, b.1)]⟩ with hv'
    have len : v'.len = v.len + 1 := len_snoc ..
    have now : v'.now = b.1 := by simp [hv', View.now]
    have one (j t') (h' : t' ∈ (fixed hash (tail p.prog j v m b)).support) : t' = some v' := by
      rw [tail_eq (off _ _ _ _ hz) j p.lead] at h'
      have := replay (tail_noDraw _ _ _ _ _) (mem_full ht) (.refl _)
      exact (Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 (this ▸ mem_full h'))).1.trans ey
    rw [rounds, lawWith_call_seq, (ac s).1, PMF.pure_bind] at hr
    obtain ⟨r₁, h₁, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨g', rd'⟩ := sends (v := v') (a := more p v a o) ta tb ent _ (fun j l => Keeping p ν v j (o j) l)
      (fun j hj s' hs' ⟨u, hu, eu⟩ r hr => by
        rw [lawWith_call, (ac s').2.2.1] at hr
        obtain ⟨r', hr, e'⟩ := mem_acts hr
        have hu' : (side j s').runs j n = .live { p.live ν j v with sent := (o j).msg } := eu lt ▸ hu
        simp only [engine, hu'] at hr
        rw [if_pos (show (p.live ν j v).view.len < (p.live ν j v).req.prog.last from lt)] at hr
        obtain ⟨x1, h1, hr⟩ := mem_fixed_seq hr
        obtain rfl := one j x1 (by have := adv j; erw [this] at h1; exact h1)
        obtain ⟨x2, h2, hr⟩ := mem_fixed_seq hr
        obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
        subst e'
        exact ⟨(o j).msg, (side j s').joined, x2, h2, rfl⟩) hs (fun j hj => (rd j).2 hj) r₁ h₁
    refine ih (v := v') (by omega) ep (along_step ok sh fits ha hm' _ _ (fun e4 j hj => ?_) _) (by rw [len, now]; exact keep v a o z _ ep hm' hz)
      g' rd' r (by rw [len, now]; exact hr)
    have ht := sh.preparers.1 (sh.dealers j hj).1
    obtain ⟨d, w⟩ := tz j ht e4 hj
    obtain ⟨d', w'⟩ := tz' e4 j hj
    refine (w'.unique w fun i hi => ?_).2
    unfold Msg.part
    split_ifs with hd
    · exact lists_stand sh hm' (by simp only [Program.when, hj, hi, and_self, if_true, e4]) rfl
    · rfl

/-- **All targets pass,** each on its engine, if the coins meet no node on the digests of the run. -/
theorem posts_both (tight : ∀ x, p.prog.target x = none) {mac : G.H → G.H → G.Mac} (z₀ : Z 0 rid 0)
    (hm : ∀ j ∈ p.prog.targets, ∀ w ∈ p.prog.targets, w ≠ j → mac j w = (hid.mix p.known).join rid j w)
    (hj : ∀ j ∈ p.prog.targets, (side j s₀).runs j n = .joining (p.live ν j ⟨rid, []⟩)) :
    ∀ r ∈ (lawWith h (post p.prog p.gather p.write n y rid mac) s₀).support, Same s₀ r.2 ∧ Z p.prog.last r.1.1 r.1.2 ∧
      p.Follows ((hid.mix p.known).src rid) r.1.2 p.prog.span ∧ ∃ (y : G.Outs) (out : G.H → G.Result),
        (∀ s o u, p.prog.out s o = some u → (G.kind s).pts.Shares ((G.kind s).slot u.wire.slot) Set.univ G.f (y s o)
          (p.prog.wire u.wire none (p.hand ((hid.mix p.known).src rid)) (p.prog.inView r.1.2))) ∧
        ∀ j ∈ p.prog.targets, (side j r.2).runs j n = .passed rid (out j) ∧ (out j).digest = r.1.1 ∧
          (out j).shown = p.prog.showing j (p.prog.inView r.1.2) (fun x => some (r.1.2 x)) ∧
          ∀ s o, ((out j).held s o).map (·.point) = (p.prog.out s o).map fun _ => y s o j := by
  intro r hr
  obtain ⟨r₁, h₁, hr⟩ := mem_lawWith_seq.1 hr
  have refl : Same s₀ s₀ := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨g₁, rd⟩ := sends (v := ⟨rid, []⟩) (a := 0) ta tb ent _ (fun j l => l = .joining (p.live ν j ⟨rid, []⟩))
    (fun w hw s hs hu r hr => by
      rw [lawWith_call, (ac s).2.1] at hr
      obtain ⟨r', hr, e'⟩ := mem_acts hr
      simp only [engine, hu] at hr
      rw [if_pos (by
        refine sum_congr rfl fun j hj => ?_
        rw [hm j (mem_of_mem_erase hj) w hw (ne_of_mem_erase hj).symm]
        erw [hs.table ta tb w]
        unfold tab
        split_ifs with c
        · exact if_neg fun q => q w (Sym2.mem_mk_right j w) c
        · rfl)] at hr
      obtain ⟨x, hx, hr⟩ := mem_fixed_seq hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      subst e'
      exact ⟨0, _, x, hx, rfl⟩) refl hj r₁ h₁
  obtain ⟨r₂, h₂, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g₂, v, e, ep, now, al, hz, rd₂⟩ := rounds_both (v := ⟨rid, []⟩) ta tb ent ac ok hP fits no off keep _ (zero_add _) rfl
    (along_first hP.shape _) z₀ g₁ rd r₂ h₂
  obtain ⟨r₃, h₃, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  obtain ⟨g₃, b₃⟩ := all_support (n := n) _ (fun w l => ∃ u, l = .live { p.live ν w v with sent := u })
    (fun w _ l => l = .passed v.rid (Live.result (p.live ν w v) (tab p hid w) w)) (fun w hw s hs ⟨u, hu⟩ r hr => by
      have zero := along_verdict (ν := ν) (o := r₂.1.2.2) ok hP fits al e
        (fun l => by_contra fun c => no _ (.inr ⟨ep ▸ follows_depth hP.shape al e, l, ep ▸ c⟩)) hw fun j => by
          have := (rd₂ j).1
          unfold Said at this
          rw [if_neg (show ¬ v.len < p.prog.last by omega)] at this
          split_ifs at this with ht
          · rw [this]; simp only [Sent.toward, hw, true_and]
          · rw [this, if_neg fun c => ht (hP.shape.preparers.1 c.1)]; rfl
      rw [← hs.table ta tb] at zero
      rw [lawWith_call, (ac s).2.2.2] at hr
      obtain ⟨r', hr, e'⟩ := mem_acts hr
      simp only [engine, hu] at hr
      rw [if_pos ⟨e, fun x c => (nomatch (tight x).symm.trans c), fun c _ => zero c⟩] at hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      subst e'
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_, fun l ne => put_ne _ ne ..⟩
      rw [← hs.table ta tb]
      exact put_self ..) g₂ (fun w hw => ((rd₂ w).2 hw).imp fun _ c => c.1) r₃ h₃
  have sh := hP.shape
  have hf := follows_span sh al e
  have re := replies_last sh al e
  have sp := spread (hid := hid) ok fits ν v
  subst ep
  refine ⟨g₃, e ▸ now ▸ hz, hf, fun s o j =>
    ((p.prog.out s o).map fun u => p.prog.wire u.wire (some j) (world p hid ν v j).toHand (p.prog.inView r₂.1.2.1)).getD 0,
    fun j => Live.result (p.live ν j v) (tab p hid j) j, fun s o u hu => ?_, fun j hj => ⟨(b₃ j).1 hj, now, ?_, fun s o => ?_⟩⟩
  · simp only [hu, Option.map_some, Option.getD_some]
    exact (wire_shares sp (sh.outputs s o u hu).1 _).1
  · show p.prog.showing j (p.prog.replies v.seen) (fun _ => none) = _
    rw [re]
    funext x
    unfold Program.showing
    split
    · rfl
    · next S φ w r => exact nomatch (tight x).symm.trans (show p.prog.target x = some w by simp only [Program.target, r])
    · rfl
  · show ((p.prog.out s o).map fun u => (⟨_, p.prog.wire u.wire (some j) (world p hid ν v j).toHand (p.prog.replies v.seen), _⟩ : G.Held s)).map _ = _
    rw [re]
    cases hu : p.prog.out s o <;> simp [hu]

end MoulinCores.Run.Mixed.Both
