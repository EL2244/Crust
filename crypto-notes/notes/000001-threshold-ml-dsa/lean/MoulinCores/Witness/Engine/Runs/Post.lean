import SeedEngine.Proof.Honest

/-! # An honest batch on the messages of the engine, at any point of a game

No party is corrupt. The coordinator adds messages, keeps the chain of digests by calls of the hash, and returns sums. Under a fixed function
whose coins meet no node, all targets pass. -/
noncomputable section
namespace MoulinCores.Run.Post
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof SeedEngine.Proof.Game SeedEngine.Proof.Honest
variable {G : Setting} [G.Chosen]

section Driver
variable (P : G.Program) (ga : G.Replies → (G.H → G.Sent) → G.Msg) (wr : ℕ → G.Msg → G.Str) (n : ℕ) (y : G.Entry)
/-- One call for each target in turn. -/
def toAll {β : Type} (z : β) (f : G.H → Prog G.Call (Call.Ans G) β) : Prog G.Call (Call.Ans G) (G.H → β) :=
  inTurn fun j => if j ∈ P.targets then f j else pure z
/-- `k` rounds after round `l`, with the digest `g`, the messages `o` and the replies `a` so far. -/
def rounds : ℕ → ℕ → G.Dg → (G.H → G.Sent) → G.Replies → Prog G.Call (Call.Ans G) (G.Dg × G.Replies × (G.H → G.Sent))
  | 0, _, g, o, a => pure (g, a, o)
  | k + 1, l, g, o, a => do
    let m := ga (P.pub (P.before (l + 1) a)) o
    let e := wr (l + 1) (P.keep (l + 1) m)
    let d : G.Dg × G.Coins × G.Tail ← call (Call.hash (.chain (l + 1) g e))
    let o' ← toAll P .stop fun j => call (Call.reply j n e y)
    rounds k (l + 1) d.1 o' fun x => if P.round x = l + 1 then m (.prog x) else a x
/-- The batch from the reply to Join on, for the run number `n`. It gives the last digest and the replies. -/
def post (rid : G.Dg) (mac : G.H → G.H → G.Mac) : Prog G.Call (Call.Ans G) (G.Dg × G.Replies) := do
  let o ← toAll P .stop fun v => call (Call.join v n (∑ j ∈ P.targets.erase v, mac j v) fun _ => y)
  let r ← rounds P ga wr n y P.last 0 rid o 0
  let _ ← toAll P () fun w => call (Call.verdict w n (∑ j, (r.2.2 j).toward w))
  pure (r.1, r.2.1)
end Driver

variable {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View} {a : G.Replies} {o : G.H → G.Sent}
  {hash : (z : G.Hash) → Hash.Ans G z} {α : Type} {n : ℕ} {y : G.Entry}
/-- The table that holds the whole function. -/
def full (hash : (z : G.Hash) → Hash.Ans G z) : Tb G := fun z => some (hash z)
theorem law_full (q : Prog G.Hash (Hash.Ans G) α) : lawWith (orc G) q (full hash) = (fixed hash q).map (·, full hash) := by
  induction q with
  | ret b => exact (PMF.pure_map (·, full hash) b).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    show (orc G z (full hash)).bind _ = _
    rw [show orc G z (full hash) = _ from ro_some _ rfl, PMF.pure_bind]; exact ih _
theorem mem_full {q : Prog G.Hash (Hash.Ans G) α} {b} (h : b ∈ (fixed hash q).support) : (b, full hash) ∈ (lawWith (orc G) q (full hash)).support := by
  rw [law_full]; exact (PMF.mem_support_map_iff ..).2 ⟨b, h, rfl⟩
theorem mem_fixed_seq {β : Type} {q : Prog G.Hash (Hash.Ans G) α} {k : α → Prog G.Hash (Hash.Ans G) β} {b} (h : b ∈ (fixed hash (q >>= k)).support) :
    ∃ c ∈ (fixed hash q).support, b ∈ (fixed hash (k c)).support := by
  induction q with
  | ret c => exact ⟨c, (PMF.mem_support_pure_iff ..).2 rfl, h⟩
  | draw l f ih =>
    obtain ⟨c, hc, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact (ih c h).imp fun _ z => ⟨(PMF.mem_support_bind_iff ..).2 ⟨c, hc, z.1⟩, z.2⟩
  | ask z f ih => exact ih _ h

variable (X hash) in
/-- The host answers the calls of a batch as the honest parties do under the function. -/
def Acts (h : (c : G.Call) → G.Real → PMF (Call.Ans G c × G.Real)) (y : G.Entry) : Prop := ∀ s,
  (∀ z, h (.hash z) s = .pure (hash z, s)) ∧ (∀ j n m, h (.join j n m fun _ => y) s = fixed hash (engine X (.join j n m fun _ => y) s)) ∧
  (∀ j n e, h (.reply j n e y) s = fixed hash (engine X (.reply j n e y) s)) ∧ ∀ j n m, h (.verdict j n m) s = fixed hash (engine X (.verdict j n m) s)
/-- What a batch leaves. -/
def Same (s s' : G.Real) : Prop := s'.hid = s.hid ∧ s'.known = s.known ∧ s'.store = s.store ∧ s'.count = s.count
variable {h : (c : G.Call) → G.Real → PMF (Call.Ans G c × G.Real)} {s₀ s : G.Real}

theorem all_support {β : Type} {z : β} (f : G.H → Prog G.Call (Call.Ans G) β) (A : G.H → G.Run → Prop) (B : G.H → β → G.Run → Prop)
    (step : ∀ j ∈ p.prog.targets, ∀ s, Same s₀ s → A j (s.runs j n) → ∀ r ∈ (lawWith h (f j) s).support,
      Same s₀ r.2 ∧ B j r.1 (r.2.runs j n) ∧ ∀ l ≠ j, r.2.runs l = s.runs l)
    (hs : Same s₀ s) (hA : ∀ j ∈ p.prog.targets, A j (s.runs j n)) : ∀ r ∈ (lawWith h (toAll p.prog z f) s).support,
      Same s₀ r.2 ∧ ∀ j, (j ∈ p.prog.targets → B j (r.1 j) (r.2.runs j n)) ∧ (j ∉ p.prog.targets → r.1 j = z) :=
  inTurn_support _ (Same s₀) (fun j s => j ∈ p.prog.targets → A j (s.runs j n))
    (fun j b s => (j ∈ p.prog.targets → B j b (s.runs j n)) ∧ (j ∉ p.prog.targets → b = z)) (fun j s hs ha r hr => by
      split_ifs at hr with hj
      · obtain ⟨g, b, k⟩ := step j hj s hs (ha hj) r hr
        exact ⟨g, ⟨fun _ => b, fun c => absurd hj c⟩, fun l ne => by rw [k l ne]; exact ⟨id, fun _ => id⟩⟩
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨hs, ⟨fun c => absurd c hj, fun _ => rfl⟩, fun _ _ => ⟨id, fun _ => id⟩⟩) hs hA

variable (X p hid ν v a) in
/-- All targets have sent on the view. -/
def Sent' (o : G.H → G.Sent) (hash : (z : G.Hash) → Hash.Ans G z) (n : ℕ) (s : G.Real) : Prop := ∀ j, Said X p hid ν v a (full hash) j (o j) ∧ (j ∈ p.prog.targets → Keeping p ν v j (o j) (s.runs j n))
variable (clean : G.corrupt = ∅) (tb : s₀.table p.prog = hid.mix p.known) (ent : ∀ rid a j k, entryAt p hid rid a j k = y)
omit clean ent in
include tb in
theorem Same.table (hs : Same s₀ s) : s.table p.prog = hid.mix p.known := by rw [Real.table, hs.1, hs.2.1]; exact tb
include clean in
theorem tab_all (j) : tab p hid j = hid.mix p.known := tab_honest (by simp [clean])
include clean tb ent in
theorem sends (f : G.H → Prog G.Call (Call.Ans G) G.Sent) (A : G.H → G.Run → Prop)
    (step : ∀ j ∈ p.prog.targets, ∀ s, Same s₀ s → A j (s.runs j n) → ∀ r ∈ (lawWith h (f j) s).support,
      ∃ u jn, ∃ x ∈ (fixed hash (Live.send X { p.live ν j v with sent := u } (s.table p.prog) j y)).support,
        r = (x.1, { s with runs := put s.runs j n (.live x.2), joined := jn }))
    (hs : Same s₀ s) (hA : ∀ j ∈ p.prog.targets, A j (s.runs j n)) :
    ∀ r ∈ (lawWith h (toAll p.prog .stop f) s).support, Same s₀ r.2 ∧ Sent' X p hid ν v a r.1 hash n r.2 := fun r hr => by
  obtain ⟨g, b⟩ := all_support f A (fun j b l => Said X p hid ν v a (full hash) j b ∧ Keeping p ν v j b l) (fun j hj s hs ha r hr => by
    obtain ⟨u, jn, x, hx, rfl⟩ := step j hj s hs ha r hr
    rw [hs.table tb, ← tab_all clean j, ← ent v.rid a j (v.len + 1)] at hx
    obtain ⟨-, sd, kp⟩ := said_of_send hj u _ (mem_full hx)
    exact ⟨hs, ⟨sd, by simpa only [put_self] using kp⟩, fun l ne => put_ne _ ne ..⟩) hs hA r hr
  refine ⟨g, fun j => ?_⟩
  by_cases hj : j ∈ p.prog.targets
  exacts [⟨((b j).1 hj).1, fun _ => ((b j).1 hj).2⟩, ⟨by rw [Said, if_neg hj]; exact (b j).2 hj, fun c => absurd c hj⟩]
theorem Sent'.coins (r : Sent' X p hid ν v a o hash n s) (lt : v.len < p.prog.last) : ∃ z : G.H → ℕ → G.K.Λ,
    (∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) ∧
    ∀ j ∈ p.prog.targets, v.len + 1 = p.prog.tied + 4 → j ∈ p.prog.dealers →
      ∃ d, Grown (full hash) v.now j ((o j).msg.part j) (parts (p.prog.layers j)) d (z j) :=
  Ready.coins (s := ({ s with runs := fun j _ => s.runs j n }, full hash)) (fun j => ⟨(r j).1, fun hj => (r j).2 hj.1⟩) lt

variable (ac : Acts X hash h y) (ok : G.Ok) (hP : p.prog.Good N X) (fits : p.Fits X) {rid : G.Dg}
  (no : ∀ a, ¬ p.Refused ((hid.mix p.known).src rid) a) {Z : ℕ → G.Dg → G.Replies → Prop}
section On
variable (off : ∀ r g e a, Z r g a → ¬ Hits p.prog (r + 1) (p.prog.coins (r + 1) (hash (.chain (r + 1) g e)).2))
  (keep : ∀ v a o (z : G.H → ℕ → G.K.Λ) e, v.rid = rid → (∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) →
    Z v.len v.now a → Z (v.len + 1) (hash (.chain (v.len + 1) v.now e)).1 (more p v a o))
include clean tb ent ac ok hP fits no off keep
theorem rounds_on (k : ℕ) (e : v.len + k = p.prog.last) (ep : v.rid = rid) (ha : Along p hid v a) (hz : Z v.len v.now a) (hs : Same s₀ s)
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
    obtain ⟨g', rd'⟩ := sends (v := v') (a := more p v a o) clean tb ent _ (fun j l => Keeping p ν v j (o j) l)
      (fun j hj s' hs' ⟨u, hu, eu⟩ r hr => by
        rw [lawWith_call, (ac s').2.2.1] at hr
        have hu' : s'.runs j n = .live { p.live ν j v with sent := (o j).msg } := eu lt ▸ hu
        simp only [engine, hu'] at hr
        rw [if_pos (show (p.live ν j v).view.len < (p.live ν j v).req.prog.last from lt)] at hr
        obtain ⟨x1, h1, hr⟩ := mem_fixed_seq hr
        obtain rfl := one j x1 (by have := adv j; erw [this] at h1; exact h1)
        obtain ⟨x2, h2, hr⟩ := mem_fixed_seq hr
        exact ⟨(o j).msg, s'.joined, x2, h2, (PMF.mem_support_pure_iff ..).1 hr⟩) hs (fun j hj => (rd j).2 hj) r₁ h₁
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

/-- **All targets pass,** if the coins meet no node on the digests of the run. -/
theorem posts_on (tight : ∀ x, p.prog.target x = none) {mac : G.H → G.H → G.Mac} (z₀ : Z 0 rid 0)
    (hm : ∀ j ∈ p.prog.targets, ∀ w ∈ p.prog.targets, w ≠ j → mac j w = (s₀.table p.prog).join rid j w)
    (hj : ∀ j ∈ p.prog.targets, s₀.runs j n = .joining (p.live ν j ⟨rid, []⟩)) :
    ∀ r ∈ (lawWith h (post p.prog p.gather p.write n y rid mac) s₀).support, Same s₀ r.2 ∧ Z p.prog.last r.1.1 r.1.2 ∧
      ∃ out : G.H → G.Result, p.Passed ((hid.mix p.known).src rid) rid r.1.2 (fun j => some (out j)) ∧
        ∀ j ∈ p.prog.targets, r.2.runs j n = .passed rid (out j) ∧ (out j).digest = r.1.1 := by
  intro r hr
  obtain ⟨r₁, h₁, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g₁, rd⟩ := sends (v := ⟨rid, []⟩) (a := 0) clean tb ent _ (fun j l => l = .joining (p.live ν j ⟨rid, []⟩))
    (fun w hw s hs hu r hr => by
      rw [lawWith_call, (ac s).2.1] at hr
      simp only [engine, hu] at hr
      rw [if_pos (by
        refine sum_congr rfl fun j hj => ?_
        rw [hm j (mem_of_mem_erase hj) w hw (ne_of_mem_erase hj).symm, tb, ← hs.table tb]; rfl)] at hr
      obtain ⟨x, hx, hr⟩ := mem_fixed_seq hr
      exact ⟨0, _, x, hx, (PMF.mem_support_pure_iff ..).1 hr⟩) ⟨rfl, rfl, rfl, rfl⟩ hj r₁ h₁
  obtain ⟨r₂, h₂, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g₂, v, e, ep, now, al, hz, rd₂⟩ := rounds_on (v := ⟨rid, []⟩) clean tb ent ac ok hP fits no off keep _ (zero_add _) rfl
    (along_first hP.shape _) z₀ g₁ rd r₂ h₂
  obtain ⟨r₃, h₃, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  have got (w) : gotOf p r₂.1.2.1 w = fun _ => none := funext fun x => if_neg (by simp [tight])
  obtain ⟨g₃, b₃⟩ := all_support (n := n) _ (fun w l => ∃ u, l = .live { p.live ν w v with sent := u })
    (fun w _ l => l = .passed v.rid (Live.result (p.live ν w v) (hid.mix p.known) w)) (fun w hw s hs ⟨u, hu⟩ r hr => by
      have zero := along_verdict (ν := ν) (o := r₂.1.2.2) ok hP fits al e
        (fun l => by_contra fun c => no _ (.inr ⟨ep ▸ follows_depth hP.shape al e, l, ep ▸ c⟩)) hw fun j => by
          have := (rd₂ j).1
          unfold Said at this
          rw [if_neg (show ¬ v.len < p.prog.last by omega)] at this
          split_ifs at this with ht
          · rw [this]; simp only [Sent.toward, hw, true_and]
          · rw [this, if_neg fun c => ht (hP.shape.preparers.1 c.1)]; rfl
      rw [tab_all clean, ← hs.table tb] at zero
      rw [lawWith_call, (ac s).2.2.2] at hr
      simp only [engine, hu] at hr
      rw [if_pos ⟨e, fun x c => (nomatch (tight x).symm.trans c), fun c _ => zero c⟩] at hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      refine ⟨hs, ?_, fun l ne => put_ne _ ne ..⟩
      rw [← hs.table tb]
      exact put_self ..) g₂ (fun w hw => ((rd₂ w).2 hw).imp fun _ c => c.1) r₃ h₃
  refine ⟨g₃, e ▸ now ▸ hz, fun j => Live.result (p.live ν j v) (hid.mix p.known) j, ?_, fun j hj => ⟨ep ▸ (b₃ j).1 hj, now⟩⟩
  exact ep ▸ along_passed (ν := ν) ok hP.shape fits al e fun j _ => by rw [got]; rfl
end On

variable (off : ∀ r g e, ¬ Hits p.prog r (p.prog.coins r (hash (.chain r g e)).2))
  (keep : ∀ v a o (z : G.H → ℕ → G.K.Λ) e, v.rid = rid → (∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) →
    Z v.len v.now a → Z (v.len + 1) (hash (.chain (v.len + 1) v.now e)).1 (more p v a o))
include clean tb ent ac ok hP fits no off keep
theorem rounds_support (k : ℕ) (e : v.len + k = p.prog.last) (ep : v.rid = rid) (ha : Along p hid v a) (hz : Z v.len v.now a) (hs : Same s₀ s)
    (rd : Sent' X p hid ν v a o hash n s) : ∀ r ∈ (lawWith h (rounds p.prog p.gather p.write n y k v.len v.now o a) s).support,
      Same s₀ r.2 ∧ ∃ v', v'.len = p.prog.last ∧ v'.rid = rid ∧ v'.now = r.1.1 ∧ Along p hid v' r.1.2.1 ∧ Z v'.len v'.now r.1.2.1 ∧
        Sent' X p hid ν v' r.1.2.1 r.1.2.2 hash n r.2 :=
  rounds_on clean tb ent ac ok hP fits no (fun _ _ _ _ _ => off _ _ _) keep k e ep ha hz hs rd
/-- **All targets pass.** -/
theorem posts (tight : ∀ x, p.prog.target x = none) {mac : G.H → G.H → G.Mac} (z₀ : Z 0 rid 0)
    (hm : ∀ j ∈ p.prog.targets, ∀ w ∈ p.prog.targets, w ≠ j → mac j w = (s₀.table p.prog).join rid j w)
    (hj : ∀ j ∈ p.prog.targets, s₀.runs j n = .joining (p.live ν j ⟨rid, []⟩)) :
    ∀ r ∈ (lawWith h (post p.prog p.gather p.write n y rid mac) s₀).support, Same s₀ r.2 ∧ Z p.prog.last r.1.1 r.1.2 ∧
      ∃ out : G.H → G.Result, p.Passed ((hid.mix p.known).src rid) rid r.1.2 (fun j => some (out j)) ∧
        ∀ j ∈ p.prog.targets, r.2.runs j n = .passed rid (out j) ∧ (out j).digest = r.1.1 :=
  posts_on clean tb ent ac ok hP fits no (fun _ _ _ _ _ => off _ _ _) keep tight z₀ hm hj

end MoulinCores.Run.Post
