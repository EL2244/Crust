import DevicePrivacy.LedgerRules.LiveChains
import LedgerRules.LiveLaw
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Blocks of many bodies, strangers' moves, crediting, hot probes. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth} {a : Arch W (Hs.S W)}
  {N : Slot o P Hs} {D : List (Call W)} {spent : Note W → Prop} {used : Nat → Prop}

abbrev Ent (W : Type) := Body W × Nat × W
variable (Au N D a spent used) in
/-- entry y has witnesses z, passes the native checks, and nothing it needs is gone -/
structure Ready (y : Ent W) (z : WB W) : Prop where
  body : z.b = y.1
  t : z.t = a.views.length
  real : Real o P z
  ok : BOk Au N (fun _ => True) D z
  an : Anch o P Hs a.leaves a.views z
  nat : BodyOk o P Hs a.ancs a.views.length y
  free : ∀ m ∈ (z.mv o P).ins, ¬ spent m
  coin : z.b.coin = 0 ∨ ¬ used z.b.coin
variable (o P) in
def Apart (z z' : WB W) : Prop := (∀ m ∈ (z.mv o P).ins, m ∉ (z'.mv o P).ins) ∧ (z.b.coin = 0 ∨ z'.b.coin ≠ z.b.coin)
theorem mem_shown {l : List (W × W)} {x d} (m : d ∈ shown (l.map (x, ·))) : ∃ g ∈ l, d.2 = g.1 ∨ d.2 = g.2 := by
  obtain ⟨_, mg, e⟩ := mem_flatMap.1 m
  obtain ⟨g, mp, rfl⟩ := mem_map.1 mg
  simp only [dated, mem_cons, not_mem_nil, or_false] at e
  exact ⟨g, mp, e.imp (congrArg _) (congrArg _)⟩
/-- Ready entries that share no input and no coin are accepted in any order and grouping, if they fit. -/
theorem ArchOk.accepts (hP : P.Ok) (law : Law o P Hs) (c : ArchOk o P Hs a) (H : Guard Au N D a.leaves a.views spent used)
    {b : Blk W} {ms} (z : Ent W → WB W) (r : ∀ y ∈ b.flatten, Ready Au a N D spent used y (z y))
    (ap : b.flatten.Pairwise fun y y' => Apart o P (z y) (z y')) (room : a.views.length + 1 < 2 ^ P.dH)
    (fit : (b.leaves ++ ms).length ≤ P.room) (one : (!P.one || b.all Pack.one) = true) : ∃ s', apply o P Hs a.st b ms = .ok s' := by
  have v : shown (b.view o P ms).pairs = b.flatten.flatMap fun y => shown (y.1.pairs.map (y.1.x.toNat, ·)) := by
    simp [shown, Blk.view, flatMap_assoc]
  refine c.spec.accepts hP law room fit one (fun y m => (r y m).nat) ?_ fun d m md => ?_
  · rw [v, Nodup, pairwise_flatMap]
    refine ⟨fun y m => shown_nodup (nodup_cons.1 (r y m).nat.nodup).2, ap.imp_of_mem fun {y y'} m m' k d q d' q' e => ?_⟩
    obtain ⟨g, mg, u⟩ := mem_shown q
    obtain ⟨g', mg', u'⟩ := mem_shown q'
    obtain ⟨n, m1, m2⟩ | ⟨q1, q2⟩ := H.cross (r y m).t (r y m).ok (r y m).an (r y' m').t (r y' m').ok (r y' m').an
      ((r y m).body ▸ mg) ((r y' m').body ▸ mg') u (e ▸ u') ((r y m).real _)
    · exact k.1 n m1 m2
    · exact k.2.elim q1 (· q2)
  · obtain ⟨y, my, q⟩ := mem_flatMap.1 (v ▸ m)
    obtain ⟨g, mg, u⟩ := mem_shown q
    obtain ⟨n, m1, m2⟩ | ⟨q1, q2⟩ := H.block (r y my).t (r y my).ok (r y my).an ((r y my).body ▸ mg) md u ((r y my).real _)
    · exact (r y my).free n m1 m2
    · exact (r y my).coin.elim q1 (· q2)

/-- native checks and anchoring carry over to any chain that holds the anchor, inside the body's life -/
theorem BodyOk.later {as as' t t'} {y : Ent W} (h : BodyOk o P Hs as t y) (k : as'[y.2.1]? = as[y.2.1]?)
    (till : y.1.till = 0 ∨ t' ≤ y.1.till.toNat) (age : t' ≤ Hs.exp y.1.x.toNat) : BodyOk o P Hs as' t' y :=
  { h with expiry := till, known := k ▸ h.known, age := age }
/-- a lifted entry passes the same native checks, -/
theorem BodyOk.lift {as t n an} {y : Ent W} (h : BodyOk o P Hs as t y) (l : y.2.1 ≤ n) (e : as[n]? = some an) :
    BodyOk o P Hs as t (y.1, n, an.word o P) :=
  { h with idx := Nat.le_trans h.idx (P.x_mono l), known := ⟨an, e, rfl⟩ }
/-- and its facts stay true -/
theorem lift_true (hP : P.Ok) (c : ArchOk o P Hs a) {n0 n l a0 an} (g : a.lift o P n0 n = some l) (e0 : a.ancs[n0]? = some a0)
    (e : a.ancs[n]? = some an) (b : Body W) (k ls w) :
    postF o P (an.word o P, l) [.v (b.vpub o P (a0.word o P) k)] = some (.v (b.vpub o P (an.word o P) k)) ∧
    post o P (an.word o P, l) [(.v (b.vpub o P (a0.word o P) k), .v ls w)] = some (.v (b.vpub o P (an.word o P) k), .v (l :: ls) w) ∧
    R o P Hs Au (.v (b.vpub o P (an.word o P) k)) (.v (l :: ls) w) = R o P Hs Au (.v (b.vpub o P (a0.word o P) k)) (.v ls w) := by
  obtain ⟨_, _, q0, q, _, low, u⟩ := lift_valid hP c.spec.anc g
  cases e0.symm.trans q0; cases e.symm.trans q
  have f : postF o P (an.word o P, l) [.v (b.vpub o P (a0.word o P) k)] = some (.v (b.vpub o P (an.word o P) k)) := by
    simp only [postF]; rw [if_pos (by rw [u]; rfl)]; rfl
  refine ⟨f, by simp only [post, f]; rfl, ?_⟩
  simp only [R]; rw [show (b.vpub o P (an.word o P) k).anc = an.word o P from rfl, u]; rfl

/-- Scan credits exactly the filed, unspent notes of the key. -/
theorem ArchOk.accept_iff (hP : P.Ok) (c : ArchOk o P Hs a) (H : Guard Au N D a.leaves a.views spent used) {k m}
    (d : heldC N.sc k m (P.x a.views.length) ⊆ D) :
    accept o P Hs a k m = true ↔ m.pk = k.pk o P ∧ (∃ l ∈ a.leaves, m.cm o ∈ l) ∧ ¬ spent m := by
  simp only [accept, hP.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem, and_assoc]
  refine and_congr_right fun pk => and_congr_right fun ⟨l, ml, g⟩ => ⟨fun lv s => ?_, fun u => (c.unspent H d pk ml g u).2⟩
  obtain ⟨g, mg, e⟩ := H.shows (append_subset.1 d).1 pk s
  exact c.live.1 lv g mg e

/-- an action is keyed, an output, or shows a first word under a tag of the slot Virt -/
theorem kinds (cx : Cx o P D) {z k u} (p : APk N D z k u) :
    (u.nk o P z.b.x).1 = true ∨ u.out o P = true ∨ (u.isV o P = true ∧ VT o D u.g.1) := by
  cases s : u.p.sp
  · cases v : u.isV o P
    · exact .inr (.inl (by simp [AP.out, s, v]))
    · have g := N.vg (isV_on v) u.p.o z.b.x u.p.row
      have g0 := p.ok.g0; have d := (p.virt v).2
      simp only [AP.isV] at v
      simp only [AP.nk, Pos.g0, Pos.key, p.e, s, v, vsel, vor, vand, Bool.false_or, Bool.true_and, ite_true] at g0 ⊢
      split at g
      · exact .inl ‹_›
      · next q => rw [if_neg q] at g0; exact .inr (.inr ⟨trivial, g0 ▸ g.1.mono d⟩)
  · exact .inl (by rw [p.spk cx s])
/-- For witnessed real actions g0 fixes g1, so under the two-epoch window the g0 words of the older index need no probe. -/
theorem hot_ok {Sg lv vs Z} (cx : Cx o P D) (H : COk Au N Sg D lv vs Z) {z g} (b : BOk Au N Sg D z) (nv : Real o P z)
    (mg : g ∈ z.b.pairs) : (∀ d ∈ dated (z.b.x.toNat, g), d.2 ∉ setOf P true vs d.1) ↔
      g.1 ∉ PrunedWindows.fwd vs z.b.x.toNat ∧ g.2 ∉ setOf P true vs (z.b.x.toNat + 1) := by
  refine PrunedWindows.hot_probe (g := (z.b.x.toNat, g)) fun t mt ex e => ?_
  obtain ⟨y, my, mt⟩ := mem_flatMap.1 (H.acts ▸ mt)
  obtain ⟨_, mp, rfl⟩ := mem_map.1 mt
  have h := (H.body y my).1
  obtain ⟨u, mu, rfl⟩ := h.pair cx mp
  obtain ⟨v, mv, rfl⟩ := b.pair cx mg
  obtain ⟨_, _, pu⟩ := h.ap mu; obtain ⟨_, _, pv⟩ := b.ap mv
  have ex : y.b.x = z.b.x := UInt64.toNat_inj.1 ex
  have e : u.g.1 = v.g.1 := e
  show u.g.2 = v.g.2
  have ky : ∀ {z k a}, APk N D z k a → (a.nk o P z.b.x).1 = true → a.g.1 = Hs.Nf (val o) (a.nk o P z.b.x).2.1 z.b.x ∧
      ∃ t, (t = DomainTagNumber.nf ∨ 64 ≤ t ∧ t < 128) ∧ Tag o D t a.g.1 := fun p s =>
    have q := by simpa using (p.keyed s).1
    ⟨q, q ▸ nf_tag N p.nf.1⟩
  have cm : ∀ {z k a}, APk N D z k a → a.out o P = true → Tag o D DomainTagNumber.cm a.g.1 := fun p s => (p.out cx s).1 ▸ p.cmT
  rcases kinds cx pv with sv | sv | sv
  · obtain ⟨q, t, r, tg⟩ := ky pv sv
    rcases kinds cx pu with su | su | su
    · have k := (N.nf_inj cx.nc pu.nf.1 pv.nf.1 ((ky pu su).1.symm.trans (e.trans q))).1
      rw [show u.g.2 = _ from (pu.keyed su).2, show v.g.2 = _ from (pv.keyed sv).2, k, ex]
    · cases cx.tag (cm pu su) (e ▸ tg); exact absurd r (by decide)
    · have := cx.vt (e ▸ tg) su.2; rcases r with rfl | r; exact absurd this (by decide); omega
  · rcases kinds cx pu with su | su | su
    · obtain ⟨_, t, r, tg⟩ := ky pu su
      cases cx.tag (cm pv sv) (e ▸ tg); exact absurd r (by decide)
    · obtain ⟨a1, a2, _⟩ := pu.out cx su; obtain ⟨b1, b2, _⟩ := pv.out cx sv
      rw [a2, b2]; exact (cx.pcm pu.pos pv.pos (a1.symm.trans (e.trans b1))).2.1
    · exact absurd (cx.vt (e ▸ cm pv sv) su.2) (by decide)
  · exact (nv _ ⟨v, mv, sv.1, .inl rfl⟩).elim
end DevicePrivacy.LedgerRules.ChainCircuits
