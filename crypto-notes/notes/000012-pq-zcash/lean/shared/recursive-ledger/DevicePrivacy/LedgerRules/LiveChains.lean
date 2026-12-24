import DevicePrivacy.LedgerRules.StateSize
import DevicePrivacy.LedgerRules.LiveBuild
import LedgerRules.SafeLink
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Liveness on chains: a signed plan is proved and mined at any live anchor and fee; a version survives. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth}
variable {ch : List (Blk W)} {s : St W (Hs.S W)} {p : Plan W} {all : List (Item W)} {f x1} {nk : Nat → W} {n : Nat} {an : Anc W}

theorem shown_take (vs : List (View W)) (n) : shown (acts (vs.take n)) ⊆ shown (acts vs) := fun _ m =>
  let ⟨g, mg, e⟩ := mem_flatMap.1 m; let ⟨v, mv, q⟩ := mem_flatMap.1 mg
  mem_flatMap.2 ⟨g, mem_flatMap.2 ⟨v, mem_of_mem_take mv, q⟩, e⟩
theorem Run.idx {vs s} (r : Run o P Hs vs s) : ∀ g ∈ acts vs, g.1 ≤ P.x vs.length := by
  induction r with
  | nil => simp [acts]
  | snoc _ f _ ih =>
    simp only [acts, flatMap_append, mem_append, flatMap_cons, flatMap_nil, append_nil, length_append]
    rintro g (m | m)
    · exact Nat.le_trans (ih g m) (P.x_mono (by omega))
    · exact Nat.le_trans (f.2.2 g m).1 (P.x_mono (by omega))
variable {a : Arch W (Hs.S W)}
theorem ArchOk.live (c : ArchOk o P Hs a) {mk} :
    a.live o P Hs mk = true ↔ ∀ g ∈ acts a.views, g.2.1 ≠ Hs.Nf (val o) mk (.ofNat g.1) := by
  have := c.spec.run.idx
  simp only [Arch.live, all_eq_true, acts, mem_flatMap, forall_exists_index, and_imp] at this ⊢
  refine ⟨fun h g v mv m e => ?_, fun h v mv g m => ?_⟩
  · have := this g v mv m; have h := h v mv g m; simp [e, Nat.lt_succ_of_le this] at h
  · have := this g v mv m; simpa [Nat.lt_succ_of_le this] using (h g v mv m).symm
theorem ArchOk.small (hP : P.Ok) (c : ArchOk o P Hs a) {n} (l : n ≤ a.views.length) : n < 2 ^ P.dH ∧ P.x n < 2 ^ 62 := by
  have := c.spec.room; have := c.spec.n; have := Nat.pow_le_pow_right (n := 2) (by omega) hP.d.2
  have := Nat.div_le_self (n - 1 - P.lag) P.E; unfold Par.x; omega
theorem ArchOk.find (hP : P.Ok) (c : ArchOk o P Hs a) (e : a.ancs[n]? = some an) (x) :
    (∀ q, a.find o P n x = some q → q.length = P.dI + P.dH ∧ (val o).climb DomainTagNumber.nd x q = an.rt ∧ (birth o P q).toNat ≤ P.x n + 1) ∧
    ((∃ l ∈ a.leaves.take n, x ∈ l) → (a.find o P n x).isSome = true) := by
  have := find_complete (o := o) (P := P) c.root c.room (n := n) (x := x) (Nat.le_of_lt (c.small hP (c.spec.anc.le e)).1)
  refine ⟨fun q g => ?_, this.2⟩
  obtain ⟨q1, q2, t, lt, _, q3⟩ := this.1 q g
  refine ⟨q1, by rw [q2, (c.spec.anc.opn n an e).2.1], ?_⟩
  have := P.x_born hP lt
  show (UInt64.ofNat _).toNat ≤ _
  rw [q3, UInt64.toNat_ofNat']; exact Nat.le_trans (Nat.mod_le _ _) this
/-- the birth that a path shows is the epoch of the first block that holds the leaf -/
theorem ArchOk.born (hP : P.Ok) (c : ArchOk o P Hs a) (l : n ≤ a.views.length) {x q} (g : a.find o P n x = some q) :
    (birth o P q).toNat = a.born P x ∧ a.leaves.findIdx (·.contains x) < n := by
  obtain ⟨h, e, g⟩ := Option.bind_eq_some_iff.1 g
  cases g
  obtain ⟨hi, pi, mn⟩ := findIdx?_eq_some_iff_getElem.1 e
  have hn : h < n ∧ h < a.leaves.length := by simp at hi; omega
  have fi : a.leaves.findIdx (·.contains x) = h := (findIdx_eq hn.2).2 ⟨by simpa using pi, fun j lj => by simpa using mn j lj⟩
  have sm := (c.small hP l).1; have := Nat.pow_le_pow_right (n := 2) (by omega) hP.d.2; have := Nat.div_le_self h P.E
  refine ⟨?_, fi ▸ hn.1⟩
  show (UInt64.ofNat (ofBits _)).toNat = _
  rw [Arch.born, fi, ← drop_drop, drop_left' (pathOf_length ..), ofBits_eq, idx_drop, ← ofBits_eq, bits_pathOf _ _ _ _ _ (by omega),
    UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (show h / P.E < _ by omega)
/-- No hash property is used. -/
theorem ArchOk.wits (hP : P.Ok) (law : Law o P Hs) (c : ArchOk o P Hs a) (h : PlanOk o P p nk all f x1)
    (e : a.ancs[n]? = some an) {sig fee}
    (filed : ∀ y ∈ all, y.1.sp = true → ∃ l ∈ a.leaves.take n, y.1.nt.cm o ∈ l)
    (unshown : ∀ y ∈ all, y.1.sp = true → ∀ w < P.x n,
      (w, Hs.Nf (val o) (y.key o P p.au) (.ofNat w)) ∉ shown (acts a.views))
    (cap : ∀ k ex, ex.length = P.C - (chunk P all k).length →
      law.cap (P.x n) (psOf o P p.au (a.find o P n) (chunk P all k) ex))
    (hx : .ofNat (P.x n) ≤ x1) (hfee : fee ≤ f.2.2.2.toNat)
    (hs : sig.map Row.shape = Au.shape ∧ P.ok (Au.met (val o) p.au (p.q.msg o P) sig) = true)
    (wd : ∀ v ∈ a.views, v.pairs.length ≤ law.wide) :
    ∃ ws, p.wits o P nk an (a.find o P n) (Hs.build o (a.views.take n)) sig = some ws ∧
      ∀ (k : Nat) w, ws[k]? = some w →
        R o P Hs Au (.v ((p.body o P Hs (P.x n) fee ws).vpub o P (an.word o P) k)) (.v [] w.1) = some [] ∧
        R o P Hs Au (.s ((p.body o P Hs (P.x n) fee ws).spub o P k)) (.s w.2) = some (Au.ports (val o) p.au (p.q.msg o P) sig) := by
  have sp := c.spec
  obtain ⟨o1, _, ⟨sn, run, o3⟩, _⟩ := sp.anc.opn n an e
  have ln : (a.views.take n).length = n := by have := sp.anc.le e; simp; omega
  have fd := c.find hP e
  have fs : ∀ y ∈ all, (fnd o P (a.find o P n) y).isSome = true := fun a m => by
    unfold fnd; split
    · exact (fd _).2 (filed a m ‹_›)
    · rfl
  obtain ⟨ws, hw⟩ := Option.isSome_iff_exists.1 (h.wits_some (an := an) (sig := sig) (hist := Hs.build o (a.views.take n)) fs
    fun k ex _ hl => law.build_some run (ln.symm ▸ cap k ex hl) (fun q m t w lw g => by
      obtain ⟨a, ma, sa, e⟩ := psOf_mem o P m t
      rw [e] at g; exact unshown a (chunk_sub P all k ma) sa w (ln ▸ lw) (shown_take _ _ g)) fun v m => wd v (mem_of_mem_take m))
  refine ⟨ws, hw, fun k w m => h.wits_R hP hw (by rw [o1]) (fun y q g => ⟨((fd y).1 q g).1, ((fd y).1 q g).2.1⟩)
    (fun k ex rows _ hl g => ?_) (o1 ▸ hx) hfee hs m⟩
  have := law.build_ok run (by rw [psOf_length, hl]; have := chunk_le P all k; omega) (fun q m t => by
    obtain ⟨a, ma, sa, e⟩ := psOf_mem o P m t
    obtain ⟨y, g⟩ := Option.isSome_iff_exists.1 ((fd _).2 (filed a (chunk_sub P all k ma) sa))
    rw [e, g, ln]; exact ((fd _).1 y g).2.2) g fun v m => wd v (mem_of_mem_take m)
  rw [ln] at this; rw [o1, o3]; exact this

variable {N : Slot o P Hs} {Sg : W × W → Prop} {D : List (Call W)} {Z : List (WB W)}
variable (o P) in
/-- no action of z is virtual -/
def Real (z : WB W) : Prop := ∀ y, ¬ z.virt o P y
variable (Au N D) in
/-- What liveness uses of integrity: spent = notes spent on the chain, used = coins used; z is offered for the next block. -/
structure Guard (lv : List (List W)) (vs : List (View W)) (spent : Note W → Prop) (used : Nat → Prop) : Prop where
  rng : ∀ {k n l}, openC o k n ⊆ D → l ∈ lv → n.cm o ∈ l → n.v ≤ P.MAX
  psi : ∀ {k n l k' n' l'}, openC o k n ⊆ D → l ∈ lv → n.cm o ∈ l → openC o k' n' ⊆ D → l' ∈ lv → n'.cm o ∈ l' →
    n.psi = n'.psi → n.cm o = n'.cm o
  burn : ∀ {k n l j d}, openC o k n ⊆ D → n.pk = k.pk o P → l ∈ lv → n.cm o ∈ l → N.nfC (k.mkk o P n) j ⊆ D →
    d ∈ shown (acts vs) → d.2 = Hs.Nf (val o) (k.mkk o P n) j → spent n
  block : ∀ {z g d}, z.t = vs.length → BOk Au N (fun _ => True) D z → Anch o P Hs lv vs z → g ∈ z.b.pairs → d ∈ shown (acts vs) →
    d.2 = g.1 ∨ d.2 = g.2 → ¬ z.virt o P d.2 → (∃ n ∈ (z.mv o P).ins, spent n) ∨ (z.b.coin ≠ 0 ∧ used z.b.coin)
  cross : ∀ {z z' g g' y}, z.t = vs.length → BOk Au N (fun _ => True) D z → Anch o P Hs lv vs z → z'.t = vs.length →
    BOk Au N (fun _ => True) D z' → Anch o P Hs lv vs z' → g ∈ z.b.pairs → g' ∈ z'.b.pairs → y = g.1 ∨ y = g.2 →
    y = g'.1 ∨ y = g'.2 → ¬ z.virt o P y → (∃ n ∈ (z.mv o P).ins, n ∈ (z'.mv o P).ins) ∨ (z.b.coin ≠ 0 ∧ z'.b.coin = z.b.coin)
  shows : ∀ {k n}, openC o k n ⊆ D → n.pk = k.pk o P → spent n →
    ∃ g ∈ acts vs, g.2.1 = Hs.Nf (val o) (k.mkk o P n) (.ofNat g.1)
theorem run_down {v h vs s} (r : Run o (upP P v) (upH Hs h) vs s) : Run o P Hs vs s := by
  induction r with
  | nil => exact .nil
  | snoc _ f e ih => exact ih.snoc f e
/-- under a schedule of parameters, with mints, for the parameters in force at the next block -/
theorem guard_fam (cx : Cx o P D) {lv vs M} {F : Fam o P Hs} (H : F.Ok Sg D lv vs Z M) : Guard (F.Au vs.length) (F.N vs.length) D lv vs
    (fun n => ∃ z ∈ Z, n ∈ (F.mv z).ins) fun u => ∃ z ∈ Z, z.b.coin = u :=
  have H' : F.Ok (fun _ => True) D lv vs Z M := { H with body := fun z m => ⟨(H.body z m).1.weak fun _ _ => trivial, (H.body z m).2⟩ }
  have dn : ∀ {t z}, Anch o (F.at' t) (upH Hs (F.h t)) lv vs z → Anch o P Hs lv vs z := fun an k l =>
    let ⟨n, a, b, c, d, sn, r, e⟩ := an k l; ⟨n, a, b, c, d, sn, run_down r, e⟩
  { rng oc ml m := let ⟨_, _, _, g⟩ := H.leaf_made cx oc ml m; g.2.2.2
    psi oc ml m oc' ml' m' g := by
      obtain ⟨t, u, mu, e1, e2, _⟩ := H.leaf_made cx oc ml m
      obtain ⟨t', u', mu', e1', e2', _⟩ := H.leaf_made cx oc' ml' m'
      rw [← e1, ← e1', H.psi cx mu mu' (by rw [e2, e2', g])]
    burn oc pk ml m q md e := H.noBurn cx oc pk ml m (F.nf _ ▸ q) md e
    block t b an mg md e nv := by
      rw [← t] at b nv ⊢
      obtain ⟨y, my, h⟩ := H'.noRoadblock cx b (dn an) mg md e nv
      exact h.imp (fun ⟨n, a, b⟩ => ⟨n, a, y, my, b⟩) fun ⟨a, b⟩ => ⟨a, y, my, b⟩
    cross {z z' _ _ _} t b an t' b' an' mg mg' e e' nv := by
      have b : F.B (fun _ => True) D z := by rw [← t] at b; exact b
      have b' : F.B (fun _ => True) D z' := by rw [← t'] at b'; exact b'
      obtain ⟨_, q, q'⟩ := (H'.word_share cx b (dn an) b' (dn an') mg mg' e e').resolve_right fun v => nv (t ▸ v.1)
      have := H'.root_cases cx b (dn an) b' (dn an') q q'
      simp only [Fam.mv, t, t'] at this; exact this
    shows oc pk := fun ⟨_, mz, m⟩ => let ⟨_, ma, e⟩ := mem_map.1 m
      (H.spent_shows cx oc pk mz ma (e ▸ (note_cm (mem_filter.1 ma).2).symm)).imp fun _ g => ⟨g.1, g.2.2⟩ }
theorem guard_of (cx : Cx o P D) {lv vs} (H : COk Au N Sg D lv vs Z) :
    Guard Au N D lv vs (fun n => ∃ z ∈ Z, n ∈ (z.mv o P).ins) fun u => ∃ z ∈ Z, z.b.coin = u := guard_fam cx (H.fam cx)
variable {spent : Note W → Prop} {used : Nat → Prop}
/-- A witnessed body that passes the native checks is accepted unless an input is spent or its coin is used. -/
theorem ArchOk.survives (hP : P.Ok) (law : Law o P Hs) (c : ArchOk o P Hs a) (H : Guard Au N D a.leaves a.views spent used)
    {z : WB W} {y} (t : z.t = a.views.length) (b : BOk Au N (fun _ => True) D z) (an : Anch o P Hs a.leaves a.views z)
    (nv : Real o P z) (ok : BodyOk o P Hs a.ancs a.views.length (z.b, y)) (room : a.views.length + 1 < 2 ^ P.dH)
    (free : ∀ m ∈ (z.mv o P).ins, ¬ spent m) (coin : z.b.coin = 0 ∨ ¬ used z.b.coin) :
    ∃ s', apply o P Hs a.st [[(z.b, y)]] = .ok s' := by
  have v : (Blk.view o P [[(z.b, y)]]).pairs = z.b.pairs.map (z.b.x.toNat, ·) := by simp [Blk.view]
  refine c.spec.accepts hP law room ?_ (by simp [Pack.one]) (by simpa using ok) (v ▸ shown_nodup (nodup_cons.1 b.nodup).2)
    fun d m md => ?_
  · have := b.count; have := hP.room; simp [Blk.leaves, Body.leaves]; omega
  · obtain ⟨_, mg, e⟩ := mem_flatMap.1 (v ▸ m)
    obtain ⟨g, mp, rfl⟩ := mem_map.1 mg
    obtain ⟨n, m1, m2⟩ | ⟨q1, q2⟩ := H.block t b an mp md
      (by simp only [dated, mem_cons, not_mem_nil, or_false] at e; exact e.imp (congrArg _) (congrArg _)) (nv _)
    · exact free n m1 m2
    · exact coin.elim q1 (· q2)
def lookIn (tab : List (Fact W × Wit W)) : Look W := fun f => (tab.find? (·.1 == f)).map (·.2)
theorem lookIn_some {tab : List (Fact W × Wit W)} {f} (h : f ∈ tab.map (·.1)) : ∃ x, lookIn tab f = some x ∧ (f, x) ∈ tab := by
  obtain ⟨y, m, rfl⟩ := mem_map.1 h
  cases q : tab.find? (·.1 == y.1) with
  | none => have := find?_eq_none.1 q y m; simp at this
  | some z =>
    have e : z.1 = y.1 := by simpa using find?_some q
    exact ⟨z.2, by simp [lookIn, q], e ▸ mem_of_find?_eq_some q⟩
/-- the calls of opening a note and of its tags up to index x -/
def heldC (N : SC o P Hs) (k : PK W) (m : Note W) (x : Nat) : List (Call W) :=
  openC o k m ++ (range (x + 1)).flatMap fun w => N.nfC (k.mkk o P m) (.ofNat w)
/-- the calls of one version: plan, coins, inputs, witnesses -/
def versC (N : SC o P Hs) (ks : Acct → PK W) (nk : Nat → W) (q : Req (Note W) W) (ck : W) (p : Plan W) (a : Arch W (Hs.S W))
    (sig : Rows W) (fee n : Nat) : List (Call W) :=
  hdC o p.q.hd ++ ChainCircuits.planC o P N.nfC p (p.items nk) (p.slot o) (.ofNat (P.x n)) fee ++
  saltC o ck q.outs.length ++ q.ins.flatMap (fun y => heldC N (ks y.1) y.2 (P.x a.views.length)) ++
  (((prove o P Hs a nk p sig fee n).map (·.2)).getD []).flatMap fun | .own f w => witC N (f, w) | _ => []
theorem ArchOk.unspent (c : ArchOk o P Hs a) (H : Guard Au N D a.leaves a.views spent used) {k m l}
    (d : heldC N.sc k m (P.x a.views.length) ⊆ D) (pk : m.pk = k.pk o P) (ml : l ∈ a.leaves) (g : m.cm o ∈ l) (u : ¬ spent m) :
    (∀ w ≤ P.x a.views.length, (w, Hs.Nf (val o) (k.mkk o P m) (.ofNat w)) ∉ shown (acts a.views)) ∧
    a.live o P Hs (k.mkk o P m) = true := by
  have d := append_subset.1 d
  have k1 : ∀ w ≤ P.x a.views.length, (w, Hs.Nf (val o) (k.mkk o P m) (.ofNat w)) ∉ shown (acts a.views) := fun w lw md =>
    u (H.burn d.1 pk ml g (fun _ x => d.2 (mem_flatMap.2 ⟨w, mem_range.2 (by omega), x⟩)) md rfl)
  exact ⟨k1, c.live.2 fun g mg e => k1 g.1 (c.spec.run.idx g mg) (mem_flatMap.2 ⟨g, mg, e ▸ .head _⟩)⟩
section
variable (hP : P.Ok) {rg} (h : PlanOk o P p nk all f x1 rg) {find hist sig ws} (e : p.wits o P nk an find hist sig = some ws) {x fee t id : Nat} {look : Look W} {anc : W}
  (hl : ∀ (k : Nat) w, ws[k]? = some w → ∃ ls, look (.v ((p.body o P Hs x fee ws).vpub o P anc k)) = some (.v ls w.1))
include hP h e hl
/-- the actions of a body under its own witnesses -/
theorem PlanOk.wb_aps {y} (my : y ∈ (wbOf o P look (p.body o P Hs x fee ws) anc t id).aps o P) :
    ∃ i ∈ all, ∃ g q, y = ⟨g, p.rho o, mkPos o P p.au i q⟩ := by
  obtain ⟨k, lk, my⟩ := mem_flatMap.1 my
  obtain ⟨l, inv⟩ := h.wits_inv e
  have lk : k < ws.length := by rw [l, ← h.lenAs]; exact mem_range.1 lk
  obtain ⟨c, pv, ex, rows, hc, hp, _, hx, _, _, ew⟩ := inv k _ (getElem?_eq_getElem lk)
  obtain ⟨q, mq, eq⟩ := mem_filterMap.1 my
  obtain ⟨ls, lo⟩ := hl k _ (getElem?_eq_getElem lk)
  simp only [wbOf, WB.x, vwOf, lo, h.vpub_g hP e x fee _ k hx, ew, witOf, gL, posLs, zip_maps, (h.cell k c pv hc hp).rho.1] at mq eq
  rcases mem_append.1 mq with mq | mq <;> obtain ⟨i, mi, rfl⟩ := mem_map.1 mq <;> cases eq
  exact ⟨i, chunk_sub P all k mi, _, _, rfl⟩
theorem PlanOk.wb_real : Real o P (wbOf o P look (p.body o P Hs x fee ws) anc t id) := fun _ ⟨_, m, v, _⟩ => by
  obtain ⟨_, _, _, _, rfl⟩ := h.wb_aps hP e hl m
  cases (mkPos_isV _).symm.trans v
theorem PlanOk.wb_ins {m} (g : m ∈ ((wbOf o P look (p.body o P Hs x fee ws) anc t id).mv o P).ins) :
    m ∈ (all.filter (·.1.sp)).map (·.1.nt) := by
  obtain ⟨y, my, rfl⟩ := mem_map.1 g
  obtain ⟨i, mi, _, _, rfl⟩ := h.wb_aps hP e hl (mem_filter.1 my).1
  have si : i.1.sp = true := (mem_filter.1 my).2
  refine mem_map.2 ⟨i, mem_filter.2 ⟨mi, si⟩, ?_⟩
  simp only [AP.note, mkPos_y hP.on (h.item i mi)]; simp [mkPos, si]
end
/-- A built plan, its inputs filed under anchor n and unspent, is proved and accepted on top of the chain at any
    fee up to the cap, with the signature made once on the plan: spend, re-proof, bump. -/
theorem ArchOk.version (law : Law o P Hs) (c : ArchOk o P Hs a) (cx : Cx o P D)
    (H : Guard Au N D a.leaves a.views spent used) (cD : ancsC o P a.ancs ⊆ D)
    {Au' ks x q ck sig fee} (b : (∀ y ∈ q.ins, y.2.v ≤ P.MAX) → Built o P Au' ks nk x q ck p all f)
    (vD : versC N.sc ks nk q ck p a sig fee n ⊆ D) (e : a.ancs[n]? = some an)
    (ins : ∀ y ∈ q.ins, y.2.pk = (ks y.1).pk o P ∧ (∃ l ∈ a.leaves.take n, y.2.cm o ∈ l) ∧ ¬ spent y.2)
    (coin : q.ext.coin = 0 ∨ ¬ used q.ext.coin) (till : q.ext.till = 0 ∨ a.views.length ≤ q.ext.till)
    (cap : ∀ ps : Ps W, ps.length = P.C ∧ (ps.filter (·.1)).length ≤ q.ins.length → (∀ u ∈ ps, u.1 = true → ∃ y ∈ q.ins,
      u.2 = ((ks y.1).mkk o P y.2, birth o P ((a.find o P n (y.2.cm o)).getD []))) → law.cap (P.x n) ps) (age : a.views.length ≤ Hs.exp (P.x n))
    (win : P.win = 0 ∨ P.x n ≤ x + P.win.toNat) (hfee : fee ≤ q.cap) (room : a.views.length + 1 < 2 ^ P.dH)
    (hs : sig.map Row.shape = Au.shape ∧ P.ok (Au.met (val o) p.au (p.q.msg o P) sig) = true)
    (wd : ∀ v ∈ a.views, v.pairs.length ≤ law.wide) :
    ∃ ws s', Built o P Au' ks nk x q ck p all f ∧ p.wits o P nk an (a.find o P n) (Hs.build o (a.views.take n)) sig = some ws ∧
      prove o P Hs a nk p sig fee n = some ([(p.body o P Hs (P.x n) fee ws, n, an.word o P)],
        (tabOf o P (p.body o P Hs (P.x n) fee ws) (an.word o P) ws).map fun y => .own y.1 y.2) ∧
      (∀ (k : Nat) w, ws[k]? = some w →
        R o P Hs Au (.v ((p.body o P Hs (P.x n) fee ws).vpub o P (an.word o P) k)) (.v [] w.1) = some [] ∧
        R o P Hs Au (.s ((p.body o P Hs (P.x n) fee ws).spub o P k)) (.s w.2) = some (Au.ports (val o) p.au (p.q.msg o P) sig)) ∧
      ((p.body o P Hs (P.x n) fee ws).pairs.flatMap fun g => [g.1, g.2]).Nodup ∧
      apply o P Hs a.st [[(p.body o P Hs (P.x n) fee ws, n, an.word o P)]] = .ok s' := by
  have hP := cx.ok
  have o1 := (c.spec.anc.opn n an e).1
  have le := c.spec.anc.le e
  simp only [versC, append_subset] at vD
  obtain ⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩ := vD
  have d4 : ∀ y ∈ q.ins, heldC N.sc (ks y.1) y.2 _ ⊆ D := fun y m _ g => d4 (mem_flatMap.2 ⟨y, m, g⟩)
  have d6 := fun y m => (append_subset.1 (d4 y m)).1
  have un := fun y m => (ins y m).2.1.elim fun _ g => c.unspent H (d4 y m) (ins y m).1 (mem_of_mem_take g.1) g.2 (ins y m).2.2
  have b := b fun y m => (ins y m).2.1.elim fun _ g => H.rng (d6 y m) (mem_of_mem_take g.1) g.2
  rw [← (b.ok.items hP).1, ← (b.ok.items hP).2] at d2
  obtain ⟨ws, hw, hR⟩ := c.wits (Au := Au) hP law b.ok e (sig := sig) (fee := fee)
    (fun a m t => let ⟨y, my, g, _⟩ := b.spend m t; g ▸ (ins y my).2.1)
    (fun a m t w l => let ⟨y, my, _, k⟩ := b.spend m t; k ▸ (un y my).1 w (by have := P.x_mono le; omega))
    (fun k ex hl => cap _ ⟨by rw [psOf_length, hl]; have := chunk_le P all k; omega, by
      have := b.ins.length_eq; have := (((take_sublist P.C _).trans (drop_sublist (k * P.C) all)).filter (·.1.sp)).length_le
      simp only [psOf_filter, length_map, chunk] at *; omega⟩ fun u mu t =>
      let ⟨i, mi, si, e⟩ := psOf_mem o P mu t; let ⟨y, my, g, j⟩ := b.spend (chunk_sub P all k mi) si; ⟨y, my, by rw [e, g, j]⟩)
    (window b.win win) (b.fee.2.1 ▸ hfee) hs wd
  have pv : prove o P Hs a nk p sig fee n = some ([(p.body o P Hs (P.x n) fee ws, n, an.word o P)],
      (tabOf o P (p.body o P Hs (P.x n) fee ws) (an.word o P) ws).map fun y => .own y.1 y.2) := by
    simp only [prove, e, Option.bind_some, proveWith_eq, hw, Option.filter, o1, Option.map_some, ite_true, Bool.and_self,
      show fee < UInt64.size from Nat.lt_of_le_of_lt (b.fee.2.1 ▸ hfee) f.2.2.2.toNat_lt, decide_true,
      (vOk_iff o P Hs Au).2 fun k w m => (hR k w m).1,
      b.ok.live hw fun a m t => let ⟨y, my, _, k⟩ := b.spend m t; k ▸ (un y my).2]
  have nd := b.ok.nodup (N := N.toSound) cx.nc hP hw (P.x n) fee (o1 ▸ d2) (b.labels (N := N.toSound) cx.nc hP cx.num d2 d3 (by
    refine pairwise_map.2 ((pairwise_map.1 b.nodup).imp_of_mem fun {y y'} m m' ne g => ne ?_)
    obtain ⟨_, ml, u⟩ := (ins y m).2.1
    obtain ⟨_, ml', u'⟩ := (ins y' m').2.1
    exact H.psi (d6 y m) (mem_of_mem_take ml) u (d6 y' m') (mem_of_mem_take ml') u' g))
  have nt := b.ok.native (Hs := Hs) (ws := ws) (P.x n) fee (by have := (c.small hP le).2; omega)
  have ok : BodyOk o P Hs a.ancs a.views.length (p.body o P Hs (P.x n) fee ws, n, an.word o P) :=
    ⟨(b.ok.count hP hw _ _).1, nd, nt.1, nt.2.1, by
      rw [nt.2.2.1, b.hd.2.2.2, ← UInt64.toNat_inj, b.hd.2.2.2]; exact till, Nat.le_of_eq nt.2.2.2, ⟨an, e, rfl⟩,
      nt.2.2.2.symm ▸ age, b.ok.short hP⟩
  have fc := b.ok.facts (Hs := Hs) hP hw (P.x n) fee n (an.word o P)
  simp only [Pack.facts, flatMap_cons, flatMap_nil, append_nil] at fc
  rw [pv] at d5
  have wd : ∀ g ∈ (p.body o P Hs (P.x n) fee ws).facts o P (an.word o P), Wd Au N (fun _ => True) D
      (lookIn (tabOf o P (p.body o P Hs (P.x n) fee ws) (an.word o P) ws)) g := fun g m => by
    obtain ⟨y, l, my⟩ := lookIn_some (fc ▸ m)
    refine ⟨y, l, ?_, fun _ u => d5 (mem_flatMap.2 ⟨_, mem_map_of_mem my, u⟩), fun _ _ _ _ => trivial⟩
    obtain ⟨k, w, mw, u | u⟩ := (mem_tabOf o P).1 my <;> cases u <;> simp [hR k w mw]
  obtain ⟨bz, az⟩ := wb_ok (id := 0) cx c.spec.anc (by omega) cD c.root ok le d1 wd
  have hl : ∀ (k : Nat) w, ws[k]? = some w → ∃ ls, lookIn (tabOf o P (p.body o P Hs (P.x n) fee ws) (an.word o P) ws)
      (.v ((p.body o P Hs (P.x n) fee ws).vpub o P (an.word o P) k)) = some (.v ls w.1) := fun k w mw => by
    obtain ⟨y, l, my⟩ := lookIn_some (mem_map_of_mem ((mem_tabOf o P).2 ⟨k, w, mw, .inl rfl⟩))
    exact ⟨[], b.ok.own hP hw _ _ (nodup_cons.1 nd).2 mw y my ▸ l⟩
  obtain ⟨s', ap⟩ := c.survives hP law H rfl bz az (b.ok.wb_real hP hw hl) ok room (fun m g => by
    obtain ⟨y, my, rfl⟩ := mem_map.1 (b.insPerm.mem_iff.1 (b.ok.wb_ins hP hw hl g))
    exact (ins y my).2.2) (by rw [← b.hd.2.2.1] at coin; exact coin)
  exact ⟨ws, s', b, hw, pv, hR, (nodup_cons.1 nd).2, ap⟩
end DevicePrivacy.LedgerRules.ChainCircuits
