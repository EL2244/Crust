import LedgerRules.ScreenEnd
import LedgerRules.SigningDeviceActs
import LedgerRules.DeviceDrawTest
import LedgerRules.StaticMemoOneReading
/-! screen_end extended by: once, heights, enrolled cards, rows tied to the family (quorum file, cc off), retries, the lane, bytes. -/
set_option linter.unusedSectionVars false
set_option linter.defProp false
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe Safe.Fam
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {R : ChainCircuits.Reads W} {F : Fam o P Hs} {A : Table W} {d : Nat} {KL : Nat → W → W × W} {al : Nat}
/-- one enrolment -/
structure Enr (W : Type) where
  T : Table W
  (sd en : W)
  br : U
  LZ : W → W
  lz : W → Roster W → Bool
  a : Nat ⊕ Roster W
  c : Card W
variable (o A KL) in
def Enr.Ok (e : Enr W) : Prop := e.T.rows <+: A.rows ∧ e.T.enrol o KL e.sd e.br e.LZ e.lz e.a = some (e.c, e.en) ∧ Small e.c
variable (o KL al) in
def Enr.quo (e : Enr W) : Quo W := match e.a with | .inl _ => ⟨1, [KL al (e.c.seed o e.sd)], o.H DomainTagNumber.hv [e.c.view o e.sd]⟩ | .inr Ro => Ro.quo o
variable (F A d) in
/-- what the proofs use, for any end that gives WitClean under SgQ (the caller ties signer, r, tmax and cc to its images) -/
def TiedBase (al : Nat) : Prop := ∀ B ∈ A.rows, B.alg = al ∧ B.d = d ∧ ∀ t, (F.at' t).branch = B.par.branch → B.par = F.at' t
variable (F A d) in
/-- the table describes a family on S -/
def Tied (al : Nat) : Prop := ∀ B ∈ A.rows, B.cc = false ∧ B.alg = al ∧ B.d = d ∧ B.tmax ≤ B.r ∧ ∀ t, (F.at' t).branch = B.par.branch → B.par = F.at' t ∧ F.Au t = quorum B.r d
theorem Tied.weak (h : Tied F A d al) : TiedBase F A d al := fun B m => let z := h B m; ⟨z.2.1, z.2.2.1, fun t e => (z.2.2.2.2 t e).1⟩
theorem Enr.Ok.spec {e : Enr W} (k : e.Ok o A KL) (ok : A.ok = true) (ti : TiedBase F A d al) : e.en = e.c.tag o d e.sd ∧ e.c.avk o d e.sd = (e.quo o KL al).au o d ∧
    KL al (e.c.seed o e.sd) ∈ (e.quo o KL al).ks ∧ e.c.key = (KL al (e.c.seed o e.sd)).1 ∧ ∀ B ∈ A.rows, (e.quo o KL al).t.toNat ≤ B.tmax := by
  obtain ⟨T0, sd, en, br, LZ, lz, a, c⟩ := e
  obtain ⟨⟨l, p⟩, h, -⟩ := k
  have h0 := h
  obtain ⟨b, u, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a1, rfl, -⟩ := ti b (p ▸ mem_append_left _ (mem_of_find?_eq_some (Option.filter_eq_some_iff.1 u).1))
  rw [a1] at h
  have ok := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).1
  obtain i | Ro := a
  · obtain ⟨x, y, z⟩ := enrol1_ok (enrol_one b.on h).2
    refine ⟨x, z, .head _, y, fun B m => ?_⟩
    have := all_eq_true.1 ok.1 B m
    simp only [Branch.ok, Bool.and_eq_true, decide_eq_true_eq] at this; exact Nat.le_trans this.1.1.1.1.1.1 this.1.1.1.1.1.2
  · have ns := Table.no_strand (later := l.map (·.row)) h0 (by rw [Table.dev, ← map_append, p]; exact ok.2)
    have h := (Option.ite_none_right_eq_some.1 (Option.ite_none_right_eq_some.1 h).2).2
    simp only [ChainCircuits.enrol, Roster.cks, b.on, all_cons, all_nil, Bool.false_or, Bool.and_eq_true, Option.ite_none_right_eq_some,
      Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨_, n⟩, _, w, _⟩, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, idxOf_lt_length_iff.1 (n ▸ (List.getElem?_eq_some_iff.1 w).1), rfl, fun B m =>
      ns B.row (by rw [Table.dev, ← map_append, p]; exact mem_map_of_mem m)⟩
def Rel.names (o : Ops W) (ρ : Rel R) : List W := ChainCircuits.names o ρ.F.q.hd.coin (ρ.F.q.acts true)
variable (o d) in
def finC (I : List (Enr W)) (L : List (Rel R)) : List (Safe.Call W) := I.flatMap (fun e => cardC o d e.sd e.c) ++ L.flatMap fun ρ => SingleDevice.inC o ρ.F.q.hd.coin (ρ.F.q.acts true)
variable (F A d KL al) in
/-- I: all enrolments. words: each txid, honest note and nullifier once; unspent honest notes within the counter. block: leaves and pads of a body differ; a released txid is mined
    under its row's dials, by the expiry or last index meant. card: the card is one that this seed enrolled, its key the seed's, in that policy; or the tag was FORGED.
    fits: every policy has t <= tmax in every row. again: a shared name, one body. -/
structure More (Ver : W × W → Prop) (J : Nat) (ch : List (Blk W × List (Mt W))) (N : List (HN W × Quo W)) (I : List (Enr W)) (L : List (Rel R)) : Prop where
  words : Words o P Hs ((hon o d N L).Sg o d Ver) J ch (N.map (·.1)) ((hon o d N L).runs.map (·.2))
  block : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, (y.1.cmF :: y.1.pairs.flatMap fun g => [g.1, g.2]).Nodup ∧ ∀ ρ ∈ L, ρ.F.q.hd.m o P = y.1.m o P →
    F.at' ρ.t = F.at' r.length ∧ ((r.length : Int) ≤ ρ.M.till ∨ r.length ≤ Hs.exp ρ.M.last.toNat ∧ 0 ≤ ρ.M.last)
  card : ∀ ρ ∈ L, (∃ e ∈ I, e.sd = ρ.sd ∧ asRead o ρ.sd ρ.c = asRead o ρ.sd e.c ∧ ρ.M.src = (e.quo o KL al).au o d ∧ ∃ k ∈ (e.quo o KL al).ks, k = KL al (e.c.seed o ρ.sd) ∧ ρ.c.key = k.1) ∨
    ρ.en = ρ.c.tag o d ρ.sd ∧ ∀ e ∈ I, e.sd = ρ.sd → e.en ≠ ρ.en
  fits : ∀ e ∈ I, e.c.avk o d e.sd = (e.quo o KL al).au o d ∧ ∀ B ∈ A.rows, (e.quo o KL al).t.toNat ≤ B.tmax
  again : ∀ ρ ∈ L, ∀ ρ' ∈ L, ∀ n ∈ ρ.names o, n ∈ ρ'.names o → ∀ b ∈ Safe.bodies (ch.map (·.1)), ∀ b' ∈ Safe.bodies (ch.map (·.1)), ρ.F.q.hd.m o P = b.m o P → ρ'.F.q.hd.m o P = b'.m o P →
    (∀ y ∈ ρ.F.q.acts true, y ∈ ρ'.F.q.acts true → ∃ x ∈ N, x.1.2 = y) → b = b'
theorem more {Ver D D2 J ch N s Cr} {I : List (Enr W)} {L : List (Rel R)} (ao : A.ok = true) (ti : TiedBase F A d al) (ok : ∀ ρ ∈ L, ρ.Ok F A d ∧ Small ρ.c) (io : ∀ e ∈ I, e.Ok o A KL)
    (nt : ∀ x ∈ N, x.1.2.pk = x.1.1.pk o P ∧ x.2.au o d = x.1.1.au) (k : relC F d (Safe.bodies (ch.map (·.1))) J N L ⊆ D) (k2 : finC o d I L ⊆ D) (hJ : P.x ch.length < J)
    (cs : ChainS o P Hs F.sch (ch.map (mb o)) s) (fr : Safe.Fresh ch) (w : WitClean F (SgQ o d 1 Ver D) ch D D2) (sc : Screened o P Hs d Cr Ver J ch N L) : More F A d KL al Ver J ch N I L := by
  have c : Cx o P D := w.elim fun _ w => w.1
  have ws := Hon.words (h := hon o d N L) ⟨nt, forall_mem_map.2 fun ρ m =>
    (press_run (Q := F.p ρ.t) c.ok.on (pressL_inv _ _ _ _ _ ((F.ok ρ.t).on _) (DefaultFormat.press_inv (ok ρ m).1.facts.2).1).1).1⟩ (append_subset.1 k).1 hJ w
  have sh : ∀ b ∈ Safe.bodies (ch.map (·.1)), b.coin < 2 ^ 256 := fun b hb => by
    obtain ⟨_, _, Z, zb, H, _⟩ := w
    obtain ⟨z, mz, rfl⟩ := mem_map.1 (zb ▸ hb)
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 (H.body z mz).1.short).2
  refine ⟨ws, fun l r ⟨p, e⟩ y my => ?_, fun ρ m => ?_, fun e m => have s := (io e m).spec ao ti; ⟨s.2.1, s.2.2.2.2⟩, fun ρ m ρ' m' _ e e' b hb b' hb' t t' u =>
    SingleDevice.again_once c ws fr (p := (_, ρ.F.q)) (p' := (_, ρ'.F.q)) (mem_map_of_mem (mem_map_of_mem m)) (mem_map_of_mem (mem_map_of_mem m'))
      (fun _ q => k2 (mem_append_right _ (mem_flatMap.2 ⟨ρ, m, q⟩))) (fun _ q => k2 (mem_append_right _ (mem_flatMap.2 ⟨ρ', m', q⟩))) e e' hb hb' t t'
      (fun y i j => let ⟨_, a, g⟩ := u y i j; ⟨_, mem_map_of_mem a, g⟩) ⟨sh b hb, sh b' hb'⟩⟩
  · have hb : y.1 ∈ Safe.bodies (ch.map (·.1)) := mem_flatMap.2 ⟨l.1, mem_reverse.2 (mem_map_of_mem (e ▸ mem_append_right _ (.head _))), mem_map_of_mem my⟩
    rw [← e, map_append] at cs
    obtain ⟨_, c0, -⟩ := cs.suffix
    obtain _ | ⟨c0, a⟩ := c0
    have bo := c0.body F.sch_ok a y my
    rw [length_map] at bo
    refine ⟨bo.nodup, fun ρ m t => ?_⟩
    obtain ⟨⟨-, hd, -, -, -, -, li, -⟩, -⟩ := ((sc _ hb).1 ρ m t).1.1
    obtain ⟨_, B, mB, br, _⟩ := Table.press_inv (ok ρ m).1.pr
    refine ⟨((ok ρ m).1.rows B mB br).1.symm.trans ((ti B ((ok ρ m).1.rd mB)).2.2 _ (bo.branch.symm.trans (hd ▸ br).symm)), li.imp (fun u => ?_) fun u => ⟨?_, by omega⟩⟩
    · have := bo.expiry.resolve_left u.1; omega
    · exact Nat.le_trans bo.age ((F.N 0).toSound.mono (by omega))
  · obtain ⟨B, mB, _, p, _⟩ := pressK_F (ok ρ m).1.facts.1
    have g := (pressF_inv (Table.dev_on B mB) p).1
    refine (Classical.em (∃ e ∈ I, e.sd = ρ.sd ∧ e.en = ρ.en)).imp (fun ⟨e, me, a, u⟩ => ?_) fun n => ⟨g, fun e me a u => n ⟨e, me, a, u⟩⟩
    obtain ⟨s1, s2, s3, s4, -⟩ := (io e me).spec ao ti
    have ce : cardC o d e.sd e.c ⊆ D := fun _ q => k2 (mem_append_left _ (mem_flatMap.2 ⟨e, me, q⟩))
    have cr : cardC o d ρ.sd ρ.c ⊆ D := fun _ q => k (mem_append_right _ (mem_flatMap.2 ⟨ρ, m, mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨_, .head _, q⟩))⟩))
    rw [a] at s1 s2 s3 s4 ce
    have tg := g.symm.trans (u.symm.trans s1)
    have x := c.card cr ce (ok ρ m).2 (io e me).2.2 tg
    obtain ⟨B', f, _⟩ := pressK_iff.1 (ok ρ m).1.facts.1
    have av := (c.nc.args (cr (.head _)) (ce (.head _)) tg).2
    exact ⟨e, me, a, x, ((sound_req f (Table.dev_on _ (mem_of_find?_eq_some f)) (ok ρ m).1.facts.1 (ok ρ m).1.yes).1.1.symm.trans
      (cons.inj (cons.inj (cons.inj (cons.inj av).2).2).2).1).trans s2, _, s3, rfl, (congrArg Card.key x).trans s4⟩
/-- The end over the authority fact alone: any node whose end gives WitClean under SgQ (a cell's message is signed by max(1, t) places of every policy with its avk),
    plain, spread or recursive S, any tmax, cc on or off. Ver is what is checked of a place.
    cc words are ignored; no end gives SgQ for E or for recursive S. -/
theorem dev_words {Ver D D2 J ch N s ms} {I : List (Enr W)} {L : List (Rel R)} (la : Lawful o A) (ti : TiedBase F A d al) (ok : ∀ ρ ∈ L, ρ.Ok F A d ∧ Small ρ.c) (io : ∀ e ∈ I, e.Ok o A KL)
    (nt : ∀ x ∈ N, x.1.2.pk = x.1.1.pk o P ∧ x.2.au o d = x.1.1.au) (k : finC o d I L ++ relC F d (Safe.bodies (ch.map (·.1))) J N L ⊆ D) (hJ : P.x ch.length < J)
    (cs : ChainS o P Hs F.sch (ch.map (mb o)) s) (fr : Safe.Fresh ch) (w : WitClean F (SgQ o d 1 Ver D) ch D D2) :
    Screened o P Hs d (Kept F A J ch ms) Ver J ch N L ∧ More F A d KL al Ver J ch N I L :=
  have sc := screened la (fun ρ m => (ok ρ m).1) nt (append_subset.1 k).2 hJ cs w; ⟨sc, more la.ok ti ok io nt (append_subset.1 k).2 (append_subset.1 k).1 hJ cs fr w sc⟩
/-- the change and the outputs are distinct leaves (block.1), so the sum of Did counts each once -/
theorem outs_apart {Cr b} {ρ : Rel R} (h : ρ.Did o P d Cr b) (n : (b.cmF :: b.pairs.flatMap fun g => [g.1, g.2]).Nodup) : (b.cmF :: (ρ.F.q.acts false).map (·.cm o)).Nodup := by
  obtain ⟨-, _, pay, rest, -, -, p, ⟨l, s, u⟩, -⟩ := h
  have k : ∀ l : List (W × W), l.map (·.1) <+ l.flatMap fun g => [g.1, g.2] := fun l => by
    induction l with | nil => exact .slnil | cons _ _ i => exact (i.cons _).cons₂ _
  exact (((by simpa only [map_map, Function.comp_def] using (s.map (·.1)).trans ((p.map _).map _) : l.map (·.1) ~ _).cons _).nodup_iff).1 (n.sublist (((u.map _).trans (k _)).cons₂ _))
/-- a Sent row on an OUTPUT of a body that Did is meant, own or void (rows on a spend's pair, cm = a nullifier, are not covered) -/
theorem sent_out {Cr b D ik pkOf g n} {ρ : Rel R} (c : Cx o P D) (h : ρ.Did o P d Cr b) (k : ρ.Y.s.rdC o P ik pkOf (ρ.c.view o ρ.sd) b ⊆ D) (m : g ∈ ρ.Y.s.sent o P (ρ.c.view o ρ.sd) b)
    (a : n ∈ ρ.F.q.acts false) (kn : Safe.noteC o n ⊆ D) (e : g.nt.cm o = n.cm o) :
    (g.fp, g.nt.v, g.text) ∈ ρ.M.pay ∨ (∃ g', g'.nt = g.nt ∧ Cr ρ.M.src (ρ.c.view o ρ.sd) g') ∨ g.nt.v = 0 := by
  obtain ⟨-, _, pay, rest, -, -, p, -, r, -, y, -⟩ := h
  obtain ⟨t, mt, rfl, -⟩ := PS.rds_opens c.ok.on (ik := ik) (pkOf := pkOf) (.inr m)
  obtain rfl := c.note (fun _ q => k (mem_flatMap.2 ⟨t, mt, (mem_cons.1 q).elim (· ▸ .head _) fun q => mem_singleton.1 q ▸ .tail _ (.head _)⟩)) kn e
  refine (mem_append.1 (p.symm.subset a)).imp (fun u => ?_) fun u => (r _ u).imp_right (·.1)
  obtain ⟨x, mx, ex⟩ := mem_map.1 u; obtain ⟨g', m', e', -, -, w, -⟩ := y x mx
  exact PS.once c.ok.on c.nc c.num k k (.inr m') (.inr m) (by rw [e', ex]) ▸ w
/-- a chain laid twice is refused unless it has no bodies -/
theorem More.once {Ver J ch N I} {L : List (Rel R)} (h : More F A d KL al Ver J (ch ++ ch) N I L) : Safe.bodies (ch.map (·.1)) = [] := by
  have := h.words.replay
  simp only [Safe.bodies, map_append, reverse_append, flatMap_append, nodup_append] at this
  exact eq_nil_iff_forall_not_mem.2 fun _ m => this.2.2 _ (mem_map_of_mem m) _ (mem_map_of_mem m) rfl
theorem getYs_len {X : PS W} {l ys} (h : X.getYs o l = some ys) : ∀ y ∈ ys, y.text.length = X.t := fun y m => by
  obtain ⟨n, v⟩ := PS.mapM_zip.1 (Option.ite_none_right_eq_some.1 h).2
  obtain ⟨i, hi, rfl⟩ := getElem_of_mem m
  have g := v (_, _) (mem_of_getElem? (getElem?_zip_eq_some.2 ⟨getElem?_eq_getElem (n ▸ hi), getElem?_eq_getElem hi⟩))
  unfold PS.getY at g; split at g
  · next l _ =>
    obtain ⟨a, u, e⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 g).1
    rw [← show _ = ys[i] from e]; refine length_take_of_le (Nat.le_of_not_lt fun z => ?_)
    rw [drop_eq_nil_of_le (Nat.le_of_lt z)] at u; cases u
  · cases g
end
open LedgerRules.ChainCircuits.SingleDevice TransparentLane
variable {nt : Prim} {c : Cf W4 Bytes} {KL occ} {seed al : Nat}
/-- a release of the device is a Rel, all fields named; the lane digest is the request's (what she means on the lane: joined) -/
theorem rel_of {o : Ops W4} {P Hs} {F : Fam o P Hs} {A T' : Table W4} {d t M L g br k en ys q l ps sg who} (h : SingleDevice.release nt o T' KL c occ seed (.pay M L g) br (.press k en ys q l) = some (.sigs ps sg))
    (ti : TiedBase F A d al) (s : T'.rows ⊆ A.rows) (bt : (F.at' t).branch = q.hd.branch) (hm : ∀ m ∈ who, m.Z ∈ all A.tab ∧ m.Z.s.has m.j = true) : ∃ ρ : Rel (TransparentLane.reads c), ρ.Ok F A d ∧
    (ρ.t, ρ.sd, ρ.en, ρ.c, ρ.ys, ρ.F.q, ρ.r.1.2.1, ρ.M, ρ.who, ρ.cards) = (t, acctSeed nt seed, en, k, ys, q, ps, { M with lane := q.hd.lane }, who, []) ∧
    (ρ.T = T' ∧ ρ.occ = occ ∧ ρ.gs = [] ∧ ρ.F = ⟨q, [], none, false⟩ ∧ ρ.own = SingleDevice.own l ∧ ρ.ln = (if k.single && SingleDevice.own l then some k.label.toNat else none) ∧
      ρ.x = l.map (fun l => (l.y, false, l.x)) ∧ SingleDevice.pool nt o T' c occ seed k en ys q l = some ρ.r ∧ (L = none ↔ l = none)) ∧
    BranchPress.pick o (row T'.tab) q.hd = some (ρ.Y, true) ∧ ∀ w ∈ g, w ∈ ρ.names o := by
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, r, ⟨⟩, ⟨⟩, _, p, cs, rfl, nm, la⟩ | ⟨_, _, _, _, _, ⟨⟩, _⟩⟩ := release_sigs h
  obtain ⟨_, _, _, _, u, w, _⟩ := Table.press_inv p
  obtain ⟨_, _, _, _, _, ⟨Y, pi⟩, _⟩ := pressK_whole Table.dev_on u w
  exact ⟨⟨t, T', _, en, k, occ, _, _, ys, [], _, _, _, _, r, _, who, Y, []⟩,
    ⟨p, cs, fun B m e => have z := ti B (s m); ⟨z.2.2 t (bt.trans e.symm), z.2.1⟩, pi, s, hm⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, p,
      la.elim (fun z => iff_of_true z.1 z.2.1) fun ⟨_, a, _, b, _⟩ => iff_of_false (by rw [a]; nofun) (by rw [b]; nofun)⟩, pi, nm⟩
/-- the user's test reads the drawn bytes only: payees come off the wire -/
theorem seen {o : Ops W4} {P : Par} (on : ∀ k, P.off k = false) {T' : Table W4} {X : PS W4} {br k en w ys q l s y} {t : Screen} (h : SingleDevice.device nt o T' KL c occ seed br (.press k en ys q l) = some (s, y))
    (g : X.getYs o w = some ys) (a : s.fit) (b : t.fit) (f : ∀ p ∈ t.pages, ScreenPages.Fit X.t p) (e : s.draw P = t.draw P) : ∀ act, yes s act = yes t act := by
  simp only [SingleDevice.device, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, _, _, _, r, p, _, _, rfl, _⟩ := h
  exact (draw_yes on a b (fun z m => (mem_append.1 m).elim (press_fit p (by simpa using getYs_len g) z) (f z)) e).2.2
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {d : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
/-- End, from chain bytes, on the lane. LaneSafe is the premise of join_end (its hd is Did's) and lane_end. Left: Knows, Ver, the lane's signature tests, Bad, forged tags. -/
theorem device_end {Ver X} (tr : Safe.AllTrue (famQ net chid pk Kp d k) Ver X) {B} (hB : Tg B) {ln} (g : LaneTies c (shaH ln)) (Sh) {Bx} (sx : Sm Bx) {Lm Check xs s}
    (h : AcceptedN (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp d k).sch Lm (laneBuilt (opsQuadK net chid pk Kp) c) Check xs ch s) {A N ms I} {L : List (Rel (TransparentLane.reads c))} :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp d k; let J := P.x ch.length + 2; let ls := xs.map (·.2.1); let BL := laneB o c Sh Bx (lblks o P ls ch)
    let C := clear1 F ch ++ (stmtC (o := o) F.at' Lm ch ++ (B ++ finC o d I L ++ relC F d (Safe.bodies (ch.map (·.1))) J N L))
    Lawful o A → Tied F A d al → (∀ ρ ∈ L, ρ.Ok F A d ∧ Small ρ.c) → (∀ e ∈ I, e.Ok o A KL) → (∀ x ∈ N, x.1.2.pk = x.1.1.pk o P ∧ x.2.au o d = x.1.1.au) →
    (NC o.H (zero o) (C ++ X.flatMap (cl1 d F)) → Safe.Knows o F.at' Lm Check (xs.map (·.2.2)) ch (Ans o X Lm)) →
    OrBreak shaW (shaIn ln) (shaH ln) (zero o) (BL.map toW) ([] : List Unit) (fun _ => [])
      (OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 d F)
        (Screened o P ((v 0).h P) d (Kept F A J ch ms) Ver J ch N L ∧ More F A d KL al Ver J ch N I L ∧ LaneSafe o P c (c.lim BL) Sh ls ch s.2))) := fun la ti ok io nt kn =>
  (lane_break g k.base.1.on Sh sx h.split.2).imp fun l =>
  (bytesQuad k tr (Tg_app.2 ⟨Tg_app.2 ⟨hB, Tg_app.2 ⟨Tg_flat fun _ => by unfold cardC; tg, Tg_flat fun _ => by unfold SingleDevice.inC Safe.noteC cmC; tg⟩⟩, Tg_app.2 ⟨Hon.tg (scQuad k) _ _, Tg_flat fun _ =>
    Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => by unfold PS.fpC; tg, Tg_flat fun _ => by unfold PS.fpC; tg⟩, Tg_app.2 ⟨Tg_flat fun _ => by tg, Tg_flat fun _ => by unfold cardC; tg⟩⟩⟩⟩) h.split.1 fun nc =>
    ⟨l.1, (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp fun w =>
    have sc := screened (J := P.x ch.length + 2) la (fun ρ m => (ok ρ m).1) nt (fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))) (by omega) h.split.1.toNode.split.1 w
    ⟨sc, more la.ok ti.weak ok io nt (fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))) (fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_append_right _ u))))) (by omega)
      h.split.1.toNode.split.1 l.1 w sc, l.2⟩)
/-- one row under constant dials is Tied, and its single accounts enrol -/
theorem tied_one {x : Dial} (k : DialOk x.par fun _ => x) {B : Branch W4} {m cap} (e : B.par = x.par ∧ B.r = x.r) (g : B.cc = false ∧ B.alg = al ∧ B.d = d ∧ B.tmax ≤ B.r) :
    Tied (famQ net chid pk Kp d k) ⟨[B], m, cap⟩ d al := fun _ u => by
  cases mem_singleton.1 u; exact ⟨g.1, g.2.1, g.2.2.1, g.2.2.2, fun _ _ => ⟨e.1, by rw [e.2]; rfl⟩⟩
theorem enr_one {o : Ops W4} {B : Branch W4} {m cap} (ok : Table.ok ⟨[B], m, cap⟩ = true) (c0 : 0 < cap) (sd) : ∃ e : Enr W4, e.Ok o ⟨[B], m, cap⟩ KL ∧ e.sd = sd :=
  ⟨⟨_, sd, _, B.par.branch, fun _ => .z, fun _ _ => false, .inl 0, _⟩, ⟨prefix_refl _,
    by simp only [Table.enrol, Table.at?, find?_cons, beq_self_eq_true, Option.filter, ok, ite_true, Option.bind_some, enrolK, DefaultFormat.enrol, Table.tab, c0, decide_true, Bool.or_true, enrol1, show 0 < 256 by decide]; rfl,
    ⟨show 1 < 2 ^ 256 by decide, show 0 < 2 ^ 256 by decide⟩⟩, rfl⟩
/-- the lane beside a released, mined press -/
def joined {o : Ops W4} {Hs Cr Ver J N B Sh ls st T' M L g br ps sg l b} {Lg : List (Rel (TransparentLane.reads c))} {ρ} (sc : Screened o P Hs d Cr Ver J ch N Lg) (h : LaneSafe o P c (c.lim B) Sh ls ch st) (m : ρ ∈ Lg)
    (up) (r : SingleDevice.release nt o T' KL c occ seed (.pay M L g) br (.press ρ.c ρ.en ρ.ys ρ.F.q l) = some (.sigs ps sg)) (sh) (mb : b ∈ Safe.bodies (ch.map (·.1))) (e : ρ.F.q.hd.m o P = b.m o P) :=
  SingleDevice.join_end h up r sh mb ((sc b mb).1 ρ m e).1.1.1.2.1
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.tied_one
#print axioms LedgerRules.ChainCircuits.DevicePress.enr_one
#print axioms LedgerRules.ChainCircuits.DevicePress.joined
#print axioms LedgerRules.ChainCircuits.DevicePress.outs_apart
#print axioms LedgerRules.ChainCircuits.DevicePress.sent_out
#print axioms LedgerRules.ChainCircuits.DevicePress.More.once
#print axioms LedgerRules.ChainCircuits.DevicePress.device_end
#print axioms LedgerRules.ChainCircuits.DevicePress.rel_of
#print axioms LedgerRules.ChainCircuits.DevicePress.seen
#print axioms LedgerRules.ChainCircuits.DevicePress.dev_words
#print axioms LedgerRules.ChainCircuits.DevicePress.getYs_len
