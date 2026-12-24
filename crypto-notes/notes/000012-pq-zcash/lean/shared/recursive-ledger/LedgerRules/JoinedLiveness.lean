import LedgerRules.SeedRecoveryJoin
import LedgerRules.DeviceEndTheorem
import LedgerRules.RelayLaws
import LedgerRules.NoExpirySender
/-! Clauses on survival, credit, the device, relay and the channel sender, each joined into one statement that starts from a chain, a seed or the empty state. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open List Safe Safe.Fam
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Safe.Call W)} {Z : List (WB W)}
  {ch : List (Blk W × List (Mt W))} {s : St W (Hs.S W)}
/-- On a witnessed chain, a wallet credits exactly the found notes that no mined bundle spends. -/
theorem credit_chain (c : Cx o P D) (h : ChainS o P Hs F.sch (ch.map (mb o)) s) {M} (H : F.Ok Sg D (leavesM (ch.map (mb o))) (viewsM o P (ch.map (mb o))) Z M)
    {A : Tab W} {ms au vr} (fl : ∀ m ∈ ms, ∃ b ∈ ch, m.2 ∈ b.2)
    (k : ∀ g ∈ DefaultFormat.found o (F.at' ch.length) A (ch.map (·.1)) ms au vr, heldC (F.N ch.length).sc (pakV o au vr g.j) g.nt (P.x ch.length) ⊆ D) {n} :
    n ∈ DefaultFormat.credit o (F.at' ch.length) (upH Hs (F.h ch.length)) A (ch.map (·.1)) ms (now F ch) au vr ↔
      (∃ g ∈ DefaultFormat.found o (F.at' ch.length) A (ch.map (·.1)) ms au vr, g.nt = n) ∧ ∀ z ∈ Z, n ∉ (F.mv z).ins := by
  obtain ⟨a1, a2, a3⟩ := h.arch
  have A' : ArchOk o (F.at' ch.length) (upH Hs (F.h ch.length)) (now F ch) := archS_ok F.sch_ok _ (F.at' ch.length) (upH Hs (F.h ch.length))
  have ln : (now F ch).views.length = ch.length := by rw [a2]; simp [viewsM]
  have G := guard_fam c H
  rw [← a2, ← a3] at G; rw [ln] at G
  have lv {b} (m : b ∈ ch) : b.1.leaves ++ b.2.map (mintCm o) ∈ (now F ch).leaves := by
    rw [a3]; exact mem_map.2 ⟨_, mem_reverse.2 (mem_map_of_mem m), rfl⟩
  refine (DefaultFormat.credit_iff (F.ok _) A' G ⟨forall_mem_map.2 fun b m => ⟨_, lv m, subset_append_left ..⟩, fun m u => ?_⟩ (ln.symm ▸ k)).trans
    (and_congr_right fun _ => ⟨fun g z m q => g ⟨z, m, q⟩, fun g ⟨z, m, q⟩ => g z m q⟩)
  exact let ⟨b, m, q⟩ := fl m u; ⟨_, lv m, mem_append_right _ (mem_map_of_mem q)⟩
end
section
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {new old : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "FF" => famQ net chid pk Kp ad k
local notation "H0" => Dial.h (v 0) P
local notation "CH" => new ++ old
local notation "QQ" => Fam.at' FF (length CH)
local notation "GG" => upH H0 (Fam.h FF (length CH))
/-- A version with witnesses on the chain old, at anchor n of its epoch, passes on every witnessed extension shorter than n + E - lag that leaves its inputs and id unused. -/
theorem survival {Sg D D2 nc2 Z M} {s : St W4 (Win W4 × Ch W4)} (c : Cx oK P D) (h : ChainS oK P H0 (FF).sch ((CH).map (mb oK)) s)
    (H : ((FF).split D2 nc2).Ok Sg D (leavesM ((CH).map (mb oK))) (viewsM oK P ((CH).map (mb oK))) Z M) (hm : (QQ).C ≤ (v (CH).length).m)
    {z : WB W4} {n w t} (b : BOk ((FF).Au (CH).length) (((FF).split D2 nc2).N (CH).length) (fun _ => True) D z)
    (an : Anch oK QQ GG (leavesM (old.map (mb oK))) (viewsM oK P (old.map (mb oK))) z) (nv : Real oK QQ z)
    (ok : BodyOk oK QQ GG (now FF old).ancs t (z.b, n, w)) (ix : z.b.x.toNat = P.x n) (life : (CH).length + P.lag < n + P.E)
    (till : z.b.till = 0 ∨ (CH).length ≤ z.b.till.toNat) (room : (CH).length + 1 < 2 ^ P.dH)
    (free : ∀ m ∈ (z.mv oK QQ).ins, ∀ y ∈ Z, m ∉ ((FF).mv y).ins) (coin : z.b.coin = 0 ∨ ∀ y ∈ Z, y.b.coin ≠ z.b.coin) :
    ∃ s', apply oK QQ GG s [[(z.b, n, w)]] = .ok s' := by
  obtain ⟨a1, a2, a3⟩ := h.arch
  obtain ⟨_, h0, pre⟩ := (map_append ▸ h : ChainS oK P H0 (FF).sch (new.map (mb oK) ++ old.map (mb oK)) s).suffix
  obtain ⟨-, b2, b3⟩ := h0.arch
  have A : ArchOk oK QQ GG (now FF (CH)) := archS_ok (FF).sch_ok _ QQ GG
  have ln : (now FF (CH)).views.length = (CH).length := by rw [a2, viewsM, length_map, length_reverse, length_map]
  have G := guard_fam (F := (FF).split D2 nc2) c H
  rw [← a2, ← a3] at G; rw [ln] at G
  rw [← a1]
  exact ArchOk.life (P := QQ) (Hs := GG) (a := archS oK P H0 (FF).sch (old.map (mb oK))) (a' := now FF (CH)) ((FF).ok _) (lawQuad k _ hm) A G
    (by rw [a3, b3]; simp [leavesM]) (by rw [a2, b2]; simp [viewsM]) (by show _ <+: (archS oK P H0 (FF).sch ((CH).map (mb oK))).ancs; rw [map_append]; exact pre) (by rw [b2, b3]; simp [viewsM, leavesM]) b (by rw [b2, b3]; exact an) nv ok ix
    (.inl (by rw [ln]; exact life)) (ln.symm ▸ till) (ln.symm ▸ room) (fun m u ⟨y, a, q⟩ => free m u y a q) (coin.imp_right fun g ⟨y, a, q⟩ => g y a q)
end
namespace DevicePress
open DefaultFormat TransparentLane SingleDevice
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {R : ChainCircuits.Reads W} {d : Nat} {Cr b} {ρ : Rel R}
/-- Every payment meant is a row of Sent on a pair of the mined body. -/
theorem sent_all (h : ρ.Did o P d Cr b) : ∀ y ∈ ρ.M.pay, ∃ g ∈ ρ.Y.s.sent o P (ρ.c.view o ρ.sd) b,
    g.fp = y.1 ∧ g.nt.v = y.2.1 ∧ o.H DomainTagNumber.stx g.text = o.H DomainTagNumber.stx y.2.2 ∧ (g.nt.cm o, g.nt.psi) ∈ b.pairs := fun y m => by
  obtain ⟨-, _, pay, rest, -, -, -, s, -, p, q, -⟩ := h
  obtain ⟨x, mx, e⟩ := mem_map.1 (p.symm.subset (mem_map_of_mem m))
  obtain ⟨g, mg, e1, e2, e3, -⟩ := q x mx
  simp only [hx, Prod.mk.injEq] at e
  exact ⟨g, mg, e2.trans e.1, e1 ▸ e.2.1, e3.trans e.2.2, e1 ▸ s.subset (mem_map_of_mem (mem_append_left _ (mem_map_of_mem mx)))⟩
variable {Hs : Hist} {F : Fam o P Hs} {A : Table W} {KL al Ver J ch N ms} {I : List (Enr W)} {L : List (Rel R)}
/-- What dev_words says of a mined approval, written out: mined once; the fee within the cap; each payment meant is an output that the payer's Sent lists, and that each named payee
    with that fingerprint finds unless its decapsulation fails on the coin of that output's place in the body; every other output is found by the paying account or is void, the change is found, and the values add up. -/
theorem dev_paid (h : Screened o P Hs d (Kept F A J ch ms) Ver J ch N L ∧ More F A d KL al Ver J ch N I L) (mb : b ∈ Safe.bodies (ch.map (·.1))) (m : ρ ∈ L) (e : ρ.F.q.hd.m o P = b.m o P) :
    let found := DefaultFormat.found o P A.tab (ch.map (·.1)) ms; let vr := ρ.c.view o ρ.sd
    ((Safe.bodies (ch.map (·.1))).map (·.m o P)).count (b.m o P) = 1 ∧ (b.fee.toNat : Int) ≤ ρ.M.cap ∧ ∃ (pay : List (Got W)) (rest : List (Note W)),
      pay.map (·.nt) ++ rest ~ ρ.F.q.acts false ∧ (ρ.F.q.acts false).map (fun n => (n.cm o, n.psi)) <+~ b.pairs ∧
      pay.map (fun g => hx o (g.fp, g.nt.v, g.text)) ~ ρ.M.pay.map (hx o) ∧
      (∀ g ∈ pay, (g.fp, g.nt.v, g.text) ∈ ρ.M.pay ∧ g ∈ ρ.Y.s.sent o P vr b ∧ ∀ u ∈ ρ.who, (u.pg o P).1 = g.fp → g ∈ found u.au u.vr ∨
        ∃ p : Nat, b.pairs[p]? = some (g.nt.cm o, g.nt.psi) ∧ ρ.Y.Bad o (ρ.Y.s.key o u.vr 0 0) u.j (ρ.Y.s.key o vr 1 0) g.fp (g.nt.cm o) p b.toHd) ∧
      (∀ n ∈ rest, (∃ g ∈ found ρ.M.src vr, g.nt = n) ∨ n.v = 0 ∧ n.pk = zero o) ∧ ∃ c ∈ found ρ.M.src vr, b.cmF = c.nt.cm o ∧
      sumV (ρ.F.q.acts true) = (ρ.M.pay.map fun y => (y.2.1.toNat : Int)).sum + sumV rest + c.nt.v.toNat + b.fee.toNat + ρ.M.out := by
  obtain ⟨⟨-, -, -, -, -, f, -⟩, cg, pay, rest, c1, c2, p, s, r, t, q, c3⟩ := ((h.1 b mb).1 ρ m e).1.1
  have k : ∀ l : List (Note W × W × W), (∀ y ∈ l, y ∈ pay) → ∃ gs : List (Got W), gs.map (·.nt) = l.map (·.1) ∧ gs.map (fun g => hx o (g.fp, g.nt.v, g.text)) = l.map (fun y => (y.2.1, y.1.v, y.2.2)) ∧
      ∀ g ∈ gs, (g.fp, g.nt.v, g.text) ∈ ρ.M.pay ∧ g ∈ ρ.Y.s.sent o P (ρ.c.view o ρ.sd) b ∧ ∀ u ∈ ρ.who, (u.pg o P).1 = g.fp → g ∈ DefaultFormat.found o P A.tab (ch.map (·.1)) ms u.au u.vr ∨
        ∃ p : Nat, b.pairs[p]? = some (g.nt.cm o, g.nt.psi) ∧ ρ.Y.Bad o (ρ.Y.s.key o u.vr 0 0) u.j (ρ.Y.s.key o (ρ.c.view o ρ.sd) 1 0) g.fp (g.nt.cm o) p b.toHd := fun l => by
    induction l with
    | nil => exact fun _ => ⟨[], rfl, rfl, nofun⟩
    | cons y l i =>
      intro u
      obtain ⟨gs, a1, a2, a3⟩ := i fun z w => u z (.tail _ w)
      obtain ⟨g, mg, e1, e2, e3, e4, w⟩ := q y (u y (.head _))
      refine ⟨g :: gs, by rw [map_cons, map_cons, a1, e1], by rw [map_cons, map_cons, a2, hx, e1, e2, e3], forall_mem_cons.2 ⟨⟨e4, mg, fun v mv z => ?_⟩, a3⟩⟩
      exact (w v mv z).2.imp (·.1) fun ⟨p, a, x⟩ => ⟨p, e1 ▸ a, e1 ▸ e2 ▸ x⟩
  obtain ⟨gs, a1, a2, a3⟩ := k pay fun _ => id
  exact ⟨count_eq_one_of_mem h.2.words.replay (mem_map_of_mem mb), f, gs, rest, a1 ▸ p, ((p.map _).subperm_right).1 s, a2 ▸ t, a3, fun n u => (r n u).imp_left fun ⟨g, a, k⟩ => ⟨g, k.1, a⟩, cg, c2.1, c1, c3⟩
/-- If decapsulation under the named payees' keys fails on none of the coins of the body's places, each named payee finds the payment meant for its fingerprint. -/
theorem dev_found (h : Screened o P Hs d (Kept F A J ch ms) Ver J ch N L ∧ More F A d KL al Ver J ch N I L) (mb : b ∈ Safe.bodies (ch.map (·.1))) (m : ρ ∈ L) (e : ρ.F.q.hd.m o P = b.m o P)
    (nb : ∀ u ∈ ρ.who, ∀ (p : Nat), ∀ x ∈ b.pairs[p]?, ¬ ρ.Y.Bad o (ρ.Y.s.key o u.vr 0 0) u.j (ρ.Y.s.key o (ρ.c.view o ρ.sd) 1 0) (u.pg o P).1 x.1 p b.toHd) :
    ∀ y ∈ ρ.M.pay, ∀ u ∈ ρ.who, (u.pg o P).1 = y.1 → ∃ g ∈ DefaultFormat.found o P A.tab (ch.map (·.1)) ms u.au u.vr,
      hx o (g.fp, g.nt.v, g.text) = hx o y ∧ g ∈ ρ.Y.s.sent o P (ρ.c.view o ρ.sd) b := fun y my u mu f => by
  obtain ⟨-, -, pay, -, -, -, t, q, -⟩ := dev_paid h mb m e
  obtain ⟨g, mg, z⟩ := mem_map.1 (t.symm.subset (mem_map_of_mem my))
  have ef : (u.pg o P).1 = g.fp := f.trans (congrArg Prod.fst z).symm
  exact ⟨g, ((q g mg).2.2 u mu ef).resolve_right fun ⟨p, a, x⟩ => nb u mu p _ a (ef ▸ x), z, (q g mg).2.1⟩
/-- The other clauses, written out: the deadline; a named note is spent once, on the signatures of max(1, t) seats, each from an approval of this body for this account or from no listed
    approval; approvals that share a name are mined as one body. Ver is what the chain checked of a signature. -/
theorem dev_spent (h : Screened o P Hs d (Kept F A J ch ms) Ver J ch N L ∧ More F A d KL al Ver J ch N I L) : let bodies := Safe.bodies (ch.map (·.1))
    (∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ ρ ∈ L, ρ.F.q.hd.m o P = y.1.m o P → (r.length : Int) ≤ ρ.M.till ∨ r.length ≤ Hs.exp ρ.M.last.toNat ∧ 0 ≤ ρ.M.last) ∧
    (∀ x ∈ N, ((pairsOf ch).filter (x.1.hit o P Hs J)).length ≤ 1 ∧ (x.1.2.cm o ∈ leafs o ch → ∀ b ∈ bodies, ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true →
      ∃ (lo hi : U) (seats : List Nat), seats.Nodup ∧ seats ≠ [] ∧ x.2.t.toNat ≤ seats.length ∧ ∀ i ∈ seats, ∃ k, x.2.ks[i]? = some k ∧ let s := msgOf (val o) P (b.m o P) lo hi
        Ver (k.1, s) ∧ ∀ ρ ∈ L, (k.1, s) ∈ ρ.r.1.2.1 → ρ.F.q.hd = b.toHd ∧ (ρ.F.q.tau = none → ρ.M.src = x.1.1.au ∧ x.1.2 ∈ ρ.F.q.acts true))) ∧
    ∀ ρ ∈ L, ∀ ρ' ∈ L, ∀ n ∈ ρ.names o, n ∈ ρ'.names o → (∀ y ∈ ρ.F.q.acts true, y ∈ ρ'.F.q.acts true → ∃ x ∈ N, x.1.2 = y) →
      ∀ b ∈ bodies, ∀ b' ∈ bodies, ρ.F.q.hd.m o P = b.m o P → ρ'.F.q.hd.m o P = b'.m o P → b = b' :=
  ⟨fun l r e y m ρ u t => ((h.2.block l r e y m).2 ρ u t).2, fun x m => ⟨h.2.words.respend _ (mem_map_of_mem m), fun l b u g v w =>
    let ⟨z, s, a, c, e, f⟩ := (h.1 b u).2 x m l g v w
    ⟨z.1, z.2, s, a, c, e, fun i j => (f i j).imp fun _ k => ⟨k.1, k.2.1, fun ρ p q => ⟨(k.2.2 ρ p q).1, (k.2.2 ρ p q).2 ρ p (k.2.2 ρ p q).1⟩⟩⟩⟩,
    fun ρ m ρ' m' n a c u b v b' v' t t' => h.2.again ρ m ρ' m' n a c b v b' v' t t' u⟩
end
variable {nt : Prim} {c : Cf W4 Bytes} {KL : Nat → W4 → W4 × W4} {occ} {seed : Nat} {o : Ops W4} {T : Table W4} {B : Branch W4} {P : Par} {Y : Vs W4} {Q : Quo W4}
/-- What a careful user means by the shielded payment r, planned as q at index x. -/
structure Meant (o : Ops W4) (P : Par) (Y : Vs W4) (au : W4) (x : Nat) (r : PS.Ask W4) (q : SReq W4) (M : Means W4) : Prop where
  who : M.src = au ∧ M.keys = [] ∧ M.into = none ∧ M.parts = [] ∧ M.seat = 0 ∧ 0 ≤ M.rest
  pay : M.pay ~ r.to.map fun y => (Y.s.fp o y.1, y.2)
  fee : (r.cap.toNat : Int) ≤ M.cap ∧ (q.hd.As.length : Int) ≤ M.cells
  pool : M.out = 0 ∧ 0 ≤ M.tip ∧ M.lane = zero o
  life : r.ext.till ≠ 0 ∧ r.ext.till ≤ M.till ∧ M.last < 0 ∨ M.till = 0 ∧ (bX1 P x r.ext.till).toNat ≤ M.last
  total : M.total = some (sumV (q.acts true)) ∨ M.total = none ∧ M.pay ≠ []
/-- The device sends its signature on an honest plan of a shielded payment, t <= r. -/
theorem build_give {Au low live vr x r os p ys i w cd en M g} (hP : P.Ok) (num : NumInj o) (tb : T.at? P.branch = some B) (eP : B.par = P) (cc : (B.cc || B.au == .e) = false)
    (my : (Y, true) ∈ B.memo) (u : ∀ Z ∈ B.memo, Z.1.s.par o = Y.s.par o → Z = (Y, true)) (law : PS.Law o Y.s) (ow : P.own = false)
    (h : Holds nt KL seed o T B Q vr i w cd en) (t : Q.t.toNat ≤ B.r) (n : Q.ks.length < 2 ^ 64)
    (b : DefaultFormat.build o P Au Y low live (Q.au o B.d) vr x r os = some (p, ys)) (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o (Q.au o B.d) vr y.1.2).pk o P) (ne : r.ins ≠ [])
    (nz : ∀ y ∈ r.to, y.1.pk ≠ zero o ∨ y.2.1 ≠ 0) (sh : r.lane = zero o ∧ r.ext.coin = 0 ∧ r.pub = 0) (tl : r.ext.till ≠ 0 ∨ P.win ≠ 0) (fw : os.countP (· != 0) ≤ 2)
    (nc : NC o.H (zero o) (meanC o P Y ys (Q.au o B.d) vr r.chg p.q)) (m : Meant o P Y (Q.au o B.d) x r p.q M)
    (nm : (∃ u ∈ names o 0 (p.q.acts true), g = some u) ∨ g = none ∧ Q.ks.length ≤ 1) :
    give nt o T KL c occ seed w (.pay M none g) P.branch (.press cd en ys p.q none) = some (.sigs [((Q.ks.getD i (zero o, zero o)).1, p.q.msg o P)] []) := by
  obtain ⟨mad, e, h1, h2, h3, lm, ky, wh⟩ := h
  obtain ⟨⟨m1, m2, m3, m4⟩, m5, ⟨m6, m7⟩, ⟨m8, m9, m10⟩, m11, m12⟩ := m
  obtain ⟨-, r0, -, cp, -⟩ := at_ok tb
  obtain ⟨r', ak, b'⟩ := Option.bind_eq_some_iff.1 b
  obtain ⟨_, _, _, er⟩ := ask_spec hP.on ak
  obtain ⟨c0, j0, q, all, _, a, Bt, _⟩ := Vs.build_built (rg := False) hP b' (by rw [er]; exact hi) nofun
  obtain ⟨-, e2, -, e4, -⟩ := Vs.req_inv a
  have la : p.q.hd.lane = zero o := (Vs.build_lane b').trans (by rw [er]; exact sh.1)
  have co : p.q.hd.coin = 0 := Bt.hd.2.2.1.trans ((congrArg Ext.coin e4).trans (by rw [er]; exact sh.2.1))
  have k := build_release (w := []) (M := M) (c := cd) (sd := acctSeed nt seed) (R := TransparentLane.reads c) (occ := occ) (one := TransparentLane.one c) (sole := fun _ => true) (ln := none) (own := false)
    (y := none) (s := 0) nc hP ow num law tb eP my u (by rw [h1, h2]; exact b) (by rw [h1, h2]; exact hi) nz (by rw [(Bool.or_eq_false_iff.1 cc).1]; simp) ⟨eP ▸ lm, rfl⟩
    (by rw [h3.1]; omega) ⟨by omega, cp⟩ tl fw
  simp only [append_nil] at k
  obtain ⟨y, pr, yes, sg⟩ := k (by rw [h1, h2]; exact Subset.refl _) (by rw [cc]; nofun) ⟨no_section _ la co (Bt.hd.1.trans (e2.trans (by rw [er]; exact sh.2.2))), by decide, m9⟩ nofun nofun
    (m1.trans h1.symm) m5 m2 (.inr (.inl ⟨ne, sh.2.1⟩)) m4 m7 m6 (m8.trans sh.2.2.symm) (m10.trans sh.1.symm) (m11.imp (fun z => ⟨z.1, z.2.1⟩) (·.2))
  have br : p.q.hd.branch = P.branch := Bt.ok.branch
  have := give_of (q := p.q) (w := w) (g := g) (br ▸ tb) mad (e ▸ pr) yes ⟨m1.trans h1.symm, by rw [m3]; nofun, m10.trans la.symm⟩ (m11.symm.imp (·.1) (·.2.2)) m12
    (by rw [co, h3.2]; exact nm) (m1 ▸ wh)
  rw [br, sg, if_neg ne, ky] at this; exact this
end DevicePress
namespace PaymentProtocol
/-- From the empty state, along any run: no act and no nonzero number is mined twice. -/
theorem run_once {g fin c t} (e : flatten c = []) (h : Rx g fin ⟨c, 0, [], [], []⟩ t) :
    t.c.flatten.Pairwise fun p q => p.act ≠ q.act ∧ (p.num = q.num → p.num = 0) := ((Ix.init e).run h).once
/-- and what the wallet calls dead or paid at any moment stays so -/
theorem run_shown {g fin c s t} (e : flatten c = []) (h : Rx g fin ⟨c, 0, [], [], []⟩ s) (k : Rx g fin s t) :
    (∀ p, s.dead fin p = true → p ∉ t.c.flatten) ∧ ∀ a ∈ s.paid, ∃ q ∈ t.c.flatten, q.act = a := ((Ix.init e).run h).shown k
end PaymentProtocol
end LedgerRules.ChainCircuits
namespace LedgerRules.Relay
variable {α : Type}
/-- pools that a node reaches from empty: offers, new tips, offers of what was set aside and, where the fee a unit is 0 (stamps), ageing -/
inductive Reach (P : Par) : Pool α → Prop
  | empty : Reach P {}
  | offer {p h x p' out} : Reach P p → offer P h p x = .ok (p', out) → Reach P p'
  | tip {p} (ok) : Reach P p → Reach P (tip p ok)
  | age {p} (ok f) : P.m = 0 → Reach P p → Reach P (age p ok f)
theorem Reach.inv {P} {p : Pool α} (h : Reach P p) : Inv P p := by
  induction h with
  | empty => exact inv_empty
  | offer _ o i => exact inv_offer i o
  | tip ok _ i => exact inv_tip i ok
  | age ok f z _ i => exact inv_age i z ok f
theorem Reach.again {P} {z : Pool α × List (Item α)} (h : Reach P z.1) (t x) : Reach P (again P t z x).1 := by
  unfold Relay.again; split
  · next r o => exact h.offer (out := r.2) o
  · split <;> exact h
/-- 340 MB of payments, 64 MB of stamps, 3,500 units set aside -/
theorem memory_reached {m} {p q : Pool α} (a : Reach (pay m) p) (b : Reach top q) (s e : List (Item α)) :
    (p.l.map (·.bytes)).sum ≤ 340000000 ∧ (q.l.map (·.bytes)).sum ≤ 64000000 ∧ size (shelve (pay m) s e) ≤ 3500 :=
  ⟨Nat.le_trans (memory a.inv).2 (show 170000 * 2000 ≤ _ by decide), Nat.le_trans (memory b.inv).2 (show 64000 * 1000 ≤ _ by decide), Nat.le_trans (shelf_le s e) (show 7 * 500 ≤ _ by decide)⟩
def feed (P : Par) (xs : List (Item α)) : Pool α := xs.foldl (fun p x => match offer P 0 p x with | .ok r => r.1 | _ => p) {}
theorem Reach.feed {P} (xs : List (Item α)) : Reach P (feed P xs) := by
  suffices ∀ p, Reach P p → Reach P (xs.foldl (fun p x => match Relay.offer P 0 p x with | .ok r => r.1 | _ => p) p) from this _ .empty
  induction xs with
  | nil => exact fun _ => id
  | cons x l i => refine fun p h => i _ ?_; dsimp only; split; exact h.offer (out := Prod.snd _) ‹_›; exact h
/-- two payments are held; a rival of the first that doubles its fee replaces it, and one that does not is refused -/
theorem reach_two : let x (k f : Nat) : Item Unit := { val := (), keys := [k], fee := f, u := 1, bytes := 83000, last := 40, w := 1 }
    (feed (pay 10) [x 1 10, x 2 10, x 1 19, x 1 20]).l.map (·.fee) = [20, 10] ∧ (feed (pay 10) [x 1 10, x 2 10, x 1 19]).l.map (·.fee) = [10, 10] := by decide +kernel
end LedgerRules.Relay
#print axioms LedgerRules.ChainCircuits.credit_chain
#print axioms LedgerRules.ChainCircuits.survival
#print axioms LedgerRules.ChainCircuits.DevicePress.sent_all
#print axioms LedgerRules.ChainCircuits.DevicePress.dev_paid
#print axioms LedgerRules.ChainCircuits.DevicePress.dev_found
#print axioms LedgerRules.ChainCircuits.DevicePress.dev_spent
#print axioms LedgerRules.ChainCircuits.DevicePress.build_give
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.run_once
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.run_shown
#print axioms LedgerRules.Relay.memory_reached
