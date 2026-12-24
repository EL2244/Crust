import LedgerRules.BuiltFamilyEnd
import LedgerRules.OrderBlindAcceptance
import LedgerRules.LaneDutyLemmas
import LedgerRules.LaneFresh
/-! The node on bytes. Premises name public data only. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
open Safe.Fam
/-- mints change the verdict on a block only through the room -/
theorem Spec.mints {W} [DecidableEq W] {o : Ops W} {P Hs vs as s s' b ms} (hP : P.Ok) (law : Sound o P Hs) (bl : Blind o P Hs)
    (h : Spec o P Hs vs as s) (a : apply o P Hs s b = .ok s') (r : (Blk.leaves b ++ ms).length ≤ P.room) : ∃ s'', apply o P Hs s b ms = .ok s'' :=
  let ⟨⟨u, _, one⟩, k, _, e, _⟩ := (h.apply_iff hP law).1 a
  let ⟨hs, e'⟩ := bl (v' := b.view o P ms) (h.apply_inv hP law a).2.1 (.refl _) e
  ⟨_, (h.apply_iff hP law).2 ⟨⟨u, r, one⟩, k, hs, e', rfl⟩⟩
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
local notation "QQ" => Fam.at' FF (length ch)
local notation "GG" => upH H0 (Fam.h FF (length ch))
/-- the host's own V witnesses, as units -/
def ownU (t : Nat) (r : Option (Pack W4 × List (Stp W4))) : List (Ub W4) :=
  ((r.map (·.2)).getD []).filterMap fun | .own (.v x) w => some (.inl (t, .inr (.v x, w))) | _ => none
variable (net chid pk Kp ad ch) in
/-- The plan has a version y at this fee, proved under any disk, covered by the counter, and accepted as header and bytes once the
    back end gives evidence and the lane accepts its head. -/
def Lives (L : Lim) (Lb : LaneB W4) (Check : List W4 → Bytes → Bool) (s : St W4 (Win W4 × Ch W4) × Lb.S) (nk : Nat → W4) (p : Plan W4)
    (sig : Rows W4) (fee n : Nat) : Prop := ∃ y : Ent W4, y.1.toHd = p.q.hd ∧ y.1.fee.toNat = fee ∧ toInt y.1.vbal + fee ≤ pool oK P ch ∧
  (∀ c : Advice W4, ∃ st, proveC oK QQ GG c (now FF ch) nk p sig fee n = some ([y], st) ∧ st.filterMap Stp.fact = Pack.facts oK QQ [y] ∧
    ChainCircuits.AllTrue oK QQ GG ((FF).Au ch.length) (((FF).Au ch.length).ports (val oK) p.au (p.q.msg oK QQ) sig) st) ∧
  ∀ lb ms l' ev, Lb.block s.2 s.1.n lb (Blk.heads oK P [[y]]) ms = .ok l' → (∀ m ∈ ms, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) →
    y.1.leaves.length + ms.length ≤ (QQ).room → Check (Pack.stmt oK QQ L [y]) ev = true → ev.length < 2 ^ 32 →
    L.fits (printBlk QQ [([y], ev)] ms).length [([y], ev)] = true → ∃ s' : St W4 (Win W4 × Ch W4),
      checkNode QQ oK GG L Lb Check s (header QQ oK s' [([y], ev)] ms, Lb.word lb) lb (printBlk QQ [([y], ev)] ms) = .ok ((s', l'), [[y]], ms)
theorem whole_live {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) (wi : (QQ).Wide) (hm : (QQ).C ≤ (v ch.length).m)
    (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d) {Au' ks nk x q ck p all f sig fee n}
    (b : (∀ y ∈ q.ins, y.2.v ≤ P.MAX) → Built oK QQ Au' ks nk x q ck p all f) (le : n ≤ ch.length)
    (ins : ∀ y ∈ q.ins, accept oK P H0 (now FF ch) (ks y.1) y.2 = true ∧ (∃ l ∈ (now FF ch).leaves.take n, y.2.cm oK ∈ l) ∧
      min (QQ).C q.ins.length * (P.x n - (now FF ch).born P (y.2.cm oK)) ≤ (v ch.length).R)
    (coin : q.ext.coin = 0 ∨ ∀ y ∈ Safe.bodies (ch.map (·.1)), y.coin ≠ q.ext.coin)
    (till : (q.ext.till = 0 ∨ ch.length ≤ q.ext.till) ∧ p.q.hd.till.toNat < 2 ^ 32) (age : ch.length < (P.x n + 2) * P.E)
    (win : (QQ).win = 0 ∨ P.x n ≤ x + (QQ).win.toNat) (hfee : fee ≤ q.cap) (room : ch.length + 1 < 2 ^ P.dH)
    (hs : sig.map Row.shape = ((FF).Au ch.length).shape ∧ (QQ).ok (((FF).Au ch.length).met (val oK) p.au (p.q.msg oK QQ) sig) = true) :
    let X' := X ++ ownU ch.length (prove oK QQ GG (now FF ch) nk p sig fee n)
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ versC ((FF).N ch.length).sc.core ks nk q ck p (now FF ch) sig fee n))
    let D := C ++ X'.flatMap (cl1 ad FF)
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) D → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) X' (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C X'
      (cl1 ad FF) ((∃ a ∈ D, (oK).H a.1 a.2 = oneQuad (val oK)) ∨
        Lives net chid pk Kp ad k ch (L ch.length) Lb (Check ch.length) s nk p sig fee n)) := by
  intro X' C D fr kn
  have own : ∀ {u}, u ∈ ownU ch.length (prove oK QQ GG (now FF ch) nk p sig fee n) → ∃ x w, u = .inl (ch.length, .inr (.v x, w)) ∧
      R oK QQ GG ((FF).Au ch.length) (.v x) w = some [] := fun m => by
    obtain ⟨t, mt, e⟩ := mem_filterMap.1 m
    cases r : prove oK QQ GG (now FF ch) nk p sig fee n with
    | none => rw [r] at mt; cases mt
    | some y =>
      obtain ⟨an, ws, _, _, ok, _, e2⟩ := prove_inv _ _ _ (k := y.1) (st := y.2) r
      rw [r] at mt
      obtain ⟨z, mz, rfl⟩ := mem_map.1 (e2 ▸ (show t ∈ y.2 from mt))
      obtain ⟨j, w, mw, rfl | rfl⟩ := (mem_tabOf ..).1 mz <;> cases e
      exact ⟨_, _, rfl, (vOk_iff ..).1 (Bool.and_eq_true_iff.1 ok).2 j w mw⟩
  have tr' : Safe.AllTrue FF Ver X' := fun t e m y my => (mem_append.1 m).elim (tr t e · y my) fun m => by
    obtain ⟨_, _, e, r⟩ := own m
    cases e; cases mem_singleton.1 my; exact ⟨_, r, nofun⟩
  refine (bytesQuad k tr' (Tg_app.2 ⟨hB, versC_tg (scQuad k _) ks nk q ck p (now FF ch) sig fee n⟩) h.split.1 fun nc => ⟨fr (nc.mono fun _ m => mem_append_left _
    (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2, (kn nc).imp fun t y ⟨e, m, it⟩ =>
      hasQuad k tr' nc (mem_append_left _ m) (by cases e <;> exact it)⟩).imp (·.imp fun ⟨nc2, c, Z, zb, H, _⟩ => Decidable.or_iff_not_imp_left.2 fun one => ?_)
  have cs := h.split.1.toNode.split.1
  obtain ⟨a1, a2, a3⟩ := cs.arch
  have A : ArchOk oK QQ GG (now FF ch) := archS_ok (FF).sch_ok _ QQ GG
  have ln : (now FF ch).views.length = ch.length := by rw [a2]; simp [viewsM]
  have vD : versC ((FF).N ch.length).sc.core ks nk q ck p (now FF ch) sig fee n ⊆ D := fun _ m =>
    mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ m)))
  have G := guard_fam c H
  rw [← show _ = viewsM oK P _ from a2, ← show _ = leavesM _ from a3] at G; rw [ln] at G
  obtain ⟨y, s', hd, fe, ⟨vb, _, cv⟩, ap, pr⟩ := live_pool_built k c.nc nc2 (fun a m e => one ⟨a, m, e⟩) cs H zb rfl rfl rfl hm wd
    (fun _ m => by iterate 6 refine mem_append_left _ ?_
                   exact m) b vD
    (fun a m => by
      obtain ⟨t, mt, m⟩ := mem_flatMap.1 m
      match t, m with
      | .own (.v x) (.v ls w), m => exact mem_append_right _ (mem_flatMap.2 ⟨_, mem_append_right _ (mem_filterMap.2 ⟨_, mt, rfl⟩), m⟩)) le
    (fun y m => by
      obtain ⟨pk, _, u⟩ := (A.accept_iff ((FF).ok _) G fun _ g =>
        vD (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, m, g⟩)))).1 (ins y m).1
      exact ⟨pk, (ins y m).2.1, fun z mz g => u ⟨z, mz, g⟩, (ins y m).2.2⟩)
    (coin.imp_right fun g z mz => g _ (zb ▸ mem_map_of_mem mz)) till.1 age win hfee room hs
  refine ⟨y, hd, fe, vb ▸ cv, pr, fun lb ms l' ev la rg rm ck e z => ?_⟩
  have sp : Spec oK QQ GG _ _ s.1 := a1 ▸ A.spec
  obtain ⟨s2, ap⟩ := sp.mints (ms := ms.map (mintCm oK)) ((FF).ok _) ((FF).N _).toSound
    (hQuad_blind (two := false) (cv := true) (d := 0) (m := 0) (R := 0) ((FF).ok _)) ap
    (by simpa [Blk.leaves] using rm)
  exact ⟨s2, node_live (l := [([y], ev)]) (s' := (s2, l')) ((FF).ok _) wi ((FF).N _).toSound sp ((applyN_iff ((FF).ok _)).2 ⟨rg, ap, la⟩) (by simp)
    (fun p q => by cases mem_singleton.1 q; exact ⟨nofun, e, fun z r => by cases mem_singleton.1 r; exact hd ▸ till.2⟩)
    (by simpa using ck) z (sorted_one ..)⟩
omit k in
theorem pooled_eq {o : Ops W4} {ls} (n : ls.length = ch.length) : pooled (lblks o P ls ch) = pool o P ch := by
  induction ch generalizing ls with
  | nil => cases ls <;> rfl
  | cons b r ih =>
    obtain _ | ⟨l, ls⟩ := ls
    · cases n
    · have := ih (Nat.succ.inj n)
      simp only [pooled, lblks, pool, mkM, Safe.bodies, worth, LBlk.leaves, Blk.heads, zipWith_cons_cons, map_cons, sum_cons, map_append,
        sum_append, reverse_cons, flatMap_append, flatMap_cons, flatMap_nil, append_nil, map_map, Function.comp_def] at *
      exact (show ∀ a b c d e : Int, c = d - e → a - b + c = d + a - (e + b) by omega) _ _ _ _ _ this
/-- A payment inside the pool needs of the lane only that it is open to one plain head: LaneB.Open, or laneBuilt_open at this state. -/
theorem Lives.inside {L} {Lb : LaneB W4} {Check ls} {s : St W4 (Win W4 × Ch W4) × Lb.S} {nk p sig fee n j}
    (h : Lives net chid pk Kp ad k ch L Lb Check s nk p sig fee n) (r : LaneRun oK P Lb ls ch s.2) (sn : s.1.n = ch.length)
    (z : p.q.hd.lane = zero oK ∧ p.q.hd.coin = 0 ∧ toInt p.q.hd.vbal = 0) :
    let hs : List (LHead W4) := [⟨p.q.hd.m oK P, zero oK, 0, 0, fee⟩]; let c := lblks oK P ls ch
    (Lb.Run c s.2 → LBlk.leaves ([], hs, []) ≤ pooled c → ∃ lb ms l', Lb.block s.2 c.length lb hs ms = .ok l' ∧ ms.length ≤ j ∧
      ∀ m ∈ ms, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) → ∃ (y : Ent W4) (lb ms l' : _), y.1.toHd = p.q.hd ∧ ms.length ≤ j ∧
      ∀ ev, y.1.leaves.length + j ≤ (QQ).room → Check (Pack.stmt oK QQ L [y]) ev = true → ev.length < 2 ^ 32 →
        L.fits (printBlk QQ [([y], ev)] ms).length [([y], ev)] = true → ∃ s' : St W4 (Win W4 × Ch W4),
        checkNode QQ oK GG L Lb Check s (header QQ oK s' [([y], ev)] ms, Lb.word lb) lb (printBlk QQ [([y], ev)] ms) = .ok ((s', l'), [[y]], ms) := by
  intro hs c op
  obtain ⟨y, hd, fe, cv, _, go⟩ := h
  have e : Blk.heads oK P [[y]] = hs := by simp [Blk.heads, hs, hd, fe, z]
  obtain ⟨lb, ms, l', a, b, g⟩ := op r.run.1 (by rw [pooled_eq r.run.2, ← e]; show toInt y.1.vbal + y.1.fee.toNat + 0 ≤ _; omega)
  exact ⟨y, lb, ms, l', hd, b, fun ev u => go lb ms l' ev (by simpa [c, lblks, r.run.2, sn, e] using a) g (by omega)⟩
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.whole_live
