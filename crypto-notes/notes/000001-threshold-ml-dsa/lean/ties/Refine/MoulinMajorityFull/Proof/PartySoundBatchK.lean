import Refine.MoulinMajorityFull.Proof.BatchCheckedMain
import Refine.MoulinMajorityFull.Proof.BatchLocalCommit
import Refine.MoulinMajorityFull.Proof.BatchLocalLoad
import Refine.MoulinMajorityFull.Proof.BatchLocalMain
import Refine.MoulinMajorityFull.Proof.BatchSetup
import Refine.MoulinMajorityFull.Proof.LocalRunsK
import Refine.MoulinMajorityFull.Proof.PartySoundReady
open Common Refine.MoulinMajorityFull.Online Rust
open moulin_majority_full.key_share moulin_majority_full.link.Link.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def PreparedK (t : MoulinMajority.Task G) (rec1 : KeyShare) (r : core.result.Result batch.Prepared End) (L' : link.Link)
    (v : Last (ReadyBatch × OutputShares) × Here G) : Prop :=
  match v.1 with
  | .done (p, keep) => ∃ ready z, r = .Ok (.Ready ready) ∧ AttemptsIs ready.attempts p (G.params t.committee) (some keep) z ∧
      LinkIs L' v.2 .committed ∧ bytes ready.base.rid.val = v.2.l.sid ∧ bytes ready.base.digest.val = v.2.l.digest ∧
      ready.base.quorum = L'.quorum ∧ ready.base.place = L'.place ∧ ready.base.keys = L'.keys ∧ SoundReady.ReadyIs ready v.2 keep p ∧
      ready.key_share = rec1.name
  | .last _ => False

theorem prepare_on_partyK {H : Here G} {L : link.Link} {task : moulin_majority_full.task.Task} {rec1 : KeyShare}
    {d : Duty G} {key : KeyInfo} (hL : LinkIs L H .early) (hn : H.l.n = 0) (hbare : H.bare = false)
    (hhost : L.line.host.isSome) (hshort : ShortLine L.line) (htr0 : H.l.task.attempts ≠ 0) (hnt : NoTargets H)
    (hdk : d.keys = H.keys) (htt : task.attempts.val = H.l.task.attempts)
    {R₀ : ℕ} {no : ℕ → ℕ} (hR : Audit.Rounders L.quorum.val R₀ no) (hrd : (L.place.val < R₀) ↔ H.l.party ∈ H.l.task.rounders)
    (hcls : Committee.params rec1.committee ⦃ m => m.val = Draw.classNo (G.params H.l.task.committee) ⦄)
    (h32 : G.params H.l.task.committee = .c32) (hkind : task.kind = kindOf H.l.task)
    (hG : G.Ok) (htOk : H.l.task.Ok) (hnp : NewPoints H.l.task) {S : Finset (Party G)} {n : ℕ}
    (ht : H.l.task = .batch S key n) (hK : 384 * n ≤ Usize.max) (hfits : LinkFits H.l.task)
    (hkeys : ∀ j ∈ H.l.task.partners H.l.party, (H.keys j).length = 64) (htr : H.l.attempts = 0) (hstart : H.l.start = 0)
    (hsmall : Small H.l.task) (hseats : 35 * (allParties H.l.task).length ≤ Usize.max) (htotal : 8 * (64 + 384 * n) ≤ Usize.max)
    (hat : H.l.runBelow.isLeft)
    (hrk : ∀ (p : ℕ) (j : Party G), partyOfPlace H.l.task p = some j → j ∈ H.l.task.partners H.l.party →
      blockAt 64 p (bytes L.run_keys.val) = H.runs j) (hsize : 8 * (64 * (H.l.task.partyList ++ H.l.task.receiverList).length) + 64 ≤ Usize.max)
    (hshows : ∀ Ss : List Bytes, Ss.length ≤ 2 * n → (∀ y ∈ Ss, y.length = 64) →
      (Ss.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hpast0 : H.past = [])
    (hn16 : 2 * n < 2 ^ 16) (laws : ring.HeldLaws X) (hC : Check.Checks H.l.task 11) (hi : H.l.party ∈ H.l.task.parties)
    (hkeysOld : ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
    (hbig8 : 8 * (32 * H.l.task.partyList.length) + 64 ≤ Usize.max) (hw : System.Platform.numBits = 64)
    (hsz : H.l.task.partyList.length ≤ 128) (hpk0 : PublicKeyIs rec1.key key.rho (X.ora (.a key.rho)) key.t)
    (hshare0 : Audit.Tab IsP rec1.share.val 2944 (fun k => (d.share k).1)) (hsq0 : Audit.Tab IsQ rec1.share_q.val 1280 (fun k => (d.share k).2)) (hK4 : n % 4 = 0 ∧ n ≤ 32) (hold1 : 1 ≤ H.l.task.partyList.length) (hbig : 192 * H.l.task.partyList.length ≤ Usize.max)
    (hshowLen : 64 * (2 * n) + 64 * (H.l.task.partners H.l.party).length ≤ Usize.max)
    (hrid : ∀ (c : Slice U8) (ns : List Bytes), bytes c.val = ns.flatten → (∀ y ∈ ns, y.length = 64) →
      ns.length = (allParties H.l.task).length → task.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" (H.l.parts ++ ns)) ⦄) :
    Meets X.toTables (fun L : link.Link => (L.line : Line)) endKind (batch.prepare_on L task rec1)
      ((batchRunK X.K d key).run H) L.line (PreparedK H.l.task rec1) := by
  rw [prepare_on_eq]
  unfold batchRunK
  refine setup_meets hL hn hbare hhost hshort htr0 (by rw [ht]; exact hK4.2) hnt d hdk task htt hR hrd rec1 hcls h32 ?_
  intro c nonce seeds l' u hc hnonce hnl hseeds hsl hx'
  have hnew : (setupState d H (u, 0, [])).l.task.receivers = ∅ := by simp only [setupState]; rw [ht]; rfl
  conv =>
    enter [5]
    rw [StateT.run_bind, StateT.run_get, pure_bind, party_split _ _ hnew (k_two ht)]
    unfold early
    rw [earlyP_bind_st, LawfulMonad.bind_assoc]
  have hkS : (setupState d H (u, 0, [])).keys = H.keys := hdk
  have hSs : (setupState d H (u, 0, [])).seeds = (List.range (if H.l.party ∈ H.l.task.rounders then H.l.task.candidates else 0)).map
      fun c => u.read (0 + 64 + 64 * c) 64 := rfl
  have htn : H.l.task.attempts = n := by rw [ht]; rfl
  have hc2 : H.l.task.candidates = 2 * n := by rw [cands_two (k_two ht), htn]
  have h64 : ∀ y ∈ (setupState d H (u, 0, [])).seeds, y.length = 64 := by
    intro y hy; rw [hSs] at hy; obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy; simp [Stream.read]
  have hlen : (setupState d H (u, 0, [])).seeds.length ≤ 2 * n := by
    rw [hSs, List.length_map, List.length_range, hc2]; split_ifs <;> omega
  have hflen : (setupState d H (u, 0, [])).seeds.flatten.length ≤ 64 * (2 * n) := by
    rw [List.length_flatten, List.map_congr_left (g := fun _ => 64) (fun y hy => h64 y hy)]
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]; nlinarith
  have hck := checked_party (H := setupState d H (u, 0, [])) (task := task) (c := c) (nonce := nonce) (seeds := seeds)
    hx' hn hbare hseeds h64 (by omega) hG htOk hnp (S := S) (key := key) (n := n) ht hkind (by rw [htt, ht]; rfl) hK
    hfits (by rw [hkS]; exact hkeys) htr hstart hsmall (by rw [← htn]; exact htr0) hnonce hnl
    (fun hr => by rw [hSs, List.length_map, List.length_range, if_pos (show H.l.party ∈ H.l.task.rounders from hr), hc2]) hseats htotal hsl hat hrk hsize
    (hshows _ hlen h64)
    hpast0 hw hc laws hC hi (by rw [hkS]; exact hkeysOld) hK4 hold1 hbig (by show _ + 64 * (H.l.task.partners H.l.party).length ≤ _; omega) hrid
  refine meets_st_bind_fun hck ?_ ?_
  · rintro r2 x2 a H2 hck2
    rcases a with ⟨out, r3⟩ | m
    · obtain ⟨⟨outs, word, dz, hr2, -, hx2⟩, hfr2, outs', dz2, eo, houts⟩ := hck2
      subst hr2
      have e' : outs' = outs := by simpa using eo.symm
      rw [e'] at houts
      change Meets _ _ _ (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok outs) >>= _) _ _ _
      refine Check.meets_step (m := core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok outs))
        (Q := fun v => v = .Continue outs) (by simp) fun cf hcf => ?_
      subst hcf
      have hH2t : H2.l.task = H.l.task := hfr2.t
      change Meets _ _ _ (alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global x2.quorum >>= _) _ _ _
      rw [show alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global x2.quorum = ok x2.quorum.val from rfl, bind_tc_ok]
      refine Check.meets_step (not_helper hx2.group (by rw [hH2t]; exact hsmall) (by rw [hH2t]; exact k_two ht) _) fun b hb => ?_
      subst hb
      rw [if_neg Bool.false_ne_true]
      have hlock := commit_party_alone hG hx2 hfr2.bare (by rw [hfr2.n]; omega) (by rw [hH2t]; exact htOk)
        (by rw [hH2t]; exact hnp) (by rw [hH2t]; exact hsmall) (by rw [hH2t, hfr2.party]; exact hi) hfr2.short
        (by rw [hH2t, ht]; simp) (commit_fields (by rw [hH2t, ht]) hfr2.n hfr2.attempts) (by rw [hH2t, ht]; rfl) (by rw [hH2t]; exact k_two ht)
        (by rw [hfr2.keys, hH2t, hfr2.party, hkS]; exact hkeysOld) (by rw [hH2t]; exact hseats) (by rw [hH2t]; exact hbig8)
        hfr2.showLen (keptOf H.l.task out r3)
      rw [hH2t] at hlock
      refine meets_of_eq (p := ((earlyP (partyRole X.K) (.send ({ echo := H.l.task.parties, step := .commit } : Outgoing G (PartyState G))
        fun _ _ => .done (keptOf H.l.task out r3))) >>= _).run H2) rfl ?_
      refine meets_st_bind_fun hlock ?_ ?_
      · rintro r4 x3 a H3 ⟨rfl, y, H', hx3, hsl3, hfr3, hv⟩
        simp only [Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        change Meets _ _ _ (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ()) >>= _) _ _ _
        refine Check.meets_step (m := core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ()))
          (Q := fun v => v = .Continue ()) (by simp) fun cf hcf => ?_
        subst hcf
        change Meets _ _ _ (batch.load Moulin_majority_fullOpenOpener x3 rec1.key c rec1.share rec1.share_q outs >>= _) _ _ _
        let H0 : Here G := { quietState H' y with l := { (quietState H' y).l with runBelow := .inr 0 } }
        have htq : (quietState H' y).l.task = Task.batch S key n := by rw [← ht]; exact hfr3.t.trans hH2t
        let kv : OutputShares := Function.update ((keptOf H.l.task out r3).out (quietState H' y).l.party (quietState H' y).own +
          Pi.single .pad (padOver (quietState H' y).l.party (quietState H' y).l.task.parties (quietState H' y).own.streams .online)) .key d.share
        have hpass : (pass (keptOf H.l.task out r3) d.share).run (quietState H' y) =
            pure (Function.update ((keptOf H.l.task out r3).out (quietState H' y).l.party (quietState H' y).own +
              Pi.single .pad (padOver (quietState H' y).l.party (quietState H' y).l.task.parties (quietState H' y).own.streams .online))
              .key d.share, H0) := by
          have hk0 : (quietState H' y).l.task.slots = 0 := k_two htq
          simp only [pass, hk0, if_true, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind, StateT.run_pure]
          congr 2
          rw [htq]
        have hpass' : (pass (keptOf H.l.task out r3) d.share).run (quietState H' y) = pure (kv, H0) := hpass
        refine meets_of_eq (p := (withKeep kv <$> late X.K kv (serve d kv) (openMaskedKey H0.l.task H0.l.party key (H0.reply 4).word
          (keptOf H.l.task out r3).revealed)).run H0) ?_ ?_
        · show _ = ((pass (keptOf H.l.task out r3) d.share >>= fun keep => get >>= fun H₁ => withKeep keep <$> late X.K keep (serve d keep)
            (openMaskedKey H₁.l.task H₁.l.party key (H₁.reply 4).word (keptOf H.l.task out r3).revealed)).run (quietState H' y))
          rw [StateT.run_bind, hpass']
          simp only [pure_bind, StateT.run_bind, StateT.run_get]
        · have e0t : H0.l.task = H.l.task := hfr3.t.trans hH2t
          have e0s : H0.l.party = H.l.party := hfr3.party.trans hfr2.party
          have e0k : H0.keys = H.keys := hfr3.keys.trans (hfr2.keys.trans hkS)
          have e0n : H0.l.n = 17 := by show H'.l.n = 17; rw [hfr3.next, hfr3.n, hfr2.n]
          have e0r : H0.l.attempts = 0 := hfr3.attempts.trans hfr2.attempts
          have e0b : H0.bare = false := hfr3.bare.trans hfr2.bare
          have e0o : H0.own = H2.own := by
            show (⟨fun j => (H'.streams j).getD 0, H'.l.task.receives y.n H'.received (H'.l.received y.x), H'.dither⟩ : PartyState G) = _
            rw [Task.hands_plain (show H'.l.task.slots = 0 from k_two htq), if_neg (by rw [hfr3.n, hfr2.n]; decide), hfr3.named, hfr3.received, hfr3.dither]; rfl
          have hr4 : H0.reply 4 = H2.reply 4 := by
            show (y.r :: H'.past).reverse.getD (4 - 1) {} = H2.past.reverse.getD (4 - 1) {}
            rw [List.reverse_cons, hfr3.past, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by have := hfr2.past; simp only at this; simp; omega)]
          have hkv : ∀ x, x ≠ .key → x ≠ .pad → kv x = (keptOf H2.l.task out r3).out H2.l.party H2.own x := by
            intro x h1 h2
            show Function.update _ _ _ x = _
            rw [Function.update_of_ne h1, Pi.add_apply, Pi.single_eq_of_ne h2, add_zero, hH2t]
            show (keptOf H.l.task out r3).out H'.l.party H0.own x = _
            rw [hfr3.party, e0o]
          have hshows0 : (H0.seeds.flatten ++ (H0.l.task.partners H0.l.party).flatMap H0.runs).length ≤ Usize.max := by
            show (H'.seeds.flatten ++ (H'.l.task.partners H'.l.party).flatMap H'.runs).length ≤ _
            rw [hfr3.seeds, hfr3.t, hfr3.party, hfr3.runs]; exact hfr2.showLen
          have hx0 : PartyLoadAt H0 0 x3 H0 :=
            ⟨⟨linkIs_committed_congr hx3 rfl rfl rfl rfl rfl rfl rfl rfl, by rw [e0n]; omega, e0b, hsl3⟩,
              rfl, rfl, rfl, rfl, rfl, rfl, e0b, rfl, rfl, rfl⟩
          have hkvkey : kv Output.key = d.share := by simp only [kv, Function.update_self]
          have hshare : (if true = true then Audit.Tab IsP rec1.share.val 2944 (fun k => (kv .key k).1) else rec1.share.val = []) := by
            simp only [if_true]; rw [hkvkey]; exact hshare0
          have hsq : (if true = true then Audit.Tab IsQ rec1.share_q.val 1280 (fun k => (kv .key k).2) else rec1.share_q.val = []) := by
            simp only [if_true]; rw [hkvkey]; exact hsq0
          have hm : (if true = true then Audit.Tab IsP outs.m.val 2816 (fun k => (kv .keyMask k).1) else outs.m.val = []) := by
            simp only [if_true]; rw [hkv .keyMask (by simp) (by simp)]; exact houts.m H2.own rfl
          have hO : ∀ k (hk : k < outs.attempts.val.length), ∃ τ shown tr, outs.attempts.val[k] = some (τ, shown, tr) ∧
              ∃ y, (keptOf H.l.task out r3).revealed τ.val = some y ∧ Audit.Tab IsP shown.val 2816 y ∧
                Audit.Tab IsQ tr.image.val 1536 (fun j => ((H0.reply 4).word (1536 * τ.val + j)).2) ∧
                Audit.Tab IsQ tr.z.val (if true = true then 0 else 1280) (dz2 τ.val) ∧ (true = true → PointsIs tr τ.val kv) := by
            intro k hk
            obtain ⟨τ, shown, tr, h1, x, h2, h3, h4, h5, h6⟩ := houts.attempts k hk
            exact ⟨τ, shown, tr, h1, x, h2, h3, by rw [hr4]; exact h4, by simpa using h5,
              fun _ => pointsIs_congr hkv (h6 _ rfl)⟩
          rw [StateT.run_map, map_eq_bind_pure_comp]
          refine meets_bind_fun (load_meets Moulin_majority_fullOpenOpener (fun x : link.Link => (x.line : Line)) (partyRole X.K)
            (LinkRel .committed) (PartyLoadAt H0) (t := H0.l.task) (i := H0.l.party) (keep := kv) (serve := serve d kv) true
            (partyLoadLaws hG d kv H0 hw (by rw [e0t]; exact htOk) (by rw [e0t]; exact hnp) (by rw [e0t]; exact hsmall)
              (by rw [e0t, e0s]; exact hi) (by rw [e0t, ht]; simp)
              (fun j hj hne => by rw [e0k]; exact hkeysOld j ((List.mem_erase_of_ne (by rw [← e0s]; exact hne)).2 (by rwa [e0t] at hj)))
              hshows0 (by rw [e0t, ht]; simp [Task.receiverList, Task.receivers]) (by rw [e0t]; exact k_two ht) (by rw [e0t]; exact hsz) e0r (by rw [e0n]; omega) rfl
              (by rw [e0t, ht, e0n]; rfl) (by rw [e0t, ht, e0n]; rfl))
            (x := x3) (s := H0) hx0 (key := key) (word := (H0.reply 4).word) (told := (keptOf H.l.task out r3).revealed)
            (pk := rec1.key) hpk0 (c := c) (by rw [e0t]; exact hc) (share := rec1.share) (sq := rec1.share_q) (outs := outs)
            hshare hsq hm (dz := dz2) hO houts.rising (fun τ h => houts.cover τ h)
            (fun τ h => houts.past τ (by rwa [e0t, ← hH2t] at h)) (by rw [e0t, ht]; show n < 2 ^ 16; omega)) ?_ ?_
          · rintro tr L4 ⟨v1, v2⟩ ⟨hat4, hv⟩
            rcases v1 with pool | m
            · obtain ⟨ts, hts0, hts, htl, -⟩ := hv
              subst hts0
              change Meets _ _ _ (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ts) >>= _) _ _ _
              refine Check.meets_step (m := core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ts))
                (Q := fun v => v = .Continue ts) (by simp) fun cf hcf => ?_
              subst hcf
              change Meets _ _ _ (L4.base >>= _) _ _ _
              refine Check.meets_step (link.Link.base_spec (x := L4)) fun b hb => ?_
              obtain ⟨hL4, hn4, -, -⟩ := hat4.1
              refine meets_pure rfl rfl ⟨({ base := b, key_share := rec1.name, attempts := ts } : batch.Ready),
                fun τ k => dz2 τ k + ↑(Moulin.Engine.nth (rounded H0.l.task (((keptOf H.l.task out r3).revealed τ).getD 0) 0).1 k), rfl, ?_, hL4, ?_, ?_,
                hb.1, hb.2.1, hb.2.2.1, ?_, rfl⟩
              · have e : H0.l.task = H.l.task := hfr3.t.trans hH2t
                simpa [e] using hts
              · simp only; rw [hb.2.2.2.1]; exact hL4.sid hn4
              · simp only; rw [hb.2.2.2.2]; exact hL4.digest hn4
              · have e : H0.l.task = H.l.task := hfr3.t.trans hH2t
                obtain ⟨-, et4, es4, -, -, en4, -, eb4, ek4, er4, ed4⟩ := hat4
                have et : v2.l.task = H.l.task := et4.trans e
                have es : v2.l.party = H.l.party := es4.trans e0s
                refine ⟨⟨hG, eb4, by rw [en4, e0n]; omega, by rw [et]; exact htOk, by rw [et]; exact hnp, by rw [et]; exact hsmall,
                  by rw [et, es]; exact hi, by rw [et, ht]; simp, fun j hj hne => by
                    rw [ek4, e0k]; rw [et] at hj; rw [es] at hne; exact hkeysOld j ((List.mem_erase_of_ne hne).2 hj),
                  by rw [ed4, er4, et4, es4]; exact hshows0, by rw [et, ht]; simp [Task.receiverList, Task.receivers], by rw [et]; exact hsz,
                  by rw [et]; exact k_two ht⟩,
                  ⟨_, by simpa [e, et] using hts⟩, ⟨by rw [hb.1]; exact hL4.group, by rw [hb.2.1]; exact hL4.place,
                  fun hnb p j hp hj hk => by rw [hb.2.2.1]; exact hL4.keys hnb p j hp hj hk,
                  by rw [hb.2.2.2.1]; exact hL4.sid hn4, by rw [hb.2.2.2.2]; exact hL4.digest hn4⟩, fun τ hτ => ?_⟩
                obtain ⟨tr, htr⟩ := (hts.held τ).2 hτ
                have h1 := (List.getElem?_eq_some_iff.1 htr).1
                have h2 : H0.l.task.attempts = n := by rw [e, ht]; rfl
                omega
            · exact hv.elim
          · intro t4 L4 h he
            obtain ⟨e, rfl⟩ := endKind_err he
            refine ⟨.Err e, by simp, ?_⟩
            cases e with
            | Failed x => cases x <;> exact he
            | _ => exact he
      · intro t3 L3 h he
        obtain ⟨e, rfl⟩ := endKind_err he
        refine ⟨.Err e, by simp, ?_⟩
        cases e with
        | Failed x => cases x <;> exact he
        | _ => exact he
    · exact hck2.1.elim
  · intro t2 L2 h he
    obtain ⟨e, rfl⟩ := endKind_err he
    refine ⟨.Err e, by simp [afterChecked], ?_⟩
    cases e with
    | Failed x => cases x <;> exact he
    | _ => exact he
end Refine.MoulinMajorityFull.Batch
