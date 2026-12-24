import Refine.MoulinMajorityFull.Proof.BatchLocalLoad
import Refine.MoulinMajorityFull.Proof.BatchLocalMain
import Refine.MoulinMajorityFull.Proof.BatchSetup
import Refine.MoulinMajorityFull.Proof.LocalRunsK
import Refine.MoulinMajorityFull.Proof.PackedRunChecked
import Refine.MoulinMajorityFull.Proof.PartySoundReady
import Refine.MoulinMajorityFull.Proof.ReshareFields
import MoulinMajority.Proof.LinkCountField
open Common _root_.Rust MoulinMajority MoulinMajority.Packed
open moulin_majority_full.key_share moulin_majority_full.link.Link.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
open Refine.MoulinMajorityFull.Batch
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def PreparedP (t : MoulinMajority.Task G) (rec1 : KeyShare) (r : core.result.Result batch.Prepared End) (L' : link.Link)
    (v : Last (ReadyBatch × OutputShares) × Here G) : Prop :=
  match v.1 with
  | .done (p, keep) => ∃ ready z, r = .Ok (.Ready ready) ∧ Online.AttemptsIs ready.attempts p (G.params t.committee) (some keep) z ∧
      LinkIs L' v.2 .committed ∧ bytes ready.base.rid.val = v.2.l.sid ∧ bytes ready.base.digest.val = v.2.l.digest ∧
      ready.base.quorum = L'.quorum ∧ ready.base.place = L'.place ∧ ready.base.keys = L'.keys ∧ SoundReady.ReadyIs ready v.2 keep p ∧
      ready.key_share = rec1.name ∧ v.2.l.task = t.afterCommit
  | .last m => ∃ y, r = .Ok (.Helped y) ∧ bytes y.val = m

omit X in
theorem after_shape {t : MoulinMajority.Task G} (hk : t.slots ≠ 0) : ¬ (t.afterCommit matches .keygen _) ∧
    t.afterCommit.rounds.getD 17 [] = [.batched (MoulinMajorityFull.nameOf wire.Name.Load) (false, 2816)] ∧
    t.afterCommit.rounds.getD (17 + 1) [] = [.echo (MoulinMajorityFull.nameOf wire.Name.Loaded) t.afterCommit.partyList t.afterCommit.partyList [(false, t.afterCommit.groups 2816)]] := by
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed hk
  exact ⟨by simp [Task.afterCommit], rfl, rfl⟩

theorem signer_meets {H : Here G} {c : params.Params} {outs x γ H2} (h : CheckedAt H c outs x γ H2) (hk : H.l.party ∈ H.l.task.signers)
    {rec1 : KeyShare} {d : Duty G} {key : KeyInfo} (hc : ClassReads c (G.params H.l.task.committee))
    (h64 : ∀ y ∈ H.seeds, y.length = 64) (hsl : H.seeds.length ≤ 40)
    (hpk0 : PublicKeyIs rec1.key key.rho (X.ora (.a key.rho)) key.t)
    (hshare0 : Audit.Tab IsP rec1.share.val 2944 (fun k => (d.share k).1)) (hsq0 : Audit.Tab IsQ rec1.share_q.val 1280 (fun k => (d.share k).2))
    {F : core.result.Result Unit End × link.Link → Result (core.result.Result batch.Prepared End × link.Link)}
    (hok : ∀ x3, F (.Ok (), x3) = batch.load Moulin_majority_fullOpenOpener x3 rec1.key c rec1.share rec1.share_q outs >>= fun z =>
      match z.1 with
      | .Ok ts => z.2.base >>= fun b => ok (.Ok (.Ready ⟨b, rec1.name, ts⟩), z.2)
      | .Err e => ok (.Err e, z.2)) (herr : ∀ e x3, F (.Err e, x3) = ok (.Err e, x3))
    {f : Last (PrepResult G) → Run G (Last (ReadyBatch × OutputShares))} (hf : ∀ κ, f (.done κ) = do
      let keep ← pass κ d.share
      let H ← get
      withKeep keep <$> late X.K keep (serve d keep) (openMaskedKey H.l.task H.l.party key (H.reply 4).word κ.revealed)) :
    Meets X.toTables (fun L : link.Link => (L.line : Line)) endKind (x.commit >>= F)
      ((earlyP (partyRole X.K) (Frame.locking H.l.task H.l.party (ended H.l.task γ)) >>= f).run H2) x.line (PreparedP H.l.task rec1) := by
  have A := h.commit
  have ok' : Ok H.l.task := h.t ▸ A.task
  have big := wide_max A.wide
  have lk := commit_signer A (by rw [h.t, h.party]; exact hk) (ended H.l.task γ)
  rw [h.t, h.party] at lk
  rw [StateT.run_bind]
  refine meets_seq lk ?_ fun e x3 => ⟨x3, herr e x3, rfl⟩
  rintro _ x3 _ ⟨rfl, y, H', x₁, hx1, hfl, ex, hcr, hsl3, hfr, rfl⟩
  have t' : H'.l.task = H.l.task := hfr.t.trans h.t
  have n' : H'.l.n = 18 := by rw [hfr.next, hfr.n, A.n]
  obtain ⟨S, key', K, k, w, et⟩ := Task.packed ok'.packed
  let Q := quietState H' y
  let H0 : Here G := { Q with l := { Q.l with runBelow := .inr 0, task := Q.l.task.afterCommit, n := 17 }, past := (Transcript.afterCommit ⟨Q.l.task, Q.past⟩).past }
  let kv : OutputShares := Function.update ((ended H.l.task γ).out Q.l.party Q.own + Pi.single .pad (padOver Q.l.party Q.l.task.parties Q.own.streams .online))
    .key d.share
  have tq : Q.l.task = H.l.task := t'
  have hpass : (pass (ended H.l.task γ) d.share).run Q = pure (kv, H0) := by
    simp only [pass, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind, StateT.run_pure, if_neg (tq ▸ ok'.packed)]
    congr 2
    show (match Q.l.task with | .keygen _ => _ | .batch .. => kv | .reshare S .. => _) = kv
    rw [tq, et]
  have e0t : H0.l.task = H.l.task.afterCommit := congrArg Task.afterCommit tq
  have e0s : H0.l.party = H.l.party := hfr.party.trans h.party
  have e0o : Q.own = H2.own := by
    show (⟨fun j => (H'.streams j).getD 0, H'.l.task.receives y.n H'.received _, H'.dither⟩ : PartyState G) = _
    rw [show H'.l.task.receives y.n H'.received (H'.l.received y.x) = H'.received from funext fun b => funext fun j => funext fun z =>
      hands_keep (t' ▸ ok'.packed) (by rw [hfr.n, A.n, place_high (by omega)]; omega) _ _ _, hfr.named, hfr.received, hfr.dither]; rfl
  have hr4 : (H0.reply 4).word = (γ 7).word := by
    have l : H'.past.length = 17 := hfr.past ▸ h.past
    rw [h.word]
    show ((Transcript.afterCommit ⟨Q.l.task, y.r :: H'.past⟩).past.reverse.getD 3 {}).word = (H2.past.reverse.getD 6 {}).word
    rw [Transcript.afterCommit, if_neg (tq ▸ ok'.packed)]
    simp only [List.reverse_reverse, Transcript.reply, List.reverse_cons, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp), List.length_take, show 3 - min 3 _ = 0 by simp; omega, List.getElem?_cons_zero,
      Option.getD_some, List.getElem?_append_left (by simp; omega), hfr.past]
  have hkv : ∀ z, z ≠ .key → z ≠ .pad → kv z = (ended H.l.task γ).out H.l.party H2.own z := fun z h1 h2 => by
    show Function.update _ _ _ z = _
    rw [Function.update_of_ne h1, Pi.add_apply, Pi.single_eq_of_ne h2, add_zero, e0o, show Q.l.party = H.l.party from e0s]
  have aok : H0.l.task.Ok := e0t ▸ ok'.task.after ok'.setup
  obtain ⟨sm, new, s1, -⟩ := small_of ok'
  have sub : H0.l.task.partyList.Sublist H.l.task.partyList := by rw [e0t, MoulinMajorityFull.Packed.after_olds ok'.packed]; exact List.take_sublist _ _
  have nw : H0.l.task.receiverList = [] := by rw [e0t, Task.receiverList, Task.after_new, new]; simp
  have np : NewPoints H0.l.task := fun k hk => by rw [nw] at hk; cases hk
  have small : Small H0.l.task := by
    have := sub.length_le
    unfold Small at sm ⊢
    rw [nw, List.append_nil, show H0.l.task.f = H.l.task.f by rw [e0t, Task.after_f]]
    rw [List.length_append] at sm; omega
  have keys0 : ∀ j ∈ H0.l.task.partyList, j ≠ H0.l.party → (H0.keys j).length = 64 := fun j hj ne => by
    have := A.keys j (by rw [h.t, h.party]; exact (List.mem_erase_of_ne (e0s ▸ ne)).2 (sub.subset hj))
    rwa [← hfr.keys] at this
  have shows0 : (H0.seeds.flatten ++ (H0.l.task.partners H0.l.party).flatMap H0.runs).length ≤ Usize.max := by
    have r64 : ∀ j ∈ H0.l.task.partners H0.l.party, (H0.runs j).length = 64 := fun j hj => by
      have := h.runs j (by rw [h.t, h.party]; rw [e0t, e0s] at hj; exact ByteBlame.Road.after_partners (e0t ▸ aok) hj)
      rwa [← hfr.runs] at this
    have pl : (H0.l.task.partners H0.l.party).length ≤ 128 := by
      have := Linking.Count.dealers_le (t := H0.l.task); have := sub.length_le
      unfold Task.partners; split_ifs <;> refine List.length_erase_le.trans ?_ <;> (try rw [nw, List.append_nil]) <;> omega
    rw [List.length_append, List.length_flatMap, List.map_congr_left (g := fun _ => 64) r64,
      show H0.seeds = H.seeds from hfr.seeds.trans h.seeds, List.length_flatten, List.map_congr_left (g := fun _ => 64) h64]
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]; omega
  have old0 : H0.l.party ∈ H0.l.task.parties := by rw [e0t, e0s, Task.after_old]; exact hk
  have b0 : H0.bare = false := hfr.bare.trans A.bare
  have hx0 : PartyLoadAt H0 0 x3 H0 := ⟨⟨ex ▸ hx1.passed (t' ▸ ok'.packed) hfl n' (by rw [t', hfr.party, h.party]; exact hk) (t' ▸ ok'.task)
    (t' ▸ hcr) rfl rfl rfl rfl rfl rfl rfl, by show 17 ≠ 0; omega, b0, hsl3⟩, rfl, rfl, rfl, rfl, rfl, rfl, b0, rfl, rfl, rfl⟩
  obtain ⟨x₀, H₀, et0, es0, ho⟩ := h.outs
  have keeps : (partySetting x₀ H₀ c).keeps = true := by simpa [Setting.keeps, partySetting, et0, es0] using hk
  have sh := after_shape ok'.packed
  have told (τ : ℕ) : (ended H.l.task γ).revealed τ = (MoulinMajority.Packed.coinOf H.l.task γ τ).map fun _ => 0 := rfl
  have load := load_meets Moulin_majority_fullOpenOpener (fun x : link.Link => (x.line : Line)) (partyRole X.K)
    (LinkRel .committed) (PartyLoadAt H0) (t := H0.l.task) (i := H0.l.party) (keep := kv) (serve := serve d kv) true
    (partyLoadLaws ok'.setup d kv H0 A.wide aok np small old0 (e0t ▸ sh.1) keys0 shows0 nw (e0t ▸ Task.after_k _)
      (sub.length_le.trans s1) (hfr.attempts.trans A.attempts) (by show 2 ≤ 17; omega) rfl (e0t ▸ sh.2.1) (e0t ▸ sh.2.2))
    hx0 (key := key) (word := (H0.reply 4).word) (told := (ended H.l.task γ).revealed) hpk0 (c := c) (by rw [e0t, Task.after_home]; exact hc)
    (share := rec1.share) (sq := rec1.share_q) (outs := outs) (by simpa [kv] using hshare0) (by simpa [kv] using hsq0)
    (by have := ho.m; rw [keeps] at this; simpa [hkv .keyMask nofun nofun, partySetting, et0, es0, partyRole] using this) (dz := fun _ => 0)
    (fun k hk' => by
      obtain ⟨τ, shown, tr, h1, h2, h3, h4, h5, h6⟩ := ho.attempts k hk'
      simp only [partySetting, et0, es0, if_true, partyRole] at h2 h3 h4 h5 h6
      obtain ⟨co, eco⟩ := Option.isSome_iff_exists.1 h2
      exact ⟨τ, shown, tr, h1, 0, by rw [told, eco]; rfl, h3, by rw [hr4]; exact h4, h5.congr nofun,
        fun _ => pointsIs_congr hkv (h6 (by simpa [Setting.keeps] using hk))⟩) ho.rising
    (fun τ hτ => ho.cover τ (by simpa [told, partySetting, et0] using hτ))
    (fun τ hτ => by rw [told, MoulinMajority.Packed.coinOf, if_neg (by rw [e0t, Task.after_tries] at hτ; omega)]; rfl)
    (by rw [e0t, Task.after_tries]; have := (MoulinMajorityFull.Packed.attempts_bounds ok').2; omega)
  rw [hok, hf, StateT.run_bind, hpass]
  simp only [pure_bind, StateT.run_bind, StateT.run_get, StateT.run_map]
  rw [map_eq_bind_pure_comp]
  refine meets_seq load ?_ fun e x4 => ⟨x4, rfl, rfl⟩
  rintro r x4 ⟨pool | m, v2⟩ ⟨hat, hv⟩
  swap
  · exact hv.elim
  obtain ⟨ts, rfl, hts, htl, -⟩ := hv
  refine meets_pre (link.Link.base_spec (x := x4)) fun b hb => ?_
  obtain ⟨⟨hL4, hn4, -, -⟩, et4, es4, -, -, en4, -, eb4, ek4, er4, ed4⟩ := hat
  have hm : H0.l.task.committee = H.l.task.committee := by rw [e0t, Task.after_home]
  refine meets_pure rfl rfl ⟨_, _, rfl, hm ▸ hts, hL4, by rw [hb.2.2.2.1]; exact hL4.sid hn4, by rw [hb.2.2.2.2]; exact hL4.digest hn4,
    hb.1, hb.2.1, hb.2.2.1, ⟨⟨ok'.setup, eb4, by rw [en4]; show 2 ≤ 17 + 2; omega, et4 ▸ aok, et4 ▸ np, et4 ▸ small, by rw [et4, es4]; exact old0,
      by rw [et4, e0t]; exact sh.1, by rw [et4, es4, ek4]; exact keys0, by rw [ed4, er4, et4, es4]; exact shows0, et4 ▸ nw,
      et4 ▸ sub.length_le.trans s1, by rw [et4, e0t]; exact Task.after_k _⟩, ⟨_, et4 ▸ hts⟩, ⟨by rw [hb.1]; exact hL4.group, by rw [hb.2.1]; exact hL4.place,
      fun hnb p j hp hj hk => by rw [hb.2.2.1]; exact hL4.keys hnb p j hp hj hk, by rw [hb.2.2.2.1]; exact hL4.sid hn4,
      by rw [hb.2.2.2.2]; exact hL4.digest hn4⟩, fun τ hτ => ?_⟩, rfl, et4.trans e0t⟩
  obtain ⟨tr, htr⟩ := (hts.held τ).2 hτ
  have := (List.getElem?_eq_some_iff.1 htr).1
  have := (MoulinMajorityFull.Packed.attempts_bounds ok').2
  rw [e0t, Task.after_tries] at htl; omega

theorem prepare_on_packed {H : Here G} {L : link.Link} {task : moulin_majority_full.task.Task} {rec1 : KeyShare}
    {d : Duty G} {key : KeyInfo} (hL : LinkIs L H .early) (hn : H.l.n = 0) (hbare : H.bare = false) (hdeals : L.deals = none)
    (hhost : L.line.host.isSome) (hshort : ShortLine L.line) (hnt : Batch.NoTargets H) (hdk : d.keys = H.keys)
    (htt : task.attempts.val = H.l.task.attempts) (hkind : task.kind = .Packed)
    (hcls : Committee.params rec1.committee ⦃ m => m.val = Draw.classNo (G.params H.l.task.committee) ⦄) (h32 : G.params H.l.task.committee = .c32)
    (ok' : Ok H.l.task) (hnp : NewPoints H.l.task) {S : Finset (Party G)} {K : Size} (ht : H.l.task = .batch S key K)
    (htr : H.l.attempts = 0) (hstart : H.l.start = 0) (hat : H.l.runBelow.isLeft)
    (hrk : ∀ (p : ℕ) (j : Party G), partyOfPlace H.l.task p = some j → j ∈ H.l.task.partners H.l.party →
      blockAt 64 p (bytes L.run_keys.val) = H.runs j)
    (hpast0 : H.past = []) (laws : ring.HeldLaws X) (hi : H.l.party ∈ H.l.task.parties)
    (hkeys : ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
    (hruns : (H.l.task.partners H.l.party).flatMap H.runs = []) (hw : System.Platform.numBits = 64)
    (hpk0 : PublicKeyIs rec1.key key.rho (X.ora (.a key.rho)) key.t)
    (hshare0 : Audit.Tab IsP rec1.share.val 2944 (fun k => (d.share k).1)) (hsq0 : Audit.Tab IsQ rec1.share_q.val 1280 (fun k => (d.share k).2))
    (hrid : ∀ (c : Slice U8) (ns : List Bytes), bytes c.val = ns.flatten → (∀ y ∈ ns, y.length = 64) →
      ns.length = (allParties H.l.task).length → task.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" (H.l.parts ++ ns)) ⦄) :
    Meets X.toTables (fun L : link.Link => (L.line : Line)) endKind (batch.prepare_on L task rec1)
      ((batchRunK X.K d key).run H) L.line (PreparedP H.l.task rec1) := by
  have big := wide_max hw
  have c40 := (MoulinMajority.Packed.sizes G _ ok').units.2.2.2.2.2.2
  have t32 := MoulinMajorityFull.Packed.attempts_bounds ok'
  obtain ⟨hp, hseat⟩ : ∃ h : L.place.val < (allParties H.l.task).length, (allParties H.l.task)[L.place.val] = H.l.party :=
    List.getElem?_eq_some_iff.1 hL.place
  rw [prepare_on_eq]
  unfold batchRunK
  refine setup_meets hL hn hbare hhost hshort (by omega) t32.2 hnt d hdk task htt (Audit.rounders_of hL.group ok'.setup ok'.task)
    (by
      have e := inSide_iff ok'.task .Rounders hp
      have r := rounders_card ok'.setup ok'.task
      have o : H.l.task.partyList.length = H.l.task.parties.card := Finset.length_sort _
      have := f_bounds ok'.setup ok'.task
      rw [hseat, sideParties, Finset.mem_sort] at e
      rw [← e, inSide, placesOf]; dsimp only; omega) rec1 hcls h32 ?_
  intro c nonce seeds l' u hc hnonce hnl hseeds hsl hx'
  have split : H.l.task.plan.party H.l.task H.l.party = (.send {} fun _ _ => piece H.l.task H.l.party) >>= fun γ =>
      Frame.locking H.l.task H.l.party (ended H.l.task γ) := by
    rw [Frame.fly_bind, ← funext fun _ => funext fun _ => engine_split ok']
    simp only [Plan.party, if_pos ok'.packed]; rfl
  have hSs : (setupState d H (u, 0, [])).seeds = (List.range (if H.l.party ∈ H.l.task.rounders then H.l.task.candidates else 0)).map
      fun c => u.read (0 + 64 + 64 * c) 64 := rfl
  have h64 : ∀ y ∈ (setupState d H (u, 0, [])).seeds, y.length = 64 := by
    intro y hy; rw [hSs] at hy; obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy; simp [Stream.read]
  have hlen : (setupState d H (u, 0, [])).seeds.length ≤ H.l.task.candidates := by
    rw [hSs, List.length_map, List.length_range]; split_ifs <;> omega
  have ck := checked_packed (H := setupState d H (u, 0, [])) (task := task) (c := c) hx' hn hbare hdeals hseeds h64 hlen
    (fun hr => by rw [hSs, List.length_map, List.length_range, if_pos (show H.l.party ∈ H.l.task.rounders from hr)]; rfl) ok' hnp ht htt hkind
    htr hstart hnonce hnl hsl hat hrk (by
      rw [show ((setupState d H (u, 0, [])).l.task.partners (setupState d H (u, 0, [])).l.party).flatMap
        (setupState d H (u, 0, [])).runs = [] from hruns, List.append_nil, List.length_flatten,
        List.map_congr_left (g := fun _ => 64) h64]
      simp only [List.map_const', List.sum_replicate, smul_eq_mul]; omega) hpast0 hw hc laws hi
    (by rw [show (setupState d H (u, 0, [])).keys = H.keys from hdk]; exact hkeys) hrid
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  show Meets _ _ _ _ ((earlyP (partyRole X.K) (H.l.task.plan.party H.l.task H.l.party) >>= _).run _) _ _
  rw [split, earlyP_seq, LawfulMonad.bind_assoc, StateT.run_bind]
  refine meets_seq ck ?_ fun e x => ⟨x, by simp only [Std.uncurry, afterChecked, branch_err', residual_err', bind_tc_ok], rfl⟩
  rintro _ x ⟨_, H2⟩ ⟨outs, γ, rfl, rfl, h⟩
  have A := h.commit
  obtain ⟨hp2, hseat2⟩ : ∃ h : x.place.val < (allParties H2.l.task).length, (allParties H2.l.task)[x.place.val] = H2.l.party :=
    List.getElem?_eq_some_iff.1 A.is.place
  have po : H2.l.task.partyList[x.place.val]? = some H2.l.party := by
    have := A.is.place
    rwa [partyOfPlace, Task.receiverList, (small_of A.task).2.1, Finset.sort_empty, List.append_nil] at this
  simp only [Std.uncurry, afterChecked, branch_ok', bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  refine meets_pre (quorum_is_helper_spec A.is.group (small_of A.task).1 x.place) fun b hb => ?_
  have lt := (List.getElem?_eq_some_iff.1 po).1
  by_cases hk : H.l.party ∈ H.l.task.signers
  · have := (signer_place po).2 (by rw [h.t, h.party]; exact hk)
    rw [hb, if_neg (by simp; omega)]
    exact signer_meets h hk hc h64 (by omega) hpk0 hshare0 hsq0 (fun x3 => by
      simp only [Std.uncurry, branch_ok', bind_tc_ok]
      refine bind_congr fun ⟨r, x4⟩ => ?_
      cases r <;> simp only [Std.uncurry, branch_ok', branch_err', residual_err', bind_tc_ok])
      (fun e x3 => by simp only [Std.uncurry, branch_err', residual_err', bind_tc_ok]) fun _ => rfl
  · have : ¬ x.place.val < H2.l.task.signers.card := fun e => hk (by have := (signer_place po).1 e; rwa [h.t, h.party] at this)
    rw [hb, if_pos (by simp; omega)]
    have lk := commit_helper A (by rw [h.t, h.party]; exact hk) (ended H.l.task γ)
    rw [h.t, h.party] at lk
    simp only [core.mem.drop, bind_tc_ok]
    rw [StateT.run_bind]
    refine meets_seq lk ?_ fun e x3 => ⟨x3, by simp only [Std.uncurry, branch_err', residual_err', bind_tc_ok], rfl⟩
    rintro _ x3 ⟨_, H3⟩ ⟨m, rfl, rfl⟩
    simp only [Std.uncurry, branch_ok', bind_tc_ok]
    exact meets_pure rfl rfl ⟨m, rfl, rfl⟩
end Refine.MoulinMajorityFull.PackedRun
