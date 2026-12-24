import MoulinHelped.Sealed.OnBytes.Witness.RunGame
import MoulinHelped.Sealed.OnBytes.Witness.RunHelp
import MoulinHelped.Sealed.OnBytes.Witness.RunBatch
import MoulinHelped.Sealed.OnBytes.Witness.RunFour
import MoulinHelped.Sealed.OnBytes.Witness.RunTable
import MoulinHelped.Sealed.OnBytes.Witness.Two.Batch
import MoulinHelped.Sealed.Witness.Drive
/-! # The run on bytes signs -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold MoulinMajority
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinHelped.ByteMove.Two (Tri Sit tb commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinHelped.Witness (servedW servedLog EveryL)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Fast.Witness (zeroPick steer_const shares_zero)
open Shared.Gauss Common.Hop
open MoulinHelped.Sessions (mine drive drive_calls startsBatch)
set_option exponentiation.threshold 2100
variable {N : Setting Tri Unit} {α : Type} {o : (z : Octet Tri) → Octet.Ans Tri z}

theorem ran_rounds {P : ℕ → Config (onBytes N) → Prop} {U : ℕ → α → Prop} {f : ℕ → Net N α} (d : α) {c} (h0 : P 0 c) : ∀ m,
    (∀ n < m, ∀ c, P n c → ∃ w c', ran o (f n) c = (w, c') ∧ U n w ∧ P (n + 1) c') →
    ∃ ws c', ran o ((List.range m).mapM f) c = (ws, c') ∧ ws.length = m ∧ P m c' ∧ ∀ n < m, U n (ws.getD n d)
  | 0, _ => ⟨[], c, rfl, rfl, h0, nofun⟩
  | m + 1, h => by
    obtain ⟨ws, c₁, e, len, p, u⟩ := ran_rounds d h0 m fun n v => h n (v.trans (Nat.lt_succ_self _))
    obtain ⟨w, c₂, e', v, p'⟩ := h m (Nat.lt_succ_self _) c₁ p
    refine ⟨ws ++ [w], c₂, ?_, by simp [len], p', fun n k => ?_⟩
    · rw [List.range_succ, List.mapM_append, ran_then o e, List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, ran_then o e']; rfl
    · rcases (Nat.lt_succ_iff_lt_or_eq.1 k) with k | rfl
      · rw [List.getD_append _ _ _ _ (len ▸ k)]; exact u n k
      · rw [List.getD_append_right _ _ _ _ len.le, len, Nat.sub_self]; exact v
theorem load_echo {h key j told s k r v s' k'} (e : (some <$> openMaskedKey (tb key) j key 0 told : PostCommit Tri _) = .send s k)
    (u : (servedLog h (k r v)).2 = .send s' k') : s'.echo = univ := by
  cases e
  change (servedLog h (PartySteps.bind (PartySteps.bind (PartySteps.bind (fitted (tb key).parties (tb key).f v) _) _) _)).2 = _ at u
  rcases c : fit Tri.point (tb key).parties (tb key).f v with _ | y <;> rw [fitted, c] at u <;> cases u
  rfl
theorem dealt_eq {key T j B p} {m : Memory Tri} (home : key.committee = 0) (E : Early key T j B p 1 m) (u v) : printed j N.form (faceOf m 0) (.deal (B 1 j) u v) =
    .octets (zeros 0 ++ body (linkAt (tb key) 1 j) (B 1 j) ((u ++ v).flatMap List.ofFn) 0) := by
  obtain ⟨x, s, k, em, -, xt, len, bare, -, -, -, -, hl, -⟩ := E
  have fc : faceOf m 0 = ⟨tb key, x.transcript.past, s.step, s.echo, s.lists, s.spread⟩ := by simp only [em, faceOf, faceAt, hl, xt, if_true]
  have lf : (linkOf (faceOf m 0) j).fields = rd key 1 := by
    rw [(linkOf_batch (by rw [fc]; exact fun r u => (bare r u).1) j).1, fc]; dsimp only; rw [len]; rfl
  have lt : (linkOf (faceOf m 0) j).task = tb key := by rw [linkOf_task, fc]
  show Word.octets (body (linkOf (faceOf m 0) j) _ _ 0) = .octets (body _ _ _ _)
  rw [body_congr (tags := 0) (l' := linkAt (tb key) 1 j) (lt.trans (link_at key 1 j).1.symm) (linkOf_party ..) (lf.trans (link_at key 1 j).2.symm) _ _ (fun _ _ => rfl)
    (by rw [lf, lt, linkOf_party]; exact (round_facts home j 1 (by decide)).1)]
attribute [local irreducible] pickOffset least
set_option exponentiation.threshold 2100 in
/-- The run, for any bytes y of the committee that keep keys apart, with names of 64 zeros. -/
theorem signs_at (numbered : Bytes) (apart : ∀ N : Setting Tri Unit, N.home = 0 → N.committee = numbered → N.Apart) :
    ∃ (N : Setting Tri Unit) (o : _) (key : KeyInfo) (task : Bytes) (B W : _) (r : Request (types Tri Unit)),
    (N.home = 0 ∧ N.committee = numbered ∧ (∀ k, (N.name k).length = 64) ∧ key.committee = 0 ∧ task.length < 2 ^ 10 ∧ r.msg = []) ∧
    (N.Apart ∧ ∀ l s v i, fixed o (N.value (.cover l s v i)) = .pure (0 : Stream)) ∧
    Sealed.OnBytes.Fits N.form 1024 1024 3 (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ ∀ o', Alike o o' →
    (∃ y ∈ (fixed o' ((Model.static fun c => c.T - 1 : Model (onBytes N)).play Tri.corrupt fun _ => network N key task B W r)).support,
      let w := (asRead y.2).log
      Worded key B W y.1.1 y.1.2.1 ∧ Budget w ∧ key ∈ w.pub.1 ∧ r.share = holding Tri Unit N.level w.pub.1 key ∧
      (∃ σ ∈ y.1.2.2, fixed o' (((model N.form).valid w 4 ⟨r.share, r.msg, σ⟩).via N.oracle) = .pure True) ∧
      (∀ i run x u t rid n l, .step i run x (u, some (t, rid, n)) l ∈ w.events → t = tb key) ∧ Forked N.form w fun _ => 0) ∧
    ∃ y ∈ (fixed o' ((Model.static fun c => c.T - 1 : Model (onBytes N)).play Tri.corrupt fun _ => helping N key task B)).support, Budget (asRead y.2).log ∧
      ∀ j, ¬ y.2.log.Corrupt j ∧ if j ∈ (tb key).signers then y.1 j = .nothing else (∃ m, y.1 j = .octets m) ∧ ∃ a, (y.2.state j).2.procs 0 = some a ∧ Opened N key j a := by
  let j₀ : Sit := ⟨0, by decide⟩
  obtain ⟨key, l, ⟨w, s⟩, cy, home, -, len, no, st₀, m, sh', line⟩ := Sessions.keys MoulinHelped.ByteMove.Two.trio_duo (by norm_num [ByteMove.Two.trio]) ⟨j₀, by decide⟩
  have shr (i : Sit) : share s.stored (tb key) i = some (curve 1 cy (Tri.point i)) := by
    obtain ⟨v, hv⟩ := sh' i (notMem_empty i)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hv, by simp⟩ : (s.stored.find? fun y => y.1 = i ∧ y.2.1 = key).isSome)
    have := List.find?_some hy
    obtain ⟨a, b⟩ := of_decide_eq_true this
    simp only [share, State.share, Task.parties, mem_univ, if_true, hy, Option.map_some]
    rw [line y (List.mem_of_find?_eq_some hy) b, a]
  obtain ⟨T, B, κ, p, A, q, ⟨-, -, pe, ee, p0, pd, early⟩, ⟨q0, el, late⟩, ends, hpk, hpA, him, zer⟩ :=
    ByteMove.Two.batch_two key home (fun j => curve 1 cy (Tri.point j)) fun _ => rfl
  set own : Sit → OutputShares := fun j => update (κ.out j (ownOf (tb key) T 0 B j)) .key (cut (2944, 1280) (curve 1 cy (Tri.point j))) with ho
  let x (j : Sit) : OutputShares := update (own j) .part (cut (11664, 96) (dep j))
  obtain ⟨f, k, Wv, V⟩ := four key x p (fun j => (update_of_ne (show Output.macKeys ≠ .part from nofun) ..).trans (zer j).1)
    (fun j => (update_of_ne (show Output.nonce 0 ≠ .part from nofun) ..).trans (zer j).2) fun j => update_self ..
  let zero : Bytes := List.ofFn (0 : Common.Dig)
  let N : Setting Tri Unit := ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive l : Sessions.Moves _ _), fun _ _ => 2, 0, numbered, fun _ => zero⟩
  let kept := s.stored.filter fun y => decide (y.2.1 = key) && decide (y.2.1.committee = 0)
  let pub : (types Tri Unit).Pub := (kept.map (·.2.1), ())
  let z : Request (types Tri Unit) := ⟨holding Tri Unit N.level pub.1 key, (tb key).signers, [], .attempts [0]⟩
  let parts : List Bytes := [text "moulin-h-1", [2], [4], zero, [3, 1, 2, 3], zero, [2, 1, 2], zero, text "sealed"]
  have ed : N.form.driver = (fun _ => ((), fun k => decide (k = key) && decide (k.committee = 0))) <$> drive l := Functor.map_map (f := Prog _ _) ..
  have mk : key ∈ pub.1 := by
    obtain ⟨v, hv⟩ := sh' j₀ (notMem_empty _)
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hv, by simp [home]⟩, rfl⟩
  have only' (k) (u : k ∈ pub.1) : k = key := by
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 u
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 (List.mem_filter.1 my).2).1
  have names (i) : (mine kept i).map (·.2.1) = pub.1 := by
    simp only [pub, mine, List.map_map]; refine List.map_congr_left fun y _ => ?_; dsimp only [Function.comp]; split_ifs <;> rfl
  have shares (i) : share (mine kept i) (tb key) i = some (curve 1 cy (Tri.point i)) := by
    rw [← shr i, Sessions.share_own]
    simp only [kept, share, State.share, List.find?_filter]
    congr 3; funext y
    by_cases u : y.1 = i <;> by_cases v : y.2.1 = key <;> simp [u, v, home]
  have adm (i) : Admits i (mine kept i) (tb key) := ⟨ByteMove.Two.Script.Kind.ok (.inr ⟨key, home, rfl⟩), rfl, mem_univ _, by rw [shares]; rfl⟩
  have named : N.task pub.1 parts = some (tb key) := by
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨key, mk, decide_eq_true rfl⟩ : (pub.1.find? (N.name · = zero)).isSome)
    cases only' k (List.mem_of_find?_eq_some e)
    have all : ((Tri.members 0).filter fun i => ([3, 1, 2, 3] : Bytes).tail.contains (.ofNat 256 (Tri.point i))) = univ := by
      rw [MoulinHelped.ByteMove.Two.trio_on0]; decide
    simp only [Setting.task, parts, e, show N.home = 0 from rfl, all, Option.bind_some]
    have sg : (([2, 1, 2] : Bytes).tail.map (·.val)).toFinset = {1, 2} := by decide
    rw [sg, if_pos ⟨trivial, by rw [show (univ : Finset Sit).sort (· ≤ ·) = List.finRange 3 from Fin.sort_univ 3]; decide +kernel, by
      rw [sort_insert (· ≤ ·) (by simp) (by simp), sort_singleton]; decide +kernel⟩]
    rfl
  have R := formats N key home
  obtain ⟨o, ho'⟩ := tabled N Chain.table T rfl (apart _ rfl rfl)
  have lift {c : Move Tri → Bool} {n} (h : Law.Calls c (drive l) n) : Law.Calls c N.form.driver n := ed ▸ Law.calls_map.2 h
  have calls (c : Move Tri → Bool) : Law.Calls c N.form.driver 1024 := lift (Law.calls_mono (drive_calls c l) (List.countP_le_length.trans len))
  have fits : Sealed.OnBytes.Fits N.form 1024 1024 3 (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) := ⟨ByteMove.Two.trio_ok, ⟨lift (no ▸ drive_calls startsBatch l), calls _, calls _,
      lift (Law.calls_mono (n := l.countP Sessions.opensRun) (by convert drive_calls Sessions.opensRun l using 2; rename_i x; cases x <;> rfl) st₀),
      by norm_num [ByteMove.Two.trio], by norm_num [ByteMove.Two.trio], by norm_num [ByteMove.Two.trio]⟩,
    ⟨by norm_num [ByteMove.Two.trio], by norm_num [ByteMove.Two.trio], by norm_num [ByteMove.Two.trio], by norm_num [Sealed.OnBytes.moves]⟩, by norm_num [Sealed.OnBytes.own, ByteMove.Two.trio]⟩
  refine ⟨N, o, key, encode parts, B, Wv, z, ⟨rfl, rfl, fun _ => List.length_ofFn, home, by decide +kernel, rfl⟩, ⟨apart _ rfl rfl, fun l s v i =>
    (fixed_eval o (by show NoDraw ((N.input _).elim _ _); cases N.input _ <;> exact fun _ => trivial)).trans
      (congrArg PMF.pure ((ho' o ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩).2.2.cover ..))⟩, fits, fun o' al => ?_⟩
  obtain ⟨ora, hz, Q⟩ := ho' o' al
  let c₀ : Config (onBytes N) := ⟨⟨pub, []⟩, fun i => ((mine kept i, fun _ => 0, 0), {}), ()⟩
  let a₀ : Proc Tri := { t := tb key, source := (2 ^ 65, 0), nonce := 0, parts := parts }
  have at₀ : At c₀ (mine kept) [] (tb key) fun _ => none := ⟨fun _ => ⟨rfl, rfl, rfl⟩, nofun, fun _ _ => ⟨List.nodup_nil, nofun⟩⟩
  obtain ⟨c₁, e₁, p₁, at₁⟩ := at₀.round (o := o') (ar' := []) (a' := some ∘ fun _ => a₀) 0 (fun _ => .inr (.open 0 (encode parts) 0 0)) (fun _ => (.nonce 0, none))
    (fun _ => { procs := update (fun _ => none) 0 (some a₀) }) (fun i => by
      have dec : decodeParts (encode parts) = some parts := Byte.decode_encode _ (lt_of_lt_of_le (b := 2 ^ 10) (by decide +kernel) (Nat.pow_le_pow_right (by decide) (by decide)))
      have ord : orderAt o' c₀ i (.inr (.open 0 (encode parts) 0 0)) = .inr (.start 0 (tb key) (2 ^ 65, 0) parts) := by
        simp only [orderAt, Sum.elim_inr, eval_map, c₀, names, Setting.order, dec, Option.bind_some, named, Option.map_some, keyHash, hashIn, fn, eval_bind, eval_ask, eval_ret,
          eval_pure, hz]
        rw [if_pos ⟨rfl, rfl⟩, if_pos (show Task.slots _ = 0 from rfl), show ((0 : Fin (2 ^ 64)) : ℕ) + 2 ^ 64 * 2 = 2 ^ 65 by simp]
      rw [stepAt, ord, Desk.step, if_pos ⟨rfl, adm i, (congrArg (N.task · parts) (names i)).trans named⟩, eval_map]
      exact congrArg (fun u : Common.Dig => ((Word.nonce u, none), ({ procs := update (fun _ => none) 0 (some { a₀ with nonce := u }) } : Desk Tri Unit))) (Q.nonce _ _ _ (Nat.mod_lt _ (by norm_num))))
    nofun id (fun _ => ⟨rfl, update_self (β := fun _ => Option (Proc Tri)) 0 _ fun _ => none⟩) fun _ => .inl ⟨rfl, le_rfl⟩
  let St (n : ℕ) (j : Sit) (a : Proc Tri) : Prop := if n = 0 then a = a₀ else Stand key n a ∧
    if n ≤ 16 then Early key T j B pe n a.memory else if n ≤ 18 then Late (h := Chain.table) key j B own q (n - 17) a.memory else Ready key j x p a.memory
  have es (j) (n) (u : n < 17) := early n u j
  have step (n) (u : n < 19) (j a) (st : St n j a) : ∃ y b, fed N (table N o') j (mine kept j) [] a (.reply (replyBytes key (B n) n j)) = some (y, b) ∧
      ((n < 18 → ∃ u, printed j N.form (faceOf b.memory 0) y = .octets (zeros (if n = 0 then 0 else 144) ++ body (linkAt (tb key) (n + 1) j) (B (n + 1) j) u 0)) ∧
      (n = 18 → printed j N.form (faceOf b.memory 0) y = .octets (zeros 272 ++ if j ∈ (tb key).signers then [] else pack termForm help))) ∧ St (n + 1) j b ∧ b.t = tb key ∧ b.depth ≠ 0 := by
    have fin {b : Proc Tri} {k x} (a : Stand key (k + 1) b) (e : b.memory.batch = some x) : b.t = tb key ∧ b.depth ≠ 0 := ⟨a.task, by rw [depth_of a e]; omega⟩
    have es' (n) (u : n < 17) : ∃ (m : Outgoing Tri (PartyState Tri)) (k : _), pe n j = .send m k ∧ m.spread = false ∧
        (∀ o, ByteMove.Two.Has (tb key) T 0 B n j o → m.body o = B n j) ∧ (m.lists → listOf (tb key) (rd key n) (B n) j = (B n j).entry j) ∧
        ∀ r, ByteMove.Two.Fits (tb key) (rd key n) (B n) r → k r r.list = pe (n + 1) j := let ⟨m, k, a, b, c, d, e⟩ := es j n u; ⟨m, k, a, b, c, d.2.1, e⟩
    have ls (n) (u : n < 2) (s k) (e : q n j = .send s k) : s.body (own j) = B (17 + n) j ∧
        let got := if s.spread then handOf (tb key) (rd key (17 + n)) (B (17 + n)) j false else listOf (tb key) (rd key (17 + n)) (B (17 + n))
        (s.lists → got j = (B (17 + n) j).entry j) ∧ ∀ r, ByteMove.Two.Fits (tb key) (rd key (17 + n)) (B (17 + n)) r → (servedLog Chain.table (k r got)).2 = q (n + 1) j := by
      obtain ⟨_, _, e', a, b, c⟩ := late n u j
      cases e.symm.trans e'
      exact ⟨a, b.2.1, fun r f => congrArg (·.2) (c r f)⟩
    have shut {n f z} (h0 : n ≠ 0) (u : Holds key j n (B (n + 1) j) z) : ∃ u, printed j N.form f (.sealed z) =
        .octets (zeros (if n = 0 then 0 else 144) ++ body (linkAt (tb key) (n + 1) j) (B (n + 1) j) u 0) := let ⟨v, e⟩ := u; ⟨v, by rw [if_neg h0, ← e]; rfl⟩
    have sp (n) (u : n < 2) (i s k) (e : q n i = .send s k) : s.spread = decide (n = 0) ∧ s.echo = univ := by
      obtain ⟨s₀, k₀, e₀, a, nx⟩ := load_shape Chain.table key i κ.revealed
      have z : q 0 i = .send s₀ k₀ := by have := congrArg (·.2) (q0 i); dsimp only at this; rw [e₀] at this; exact this.symm
      interval_cases n
      · cases e.symm.trans z; cases e₀; exact ⟨a, rfl⟩
      · obtain ⟨_, _, e', -, -, c⟩ := late 0 (by decide) i
        cases z.symm.trans e'
        have v := (congrArg (·.2) (c (ByteMove.Two.heard (tb key) (rd key 17) (B 17) ν [] none) ⟨rfl, rfl, rfl, rfl, rfl⟩)).trans e
        refine ⟨nx _ _ _ _ v, ?_⟩
        exact load_echo e₀ v
    have tells (n) (u : n < 2) (i) : (B (17 + n) j).entry i = (if n = 0 then handOf (tb key) (rd key (17 + n)) (B (17 + n)) i false else listOf (tb key) (rd key (17 + n)) (B (17 + n))) j := by
      obtain ⟨s, k, e, -, b, -⟩ := late n u i
      have := b.2.2 j (by rw [← b.1, (sp n u i s k e).2]; exact mem_univ j)
      rw [(sp n u i s k e).1] at this
      simp only [decide_eq_true_eq] at this
      exact this
    by_cases n0 : n = 0
    · subst n0
      obtain rfl : a = a₀ := st
      obtain ⟨u', v', _, b, e, rfl, s₁, s₂⟩ := first_step (ar := []) Q R home (adm j) (p0 j) (fun n u => let ⟨m, k, a, _, c, _, e⟩ := es' n u; ⟨m, k, a, c, e⟩) (2 ^ 65, 0) parts
      exact ⟨_, b, e, ⟨fun _ => ⟨_, dealt_eq home s₂ u' v'⟩, nofun⟩, ⟨s₁, s₂⟩, fin s₁ s₂.facts.2.2.2.choose_spec⟩
    obtain ⟨s₁, s₂⟩ := (if_neg n0).mp st
    by_cases n16 : n < 16
    · obtain ⟨_, b, e, hw, s₃, s₄⟩ := early_step (l := mine kept j) (ar := []) Q R home es' s₁ ((if_pos n16.le).mp s₂) (by omega) n16
        (fun s k e m i => by
          obtain ⟨_, _, e₁, -, -, t₁, -⟩ := es j (n + 1) (by omega)
          obtain ⟨_, _, -, -, -, t₂, -⟩ := es i (n + 1) (by omega)
          cases e.symm.trans e₁
          exact t₂.2.2 j (t₁.1 ▸ m)) fun _ c => by
          let r (n : ℕ) := ByteMove.Two.heard (tb key) (rd key n) (B n) ν [] none
          have fits (n) : ByteMove.Two.Fits (tb key) (rd key n) (B n) (r n) := ⟨rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨_, k₀, a₀, -, -, -, n₀⟩ := es' 0 (by decide)
          obtain ⟨_, k₁, a₁, -, -, -, n₁⟩ := es' 1 (by decide)
          obtain ⟨_, k₂, a₂, -, -, -, n₂⟩ := es' 2 (by decide)
          obtain ⟨s₃, k₃, a₃, -, b₃, -⟩ := es' 3 (by decide)
          have go : ((tb key).plan.party (tb key) j).after [(r 0, (r 0).list), (r 1, (r 1).list), (r 2, (r 2).list)] = .send s₃ k₃ := by
            rw [← p0 j, a₀, PartySteps.after, n₀ _ (fits 0), a₁, PartySteps.after, n₁ _ (fits 1), a₂, PartySteps.after, n₂ _ (fits 2), PartySteps.after_nil, a₃]
          rw [← b₃ _ ⟨fun _ => rfl, fun _ => rfl⟩, seeds_shown go home]
          exact mem_range
      exact ⟨_, b, e, ⟨fun _ => shut n0 hw, fun u => by omega⟩, (if_neg (by omega)).mpr ⟨s₃, (if_pos (by omega)).mpr s₄⟩, fin s₃ s₄.facts.2.2.2.choose_spec⟩
    obtain rfl | rfl | rfl : n = 16 ∨ n = 17 ∨ n = 18 := by omega
    · obtain ⟨_, b, e, hw, s₃, s₄⟩ := commit_step (ar := []) (κ := fun _ => κ) (q := q) Q R home es' s₁ s₂ (pd j) (shares j) rfl (congrArg (·.2) (q0 j))
        (fun s k e => (ls 0 (by decide) s k e).1) fun i _ => tells 0 (by decide) i
      exact ⟨_, b, e, ⟨fun _ => shut n0 hw, nofun⟩, ⟨s₃, s₄⟩, fin s₃ s₄.choose_spec.choose_spec.choose_spec.choose_spec.1⟩
    · obtain ⟨s', k', e', -⟩ := late 1 (by decide) j
      obtain ⟨_, b, e, hw, s₃, s₄⟩ := (late_step (l := mine kept j) (ar := []) (n := 0) Q R home (by decide) s₁ s₂ fun s k e => (ls 0 (by decide) s k e).2).1 s' k' rfl e'
        (ls 1 (by decide) _ _ e').1 (tells 1 (by decide))
      exact ⟨_, b, e, ⟨fun _ => shut n0 hw, nofun⟩, ⟨s₃, s₄⟩, fin s₃ s₄.choose_spec.choose_spec.choose_spec.choose_spec.1⟩
    · obtain ⟨b, e, s₃, s₄⟩ := (late_step (l := mine kept j) (ar := []) (n := 1) Q R home (by decide) s₁ s₂ fun s k e => (ls 1 (by decide) s k e).2).2 _ (ends j)
      obtain ⟨z', b', e', hz', s₅, s₆⟩ := deposit_eq (N := N) Q R s₃ s₄ (zer j).1
      exact ⟨_, b', e.trans e', ⟨fun u => absurd u (by decide), fun _ => congrArg Word.octets hz'⟩, ⟨s₅, s₆⟩, fin s₅ s₆.choose_spec.choose_spec.1⟩
  have aged {n j} {b : Proc Tri} {k} (h0 : n ≠ 0) (u : St n j b) : St n j { b with age := k } :=
    (if_neg h0).mpr (let ⟨a, c⟩ := (if_neg h0).mp u; ⟨⟨a.1, a.2, a.3, a.4⟩, c⟩)
  obtain ⟨ws, c₂, e₂, -, ⟨p₂, a₂, at₂, s₂⟩, words⟩ := ran_rounds (o := o') (P := fun n c => c.log.pub = pub ∧ ∃ a, At c (mine kept) [] (tb key) (some ∘ a) ∧ ∀ j, St n j (a j))
    (U := fun n (w : Sit → Word Tri) => ∀ j, (n < 18 → ∃ u, w j = .octets (zeros (if n = 0 then 0 else 144) ++ body (linkAt (tb key) (n + 1) j) (B (n + 1) j) u 0)) ∧
      (n = 18 → w j = .octets (zeros 272 ++ if j ∈ (tb key).signers then [] else pack termForm help))) (f := fun n => toAll N 0 fun j => .inr (.feed 0 (.reply (replyBytes key (B n) n j)))) 0
    ⟨p₁, _, at₁, fun _ => rfl⟩ 19 fun n u c ⟨pc, a, at', st⟩ => by
      choose y b e kind st' hb using fun j => step n u j (a j) (st j)
      obtain ⟨c', r, pc', at''⟩ := at'.feed (o := o') _ y e hb
      exact ⟨_, c', r, kind, pc'.trans pc, _, at'', fun j => aged (Nat.succ_ne_zero _) (st' j)⟩
  obtain ⟨c₃, e₃, p₃, at₃⟩ := at₂.round (o := o') (ar' := [z]) (a' := some ∘ a₂) 1 (fun _ => .inl (.sign z)) (fun _ => (.nothing, none))
    (fun i => { (c₂.state i).2 with armed := z :: (c₂.state i).2.armed }) (fun _ => rfl) (fun _ _ u => by cases u; exact ⟨rfl, nofun, _, rfl⟩) (fun _ => nofun)
    (fun i => ⟨by rw [(at₂.state i).2.1], (at₂.state i).2.2⟩) fun _ => .inl ⟨rfl, le_rfl⟩
  have st₂ (j) : Stand key 19 (a₂ j) := (s₂ j).1
  have rd₂ (j) : Ready key j x p (a₂ j).memory := (s₂ j).2
  have no₂ (j) : (a₂ j).memory.phases 1 = none := let ⟨_, _, _, _, u, _⟩ := rd₂ j; u
  let said (n : ℕ) (w : Sit → Word Tri) := ∀ j, w j = if j ∈ (tb key).signers then .octets (body (phaseAt (tb key) n j) (Wv n j) [] 0) else .nothing
  have out {n j} {b : Proc Tri} (u : n < 4) (F : Flies key j (x j) (f n j) (k n j) n b) :
      printed j N.form (faceOf b.memory 1) (.summed (told key j (x j) (f n j))) = .octets (body (phaseAt (tb key) n j) (Wv n j) [] 0) :=
    congrArg Word.octets ((R.clear _ n _ j (F.phased (V.live n u j)) u).trans (by rw [V.word n j]))
  have : Nonempty (Proc Tri) := ⟨a₀⟩
  choose! b₄ e₄ w₄ using fun j (v : j ∈ (tb key).signers) => fast_step (N := N) (l := mine kept j) (ar := [z]) Q v (st₂ j) (rd₂ j) hpk him (by rw [names]; exact .head _) (V.first j)
  obtain ⟨c₄, r₄, p₄, at₄⟩ := at₃.feedSome (o := o') (tb key).signers _ _ e₄ (fun j v => (helper_refuses v (st₂ j) (no₂ j)).1) (fun j v => ⟨(w₄ j v).1, (w₄ j v).2.2.1⟩) nofun
  generalize hv₀ : (fun i => if i ∈ (tb key).signers then _ else Word.nothing) = v₀ at r₄
  have sd₀ : said 0 v₀ := fun j => by rw [← hv₀]; exact ite_congr rfl (fun v => out (by decide) (w₄ j v)) fun _ => rfl
  obtain ⟨vs, c₅, e₅, len, ⟨p₅, a₅, at₅, -⟩, sd⟩ := ran_rounds (o := o') (P := fun n c => c.log.pub = pub ∧ ∃ a, At c (mine kept) [z] (tb key) (some ∘ a) ∧
      ∀ j, (j ∈ (tb key).signers → Flies key j (x j) (f n j) (k n j) n (a j)) ∧ (j ∉ (tb key).signers → a j = a₂ j))
    (U := fun n w => said (n + 1) w) (f := fun n => toAll N 0 fun j => .inr (.feed 0 (.online 0 (framed (tb key) (bf key n) (Wv n) j)))) 0
    ⟨p₄.trans (p₃.trans p₂), _, at₄, fun j => ⟨fun v => by rw [if_pos v]; exact (w₄ j v).aged _, fun v => if_neg v⟩⟩ 3 fun n u c ⟨pc, a, at', st⟩ => by
      choose! b e st' using fun j (v : j ∈ (tb key).signers) => sum_step (N := N) (l := mine kept j) (ar := [z]) (W := Wv n) Q R v ((st j).1 v) u (V.live n (by omega) j)
        (V.size n u j) (V.more n u j) rfl (V.next n u j) (V.verdict n u j v)
      obtain ⟨c', r, pc', at''⟩ := at'.feedSome (o := o') (tb key).signers _ _ e (fun j v => by rw [(st j).2 v]; exact (helper_refuses v (st₂ j) (no₂ j)).2 _)
        (fun j v => ⟨(st' j v).1, (st' j v).2.2.1⟩) fun j _ _ u => by
          cases u
          by_cases v : j ∈ (tb key).signers
          · exact .inl (by rw [((st j).1 v).2.2.2.2.1]; rfl)
          · exact .inr (by rw [(st j).2 v]; exact no₂ j)
      exact ⟨_, c', r, fun j => ite_congr rfl (fun v => out (by omega) (st' j v)) fun _ => rfl, pc'.trans pc, _, at'',
        fun j => ⟨fun v => by rw [if_pos v]; exact (st' j v).aged _, fun v => (if_neg v).trans ((st j).2 v)⟩⟩
  let σ := Correct.assemble (key.pk 0) (enc' 14 0) ⟨least (tb key).row 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (Correct.offset (least (tb key).row 0 (enc' 14 0) 0))
  have last (i) (v : i ∈ (tb key).signers) : vs.getD 2 0 i = .octets (pack [(false, 1280)] (Wv 3 i).sum) := by rw [sd 2 (by decide) i, if_pos v, R.fourth _ _ v]
  have fin : Hop.eval Chain.table (finish (tb key) key [] (ws.getD 18 0) v₀ (vs.getD 2 0)) = some σ := by
    have y₁ : ∑ i ∈ (tb key).signers, unpack [(true, 1536)] (v₀ i).bytes = 0 :=
      (sum_congr rfl fun i v => by rw [sd₀ i, if_pos v, R.first' _ _ v, Word.bytes, Byte.unpack_pack]; rfl).trans V.one
    have y₄ : ∑ i ∈ (tb key).signers, unpack [(false, 1280)] (vs.getD 2 0 i).bytes +
        ∑ i ∈ (tb key).holders \ (tb key).signers, shutterOf (unpack termForm ((ws.getD 18 0 i).bytes.drop 272)) = 0 := by
      have one : (tb key).holders \ (tb key).signers = {⟨2, by decide⟩} := by rw [signers_eq]; show univ \ _ = _; decide
      rw [one, sum_singleton, (words 18 (by decide) _).2 rfl, if_neg (by rw [signers_eq]; decide), Word.bytes, List.drop_left' (show (zeros 272).length = 272 from List.length_replicate), Byte.unpack_pack,
        show cut (Form.span termForm) help = help from (cut_cut ..).trans rfl]
      exact (congrArg (· + _) (sum_congr rfl fun i v => by rw [last i v, Word.bytes, Byte.unpack_pack]; rfl)).trans V.four
    unfold finish
    simp only [eval_bind, eval_pure, y₁, y₄, steer_const Chain.table fun _ => rfl, Option.map_some]
    refine congrArg (fun v => some (Correct.assemble _ _ _ v)) (funext fun k => ?_)
    simp only [Pi.add_apply, Pi.zero_apply, Prod.fst_zero, ZMod.val_zero, Nat.cast_zero, zero_add]; rfl
  have all : ran o' (network N key (encode parts) B Wv z) c₀ = ((ws, v₀ :: vs, some σ), c₅) := by
    refine (ran_then o' e₁).trans ((ran_then o' e₂).trans ((ran_then o' e₃).trans ((ran_then o' r₄).trans ((ran_then o' e₅).trans ?_))))
    refine (ran_bind o' ..).trans ?_
    rw [ran_lift, show (fun z => o' (.inl z)) = Chain.table from funext ora]
    exact congrArg (fun y => ((ws, v₀ :: vs, y), c₅)) fin
  have pb : (asRead c₅).log.pub = pub := p₅
  have clean (i) : ¬ (asRead c₅).log.Corrupt i := fun w => let ⟨_, _, _, _, e, _⟩ := at₅.read _ w; nomatch e
  have hon (h c) : (model N.form).Honest (asRead c₅).log h c := ⟨⟨c, rfl, trivial⟩, fun ⟨i, _, v, _⟩ => clean i v⟩
  have stays {strict new} (a : (model N.form).Agreed (asRead c₅).log strict z.share new) : False := by
    obtain ⟨aux, a⟩ := a
    obtain ⟨c, i, -, run, _, _, m⟩ : ∃ c, (asRead c₅).log.Party c fun i => ∃ run, (asRead c₅).log.Started i run (.reshare z.share new aux) := by
      cases strict
      · exact let ⟨c, _, u⟩ := a; ⟨c, u⟩
      · by_contra v
        exact absurd (le_trans a (card_le_card (t := ∅) fun c m => (mem_filter.1 m).2.elim (fun u => (v ⟨c, u⟩).elim) fun u => (u (hon _ c)).elim)) (by show ¬ 2 ≤ 0; decide)
    obtain ⟨_, _, _, _, e, -, v⟩ := at₅.read _ m
    cases e
    obtain ⟨_, e⟩ := v _ rfl; cases e
  have prot (strict) : (model N.form).Protects (asRead c₅).log strict z.share := by
    refine ⟨.inl ⟨key, pb ▸ mk, by rw [pb]; rfl, fun k v _ => ?_⟩, fun h v => ?_⟩
    · rw [pb] at v ⊢
      rw [only' k v]; exact ⟨rfl, Nat.le_add_right ..⟩
    obtain rfl : h = z.share := by
      induction v with
      | first => rfl
      | next _ a ih => subst ih; exact (stays a).elim
    have e : {c ∈ z.share.com.parties | ¬ (model N.form).Honest (asRead c₅).log z.share c} = ∅ := filter_eq_empty_iff.2 fun c _ v => v (hon _ c)
    exact ⟨by rw [e]; show 0 < 2; decide, by rw [e]; exact Nat.zero_le _⟩
  have start {α} (p : Net N α) : ran o' p c₀ ∈ (fixed o' ((Model.static fun c => c.T - 1 : Model (onBytes N)).play Tri.corrupt fun _ => p)).support := by
    rw [Model.play, fixed_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨(pub, c₀.state, ()), ?_, by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; exact eval_mem o' _⟩
    show _ ∈ (fixed o' (Prog.via _ (_ >>= _))).support
    rw [Hop.via_bind, fixed_bind, Common.via_via, Sessions.fixed_through _ Chain.table o' fun z => by exact congrArg PMF.pure (ora z), ed, Sessions.serve_mapped, fixed_map]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  refine ⟨?_, ?_⟩
  swap
  · have : Nonempty (Message Tri) := ⟨{}⟩
    choose! b₆ t₆ a₆ e₆ w₆ using fun j (v : j ∈ univ \ (tb key).signers) => help_step (N := N) (l := mine kept j) Q (mem_sdiff.1 v).2 (st₂ j) (rd₂ j) hpk him
    obtain ⟨c₆, r₆, -, at₆⟩ := at₂.feedSome (o := o') (univ \ (tb key).signers) (fun _ => .sign 0 long) _ e₆
      (fun j v => signer_waits (not_not.1 fun u => v (mem_sdiff.2 ⟨mem_univ _, u⟩)) (st₂ j)) (fun j v => ⟨(w₆ j v).1, (w₆ j v).2.1⟩) nofun
    have all : ran o' (helping N key (encode parts) B) c₀ = _ := (ran_then o' e₁).trans ((ran_then o' e₂).trans r₆)
    refine ⟨_, all ▸ start _, at₆.budget (g := j₀) (by rw [signers_eq]; exact mem_insert_self ..), fun j => ⟨at₆.clean j, ?_⟩⟩
    split_ifs with v
    · exact if_neg fun u => (mem_sdiff.1 u).2 v
    · have u : j ∈ univ \ (tb key).signers := mem_sdiff.2 ⟨mem_univ _, v⟩
      exact ⟨⟨_, if_pos u⟩, _, (at₆.state j).2.2.trans (congrArg some (if_pos u)), w₆ j u⟩
  refine ⟨((ws, v₀ :: vs, some σ), c₅), all ▸ start _, ⟨fun n u j => (words n (by omega) j).1 u, ⟨help, fun j => (words 18 (by decide) j).2 rfl, help_shown, V.four⟩, fun n u j => ?_, fun j v u => ?_⟩,
    at₅.budget (g := j₀) (by rw [signers_eq]; exact mem_insert_self ..), pb ▸ mk, by rw [pb], ⟨σ, rfl, ?_⟩, fun _ _ _ _ _ _ _ _ m => ?_, fun _ _ _ _ _ rid _ _ _ => ?_⟩
  · rcases n with _ | n
    · exact sd₀ j
    · exact sd n (by omega) j
  · have e := Word.octets.inj ((last j v).symm.trans u)
    rw [show zeros 7040 = pack [(false, 1280)] 0 by rw [pack_zero, show Form.size [(false, 1280)] = 7040 by decide]] at e
    have := congrArg (unpack [(false, 1280)]) e
    rw [Byte.unpack_pack, Byte.unpack_pack] at this
    exact V.shown j v ((congrArg (fun y : Vals => (y 0).1) this).trans rfl)
  · have acc : fixed Chain.table (KeyOnly.accepts hash 55 (key.pk 0) [] σ) = .pure True := Witness.More.accepted_zero key _ [] _ fun _ => rfl
    show fixed o' (Prog.via _ ((Prog.via _ _ : Prog _ _ Prop) >>= _)) = _
    rw [Hop.via_bind, fixed_bind, Common.via_via, Sessions.fixed_through _ Chain.table o' fun z => by exact congrArg PMF.pure (ora z)]
    erw [acc]
    rw [PMF.pure_bind]
    exact congrArg PMF.pure (eq_true ⟨trivial, prot _⟩)
  · obtain ⟨_, _, _, _, e, u, -⟩ := at₅.read _ m
    cases e; exact u _ rfl
  · exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ u => u (at₅.line j rid).1)).le
end MoulinHelped.Sealed.OnBytes.Run
