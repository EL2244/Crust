import MoulinMajority.Sealed.OnBytes.Witness.RunGame
import MoulinMajority.Sealed.OnBytes.Witness.RunFormats
import MoulinMajority.Sealed.OnBytes.Witness.RunTable
import MoulinMajority.Sealed.OnBytes.Witness.Wins
import MoulinMajority.Witness.SigningOnBytes.Script
/-! # The run on bytes signs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinMajority.ByteMove.Run (Tri Sit commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinMajority.ByteMove.Run.Sign (wf Wv)
open MoulinMajority.Witness (tb servedW servedLog EveryL)
open MoulinMajority.Sealed.Seen (eval_mem eval_mapM eval_send eval_asked served_same)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More MoulinMajority.Linking.Mch Shared.Gauss Common.Hop
open MoulinMajority.Sessions (mine drive drive_calls startsBatch)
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
/-- The run, for any bytes y of the committee that keep keys apart, with names of 64 zeros. -/
theorem signs_at (numbered : Bytes) (apart : ∀ N : Setting Tri Unit, N.home = 0 → N.committee = numbered → N.Apart) :
    ∃ (N : Setting Tri Unit) (o : _) (key : KeyInfo) (task : Bytes) (B W : _) (r : Request (types Tri Unit)),
    (N.home = 0 ∧ N.committee = numbered ∧ (∀ k, (N.name k).length = 64) ∧ key.committee = 0 ∧ task.length < 2 ^ 10 ∧ r.msg = []) ∧ N.Apart ∧
    Law.Calls Sessions.startsBatch N.form.driver 0 ∧ ∀ o', Alike o o' →
    ∃ y ∈ (fixed o' ((Model.static fun c => c.T - 1 : Model (onBytes N)).play Tri.corrupt fun _ => network N key task B W r)).support,
      let w := (asRead y.2).log; let t : Task Tri := .batch univ key 4
      (∀ n < 18, ∀ j, ∃ u, y.1.1.getD n 0 j = .octets (zeros (if n = 0 then 0 else 144) ++ body (linkAt t (n + 1) j) (B (n + 1) j) u 0)) ∧
      (∀ n < 6, ∀ j, y.1.2.1.getD n 0 j = .octets (body (phaseAt t n j) (W n j) [] 0)) ∧ Budget w ∧ key ∈ w.pub.1 ∧ r.share = holding Tri Unit N.level w.pub.1 key ∧
      ∃ σ ∈ y.1.2.2, fixed o' (((model N.form).valid w 4 ⟨r.share, r.msg, σ⟩).via N.oracle) = .pure True := by
  obtain ⟨key, xs, l, w, s, cy, home, hT0, -, hfit, no, m, c0, shr⟩ := Seen.keyed fineTable fun _ _ _ _ => rfl
  obtain ⟨S, κ, p, x, hg, ht, hN, -, -, -, -, hκ, hfin, F, ho, -, -, ⟨K, hK, hu0, hn0, h0, hj⟩, -, hq0, hp⟩ :=
    ByteMove.Run.Sign.batch_run key (fun j => curve 1 cy (Tri.point j)) home fun _ => rfl
  obtain ⟨-, -, pe, ee, p0, pd, early⟩ : ByteMove.Run.Early' (tb key) S.T 0 S.B fun _ => κ := ht ▸ hκ ▸ F.early
  obtain ⟨q0, el, late⟩ : ByteMove.Run.Late' (tb key) fineTable S.B S.own (fun j => some <$> openMaskedKey (tb key) j key 0 κ.revealed) 2 S.A S.q := by
    have := F.late; rwa [ht, hg, hN] at this
  have ends (j) : S.q 2 j = .done (some (p j)) := by
    have := F.ends j; rw [hN, hfin] at this; exact this.elim id fun u => nomatch u.1
  rw [ht, hκ] at ho
  let K' (m : ℕ) : OutputShares := withKey (K m) (cy m)
  have onc (j) : ∀ x ∈ read4, S.own j x = curve 1 (K' · x) (Tri.point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hK j _ (.inl rfl), hK j _ (.inr (.inl rfl)), hK j _ (.inr (.inr rfl)), by rw [ho, update_self]; rfl]
  let j₀ : Sit := ⟨0, by decide⟩
  have three : 1 + 1 ≤ #(univ : Finset Sit) := by rw [Finset.card_fin]; simp [trio]
  have hgo : ∀ j, WaveGo fineTable (fun j => (0, S.own j)) p ⟨tb key, []⟩ [0] [] j := fun j =>
    wave_fits_fine (tb key) univ S.own p (fun j => muAt fineTable (p j) []) [] (fun _ => rfl) (subset_univ _) trio_point_inj (fun a _ => trio_point_le a)
      (by rw [tb_f]; exact three) (fun j => (hp j).2.1) (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j _ => by rw [tb_f]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [tb_f]; exact onc j _ (by simp [read4])) (fun j => (hp j).2.2.2 j₀)
      (fun j _ => by rw [tb_f]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) ((gv_at _ _ _ hu0 hn0 c0).trans h0) hj _ (fun _ => rfl) j
  obtain ⟨V⟩ := ByteMove.Run.Sign.wave_values (fun j => (0, S.own j)) p ⟨tb key, []⟩ [] (.inr ⟨key, home, rfl⟩) (fun j => (hp j).2.1) hq0 hgo
  let zero : Bytes := List.ofFn (0 : Common.Dig)
  let N : Setting Tri Unit := ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive l : Sessions.Moves _ _), fun _ _ => 3, 0, numbered, fun _ => zero⟩
  let kept := s.stored.filter fun y => decide (y.2.1 = key) && decide (y.2.1.committee = 0)
  let pub : (types Tri Unit).Pub := (kept.map (·.2.1), ())
  let z : Request (types Tri Unit) := ⟨holding Tri Unit N.level pub.1 key, univ, [], .attempts [0]⟩
  let parts : List Bytes := [text "moulin-m-1", [2], [4], zero, [3, 1, 2, 3], zero, zero, text "sealed"]
  have ed : N.form.driver = (fun _ => ((), fun k => decide (k = key) && decide (k.committee = 0))) <$> drive l := Functor.map_map (f := Prog _ _) ..
  have mk : key ∈ pub.1 := by
    obtain ⟨v, hv⟩ := hfit.2.2.1 j₀ (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hv, by simp [home]⟩, rfl⟩
  have only' (k) (u : k ∈ pub.1) : k = key := by
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 u
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 (List.mem_filter.1 my).2).1
  have names (i) : (mine kept i).map (·.2.1) = pub.1 := by
    simp only [pub, mine, List.map_map]; refine List.map_congr_left fun y _ => ?_; dsimp only [Function.comp]; split_ifs <;> rfl
  have shares (i) : share (mine kept i) (tb key) i = some (curve 1 cy (Tri.point i)) := by
    rw [← shr i, Sessions.share_mine]
    simp only [kept, share, State.share, List.find?_filter]
    congr 3; funext y
    by_cases u : y.1 = i <;> by_cases v : y.2.1 = key <;> simp [u, v, home]
  have adm (i) : Admits i (mine kept i) (tb key) := ⟨tb_ok key home, rfl, mem_univ _, by rw [shares]; rfl⟩
  have named : N.task pub.1 parts = some (tb key) := by
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨key, mk, decide_eq_true rfl⟩ : (pub.1.find? (N.name · = zero)).isSome)
    cases only' k (List.mem_of_find?_eq_some e)
    have all : ((Tri.members 0).filter fun i => ([3, 1, 2, 3] : Bytes).tail.contains (.ofNat 256 (Tri.point i))) = univ := by
      rw [trio_on_zero]; decide
    simp only [Setting.task, parts, e, show N.home = 0 from rfl, all, Option.bind_some]
    rw [if_pos ⟨trivial, by rw [show (univ : Finset Sit).sort (· ≤ ·) = List.finRange 3 from Fin.sort_univ 3]; decide +kernel⟩]
    rfl
  have R := formats N key home
  obtain ⟨o, ho'⟩ := tabled N fineTable S.T rfl (apart _ rfl rfl)
  refine ⟨N, o, key, encode parts, S.B, V.B, z, ⟨rfl, rfl, fun _ => List.length_ofFn, home, by decide +kernel, rfl⟩, apart _ rfl rfl, ed ▸ Law.calls_map.2 (no ▸ drive_calls startsBatch l), fun o' al => ?_⟩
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
    if n ≤ 16 then Early key S.T j S.B pe n a.memory else if n ≤ 18 then Late (h := fineTable) key j S.B S.own S.q (n - 17) a.memory else Ready key j S.own (p j) a.memory
  have es (j) (n) (u : n < 17) := early n u j
  have step (n) (u : n < 19) (j a) (st : St n j a) : ∃ y b, fed N (table N o') j (mine kept j) [] a (.reply (replyBytes key (S.B n) n j)) = some (y, b) ∧
      (n < 18 → ∃ u, printed j N.form (faceOf b.memory 0) y = .octets (zeros (if n = 0 then 0 else 144) ++ body (linkAt (tb key) (n + 1) j) (S.B (n + 1) j) u 0)) ∧ St (n + 1) j b ∧ b.t = tb key ∧ b.depth ≠ 0 := by
    have fin {b : Proc Tri} {k x} (a : Stand key (k + 1) b) (e : b.memory.batch = some x) : b.t = tb key ∧ b.depth ≠ 0 := ⟨a.task, by rw [depth_of a e]; omega⟩
    have es' (n) (u : n < 17) : ∃ (m : Outgoing Tri (PartyState Tri)) (k : _), pe n j = .send m k ∧ m.spread = false ∧
        (∀ o, ByteMove.Run.Has (tb key) S.T 0 S.B n j o → m.body o = S.B n j) ∧ (m.lists → listOf (tb key) (rd key n) (S.B n) j = (S.B n j).entry j) ∧
        ∀ r, ByteMove.Run.Fits (tb key) (rd key n) (S.B n) r → k r r.list = pe (n + 1) j := let ⟨m, k, a, b, c, d, e⟩ := es j n u; ⟨m, k, a, b, c, d.2.1, e⟩
    have ls (n) (u : n < 2) (s k) (e : S.q n j = .send s k) : s.body (S.own j) = S.B (17 + n) j ∧
        let got := if s.spread then handOf (tb key) (rd key (17 + n)) (S.B (17 + n)) j false else listOf (tb key) (rd key (17 + n)) (S.B (17 + n))
        (s.lists → got j = (S.B (17 + n) j).entry j) ∧ ∀ r, ByteMove.Run.Fits (tb key) (rd key (17 + n)) (S.B (17 + n)) r → (servedLog fineTable (k r got)).2 = S.q (n + 1) j := by
      obtain ⟨_, _, e', a, b, c⟩ := late n u j
      cases e.symm.trans e'
      exact ⟨a, b.2.1, fun r f => congrArg (·.2) (c r f)⟩
    have shut {n f z} (h0 : n ≠ 0) (u : Holds key j n (S.B (n + 1) j) z) : ∃ u, printed j N.form f (.sealed z) =
        .octets (zeros (if n = 0 then 0 else 144) ++ body (linkAt (tb key) (n + 1) j) (S.B (n + 1) j) u 0) := let ⟨v, e⟩ := u; ⟨v, by rw [if_neg h0, ← e]; rfl⟩
    have sp (n) (u : n < 2) (i s k) (e : S.q n i = .send s k) : s.spread = decide (n = 0) ∧ s.echo = univ := by
      obtain ⟨s₀, k₀, e₀, a, nx⟩ := load_shape fineTable key i κ.revealed
      have z : S.q 0 i = .send s₀ k₀ := by have := congrArg (·.2) (q0 i); dsimp only at this; rw [e₀] at this; exact this.symm
      interval_cases n
      · cases e.symm.trans z; cases e₀; exact ⟨a, rfl⟩
      · obtain ⟨_, _, e', -, -, c⟩ := late 0 (by decide) i
        cases z.symm.trans e'
        have v := (congrArg (·.2) (c (ByteMove.Run.heard (tb key) (rd key 17) (S.B 17) ν [] none) ⟨rfl, rfl, rfl, rfl, rfl⟩)).trans e
        refine ⟨nx _ _ _ _ v, ?_⟩
        exact load_echo e₀ v
    have tells (n) (u : n < 2) (i) : (S.B (17 + n) j).entry i = (if n = 0 then handOf (tb key) (rd key (17 + n)) (S.B (17 + n)) i false else listOf (tb key) (rd key (17 + n)) (S.B (17 + n))) j := by
      obtain ⟨s, k, e, -, b, -⟩ := late n u i
      have := b.2.2 j (by rw [← b.1, (sp n u i s k e).2]; exact mem_univ j)
      rw [(sp n u i s k e).1] at this
      simp only [decide_eq_true_eq] at this
      exact this
    by_cases n0 : n = 0
    · subst n0
      obtain rfl : a = a₀ := st
      obtain ⟨u', v', _, b, e, rfl, s₁, s₂⟩ := first_step (ar := []) Q R home (adm j) (p0 j) (fun n u => let ⟨m, k, a, _, c, _, e⟩ := es' n u; ⟨m, k, a, c, e⟩) (2 ^ 65, 0) parts
      exact ⟨_, b, e, fun _ => ⟨_, dealt_eq home s₂ u' v'⟩, ⟨s₁, s₂⟩, fin s₁ s₂.facts.2.2.2.choose_spec⟩
    obtain ⟨s₁, s₂⟩ := (if_neg n0).mp st
    by_cases n16 : n < 16
    · obtain ⟨_, b, e, hw, s₃, s₄⟩ := early_step (l := mine kept j) (ar := []) Q R home es' s₁ ((if_pos n16.le).mp s₂) (by omega) n16
        (fun s k e m i => by
          obtain ⟨_, _, e₁, -, -, t₁, -⟩ := es j (n + 1) (by omega)
          obtain ⟨_, _, -, -, -, t₂, -⟩ := es i (n + 1) (by omega)
          cases e.symm.trans e₁
          exact t₂.2.2 j (t₁.1 ▸ m)) fun _ c => by
          let r (n : ℕ) := ByteMove.Run.heard (tb key) (rd key n) (S.B n) ν [] none
          have fits (n) : ByteMove.Run.Fits (tb key) (rd key n) (S.B n) (r n) := ⟨rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨_, k₀, a₀, -, -, -, n₀⟩ := es' 0 (by decide)
          obtain ⟨_, k₁, a₁, -, -, -, n₁⟩ := es' 1 (by decide)
          obtain ⟨_, k₂, a₂, -, -, -, n₂⟩ := es' 2 (by decide)
          obtain ⟨s₃, k₃, a₃, -, b₃, -⟩ := es' 3 (by decide)
          have go : ((tb key).plan.party (tb key) j).after [(r 0, (r 0).list), (r 1, (r 1).list), (r 2, (r 2).list)] = .send s₃ k₃ := by
            rw [← p0 j, a₀, PartySteps.after, n₀ _ (fits 0), a₁, PartySteps.after, n₁ _ (fits 1), a₂, PartySteps.after, n₂ _ (fits 2), PartySteps.after_nil, a₃]
          rw [← b₃ _ ⟨fun _ => rfl, fun _ => rfl⟩, seeds_shown go home]
          exact mem_range
      exact ⟨_, b, e, fun _ => shut n0 hw, (if_neg (by omega)).mpr ⟨s₃, (if_pos (by omega)).mpr s₄⟩, fin s₃ s₄.facts.2.2.2.choose_spec⟩
    obtain rfl | rfl | rfl : n = 16 ∨ n = 17 ∨ n = 18 := by omega
    · obtain ⟨_, b, e, hw, s₃, s₄⟩ := commit_step (ar := []) (κ := fun _ => κ) (q := S.q) Q R home es' s₁ s₂ (pd j) (shares j) (ho j) (congrArg (·.2) (q0 j))
        (fun s k e => (ls 0 (by decide) s k e).1) fun i _ => tells 0 (by decide) i
      exact ⟨_, b, e, fun _ => shut n0 hw, ⟨s₃, s₄⟩, fin s₃ s₄.choose_spec.choose_spec.choose_spec.choose_spec.1⟩
    · obtain ⟨s', k', e', -⟩ := late 1 (by decide) j
      obtain ⟨_, b, e, hw, s₃, s₄⟩ := (late_step (l := mine kept j) (ar := []) (n := 0) Q R home (by decide) s₁ s₂ fun s k e => (ls 0 (by decide) s k e).2).1 s' k' rfl e'
        (ls 1 (by decide) _ _ e').1 (tells 1 (by decide))
      exact ⟨_, b, e, fun _ => shut n0 hw, ⟨s₃, s₄⟩, fin s₃ s₄.choose_spec.choose_spec.choose_spec.choose_spec.1⟩
    · obtain ⟨b, e, s₃, s₄⟩ := (late_step (l := mine kept j) (ar := []) (n := 1) Q R home (by decide) s₁ s₂ fun s k e => (ls 1 (by decide) s k e).2).2 _ (ends j)
      exact ⟨_, b, e, fun u => absurd u (by decide), ⟨s₃, s₄⟩, fin s₃ s₄.choose_spec.choose_spec.1⟩
  have aged {n j} {b : Proc Tri} {k} (h0 : n ≠ 0) (u : St n j b) : St n j { b with age := k } :=
    (if_neg h0).mpr (let ⟨a, c⟩ := (if_neg h0).mp u; ⟨⟨a.1, a.2, a.3, a.4⟩, c⟩)
  obtain ⟨ws, c₂, e₂, -, ⟨p₂, a₂, at₂, s₂⟩, words⟩ := ran_rounds (o := o') (P := fun n c => c.log.pub = pub ∧ ∃ a, At c (mine kept) [] (tb key) (some ∘ a) ∧ ∀ j, St n j (a j))
    (U := fun n (w : Sit → Word Tri) => n < 18 → ∀ j, ∃ u, w j = .octets (zeros (if n = 0 then 0 else 144) ++ body (linkAt (tb key) (n + 1) j) (S.B (n + 1) j) u 0)) (f := fun n => toAll N 0 fun j => .inr (.feed 0 (.reply (replyBytes key (S.B n) n j)))) 0
    ⟨p₁, _, at₁, fun _ => rfl⟩ 19 fun n u c ⟨pc, a, at', st⟩ => by
      choose y b e kind st' hb using fun j => step n u j (a j) (st j)
      obtain ⟨c', r, pc', at''⟩ := at'.feed (o := o') _ y e hb
      exact ⟨_, c', r, fun v j => kind j v, pc'.trans pc, _, at'', fun j => aged (Nat.succ_ne_zero _) (st' j)⟩
  obtain ⟨c₃, e₃, p₃, at₃⟩ := at₂.round (o := o') (ar' := [z]) (a' := some ∘ a₂) 1 (fun _ => .inl (.sign z)) (fun _ => (.nothing, none))
    (fun i => { (c₂.state i).2 with armed := z :: (c₂.state i).2.armed }) (fun _ => rfl) (fun _ _ u => by cases u; exact ⟨rfl, nofun, _, rfl⟩) (fun _ => nofun)
    (fun i => ⟨by rw [(at₂.state i).2.1], (at₂.state i).2.2⟩) fun _ => .inl ⟨rfl, le_rfl⟩
  have wv {n j} {b : Proc Tri} (u : Wave j V n b) : (b.t = tb key ∧ b.depth ≠ 0) ∧ ∀ k, Wave j V n { b with age := k } :=
    ⟨⟨u.1, let ⟨_, _, _, _, _, _, e, _⟩ := u.2.2; by simp [Proc.depth, e]⟩, fun _ => u⟩
  choose tg b₄ e₄ w₄ z₄ using fun j => sign_step (N := N) (l := mine kept j) (ar := [z]) V Q R home (s₂ j).1 (s₂ j).2 (hp j).2.2.1 (by simp) (by simp) (by rw [names]; exact .head _)
  obtain ⟨c₄, r₄, p₄, at₄⟩ := at₃.feed (o := o') _ _ e₄ fun j => (wv (w₄ j)).1
  obtain ⟨vs, c₅, e₅, -, ⟨p₅, a₅, at₅, -⟩, said⟩ := ran_rounds (o := o') (P := fun n c => c.log.pub = pub ∧ ∃ a, At c (mine kept) [z] (tb key) (some ∘ a) ∧ ∀ j, Wave j V n (a j))
    (U := fun n (w : Sit → Word Tri) => ∀ j, ∃ f tags, Phased key f (n + 1) ∧ w j = .octets (N.wire.clear f j (V.B (n + 1) j) tags) ∧ (n + 1 < 5 → ∀ i ≠ j, tags i = 0))
    (f := fun n => toAll N 0 fun j => .inr (.feed 0 (.online 0 (framed (tb key) (wf (tb key) n) (V.B n) j)))) 0
    ⟨p₄.trans (p₃.trans p₂), _, at₄, fun j => (wv (w₄ j)).2 _⟩ 5 fun n u c ⟨pc, a, at', st⟩ => by
      choose y b e st' zt using fun j => online_step (l := mine kept j) (ar := [z]) V Q R home (st j) u
      obtain ⟨c', r, pc', at''⟩ := at'.feed (o := o') _ _ e fun j => (wv (st' j)).1
      exact ⟨_, c', r, fun j => ⟨_, _, (st' j).phased V u, rfl, zt j⟩, pc'.trans pc, _, at'', fun j => (wv (st' j)).2 _⟩
  let σ := Correct.assemble (key.pk 0) (enc' 14 0) ⟨least (tb key).row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩
    (Correct.offset (least (tb key).row 0 (enc' 14 0) 0))
  have fin : Hop.eval fineTable (finish (tb key) key [] (vs.getD 0 0) (vs.getD 4 0)) = some σ := by
    obtain ⟨d₂, z₂⟩ := fit_zero_some Tri.point (tb key).parties (tb key).f
    have o₂ : d₂ 0 = 0 := fit_zero_at _ _ trio_point_inj (fun a _ => trio_point_le a) _ (by rw [tb_f]; exact three) (fun _ _ => rfl) z₂
    have y₂ : (fit Tri.point (tb key).parties (tb key).f fun i => MoulinMajority.unpack [(true, 1536)] (vs.getD 0 0 i).bytes) = some d₂ := by
      rw [← z₂]; congr 1; funext i
      obtain ⟨f, tags, ph, e, -⟩ := said 0 (by decide) i
      rw [e, Word.bytes, R.second f _ i tags ph, (V.values i).1]; funext k; simp [cut]
    have six (i) : (vs.getD 4 0 i).bytes = MoulinMajority.pack [(true, 1280)] (zPoints (S.own i)) := by
      obtain ⟨f, tags, ph, e, -⟩ := said 4 (by decide) i
      rw [e, Word.bytes, R.sixth f _ i tags ph, (V.values i).2.2]
    have zl (j) (_ : j ∈ (tb key).parties) : MoulinMajority.unpack [(true, 1280)] (vs.getD 4 0 j).bytes =
        curve (tb key).f (fun m => cut (Form.span [(true, 1280)]) (zPoints (K' m))) (Tri.point j) := by
      rw [six, Byte.unpack_pack, tb_f, lin_keep lin_zPoints z_reads (onc j)]
      funext k; simp only [cut, curve, Finset.sum_apply, Pi.smul_apply]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum] <;> split_ifs <;> simp
    obtain ⟨d₆, y₆⟩ := fit_of_curve zl
    have nx0 (k) : (K' 0 (.nonce 0) k).2 = 0 := by
      have e := fit_unique (x := Tri.point) (s := univ) trio_point_inj (fun a _ => trio_point_le a) (f := 1) three (l := fun _ => (0 : Vals))
        (c' := fun m => ofQ fun k => (K' m (.nonce 0) k).2) (fit_zero_some _ _ _).choose_spec (fun j _ => funext fun k => Prod.ext (by rw [vals_curve_fst]; simp [ofQ]) (by
          have := congrArg (fun v => (v k).2) (onc j (.nonce 0) (by simp [read4]))
          rw [vals_curve_snd] at this ⊢
          exact (hq0 j k).symm.trans this)) 0 (Nat.zero_le _)
      exact congrArg (fun v => (v k).2) (e.symm.trans (fit_zero_at Tri.point univ trio_point_inj (fun a _ => trio_point_le a) 1 three
        (fun _ _ => rfl) (fit_zero_some _ _ _).choose_spec))
    have o₆ : d₆ 0 = 0 := by
      rw [fit_unique trio_point_inj (fun a _ => trio_point_le a) (by rw [tb_f]; exact three) y₆ zl 0 (Nat.zero_le _), z_at _ nx0 c0]; funext k; simp [cut]
    unfold finish; dsimp only
    rw [if_pos ⟨fun i => by rw [six, Byte.pack_length]; rfl, by rw [y₂]; rfl, by rw [y₆]; rfl⟩, y₂, y₆]
    simp only [eval_bind, eval_pure, Option.getD_some, o₂, o₆, steer_fine fine_h, Option.map_some]
    exact congrArg (fun v => some (Correct.assemble _ _ _ v)) (zero_add _)
  let v₀ (i : Sit) := printed i N.form (faceOf (b₄ i).memory 1) (.clear (V.B 0 i) (tg i))
  have all : ran o' (network N key (encode parts) S.B V.B z) c₀ = ((ws, v₀ :: vs, some σ), c₅) := by
    refine (ran_then o' e₁).trans ((ran_then o' e₂).trans ((ran_then o' e₃).trans ((ran_then o' r₄).trans ((ran_then o' e₅).trans ?_))))
    refine (ran_bind o' ..).trans ?_
    rw [ran_lift, show (fun z => o' (.inl z)) = fineTable from funext ora]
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
        exact absurd (le_trans a (card_le_card (t := ∅) fun c m => (mem_filter.1 m).2.elim (fun u => (v ⟨c, u⟩).elim) fun u => (u (hon _ c)).elim)) (by show ¬ 3 ≤ 0; decide)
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
    exact ⟨by rw [e]; show 0 < 3; decide, by rw [e]; exact Nat.zero_le _⟩
  refine ⟨((ws, v₀ :: vs, some σ), c₅), ?_, fun n u => words n (by omega) u, fun n u j => ?_, at₅.budget (g := j₀) (mem_univ _), pb ▸ mk, by rw [pb], σ, rfl, ?_⟩
  · rw [← all, Model.play, fixed_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨(pub, c₀.state, ()), ?_, by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; exact eval_mem o' _⟩
    show _ ∈ (fixed o' (Prog.via _ (_ >>= _))).support
    rw [Hop.via_bind, fixed_bind, Common.via_via, fixed_via _ fineTable o' fun z => by exact congrArg PMF.pure (ora z), ed, Threshold.serve_map', fixed_map]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · rcases n with _ | n
    · exact congrArg Word.octets (clear_eq ((w₄ j).phased V (by decide)) (by decide) _ fun _ => z₄ j)
    · obtain ⟨f, tags, ph, e, zt⟩ := said n (by omega) j
      exact e.trans (congrArg Word.octets (clear_eq ph (by omega) _ zt))
  · have acc : fixed fineTable (KeyOnly.accepts hash 55 (key.pk 0) [] σ) = .pure True := accepted_fine key hT0 _ [] _ fun _ => rfl
    show fixed o' (Prog.via _ ((Prog.via _ _ : Prog _ _ Prop) >>= _)) = _
    rw [Hop.via_bind, fixed_bind, Common.via_via, fixed_via _ fineTable o' fun z => by exact congrArg PMF.pure (ora z)]
    erw [acc]
    rw [PMF.pure_bind]
    exact congrArg PMF.pure (eq_true ⟨trivial, prot _⟩)
theorem signs : Signs :=
  let ⟨y, apart⟩ := apart_bytes; let ⟨N, o, key, task, B, W, r, _, h⟩ := signs_at y fun N _ e => apart _ N (trio_ok 1) e; ⟨N, o, key, task, B, W, r, h⟩
end MoulinMajority.Sealed.OnBytes.Run
