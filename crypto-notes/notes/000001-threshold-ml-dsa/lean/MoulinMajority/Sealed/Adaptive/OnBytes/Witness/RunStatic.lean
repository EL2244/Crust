import MoulinMajority.Sealed.OnBytes.Witness.RunGame
import MoulinMajority.Sealed.OnBytes.Witness.RunFormats
import MoulinMajority.Sealed.OnBytes.Witness.RunTable
import MoulinMajority.Sealed.Witness.Forks
import MoulinMajority.Witness.Runs.LiarsHost2
import MoulinMajority.Witness.SigningOnBytes.Script
import MoulinMajority.Proof.ByteEncode
/-! # The run of the static game on bytes, turn by turn at each machine -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Run.Turns
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types holding share Shares mine drive startsBatch)
open MoulinMajority.ByteMove.Run (Tri Sit zeros handOf listOf)
open MoulinMajority.ByteMove.Run.Sign (wf)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More MoulinMajority.Linking.Mch Shared.Gauss Common.Hop
open Shared.Games Moulin.Proof
set_option exponentiation.threshold 2100
variable (N : Setting Tri Unit) (o : (z : Octet Tri) → Octet.Ans Tri z) (key : KeyInfo) (task : Bytes) (B W : ℕ → Sit → Message Tri)
  (r : Request (types Tri Unit)) (l : Sit → Shares Tri)

/-- The input of machine j in turn n. -/
def input (n : ℕ) (j : Sit) : Command (types Tri Unit) ⊕ Bid :=
  if n = 0 then .inr (.open 0 task 0 0) else if n ≤ 19 then .inr (.feed 0 (.reply
    (framed (tb key) ((tb key).rounds.getD (n - 1) []) (B (n - 1)) j ++ zeros (if n ≤ 2 then 0 else 48) ++ zeros 192)))
  else if n = 20 then .inl (.sign r) else if n = 21 then .inr (.feed 0 (.sign 0 (encode [zeros 64, counted [0], r.msg])))
  else .inr (.feed 0 (.online 0 (framed (tb key) ((onlineRounds (tb key) 1 1 1).getD (n - 22) []) (W (n - 22)) j)))
/-- The step of machine j with the processes d. Pair keys and hedges are 0. -/
def stepOf (j : Sit) (d : Desk Tri Unit) (x : Command (types Tri Unit) ⊕ Bid) : Said Tri × Desk Tri Unit :=
  stepAt o (⟨⟨([], ()), []⟩, fun i => ((l i, fun _ => 0, 0), d), ()⟩ : Config (onBytes N)) j x
/-- The processes of machine j before turn n. -/
def deskAt (j : Sit) : ℕ → Desk Tri Unit
  | 0 => {}
  | n + 1 => (stepOf N o l j (deskAt j n) (input key task B W r n j)).2
/-- What machine j says in turn n. -/
def saidAt (j : Sit) (n : ℕ) : Said Tri := (stepOf N o l j (deskAt N o key task B W r l j n) (input key task B W r n j)).1
def ageOf (d : Desk Tri Unit) : ℕ := (d.procs 0).elim 0 (·.age)
/-- The numbers of the steps rise, the process is inside the batch or the phase, the words are the bodies of the values, and the responses give a valid signature. -/
structure Runs : Prop where
  marks : ∀ n < 27, ∀ j, let d := deskAt N o key task B W r l j
    ageOf (d n) ≤ ageOf (d (n + 1)) ∧ ∀ z ∈ (saidAt N o key task B W r l j n).2, z.1 = tb key ∧ z.2.2 = ageOf (d n) ∧ ageOf (d n) < ageOf (d (n + 1))
  inside : ∀ n, 1 ≤ n → n < 27 → ∀ j, ∃ a ∈ (deskAt N o key task B W r l j n).procs 0, a.live ∧ (n ≤ 19 → a.depth + 1 = n ∧ (2 ≤ n → a.waits)) ∧
    (20 ≤ n → n ≤ 21 → ready a.memory) ∧ (22 ≤ n → ∃ b ∈ a.memory.phases 1, b.wait.isSome ∧ (faceAt b).echo ≠ ∅)
  batch : ∀ k < 18, ∀ j, ∃ u, (saidAt N o key task B W r l j (k + 1)).1 =
    .octets (zeros (if k = 0 then 0 else 144) ++ body (linkAt (tb key) (k + 1) j) (B (k + 1) j) u 0)
  phase : ∀ k < 6, ∀ j, (saidAt N o key task B W r l j (k + 21)).1 = .octets (body (phaseAt (tb key) k j) (W k j) [] 0)
  signed : ∃ σ, eval fineTable (finish (tb key) key r.msg (fun j => (saidAt N o key task B W r l j 22).1) fun j => (saidAt N o key task B W r l j 26).1) = some σ ∧
    fixed fineTable (KeyOnly.accepts hash 55 (key.pk (fineTable (.a key.rho))) r.msg σ) = .pure True
/-- The setting with the set-up xs that keeps the shares of one key. -/
def setting (xs : List (Move Tri)) (key : KeyInfo) (numbered : Bytes) : Setting Tri Unit :=
  ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive xs : Sessions.Moves _ _), fun _ _ => 3, 0, numbered, fun _ => List.ofFn (0 : Common.Dig)⟩
/-- The kept shares. -/
def kept (s : State Tri) (key : KeyInfo) : Shares Tri := s.stored.filter fun y => decide (y.2.1 = key) && decide (y.2.1.committee = 0)
variable {N o l} in
/-- Process 0 takes its bytes. -/
theorem feed_step {j} {d : Desk Tri Unit} {a b : Proc Tri} {y w} (p0 : d.procs 0 = some a) (e : fed N (table N o) j (l j) d.armed a y = some (w, b)) (deep : b.depth ≠ 0) :
    stepOf N o l j d (.inr (.feed 0 y)) = ((printed j N.form (faceOf b.memory y.slot) w, some (b.t, b.rid, a.age)),
      { d with procs := update d.procs 0 (some { b with age := a.age + 1 }) }) := by
  unfold fed asks at e
  rw [stepOf, stepAt, show orderAt o _ j (.inr (.feed 0 y)) = .inr (.feed 0 y) from rfl]
  simp only [Desk.step, Desk.give, p0, Option.elim_some, eval_bind, e, eval_pure, if_neg deep, Desk.face, update_self]
section
variable {N o key task B W r l} {n : ℕ} {j : Sit}
theorem turn_eq {y d} (e : stepOf N o l j (deskAt N o key task B W r l j n) (input key task B W r n j) = (y, d)) :
    saidAt N o key task B W r l j n = y ∧ deskAt N o key task B W r l j (n + 1) = d := ⟨congrArg (·.1) e, congrArg (·.2) e⟩
theorem desk_zero : deskAt N o key task B W r l j 0 = {} := rfl
theorem input_zero : input key task B W r 0 j = .inr (.open 0 task 0 0) := rfl
theorem input_reply (h : n < 19) : input key task B W r (n + 1) j = .inr (.feed 0 (.reply (replyBytes key (B n) n j))) := by
  simp only [input, if_neg (Nat.succ_ne_zero n), if_pos (show n + 1 ≤ 19 from h), Nat.add_sub_cancel, show n + 1 ≤ 2 ↔ n ≤ 1 by omega]; rfl
theorem input_sign : input key task B W r 21 j = .inr (.feed 0 (.sign 0 (encode [zeros 64, counted [0], r.msg]))) := rfl
theorem input_online : input key task B W r (n + 22) j = .inr (.feed 0 (.online 0 (framed (tb key) (wf (tb key) n) (W n) j))) := by
  rw [input, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]; rfl
variable (N o key task B W r l n j) in
/-- The number of the step is the age of the process, and the age rises. -/
def Marked : Prop := let d := deskAt N o key task B W r l j
  ageOf (d n) ≤ ageOf (d (n + 1)) ∧ ∀ z ∈ (saidAt N o key task B W r l j n).2, z.1 = tb key ∧ z.2.2 = ageOf (d n) ∧ ageOf (d n) < ageOf (d (n + 1))
theorem feeds {a b y w ar} (p0 : (deskAt N o key task B W r l j n).procs 0 = some a) (arm : (deskAt N o key task B W r l j n).armed = ar)
    (ex : input key task B W r n j = .inr (.feed 0 y)) (e : fed N (table N o) j (l j) ar a y = some (w, b)) (hb : b.t = tb key ∧ b.depth ≠ 0) :
    (deskAt N o key task B W r l j (n + 1)).procs 0 = some { b with age := a.age + 1 } ∧ (deskAt N o key task B W r l j (n + 1)).armed = ar ∧
      Marked N o key task B W r l n j ∧ (saidAt N o key task B W r l j n).1 = printed j N.form (faceOf b.memory y.slot) w := by
  subst arm
  obtain ⟨e₂, e₁⟩ := turn_eq (ex ▸ feed_step p0 e hb.2)
  have p1 : (deskAt N o key task B W r l j (n + 1)).procs 0 = some { b with age := a.age + 1 } := by rw [e₁]; simp
  refine ⟨p1, by rw [e₁], ⟨by simp [ageOf, p0, p1], fun y u => ?_⟩, by rw [e₂]⟩
  rw [e₂] at u
  cases u
  exact ⟨hb.1, by simp [ageOf, p0], by simp [ageOf, p0, p1]⟩
theorem input_approval : input key task B W r 20 j = .inl (.sign r) := rfl
theorem approves (ex : input key task B W r n j = .inl (.sign r)) : (deskAt N o key task B W r l j (n + 1)).procs = (deskAt N o key task B W r l j n).procs ∧
    (deskAt N o key task B W r l j (n + 1)).armed = r :: (deskAt N o key task B W r l j n).armed ∧ Marked N o key task B W r l n j := by
  have e (d) : stepOf N o l j d (.inl (.sign r)) = ((.nothing, none), { d with armed := r :: d.armed }) := rfl
  obtain ⟨e₂, e₁⟩ := turn_eq (ex ▸ e (deskAt N o key task B W r l j n))
  exact ⟨by rw [e₁], by rw [e₁], by rw [e₁]; exact le_rfl, by rw [e₂]; nofun⟩
end
section
variable {N}
theorem load_echo {h key j told s k r v s' k'} (e : (some <$> openMaskedKey (tb key) j key 0 told : PostCommit Tri _) = .send s k)
    (u : (servedLog h (k r v)).2 = .send s' k') : s'.echo = univ := by
  cases e
  change (servedLog h (PartySteps.bind (PartySteps.bind (PartySteps.bind (fitted (tb key).parties (tb key).f v) _) _) _)).2 = _ at u
  rcases c : fit Tri.point (tb key).parties (tb key).f v with _ | y <;> rw [fitted, c] at u <;> cases u
  rfl
theorem dealt_eq {key T j B p} {m : Sessions.Memory Tri} (home : key.committee = 0) (E : Early key T j B p 1 m) (u v) : printed j N.form (faceOf m 0) (.deal (B 1 j) u v) =
    .octets (zeros 0 ++ body (linkAt (tb key) 1 j) (B 1 j) ((u ++ v).flatMap List.ofFn) 0) := by
  obtain ⟨x, s, k, em, -, xt, len, bare, -, -, -, -, hl, -⟩ := E
  have fc : faceOf m 0 = ⟨tb key, x.transcript.past, s.step, s.echo, s.lists, s.spread⟩ := by simp only [em, faceOf, faceAt, hl, xt, if_true]
  have lf : (linkOf (faceOf m 0) j).fields = rd key 1 := by
    rw [(linkOf_batch (by rw [fc]; exact fun r u => (bare r u).1) j).1, fc]; dsimp only; rw [len]; rfl
  have lt : (linkOf (faceOf m 0) j).task = tb key := by rw [linkOf_task, fc]
  show Word.octets (body (linkOf (faceOf m 0) j) _ _ 0) = .octets (body _ _ _ _)
  rw [body_congr (tags := 0) (l' := linkAt (tb key) 1 j) (lt.trans (link_at key 1 j).1.symm) (linkOf_party ..) (lf.trans (link_at key 1 j).2.symm) _ _ (fun _ _ => rfl)
    (by rw [lf, lt, linkOf_party]; exact (round_facts home j 1 (by decide)).1)]
end
attribute [local irreducible] pickOffset least deskAt saidAt input
theorem course (numbered : Bytes) (apart : ∀ N : Setting Tri Unit, N.home = 0 → N.committee = numbered → N.Apart) :
    ∃ (key : KeyInfo) (xs : List (Move Tri)) (w : World Tri) (s : State Tri) (task : Bytes) (B W : ℕ → Sit → Message Tri) (o : _),
      key.committee = 0 ∧ task.length < 2 ^ 10 ∧ xs.countP startsBatch = 0 ∧ ((), w, s) ∈ (fixed fineTable ((drive xs).serve Sessions.core GameState.init)).support ∧
      (∀ j, ∃ v, (j, key, v) ∈ s.stored) ∧ ∀ o', Alike o o' → (∀ z, o' (.inl z) = fineTable z) ∧
        Runs (setting xs key numbered) o' key task B W ⟨holding Tri Unit (fun _ _ => 3) ((kept s key).map (·.2.1)) key, univ, [], .attempts [0]⟩ (mine (kept s key)) := by
  obtain ⟨key, -, l, w, s, cy, home, hT0, -, hfit, no, m, c0, shr⟩ := Seen.keyed fineTable fun _ _ _ _ => rfl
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
  let N : Setting Tri Unit := setting l key numbered
  let kept := kept s key
  let pub : (types Tri Unit).Pub := (kept.map (·.2.1), ())
  let z : Request (types Tri Unit) := ⟨holding Tri Unit N.level pub.1 key, univ, [], .attempts [0]⟩
  let parts : List Bytes := [text "moulin-m-1", [2], [4], zero, [3, 1, 2, 3], zero, zero, text "sealed"]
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
    simp only [kept, Turns.kept, share, State.share, List.find?_filter]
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
  refine ⟨key, l, w, s, encode parts, S.B, V.B, o, home, by decide +kernel, no, m,
    fun j => hfit.2.2.1 j (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩), fun o' al => ?_⟩
  obtain ⟨ora, hz, Q⟩ := ho' o' al
  refine ⟨ora, ?_⟩
  show Runs N o' key (encode parts) S.B V.B z (mine kept)
  let a₀ : Proc Tri := { t := tb key, source := (2 ^ 65, 0), nonce := 0, parts := parts }
  have opens (i) : stepOf N o' (mine kept) i {} (.inr (.open 0 (encode parts) 0 0)) = ((.nonce 0, none), { procs := update (fun _ => none) 0 (some a₀) }) := by
    have dec : decodeParts (encode parts) = some parts := Byte.decode_encode _ (lt_of_lt_of_le (b := 2 ^ 10) (by decide +kernel) (Nat.pow_le_pow_right (by decide) (by decide)))
    have ord : orderAt o' (⟨⟨([], ()), []⟩, fun i => ((mine kept i, fun _ => 0, 0), {}), ()⟩ : Config (onBytes N)) i (.inr (.open 0 (encode parts) 0 0)) =
        .inr (.start 0 (tb key) (2 ^ 65, 0) parts) := by
      simp only [orderAt, Sum.elim_inr, eval_map, names, Setting.order, dec, Option.bind_some, named, Option.map_some, keyHash, hashIn, fn, eval_bind, eval_ask, eval_ret,
        eval_pure, hz]
      rw [if_pos ⟨rfl, rfl⟩, if_pos (show Task.slots _ = 0 from rfl), show ((0 : Fin (2 ^ 64)) : ℕ) + 2 ^ 64 * 2 = 2 ^ 65 by simp]
    rw [stepOf, stepAt, ord, Desk.step, if_pos ⟨rfl, adm i, (congrArg (N.task · parts) (names i)).trans named⟩, eval_map]
    exact congrArg (fun u : Common.Dig => ((Word.nonce u, none), ({ procs := update (fun _ => none) 0 (some { a₀ with nonce := u }) } : Desk Tri Unit))) (Q.nonce _ _ _ (Nat.mod_lt _ (by norm_num)))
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
  have wv {n j} {b : Proc Tri} (u : Wave j V n b) : b.t = tb key ∧ b.depth ≠ 0 := ⟨u.1, let ⟨_, _, _, _, _, _, e, _⟩ := u.2.2; by simp [Proc.depth, e]⟩
  let dk := deskAt N o' key (encode parts) S.B V.B z (mine kept)
  let sd := saidAt N o' key (encode parts) S.B V.B z (mine kept)
  let I (n : ℕ) (j : Sit) : Prop := ∃ a, (dk j n).procs 0 = some a ∧ (dk j n).armed = (if n ≤ 20 then [] else [z]) ∧
    if n ≤ 20 then St (n - 1) j a else if n = 21 then St 19 j a else Wave j V (n - 22) a
  let M := Marked N o' key (encode parts) S.B V.B z (mine kept)
  have first (j) : I 1 j ∧ M 0 j := by
    obtain ⟨e₂, e₁⟩ : sd j 0 = (.nonce 0, none) ∧ dk j 1 = { procs := update (fun _ => none) 0 (some a₀) } := turn_eq (by rw [desk_zero, input_zero]; exact opens j)
    exact ⟨⟨a₀, by rw [e₁]; simp, by rw [e₁]; rfl, rfl⟩, by rw [desk_zero]; exact Nat.zero_le _, fun y u => by rw [show saidAt .. = _ from e₂] at u; cases u⟩
  have turn (k) (u : k < 26) (j) (h : I (k + 1) j) : I (k + 2) j ∧ M (k + 1) j ∧
      (k < 18 → ∃ u, (sd j (k + 1)).1 = .octets (zeros (if k = 0 then 0 else 144) ++ body (linkAt (tb key) (k + 1) j) (S.B (k + 1) j) u 0)) ∧
      ∀ n, k = n + 20 → ∃ f tags, Phased key f n ∧ (sd j (k + 1)).1 = .octets (N.wire.clear f j (V.B n j) tags) ∧ (n < 5 → ∀ i ≠ j, tags i = 0) := by
    obtain ⟨a, p0, ar, st⟩ := h
    by_cases c : k < 19
    · rw [if_pos (by omega)] at ar st
      obtain ⟨y, b, e, kind, st', hb⟩ := step k c j a st
      obtain ⟨p1, ar', mk', sw⟩ := feeds p0 ar (input_reply c) e hb
      exact ⟨⟨_, p1, ar'.trans (if_pos (by omega)).symm, (if_pos (by omega)).mpr (aged (Nat.succ_ne_zero _) st')⟩, mk',
        fun v => let ⟨y, e⟩ := kind v; ⟨y, sw.trans e⟩, fun n v => by omega⟩
    by_cases c' : k = 19
    · subst c'
      obtain ⟨e₁, e₂, mk'⟩ := approves (N := N) (o := o') (key := key) (task := encode parts) (B := S.B) (W := V.B) (r := z) (l := mine kept) (j := j) input_approval
      exact ⟨⟨a, (congrFun e₁ 0).trans p0, e₂.trans (congrArg (z :: ·) ar), st⟩, mk', fun v => by omega, fun n v => by omega⟩
    rw [if_neg (by omega)] at ar st
    by_cases c'' : k = 20
    · subst c''
      obtain ⟨tags, b, e, wa, zt⟩ := sign_step (N := N) (l := mine kept j) (ar := [z]) V Q R home st.1 st.2 (hp j).2.2.1 (by simp) (by simp) (by rw [names]; exact .head _)
      obtain ⟨p1, ar', mk', sw⟩ := feeds p0 ar input_sign e (wv wa)
      refine ⟨⟨_, p1, ar', wa⟩, mk', fun v => by omega, fun n v => ?_⟩
      obtain rfl : n = 0 := by omega
      exact ⟨_, tags, wa.phased V (by decide), sw, fun _ => zt⟩
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 21 := ⟨k - 21, by omega⟩
    rw [if_neg (by omega), show n + 21 + 1 - 22 = n by omega] at st
    obtain ⟨tags, b, e, wa, zt⟩ := online_step (l := mine kept j) (ar := [z]) V Q R home st (by omega)
    obtain ⟨p1, ar', mk', sw⟩ := feeds (n := n + 22) p0 ar input_online e (wv wa)
    refine ⟨⟨_, p1, ar'.trans (if_neg (by omega)).symm, ?_⟩, mk', fun v => by omega, fun n' v => ?_⟩
    · rw [if_neg (by omega), if_neg (by omega), show n + 21 + 2 - 22 = n + 1 by omega]; exact wa
    · obtain rfl : n' = n + 1 := by omega
      exact ⟨_, tags, wa.phased V (by omega), sw, zt⟩
  have inv (j) : ∀ k ≤ 26, I (k + 1) j := fun k => by
    induction k with
    | zero => exact fun _ => (first j).1
    | succ k ih => exact fun u => (turn k u j (ih (by omega))).1
  have said (j n) (u : n < 6) : ∃ f tags, Phased key f n ∧ (sd j (n + 21)).1 = .octets (N.wire.clear f j (V.B n j) tags) ∧ (n < 5 → ∀ i ≠ j, tags i = 0) :=
    (turn (n + 20) (by omega) j (inv j _ (by omega))).2.2.2 n rfl
  let σ := Correct.assemble (key.pk 0) (enc' 14 0) ⟨least (tb key).row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩
    (Correct.offset (least (tb key).row 0 (enc' 14 0) 0))
  have fin : Hop.eval fineTable (finish (tb key) key [] (fun j => (sd j 22).1) fun j => (sd j 26).1) = some σ := by
    obtain ⟨d₂, z₂⟩ := fit_zero_some Tri.point (tb key).parties (tb key).f
    have o₂ : d₂ 0 = 0 := fit_zero_at _ _ trio_point_inj (fun a _ => trio_point_le a) _ (by rw [tb_f]; exact three) (fun _ _ => rfl) z₂
    have y₂ : (fit Tri.point (tb key).parties (tb key).f fun i => MoulinMajority.unpack [(true, 1536)] (sd i 22).1.bytes) = some d₂ := by
      rw [← z₂]; congr 1; funext i
      obtain ⟨f, tags, ph, e, -⟩ := said i 1 (by decide)
      rw [e, Word.bytes, R.second f _ i tags ph, (V.values i).1]; funext k; simp [cut]
    have six (i) : (sd i 26).1.bytes = MoulinMajority.pack [(true, 1280)] (zPoints (S.own i)) := by
      obtain ⟨f, tags, ph, e, -⟩ := said i 5 (by decide)
      rw [e, Word.bytes, R.sixth f _ i tags ph, (V.values i).2.2]
    have zl (j) (_ : j ∈ (tb key).parties) : MoulinMajority.unpack [(true, 1280)] (sd j 26).1.bytes =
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
  refine ⟨fun n u j => ?_, fun n u v j => ?_, fun k u j => (turn k (by omega) j (inv j k (by omega))).2.2.1 u, fun k u j => ?_, σ, fin,
    accepted_fine key hT0 _ [] _ fun _ => rfl⟩
  · rcases n with _ | n
    exacts [(first j).2, (turn n (by omega) j (inv j n (by omega))).2.1]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨a, p0, -, st⟩ := inv j k (by omega)
    refine ⟨a, p0, ?_⟩
    have rdy (st : St 19 j a) : a.live ∧ ready a.memory := let ⟨_, _, _, hp, _, _, _, res⟩ := st.2; ⟨st.1.live, by simp [ready, hp, res]⟩
    by_cases c : k ≤ 18
    · rw [if_pos (by omega), Nat.add_sub_cancel] at st
      by_cases k0 : k = 0
      · subst k0
        obtain rfl : a = a₀ := st
        exact ⟨rfl, fun _ => ⟨rfl, by omega⟩, by omega, by omega⟩
      obtain ⟨s₁, s₂⟩ := (if_neg k0).mp st
      refine ⟨s₁.live, fun _ => ?_, by omega, by omega⟩
      by_cases k16 : k ≤ 16
      · obtain ⟨wt, -, -, _, hb⟩ := Early.facts ((if_pos k16).mp s₂)
        exact ⟨by rw [depth_of s₁ hb], fun _ => wt⟩
      · obtain ⟨_, _, _, _, hb, hp, -, -, -, -, -, -, -, -, hw, -⟩ := (if_pos c).mp ((if_neg k16).mp s₂)
        exact ⟨by rw [depth_of s₁ hb], fun _ => by simp [Proc.waits, hp, hw]⟩
    by_cases c' : k ≤ 20
    · have : St 19 j a := by
        obtain rfl | rfl : k = 19 ∨ k = 20 := by omega
        exacts [st, st]
      exact ⟨(rdy this).1, by omega, fun _ _ => (rdy this).2, by omega⟩
    rw [if_neg (by omega), if_neg (by omega)] at st
    obtain ⟨-, lv, _, y, _, _, _, _, -, hp, -, -, -, -, -, -, e, hw, hl⟩ := st
    refine ⟨lv, by omega, by omega, fun _ => ⟨y, hp, by rw [hw]; rfl, ?_⟩⟩
    simp only [faceAt, hl, (wave_shape V (by omega) e).2.1 (by omega)]
    exact ne_empty_of_mem (mem_univ j)
  · obtain ⟨f, tags, ph, e, zt⟩ := said j k u
    exact e.trans (congrArg Word.octets (clear_eq ph (by omega) _ zt))
end MoulinMajority.Sealed.OnBytes.Run.Turns
