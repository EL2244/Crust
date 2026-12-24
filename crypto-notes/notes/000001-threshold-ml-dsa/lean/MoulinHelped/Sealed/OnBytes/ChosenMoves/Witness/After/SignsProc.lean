import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.SignsQuick
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.RunFormats
import MoulinHelped.Witness.Correct.Top
/-! # The process of the batch in the run after a move, step by step -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.RunSix.Later
open MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold MoulinMajority
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinHelped.ByteMove.Six (Tri Sit S1 tb commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinHelped.Witness (servedW servedLog EveryL)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Linking (Follows Shaped passAt)
variable {N : Setting Tri Unit} {key : KeyInfo} {g : (z : Oracle Tri) → Oracle.Ans Tri z} {h : Oracles} {T : Table Tri} {j : Sit} {l : Shares Tri}
  {a : Proc Tri} {n : ℕ} {β : Type} {B : ℕ → Sit → Message Tri} {ar : List (Request (types Tri Unit))}
open Shared.Gauss Common.Hop
open MoulinHelped.Fast.Witness (steer_const)
set_option exponentiation.threshold 2100

/-- The values of the batch and of the phase. -/
structure Sequel where
  (T : Table Tri) (B : ℕ → Sit → Message Tri) (κ : PrepResult Tri) (p : ReadyBatch) (pe : ℕ → Sit → PreCommit Tri (PrepResult Tri))
  (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (f : ℕ → Sit → Outgoing Tri OutputShares) (k : ℕ → Sit → Next Tri) (W : ℕ → Sit → Message Tri)
variable (key) (v : Sit → Vals) (U : Sequel)
def Sequel.own (j : Sit) : OutputShares := if j ∈ S1 then update (U.κ.out j (ownOf (tb key) U.T 0 U.B j)) .key (cut (2944, 1280) (v j)) else 0
def Sequel.x (j : Sit) : OutputShares := update (U.own key v j) .part (cut (11664, 128) (sgn j))
/-- The process after n replies of the batch. -/
def St (n : ℕ) (j : Sit) (a : Proc Tri) : Prop := if n = 0 then a = first key else Stand key n a ∧
  if n ≤ 16 then Early key U.T j U.B U.pe n a.memory else if n ≤ 18 then Late (h := Chain.table) key j U.B (U.own key v) U.q (n - 17) a.memory else Ready key j (U.x key v) U.p a.memory
/-- Each reply of the batch is taken, and the steps of the phase follow. -/
structure Sequel.Ok : Prop where
  step : ∀ (N : Setting Tri Unit) g, ∀ j ∈ S1, Valued g Chain.table j U.T → ∀ n < 19, ∀ l ar a, Admits j l (tb key) → share l (tb key) j = some (v j) → St key v U n j a →
    ∃ y b, fed N g j l ar a (.reply (replyBytes key (U.B n) n j)) = some (y, b) ∧ St key v U (n + 1) j b ∧ b.t = tb key ∧ b.depth ≠ 0
  (four : Four key (U.x key v) U.p U.f U.k U.W) (named : U.p.key = key) (image : U.p.image 0 ≠ none) (plain : ByteMove.Six.Plain U.T)
theorem sequel (values : ByteMove.Six.BatchValues) (forms : Formats) (home : key.committee = 1) {c : ℕ → Vals} (hc : ∀ j ∈ S1, v j = curve 1 c (Tri.point j)) :
    ∃ U : Sequel, U.Ok key v := by
  obtain ⟨T, B, κ, p, A, q, ⟨pl, -, pe, ee, p0, pd, early⟩, ⟨q0, el, late⟩, ends, hpk, hpA, him, zer⟩ := values key home v c hc
  set own : Sit → OutputShares := fun j => if j ∈ S1 then update (κ.out j (ownOf (tb key) T 0 B j)) .key (cut (2944, 1280) (v j)) else 0 with ho
  have zer' (j) : own j .macKeys = 0 ∧ own j (.nonce 0) = 0 := by
    by_cases m : j ∈ S1
    · rw [show own j = _ from if_pos m]; exact zer j m
    · rw [show own j = _ from if_neg m]; exact ⟨rfl, rfl⟩
  let x (j : Sit) : OutputShares := update (own j) .part (cut (11664, 128) (sgn j))
  obtain ⟨f, k, Wv, V⟩ := four key x p (fun j => (update_of_ne (show Output.macKeys ≠ .part from nofun) ..).trans (zer' j).1)
    (fun j => (update_of_ne (show Output.nonce 0 ≠ .part from nofun) ..).trans (zer' j).2) fun j => update_self ..
  refine ⟨⟨T, B, κ, p, pe, q, f, k, Wv⟩, fun N g j hj Q n u l ar a adm sh st => ?_, V, hpk, him, pl⟩
  have R := forms N key home
  have eo : own j = _ := if_pos hj
  dsimp only at Q ⊢
  have fin {b : Proc Tri} {k x} (a : Stand key (k + 1) b) (e : b.memory.batch = some x) : b.t = tb key ∧ b.depth ≠ 0 := ⟨a.task, by rw [depth_of a e]; omega⟩
  have es' (n) (u : n < 17) : ∃ (m : Outgoing Tri (PartyState Tri)) (k : _), pe n j = .send m k ∧ m.spread = false ∧
      (∀ o, ByteMove.Six.Has (tb key) T 0 B n j o → m.body o = B n j) ∧ (m.lists → listOf (tb key) (rd key n) (B n) j = (B n j).entry j) ∧
      ∀ r, ByteMove.Six.Fits (tb key) (rd key n) (B n) r → k r r.list = pe (n + 1) j := let ⟨m, k, a, b, c, d, e⟩ := early n u j hj; ⟨m, k, a, b, c, d.2.1, e⟩
  have ls (n) (u : n < 2) (s k) (e : q n j = .send s k) : s.body (own j) = B (17 + n) j ∧
      let got := if s.spread then handOf (tb key) (rd key (17 + n)) (B (17 + n)) j false else listOf (tb key) (rd key (17 + n)) (B (17 + n))
      (s.lists → got j = (B (17 + n) j).entry j) ∧ ∀ r, ByteMove.Six.Fits (tb key) (rd key (17 + n)) (B (17 + n)) r → (servedLog Chain.table (k r got)).2 = q (n + 1) j := by
    obtain ⟨_, _, e', a, b, c⟩ := late n u j hj
    cases e.symm.trans e'
    exact ⟨eo ▸ a, b.2.1, fun r f => congrArg (·.2) (c r f)⟩
  by_cases n0 : n = 0
  · subst n0
    obtain rfl : a = first key := st
    obtain ⟨u', v', _, b, e, rfl, s₁, s₂⟩ := first_step (ar := ar) Q hj R adm (p0 j) (fun n u => let ⟨m, k, a, _, c, _, e⟩ := es' n u; ⟨m, k, a, c, e⟩) (2 ^ 64 * 2, 0)
    exact ⟨_, b, e, ⟨s₁, s₂⟩, fin s₁ s₂.facts.2.2.2.choose_spec⟩
  obtain ⟨s₁, s₂⟩ := (if_neg n0).mp st
  by_cases n16 : n < 16
  · obtain ⟨_, b, e, s₃, s₄⟩ := early_step (l := l) (ar := ar) Q hj R es' s₁ ((if_pos n16.le).mp s₂) (by omega) n16
    exact ⟨_, b, e, (if_neg (by omega)).mpr ⟨s₃, (if_pos (by omega)).mpr s₄⟩, fin s₃ s₄.facts.2.2.2.choose_spec⟩
  obtain rfl | rfl | rfl : n = 16 ∨ n = 17 ∨ n = 18 := by omega
  · obtain ⟨_, b, e, s₃, s₄⟩ := commit_step (ar := ar) (κ := fun _ => κ) (q := q) (own := own) Q hj R es' s₁ s₂ (pd j hj) sh eo (congrArg (·.2) (q0 j hj))
      fun s k e => (ls 0 (by decide) s k e).1
    exact ⟨_, b, e, ⟨s₃, s₄⟩, fin s₃ s₄.choose_spec.choose_spec.choose_spec.choose_spec.1⟩
  · obtain ⟨s', k', e', -⟩ := late 1 (by decide) j hj
    obtain ⟨_, b, e, s₃, s₄⟩ := (late_step (l := l) (ar := ar) (n := 0) Q hj R (by decide) s₁ s₂ fun s k e => (ls 0 (by decide) s k e).2).1 s' k' rfl e'
      (ls 1 (by decide) _ _ e').1
    exact ⟨_, b, e, ⟨s₃, s₄⟩, fin s₃ s₄.choose_spec.choose_spec.choose_spec.choose_spec.1⟩
  · obtain ⟨b, e, s₃, s₄⟩ := (late_step (l := l) (ar := ar) (n := 1) Q hj R (by decide) s₁ s₂ fun s k e => (ls 1 (by decide) s k e).2).2 _ (ends j hj)
    obtain ⟨z', b', e', s₅, s₆⟩ := deposit_eq (N := N) Q hj s₃ s₄ (zer' j).1
    exact ⟨_, b', e.trans e', ⟨s₅, s₆⟩, fin s₅ s₆.choose_spec.choose_spec.1⟩
variable {key v U}
/-- The input of party j at step n under the identifier of the batch. -/
def Sequel.feed (U : Sequel) (key : KeyInfo) (n : ℕ) (j : Sit) : Feed := if n < 19 then .reply (replyBytes key (U.B n) n j) else if n = 19 then .sign 0 request else
  .online 0 (framed (tb key) (bf key (n - 20)) (U.W (n - 20)) j)
variable (key v U) in
/-- The process before step n. -/
def Before (n : ℕ) (j : Sit) (a : Proc Tri) : Prop := a.age = n ∧ if n ≤ 19 then St key v U n j a else Flies key j (U.x key v j) (U.f (n - 20) j) (U.k (n - 20) j) (n - 20) a
theorem St.aged {m} (h0 : n ≠ 0) (u : St key v U n j a) : St key v U n j { a with age := m } :=
  (if_neg h0).mpr (let ⟨a, c⟩ := (if_neg h0).mp u; ⟨⟨a.1, a.2, a.3, a.4⟩, c⟩)
/-- One step: the process takes the input, and no step fails. -/
theorem Before.step (forms : Formats) (ok : U.Ok key v) (home : key.committee = 1) (hj : j ∈ S1) (Q : Valued g Chain.table j U.T) (hn : n < 23) (adm : Admits j l (tb key))
    (sh : share l (tb key) j = some (v j))
    (hr : n = 19 → ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, [], .attempts [0]⟩ ∈ ar) (u : Before key v U n j a) :
    a.t = tb key ∧ (∀ w, a.falls j N.form (eval (asks g j) (a.reads j N.form l (U.feed key n j))) w = false) ∧
      ∃ y b, fed N g j l ar a (U.feed key n j) = some (y, b) ∧ b.t = tb key ∧ b.rid = two ∧ b.depth ≠ 0 ∧ a.age = n ∧ Before key v U (n + 1) j { b with age := a.age + 1 } ∧
        let w := printed j N.form (faceOf b.memory (U.feed key n j).slot) y
        (n = 19 → w = .octets (pack [(true, 1536)] (U.W 0 j).sum)) ∧ (n = 22 → w = .octets (pack [(false, 1280)] (U.W 3 j).sum)) := by
  have R := forms N key home
  have V := ok.four
  have m : j ∈ (tb key).signers := signers_eq key ▸ hj
  have out {n} {b : Proc Tri} (u : n < 4) (F : Flies key j (U.x key v j) (U.f n j) (U.k n j) n b) :
      printed j N.form (faceOf b.memory 1) (.summed (told key j (U.x key v j) (U.f n j))) = .octets (body (phaseAt (tb key) n j) (U.W n j) [] 0) :=
    congrArg Word.octets ((R.clear _ n _ j (F.1.phased (V.live n u j)) u).trans (by rw [V.word n j]))
  obtain ⟨ag, u⟩ := u
  unfold Sequel.feed
  by_cases c₁ : n < 19
  · have st := (if_pos c₁.le).mp u
    obtain ⟨y, b, e, st', ht, hd⟩ := ok.step N g j hj Q n c₁ l ar a adm sh st
    rw [if_pos c₁]
    refine ⟨?_, not_falls _ nofun, y, b, e, ht, ((if_neg (Nat.succ_ne_zero n)).mp st').1.rid, hd, ag, ⟨congrArg (· + 1) ag, (if_pos (by omega)).mpr (st'.aged (Nat.succ_ne_zero n))⟩,
      by omega, by omega⟩
    by_cases z : n = 0
    · rw [(if_pos z).mp st]; rfl
    · exact ((if_neg z).mp st).1.task
  rw [if_neg c₁]
  by_cases c₂ : n = 19
  · subst c₂
    have st := (if_pos le_rfl).mp u
    have s₁ : Stand key 19 a := st.1
    have s₂ : Ready key j (U.x key v) U.p a.memory := st.2
    rw [if_pos rfl]
    obtain ⟨b, e, F⟩ := fast_step (N := N) (l := l) (ar := ar) Q m s₁ s₂ ok.named ok.image (hr rfl) (V.first j)
    exact ⟨s₁.task, not_falls _ nofun, _, b, e, F.1.1, F.2.2, F.1.2.2.1, ag, ⟨congrArg (· + 1) ag, (if_neg (by decide)).mpr F⟩,
      fun _ => (out (by decide) F).trans (by rw [R.first' _ _ m]), nofun⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 20 := ⟨n - 20, by omega⟩
  rw [if_neg c₂, Nat.add_sub_cancel]
  have F := (if_neg (by omega)).mp u
  rw [Nat.add_sub_cancel] at F
  have lt : n < 3 := by omega
  obtain ⟨b, e, F'⟩ := sum_step (N := N) (l := l) (ar := ar) (W := U.W n) Q R m F lt (V.live n (by omega) j) (V.size n lt j) (V.more n lt j) rfl (V.next n lt j) (V.verdict n lt j m)
  refine ⟨F.1.1, not_falls _ fun _ _ z => by cases z; exact .inl (by rw [F.1.2.2.2.2.1]; rfl), _, b, e, F'.1.1, F'.2.2, F'.1.2.2.1, ag,
    ⟨congrArg (· + 1) ag, (if_neg (by omega)).mpr (by rw [show n + 20 + 1 - 20 = n + 1 by omega]; exact F')⟩, by omega, fun z => ?_⟩
  obtain rfl : n = 2 := by omega
  exact (out (by decide) F').trans (by rw [R.fourth _ _ m])
theorem feed_small (R : Reads N key) (n j) : Small (U.feed key n j) := by
  unfold Sequel.feed; split_ifs
  · have := R.small n (U.B n) j
    show (replyBytes key (U.B n) n j).length < _
    simp only [replyBytes, zeros, List.length_append, List.length_replicate]; split_ifs <;> omega
  · exact lt_of_lt_of_le (b := 2 ^ 10) (by decide +kernel) (Nat.pow_le_pow_right (by decide) (by decide))
  · exact (R.small' ..).trans (by norm_num)
theorem feed_whole (n j) : Whole (U.feed key n j) := fun k z e => by
  unfold Sequel.feed at e; split_ifs at e <;> cases e
  exact ⟨_, _, _, _, Byte.decode_encode _ (lt_of_lt_of_le (b := 2 ^ 10) (by decide +kernel) (Nat.pow_le_pow_right (by decide) (by decide)))⟩
attribute [local irreducible] pickOffset least
/-- The signature of the run. -/
def signature (key : KeyInfo) : Sig :=
  Correct.assemble (key.pk 0) (enc' 14 0) ⟨least (tb key).row 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (Correct.offset (least (tb key).row 0 (enc' 14 0) 0))
theorem valid (key : KeyInfo) (msg : Bytes) : fixed Chain.table (do KeyOnly.accepts hash 55 (key.pk (← call (Box.Ora.a key.rho))) msg (signature key)) = .pure True :=
  show fixed Chain.table (KeyOnly.accepts hash 55 (key.pk 0) msg (signature key)) = .pure True from Witness.More.accepted_zero key _ msg _ fun _ => rfl
theorem signed (ok : U.Ok key v) : eval Chain.table (Keys.Making.finish (tb key) key [] (fun _ => []) (fun i => pack [(true, 1536)] (U.W 0 i).sum) fun i => pack [(false, 1280)] (U.W 3 i).sum) =
    some (signature key) := by
  have y₁ : ∑ i ∈ (tb key).signers, unpack [(true, 1536)] (pack [(true, 1536)] (U.W 0 i).sum) = 0 := (sum_congr rfl fun i _ => by rw [Byte.unpack_pack]; rfl).trans ok.four.one
  have y₄ : ∑ i ∈ (tb key).signers, unpack [(false, 1280)] (pack [(false, 1280)] (U.W 3 i).sum) = 0 := (sum_congr rfl fun i _ => by rw [Byte.unpack_pack]; rfl).trans ok.four.four
  have no : (tb key).holders \ (tb key).signers = ∅ := by
    show S1 \ S1.filter (fun j => Tri.point j ∈ ({1, 2, 3} : Finset ℕ)) = ∅
    decide
  unfold Keys.Making.finish
  simp only [eval_bind, eval_pure, y₁, y₄, no, sum_empty, add_zero, steer_const Chain.table fun _ => rfl, Option.map_some]
  refine congrArg (fun v => some (Correct.assemble _ _ _ v)) (funext fun k => ?_)
  simp only [Pi.add_apply, Pi.zero_apply, Prod.fst_zero, ZMod.val_zero, Nat.cast_zero, zero_add]; rfl
theorem shown (ok : U.Ok key v) (m : j ∈ (tb key).signers) : pack [(false, 1280)] (U.W 3 j).sum ≠ List.replicate 7040 0 := fun e => by
  rw [show List.replicate 7040 0 = pack [(false, 1280)] 0 by rw [pack_zero, show Form.size [(false, 1280)] = 7040 by decide]; rfl] at e
  have := congrArg (unpack [(false, 1280)]) e
  rw [Byte.unpack_pack, Byte.unpack_pack] at this
  exact ok.four.shown j m ((congrArg (fun y : Vals => (y 0).1) this).trans rfl)
end MoulinHelped.Sealed.OnBytes.RunSix.Later
namespace MoulinHelped.Sealed.OnBytes.RunSix
open Common MoulinMajority MoulinHelped.Sealed.OnBytes.RunSix.Later
theorem procPart_of (values : ByteMove.Six.BatchValues) (forms : Formats) : ProcPart := fun key home v c hc => by
  obtain ⟨U, ok⟩ := sequel key v values forms home hc
  exact ⟨U.T, U.feed key, Before key v U, fun i => pack [(true, 1536)] (U.W 0 i).sum, fun i => pack [(false, 1280)] (U.W 3 i).sum, signature key, ok.plain,
    fun n j => ⟨feed_small (forms ⟨.ret ((), fun _ => false), fun _ _ => 0, 1, [], fun _ => []⟩ key home) n j, feed_whole n j⟩, fun _ => ⟨rfl, rfl⟩,
    fun N l ar γ n a j hj Q hn adm sh hr u => u.step forms ok home hj Q hn adm sh hr, signed ok, fun j m => shown ok (signers_eq key ▸ m), valid key⟩
end MoulinHelped.Sealed.OnBytes.RunSix
