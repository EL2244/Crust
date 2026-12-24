import MoulinHelped.Sealed.OnBytes.Keys.Witness.SignsQuick
import MoulinHelped.Sealed.OnBytes.Keys.Witness.SignsStatement
import MoulinHelped.Sealed.OnBytes.Witness.RunAll
/-! # The process of the batch in the run that signs, step by step -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Run.Later
open Classical Finset Function Common Common.Threshold MoulinMajority
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinHelped.ByteMove.Two (Tri Sit tb commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinHelped.Witness (servedW servedLog EveryL)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Linking (Follows Shaped passAt)
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen (Valued hashed one partsB)
variable {N : Setting Tri Unit} {key : KeyInfo} {g : (z : Oracle Tri) → Oracle.Ans Tri z} {h : Oracles} {T₀ T : Table Tri} {j : Sit} {l : Shares Tri}
  {a : Proc Tri} {n : ℕ} {β : Type} {B : ℕ → Sit → Message Tri} {ar : List (Request (types Tri Unit))}
open Shared.Gauss Common.Hop
open MoulinHelped.Fast.Witness (steer_const)
set_option exponentiation.threshold 2100

/-- The values of the batch and of the phase. -/
structure Sequel where
  (T : Table Tri) (B : ℕ → Sit → Message Tri) (κ : PrepResult Tri) (p : ReadyBatch) (pe : ℕ → Sit → PreCommit Tri (PrepResult Tri))
  (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (f : ℕ → Sit → Outgoing Tri OutputShares) (k : ℕ → Sit → Next Tri) (W : ℕ → Sit → Message Tri)
variable (key) (v : Sit → Vals) (U : Sequel)
def Sequel.own (j : Sit) : OutputShares := update (U.κ.out j (ownOf (tb key) U.T 0 U.B j)) .key (cut (2944, 1280) (v j))
def Sequel.x (j : Sit) : OutputShares := update (U.own key v j) .part (cut (11664, 96) (dep j))
def first : Proc Tri := { t := tb key, source := (2 ^ 64 * 2, 0), nonce := 0, parts := partsB }
/-- The process after n replies of the batch. -/
def St (n : ℕ) (j : Sit) (a : Proc Tri) : Prop := if n = 0 then a = first key else Stand key n a ∧
  if n ≤ 16 then Early key U.T j U.B U.pe n a.memory else if n ≤ 18 then Late (h := Chain.table) key j U.B (U.own key v) U.q (n - 17) a.memory else Ready key j (U.x key v) U.p a.memory
/-- Each reply of the batch is taken, and the steps of the phase follow. -/
structure Sequel.Ok : Prop where
  step : ∀ (N : Setting Tri Unit) g T₀, Valued g Chain.table T₀ U.T → ∀ n < 19, ∀ j l ar a, Admits j l (tb key) → share l (tb key) j = some (v j) → St key v U n j a →
    ∃ y b, fed N g j l ar a (.reply (replyBytes key (U.B n) n j)) = some (y, b) ∧
      ((n < 18 → ∃ u, printed j N.form (faceOf b.memory 0) y = .octets (zeros (if n = 0 then 0 else 144) ++ body (linkAt (tb key) (n + 1) j) (U.B (n + 1) j) u 0)) ∧
      (n = 18 → printed j N.form (faceOf b.memory 0) y = .octets (zeros 272 ++ if j ∈ (tb key).signers then [] else pack termForm help))) ∧ St key v U (n + 1) j b ∧ b.t = tb key ∧ b.depth ≠ 0
  (four : Four key (U.x key v) U.p U.f U.k U.W) (named : U.p.key = key) (image : U.p.image 0 ≠ none)
theorem sequel (home : key.committee = 0) {c : ℕ → Vals} (hc : ∀ j, v j = curve 1 c (Tri.point j)) : ∃ U : Sequel, U.Ok key v := by
  obtain ⟨T, B, κ, p, A, q, ⟨-, -, pe, ee, p0, pd, early⟩, ⟨q0, el, late⟩, ends, hpk, hpA, him, zer⟩ := ByteMove.Two.batch_two key home v hc
  set own : Sit → OutputShares := fun j => update (κ.out j (ownOf (tb key) T 0 B j)) .key (cut (2944, 1280) (v j)) with ho
  let x (j : Sit) : OutputShares := update (own j) .part (cut (11664, 96) (dep j))
  obtain ⟨f, k, Wv, V⟩ := four key x p (fun j => (update_of_ne (show Output.macKeys ≠ .part from nofun) ..).trans (zer j).1)
    (fun j => (update_of_ne (show Output.nonce 0 ≠ .part from nofun) ..).trans (zer j).2) fun j => update_self ..
  refine ⟨⟨T, B, κ, p, pe, q, f, k, Wv⟩, fun N g T₀ Q n u j l ar a adm sh st => ?_, V, hpk, him⟩
  have R := formats N key home
  have es (j) (n) (u : n < 17) := early n u j
  dsimp only at Q ⊢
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
    obtain rfl : a = first key := st
    obtain ⟨u', v', _, b, e, rfl, s₁, s₂⟩ := first_step (ar := ar) Q R home adm (p0 j) (fun n u => let ⟨m, k, a, _, c, _, e⟩ := es' n u; ⟨m, k, a, c, e⟩) (2 ^ 64 * 2, 0)
    exact ⟨_, b, e, ⟨fun _ => ⟨_, dealt_eq home s₂ u' v'⟩, nofun⟩, ⟨s₁, s₂⟩, fin s₁ s₂.facts.2.2.2.choose_spec⟩
  obtain ⟨s₁, s₂⟩ := (if_neg n0).mp st
  by_cases n16 : n < 16
  · obtain ⟨_, b, e, hw, s₃, s₄⟩ := early_step (l := l) (ar := ar) Q R home es' s₁ ((if_pos n16.le).mp s₂) (by omega) n16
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
  · obtain ⟨_, b, e, hw, s₃, s₄⟩ := commit_step (ar := ar) (κ := fun _ => κ) (q := q) Q R home es' s₁ s₂ (pd j) sh rfl (congrArg (·.2) (q0 j))
      (fun s k e => (ls 0 (by decide) s k e).1) fun i _ => tells 0 (by decide) i
    exact ⟨_, b, e, ⟨fun _ => shut n0 hw, nofun⟩, ⟨s₃, s₄⟩, fin s₃ s₄.choose_spec.choose_spec.choose_spec.choose_spec.1⟩
  · obtain ⟨s', k', e', -⟩ := late 1 (by decide) j
    obtain ⟨_, b, e, hw, s₃, s₄⟩ := (late_step (l := l) (ar := ar) (n := 0) Q R home (by decide) s₁ s₂ fun s k e => (ls 0 (by decide) s k e).2).1 s' k' rfl e'
      (ls 1 (by decide) _ _ e').1 (tells 1 (by decide))
    exact ⟨_, b, e, ⟨fun _ => shut n0 hw, nofun⟩, ⟨s₃, s₄⟩, fin s₃ s₄.choose_spec.choose_spec.choose_spec.choose_spec.1⟩
  · obtain ⟨b, e, s₃, s₄⟩ := (late_step (l := l) (ar := ar) (n := 1) Q R home (by decide) s₁ s₂ fun s k e => (ls 1 (by decide) s k e).2).2 _ (ends j)
    obtain ⟨z', b', e', hz', s₅, s₆⟩ := deposit_eq (N := N) Q R s₃ s₄ (zer j).1
    exact ⟨_, b', e.trans e', ⟨fun u => absurd u (by decide), fun _ => congrArg Word.octets hz'⟩, ⟨s₅, s₆⟩, fin s₅ s₆.choose_spec.choose_spec.1⟩
variable {key v U}
/-- The input of party j at step n under the identifier of the batch. -/
def Sequel.feed (U : Sequel) (key : KeyInfo) (n : ℕ) (j : Sit) : Feed := if n < 19 then .reply (replyBytes key (U.B n) n j) else if n = 19 then .sign 0 request else
  .online 0 (framed (tb key) (bf key (n - 20)) (U.W (n - 20)) j)
variable (key v U) in
/-- The process before step n. The helper takes no step of the phase. -/
def Before (n : ℕ) (j : Sit) (a : Proc Tri) : Prop := if n ≤ 19 then a.age = n ∧ St key v U n j a else
  if j ∈ (tb key).signers then a.age = n ∧ Flies key j (U.x key v j) (U.f (n - 20) j) (U.k (n - 20) j) (n - 20) a else Stand key 19 a ∧ a.memory.phases 1 = none
theorem St.aged {m} (h0 : n ≠ 0) (u : St key v U n j a) : St key v U n j { a with age := m } :=
  (if_neg h0).mpr (let ⟨a, c⟩ := (if_neg h0).mp u; ⟨⟨a.1, a.2, a.3, a.4⟩, c⟩)
/-- One step: the process takes the input, or the helper refuses it. No step fails. -/
theorem Before.step (ok : U.Ok key v) (home : key.committee = 0) (Q : Valued g Chain.table T₀ U.T) (hn : n < 23) (adm : Admits j l (tb key)) (sh : share l (tb key) j = some (v j))
    (hr : n = 19 → ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, [], .attempts [0]⟩ ∈ ar) (u : Before key v U n j a) :
    a.t = tb key ∧ (∀ w, a.falls j N.form (eval (asks g j) (a.reads j N.form l (U.feed key n j))) w = false) ∧
    if 19 ≤ n ∧ j ∉ (tb key).signers then fed N g j l ar a (U.feed key n j) = none ∧ Before key v U (n + 1) j a else
      ∃ y b, fed N g j l ar a (U.feed key n j) = some (y, b) ∧ b.t = tb key ∧ b.rid = one ∧ b.depth ≠ 0 ∧ a.age = n ∧ Before key v U (n + 1) j { b with age := a.age + 1 } ∧
        let w := printed j N.form (faceOf b.memory (U.feed key n j).slot) y
        (n = 18 → w = .octets (zeros 272 ++ if j ∈ (tb key).signers then [] else pack termForm help)) ∧ (n = 19 → w = .octets (pack [(true, 1536)] (U.W 0 j).sum)) ∧
        (n = 22 → w = .octets (pack [(false, 1280)] (U.W 3 j).sum)) := by
  have R := formats N key home
  have V := ok.four
  have out {n} {b : Proc Tri} (u : n < 4) (F : Flies key j (U.x key v j) (U.f n j) (U.k n j) n b) :
      printed j N.form (faceOf b.memory 1) (.summed (told key j (U.x key v j) (U.f n j))) = .octets (body (phaseAt (tb key) n j) (U.W n j) [] 0) :=
    congrArg Word.octets ((R.clear _ n _ j (F.1.phased (V.live n u j)) u).trans (by rw [V.word n j]))
  unfold Sequel.feed
  by_cases c₁ : n < 19
  · obtain ⟨ag, st⟩ := (if_pos c₁.le).mp u
    obtain ⟨y, b, e, ⟨-, w⟩, st', ht, hd⟩ := ok.step N g T₀ Q n c₁ j l ar a adm sh st
    rw [if_pos c₁, if_neg (by omega)]
    refine ⟨?_, not_falls _ nofun, y, b, e, ht, ((if_neg (Nat.succ_ne_zero n)).mp st').1.rid, hd, ag, (if_pos (by omega)).mpr ⟨congrArg (· + 1) ag, st'.aged (Nat.succ_ne_zero n)⟩,
      w, by omega, by omega⟩
    by_cases z : n = 0
    · rw [(if_pos z).mp st]; rfl
    · exact ((if_neg z).mp st).1.task
  rw [if_neg c₁]
  by_cases c₂ : n = 19
  · subst c₂
    obtain ⟨ag, st⟩ := (if_pos le_rfl).mp u
    have s₁ : Stand key 19 a := st.1
    have s₂ : Ready key j (U.x key v) U.p a.memory := st.2
    have no : a.memory.phases 1 = none := let ⟨_, _, _, _, u, _⟩ := s₂; u
    rw [if_pos rfl]
    refine ⟨s₁.task, not_falls _ nofun, ?_⟩
    by_cases m : j ∈ (tb key).signers
    · obtain ⟨b, e, F⟩ := fast_step (N := N) (l := l) (ar := ar) Q m s₁ s₂ ok.named ok.image (hr rfl) (V.first j)
      rw [if_neg fun z => z.2 m]
      exact ⟨_, b, e, F.1.1, F.2.2, F.1.2.2.1, ag, (if_neg (by decide)).mpr ((if_pos m).mpr ⟨congrArg (· + 1) ag, F⟩), nofun,
        fun _ => (out (by decide) F).trans (by rw [R.first' _ _ m]), nofun⟩
    · rw [if_pos ⟨le_rfl, m⟩]
      exact ⟨(helper_refuses m s₁ no).1, (if_neg (by decide)).mpr ((if_neg m).mpr ⟨s₁, no⟩)⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 20 := ⟨n - 20, by omega⟩
  rw [if_neg c₂, Nat.add_sub_cancel]
  have u := (if_neg (by omega)).mp u
  by_cases m : j ∈ (tb key).signers
  · obtain ⟨ag, F⟩ := (if_pos m).mp u
    rw [Nat.add_sub_cancel] at F
    have lt : n < 3 := by omega
    obtain ⟨b, e, F'⟩ := sum_step (N := N) (l := l) (ar := ar) (W := U.W n) Q R m F lt (V.live n (by omega) j) (V.size n lt j) (V.more n lt j) rfl (V.next n lt j) (V.verdict n lt j m)
    rw [if_neg fun z => z.2 m]
    refine ⟨F.1.1, not_falls _ fun _ _ z => by cases z; exact .inl (by rw [F.1.2.2.2.2.1]; rfl), _, b, e, F'.1.1, F'.2.2, F'.1.2.2.1, ag,
      (if_neg (by omega)).mpr ((if_pos m).mpr ⟨congrArg (· + 1) ag, by rw [show n + 20 + 1 - 20 = n + 1 by omega]; exact F'⟩), by omega, by omega, fun z => ?_⟩
    obtain rfl : n = 2 := by omega
    exact (out (by decide) F').trans (by rw [R.fourth _ _ m])
  · obtain ⟨s₁, no⟩ := (if_neg m).mp u
    rw [if_pos ⟨by omega, m⟩]
    exact ⟨s₁.task, not_falls _ fun _ _ z => by cases z; exact .inr no, (helper_refuses m s₁ no).2 _, (if_neg (by omega)).mpr ((if_neg m).mpr ⟨s₁, no⟩)⟩
attribute [local irreducible] pickOffset least
/-- The signature of the run. -/
def signature (key : KeyInfo) : Sig :=
  Correct.assemble (key.pk 0) (enc' 14 0) ⟨least (tb key).row 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (Correct.offset (least (tb key).row 0 (enc' 14 0) 0))
theorem valid (key : KeyInfo) (msg : Bytes) : fixed Chain.table (do KeyOnly.accepts hash 55 (key.pk (← call (Box.Ora.a key.rho))) msg (signature key)) = .pure True :=
  show fixed Chain.table (KeyOnly.accepts hash 55 (key.pk 0) msg (signature key)) = .pure True from Witness.More.accepted_zero key _ msg _ fun _ => rfl
theorem signed (ok : U.Ok key v) : eval Chain.table (Keys.Making.finish (tb key) key [] (fun j => zeros 272 ++ if j ∈ (tb key).signers then [] else pack termForm help) (fun i => pack [(true, 1536)] (U.W 0 i).sum) fun i => pack [(false, 1280)] (U.W 3 i).sum) =
    some (signature key) := by
  have y₁ : ∑ i ∈ (tb key).signers, unpack [(true, 1536)] (pack [(true, 1536)] (U.W 0 i).sum) = 0 := (sum_congr rfl fun i _ => by rw [Byte.unpack_pack]; rfl).trans ok.four.one
  have y₄ : ∑ i ∈ (tb key).signers, unpack [(false, 1280)] (pack [(false, 1280)] (U.W 3 i).sum) + ∑ j ∈ (tb key).holders \ (tb key).signers,
      cut (1280, 0) (skip (2020, 0) (unpack [(false, 11664), (true, 96)] ((zeros 272 ++ if j ∈ (tb key).signers then [] else pack termForm help).drop 272))) = 0 := by
    have one : (tb key).holders \ (tb key).signers = {⟨2, by decide⟩} := by rw [signers_eq]; show univ \ _ = _; decide
    rw [one, sum_singleton, if_neg (by rw [signers_eq]; decide), List.drop_left' (show (zeros 272).length = 272 from List.length_replicate), termForm, Byte.unpack_pack,
      show cut (Form.span [(false, 11664), (true, 96)]) help = help from (cut_cut ..).trans rfl]
    exact (congrArg (· + _) (sum_congr rfl fun i _ => by rw [Byte.unpack_pack]; rfl)).trans ok.four.four
  unfold Keys.Making.finish
  simp only [eval_bind, eval_pure, y₁, y₄, steer_const Chain.table fun _ => rfl, Option.map_some]
  refine congrArg (fun v => some (Correct.assemble _ _ _ v)) (funext fun k => ?_)
  simp only [Pi.add_apply, Pi.zero_apply, Prod.fst_zero, ZMod.val_zero, Nat.cast_zero, zero_add]; rfl
theorem shown (ok : U.Ok key v) (m : j ∈ (tb key).signers) : pack [(false, 1280)] (U.W 3 j).sum ≠ List.replicate 7040 0 := fun e => by
  rw [show List.replicate 7040 0 = pack [(false, 1280)] 0 by rw [pack_zero, show Form.size [(false, 1280)] = 7040 by decide]; rfl] at e
  have := congrArg (unpack [(false, 1280)]) e
  rw [Byte.unpack_pack, Byte.unpack_pack] at this
  exact ok.four.shown j m ((congrArg (fun y : Vals => (y 0).1) this).trans rfl)
end MoulinHelped.Sealed.OnBytes.Run.Later
