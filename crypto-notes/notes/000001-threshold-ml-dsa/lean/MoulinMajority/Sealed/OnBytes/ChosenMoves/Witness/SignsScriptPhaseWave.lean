import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsPlan
import MoulinMajority.Witness.SigningOnBytes.Wave
/-! # The values of the online phase at the new committee -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (outOf Sc)
open MoulinMajority.Witness
open MoulinMajority.Witness.More
open MoulinMajority.Linking.Core
open Shared.Gauss
open MoulinMajority.ByteMove.Run.Sign (Lifted fl0 fl1 fl2 fl3 fl4 fl5 chalW_off van_one)
open MoulinMajority.ByteMove.Hand.Script (ListTight list_one list_zero listOf_eq)

/-- The values of the phase. -/
structure Wv (key : KeyInfo) (own : Sit → OutputShares) (q₀ : Sit → PostCommit Tri (Option ReadyBatch)) where
  (B : ℕ → Sit → Message Tri) (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (cb : ℕ → Vals)
  first : ∀ j, q 0 j = q₀ j
  flies : ∀ n ≤ 5, ∀ j, ∃ m k, q n j = .send m k ∧ m.body (own j) = B n j ∧
    if n = 3 then ∃ y, m.step = .testValue y ∧ (List.range 32).countP (y · ≠ none) = 1 else ∀ y, m.step ≠ .testValue y
  late : ∀ n < 5, ∀ j ∈ new, ∀ m k, q n j = .send m k → ∀ r : Broadcast Tri,
    let l := if m.spread then handOf (tB key) (FW key n) (B n) j false else listOf (tB key) (FW key n) (B n)
    (m.lists → l j = (B n j).entry j) ∧ (servedW fineTable (k r l)).2 = q (n + 1) j
  taken : fit Tri.point new 1 (listOf (tB key) (FW key 4) (B 4)) = some cb ∧ (cb 0 0).1 = 1
  values : ∀ j, (B 1 j).toCoordinator = 0 ∧ (B 5 j).toCoordinator = zPoints (own j)
theorem tB_f (key : KeyInfo) : (tB key).f = 1 := by simp [Task.f, Setup.f, trio]
theorem new_list (key : KeyInfo) (j : Sit) : j ∈ (tB key).partyList ↔ j ∈ new := by simp [Task.partyList, Task.parties]
theorem three : 1 + 1 ≤ #new := by decide
theorem codeword_zero (f x : ℕ) : codeword f (0 : Vals) x = 0 := by
  funext k; simp [codeword, curve, Finset.sum_apply]
theorem wave_values (key : KeyInfo) (o : Sit → OutputShares) (p : Sit → ReadyBatch) (hA : ∀ j, (p j).A = 0) (hnx : ∀ j k, (o j (.nonce 0) k).2 = 0)
    (hgo : let q₀ := fun j => waveQ (tB key) j (p j) [0] [] (muAt fineTable (p j) []); ∀ j, ∃ c1 c2 c3 c4 : ℕ → Vals,
      fit Tri.point (tB key).parties (tB key).f (heardAtW fineTable (tB key) new o q₀ 1 j).2 = some c1 ∧
      fit Tri.point (tB key).parties (tB key).f (heardAtW fineTable (tB key) new o q₀ 2 j).2 = some c2 ∧ liveW fineTable (tB key) (p j) [0] (muAt fineTable (p j) []) c2 ≠ [] ∧
      fit Tri.point (tB key).parties (tB key).f (heardAtW fineTable (tB key) new o q₀ 3 j).2 = some c3 ∧
      fit Tri.point (tB key).parties (tB key).f (heardAtW fineTable (tB key) new o q₀ 4 j).2 = some c4 ∧
      takenW fineTable (tB key) (p j) [0] (muAt fineTable (p j) []) c2 c4 ≠ []) :
    Nonempty (Wv key o fun j => waveQ (tB key) j (p j) [0] [] (muAt fineTable (p j) [])) := by
  set g := fineTable
  set t := tB key with ht₀
  have hH : ∀ y, g (.h y) = Shared.Gauss.Live.fineOut := fun _ => rfl
  have tf : t.f = 1 := tB_f key
  set q₀ := fun j => waveQ t j (p j) [0] [] (muAt g (p j) [])
  have start (j) : ∃ f k, q₀ j = .send f k := by
    obtain ⟨k, hq, hk⟩ := signing_start t j (p j) [0] []
    obtain ⟨f, k', hf, -⟩ := hk (muAt g (p j) [])
    exact ⟨f, k', by simp only [q₀, waveQ, hq]; exact hf⟩
  choose c1 c2 c3 c4 h1 h2 hl h3 h4 ht using hgo
  have hq : ∀ j, EveryL (Calm1L t) AnyAsk (q₀ j) := fun j => (waveQ_facts t j (p j) [0] [] _).1
  have hk : ∀ j, Kinds (waveKinds t) (q₀ j) := fun j => (waveQ_facts t j (p j) [0] [] _).2
  have hfly : ∀ n ≤ 5, ∀ j, ∃ f k, lqW g t new o q₀ n j = .send f k := fun n hn j => by
    rw [lqW_walk]
    interval_cases n
    exacts [let ⟨f, k, e, _⟩ := (fl0 g t j (p j) [0] [] _).2; ⟨f, k, e⟩, let ⟨f, k, e, _⟩ := (fl1 g t j (p j) [0] [] _ _).2; ⟨f, k, e⟩,
      let ⟨f, k, e, _⟩ := (fl2 g t j (p j) [0] [] _ _ _ (h1 j)).2; ⟨f, k, e⟩, let ⟨f, k, e, _⟩ := (fl3 g t j (p j) [0] [] _ _ _ _ (h1 j) (h2 j) (hl j)).2; ⟨f, k, e⟩,
      let ⟨f, k, e, _⟩ := (fl4 g t j (p j) [0] [] _ _ _ _ _ (h1 j) (h2 j) (hl j) (h3 j)).2; ⟨f, k, e⟩,
      let ⟨f, k, e, _⟩ := (fl5 g t j (p j) [0] [] _ _ _ _ _ _ (h1 j) (h2 j) (hl j) (h3 j) (h4 j) (ht j)).2; ⟨f, k, e⟩]
  have calm : LCalmW g t new o q₀ 5 := lcalm_ofW t g o q₀ 5 hq (fun n hn j _ => hfly n hn.le j)
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofW t g _ _ _ hq hk _ n i j hi hj)
  choose f k e using hfly
  let γ (n j) := heardAtW g t new o q₀ n j
  have w (n j) : lateAtW g t new o q₀ n j = walkLogW g (q₀ j) ((List.range n).map (γ · j)) := lateAtW_walk ..
  have use {n j P} (u : n ≤ 5) (h : Lifted g (walkLogW g (q₀ j) ((List.range n).map (γ · j))) P) :
      (∀ (s : State Tri) a, loggedW g s a (lateAtW g t new o q₀ n j).1 = s) ∧ (∀ r r' l, k n u j r l = k n u j r' l) ∧ P (f n u j) := by
    obtain ⟨a, f', k', b, c, d⟩ := h
    rw [← w] at a b
    cases (e n u j).symm.trans b
    exact ⟨a, c, d⟩
  have use' {n j} {P : Outgoing Tri OutputShares → Prop} (u : n ≤ 5) (h : ∃ f k, (walkLogW g (q₀ j) ((List.range n).map (γ · j))).2 = .send f k ∧ P f) : P (f n u j) := by
    obtain ⟨f', k', b, c⟩ := h
    rw [← w] at b
    cases (e n u j).symm.trans b
    exact c
  have F0 (j) := use (n := 0) (j := j) (by omega) (fl0 g t j (p j) [0] [] _)
  have F1 (j) := use (n := 1) (j := j) (by omega) (fl1 g t j (p j) [0] [] _ _)
  have F2 (j) := use (n := 2) (j := j) (by omega) (fl2 g t j (p j) [0] [] _ _ _ (h1 j))
  have F3 (j) := use (n := 3) (j := j) (by omega) (fl3 g t j (p j) [0] [] _ _ _ _ (h1 j) (h2 j) (hl j))
  have F4 (j) := use (n := 4) (j := j) (by omega) (fl4 g t j (p j) [0] [] _ _ _ _ _ (h1 j) (h2 j) (hl j) (h3 j))
  have F5 (j) := use (n := 5) (j := j) (by omega) (fl5 g t j (p j) [0] [] _ _ _ _ _ _ (h1 j) (h2 j) (hl j) (h3 j) (h4 j) (ht j))
  have G1 (j) := use' (n := 1) (j := j) (by omega) (wave_sends_two g t j (p j) [0] [] _ _)
  have G2 (j) := use' (n := 2) (j := j) (by omega) (wave_sends_three g t j (p j) [0] [] _ _ _ (h1 j))
  have G3 (j) := use' (n := 3) (j := j) (by omega) (wave_sends_four g t j (p j) [0] [] _ _ _ _ (h1 j) (h2 j) (hl j))
  have G4 (j) := use' (n := 4) (j := j) (by omega) (wave_sends_five g t j (p j) [0] [] _ _ _ _ _ (h1 j) (h2 j) (hl j) (h3 j))
  have G5 (j) := use' (n := 5) (j := j) (by omega) (wave_sends_six g t j (p j) [0] [] _ _ _ _ _ _ (h1 j) (h2 j) (hl j) (h3 j) (h4 j) (ht j))
  let B (n : ℕ) (j : Sit) : Message Tri := match lqW g t new o q₀ n j with | .send m _ => m.body (o j) | _ => {}
  have body (n u i) : B n i = (f n u i).body (o i) := by simp only [B, e n u i]
  have cases5 {n} (u : n ≤ 5) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  have lst (n name form) (eq : FW key n = [.echo name t.partyList t.partyList form []]) (i) (hi : i ∈ new) (v : Van (MoulinMajority.Form.span form) ((B n i).entry i)) :
      ListTight t i (FW key n) (B n i) := list_one (f := .echo _ _ _ _ _) (.inr rfl) eq ((new_list key i).2 hi) (by
    show Van (MoulinMajority.Form.span (form ++ if _ then [] else [])) _
    rwa [ite_self, List.append_nil])
  have tight (n) (u : n < 5) (i) (hi : i ∈ new) : if (f n u.le i).spread then ∃ name x, FW key n = [.batched name x] ∧
      ∀ j ∈ new, Van (MoulinMajority.Form.span [(x.1, t.groups x.2)]) ((B n i).entry j) else ListTight t i (FW key n) (B n i) := by
    rcases cases5 u.le with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_neg (by simp [(F0 i).2.2.1])]; exact list_zero (by rw [body 0 u.le, (F0 i).2.2.2.2]; rfl)
    · rw [if_pos (F1 i).2.2.1]
      refine ⟨_, _, rfl, fun j hj => ?_⟩
      obtain ⟨x, y, z⟩ := (F1 i).2.2.2.2 (o i) j
      rw [body 1 u.le, z, if_pos (show j ∈ t.parties from hj)]
      exact (van_symbols _ _ _ _).mono (by simp [MoulinMajority.Check.ceilDiv, tf]) (by simp [MoulinMajority.Form.span, span, Task.groups, tf, tB_f])
    · rw [if_neg (by simp [(G2 i).1])]
      refine lst 2 _ _ rfl i hi ?_
      rw [body 2 u.le, (G2 i).2, if_pos (show i ∈ t.parties from hi)]
      exact (van_cat (van_zero (0, 0))).mono (by simp [MoulinMajority.Check.ceilDiv, tf]) (by simp [MoulinMajority.Form.span, span, Task.groups, tf, tB_f])
    · rw [if_neg (by simp [(G3 i).1])]
      refine lst 3 _ _ rfl i hi ?_
      rw [body 3 u.le, (G3 i).2, if_pos (show i ∈ t.parties from hi), liveW_fine _ hH]; exact van_one _
    · rw [if_neg (by simp [(G4 i).1])]
      refine lst 4 _ _ rfl i hi ?_
      rw [body 4 u.le, (G4 i).2, if_pos (show i ∈ t.parties from hi), liveW_fine _ hH]; exact van_one _
    · omega
  have blind (n) (u : n ≤ 5) (j) : (∀ (s : State Tri) a, loggedW g s a (lateAtW g t new o q₀ n j).1 = s) ∧ ∀ r r' l, k n u j r l = k n u j r' l := by
    rcases cases5 u with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨(F0 j).1, (F0 j).2.1⟩, ⟨(F1 j).1, (F1 j).2.1⟩, ⟨(F2 j).1, (F2 j).2.1⟩, ⟨(F3 j).1, (F3 j).2.1⟩, ⟨(F4 j).1, (F4 j).2.1⟩, ⟨(F5 j).1, (F5 j).2.1⟩]
  have ent (n) (u : n < 5) (i) (hi : i ∈ new) (j) (hj : j ∈ new) : (B n i).entry j = (γ n j).2 i := by
    rw [body n u.le]; exact calm.entry n u i hi _ _ (e n u.le i) j hj
  have zero (j) : (B 1 j).toCoordinator = 0 := by
    rw [body 1 (by omega), (G1 j).2, hA, signW_zero (hnx j)]
    funext k; simp [cut]
  have got (n) (u : n < 5) (j) (hj : j ∈ new) : (if (f n u.le j).spread then handOf t (FW key n) (B n) j false else listOf t (FW key n) (B n)) = (γ n j).2 := by
    have sp (i) (hi : i ∈ new) : (f n u.le i).spread = true ↔ lateSpread new (lqW g t new o q₀ n) := by
      obtain ⟨f', k', a, -, b⟩ := calm.fly n u i hi
      cases (e n u.le i).symm.trans a; exact b
    funext i
    by_cases hi : i ∈ new
    · rw [← ent n u i hi j hj]
      have ti := tight n u i hi
      split_ifs with c
      · rw [if_pos ((sp i hi).2 ((sp j hj).1 c))] at ti
        obtain ⟨name, x, e1, v⟩ := ti
        unfold handOf
        split_ifs with c'
        · rw [c']
        · rw [e1, List.find?_cons_of_pos (by simp [Field.sources, Field.senders, Field.targets, t, (new_list key _).2 hi, (new_list key _).2 hj, Ne.symm c'])]
          simp only [Option.elim, reduceCtorEq, if_false]
          exact (v j hj).cut.symm
      · rw [if_neg fun w => c ((sp j hj).2 ((sp i hi).1 w))] at ti
        rw [listOf_eq ti, ent n u i hi i hi, ent n u i hi j hj]
        simp only [γ, heardAtW, lateGot, if_neg (mt (sp j hj).2 c)]
    have ne : i ≠ j := fun c => hi (c ▸ hj)
    have out : i ∉ (tB key).partyList := mt (new_list key i).1 hi
    split_ifs with c
    · have ti := tight n u j hj
      rw [if_pos c] at ti
      obtain ⟨name, x, e1, -⟩ := ti
      obtain rfl : n = 1 := by
        rcases cases5 u.le with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases e1
      unfold handOf
      rw [if_neg ne, e1, List.find?_cons_of_neg (by simp [Field.sources, Field.senders, t, out]), List.find?_nil, Option.elim_none]
      simp only [γ, heardAtW, lateGot, if_pos ((sp j hj).1 c), lateView, MoulinMajority.Witness.honest, formReply, decide_eq_true ((sp j hj).1 c), if_true]
      have z := zero i
      rw [body 1 u.le] at z
      simp only [e 1 u.le i, z]; exact (codeword_zero ..).symm
    · simp only [γ, heardAtW, lateGot, if_neg (mt (sp j hj).2 c), lateView, MoulinMajority.Witness.honest, formReply]
      rw [if_neg fun w => hi w.1]
      unfold listOf MoulinMajority.ByteMove.Hand.listed
      rcases cases5 u.le with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | simp [FW, onlineRounds, Field.senders, out]
  let j₀ : Sit := ⟨3, by decide⟩
  have hj₀ : j₀ ∈ new := by decide
  have l4 (j) (hj : j ∈ new) : listOf t (FW key 4) (B 4) = (γ 4 j).2 := by rw [← got 4 (by omega) j hj, if_neg (by simp [(G4 j).1])]
  have tk (j) : takenW g t (p j) [0] (muAt g (p j) []) (c2 j) (c4 j) = [0] ∧ (c4 j 0 0).1 = 1 := by
    have ht := ht j
    unfold takenW at ht ⊢
    rw [liveW_fine t hH] at ht ⊢
    by_cases c : (c4 j 0 (List.idxOf 0 [0])).1 = 1
    · exact ⟨List.filter_cons_of_pos (by simpa using c), c⟩
    · exact absurd (List.filter_cons_of_neg (by simpa using c)) ht
  refine ⟨⟨B, lqW g t new o q₀, c4 j₀, fun j => ?_, fun n u j => ⟨_, _, e n u j, (body n u j).symm, ?_⟩,
    fun n u j hj m' k' a r => ?_, ⟨by have := h4 j₀; rw [tf] at this; exact l4 j₀ hj₀ ▸ this, (tk j₀).2⟩, fun j => ⟨zero j, ?_⟩⟩⟩
  · obtain ⟨f', k', a⟩ := start j
    simp only [lqW, lateAtW, a]; rfl
  · rcases cases5 u with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_neg (by decide), (F0 j).2.2.2.1]; nofun
    · exact (if_neg (by decide)).mpr (F1 j).2.2.2.1
    · rw [if_neg (by decide), (F2 j).2.2]; nofun
    · refine (if_pos rfl).mpr ⟨_, (F3 j).2.2, ?_⟩
      rw [show (32 : ℕ) = 31 + 1 from rfl, List.range_succ_eq_map, List.countP_cons_of_pos (by simp [chalW_fine t hH]), List.countP_eq_zero.2]
      intro τ m; obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; simp [chalW_off]
    · exact (if_neg (by decide)).mpr (F4 j).2.2
    · rw [if_neg (by decide), (F5 j).2.2]; nofun
  · cases (e n u.le j).symm.trans a
    dsimp only
    rw [got n u j hj]
    refine ⟨fun _ => (ent n u j hj j hj).symm, ?_⟩
    rw [(blind n u.le j).2 r (γ n j).1]
    show _ = (lateAtW g t new o q₀ (n + 1) j).2
    rw [lateAtW]; have := e n u.le j; unfold lqW at this; rw [this]; rfl
  · rw [body 5 le_rfl, G5 j, (tk j).1, zPoints]
    refine congrArg ofQ (funext fun k => ?_)
    rw [byTry_one, byTry_one]
    unfold signZ
    rw [chalW_fine t hH]
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
