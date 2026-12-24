import MoulinMajority.Witness.Correct.Full
import MoulinMajority.Witness.OnBytes.RunScriptTight
open Common.Hop MoulinMajority.Check
noncomputable section
namespace MoulinMajority.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Witness MoulinMajority.ByteMove.Run.Script
open MoulinMajority.Witness.More

section
variable {G : Setup} (g : Oracles) (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) (γ0 γ1 γ2 γ3 γ4 : Broadcast G × (Party G → Vals))
  {c1 c2 c3 c4 : ℕ → Vals}
def Lifted (x : List Ask × PostCommit G (Option ReadyBatch)) (P : Outgoing G OutputShares → Prop) : Prop :=
  (∀ (s : State G) a, loggedW g s a x.1 = s) ∧ ∃ f k, x.2 = .send f k ∧ (∀ r r' l, k r l = k r' l) ∧ P f
theorem fl0 : Lifted g (walkLogW g (waveQ t i p ts m mu) []) fun f => f.spread = false ∧ f.step = .other ∧ ∀ o, (f.body o).entry = 0 := by
  simp only [Lifted, walkLogW, servedW, waveQ, signing, openBatched, exchange, ask, PartySteps.bind_eq, PartySteps.bind, Functor.map, waveLate_pure]
  exact ⟨fun _ _ => rfl, _, _, rfl, fun _ _ _ => rfl, rfl, rfl, fun _ => rfl⟩
theorem fl1 : Lifted g (walkLogW g (waveQ t i p ts m mu) [γ0]) fun f => f.spread = true ∧ (∀ y, f.step ≠ .testValue y) ∧ ∀ o j, ∃ x e,
    (f.body o).entry j = if j ∈ t.parties then codeword t.f (cut (0, 1536 * ts.length) x) e else 0 := by
  simp only [Lifted, walkLogW, servedW, waveQ, signing, openBatched, exchange, ask, PartySteps.bind_eq, PartySteps.bind, Functor.map, waveLate_pure]
  exact ⟨fun _ _ => rfl, _, _, rfl, fun _ _ _ => rfl, rfl, nofun, fun _ _ => ⟨_, _, rfl⟩⟩
theorem fl2 (h1 : fit G.point t.parties t.f γ1.2 = some c1) : Lifted g (walkLogW g (waveQ t i p ts m mu) [γ0, γ1]) fun f => f.step = .other := by
  simp only [Lifted, walkLogW, servedW, waveQ, signing, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, h1, Option.elim, waveLate_pure]
  exact ⟨fun _ _ => rfl, _, _, rfl, fun _ _ _ => rfl, rfl⟩
theorem fl3 (h1 : fit G.point t.parties t.f γ1.2 = some c1) (h2 : fit G.point t.parties t.f γ2.2 = some c2) (hlive : liveW g t p ts mu c2 ≠ []) :
    Lifted g (walkLogW g (waveQ t i p ts m mu) [γ0, γ1, γ2]) fun f => f.step = .testValue (chalW g t p ts mu c2) := by
  have hc := hlive
  unfold liveW pickW wOf at hc
  simp only [Lifted, walkLogW, servedW, waveQ, signing, openBatched, listing, openChecked, exchange, fitted, ask,
    PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, h1, h2, Option.elim, waveLate_pure, require, if_pos hc]
  exact ⟨fun _ _ => rfl, _, _, rfl, fun _ _ _ => rfl, rfl⟩
theorem fl4 (h1 : fit G.point t.parties t.f γ1.2 = some c1) (h2 : fit G.point t.parties t.f γ2.2 = some c2) (hlive : liveW g t p ts mu c2 ≠ [])
    (h3 : fit G.point t.parties t.f γ3.2 = some c3) : Lifted g (walkLogW g (waveQ t i p ts m mu) [γ0, γ1, γ2, γ3]) fun f => ∀ y, f.step ≠ .testValue y := by
  have hc := hlive
  unfold liveW pickW wOf at hc
  simp only [Lifted, walkLogW, servedW, waveQ, signing, openBatched, listing, openChecked, exchange, fitted, ask,
    PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, h1, h2, h3, Option.elim, waveLate_pure, require, if_pos hc]
  exact ⟨fun _ _ => rfl, _, _, rfl, fun _ _ _ => rfl, nofun⟩
theorem fl5 (h1 : fit G.point t.parties t.f γ1.2 = some c1) (h2 : fit G.point t.parties t.f γ2.2 = some c2) (hlive : liveW g t p ts mu c2 ≠ [])
    (h3 : fit G.point t.parties t.f γ3.2 = some c3) (h4 : fit G.point t.parties t.f γ4.2 = some c4) (htaken : takenW g t p ts mu c2 c4 ≠ []) :
    Lifted g (walkLogW g (waveQ t i p ts m mu) [γ0, γ1, γ2, γ3, γ4]) fun f => f.step = .other := by
  have hc := hlive
  unfold liveW pickW wOf at hc
  have hd := htaken
  unfold takenW liveW pickW wOf at hd
  simp only [Lifted, walkLogW, servedW, waveQ, signing, openBatched, listing, openChecked, exchange, fitted, ask,
    PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, h1, h2, h3, h4, Option.elim, waveLate_pure, require, if_pos hc, if_pos hd]
  exact ⟨fun _ _ => rfl, _, _, rfl, fun _ _ _ => rfl, rfl⟩
attribute [local irreducible] pickOffset in
theorem chalW_off {τ : ℕ} (h : τ ≠ 0) (c : ℕ → Vals) : chalW g t p [0] mu c τ = none := by
  unfold chalW pickW Ask.at Ask.code
  rw [eval_map, eval_each]
  have : [0].idxOf? τ = none := by simp [Ne.symm h]
  by_cases u : τ < 32 <;> simp only [u, dif_pos, dif_neg, not_false_eq_true, this, Option.map_none, Option.elim, eval_pure]
end

def wf (t : Task Tri) (n : ℕ) : List (Field Tri) := (onlineRounds t 1 1 1).getD n []
structure Wv (g : Oracles) (t : Task Tri) (own : Sit → OutputShares) (q₀ : Sit → PostCommit Tri (Option ReadyBatch)) where
  (B : ℕ → Sit → Message Tri) (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (A : ℕ → Sit → List Ask) (cb : ℕ → Vals)
  first : ∀ j, q 0 j = q₀ j
  flies : ∀ n ≤ 5, ∀ j, ∃ m k, q n j = .send m k ∧ m.body (own j) = B n j ∧
    if n = 3 then ∃ y, m.step = .testValue y ∧ (List.range 32).countP (y · ≠ none) = 1 else ∀ y, m.step ≠ .testValue y
  late : ∀ n < 5, ∀ j m k, q n j = .send m k → ∀ r : Broadcast Tri, r.list = listOf t (wf t n) (B n) →
    let l := if m.spread then handOf t (wf t n) (B n) j false else r.list
    (m.lists → l j = (B n j).entry j) ∧ servedW g (k r l) = (A (n + 1) j, q (n + 1) j)
  asks : ∀ n ≤ 5, ∀ j (s : State Tri) a, loggedW g s a (A n j) = s
  taken : fit Tri.point t.parties t.f (listOf t (wf t 4) (B 4)) = some cb ∧ (cb 0 0).1 = 1
  values : ∀ j, (B 1 j).toCoordinator = 0 ∧ (B 4 j).entry j = listOf t (wf t 4) (B 4) j ∧ (B 5 j).toCoordinator = zPoints (own j)
theorem van_one (x : ℕ → ℕ → Moulin.Fp) : Van (1, 0) (ofP (byAttempt [0] 1 x)) := fun i =>
  ⟨fun u => by simp only [ofP, byTry_one]; exact if_neg (by dsimp only at u; omega), fun _ => rfl⟩
theorem wave_values (own : Sit → ℕ × OutputShares) (p : Sit → ReadyBatch) (D₀ : Transcript Tri) (m : Bytes) (kd : Kind D₀.task) (hA : ∀ j, (p j).A = 0)
    (hnx : ∀ j k, ((own j).2 (.nonce 0) k).2 = 0) (hgo : ∀ j, WaveGo fineTable own p D₀ [0] m j) :
    Nonempty (Wv fineTable D₀.task (fun j => (own j).2) (waveQ₀ fineTable p D₀ [0] m)) := by
  set g := fineTable
  have hH : ∀ y, g (.h y) = Shared.Gauss.Live.fineOut := fun _ => rfl
  have hold := kd.old
  set q₀ := waveQ₀ g p D₀ [0] m
  set o := fun j => (own j).2
  have hq : ∀ j, EveryL (Calm1L D₀.task) AnyAsk (q₀ j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).1
  have hk : ∀ j, Kinds (waveKinds D₀.task) (q₀ j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).2
  have hfly : ∀ n ≤ 5, ∀ j, ∃ f k, lqW g D₀.task univ o q₀ n j = .send f k :=
    fun n hn j => fly_of_nofailW D₀.task g _ _ _ hq hk univ (show n < 6 by omega) j (wave_nofail_of g own p D₀ [0] m hgo n hn j)
  have calm := lcalm_ofW D₀.task g o q₀ 5 hq (fun n hn j _ => by rw [hold]; exact hfly n hn.le j)
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofW D₀.task g _ _ _ hq hk _ n i j hi hj)
  rw [hold] at calm
  choose c1 c2 c3 c4 h1 h2 hl h3 h4 ht using hgo
  choose f k e using hfly
  let γ (n j) := heardAtW g D₀.task univ o q₀ n j
  have w (n j) : lateAtW g D₀.task univ o q₀ n j = walkLogW g (q₀ j) ((List.range n).map (γ · j)) := lateAtW_walk ..
  have use {n j P} (u : n ≤ 5) (h : Lifted g (walkLogW g (q₀ j) ((List.range n).map (γ · j))) P) :
      (∀ (s : State Tri) a, loggedW g s a (lateAtW g D₀.task univ o q₀ n j).1 = s) ∧ (∀ r r' l, k n u j r l = k n u j r' l) ∧ P (f n u j) := by
    obtain ⟨a, f', k', b, c, d⟩ := h
    rw [← w] at a b
    cases (e n u j).symm.trans b
    exact ⟨a, c, d⟩
  have use' {n j} {P : Outgoing Tri OutputShares → Prop} (u : n ≤ 5) (h : ∃ f k, (walkLogW g (q₀ j) ((List.range n).map (γ · j))).2 = .send f k ∧ P f) : P (f n u j) := by
    obtain ⟨f', k', b, c⟩ := h
    rw [← w] at b
    cases (e n u j).symm.trans b
    exact c
  have F0 (j) := use (n := 0) (j := j) (by omega) (fl0 g D₀.task j (p j) [0] m _)
  have F1 (j) := use (n := 1) (j := j) (by omega) (fl1 g D₀.task j (p j) [0] m _ _)
  have F2 (j) := use (n := 2) (j := j) (by omega) (fl2 g D₀.task j (p j) [0] m _ _ _ (h1 j))
  have F3 (j) := use (n := 3) (j := j) (by omega) (fl3 g D₀.task j (p j) [0] m _ _ _ _ (h1 j) (h2 j) (hl j))
  have F4 (j) := use (n := 4) (j := j) (by omega) (fl4 g D₀.task j (p j) [0] m _ _ _ _ _ (h1 j) (h2 j) (hl j) (h3 j))
  have F5 (j) := use (n := 5) (j := j) (by omega) (fl5 g D₀.task j (p j) [0] m _ _ _ _ _ _ (h1 j) (h2 j) (hl j) (h3 j) (h4 j) (ht j))
  have G1 (j) := use' (n := 1) (j := j) (by omega) (wave_sends_two g D₀.task j (p j) [0] m _ _)
  have G2 (j) := use' (n := 2) (j := j) (by omega) (wave_sends_three g D₀.task j (p j) [0] m _ _ _ (h1 j))
  have G3 (j) := use' (n := 3) (j := j) (by omega) (wave_sends_four g D₀.task j (p j) [0] m _ _ _ _ (h1 j) (h2 j) (hl j))
  have G4 (j) := use' (n := 4) (j := j) (by omega) (wave_sends_five g D₀.task j (p j) [0] m _ _ _ _ _ (h1 j) (h2 j) (hl j) (h3 j))
  have G5 (j) := use' (n := 5) (j := j) (by omega) (wave_sends_six g D₀.task j (p j) [0] m _ _ _ _ _ _ (h1 j) (h2 j) (hl j) (h3 j) (h4 j) (ht j))
  let B (n : ℕ) (j : Sit) : Message Tri := match lqW g D₀.task univ o q₀ n j with | .send m _ => m.body (o j) | _ => {}
  have body (n u i) : B n i = (f n u i).body (o i) := by simp only [B, e n u i]
  have cases5 {n} (u : n ≤ 5) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  have lst (n name form) (eq : wf D₀.task n = [.echo name D₀.task.partyList D₀.task.partyList form []]) (i) (v : Van (Form.span form) ((B n i).entry i)) :
      ListTight D₀.task i (wf D₀.task n) (B n i) := list_one (f := .echo _ _ _ _ _) (.inr rfl) eq (kd.olds i) (by
    show Van (Form.span (form ++ if _ then [] else [])) _
    rwa [ite_self, List.append_nil])
  have mem (i) : i ∈ D₀.task.parties := hold ▸ mem_univ i
  have tight (n) (u : n < 5) (i) : if (f n u.le i).spread then ∃ name x, wf D₀.task n = [.batched name x] ∧
      ∀ j, Van (Form.span [(x.1, D₀.task.groups x.2)]) ((B n i).entry j) else ListTight D₀.task i (wf D₀.task n) (B n i) := by
    rcases cases5 u.le with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_neg (by simp [(F0 i).2.2.1])]; exact list_zero (by rw [body 0 u.le, (F0 i).2.2.2.2]; rfl)
    · rw [if_pos (F1 i).2.2.1]
      refine ⟨_, _, rfl, fun j => ?_⟩
      obtain ⟨x, y, z⟩ := (F1 i).2.2.2.2 (o i) j
      rw [body 1 u.le, z, if_pos (mem j)]
      exact (van_symbols _ _ _ _).mono (by simp [ceilDiv, kd.f]) (by simp [Form.span, span, Task.groups])
    · rw [if_neg (by simp [(G2 i).1])]
      refine lst 2 _ _ rfl i ?_
      rw [body 2 u.le, (G2 i).2, if_pos (mem i)]
      exact (van_cat (van_zero (0, 0))).mono (by simp [ceilDiv, kd.f]) (by simp [Form.span, span, Task.groups])
    · rw [if_neg (by simp [(G3 i).1])]
      refine lst 3 _ _ rfl i ?_
      rw [body 3 u.le, (G3 i).2, if_pos (mem i), liveW_fine _ hH]; exact van_one _
    · rw [if_neg (by simp [(G4 i).1])]
      refine lst 4 _ _ rfl i ?_
      rw [body 4 u.le, (G4 i).2, if_pos (mem i), liveW_fine _ hH]; exact van_one _
    · omega
  have blind (n) (u : n ≤ 5) (j) : (∀ (s : State Tri) a, loggedW g s a (lateAtW g D₀.task univ o q₀ n j).1 = s) ∧ ∀ r r' l, k n u j r l = k n u j r' l := by
    rcases cases5 u with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨(F0 j).1, (F0 j).2.1⟩, ⟨(F1 j).1, (F1 j).2.1⟩, ⟨(F2 j).1, (F2 j).2.1⟩, ⟨(F3 j).1, (F3 j).2.1⟩, ⟨(F4 j).1, (F4 j).2.1⟩, ⟨(F5 j).1, (F5 j).2.1⟩]
  have ent (n) (u : n < 5) (i j) : (B n i).entry j = (γ n j).2 i := by
    rw [body n u.le]; exact calm.entry n u i (mem_univ i) _ _ (e n u.le i) j (mem_univ j)
  have got (n) (u : n < 5) (j) : (if (f n u.le j).spread then handOf D₀.task (wf D₀.task n) (B n) j false else listOf D₀.task (wf D₀.task n) (B n)) = (γ n j).2 := by
    have sp (i) : (f n u.le i).spread = true ↔ lateSpread univ (lqW g D₀.task univ o q₀ n) := by
      obtain ⟨f', k', a, -, b⟩ := calm.fly n u i (mem_univ i)
      cases (e n u.le i).symm.trans a; exact b
    funext i
    rw [← ent n u i j]
    have ti := tight n u i
    split_ifs with c
    · rw [if_pos ((sp i).2 ((sp j).1 c))] at ti
      obtain ⟨name, x, e1, v⟩ := ti
      unfold handOf
      split_ifs with c'
      · rw [c']
      · rw [e1, List.find?_cons_of_pos (by simp [Field.sources, Field.senders, Field.targets, Task.partyList, hold, Ne.symm c'])]
        simp only [Option.elim, reduceCtorEq, if_false]
        exact (v j).cut.symm
    · rw [if_neg fun w => c ((sp j).2 ((sp i).1 w))] at ti
      rw [listOf_eq ti, ent n u i i, ent n u i j]
      simp only [γ, heardAtW, lateGot, if_neg (mt (sp j).2 c)]
  let j₀ : Sit := ⟨0, by decide⟩
  have l4 (j) : listOf D₀.task (wf D₀.task 4) (B 4) = (γ 4 j).2 := by rw [← got 4 (by omega) j, if_neg (by simp [(G4 j).1])]
  have tk (j) : takenW g D₀.task (p j) [0] (muAt g (p j) m) (c2 j) (c4 j) = [0] ∧ (c4 j 0 0).1 = 1 := by
    have ht := ht j
    unfold takenW at ht ⊢
    rw [liveW_fine D₀.task hH] at ht ⊢
    by_cases c : (c4 j 0 (List.idxOf 0 [0])).1 = 1
    · exact ⟨List.filter_cons_of_pos (by simpa using c), c⟩
    · exact absurd (List.filter_cons_of_neg (by simpa using c)) ht
  refine ⟨⟨B, lqW g D₀.task univ o q₀, fun n j => (lateAtW g D₀.task univ o q₀ n j).1, c4 j₀, fun j => ?_, fun n u j => ⟨_, _, e n u j, (body n u j).symm, ?_⟩,
    fun n u j m' k' a r hr => ?_, fun n u j => (blind n u j).1, ⟨l4 j₀ ▸ h4 j₀, (tk j₀).2⟩, fun j => ⟨?_, ?_, ?_⟩⟩⟩
  · obtain ⟨f', k', a, -⟩ := waveQ₀_fly g p D₀ [0] m j
    simp only [lqW, lateAtW, q₀, a]; rfl
  · rcases cases5 u with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_neg (by decide), (F0 j).2.2.2.1]; nofun
    · exact (if_neg (by decide)).mpr (F1 j).2.2.2.1
    · rw [if_neg (by decide), (F2 j).2.2]; nofun
    · refine (if_pos rfl).mpr ⟨_, (F3 j).2.2, ?_⟩
      rw [show (32 : ℕ) = 31 + 1 from rfl, List.range_succ_eq_map, List.countP_cons_of_pos (by simp [chalW_fine D₀.task hH]), List.countP_eq_zero.2]
      intro τ m; obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; simp [chalW_off]
    · exact (if_neg (by decide)).mpr (F4 j).2.2
    · rw [if_neg (by decide), (F5 j).2.2]; nofun
  · cases (e n u.le j).symm.trans a
    dsimp only
    rw [hr, got n u j]
    refine ⟨fun _ => (ent n u j j).symm, ?_⟩
    rw [(blind n u.le j).2 r (γ n j).1]
    show _ = lateAtW g D₀.task univ o q₀ (n + 1) j
    rw [lateAtW]; have := e n u.le j; unfold lqW at this; rw [this]; rfl
  · rw [body 1 (by omega), (G1 j).2, hA, signW_zero (hnx j)]
    funext k; simp [cut]
  · rw [l4 j, ent 4 (by omega)]
  · rw [body 5 le_rfl, G5 j, (tk j).1, zPoints]
    refine congrArg ofQ (funext fun k => ?_)
    rw [byTry_one, byTry_one]
    unfold signZ
    rw [chalW_fine D₀.task hH]
end MoulinMajority.ByteMove.Run.Sign
