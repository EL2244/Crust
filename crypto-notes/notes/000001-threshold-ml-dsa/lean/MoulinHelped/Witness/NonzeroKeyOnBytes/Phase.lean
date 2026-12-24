import MoulinHelped.Witness.NonzeroKey.Phase
import MoulinHelped.Witness.SigningOnBytes.Phase
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign.Keyed
open Classical Finset Function Shared.Games Moulin.Proof Common
section
open MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Witness MoulinHelped.ByteMove.Run.Script MoulinHelped.Witness.More MoulinHelped.Witness.Keyed
structure Wv (g : Oracles) (t : Task Tri) (own : Sit → OutputShares) (q₀ : Sit → PostCommit Tri (Option ReadyBatch)) where
  (B : ℕ → Sit → Message Tri) (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (A : ℕ → Sit → List Ask) (cb : ℕ → Vals)
  (lw lz : Sit → Vals)
  first : ∀ j, q 0 j = q₀ j
  flies : ∀ n ≤ 5, ∀ j, ∃ m k, q n j = .send m k ∧ m.body (own j) = B n j ∧
    if n = 3 then ∃ y, m.step = .testValue y ∧ (List.range 32).countP (y · ≠ none) = 1 else ∀ y, m.step ≠ .testValue y
  late : ∀ n < 5, ∀ j m k, q n j = .send m k → ∀ r : Broadcast Tri, r.list = listOf t (wf t n) (B n) →
    let l := if m.spread then handOf t (wf t n) (B n) j false else r.list
    (m.lists → l j = (B n j).entry j) ∧ servedW g (k r l) = (A (n + 1) j, q (n + 1) j)
  asks : ∀ n ≤ 5, ∀ j (s : State Tri) a, loggedW g s a (A n j) = s
  taken : fit Tri.point t.parties t.f (listOf t (wf t 4) (B 4)) = some cb ∧ (cb 0 0).1 = 1
  values : ∀ j, (B 1 j).toCoordinator = lw j ∧ (B 4 j).entry j = listOf t (wf t 4) (B 4) j ∧ (B 5 j).toCoordinator = lz j
theorem wave_values (g : Oracles) (own : Sit → ℕ × OutputShares) (p : Sit → ReadyBatch) (D₀ : Transcript Tri) (m : Bytes) (kd : Kind D₀.task) {P : Pick}
    (hgo : ∀ j, GoesAt g own p D₀ m P j) : ∃ V : Wv g D₀.task (fun j => (own j).2) (waveQ₀ g p D₀ [0] m),
      V.lw = (fun j => cut (0, 1536 * 1) (signW (p j).A [0] (own j).2)) ∧ V.lz = fun j => Keyed.zAt P.c (own j).2 := by
  have hold := kd.old
  set q₀ := waveQ₀ g p D₀ [0] m
  set o := fun j => (own j).2
  have hq : ∀ j, EveryL (Calm1L D₀.task) AnyAsk (q₀ j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).1
  have hk : ∀ j, Kinds (waveKinds D₀.task) (q₀ j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).2
  have hfly : ∀ n ≤ 5, ∀ j, ∃ f k, lqW g D₀.task univ o q₀ n j = .send f k :=
    fun n hn j => fly_of_nofailW D₀.task g _ _ _ hq hk univ (show n < 6 by omega) j (wave_nofail_of g own p D₀ [0] m (fun j => (hgo j).go) n hn j)
  have calm := lcalm_ofW D₀.task g o q₀ 5 hq (fun n hn j _ => by rw [hold]; exact hfly n hn.le j)
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofW D₀.task g _ _ _ hq hk _ n i j hi hj)
  rw [hold] at calm
  choose c1 c2 c3 c4 h1 h2 pk h3 h4 ac using hgo
  have hl (j) : liveW g D₀.task (p j) [0] (muAt g (p j) m) (c2 j) ≠ [] := by rw [liveW_of _ (pk j)]; simp
  have ht (j) : takenW g D₀.task (p j) [0] (muAt g (p j) m) (c2 j) (c4 j) ≠ [] := by rw [takenW_of _ (pk j) (ac j)]; simp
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
      rw [body 3 u.le, (G3 i).2, if_pos (mem i), liveW_of _ (pk i)]; exact van_one _
    · rw [if_neg (by simp [(G4 i).1])]
      refine lst 4 _ _ rfl i ?_
      rw [body 4 u.le, (G4 i).2, if_pos (mem i), liveW_of _ (pk i)]; exact van_one _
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
  refine ⟨⟨B, lqW g D₀.task univ o q₀, fun n j => (lateAtW g D₀.task univ o q₀ n j).1, c4 j₀,
    fun j => cut (0, 1536 * 1) (signW (p j).A [0] (own j).2), fun j => Keyed.zAt P.c (own j).2, fun j => ?_, fun n u j => ⟨_, _, e n u j, (body n u j).symm, ?_⟩,
    fun n u j m' k' a r hr => ?_, fun n u j => (blind n u j).1, ⟨l4 j₀ ▸ h4 j₀, ac j₀⟩, fun j => ⟨?_, ?_, ?_⟩⟩, rfl, rfl⟩
  · obtain ⟨f', k', a, -⟩ := waveQ₀_fly g p D₀ [0] m j
    simp only [lqW, lateAtW, q₀, a]; rfl
  · rcases cases5 u with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_neg (by decide), (F0 j).2.2.2.1]; nofun
    · exact (if_neg (by decide)).mpr (F1 j).2.2.2.1
    · rw [if_neg (by decide), (F2 j).2.2]; nofun
    · refine (if_pos rfl).mpr ⟨_, (F3 j).2.2, ?_⟩
      rw [show (32 : ℕ) = 31 + 1 from rfl, List.range_succ_eq_map, List.countP_cons_of_pos (by simp [chalW_of _ (pk j)]), List.countP_eq_zero.2]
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
  · rw [body 1 (by omega), (G1 j).2]; rfl
  · rw [l4 j, ent 4 (by omega)]
  · rw [body 5 le_rfl, G5 j, takenW_of _ (pk j) (ac j), Keyed.zAt]
    refine congrArg ofQ (funext fun k => ?_)
    rw [byTry_one, byTry_one]
    unfold signZ
    rw [chalW_of _ (pk j)]
end
section
open MoulinHelped.ByteMove.Run.OnBytes
open MoulinHelped.Witness (servedW loggedW settle_servedW loggedW_runs)
variable {o : Oracles} {t : Task Tri}
variable {own : Sit → OutputShares} {q₀} (V : Wv o t own q₀) (no : ℕ) (past : List (Broadcast Tri))
def WRun (z : GameState Tri) (j : Sit) (e n : ℕ) : Prop := ∃ x ∈ z.2.runs[e]?, x.party = j ∧ x.own = (no, own j) ∧ x.transcript.task = t ∧ x.transcript.past.drop n = past ∧
  x.log.map (·.2) = ((List.range (n + 1)).map (V.B · j)).reverse ∧ ∃ m k, V.q n j = .send m k ∧ x.wait = some k ∧ x.log.head? = some (m, V.B n j)
variable {V no past}
theorem wave_next {z j e n} {r : Broadcast Tri} (u : n < 5) (R : WRun V no past z j e n) (hr : r.list = listOf t (wf t n) (V.B n)) :
    ∃ z', Sup o ((StepCall.next e r ⟨fun _ => none, handOf t (wf t n) (V.B n) j, ∅⟩).answer z) (.sent (V.B (n + 1) j), z') ∧ WKeeps e z z' ∧
      WRun V no past z' j e (n + 1) ∧ ∃ x ∈ (stepsOf z')[e]?,
        if n + 1 = 3 then ∃ y, x = .testValue y ∧ (List.range 32).countP (y · ≠ none) = 1 else ∀ y, x ≠ .testValue y := by
  obtain ⟨w, s⟩ := z
  obtain ⟨x, hx, x1, x2, x3, x4, x5, m, k, qm, xw, xl⟩ := R
  obtain ⟨t2, sv⟩ := V.late n u j m k qm r hr
  obtain ⟨f, k₂, e₂, bd, gv⟩ := V.flies (n + 1) u j
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have hk := heard_ok x r ⟨fun _ => none, handOf t (wf t n) (V.B n) j, ∅⟩ xw xl (by rw [x1]; exact t2) rfl
  let a' : OnlineRun Tri := { x with wait := none, transcript := ⟨x.transcript.task, r :: x.transcript.past⟩ }
  let s₁ : State Tri := { s with runs := s.runs.set e a' }
  have h₁ : s₁.runs[e]? = some a' := List.getElem?_set_self lt
  have bd' : f.body a'.own.2 = V.B (n + 1) j := (congrArg (fun y : ℕ × OutputShares => f.body y.2) x2).trans bd
  have h₂ : (flown s₁ e a' f k₂).runs[e]? = some (a'.send f (f.body a'.own.2) k₂ s₁.tags).1 := List.getElem?_set_self (by simpa [s₁] using lt)
  refine ⟨(w, flown s₁ e a' f k₂), ?_, ⟨rfl, rfl, rfl, rfl, fun y m => ?_, by simp [flown, s₁], fun e' ne => ?_⟩,
    ⟨_, h₂, x1, x2, x3, x4, ?_, f, k₂, e₂, rfl, congrArg (fun y => some (f, y)) bd'⟩, f.step, by simp [stepsOf, h₂, Run.send], gv⟩
  · simp only [StepCall.answer, Option.mem_def.1 hx, hk]
    refine OnBytes.sup_map (fun r : Response Tri × State Tri => (r.1, w, r.2)) (a := (_, _)) ?_
    unfold Sup
    rw [Sum.elim_inr, settle_servedW o e a' _ _ h₁, sv, V.asks (n + 1) u, e₂, ← bd']
    exact sup_eq (Witness.late_fly o _ e a' h₁ f k₂)
  · simp only [flown, Run.send]; split_ifs; exacts [List.mem_cons_of_mem _ m, m]
  · simp only [flown, s₁]; rw [List.getElem?_set_ne ne.symm, List.getElem?_set_ne ne.symm]
  · rw [List.range_succ, List.map_append, List.reverse_append, ← x5]; exact congrArg (· :: _) bd'
end
open MoulinHelped.Byte MoulinHelped.Approvals MoulinHelped.ByteMove.Run.Gate
open MoulinHelped.ByteMove.Run.Ideal (table)
open MoulinHelped.ByteMove.Run.OnBytes (Sup sup_eq does_of)
open MoulinHelped.Witness (waveQ muAt)
variable {o : Oracles} {rid : Dig} {L : Low2 Below o (table rid)} {tab : Wit.Tab kit} (sd : OnBytes.Sound tab L.toLow) {K : Bytes → Prop} {r₀ : Report}
  {d : Hosts Tri} {z z' : Z} {j : Sit} {msg : Bytes}
variable {t : Task Tri} {own : Sit → OutputShares} {q₀} (V : Wv o t own q₀) (L tab K r₀ msg) (parts : List Bytes) (no base : ℕ) (past : List (Broadcast Tri)) (z₀ : GameState Tri)
def Seated (d : Hosts Tri) (w : Wires Tri) (m : Below) (j : Sit) (n : ℕ) : Prop := (∃ τ ∈ d.traces[6 + j.val]?, Tr rid 100 parts false r₀ j (19 + n) τ) ∧
  (∃ l ∈ w.links[6 + j.val]?, WLink t j (base + j) n l ∧ l.last = V.B n j ∧ l.isOpen = decide (n ≠ 5)) ∧ WRun V no past (L.core m) j (base + j) n
def Phase (n : ℕ) (D : Finset Sit) : Prop := ∃ d w m, Rch tab d (w, m) ∧ Lay K r₀ msg univ univ d ∧
  ((L.core m).1 = z₀.1 ∧ (L.core m).2.stored = z₀.2.stored ∧ (L.core m).2.reports = z₀.2.reports) ∧ ∀ j, Seated L r₀ V parts no base past d w m j (lvl n D j)
variable {V L tab K r₀ msg parts no base past z₀}
include sd
theorem phase_all (k : Script.Kind t) (nx : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = false → Sup o ((StepCall.next e r p).answer (L.core m)) (y, z) →
      ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m')
    (kn : ∀ n < 5, K (viewIn rid (119 + n) (commonOf t (wf t n) (V.B n) fun _ => zeros 64)))
    (H : Phase L tab K r₀ msg V parts no base past z₀ 0 ∅) : Phase L tab K r₀ msg V parts no base past z₀ 5 ∅ := by
  refine all_rounds (N := 5) (fun n u D j hj ⟨d, w, m, r, y, c, q⟩ => ?_) (fun n _ ⟨d, w, m, r, y, c, q⟩ => ⟨d, w, m, r, y, c, fun j => lvl_next n j ▸ q j⟩) H 5 le_rfl
  obtain ⟨⟨τ, hτ, T⟩, ⟨l, hl, W, last, op⟩, R⟩ := q j
  rw [lvl_out hj] at T W last op R
  obtain ⟨x, l', m', mv, ⟨kp, R'⟩, W', last', op', -⟩ := wave_reply (L := L) (s := m) (B := V.B) (Q := fun z => WKeeps (base + j) (L.core m) z ∧
      WRun V no past z j (base + j) (n + 1)) k u hl W (op.trans (by simp; omega)) last (fun _ => ⟨_, V.taken⟩) fun l' s₁ r a sh cs hr => by
    obtain ⟨z', sp, kp, R', st⟩ := wave_next u R hr
    obtain ⟨m', a', cm, -⟩ := nx l' r _ s₁ _ _ z' a sh (cs ▸ sp)
    exact ⟨m', a', cm ▸ ⟨kp, R'⟩, cm ▸ kp.2.2.2.2.2.1, cm ▸ kp.2.1, cm ▸ st⟩
  have ns : ¬ τ.stores := by simp [Trace.stores, T.joins]
  have r' := gate_reply sd r hτ T.live (fun s => (ns s).elim) mv
  obtain ⟨T', ins⟩ := T.next (a := commonOf t (wf t n) (V.B n) fun _ => zeros 64) (b := privateOf t (wf t n) (V.B n) (fun _ _ => []) j)
    (fun e => by omega) nofun nofun
  rw [Wit.Pass.Held.replied, if_neg (by simp [ns])] at r'
  refine ⟨_, _, m', r', ⟨fun x mx => (List.mem_append.1 mx).elim (fun mx => ?_) (y.seen x), y.disk, y.has, y.rosters, y.vouched, y.opened⟩,
    ⟨kp.1.trans c.1, kp.2.1.trans c.2.1, kp.2.2.1.trans c.2.2⟩, fun i => ?_⟩
  · rcases ins x mx with rfl | ⟨e, -⟩
    exacts [by rw [← Nat.add_assoc]; exact kn n u, by omega]
  · by_cases e : i = j
    · subst e; rw [lvl_self]
      exact ⟨⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hτ).1, T'⟩, ⟨l', List.getElem?_set_self (List.getElem?_eq_some_iff.1 hl).1, W', last', op'⟩, R'⟩
    · have ne : j.val ≠ i.val := fun v => e (Fin.ext v.symm)
      obtain ⟨⟨τ', a, b⟩, ⟨x, a', b'⟩, x', c'⟩ := q i
      rw [lvl_other e]
      exact ⟨⟨τ', (List.getElem?_set_ne (by omega)).trans a, b⟩, ⟨x, (List.getElem?_set_ne (by omega)).trans a', b'⟩, x',
        (kp.2.2.2.2.2.2 _ (by omega)).trans c'.1, c'.2⟩
theorem open_all (k : Script.Kind t) {p : Sit → ReadyBatch} {D₀ : Transcript Tri} {w₀ m₀ d₀} {e cl : Sit → ℕ} {ρ : Bytes} (ht : D₀.task = t) (he : Injective e) (hb : base = z₀.2.runs.length)
    (hq : ∀ j, q₀ j = waveQ t j (p j) [0] msg (muAt o (p j) msg)) (hp : past = { request := ([0], msg) } :: D₀.past) (lm : msg.length < 2 ^ 100) (lρ : ρ.length = 64)
    (kp : ∀ j : Sit, (.ofNat 256 (Tri.point j) : Fin 256) ∈ (parts.getD 6 []).tail)
    (r : Rch tab d₀ (w₀, m₀)) (y : Lay K r₀ msg univ ∅ d₀) (c : L.core m₀ = z₀) (len : w₀.links.length = 6 ∧ d₀.traces.length = 6) (met : z₀.2.attemptsSpent = 0)
    (all : ∀ j, (∃ τ ∈ d₀.traces[cl j]?, Tr rid 100 parts false r₀ j 19 τ) ∧ (∃ l ∈ w₀.links[cl j]?, l.party = j ∧ l.task = t ∧ l.n = 19 ∧ l.runBelow = .inr (e j) ∧ l.sid = ρ ∧ l.attempts = 0) ∧
      ∃ a ∈ z₀.2.runs[e j]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = (no, own j) ∧ a.result = some (some (p j)) ∧ (p j).image 0 ≠ none) :
    Phase L tab K r₀ msg V parts no base past z₀ 0 ∅ := by
  have step : ∀ n ≤ 3, ∃ d w m, Rch tab d (w, m) ∧ Lay K r₀ msg univ (univ.filter (·.val < n)) d ∧
      ((L.core m).1 = z₀.1 ∧ (L.core m).2.stored = z₀.2.stored ∧ (L.core m).2.reports = z₀.2.reports) ∧ (L.core m).2.attemptsSpent ≤ n ∧
      (L.core m).2.runs.length = base + n ∧ (∃ A, w.links = w₀.links ++ A ∧ A.length = n) ∧ (∃ A, d.traces = d₀.traces ++ A ∧ A.length = n) ∧
      ∀ j : Sit, if j.val < n then Seated L r₀ V parts no base past d w m j 0 else (L.core m).2.runs[e j]? = z₀.2.runs[e j]? := by
    intro n u
    induction n with
    | zero => exact ⟨d₀, w₀, m₀, r, by simpa using y, by simp [c], by simp [c, met], by simp [c, hb], ⟨[], by simp⟩, ⟨[], by simp⟩, fun j => by simp [c]⟩
    | succ n ih =>
      obtain ⟨d, w, m, r, y, cs, mt, ln, ⟨A, hA, lA⟩, ⟨B, hB, lB⟩, q⟩ := ih (by omega)
      let j : Sit := ⟨n, u⟩
      obtain ⟨⟨τ, hτ, T⟩, ⟨l, hl, l1, l2, l3, l4, l5, l6⟩, a, ha, a1, a2, a3, a4, a5⟩ := all j
      have qj := q j
      rw [if_neg (lt_irrefl _)] at qj
      obtain ⟨f, kf, e0, bd, -⟩ := V.flies 0 (by omega) j
      obtain ⟨s', ds, b1, b2, b3, b4, b5, b6⟩ := does_open (o := o) (w := (L.core m).1) (m := msg) (qj.trans ha) a4 a5 (by show _ ≤ 32; omega)
        (by rw [a2, ht, a1, ← hq, ← V.first]; exact e0)
      have bd' : f.body a.own.2 = V.B 0 j := by rw [a3]; exact bd
      have hl' : w.links[cl j]? = some l := by rw [hA, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hl).1]; exact hl
      have hτ' : d.traces[cl j]? = some τ := by rw [hB, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hτ).1]; exact hτ
      obtain ⟨x, l', m', mv, cm, W, last, op⟩ := wave_opens (L := L) (s := m) k hl' l4 (l5 ▸ lρ) lm l1 l2 l3 l6 ds
      obtain ⟨d', r', y', t'⟩ := gate_wave sd r y hτ' T (small _ _ (l5 ▸ lρ) lm) (kp j) mv
      have lw : w.links.length = 6 + n := by rw [hA, List.length_append, len.1, lA]
      have ld : d.traces.length = 6 + n := by rw [hB, List.length_append, len.2, lB]
      refine ⟨d', _, m', r', by convert y' using 1; ext i; simp [j, Fin.ext_iff]; omega, by rw [cm]; exact ⟨cs.1, b1.trans cs.2.1, b2.trans cs.2.2⟩,
        by rw [cm]; exact b3.trans (by omega), by rw [cm, b4, ln]; rfl, ⟨A ++ [l'], by simp [hA], by simp [lA]⟩, ⟨B ++ [τ], by simp [t', hB], by simp [lB]⟩, fun i => ?_⟩
      have qi := q i
      have el (i) : e i < base := by obtain ⟨-, -, a, ha, -⟩ := all i; exact hb ▸ (List.getElem?_eq_some_iff.1 ha).1
      by_cases c₁ : i.val < n
      · rw [if_pos c₁] at qi; rw [if_pos (by omega)]
        obtain ⟨⟨τ', a, b⟩, ⟨x, a', b'⟩, x', c'⟩ := qi
        exact ⟨⟨τ', by rw [t', List.getElem?_append_left (by omega)]; exact a, b⟩, ⟨x, (List.getElem?_append_left (by omega)).trans a', b'⟩, x',
          by rw [cm]; exact (b5 _ (by have := el j; omega) (by omega)).trans c'.1, c'.2⟩
      by_cases c₂ : i = j
      · subst c₂; rw [if_pos (by simp [j])]
        have b7 := b6; rw [ln, show s' = (L.core m').2 by rw [cm]] at b7
        refine ⟨⟨τ, by rw [t', ← show d.traces.length = 6 + j.val from ld]; simp, T⟩,
          ⟨l', by rw [← show w.links.length = 6 + j.val from lw]; simp, ln ▸ W, last.trans bd', op⟩, _, b7, a1, a3, a2 ▸ ht, by rw [hp, a2]; rfl,
          congrArg (· :: []) bd', f, kf, e0, rfl, congrArg (fun y => some (f, y)) bd'⟩
      · rw [if_neg c₁] at qi; rw [if_neg fun v => c₂ (Fin.ext (by simp [j]; omega)), cm]
        exact (b5 _ (he.ne c₂) (by have := el i; omega)).trans qi
  obtain ⟨d, w, m, r, y, cs, -, -, -, -, q⟩ := step 3 le_rfl
  exact ⟨d, w, m, r, by convert y using 1; ext i; simp [show i.val < 3 from i.2], cs, fun j => (if_pos j.2).mp (q j)⟩
end MoulinHelped.ByteMove.Run.Sign.Keyed
