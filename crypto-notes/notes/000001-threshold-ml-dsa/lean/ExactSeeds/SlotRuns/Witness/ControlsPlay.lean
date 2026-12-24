import ExactSeeds.SlotRuns.Witness.ControlsPlayBatch
/-! # The game on slots can be played

Four holders share a key, and holder 0 is corrupt. A short program makes one batch, has holder 1 approve a message, and starts one run at
the three honest holders. They pass the round of approval and send a packed Top. The four points of each bundle decode to the high bits
of the attempt, and the message is then marked as signed. Nothing is released. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness.Choices
open Classical Finset Function Common Engine
open Protocol (State Local MayStart Started partsOf newOf)
open Shares.Witness (leaves_bind Goes)
variable {σ : Slots} {G : Engine (four σ true)} {ρ : Rule} (x : Choices G ρ) (W : World)

/-- The sum of the MACs toward `i`, from the known keys of holder 0 and the answer `o` of holder 1. -/
def sums (g g₀ : G.Dg) (o : G.Answer ρ) (i : G.H) : G.Mac := ∑ j ∈ x.request.S.erase i,
  if j = 0 then (x.passed g).streams.mac g₀ j i else match o with | .macs y => y i | _ => 0
/-- The program. It gives the decoded bits of Top if the three honest holders have sent a message. -/
def play (a : Fin G.most) (pk : Online.Key) : G.Caller ρ W (Option (Fin (6 * 256) → Fin 4 → ZMod 2)) :=
  x.prepare W fun g => ask W (.plain (.approve 1 x.msg)) >>= fun _ => ask W (.start 1 x.request x.plan) >>= fun o =>
  ask W (.start 2 x.request x.plan) >>= fun _ => ask W (.start 3 x.request x.plan) >>= fun _ => x.naming W g >>= fun g₀ =>
  ask W (.approved 1 0 (x.sums g g₀ o 1)) >>= fun o₁ => ask W (.approved 2 0 (x.sums g g₀ o 2)) >>= fun o₂ =>
  ask W (.approved 3 0 (x.sums g g₀ o 3)) >>= fun o₃ =>
  pure (match o₁, o₂, o₃ with
    | .sent _, .sent _, .sent _ => some (readAll pk.2 (x.view g g₀) a (x.packets pk g g₀ ![.refused, o₁, o₂, o₃]))
    | _, _, _ => none)
/-- The program calls `H'` once, starts three runs, makes one offer and has three approvals tested. -/
theorem play_counts (a pk) : Counts.Bound (G := G) ⟨1, 3, 1, 0, 3⟩ (x.play W a pk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> iterate 18 refine calls_step rfl fun _ => ?_
  all_goals trivial

/-- The state of the rules after the approval of holder 1, and after a holder passes the round of approval. -/
def approve (st : St ρ) : St ρ := put st 1 { st.party 1 with approves := x.msg :: (st.party 1).approves }
def admit (st : St ρ) (i : Fin 4) : St ρ :=
  let st' := put st i { st.party i with
    runs := (st.party i).runs.set 0 ⟨x.request, true, [], true⟩, tokens := (x.msg, univ, {0, 1}) :: (st.party i).tokens }
  if st.settled (0, 0) = none then { st' with settled := update st.settled (0, 0) (some x.msg), signed := x.msg :: st.signed } else st'
theorem approve_own (st : St ρ) : ((x.approve st).party 1) = { st.party 1 with approves := x.msg :: (st.party 1).approves } := by
  simp only [approve, put, update_self]
theorem approve_other (st : St ρ) {j : Fin 4} (n : j ≠ 1) : (x.approve st).party j = st.party j := update_of_ne n ..
theorem admit_party (st : St ρ) {i j : Fin 4} (n : j ≠ i) : (x.admit st i).party j = st.party j := by
  unfold admit; split_ifs <;> exact update_of_ne n ..
theorem admit_own (st : St ρ) (i : Fin 4) : ((x.admit st i).party i).runs = (st.party i).runs.set 0 ⟨x.request, true, [], true⟩ := by
  unfold admit; split_ifs <;> simp [put]
theorem admit_values (st : St ρ) (i : Fin 4) : (x.admit st i).values = st.values ∧ (x.admit st i).given = st.given := by
  unfold admit; split_ifs <;> exact ⟨rfl, rfl⟩
theorem admit_again {st : St ρ} (h : st.settled (0, 0) ≠ none) (i : Fin 4) :
    (x.admit st i).settled = st.settled ∧ (x.admit st i).signed = st.signed := by
  rw [admit, if_neg h]; exact ⟨rfl, rfl⟩

variable (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams)
/-- A start calls `H'` on the name of the run, and shows MACs only. -/
theorem host_macs (l : 1 ≤ G.most) (g R) {st : St ρ} {i : Fin 4} (n : i ≠ 0) (may : MayStart (four σ true) st i x.request) (T) :
    Leaves (fun r => ∃ g₀, r.2 (.name ((x.passed g).naming x.request x.plan)) = some g₀ ∧
      (∀ v, T (.name ((x.passed g).naming x.request x.plan)) = some v → g₀ = v) ∧
      r.1 = (.macs fun v => if i ∈ x.request.S ∧ v ∈ x.request.O.erase i then (hid.mix {0} (x.passed g).streams).mac g₀ i v else 0,
        x.running g (update R i (R i ++ [some (false, x.view g g₀)])), x.start st i))
    ((host W cap a s hid (.inr (.start i x.request x.plan)) (x.running g R, st)).serve (keeps G.uniform) T) := by
  simp only [host, acts, front, parties, x.rules_start W cap a s n may (by simp)]
  rw [if_pos ⟨l, l, by simp [request]⟩]
  simp only [pure_bind, show x.request.again = false from rfl, Bool.not_false, and_self, if_true, serve_seq, serve_call, keeps]
  split
  · rename_i v e
    exact ⟨v, e, fun _ e' => Option.some.inj (e.symm.trans e'), rfl⟩
  · rename_i e
    exact fun v => ⟨v, (update_self (Hash.name ((x.passed g).naming x.request x.plan)) (some v) T :), fun _ e' => (by cases e.symm.trans e'), rfl⟩
theorem rules_admit {st : St ρ} {i : Fin 4} (run : (st.party i).runs[0]? = some ⟨x.request, false, [], true⟩)
    (one : ∃ y ∈ (st.party 1).runs, y.req = x.request) (hash) :
    memory (G := G) (Q := W.Q ⊕ G.Hash) (R := Two W.R Hash.Ans) ρ {0} cap hash a s (.approved i 0) st = pure (.done, x.admit st i) := by
  simp only [memory, run]
  refine (if_pos fun j hj n => ?_).trans ?_
  · obtain rfl : j = 1 := by simpa [request, show j ≠ 0 by simpa using n] using hj
    exact one
  · simp only [Protocol.settle, request, List.foldlM_cons, List.foldlM_nil, admit]
    split_ifs <;> rfl
/-- A holder that gets the true sum of MACs sends the message of its first view. -/
theorem host_admit {g g₀ R} {st : St ρ} {i : Fin 4} {y : G.Mac} (mem : (R i)[0]? = some (some (false, x.view g g₀)))
    (ok : y = ∑ j ∈ x.request.S.erase i, (hid.mix {0} (x.passed g).streams).mac g₀ j i)
    (run : (st.party i).runs[0]? = some ⟨x.request, false, [], true⟩) (one : ∃ y ∈ (st.party 1).runs, y.req = x.request) :
    host W cap a s hid (.inr (.approved i 0 y)) (x.running g R, st) = pure (.sent (x.said a s hid g g₀ st.values i), x.running g
      (update R i ((R i).set 0 (if (x.view g g₀).Goes (image a.2 s) then some (true, x.view g g₀) else none))), x.admit st i) := by
  simp only [host, acts, front, parties, show ((x.running g R).runs i)[0]? = _ from mem, pure_bind, x.rules_admit W cap a s run one]
  exact (if_pos ok).trans ((x.admit_values st i).1 ▸ rfl)
/-- The sums of the program are the true ones. -/
theorem sums_eq (g g₀ : G.Dg) (i : Fin 4) :
    x.sums g g₀ (.macs fun v => if 1 ∈ x.request.S ∧ v ∈ x.request.O.erase 1 then (hid.mix {0} (x.passed g).streams).mac g₀ 1 v else 0) i =
      ∑ j ∈ x.request.S.erase i, (hid.mix {0} (x.passed g).streams).mac g₀ j i := by
  refine sum_congr rfl fun j hj => ?_
  split_ifs with z
  · simp [Streams.mix, z]
  · obtain rfl : j = 1 := by simpa [request, z] using (mem_erase.1 hj).2
    exact if_pos ⟨(mem_erase.1 hj).2, mem_erase.2 ⟨(mem_erase.1 hj).1.symm, mem_univ _⟩⟩

variable {cap}
/-- **The run reaches a packed Top.** Whatever the slots of the request, the streams, the draws and the oracle are, the three honest holders
send Top. Their points and those of the corrupt holder decode to the bits of the high part `w₁` of the attempt, and the message is marked
as signed. -/
theorem play_top (V : G.Valid) (top : ∀ k i, G.packs .two (.top k i)) (c : ({0} : Finset G.H) ⊆ G.plus.1) (l : 0 < G.most) (cp : 1 ≤ cap) :
    Leaves (fun y => y.1 = some (fun k i => bitOf (tops (a.2.app (modq (y.2.2.values.nonce (0, 0)))) k) i) ∧
        y.2.2.signed = [x.msg] ∧ y.2.2.given = [])
      (ends ρ W {0} cap a s hid (x.play W ⟨0, l⟩ (a, image a.2 s))) := by
  refine x.prepare_leaves W cap a s hid cp fun g h T => .plain (s' := (x.running g fun _ => [], x.approve (ready h))) rfl ?_
  refine .step (x.host_macs W cap a s hid l g _ (by simp) (x.mayStart (by simp [approve_own, ready_free])
    (by simp [approve_own, ready_free]) rfl (fun _ => by simp [approve_own]) (by simp)) T) ?_
  rintro ⟨_, T⟩ ⟨g₀, e, -, rfl⟩
  refine .step (x.host_macs W cap a s hid l g _ (by simp) (x.mayStart (by simp [start_other, approve_other, ready_free])
    (by simp [start_other, approve_other, ready_free]) rfl (by simp) (by simp)) T) ?_
  rintro ⟨_, T⟩ ⟨_, e, same, rfl⟩
  obtain rfl := (same _ ‹_›).symm
  refine .step (x.host_macs W cap a s hid l g _ (by simp) (x.mayStart (by simp [start_other, approve_other, ready_free])
    (by simp [start_other, approve_other, ready_free]) rfl (by simp) (by simp)) T) ?_
  rintro ⟨_, T⟩ ⟨_, e, same, rfl⟩
  obtain rfl := (same _ ‹_›).symm
  refine x.naming_again W cap a s hid e ?_
  generalize hs : x.start (x.start (x.start (x.approve (ready h)) 1) 2) 3 = st
  have runs (i : Fin 4) (n : i ≠ 0) : (st.party i).runs = [⟨x.request, false, [], true⟩] := by
    subst hs; fin_cases i
    · exact absurd rfl n
    all_goals simp [start_other, start_own, approve_own, approve_other, ready_runs]
  have val : st.values = h ∧ st.given = [] ∧ st.signed = [] ∧ st.settled (0, 0) = none := by subst hs; exact ⟨rfl, rfl, rfl, rfl⟩
  refine .plain (x.host_admit W cap a s hid (g₀ := g₀) (by simp) (x.sums_eq hid g g₀ _)
    (by simp [runs]) (by simp [runs])) ?_
  refine .plain (x.host_admit W cap a s hid (g₀ := g₀) (by simp) (x.sums_eq hid g g₀ _)
    (by simp [admit_party, runs]) (by simp [admit_own, runs])) ?_
  refine .plain (x.host_admit W cap a s hid (g₀ := g₀) (by simp) (x.sums_eq hid g g₀ _)
    (by simp [admit_party, runs]) (by simp [admit_party, admit_own, runs])) ?_
  have one : (x.admit st 1).settled (0, 0) ≠ .none ∧ (x.admit st 1).signed = [x.msg] := by simp [admit, val]
  have two := x.admit_again one.1 2
  have three := x.admit_again (st := x.admit (x.admit st 1) 2) (two.1 ▸ one.1) 3
  refine ⟨congrArg some (funext₂ fun k i => ?_), three.2.trans (two.2.trans one.2), by simp only [admit_values, val]⟩
  simp only [admit_values, val]
  refine read_all (A := a.2) (d := ⟨Wire.value a.2 s h, (x.passed g).named⟩) (t := hid.mix {0} (x.passed g).streams) (a := ⟨0, l⟩)
    (x.view_top _ g g₀) (packsTop V top) (x.view_active g g₀) ?_ (fun j _ => x.packets_eq a s hid c fun z => ?_) k i
  · have := (V.packs _ _ (top 0 0)).1.few
    change 1 + _ ≤ 4; change _ ≤ 2 at this; omega
  · fin_cases j
    exacts [absurd rfl z, rfl, rfl, rfl]
/-- The same in the game: with chance one the program decodes Top, its message is marked as signed, and no pair is released. -/
theorem play_signs (V : G.Valid) (top : ∀ k i, G.packs .two (.top k i)) (c : ({0} : Finset G.H) ⊆ G.plus.1) (l : 0 < G.most) (cp : 1 ≤ cap) :
    Leaves (fun y => y.1 ≠ none ∧ y.2 = ([x.msg], [])) (G.onShares ρ W {0} cap a s (x.play W ⟨0, l⟩ (a, image a.2 s))) := by
  rw [onShares_eq]
  exact fun hid => leaves_bind (k := fun y => pure _) (x.play_top W a s hid V top c l cp) fun y h =>
    ⟨by simp [h.1], Prod.ext h.2.1 h.2.2⟩
end ExactSeeds.SlotRuns.Witness.Choices
