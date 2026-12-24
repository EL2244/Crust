import Refine.SeedEngineFirm.Statement.MetRun
import Refine.SeedEngineFirm.Witness.Run.Party
import Refine.SeedEngineFirm.Witness.Last.Passes
import Refine.SeedEngineFirm.Proof.BuiltRules
import Refine.SeedEngineFirm.Proof.Honest.Run.Wires
/-! # Four holders play a run from its start to the reveal of its check -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Run
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
open Build (word vec vec_val word_val)
open Full (lone)
open Common (Bytes)
open Refine.SeedEngineFirm.Proof.Fit
open Met.Plans Honest Honest.Whole
open Met.Whole (Mine)
open Met.Audits (zeros oneName nought zeros_bytes)
variable {aes : Cipher} {k : ℕ → keys.Keys} {T : Table} {x y : ℕ → Member} {D D' : Desk} {m : ℕ → Bytes} {e : Vec}

theorem mem15 {j : ℕ} : j ∈ members (preparers N) ↔ j < 4 := Whole.mem15

/-! ## Steps -/
/-- The four holders have come to the states x together, and each has followed its machine. -/
def Play (aes : Cipher) (k : ℕ → keys.Keys) (T : Table) (x : ℕ → Member) (D : Desk) (o : Option (ℕ → Bytes)) : Prop :=
  (∃ z, (∀ j < 4, z j = x j) ∧ Together aes k T N z D o) ∧ ∀ j < 4, Ran aes (k j) (x j)
theorem Play.send (h : Play aes k T x D none) (q : ∀ j < 4, (x j).send aes (k j) = .ok (.ok (m j), y j) ∧ Within (y j).mem (pointsOf T j)) :
    Together aes k T N y D (some m) ∧ ∀ j < 4, Ran aes (k j) (y j) :=
  let ⟨⟨_, ez, c⟩, n⟩ := h
  ⟨.send _ _ _ _ _ c fun j hj => ez j (mem15.1 hj) ▸ q j (mem15.1 hj), fun j hj => .send _ _ _ (n j hj) (q j hj).1⟩
theorem replied {replies} (h : Together aes k T N x D (some m) ∧ ∀ j < 4, Ran aes (k j) (x j))
    (a : answer N D ((listed (preparers N)).map m) [] = (.ok replies, D')) (q : ∀ j < 4,
      (x j).take aes (k j) replies[rank (x j)]! = .ok (.ok (), y j) ∧ Within (y j).mem (pointsOf T j) ∧ (y j).now = .Working) : Play aes k T y D' none :=
  ⟨⟨y, fun _ _ => rfl, .reply _ _ _ _ [] _ _ _ h.1 a fun j hj => (q j (mem15.1 hj)).imp_right (·.1)⟩,
    fun j hj => .take _ _ _ (h.2 j hj) (q j hj).1 (by simp [(q j hj).2.2])⟩
theorem Play.gifts {y : ℕ → Party} (h : Play aes k T x D none) (g : ∀ j < 4, Gift (x j).toParty (y j) ∧ Within (x j).mem (y j).mem ∧
    (y j).mem.handed = (x j).mem.handed) : Play aes k T (fun j => (x j).on (y j)) D none := by
  obtain ⟨⟨z, ez, c⟩, n⟩ := h
  have few i (hi : i ≤ 4) : ∃ u, (∀ j < 4, u j = if j < i then (x j).on (y j) else x j) ∧ Together aes k T N u D none := by
    induction i with
    | zero => exact ⟨z, by simpa using ez, c⟩
    | succ i ih =>
      obtain ⟨u, eu, c⟩ := ih (by omega)
      have e : u i = x i := (eu i hi).trans (if_neg (lt_irrefl i))
      refine ⟨_, fun j hj => ?_, .alone _ _ _ i ((x i).on (y i)) c (mem15.2 hi) (by rw [e]; exact .gift _ (g i hi).1 fun p _ => congrFun (g i hi).2.2 p)⟩
      by_cases q : j = i
      · simp [q]
      · rw [Function.update_of_ne q, eu j hj]
        exact if_congr (by omega) rfl rfl
  obtain ⟨u, eu, c⟩ := few 4 le_rfl
  exact ⟨⟨u, fun j hj => (eu j hj).trans (if_pos hj), c⟩, fun j hj => .gift _ _ (n j hj) (g j hj).1 (g j hj).2.1⟩
/-- The coordinator answers a round with no reveal, and each party reads its reply. -/
theorem answers (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) {r} (K : Keys k N) (h : Together aes k T N x D (some m))
    (d : ∀ j < 4, (x j).done + 1 = r ∧ (x j).now = .Working) (no : revealIn N r = none) :
    ∃ replies D', answer N D ((listed (preparers N)).map m) [] = (.ok replies, D') ∧
      ∀ j < 4, replies[rank (x j)]!.length = repliedFirm N r j ∧ ∀ i (hi : i < (places N r).length), let p := (places N r)[i]
        ∃ e, decode (step N p).ring (step N p).count.val (Desk.shownAt N ((listed (preparers N)).map m) r p) = some e ∧
          (x j).openedAt replies[rank (x j)]! i = some (e, .none) := by
  obtain ⟨C, S, h⟩ := stands W A L h K
  have I j (hj : j ∈ members (preparers N)) : Pair.InRound (x j) D (m j) := by
    obtain ⟨-, -, -, p⟩ := inv W A L (K.2 j hj) (S j hj)
    have n := (d j (mem15.1 hj)).2
    cases p with
    | round q => exact q
    | _ => simp_all
  obtain ⟨n, e, -⟩ := h.resolve_left fun q => nomatch (d 0 (by decide)).2.symm.trans (q.2 0 (mem15.2 (by decide)))
  have := (I 0 (mem15.2 (by decide))).even.1 _ e
  obtain ⟨u, o, q⟩ := desk_round (r := r) firmN (fun j hj => ⟨(C.good hj).1, (Proof.safeFirm_holds W X aes A L _ (C.each j hj).1).2.1.elim fun _ => Pair.logs_of,
    (C.each j hj).2.1, (C.each j hj).2.2, (d j (mem15.1 hj)).1, I j hj⟩) (by rw [e, this, (d 0 (by decide)).1]) (b := []) (c2.2.2.2.2.2 r).symm
  rw [Proof.Desk.ending, no] at q
  refine ⟨_, _, q, fun j hj => ?_⟩
  have hj := mem15.2 hj
  obtain ⟨-, p, me⟩ := C.each j hj
  obtain ⟨a, b, -⟩ := reply_reads (C.good hj).1 (I j hj) (rank_at (m := m) (C.good hj).1 p me) (by rw [p]; exact q)
  rw [p, (d j (mem15.1 hj)).1] at a b
  rw [me] at a
  exact ⟨a, b⟩

/-! ## The table -/
/-- All points, the values that they share, and the reply e. -/
def table (aes : Cipher) (k : ℕ → keys.Keys) (e : Vec) : Table :=
  ⟨fun j => pts aes (k j) e, fun w => epsilon (Shared N (node N w).ring 1 0 15 1 fun j => pts aes (k j) e w), Function.update noVecs 0 e, noVecs⟩
theorem At.covers {gone u j} {a : Mem} (h : At aes (k j) e gone u a) (hu : u = noVecs ∨ u = Function.update noVecs 0 e) :
    Within a (pointsOf (table aes k e) j) := by
  refine ⟨fun w t => ?_, fun w t => ?_⟩
  · rw [h.1] at t ⊢
    exact (if_neg fun c => t (if_pos c)).symm
  · rw [h.2] at t ⊢
    rcases hu with rfl | rfl
    exacts [(t rfl).elim, rfl]
theorem unique {w y v v'} (h : w < 4) (a : Shared N (node N w).ring 1 0 15 1 y v) (b : Shared N (node N w).ring 1 0 15 1 y v') : v = v' :=
  Last.unique (by interval_cases w <;> simp [c5]) ((shared_terms rfl).1 a) ((shared_terms rfl).1 b)
theorem valued : Valued (table aes k e) N := fun w hw v h => by
  rw [c1.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hw
  rw [Honest.Carries, if_neg (Honest.Run.not_last firmN c1.2.2.2.2.2.1), (c5.2.2.2.2.2.2.1 w hw).1, (c5.2.2.2.2.2.2.1 w hw).2] at h
  exact unique hw (epsilon_spec ⟨v, h⟩) h
theorem given_one : Shared N (node N 0).ring 1 0 15 1 (fun j => pts aes (k j) e 0) (.k [1]) := by
  have kit := kitB firmN.terms
  have v : Values .Bit 1 (.k [1]) := kit.values.2 ⟨⟨rfl, rfl⟩, fun a ha => by rw [List.mem_singleton.1 ha]; exact one_mem _⟩
  rw [c5.2.2.2.2.1 0 (by decide)]
  exact kit.shared v (fun _ _ => ⟨rfl, rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact one_mem _⟩) fun _ _ => .const ..
theorem value_one : (table aes k e).values 0 = .k [1] := unique (by decide) (epsilon_spec ⟨_, given_one⟩) given_one

/-! ## The run -/
theorem now {j k g d a v s t} {stage} (h : stage ≠ .Stopped := by nofun) : (st j k g stage d a v s t).now = .Working := if_neg h
theorem plays (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) (K : Keys k N) (M : ∀ j < 4, Mine (k j) j) : ∃ e x D m, (∀ j, (x j).done = 2) ∧
    Together aes k (table aes k e) N x D (some m) ∧ ∀ j < 4, Ran aes (k j) (x j) := by
  have : Nonempty Mem := ⟨⟨noVecs, noVecs, noVecs, noVecs, []⟩⟩
  choose! m0 j0 h0 using fun j (hj : j < 4) => opens (aes := aes) (M j hj)
  let m1 (j : ℕ) : Mem := { m0 j with points := Function.update (m0 j).points 0 (.k [1]) }
  choose! o1 h1 using fun j (hj : j < 4) => send1 (g := nought) (views := [nought]) (sent := [[]]) (m := m1 j) (M j hj) (j0 j hj .none).give
  have first e : Together aes k (table aes k e) N (fun j => st j (k j) nought .Sent 0 (m1 j) [nought] ([[]] ++ [o1 j]) none) (blank (bytes zeros.val) 1) (some o1) ∧
      ∀ j < 4, Ran aes (k j) (st j (k j) nought .Sent 0 (m1 j) [nought] ([[]] ++ [o1 j]) none) := by
    have t0 : Play aes k (table aes k e) (fun j => st j (k j) nought .Ready 0 (m0 j) [nought] [[]] none) (blank (bytes zeros.val) 1) none :=
      ⟨⟨_, fun _ _ => rfl, .open N zeros oneName (fun _ => zeros) _ firmN fun j hj => ⟨h0 j (mem15.1 hj), (j0 j (mem15.1 hj) e).covers (.inl rfl)⟩⟩,
        fun j hj => .open _ _ _ _ _ firmN (h0 j hj)⟩
    refine (t0.gifts (y := fun j => (st j (k j) nought .Ready 0 (m0 j) [nought] [[]] none).toParty.give 0 (.k [1])) fun j hj =>
      ⟨.give 0 .Bit 1 _ _ (by simp [Party.MayGive, IsWire, Party.Until, st, c1, c5]) (by simpa [st, c1] using one_typed) nofun nofun,
        ⟨fun w t => Function.update_of_ne (fun c => t ?_) .., fun _ _ => rfl⟩, rfl⟩).send fun j hj => ⟨h1 j hj, (j0 j hj e).give.covers (.inl rfl)⟩
    simp [st, c, (j0 j hj e).1]
  obtain ⟨r1, D1, d1, rd⟩ := answers W A L K (first .none).1 (r := 1) (fun _ _ => ⟨rfl, now⟩) (by simp [c3])
  have got j hj := (rd j hj).2 0 (by simp [c1])
  simp only [c1.2.1, List.getElem_cons_zero] at got
  obtain ⟨e, de, -⟩ := got 0 (by decide)
  have ea : ∃ a, e = .k [a] := by
    obtain ⟨⟨a, b⟩, -⟩ := (kitB firmN.terms).values.1 (⟨_, by simpa [c1, kept, word_val] using de⟩ : Values .Bit 1 e)
    obtain ⟨u, c⟩ := List.length_eq_one_iff.1 b
    exact ⟨u, c ▸ a⟩
  choose! g1 h2 using fun j (hj : j < 4) => take1 (aes := aes) (r := e) (M j hj) (rd j hj).1 (by
    obtain ⟨u, a, b⟩ := got j hj
    cases a.symm.trans de
    exact b)
  have is j hj := (j0 j hj e).give.after
  choose! o2 e2 hd h3 using fun j (hj : j < 4) => send2 (g := g1 j) (views := [nought] ++ [g1 j]) (sent := [[]] ++ [o1 j]) (M j hj) (is j hj) ea
  have cv j hj := ((is j hj).blind (hd j)).covers (.inr rfl)
  have t2 := (replied (first e) d1 fun j hj => ⟨h2 j hj, (is j hj).covers (.inr rfl), now⟩).send fun j hj => ⟨h3 j hj, cv j hj⟩
  obtain ⟨r2, D2, d2, rd2⟩ := answers W A L K t2.1 (r := 2) (fun _ _ => ⟨rfl, now⟩) (by simp [c3])
  choose! g2 h4 using fun j (hj : j < 4) => take2 (aes := aes) (g := g1 j) (m := { blinded aes (k j) (shows N 0 e (m1 j)) with handed := hd j })
    (views := [nought] ++ [g1 j]) (sent := [[]] ++ [o1 j] ++ [o2 j]) (label := tallyName nought 0 0) (e := e2 j) (M j hj)
    ((rd2 j hj).1.trans (by simp [repliedFirm, repliedTo, c1, c2, c4]))
  exact ⟨e, _, _, _, by exact fun _ => rfl,
    (replied t2 d2 fun j hj => ⟨h4 j hj, cv j hj, now⟩).send fun j hj => ⟨send3 (M j hj) (by exact (is j hj).3), cv j hj⟩⟩

end Refine.SeedEngineFirm.Met.Run
namespace Refine.SeedEngineFirm.Met
open Run Honest Refine.SeedEngine Refine.SeedEngine.Batch
open Build (vec_val word_val)
theorem runMet : RunMet := fun W => by
  obtain ⟨setup, seed, k, _, O, H⟩ := Whole.keys_exist
  obtain ⟨X, A, L⟩ : Lawful default := Witness.aligned _
  generalize (default : Cipher) = aes at A
  have K : Whole.Keys k N := ⟨⟨setup, seed, O⟩, fun j hj => (H j (mem15.1 hj)).1⟩
  obtain ⟨e, x, D, m, done, t, ran⟩ := plays W A L K fun j hj => (H j hj).2.1
  obtain ⟨R1, R2, R3, -⟩ := Builder.runRules _ may _ grows
  have no L : ¬ Builder.IsCopy N L := fun c => c1.2.2.2.2.2.2.2.2.2.2.1 c.1
  have G : Proceeds aes k (table aes k e) N x D (some m) := ⟨K, ⟨R1, R3 fun L _ c => (no L c).elim, R2⟩, t, fun j hj => ran j (mem15.1 hj)⟩
  have d j (_ : j ∈ members (preparers N)) : (x j).done + 1 = 3 := by rw [done]
  have g : GivenBefore (table aes k e) N 3 := by
    simp [GivenBefore, SharedIn, c1, c5, value_one, Plans.four]
    simpa [c5, table] using given_one (aes := aes) (k := k) (e := e)
  refine ⟨aes, N, k, _, x, D, m, 3, 0, [], ⟨X, A, L⟩, grew, G, d, by simp [c3], valued, g, Honest.Run.wires_shared W X aes A L _ _ _ _ _ _ _ G d valued g,
    ?_, (c2.2.2.2.2.2 3).symm, ?_⟩
  · simp only [c2, List.getElem!_cons_zero, List.mem_singleton, forall_eq]
    exact fun u h i hi => (no _ (h i hi).2).elim
  · simp [c1, c2, T, Slots.order, Slots.Multiplies, Rust.nats, vec_val, word_val, row, kept, Honest.Repeats, Build.Rowed, dotWires, Run.dot, Run.side, value_one]
end Refine.SeedEngineFirm.Met
