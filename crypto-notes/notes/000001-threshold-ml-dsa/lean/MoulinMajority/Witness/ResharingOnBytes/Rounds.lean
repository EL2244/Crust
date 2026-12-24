import MoulinMajority.Witness.ResharingOnBytes.Lap
import MoulinMajority.Witness.ResharingOnBytes.WalkAll
noncomputable section
namespace MoulinMajority.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Approvals (hashOf)
open MoulinMajority.Linking (passAt)
open MoulinMajority.ByteMove.Hand.Walk MoulinMajority.ByteMove.Hand.OnBytes

def begun (t : Task Tri) (j : Sit) : PrepRun Tri := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], (t.plan.party t j).cont, none⟩
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} {L : Low2 σ o h}
theorem start_all {t : Task Tri} {parts} {X : List Sit → Wires Tri → σ → Prop} {s : State Tri} (ok : t.Ok)
    (step : ∀ D j w m y l m', j ∈ act t → X D w m → L.Makes (.start j (encode parts)) (w, m) (some y) ({ w with links := w.links ++ [l] }, m') →
      X (D ++ [j]) { w with links := w.links ++ [l] } m') (sh : ∀ j, (s.share t j).isSome) (cap' : t.cap.2 = 1) :
    ∀ (js D : List Sit) (w : Wires Tri) (m : σ) (z : World Tri), X D w m → L.core m = (z, s) → (∀ j, Walk.Names o h w j parts t) →
      (js.map fun j => (targets t j).length).sum ≤ L.room m → z.runs.length + js.length ≤ 64 → (∀ j ∈ js, j ∈ act t) →
      (∀ j ∈ js.tail, ¬ t.IsLeader j) → (∀ j ∈ js.head?, t.IsLeader j → ∀ a ∈ z.runs, a.transcript.task.cap.1 ≠ t.cap.1) →
      ∃ ls m', X (D ++ js) { w with links := w.links ++ ls } m' ∧ L.core m' = ({ z with runs := z.runs ++ js.map (begun t) }, s) ∧
        L.Keeps (js.map fun j => (targets t j).length).sum m m' ∧ ls.length = js.length ∧
        ∀ i j, js[i]? = some j → ∃ l ∈ ls[i]?, Walk.Fresh t parts (z.runs.length + i) j l
  | [], D, w, m, z, x, c, _, _, _, _, _, _ => ⟨[], m, by simpa using x, by simpa using c, keeps_refl, rfl, by simp⟩
  | j :: js, D, w, m, z, x, c, nm, room, lz, ac, ld, hd => by
    simp only [List.map_cons, List.sum_cons, List.length_cons] at room lz ⊢
    have st : World.Starts z j t (s.share t j).isSome := ⟨ok, mem_sdiff.2 ⟨ac j List.mem_cons_self, notC j⟩, by show _ < 64; omega, sh j, fun l => by
      rw [cap', List.countP_eq_zero.2 fun a m => by simp [hd j rfl l a m]]; norm_num⟩
    obtain ⟨y, l, m₁, mv, e, kp, fr⟩ := starts (L := L.toLow) (s := m) (nm j) (by omega) (c ▸ does_start st)
    obtain ⟨ls, m', x', c', k', n', f'⟩ := start_all ok step sh cap' js (D ++ [j]) _ m₁ _ (step D j w m y l m₁ (ac j List.mem_cons_self) x mv) e nm
      (by have := kp.1; omega) (by simp [World.begun]; omega) (fun i u => ac i (List.mem_cons_of_mem _ u))
      (fun i u => ld i (List.mem_of_mem_tail u)) fun i u l => (ld i (List.mem_of_mem_head? u) l).elim
    refine ⟨l :: ls, m', by simpa using x', by simpa [World.begun, begun] using c', kp.trans k', by simp [n'], fun i a u => ?_⟩
    rcases i with _ | i
    · cases u; exact ⟨l, rfl, by simpa [c] using fr⟩
    · obtain ⟨l', b, v⟩ := f' i a u
      exact ⟨l', b, by simpa [World.begun, Nat.add_assoc, Nat.add_comm 1] using v⟩
variable {S : Sc} {L : Low2 σ S.g h} {ν ct parts f c}
theorem mid_start (ok : S.Ok) {w : Wires Tri} {m : σ} {z : World Tri} {s : State Tri} {js : List Sit} {a : Sit → ℕ}
    (cm : L.core m = ({ z with runs := z.runs ++ js.map (begun S.t) }, s)) (at_ : ∀ j ∈ act S.t, js[a j]? = some j)
    (fr : ∀ j ∈ act S.t, ∃ l ∈ w.links[c j]?, Walk.Fresh S.t parts (z.runs.length + a j) j l ∧ l.nonce = ν j) (mt : Mates ν ct f S w)
    (tables : z.tables = []) (passed : z.committed = S.before) (len : S.len = z.runs.length + js.length) (tasks : ∀ a ∈ z.runs, a.transcript.task = tK)
    (recs : S.Recs s.stored) : Mid ν ct parts f c L 0 ∅ w m := by
  have l3 := ok.long
  have l0 (j) : S.lv 0 ∅ j = 0 := by simp [Sc.lv, lvl]
  have b0 (j) (hj : j ∈ act S.t) : S.B 0 j = {} ∧ ∃ k, S.p 0 j = .send {} k ∧ (S.t.plan.party S.t j).cont = some k := by
    obtain ⟨m, k, a, -, b, -⟩ := ok.early 0 (by omega) j hj
    obtain ⟨k', e⟩ : ∃ k', S.t.plan.party S.t j = .send {} k' := ⟨_, rfl⟩
    rw [ok.first, e] at a; cases a
    exact ⟨(b ⟨0, 0, 0⟩ ⟨by omega, by omega⟩).symm, _, (ok.first j).trans e, by rw [e]; rfl⟩
  refine ⟨fun _ => mt, cm ▸ ⟨tables, .inl passed, by simp [len], fun a m => ?_, recs⟩, fun j => .inl (z.runs.length + a j),
    fun i hi j hj e => ?_, fun j hj => ?_⟩
  · rcases List.mem_append.1 m with m | m
    · exact .inl (tasks a m)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact .inr rfl
  · have e : a i = a j := by simpa using e
    exact Option.some.inj ((at_ i hi).symm.trans (e ▸ at_ j hj))
  · obtain ⟨e, k, p, b⟩ := b0 j hj
    obtain ⟨l, hl, ⟨a1, a2, a3, a4, -, a6, a7, a8, a9, a10, -, a12, -⟩, nn⟩ := fr j hj
    rw [l0]
    exact ⟨⟨by omega, begun S.t j, by
      rw [cm]; show (_ ++ _ : List _)[_]? = _
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, at_ j hj]; rfl, rfl, rfl, nofun, nofun, rfl, _, k, p, b,
      congrArg (fun y : Message Tri => some (({} : Outgoing Tri (PartyState Tri)), y)) e.symm⟩, l, hl, ⟨a1, a2, a3, a6, a7, a8, nn, nofun⟩, a4, a9.trans e.symm,
      fun _ => a10, a12⟩
theorem run_all (F : Fit ν parts f c L) {X : ℕ → Finset Sit → Wires Tri → σ → Prop} {N : ℕ}
    (step : ∀ n D j w m y w' m' l', j ∈ act S.t → n < passAt S.t + S.N j → j ∉ D → X n D w m → L.Makes (move ν ct c S n j) (w, m) (some y) (w', m') →
      L.Keeps 0 m m' → w'.pk = w.pk → w'.committees = w.committees → w'.links = w.links.set (c j) l' →
      w'.stored = (if n + 1 = passAt S.t + S.sto then [(j, dgOf S.t ν S.B h parts (n + 1), S.key, l'.keys)] else []) ++ w.stored →
      Waits S.t ν S.B h parts j (n + 1) l' → Reads l' (S.B (n + 1) j) y → X n (insert j D) w' m')
    (skip : ∀ n D j w m, j ∉ act S.t ∨ passAt S.t + S.N j ≤ n → X n D w m → X n (insert j D) w m) (next : ∀ n w m, X n univ w m → X (n + 1) ∅ w m)
    (first : ∃ w m, Mid ν ct parts f c L 0 ∅ w m ∧ X 0 ∅ w m) : ∃ w m, Mid ν ct parts f c L N ∅ w m ∧ X N ∅ w m :=
  all_rounds (X := fun n D => ∃ w m, Mid ν ct parts f c L n D w m ∧ X n D w m) (N := N) (fun n _ D j hj ⟨w, m, a, b⟩ => by
    by_cases u : j ∈ act S.t ∧ n < passAt S.t + S.N j
    · obtain ⟨y, w', m', l', mv, a', v⟩ := a.step F u.1 u.2 hj
      exact ⟨w', m', a', step n D j w m y w' m' l' u.1 u.2 hj b mv v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2⟩
    · have : j ∉ act S.t ∨ passAt S.t + S.N j ≤ n := by by_cases e : j ∈ act S.t; exacts [.inr (not_lt.1 fun c => u ⟨e, c⟩), .inl e]
      exact ⟨w, m, a.skip this, skip n D j w m this b⟩) (fun n _ ⟨w, m, a, b⟩ => ⟨w, m, a.next, next n w m b⟩) first N le_rfl
end MoulinMajority.ByteMove.Hand
