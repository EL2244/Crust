import MoulinHelped.Witness.OnBytes.RunIdealStart
noncomputable section
namespace MoulinHelped.ByteMove.Run.Ideal
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Approvals MoulinHelped.Byte
open MoulinHelped.Linking (passAt)
variable {o : Oracles} {h : Bytes → Dig}

theorem key_script {T B rid wd key v} (K : KeyRun o T B rid wd key v) (r : ℕ → Broadcast Tri) (f : Sit → ℕ) (len : ℕ)
    (fits : ∀ n, Fits (.keygen 0) (at' (.keygen 0) n) (B n) (r n)) (nonces : (r 0).nonces = fun j => .inl (f j)) (e : (r 0).sid = rid) :
    ∃ S : Script o, S.t = .keygen 0 ∧ S.B = B ∧ S.N = 8 ∧ S.key = key ∧ S.v = v ∧ S.r = r ∧ S.f = f ∧ S.len = len ∧ ∀ j, S.p 0 j = S.t.plan.party S.t j := by
  obtain ⟨κ, A, q, ⟨-, dith, p, e₁, p0, done, early⟩, wide, -, ⟨first, e₂, late⟩, st⟩ := K
  refine ⟨⟨.keygen 0, T, 0, B, κ, p, e₁, e₂, _, _, 8, A, q, key, v, r, f, len, dith, done, early, first, late, by norm_num, fun j => (st j).2.2, fun n u j => ?_,
    fits, nonces, fun x s y t r1 _ _ out no _ _ u => ?_, by decide, rfl, fun h => (h rfl).elim, fun _ => rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, p0⟩
  · split_ifs with a
    exacts [a.2 ▸ (st j).2.1, (st j).1 n (lt_of_le_of_ne u fun b => a ⟨rfl, b⟩)]
  · obtain ⟨a, b⟩ := no rfl
    simp only [State.enter, t, r1, e, a, b, out]
    rw [a] at u
    exact sup_bind (sup_map _ (wide x.party)) u
theorem batch_script {T δ B key v} (K : BatchRun o T δ B key v) (r : ℕ → Broadcast Tri) (f : Sit → ℕ) (len : ℕ)
    (fits : ∀ n, Fits (.batch univ key 4) (at' (.batch univ key 4) n) (B n) (r n)) (nonces : (r 0).nonces = fun j => .inl (f j)) :
    ∃ S : Script o, S.t = .batch univ key 4 ∧ S.B = B ∧ S.N = 2 ∧ S.key = key ∧ S.v = v ∧ S.r = r ∧ S.f = f ∧ S.len = len ∧
      (∀ j, S.p 0 j = S.t.plan.party S.t j) ∧ ∀ j, ∃ p, S.q 2 j = .done (some p) ∧ p.key = key ∧ p.image 0 ≠ none := by
  obtain ⟨κ, A, q, ⟨-, dith, p, e₁, p0, done, early⟩, ⟨first, e₂, late⟩, st⟩ := K
  have kp : ∀ j : Sit, Tri.point j ∈ (4 : Size).signers := by decide
  refine ⟨⟨.batch univ key 4, T, δ, B, κ, p, e₁, e₂, _, _, 2, A, q, key, v, r, f, len, dith, done, early, first, late, by norm_num,
    fun j => let ⟨p, a, _⟩ := (st j).2; ⟨p, a⟩, fun n u j => by rw [if_neg fun a => by cases a.1]; exact (st j).1 n u,
    fits, nonces, fun x s y t _ r4 told out _ recs m u => ?_, show 4 ≤ 17 by decide, rfl,
    fun _ => Finset.filter_true_of_mem fun j _ => kp j, fun _ => rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, p0, fun j => (st j).2⟩
  have : s.share (.batch univ key 4) x.party = some (v x.party) := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun y : Sit × KeyInfo × MoulinMajority.Vals => decide (y.1 = x.party ∧ y.2.1 = key))).2
      ⟨_, m (show 4 ≠ 0 by decide), decide_eq_true ⟨rfl, rfl⟩⟩)
    have hy' := List.find?_some hy
    simp only [State.share, Task.parties, mem_univ, if_true, hy, Option.map_some, (recs y (List.mem_of_find?_eq_some hy)).2, (of_decide_eq_true hy').1]
  simp only [State.enter, t, r4, (fits 3).2.2.2.2, told, out, this, Option.getD_some]
  exact sup_bind (sup_pure _) u
theorem at_seat {α : Type} (L : List α) (g : Sit → α) (j : Sit) : (L ++ seats.map g)[L.length + j]? = some (g j) := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  rcases j with ⟨_ | _ | _ | j, hj⟩; exacts [rfl, rfl, rfl, absurd hj (by show ¬ _ < 3; omega)]
theorem lap_start (S : Script o) (p0 : ∀ j, S.p 0 j = S.t.plan.party S.t j) {w : Wires Tri} {z : World Tri} {s : State Tri} {l : Sit → Link Tri} {parts}
    (hf : S.f = fun j : Sit => z.runs.length + j) (len : S.len = z.runs.length + 3) (fr : ∀ j : Sit, Fresh' S.t parts (z.runs.length + j) j (l j))
    (new : ∀ j, ∀ x ∈ w.links, x.nonce ≠ (l j).nonce) (named : ∀ a ∈ z.runs, (a.own.1.named = fun _ => none) ∧ a.transcript.task = .keygen 0)
    (tables : ∀ x ∈ z.tables, x.1.1 ≠ S.t ∧ x.1.1 = .keygen 0) (passed : ∀ y ∈ z.committed, y.2 = 0 ∧ S.t.attempts ≠ 0)
    (recs : ∀ y ∈ s.stored, y.2.1 = S.key ∧ y.2.2 = S.v y.1) (holds : ∀ j, S.t.attempts ≠ 0 → (j, S.key, S.v j) ∈ s.stored) (met : s.attemptsSpent = 0) :
    (lapOf S (fun j => (l j).nonce) (fun j i => ((l j).sent i).1) parts fun j => w.links.length + j).Mid (low o h) 0 ∅
      { w with links := w.links ++ seats.map l } ({ z with runs := z.runs ++ seats.map (begun S.t) }, s) := by
  have l4 := S.long
  have b0 (j) : S.B 0 j = {} ∧ S.e 0 = ∅ ∧ ∀ x k, S.p 0 j = .send x k → (S.t.plan.party S.t j).cont = some k ∧ x = {} := by
    obtain ⟨m, k, a, -, b, c, -⟩ := S.early 0 (by omega) j
    obtain ⟨k', e⟩ := Witness.member_first S.t j
    rw [p0, e] at a; cases a
    exact ⟨(b ⟨0, 0, 0⟩ ⟨by omega, by omega⟩).symm, c.1.symm, fun x k a => by rw [p0, e] at a; cases a; rw [e]; exact ⟨rfl, rfl⟩⟩
  refine ⟨⟨fun j => .inl (S.f j), ⟨fun j => ⟨by simp [lvl]; omega, rfl, begun S.t j, by rw [hf]; exact at_seat _ _ j, rfl, rfl, by rw [if_neg (by simp [lvl])]; rfl, fun x k a => ?_⟩,
    fun i j e => by simpa [hf, Fin.ext_iff] using e, fun a m => ?_, ?_, fun x m => .inr (tables x m).2, ⟨by simp [low, len, seats_length], fun j => ?_⟩,
    fun i m a _ c => ?_, fun i m a => by simp [lvl] at a; omega, fun y m => ⟨(passed y m).1, fun t => ((passed y m).2 t).elim⟩, recs,
    fun j u => holds j (u.resolve_right (by simp [lvl]; omega)), met⟩, fun j => ⟨l j, at_seat _ _ j, ?_⟩⟩, fun c x a e => ?_⟩
  · obtain ⟨b, c⟩ := (b0 j).2.2 x k a; exact ⟨b, by rw [c, show S.B (lvl 0 ∅ j) j = _ from (b0 j).1]; rfl⟩
  · rcases List.mem_append.1 m with m | m
    · exact ⟨(named a m).1, .inr (named a m).2⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact ⟨rfl, .inl rfl⟩
  · rw [if_neg (by simp)]
    exact List.lookup_eq_none_iff.2 fun x m => by simpa using fun e : S.rid = x.1 => (tables x m).1 (e ▸ rfl)
  · have : j.val < 3 := j.2
    rw [hf, len]; show _ + _ < _; omega
  · obtain rfl : m = 0 := by simpa [lvl] using a
    rw [(b0 i).2.1] at c; cases c
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, ash, a12⟩ := fr j
    exact ⟨⟨a1, a2, a3, a6, a7, a8, rfl, by simp [lvl], ash⟩, hf ▸ a4, a5.trans (congrFun hf j).symm, fun _ => ⟨a10, a9.trans (b0 j).1.symm⟩,
      fun t => ⟨(a12 t).1, fun i u => ⟨rfl, (a12 t).2 i u⟩⟩⟩
  · rcases lt_or_ge c w.links.length with u | u
    · rw [List.getElem?_append_left u] at a; exact (new _ x (List.mem_of_getElem? a) e).elim
    · rw [List.getElem?_append_right u, List.getElem?_map, Option.map_eq_some_iff] at a
      obtain ⟨j, a, rfl⟩ := a
      obtain ⟨v, rfl⟩ := List.getElem?_eq_some_iff.1 a
      show c = _ + _
      rw [(fr _).1]; simp [seats]; omega
theorem here_all {rid R mk r₀ inp pk len} (F : R.Fit (low o (table rid)))
    (step : ∀ n < R.N, ∀ D, ∀ j ∉ D, Here (o := o) rid R mk r₀ inp pk len n D → Here (o := o) rid R mk r₀ inp pk len n (insert j D))
    (H : Here (o := o) rid R mk r₀ inp pk len 0 ∅) : Here (o := o) rid R mk r₀ inp pk len R.N ∅ :=
  all_rounds step (fun n u ⟨d, w, z, r, m, g⟩ => ⟨d, w, z, r, m.next F u, g.seen, fun j => lvl_next n j ▸ g.traces j, g.quiet,
    fun e a => lvl_next n e.1 ▸ g.disk e a, fun j => lvl_next n j ▸ g.full j, g.recs, g.wire⟩) H _ le_rfl
end MoulinHelped.ByteMove.Run.Ideal
