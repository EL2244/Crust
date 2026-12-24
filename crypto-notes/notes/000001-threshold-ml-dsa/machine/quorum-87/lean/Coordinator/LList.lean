import Coordinator.LListB
/-! From the programs to the statement on the lists of round 19. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open Skel Skel.Prog E2E.RO Fields Spec Lang Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop}
  {J : BatchCoord} {RepB : Ops → Option (Lot × Ledger) → Bytes → Prop} {Run : Ops → Option (Lot × Ledger × Rerun) → Store → Prop}
  {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {Ω : Pt → Big} {u : Lim} {w : World Store} {s : Shadow} {t : RWorld K} {b : BK}
  {gs : List (Option SP)} {fs : List (Id × File)} {O : Oracle}

section
variable (code J) (rd : List Nat → Nat × (Nat → Octets × Octets)) (W) (c : Roll) (w)
def sumsOf (l : List Nat) : Bytes := (List.range ((holders c.raw.1.nat).take 128).length).flatMap fun k => ((rd l).2 k).1.nat
def partOf' (ms : List Bytes) (y n : Nat) : Bytes := ms.flatMap fun a => tab n fun t => a.getD (64 * (((holders c.raw.1.nat).take 128).length - 1) + y + t) 0
noncomputable def coreC (B : Player Unit) : Orc ((List Nat × Bytes) × List (Bytes × Bool) × Bytes × Bool) := B.ask.bind fun l =>
  ((List.range ((holders c.raw.1.nat).take 128).length).mapM fun k =>
    if Honest W (c.d, ((holders c.raw.1.nat).take 128).getD k 128) then c.again code W w k else pure (((rd l).2 k).2.nat, false)).bind fun us =>
  (c.raw.record.ledger J).bind fun s => (s.look J.list (le 2 (rd l).1) (sumsOf rd c l) (partOf' c (us.map (·.1)) 0 64)
    (partOf' c (us.map (·.1)) (64 + (9 * ((rd l).1 % 2 ^ 16) - 6 * (((rd l).1 % 2 ^ 16) / 23765))) 9)).map fun v => ((l, s.phaseCoord.1), us, v)
noncomputable def badC (x : (List Nat × Bytes) × List (Bytes × Bool) × Bytes × Bool) : Bool := let hon := fun k => Honest W (c.d, ((holders c.raw.1.nat).take 128).getD k 128)
  decide (true ∈ w.flag :: x.2.1.map (·.2) ∨ x.2.2.2 = true ∨ ¬ w.NoGood W ∧ c.raw.2.2.1.length = 18 ∧
    (∀ k, hon k → 1 < ((x.2.1.map (·.1)).getD k []).length) ∧ ∃ k, hon k ∧ x.2.2.1.getD k 0 ≠ 0)
def ptsC (x : List Nat × Bytes) : List Pt := (List.range 128).flatMap fun k => [cut (sumsOf rd c x.1) (64 * k) 64, skAt c w k].map fun y =>
  .ro (.key y (.stream (yAt (cut x.2 25792 64) 0) (Fin.ofNat 256 ((setOf c.raw.1.nat).getD k 128)) false))
end
theorem ll_len (o : Ops) {Q : SP} (K : Q.hd.K = 32) : (loadOf o Q).Len (3840, 65536) := by
  unfold loadOf form Vec.Len
  dsimp only
  rw [tab_len, Hon.SF.lflat _ _ 2048 fun _ => tab_len .., List.length_range, K]; exact ⟨rfl, rfl⟩
theorem ll_part {c : Roll} {ms : List Bytes} {k y n : Nat} {a z : Bytes} (e : ms[k]? = some a)
    (h : a.drop (64 * (((holders c.raw.1.nat).take 128).length - 1)) = z) (l : y + n ≤ z.length) : cut (partOf' c ms y n) (n * k) n = cut z y n := by
  have := fa_cut (n := n) [] (l := ms.map fun a => tab n fun t => a.getD (64 * (((holders c.raw.1.nat).take 128).length - 1) + y + t) 0) (u := k)
    (by rw [List.getElem?_map, e]; rfl) fun _ m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact tab_len ..
  rw [List.append_nil] at this
  refine this.trans (List.ext_getElem? fun t => ?_)
  rw [cut, ← h, List.drop_drop, List.getElem?_take, List.getElem?_drop]
  rw [← h, List.length_drop] at l
  generalize 64 * (((holders c.raw.1.nat).take 128).length - 1) = x at l
  split
  · next q => simp [tab, q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show x + y + t < a.length by omega)]
  · next q => exact List.getElem?_eq_none (by rw [tab_len]; omega)
theorem lists_of (hR : Refines code room Rep) (hB : LaidB Rep) (hC : BatchCoords J RepB Run) : Lists code J (reduceB _ code room) := fun rd => by
  refine batch_bound hR (core := fun W c w => coreC code J W w rd c) (bad := fun W c w => badC W w c) (ghost := fun _ c w x => thenG (ptsC w rd c x.1) fun _ => .ret ())
    (fun W c w B => by simp only [coreC, Prog.map, bind_assoc']; rfl) (fun W c w B q _ k => ?_)
    (fun _ _ _ _ => (budget_then (n := 0) (k := fun _ => .ret ()) _ (fun _ => trivial) _).mono (by rw [ptsC, Hon.SF.lflat _ _ 2 fun _ => rfl]; decide +kernel))
    fun W hW E pad Ω hE hp c w s t b gs fs u h B => ask_always B fun l => ?_
  · refine ((ask_budget k).bind fun l => (Orc.budget_mapM (k := 2 ^ 31) (fun n => ?_) _).bind fun _ => (ledger_budget hC _).bind fun _ =>
      budget_map (look_budget (hC.cost _ (by simp)) ..) _).mono (by rw [List.length_range, List.length_take]; omega)
    split
    · unfold Roll.again
      repeat' split
      · exact let ⟨_, a, b⟩ := hR.cost .step; budget_map ((events_budget _ _ b).mono (Nat.le_of_lt a)) _
      all_goals trivial
    · trivial
  have T := tied Ω hE hp
  obtain ⟨an, ha⟩ := axiomOfChoice (again_gives hR hB T h c)
  generalize eH : (holders c.raw.1.nat).take 128 = H
  have gm := Orc.gives_mapM (O := oracleOf Ω E pad) (f := fun k => if Honest W (c.d, H.getD k 128) then c.again code W w k else pure (((rd l).2 k).2.nat, false))
    (g := (·, false) ∘ fun k => if Honest W (c.d, H.getD k 128) then an k else ((rd l).2 k).2.nat) (List.range H.length) fun k _ => by
      simp only [Function.comp]
      split; exact (ha k).1; rfl
  rw [← List.map_map] at gm
  generalize em : List.map _ (List.range H.length) = ms at gm
  have e1 : (ms.map (·, false)).map (·.1) = ms := by rw [List.map_map]; exact List.map_id _
  have bm : ∀ y n, IsBytes (partOf' c ms y n) := fun y n => Hon.ib_flat fun a m v q => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 q
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 (em ▸ m)
    refine getD_byte ?_ _
    split
    · exact (ha k).2.elim (fun e => e ▸ nofun) fun ⟨_, e⟩ => e.2.2.2.2.1.1
    · exact bytes_nat _
  obtain ⟨z, g, f, z1, z2, r1, r2⟩ := ledger_gives hC T c.raw.record (bytes_nat _) (bytes_nat _) fun x m => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact bytes_nat _
  have sh := fun x k => look_gives (s := z) (hC.list _ _ T x z.phaseCoord (rd l).1 (sumsOf rd c l) _ _ k z1 z2 (Hon.ib_flat fun _ _ => bytes_nat _) (bm 0 64)
    (bm (64 + (9 * ((rd l).1 % 2 ^ 16) - 6 * (((rd l).1 % 2 ^ 16) / 23765))) 9))
  obtain ⟨x, kx⟩ : ∃ x, RepB (opsOf Ω E) x z.phaseCoord.1 := (Classical.em _).elim (fun ⟨_, e⟩ => ⟨_, r1 _ e⟩) fun e => ⟨_, r2 e⟩
  refine Always.bind (.of_gives gm ?_)
  rw [e1]
  refine .of_gives (g.bind ((sh x kx).map _)) fun bad => ?_
  unfold badC at bad
  dsimp only at bad
  rw [eH, e1] at bad
  rcases of_decide_eq_true bad with a | a | ⟨nb, a1, a2, k, a3, a4⟩
  · simp [h.flag] at a
  · rw [f] at a; cases a
  refine Classical.byContradiction fun no => a4 ?_
  have sent : ∀ k, Honest W (c.d, H.getD k 128) → k < H.length ∧ ms[k]? = some (an k) ∧ SentAt hW (opsOf Ω E) t b c w k (an k) := fun k q => by
    have lt : k < H.length := Nat.lt_of_not_le fun n => by
      have := q.1; have := (hW c.d).2.2.2.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none n] at *; dsimp only [Option.getD] at *; omega
    have e : ms[k]? = some (an k) := by rw [← em, List.getElem?_map, List.getElem?_range lt]; exact congrArg some (if_pos q)
    have := a2 k q
    rw [List.getD_eq_getElem?_getD, e] at this
    exact ⟨lt, e, (ha k).2.resolve_left fun n => by rw [n] at this; cases this⟩
  obtain ⟨lt, -, Q, -, -, -, -, -, ⟨y, hd, rd'⟩, fo⟩ := sent k a3
  obtain ⟨D, -, bk, fo, d19, -⟩ := fo y hd rd'
  have q := r1 _ rd'
  have xl : c.raw.record.xs.length = 18 := (List.length_map ..).trans a1
  rw [List.take_of_length_le (by omega), ← List.take_of_length_le (Nat.le_of_eq xl), bk] at q
  rw [show x.elim _ _ = _ from congrArg (·.1) (Gives.one (sh x kx) (sh _ q))]
  generalize ec : (⟨W, hW, c.d, y, hd⟩ : Lot) = L at rd' bk fo q
  obtain ⟨-, ok, -, kb, pk, k10, -⟩ := fo.facts
  obtain ⟨s1, s2, -⟩ := reads_sets rd'
  have eS : L.R.S.map (·.val) = H := by
    have := JPf.Pk.task_eq pk ok
    have : L.R.S.length ≤ L.R.places.length := by rw [Par.places, List.length_append]; omega
    rw [← eH, show holders c.raw.1.nat = _ from s2.symm, List.take_of_length_le (by rw [List.length_map]; omega)]
  have pos : ∀ n i, L.R.S[n]? = some i → (setOf c.raw.1.nat).getD n 128 = i.val ∧ (Honest W (c.d, H.getD n 128) ↔ i ∈ L.R.hon L.R.S) := fun n i e => by
    have m := List.mem_of_getElem? e
    have N : i.val < (L.W L.d).N := (reads_task rd').1.2.1 _ (s1 ▸ List.mem_map_of_mem (List.mem_append_left _ m))
    have C : L.R.C i = decide (i.val ∈ (L.W L.d).bad) := by
      simp only [Lot.R, Lot.U, Setup.par, dif_pos (ok.S_old i m), setup_com, (reads_task rd').2.2.2, comAt_val, Cmt.bad, cmtOf]; simp [N]
    refine ⟨by rw [show setOf c.raw.1.nat = _ from s1.symm, List.getD_eq_getElem?_getD, List.getElem?_map, Par.places,
      List.getElem?_append_left (st_lt_of_get e), e]; rfl, ?_⟩
    rw [← eS, List.getD_eq_getElem?_getD, List.getElem?_map, e, Par.hon, List.mem_filter, C]
    subst ec
    simpa [Honest, m] using fun _ => N
  have each : ∀ i ∈ L.R.hon L.R.S, ∃ Q : SP, ∃ rp ∈ t.procs, Loading (setup W hW) hd D.rid (D.ths 19) i rp ∧ rp.sent = loadOf (opsOf Ω E) Q ∧ Q.hd.K = 32 ∧
      ∃ a v, ms[L.R.S.idxOf i]? = some a ∧ a.drop (64 * (H.length - 1)) =
        strip (opsOf Ω E) (skAt c w (L.R.S.idxOf i)) (D.ths 19) i false (zeros 64 ++ (body (loadOf (opsOf Ω E) Q) ++ v)) := fun i m => by
    have p := pos _ i (Basics.at_idxOf (List.mem_filter.1 m).1)
    obtain ⟨-, e, Q, ⟨rp, mp, bx⟩, q1, q2, q3, ⟨-, v, q4⟩, -, q5⟩ := sent _ (p.2.2 m)
    subst ec
    obtain ⟨D', cs, bk', f', -, c1, c2⟩ := q5 y hd rd'
    cases bk.symm.trans bk'
    cases (Fin.ext (q1.trans p.1) : Q.i = i)
    obtain ⟨-, b1, -, b2, -, -, b3, -, b4, -, -, -, b5, b6, -, b7, -⟩ := bx.same
    obtain ⟨i1, i2, -⟩ := f'.ids (by omega)
    rw [d19] at i2
    exact ⟨Q, rp, mp, ⟨b5.trans f'.live.1, b1.trans f'.task.1, b2, b3.trans i1, b4.trans i2, cs, b6.trans c1, c2.trans (congrArg (· + 7) k10.symm)⟩, b7.trans q2,
      f'.facts.2.2.2.2.2.2.1, _, v, e, by rw [← eS, List.length_map, q3, ← i2, ← q4, f'.task.1]; rfl⟩
  subst ec
  obtain ⟨fam, fit, hf⟩ := (not_not.1 fun n => no (.inr ⟨nb, n⟩) : RLoad (setup W hW) t) hd D.rid (D.ths 19) kb fun i m =>
    let ⟨_, rp, a, b, _⟩ := each i m; ⟨rp, a, b⟩
  rw [← eS, List.length_map] at lt
  refine list_true ok fit (fun ul i m => ?_) (List.getElem?_eq_getElem lt) ((pos _ _ (List.getElem?_eq_getElem lt)).2.1 a3)
  obtain ⟨Q, rp, m1, m2, m3, K, a, v, m4, m5⟩ := each i m
  have ln := ll_len (opsOf Ω E) K
  have big := strip_len (o := opsOf Ω E) (skAt c w (List.idxOf i (Lot.R ⟨W, hW, c.d, y, hd⟩).S)) (D.ths 19) i false (zeros 64 ++ (body (loadOf (opsOf Ω E) Q) ++ v))
  simp only [List.length_append, length_body, ln.1, ln.2, zeros, List.length_replicate, lenP] at big
  rw [← hf rp m1 i m2, m3]
  have hd0 := ll_part (y := 0) (n := 64) m4 (eH ▸ m5) (by unfold zeros; omega)
  rw [cut.eq_1 (strip ..), List.drop_zero] at hd0
  refine ⟨ln, _, v, hd0, ll_part m4 (eH ▸ m5) (by unfold zeros; dsimp only; omega), fun e => Classical.byContradiction fun ne => no (.inl ?_)⟩
  obtain ⟨_, -, as⟩ := asks_then Ω (ptsC w rd c (l, z.phaseCoord.1)) (fun _ => .ret ()) fun _ => (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)
  have mem : ∀ x ∈ [cut (sumsOf rd c l) (64 * List.idxOf i (Lot.R ⟨W, hW, c.d, y, hd⟩).S) 64, skAt c w (List.idxOf i (Lot.R ⟨W, hW, c.d, y, hd⟩).S)],
      Pt.ro (.key x (.stream (D.ths 19) i false)) ∈ ptsC w rd c (l, z.phaseCoord.1) := fun x mx => by
    have mi := (List.mem_filter.1 m).1
    refine List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem mi) ?_), List.mem_map.2 ⟨x, mx, ?_⟩⟩
    · rw [← List.length_map (f := (·.val)), eS, ← eH]; exact List.length_take_le ..
    · rw [(pos _ i (Basics.at_idxOf mi)).1, show cut z.phaseCoord.1 25792 64 = _ from (hC.ths _ _ _ _ q).2 19 (by decide),
        bytesOf_inj ((bytes_yAt (Hon.ib_bytesOf _) (Nat.le_of_eq (length_bytesOf _).symm)).trans (List.take_of_length_le (Nat.le_of_eq (length_bytesOf _)))),
        Fin.ofNat_val_eq_self]
  rw [as]
  exact ⟨_, List.mem_append_left _ (mem _ List.mem_cons_self), .inr ⟨_, List.mem_append_left _ (mem _ (by simp)), fun z => ne (RO.Call.key.inj (Pt.ro.inj z)).1, .inl e⟩⟩
end Threshold.Moulin.Out.L
