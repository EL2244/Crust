import Rime.BoundSessions.Proof.KeyGeneration.KemPair
open Common Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' KemAsk KemAsk.dec KemAsk.enc KemAsk.key)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Kem
export Rime.Keygen.Kem (Ring Sent beneath pairHost serve_side starAt_some via_call)
end Rime.BoundSessions.Keygen.Kem
noncomputable section
namespace Rime.BoundSessions.Keygen.Kem
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type} (C' : PieceSet G) (ld : Party G) (real : Bool) (g : Whole T)
def inGame (q : KemLow T α) (t : Ring G) : PMF (α × Ring G) :=
  fixed g ((q.via toPairing).serve (beneath (Below T) (pairHost G.W.kem (G.n ^ 2) real)) t)
def inCells (q : KemLow T α) (x : Fin G.W.qRun → Dig) : PMF α := fixed (withKem g x) (q.via (kemBy (encDraw real)))
theorem inGame_side (p : Low T α) (t) : inGame real g (kemSide p) t = (fixed g p).map (·, t) := by
  unfold inGame; rw [side_via]; erw [serve_side]; exact fixed_map ..
theorem inCells_side (p : Low T α) (x) : inCells real g (kemSide p) x = fixed (withKem g x) p := by unfold inCells; rw [side_by]
theorem inGame_bind (q : KemLow T α) (f : α → KemLow T β) (t) :
    inGame real g (q >>= f) t = (inGame real g q t).bind fun r => inGame real g (f r.1) r.2 := by
  unfold inGame; rw [Hop.via_bind, serve_seq, fixed_bind]
theorem inCells_bind (q : KemLow T α) (f : α → KemLow T β) (x) :
    inCells real g (q >>= f) x = (inCells real g q x).bind fun r => inCells real g (f r) x := by
  unfold inCells; rw [Hop.via_bind, fixed_bind]
theorem fixed_like {p : Act T α} {x} (h : Like (byTable g) (byTable (withKem g x)) id p p) : fixed g p.run = fixed (withKem g x) p.run := by
  rw [← fixed_table, h.run, fixed_table]
def Agree (q : KemLow T α) (t : Ring G) (P : α → Ring G → Prop) : Prop :=
  (inGame real g q t).map (·.1) = inCells real g q t.1 ∧ ∀ r ∈ (inGame real g q t).support, r.2.1 = t.1 ∧ P r.1 r.2
variable {real g}
theorem Agree.bind {q : KemLow T α} {f : α → KemLow T β} {t} {P : α → Ring G → Prop} {P' : β → Ring G → Prop}
    (h : Agree real g q t P) (h' : ∀ a t', t'.1 = t.1 → P a t' → Agree real g (f a) t' P') : Agree real g (q >>= f) t P' := by
  refine ⟨?_, fun r e => ?_⟩
  · rw [inGame_bind, inCells_bind, ← h.1, PMF.map_bind, PMF.bind_map]
    exact bind_congr_on fun r e => by rw [(h' _ _ (h.2 r e).1 (h.2 r e).2).1, (h.2 r e).1]; rfl
  · rw [inGame_bind, PMF.mem_support_bind_iff] at e
    obtain ⟨a, u, w⟩ := e
    have := (h' _ _ (h.2 a u).1 (h.2 a u).2).2 r w
    exact ⟨this.1.trans (h.2 a u).1, this.2⟩
theorem Agree.pure {a : α} {t} {P : α → Ring G → Prop} (h : P a t) : Agree real g (Pure.pure a) t P :=
  ⟨PMF.pure_map .., fun r e => by obtain rfl := (PMF.mem_support_pure_iff ..).1 e; exact ⟨rfl, h⟩⟩
theorem agree_fail {t} {P : α → Ring G → Prop} : Agree real g (failure : OptionT (KemLow T) α).run t fun o t' => ∀ r ∈ o, P r t' :=
  Agree.pure (a := none) fun _ c => nomatch c
theorem Agree.side {p : Low T α} {t} {P : α → Prop} (h : fixed g p = fixed (withKem g t.1) p) (l : Leaves P p) :
    Agree real g (kemSide p) t fun a t' => P a ∧ t' = t := by
  refine ⟨by rw [inGame_side, inCells_side, PMF.map_comp, ← h]; exact PMF.map_id _, fun r e => ?_⟩
  rw [inGame_side, PMF.mem_support_map_iff] at e
  obtain ⟨a, u, rfl⟩ := e
  exact ⟨rfl, Lifted.leaves_fixed g l a u, rfl⟩
theorem agree_key (m) (t : Ring G) : Agree real g (call (Sum.inl (KemAsk.key m))) t fun _ t' => t' = t := by
  by_cases h : m < G.W.qRun
  · have e : inGame real g (call (Sum.inl (KemAsk.key m))) t = .pure (some (G.W.kem.gen (t.1 ⟨m, h⟩)).1, t) := by
      simp only [inGame, Common.via_call, toPairing, h, ↓reduceDIte]; rfl
    refine ⟨?_, fun r u => by rw [e] at u; obtain rfl := (PMF.mem_support_pure_iff ..).1 u; exact ⟨rfl, rfl⟩⟩
    rw [e, PMF.pure_map, ← withKem_lt g t.1 h]; rfl
  · have e : inGame real g (call (Sum.inl (KemAsk.key m))) t = .pure (some (G.W.kem.gen (g (.inr (.kem m)))).1, t) := by
      simp only [inGame, Common.via_call, toPairing, h, ↓reduceDIte]; rfl
    refine ⟨?_, fun r u => by rw [e] at u; obtain rfl := (PMF.mem_support_pure_iff ..).1 u; exact ⟨rfl, rfl⟩⟩
    rw [e, PMF.pure_map, ← withKem_ge g t.1 h]; rfl
theorem agree_dec (m ct) (t : Ring G) (n : ∀ y ∈ t.2.1, (↑y.1, y.2) ≠ (m, ct)) : Agree real g (call (Sum.inl (KemAsk.dec m ct))) t
    fun _ t' => t'.2.1 = t.2.1 ∧ ∀ i ∈ t'.2.2, i ∈ t.2.2 ∨ ↑i = m := by
  by_cases h : m < G.W.qRun
  · have e : inGame real g (call (Sum.inl (KemAsk.dec m ct))) t =
        .pure (some (G.W.kem.dec (G.W.kem.gen (t.1 ⟨m, h⟩)).2 ct), t.1, t.2.1, ⟨m, h⟩ :: t.2.2) := by
      simp only [inGame, Common.via_call, toPairing, h, ↓reduceDIte, serve_call, beneath, pairHost]
      rw [if_neg fun c => n _ c rfl]; rfl
    refine ⟨?_, fun r u => ?_⟩
    · rw [e, PMF.pure_map, ← withKem_lt g t.1 h]; rfl
    · rw [e] at u; obtain rfl := (PMF.mem_support_pure_iff ..).1 u
      exact ⟨rfl, rfl, fun i c => (List.mem_cons.1 c).symm.imp id (congrArg Fin.val)⟩
  · have e : inGame real g (call (Sum.inl (KemAsk.dec m ct))) t = .pure (some (G.W.kem.dec (G.W.kem.gen (g (.inr (.kem m)))).2 ct), t) := by
      simp only [inGame, Common.via_call, toPairing, h, ↓reduceDIte]; rfl
    refine ⟨?_, fun r u => by rw [e] at u; obtain rfl := (PMF.mem_support_pure_iff ..).1 u; exact ⟨rfl, rfl, fun _ => .inl⟩⟩
    rw [e, PMF.pure_map, ← withKem_ge g t.1 h]; rfl
theorem agree_enc {m} (h : m < G.W.qRun) (a j) (t : Ring G) (l : t.2.1.length < G.n ^ 2) (n : ⟨m, h⟩ ∉ t.2.2) :
    Agree real g (call (Sum.inl (KemAsk.enc m a j))) t fun c t' => ∃ y, c = some y ∧ t'.2 = ((⟨m, h⟩, y.1) :: t.2.1, t.2.2) := by
  have e : inGame real g (call (Sum.inl (KemAsk.enc m a j))) t = (unif (Key × Key)).map fun k =>
      let y := G.W.kem.enc (G.W.kem.gen (t.1 ⟨m, h⟩)).1 k.1
      (some (y.1, if real then y.2 else k.2), t.1, (⟨m, h⟩, y.1) :: t.2.1, t.2.2) := by
    simp only [inGame, Common.via_call, toPairing, h, ↓reduceDIte, serve_call, beneath, pairHost]
    rw [if_pos ⟨l, n⟩]; rfl
  refine ⟨?_, fun r u => ?_⟩
  · rw [e, PMF.map_comp, ← withKem_lt g t.1 h]; rfl
  · rw [e, PMF.mem_support_map_iff] at u; obtain ⟨k, -, rfl⟩ := u; exact ⟨rfl, _, rfl, rfl⟩
theorem agree_refuse {s : Box' T} {x : Op T} {t} (i : s.lost ∨ Tracks s t)
    (h : Tracks s t → Agree real g (kemAct C' ld s x).run t fun o t' => ∀ r ∈ o, Tracks r.2 t') :
    Agree real g (kemRefuse C' ld s x) t fun r t' => r.2.lost ∨ Tracks r.2 t' := by
  unfold kemRefuse; split_ifs with c
  · exact .pure i
  · exact (h (i.resolve_left fun u => c (.inl u))).bind fun
      | none, _, _, _ => .pure (.inl rfl)
      | some r, _, _, u => .pure (.inr (u r rfl))
theorem Tracks.ring {s : Box' T} {t t' : Ring G} (h : Tracks s t) (e : t'.2.1 = t.2.1)
    (u : ∀ i ∈ t'.2.2, i ∈ t.2.2 ∨ (↑i ∈ s.past ∧ ∀ ms ∈ s.star, ∀ a, Honest a → ms a ≠ i) ∨ ∃ ms ∈ s.star, ∃ j ∈ s.taken, Honest j ∧ ms j = i) :
    Tracks s t' := ⟨h.made, h.inj, e ▸ h.chal, e ▸ h.len, fun i c => (u i c).elim (h.used i) id⟩
theorem agree_send {s : Box' T} {t} (k : Tracks s t) (a j W y) :
    Agree real g (kemAct C' ld s (.send a j W y)).run t fun o t' => ∀ r ∈ o, Tracks r.2 t' := by
  simp only [kemAct]
  split
  swap
  · exact agree_fail
  split_ifs with c
  swap
  · exact agree_fail
  rename_i m n ha hj
  obtain ⟨ha, -, -⟩ := starAt_some ha; obtain ⟨hj, made, ms, st, e⟩ := starAt_some hj
  let P (σ : Sent G) := Finset.univ.filter fun p : Party G × Party G => (σ p.1 p.2).isSome
  have out : (a, j) ∉ P s.sent := by simp [P, c.2.2.1]
  refine Agree.bind (q := call _) (agree_enc (k.made n made) a j t (k.len.trans_lt ?_) fun u => ?_) ?_
  · exact (Finset.card_lt_card ⟨Finset.subset_univ _, fun u => out (u (Finset.mem_univ _))⟩).trans_eq (by simp [sq])
  · rcases k.used _ u with u | ⟨ms', st', j', tk, hj', e'⟩
    · exact u.2 ms st j hj e
    · obtain rfl : ms' = ms := Option.some.inj (st'.symm.trans st)
      exact c.2.2.2.1 (k.inj _ st _ _ hj' hj (e'.trans e.symm) ▸ tk)
  rintro _ t' e₁ ⟨z, rfl, e₂⟩
  have gv : Gives (fun r => r.2 = { s with sent := update s.sent a (update (s.sent a) j (some (z.1, z.2, W))) }) (sendRest C' ld s m a j W y z) := by
    simp only [sendRest]
    repeat' first | exact Gives.pure rfl | refine Gives.any fun _ => ?_ | refine Gives.ite (fun _ => ?_) fun _ => ?_
  have := Agree.side (real := real) (t := t') (fixed_like g (rest_like C' ld (near_kem g _ s) m a j W y z)) gv
  refine ⟨this.1, fun r u => ⟨(this.2 r u).1, fun o ho => ?_⟩⟩
  rw [(this.2 r u).2.1 o ho, (this.2 r u).2.2]
  have old (a' j') (w : (s.sent a' j').isSome) : update s.sent a (update (s.sent a) j (some (z.1, z.2, W))) a' j' = s.sent a' j' := by
    by_cases p : a' = a
    · subst p; rw [update_self, update_of_ne]; rintro rfl; simp [c.2.2.1] at w
    · rw [update_of_ne p]
  refine ⟨k.made, k.inj, fun v w => ?_, ?_, by rw [e₂]; exact k.used⟩
  · rw [e₂] at w
    rcases List.mem_cons.1 w with rfl | w
    · exact ⟨ms, st, a, j, ha, hj, e, by simp⟩
    · obtain ⟨ms, st, a', j', b, b', d, f⟩ := k.chal v w
      exact ⟨ms, st, a', j', b, b', d, (congrArg _ (old _ _ (by cases q : s.sent a' j' <;> simp_all))).trans f⟩
  · rw [e₂, List.length_cons]
    refine (Nat.succ_le_succ k.len).trans ((Finset.card_insert_of_notMem out).ge.trans (Finset.card_le_card fun p w => ?_))
    rcases Finset.mem_insert.1 w with rfl | w
    · simp
    · have w := (Finset.mem_filter.1 w).2; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (congrArg (·.isSome = true) (old _ _ w)).mpr w⟩
theorem agree_step (s : Box' T) (x : Op T) (t) (i : s.lost ∨ Tracks s t) :
    Agree real g (kemAnswer C' ld x s) t fun r t' => r.2.lost ∨ Tracks r.2 t' := by
  have plain (px : Easy x ∨ x = .tries) (n : ∀ a j W y, x ≠ .send a j W y) :
      Agree real g (kemSide (answer C' ld 3 x s)) t fun r t' => r.2.lost ∨ Tracks r.2 t' := by
    have e := (three_like C' ld (near_kem g t.1 s) (fun _ => rfl) x px).symm.trans
      (three_like C' ld (near_low (g := g) (.inl rfl) s) (fun _ => rfl) x px)
    have := Agree.side (real := real) (t := t) (by rw [← fixed_table, ← e, fixed_table]) (answer_steps C' ld 3 s x)
    exact ⟨this.1, fun r u => ⟨(this.2 r u).1, (this.2 r u).2.2 ▸ Tracks.step ld i (this.2 r u).2.1 n⟩⟩
  cases x
  case send => exact agree_refuse C' ld i fun k => agree_send C' ld k ..
  case ek m W =>
    refine agree_refuse C' ld i fun k => ?_
    simp only [kemAct]; split_ifs
    · rw [OptionT.run_map]
      exact (agree_key m t).bind fun a _ _ e => .pure fun r u => by
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 u; exact e ▸ k.keep rfl (fun _ => id) rfl (fun _ => id) fun _ => .inl
    · exact agree_fail
  case dec m ct =>
    refine agree_refuse C' ld i fun k => ?_
    simp only [kemAct]; split_ifs with c
    · rw [OptionT.run_map]
      refine (agree_dec m ct t fun y u e => ?_).bind fun a _ _ e => .pure fun r u => ?_
      · obtain ⟨ms, st, -, j, -, hj, d, -⟩ := k.chal y u; exact c.1 ms st j hj (d.trans (congrArg Prod.fst e))
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 u
        exact (k.keep (s' := { s with past := m :: s.past }) rfl (fun _ => id) rfl (List.subset_cons_self ..) fun _ => .inl).ring e.1
          fun i w => (e.2 i w).imp id fun q : ↑i = m => .inl ⟨q ▸ List.mem_cons_self, q ▸ c.1⟩
    · exact agree_fail
  case take j i' W ct =>
    refine agree_refuse C' ld i fun k => ?_
    simp only [kemAct]
    split
    swap
    · exact agree_fail
    split_ifs with c
    swap
    · exact agree_fail
    rename_i n hj
    obtain ⟨hj, -, ms, st, e⟩ := starAt_some hj
    have k' := k.keep (s' := { s with taken := j :: s.taken }) rfl (List.subset_cons_self ..) rfl (fun _ => id) fun _ => .inl
    rw [OptionT.run_map]
    refine Agree.bind (P := fun _ t' => Tracks { s with taken := j :: s.taken } t') ?_ fun a _ _ u => .pure fun r w => by
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 w; exact u
    split
    · have := Agree.side (real := real) (t := t) (fixed_like g (pair_three (near_kem g _ s) ‹_› j W (number i'))) (leaves_true _)
      exact ⟨this.1, fun r u => ⟨(this.2 r u).1, (this.2 r u).2.2 ▸ k'⟩⟩
    · rename_i f
      refine Agree.bind (q := call _) (agree_dec n ct t fun y u q => ?_) fun a t' _ q => ?_
      · obtain ⟨ms', st', a, j', ha, hj', d, w⟩ := k.chal y u
        obtain rfl : ms' = ms := Option.some.inj (st'.symm.trans st)
        obtain rfl := k.inj _ st _ _ hj' hj ((d.trans (congrArg Prod.fst q)).trans e.symm)
        exact List.find?_eq_none.1 f a (List.mem_finRange a) (decide_eq_true ⟨ha, w.trans (congrArg (some ·.2) q)⟩)
      · have k₂ := k'.ring q.1 fun i w => (q.2 i w).imp id fun z => .inr ⟨ms, st, j, List.mem_cons_self, hj, e.trans z.symm⟩
        cases a with
        | none => exact .pure k₂
        | some a =>
          exact (Agree.side (real := real) (t := t') (p := base (.h (.pair a W (number i') (number j) ct))) rfl (leaves_true _)).bind
            fun _ _ _ u => .pure (u.2 ▸ k₂)
  case tries => exact plain (.inr rfl) nofun
  all_goals exact plain (.inl trivial) nofun
end Rime.BoundSessions.Keygen.Kem
