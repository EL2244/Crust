import SeedEngine.Keyed.Proof.Base
/-! What one step does to marks, salts, runs and joins, and which labels it reads. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile}

theorem put_apply {β : Type} (s : G.H → ℕ → β) (i : G.H) (n : ℕ) (b : β) (j : G.H) (m : ℕ) :
    put s i n b j m = if j = i ∧ m = n then b else s j m := by
  unfold put
  by_cases hj : j = i
  · subst hj
    by_cases hm : m = n
    · subst hm; simp
    · simp [hm]
  · simp [hj]

/-- The run goes on with this state. -/
def Going (b : G.Run) (L : G.Live) : Prop := b = .joining L ∨ b = .live L

/-- A step from s to s', where a start forms the name ρ. -/
structure Step (X : G.Profile) (c : G.Call) (s s' : G.Real) (ρ : G.Dg) : Prop where
  known : s.known.isSome → s'.known.isSome
  still : ¬ IsFix c → s'.known.isSome = s.known.isSome
  salt : ∀ i, (s'.salt i).isSome → (s.salt i).isSome ∨ (i ∉ G.corrupt ∧ s.known.isSome)
  runs : ∀ i n L, Going (s'.runs i n) L → (∃ L₀, Going (s.runs i n) L₀ ∧ L₀.req = L.req ∧ L₀.view.rid = L.view.rid) ∨
    ∃ x priv, c = .start i x priv ∧ X.parse x = some L.req ∧ (s.salt i).isSome ∧ L.view.rid = ρ
  joined : ∀ i n y, s'.joined i n = some y → s.joined i n = some y ∨ ∃ L, Going (s.runs i n) L ∧ y = (L.req.prog, L.view.rid)

/-- Some step leads to the state in the result. -/
def Stepped (X : G.Profile) (c : G.Call) (s : G.Real) {β : Type} (r : β × G.Real) : Prop := ∃ ρ, Step X c s r.2 ρ

theorem Stepped.same {c : G.Call} {s s' : G.Real} {β : Type} {b : β} (k : s'.known = s.known) (a : s'.salt = s.salt)
    (r : s'.runs = s.runs) (j : s'.joined = s.joined) : Stepped X c s (b, s') :=
  ⟨Classical.arbitrary _, fun h => k ▸ h, fun _ => by rw [k], fun i h => .inl (a ▸ h),
    fun i n L h => .inl ⟨L, r ▸ h, rfl, rfl⟩, fun i n y h => .inl (j ▸ h)⟩

theorem Stepped.put {c : G.Call} {s s' : G.Real} {β : Type} {b : β} {i : G.H} {n : ℕ} {u : G.Run} (k : s'.known = s.known)
    (a : s'.salt = s.salt) (r : s'.runs = put s.runs i n u)
    (hu : ∀ L, Going u L → ∃ L₀, Going (s.runs i n) L₀ ∧ L₀.req = L.req ∧ L₀.view.rid = L.view.rid)
    (j : s'.joined = s.joined ∨ ∃ L, Going (s.runs i n) L ∧ s'.joined = put s.joined i n (some (L.req.prog, L.view.rid))) :
    Stepped X c s (b, s') := by
  refine ⟨Classical.arbitrary _, fun h => k ▸ h, fun _ => by rw [k], fun i h => .inl (a ▸ h), fun l m L h => .inl ?_,
    fun l m y h => ?_⟩
  · dsimp only at h
    rw [r, put_apply] at h
    split_ifs at h with e
    · obtain ⟨rfl, rfl⟩ := e; exact hu L h
    · exact ⟨L, h, rfl, rfl⟩
  · dsimp only at h
    rcases j with j | ⟨L, hL, j⟩
    · exact .inl (j ▸ h)
    · rw [j, put_apply] at h
      split_ifs at h with e
      · obtain ⟨rfl, rfl⟩ := e; exact .inr ⟨L, hL, (Option.some.inj h).symm⟩
      · exact .inl h

theorem not_going_stopped (L : G.Live) : ¬ Going .stopped L := fun h => by rcases h with h | h <;> cases h
theorem not_going_passed {rid out} (L : G.Live) : ¬ Going (.passed rid out) L := fun h => by rcases h with h | h <;> cases h
theorem going_live {L L' : G.Live} (h : Going (.live L) L') : L' = L := by rcases h with h | h <;> cases h; rfl
theorem going_joining {L L' : G.Live} (h : Going (.joining L) L') : L' = L := by rcases h with h | h <;> cases h; rfl

theorem send_frame (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) :
    Common.Leaves (fun o => o.2.req = L.req ∧ o.2.view = L.view) (L.send X t j y) := by
  unfold Live.send
  dsimp only
  split_ifs
  all_goals first | exact Ends.seq _ fun _ => Ends.pure ⟨rfl, rfl⟩ | exact Ends.pure ⟨rfl, rfl⟩

theorem advance_keeps {Q : Type} {R : Q → Type} (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (P : G.Program) (j : G.H)
    (v : G.View) (sent : G.Msg) (e : G.Str) :
    Common.Leaves (fun o => ∀ v', o = some v' → v'.rid = v.rid) (advance ask X P j v sent e) := by
  unfold advance
  dsimp only
  split
  · exact Ends.pure fun _ k => by cases k
  · have last {c : Prop} [Decidable c] {w : G.View} (h : w.rid = v.rid) : Common.Leaves (fun o => ∀ v', o = some v' → v'.rid = v.rid)
        (pure (if c then none else some w) : Prog Q R _) := Ends.pure fun v' k => by
      split_ifs at k
      cases k; exact h
    split_ifs
    all_goals first
      | exact Ends.pure fun _ k => by cases k
      | exact Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.seq _ fun _ => last rfl

/-- A start that gives a name had a salt. -/
theorem start_salt (s : G.Real) (i : G.H) (x : G.Name) (priv : G.Priv) :
    Common.Leaves (fun r => Stepped X (.start i x priv) s r ∧ (r.1.isSome → (s.salt i).isSome)) (engine X (.start i x priv) s) := by
  simp only [engine]
  split
  · exact Ends.pure ⟨.same rfl rfl rfl rfl, fun h => by cases h⟩
  · next y hy =>
    split_ifs with fit
    · have has : (s.salt i).isSome := by rw [fit.2.1]; rfl
      refine Ends.seq _ fun rid => Ends.pure ⟨⟨rid, id, fun _ => rfl, fun l h => .inl ?_, fun l m L h => ?_, fun _ _ _ => .inl⟩,
        fun _ => has⟩
      · dsimp only at h
        by_cases e : l = i
        · exact e ▸ has
        · rwa [update_of_ne e] at h
      · dsimp only at h
        rw [put_apply] at h
        split_ifs at h with e
        · obtain ⟨rfl, rfl⟩ := e
          obtain rfl := going_joining h
          exact .inr ⟨x, priv, rfl, hy, has, rfl⟩
        · exact .inl ⟨L, h, rfl, rfl⟩
    · exact Ends.pure ⟨.same rfl rfl rfl rfl, fun h => by cases h⟩

theorem stepped_engine (c : G.Call) (s : G.Real) : Common.Leaves (Stepped X c s) (engine X c s) := by
  have stop {β : Type} (b : β) (i n) : Stepped X c s (b, { s with runs := put s.runs i n .stopped }) :=
    .put rfl rfl rfl (fun L h => absurd h (not_going_stopped L)) (.inl rfl)
  cases c with
  | hash z => exact fun _ => Stepped.same rfl rfl rfl rfl
  | fix k =>
    exact ⟨Classical.arbitrary _, fun _ => rfl, fun h => absurd ⟨k, rfl⟩ h, fun _ => .inl,
      fun _ _ L h => .inl ⟨L, h, rfl, rfl⟩, fun _ _ _ => .inl⟩
  | store k l v y => exact Stepped.same rfl rfl rfl rfl
  | draw i =>
    simp only [engine]
    split_ifs with h
    · refine fun a => ⟨Classical.arbitrary _, id, fun _ => rfl, fun l e => ?_, fun _ _ L h => .inl ⟨L, h, rfl, rfl⟩,
        fun _ _ _ => .inl⟩
      by_cases e' : l = i
      · exact .inr (e' ▸ h)
      · exact .inl (by simpa only [update_of_ne e'] using e)
    · exact Stepped.same rfl rfl rfl rfl
  | start i x priv => exact Ends.mono (start_salt s i x priv) fun _ h => h.1
  | join i n y entry =>
    simp only [engine]
    split
    · next L hL =>
      split_ifs
      · refine Ends.bind (send_frame _ _ _ _) fun o ho => Ends.pure (.put rfl rfl rfl (fun L' h => ?_) (.inr ⟨L, .inl hL, rfl⟩))
        obtain rfl := going_live h
        exact ⟨L, .inl hL, ho.1.symm, by rw [ho.2]⟩
      · exact stop _ _ _
    · exact Stepped.same rfl rfl rfl rfl
  | reply i n e entry =>
    simp only [engine]
    split
    · next L hL =>
      split_ifs
      · refine Ends.bind (advance_keeps _ _ _ _ _ _) fun o ho => ?_
        cases o with
        | none => exact stop _ _ _
        | some v =>
          refine Ends.bind (send_frame _ _ _ _) fun o ho' => Ends.pure (.put rfl rfl rfl (fun L' h => ?_) (.inl rfl))
          obtain rfl := going_live h
          exact ⟨L, .inr hL, ho'.1.symm, by rw [ho'.2]; exact (ho v rfl).symm⟩
      · exact stop _ _ _
    · exact Stepped.same rfl rfl rfl rfl
  | aside i n p y =>
    simp only [engine]
    split
    · next L hL =>
      refine Ends.pure (.put rfl rfl rfl (fun L' h => ?_) (.inl rfl))
      split_ifs at h
      · obtain rfl := going_live h
        exact ⟨L, .inr hL, rfl, rfl⟩
      · exact absurd h (not_going_stopped _)
    · exact Stepped.same rfl rfl rfl rfl
  | verdict i n y =>
    simp only [engine]
    split
    · split_ifs
      · exact Ends.pure (.put rfl rfl rfl (fun L h => absurd h (not_going_passed L)) (.inl rfl))
      · exact stop _ _ _
    · exact Stepped.same rfl rfl rfl rfl
  | result i n => exact Stepped.same rfl rfl rfl rfl
  | peek i n late => exact Stepped.same rfl rfl rfl rfl

theorem Stepped.of_on {c : G.Call} {s : G.Real} {t : G.Table} {β : Type} {r : β × G.Real} (h : Stepped X c (s.on t) r) :
    Stepped X c s r := by
  obtain ⟨ρ, h⟩ := h
  have e : (s.on t).known.isSome = s.known.isSome := Option.isSome_map
  exact ⟨ρ, fun k => h.known (e ▸ k), fun k => (h.still k).trans e, fun i k => e ▸ h.salt i k, h.runs, h.joined⟩

theorem stepped_asks (c : G.Call) (s : G.Real) : Common.Leaves (Stepped X c s) (asks X c s) := by
  have stop {β : Type} (b : β) (i n) : Stepped X c s (b, { s with runs := put s.runs i n .stopped }) :=
    .put rfl rfl rfl (fun L h => absurd h (not_going_stopped L)) (.inl rfl)
  have onto (t : G.Table) : Common.Leaves (Stepped X c s) (hashOnly (engine X c (s.on t))) :=
    Ends.via (Ends.mono (stepped_engine c _) fun _ => Stepped.of_on) _
  cases c with
  | start i x priv =>
    simp only [asks]
    refine Ends.bind (Ends.via (stepped_engine _ s) _) fun o ho => ?_
    split
    · exact Ends.seq _ fun _ => Ends.pure ho
    · exact Ends.pure ho
  | join i n y entry =>
    simp only [asks]
    split
    · exact Ends.seq _ onto
    · exact Stepped.same rfl rfl rfl rfl
  | reply i n e entry =>
    simp only [asks]
    split
    · next L hL =>
      split_ifs
      · refine Ends.bind (Ends.via (advance_keeps _ _ _ _ _ _) _) fun o ho => ?_
        cases o with
        | none => exact stop _ _ _
        | some v =>
          refine Ends.seq _ fun t => Ends.bind (Ends.via (send_frame _ _ _ _) _) fun o ho' =>
            Ends.pure (.put rfl rfl rfl (fun L' h => ?_) (.inl rfl))
          obtain rfl := going_live h
          exact ⟨L, .inr hL, ho'.1.symm, by rw [ho'.2]; exact (ho v rfl).symm⟩
      · exact stop _ _ _
    · exact Stepped.same rfl rfl rfl rfl
  | verdict i n y =>
    simp only [asks]
    split
    · exact Ends.seq _ onto
    · exact Stepped.same rfl rfl rfl rfl
  | peek i n late =>
    simp only [asks]
    split
    · exact Ends.seq _ onto
    · exact Stepped.same rfl rfl rfl rfl
  | _ => simp only [asks]; exact Ends.via (stepped_engine _ s) _

/-- The reads that a call may make on a state: the reader, its program and the labels. -/
inductive Wanted (X : G.Profile) (s : G.Real) : G.Call → G.H → G.Program → (G.Use → Prop) → Prop
  | start {i x priv y} (rid) : X.parse x = some y → (s.salt i).isSome →
      Wanted X s (.start i x priv) i y.prog fun u => ∃ v, u = .join rid i v
  | join {i n y entry L} : s.runs i n = .joining L →
      Wanted X s (.join i n y entry) i L.req.prog fun u => L.Wants u ∨ ∃ j, u = .join L.view.rid j i
  | reply {i n e entry L} (v : G.View) : s.runs i n = .live L → v.rid = L.view.rid →
      Wanted X s (.reply i n e entry) i L.req.prog (Live.Wants { L with view := v })
  | verdict {i n y L} : s.runs i n = .live L → Wanted X s (.verdict i n y) i L.req.prog L.Wants
  | peek {i n late y} : s.joined i n = some y → Wanted X s (.peek i n late) i y.1 fun u => ∃ U, u = .seed y.2 U

theorem hashOnly_zero {o : G.Ask → Bool} (ho : ∀ z, o (.inl z) = false) {β : Type} (p : Prog G.Hash (Hash.Ans G) β) :
    (hashOnly p).Calls o 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun z => .call_zero (ho z) _) (.none p 0)

/-- The reads of a step are those of one reading that the call may make. -/
theorem asks_reads {o : G.Ask → Bool} (ho : ∀ z, o (.inl z) = false) {c : G.Call} {s : G.Real} {n : ℕ}
    (h : ∀ i P p, Wanted X s c i P p → (reading i P p).Calls o n) : (asks X c s).Calls o n := by
  have z {β : Type} (p : Prog G.Hash (Hash.Ans G) β) : (hashOnly p).Calls o 0 := hashOnly_zero ho p
  cases c with
  | start i x priv =>
    simp only [asks]
    refine (Ends.calls (b := n) (Ends.via (start_salt s i x priv) _) (z _) fun r hr => ?_).mono (by omega)
    split
    · next rid _ y e hy => exact Prog.Calls.bind (b := 0) (h _ _ _ (.start rid hy (hr.2 (by rw [e]; rfl)))) fun _ => trivial
    · trivial
  | join i n y entry =>
    simp only [asks]
    split
    · next L hL => exact Prog.Calls.bind (b := 0) (h _ _ _ (.join hL)) fun _ => z _
    · trivial
  | reply i k e entry =>
    simp only [asks]
    split
    · next L hL =>
      split_ifs
      · refine (Ends.calls (b := n) (Ends.via (advance_keeps _ _ _ _ _ _) _) (z _) fun r hr => ?_).mono (by omega)
        cases r with
        | none => trivial
        | some v =>
          exact Prog.Calls.bind (b := 0) (h _ _ _ (.reply v hL (hr v rfl))) fun _ =>
            Prog.Calls.bind (a := 0) (b := 0) (z _) fun _ => trivial
      · trivial
    · trivial
  | verdict i n y =>
    simp only [asks]
    split
    · next L hL => exact Prog.Calls.bind (b := 0) (h _ _ _ (.verdict hL)) fun _ => z _
    · trivial
  | peek i n late =>
    simp only [asks]
    split
    · next y hy => exact Prog.Calls.bind (b := 0) (h _ _ _ (.peek hy)) fun _ => z _
    · trivial
  | _ => exact (z _).mono n.zero_le

theorem collect_calls (o : G.Ask → Bool) (j : G.H) (P : G.Program) :
    ∀ l : List G.Use, (collect j P l).Calls o (l.countP fun u => o (.inr (j, P, u)))
  | [] => trivial
  | u :: l => by
    refine ((Prog.Calls.call _).bind fun a => (collect_calls o j P l).map).mono ?_
    rw [List.countP_cons]
    cases o (.inr (j, P, u)) <;> simp [add_comm]

theorem reading_calls (o : G.Ask → Bool) (j : G.H) (P : G.Program) (p : G.Use → Prop) :
    (reading j P p).Calls o #{u | (Has j u.key ∧ p u) ∧ o (.inr (j, P, u))} := by
  refine (collect_calls o j P _).map.mono (le_of_eq ?_)
  have key (s : Finset G.Use) (f : G.Use → Bool) : s.toList.countP f = #{u ∈ s | f u} := by
    rw [card_def, filter_val, ← Multiset.countP_eq_card_filter, ← coe_toList s, Multiset.coe_countP]
    simp
  rw [key, filter_filter]

theorem reading_zero {o : G.Ask → Bool} {j : G.H} {P : G.Program} {p : G.Use → Prop}
    (h : ∀ u, Has j u.key → p u → o (.inr (j, P, u)) = false) : (reading j P p).Calls o 0 :=
  (reading_calls o j P p).mono (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun u _ k => by simp [h u k.1.1 k.1.2] at k)))

end SeedEngine.Keyed.Proof
