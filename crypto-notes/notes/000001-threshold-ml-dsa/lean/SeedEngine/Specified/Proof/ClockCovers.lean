import SeedEngine.Specified.Proof.RealCounts
/-! The call for time serves each stream that a step reads. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Keyed.Proof
set_option linter.unusedSectionVars false

section Logs
variable {Q α β : Type} {R : Q → Type}

/-- On each path each call meets E with the result. -/
def Noted : Prog Q R α → (α → Q → Prop) → Prop
  | .ret _, _ => True
  | .draw _ k, E => ∀ b, Noted (k b) E
  | .ask y k, E => ∀ r, Common.Leaves (E · y) (k r) ∧ Noted (k r) E

theorem noted_served {σ : Type} {P : α → Prop} {p : Prog Q R α} (hp : Common.Leaves P p) (h : (x : Q) → σ → Prog Q R (R x × σ))
    (s : σ) : Common.Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact Ends.seq _ fun r => ih r.1 (hp r.1) r.2

/-- The list of calls holds such calls only. -/
theorem Noted.log {p : Prog Q R α} {E : α → Q → Prop} (h : Noted p E) (l : List Q) :
    Common.Leaves (fun r => ∀ y ∈ r.2, y ∈ l ∨ E r.1 y) (p.serve (fun y l => (·, y :: l) <$> (call y : Prog Q R _)) l) := by
  induction p generalizing l with
  | ret a => exact fun _ => .inl
  | draw d k ih => exact fun b => ih b (h b) l
  | ask x k ih =>
    intro r
    refine Ends.mono (Ends.and (ih r (h r).2 (x :: l)) (noted_served (h r).1 _ _)) fun a e y hy => ?_
    rcases e.1 y hy with m | m
    · rcases List.mem_cons.1 m with rfl | m
      exacts [.inr e.2, .inl m]
    · exact .inr m

/-- All calls meet ok, and ok is enough at each result. -/
theorem Noted.of_calls {p : Prog Q R α} {E : α → Q → Prop} {ok : Q → Prop} (h : p.Calls (fun y => ¬ ok y) 0)
    (l : Common.Leaves (fun a => ∀ y, ok y → E a y) p) : Noted p E := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b) (l b)
  | ask x k ih =>
    have hx : ok x := by simpa using h.1
    exact fun r => ⟨Ends.mono (l r) fun a e => e x hx, ih r ((h.2 r).mono (Nat.zero_sub _).le) (l r)⟩

/-- A first part whose calls meet E with any result. -/
theorem Noted.after {p : Prog Q R α} {f : α → Prog Q R β} {E : β → Q → Prop} {o : Q → Bool} {J : α → Prop}
    (ho : ∀ y, o y = false → ∀ b, E b y) (h : p.Calls o 0) (l : Common.Leaves J p) (hf : ∀ a, J a → Noted (f a) E) :
    Noted (p >>= f) E := by
  induction p with
  | ret a => exact hf a l
  | draw d k ih => exact fun b => ih b (h b) (l b)
  | ask x k ih =>
    have hx : o x = false := by simpa using h.1
    exact fun r => ⟨Ends.mono (Ends.triv _) fun b _ => ho x hx b, ih r ((h.2 r).mono (Nat.zero_sub _).le) (l r)⟩

theorem Noted.mono {p : Prog Q R α} {E E' : α → Q → Prop} (h : Noted p E) (i : ∀ a y, E a y → E' a y) : Noted p E' := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ⟨Ends.mono (h r).1 fun a => i a x, ih r (h r).2⟩
end Logs

variable {G : Setting} [G.Chosen] {X : G.Profile} {I : Intake G}

/-- The call goes to the hash, or it reads a label that is due at the stage of a run in this state. -/
def DueIn (s : G.Real) : G.Ask → Prop
  | .inl _ => True
  | .inr (j, P, u) => ∃ n t, realStage s j n = some t ∧ t.prog = P ∧ t.Due j u

/-- The call reads a seed for known values. -/
def Peeks (c : G.Call) (s : G.Real) : G.Ask → Prop
  | .inl _ => True
  | .inr (j, P, u) => ∃ n late rid U, c = .peek j n late ∧ s.joined j n = some (P, rid) ∧ u = .seed rid U ∧ Has j u.key

theorem stage_going {s : G.Real} {i : G.H} {n : ℕ} {L : G.Live} (h : Going (s.runs i n) L) :
    realStage s i n = some ⟨L.req.prog, L.view.rid, L.view.now⟩ := by
  rcases h with h | h <;> simp only [realStage, h]

theorem wants_due {L : G.Live} {i : G.H} {u : G.Use} (h : Has i u.key) (w : L.Wants u) :
    Stage.Due ⟨L.req.prog, L.view.rid, L.view.now⟩ i u := by
  refine ⟨h, ?_⟩
  cases u
  exacts [w, w.elim, w.2.2, w.2, w.2.2]

theorem covers_hash {ok : G.Ask → Prop} (h : ∀ z, ok (.inl z)) {β : Type} (p : Prog G.Hash (Hash.Ans G) β) :
    (hashOnly p).Calls (fun y => ¬ ok y) 0 := hashOnly_zero (fun z => decide_eq_false (not_not_intro (h z))) p

theorem covers_reading {ok : G.Ask → Prop} {j : G.H} {P : G.Program} {p : G.Use → Prop}
    (h : ∀ u, Has j u.key → p u → ok (.inr (j, P, u))) : (reading j P p).Calls (fun y => ¬ ok y) 0 :=
  reading_zero fun u a b => decide_eq_false (not_not_intro (h u a b))

theorem covers_left {E : G.Ask → Prop} (h : ∀ z, E (.inl z)) (y : G.Ask) (e : y.isRight = false) : E y := by
  cases y
  exacts [h _, nomatch e]

/-- A reply reads under the new digest, at which the run goes on. -/
theorem covers_reply (i : G.H) (n : ℕ) (e : G.Str) (entry : G.Entry) (s : G.Real) :
    Noted (asks X (.reply i n e entry) s) fun r => DueIn r.2 := by
  simp only [asks]
  split
  · next L hL =>
    split_ifs
    · refine .after (o := Sum.isRight) (fun y a b => covers_left (fun _ => trivial) y a) (hashOnly_zero (fun _ => rfl) _)
        (Ends.triv _) fun o _ => ?_
      cases o with
      | none => trivial
      | some v =>
        refine .of_calls (ok := DueIn { s with runs := put s.runs i n (.live { L with view := v }) })
          (.bind (a := 0) (b := 0) (covers_reading fun u a w =>
              ⟨n, _, stage_going (L := { L with view := v }) (.inr (by simp [put_apply])), rfl, wants_due a w⟩)
            fun _ => .bind (a := 0) (b := 0) (covers_hash (fun _ => trivial) _) fun _ => trivial)
          (Ends.seq _ fun t => Ends.bind (Ends.via (send_frame ..) _) fun o ho => Ends.pure ?_)
        rintro (z | ⟨j, P, u⟩) h
        · trivial
        · obtain ⟨m, t, a, b⟩ := h
          refine ⟨m, t, Eq.trans ?_ a, b⟩
          simp only [realStage, put_apply]
          split_ifs
          · simp only [ho.1, ho.2]
          · rfl
    · trivial
  · trivial

theorem covers_asks (c : G.Call) (s : G.Real) : Noted (asks X c s) fun r y => DueIn s y ∨ DueIn r.2 y ∨ Peeks c s y := by
  cases c with
  | start i x priv =>
    simp only [asks]
    refine .after (o := Sum.isRight) (J := fun o => ∀ a y, o.1 = some a → X.parse x = some y →
        realStage o.2 i (s.count i) = some ⟨y.prog, a.1, a.1⟩) (fun y a b => .inl (covers_left (fun _ => trivial) y a))
      (hashOnly_zero (fun _ => rfl) _) (Ends.via ?_ _) fun o ho => ?_
    · simp only [engine]
      split
      · exact Ends.pure nofun
      · next y hy =>
        split_ifs
        · refine Ends.seq _ fun rid => Ends.pure fun a y' e e' => ?_
          cases e
          cases hy.symm.trans e'
          simp only [realStage, put_apply, and_self, if_true]
          rfl
        · exact Ends.pure nofun
    · split
      · next rid m y e hy =>
        refine .of_calls (ok := DueIn o.2) (.bind (a := 0) (b := 0) (covers_reading ?_) fun _ => trivial)
          (Ends.seq _ fun _ => Ends.pure fun _ h => .inr (.inl h))
        rintro u a ⟨v, rfl⟩
        exact ⟨_, _, ho _ _ e hy, rfl, a, rfl⟩
      · trivial
  | join i n y entry =>
    simp only [asks]
    split
    · next L hL =>
      refine .of_calls (ok := DueIn s) (.bind (a := 0) (b := 0) (covers_reading ?_) fun _ => covers_hash (fun _ => trivial) _)
        (Ends.mono (Ends.triv _) fun _ _ _ h => .inl h)
      rintro u a (w | ⟨j, rfl⟩)
      exacts [⟨n, _, stage_going (.inl hL), rfl, wants_due a w⟩, ⟨n, _, stage_going (.inl hL), rfl, a, rfl⟩]
    · trivial
  | reply i n e entry => exact (covers_reply ..).mono fun _ _ h => .inr (.inl h)
  | verdict i n y =>
    simp only [asks]
    split
    · next L hL =>
      exact .of_calls (ok := DueIn s) (.bind (a := 0) (b := 0)
        (covers_reading fun u a w => ⟨n, _, stage_going (.inr hL), rfl, wants_due a w⟩) fun _ => covers_hash (fun _ => trivial) _)
        (Ends.mono (Ends.triv _) fun _ _ _ h => .inl h)
    · trivial
  | peek i n late =>
    simp only [asks]
    split
    · next y hy =>
      refine .of_calls (ok := Peeks (.peek i n late) s) (.bind (a := 0) (b := 0) (covers_reading ?_) fun _ =>
        covers_hash (fun _ => trivial) _) (Ends.mono (Ends.triv _) fun _ _ _ h => .inr (.inr h))
      rintro u a ⟨U, rfl⟩
      exact ⟨n, late, y.2, U, rfl, hy, rfl, a⟩
    · trivial
  | _ => exact .of_calls (ok := DueIn s) (covers_hash (fun _ => trivial) _) (Ends.mono (Ends.triv _) fun _ _ _ h => .inl h)

/-- A step notes a run as joined only with the program and name at which it goes on. -/
def JoinedOn (s s' : G.Real) : Prop :=
  ∀ j n, s'.joined j n = s.joined j n ∨ ∃ t, realStage s' j n = some t ∧ s'.joined j n = some (t.prog, t.rid)

theorem joinedOn_same {s s' : G.Real} (e : s'.joined = s.joined) : JoinedOn s s' := fun j n => .inl (by rw [e])

theorem joined_reply (i : G.H) (n : ℕ) (e : G.Str) (entry : G.Entry) (s : G.Real) :
    Common.Leaves (fun r => r.2.joined = s.joined) (asks X (.reply i n e entry) s) := by
  simp only [asks]
  split
  · split_ifs
    · refine Ends.seq _ fun o => ?_
      cases o
      exacts [rfl, Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.pure rfl]
    · rfl
  · rfl

theorem joined_aside (i : G.H) (n : ℕ) (p : G.Place) (y) (s : G.Real) :
    Common.Leaves (fun r => r.2.joined = s.joined) (asks X (.aside i n p y) s) := by
  simp only [asks, engine]
  split <;> rfl

theorem joined_asks (c : G.Call) (s : G.Real) : Common.Leaves (fun r => JoinedOn s r.2) (asks X c s) := by
  cases c with
  | start i x priv =>
    simp only [asks]
    refine Ends.bind (P := fun o => o.2.joined = s.joined) (Ends.via ?_ _) fun o ho => ?_
    · simp only [engine]
      split
      · rfl
      · split_ifs
        exacts [Ends.seq _ fun _ => Ends.pure rfl, rfl]
    · split
      exacts [Ends.seq _ fun _ => Ends.pure (joinedOn_same ho), joinedOn_same ho]
  | join i n y entry =>
    simp only [asks]
    split
    · next L hL =>
      refine Ends.seq _ fun t => Ends.via ?_ _
      have hL' : (s.on t).runs i n = .joining L := hL
      simp only [engine, hL']
      split_ifs
      · refine Ends.bind (send_frame ..) fun o ho => Ends.pure fun j m => ?_
        simp only [realStage, put_apply]
        split_ifs
        · exact .inr ⟨_, rfl, by rw [ho.1, ho.2]⟩
        · exact .inl rfl
      · exact joinedOn_same rfl
    · exact joinedOn_same rfl
  | reply i n e entry => exact Ends.mono (joined_reply ..) fun _ => joinedOn_same
  | aside i n p y => exact Ends.mono (joined_aside ..) fun _ => joinedOn_same
  | verdict i n y =>
    simp only [asks]
    split
    · refine Ends.seq _ fun t => Ends.via ?_ _
      simp only [engine]
      split
      · split_ifs <;> exact joinedOn_same rfl
      · exact joinedOn_same rfl
    · exact joinedOn_same rfl
  | peek i n late =>
    simp only [asks]
    split
    exacts [Ends.seq _ fun t => joinedOn_same rfl, joinedOn_same rfl]
  | draw i =>
    simp only [asks, engine]
    split_ifs
    exacts [fun _ => joinedOn_same rfl, joinedOn_same rfl]
  | hash z => exact fun _ => joinedOn_same rfl
  | _ => exact joinedOn_same rfl

theorem covers_taking (c : G.Call) (s : G.Real) : (Noted (taking X I c s) fun r y => DueIn s y ∨ DueIn r.2 y ∨ Peeks c s y) ∧
    Common.Leaves (fun r => JoinedOn s r.2) (taking X I c s) := by
  have base := And.intro (covers_asks (X := X) c s) (joined_asks (X := X) c s)
  cases c with
  | reply i n e entry =>
    simp only [taking]
    split
    · next L _ =>
      refine ⟨.after (o := fun _ => true) nofun (realFold_zero (fun s y => .map ?_) _ s) (Ends.triv _) fun t _ =>
        (covers_reply i n (I.fill L.req.prog i (L.view.len + 1) L.sent e) entry t).mono fun _ _ h => .inr (.inl h), Ends.bind (realFold_keeps (J := fun t => t.joined = s.joined)
          (fun t y ht => Ends.map' (joined_aside ..) fun _ a => Eq.trans a ht) _ s rfl) fun t ht =>
            Ends.mono (joined_reply i n (I.fill L.req.prog i (L.view.len + 1) L.sent e) entry t) fun _ a => joinedOn_same (Eq.trans a ht)⟩
      simp only [asks, engine]
      split <;> trivial
    · exact base
  | _ => exact base

theorem timeCovers : TimeCovers := fun G _ X I c s => by
  obtain ⟨a, b⟩ := covers_taking (X := X) (I := I) c s
  refine Ends.mono (Ends.and (a.log []) (noted_served b _ _)) fun r h => ⟨fun j P u m => ?_, h.2⟩
  rcases (h.1 _ m).resolve_left List.not_mem_nil with ⟨n, t, e, k⟩ | ⟨n, t, e, k⟩ | k
  exacts [.inl ⟨n, t, .inl e, k⟩, .inl ⟨n, t, .inr e, k⟩, .inr k]

end SeedEngine.Specified.Proof
