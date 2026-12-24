import SeedEngine.Specified.Witness.PassesStrings
/-! # Control: a party that does not read its private replies from the string never passes -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Setting Streaming
open SeedEngine.Proof.Honest hiding asks
open Keyed.Proof
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {X : G.Profile} {I : Intake G} {p : G.Plan}
  {wrap : G.H → ℕ → G.Msg → G.Str} {i : G.H} {t : G.Place}

variable (i t) in
/-- The run has not passed, and it still lacks the reply at the place. -/
def Lacks : G.Run → Prop
  | .joining L | .live L => L.got t = none ∧ L.req.prog.target t = some i
  | .passed .. => False
  | _ => True

variable (i t) in
/-- So do all runs of the party. -/
def AllLack (x : G.Real) : Prop := ∀ n, Lacks i t (x.runs i n)

theorem AllLack.put {x x' : G.Real} (h : AllLack i t x) {j n b} (e : x'.runs = put x.runs j n b) (hb : j = i → Lacks i t b) : AllLack i t x' :=
  fun m => by
    rw [e, put_apply]
    split_ifs with c
    exacts [hb c.1.symm, h m]

omit [G.Chosen] in
theorem send_got (L : G.Live) (u : G.Table) (j : G.H) (y : G.Entry) :
    Common.Leaves (fun o => o.2.got = L.got ∧ o.2.req = L.req) (L.send X u j y) := by
  unfold Live.send
  dsimp only
  split_ifs
  exacts [Ends.seq _ fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]

/-- The calls for private replies. -/
def isAside : G.Call → Bool
  | .aside .. => true
  | _ => false

section Steps
variable (hX : ∀ x y, X.parse x = some y → y.prog.target t = some i)
include hX

theorem engine_lacks {c : G.Call} (hc : isAside c = false) (hr : ∀ j n e y, c ≠ .reply j n e y) {x : G.Real} (h : AllLack i t x) :
    Common.Leaves (fun r => AllLack i t r.2) (engine X c x) := by
  cases c with
  | hash z => exact fun _ => h
  | draw j => simp only [engine]; split_ifs; exacts [fun _ => h, h]
  | start j z priv =>
    simp only [engine]
    split
    · exact h
    · split_ifs
      exacts [fun _ => h.put rfl fun _ => ⟨rfl, hX _ _ ‹_›⟩, h]
  | join j n y e =>
    simp only [engine]
    split
    · rename_i L k
      split_ifs
      · exact Ends.bind (send_got ..) fun o ⟨a, b⟩ => h.put rfl fun c => by
          have := h n
          rw [← c, k] at this
          exact ⟨a ▸ this.1, b ▸ c ▸ this.2⟩
      · exact h.put rfl fun _ => trivial
    · exact h
  | reply j n e y => exact absurd rfl (hr _ _ _ _)
  | aside j n q y => cases hc
  | verdict j n y =>
    simp only [engine]
    split
    · rename_i L k
      split_ifs with c
      · refine h.put rfl fun e => ?_
        have := h n
        rw [← e, k] at this
        have b := c.2.1 t (e ▸ this.2)
        rw [this.1] at b
        cases b
      · exact h.put rfl fun _ => trivial
    · exact h
  | _ => exact h

theorem asks_lacks {c : G.Call} (hc : isAside c = false) {x : G.Real} (h : AllLack i t x) :
    Common.Leaves (fun r => AllLack i t r.2) (asks X c x) := by
  have onto (u : G.Table) (hr : ∀ j n e y, c ≠ .reply j n e y) : Common.Leaves (fun r => AllLack i t r.2) (hashOnly (engine X c (x.on u))) :=
    Ends.via (engine_lacks hX hc hr (x := x.on u) h) _
  have here (hr : ∀ j n e y, c ≠ .reply j n e y) : Common.Leaves (fun r => AllLack i t r.2) (hashOnly (engine X c x)) :=
    Ends.via (engine_lacks hX hc hr h) _
  cases c with
  | start j z priv =>
    refine Ends.bind (Ends.via (engine_lacks hX hc (fun _ _ _ _ e => by cases e) h) _) fun o ho => ?_
    split
    exacts [Ends.seq _ fun _ => ho, ho]
  | join j n y e => simp only [asks]; split; exacts [Ends.seq _ fun u => onto u fun _ _ _ _ e => (by cases e), h]
  | reply j n e y =>
    simp only [asks]
    split
    · rename_i L k
      split_ifs
      · refine Ends.seq _ fun o => ?_
        cases o
        · exact h.put rfl fun _ => trivial
        · exact Ends.seq _ fun u => Ends.bind (Ends.via (send_got ..) _) fun o ⟨a, b⟩ => h.put rfl fun c => by
            have := h n
            rw [← c, k] at this
            exact ⟨a ▸ this.1, b ▸ c ▸ this.2⟩
      · exact h.put rfl fun _ => trivial
    · exact h
  | verdict j n y => simp only [asks]; split; exacts [Ends.seq _ fun u => onto u fun _ _ _ _ e => (by cases e), h]
  | peek j n late => simp only [asks]; split; exacts [Ends.seq _ fun u => onto u fun _ _ _ _ e => (by cases e), h]
  | _ => exact here fun _ _ _ _ e => by cases e

theorem opened_lacks (deaf : ∀ P j r e, I.split P j r e = []) (C F) (c : S.Act) (hc : Act.mark isAside c = false) {s}
    (h : AllLack i t s.1) : Common.Leaves (fun r => AllLack i t r.2.1) (opened X I C F c s) := by
  have tk {c : G.Call} (hc : isAside c = false) : Common.Leaves (fun r => AllLack i t r.2) (taking X I c s.1) := by
    cases c with
    | reply j n e y =>
      simp only [taking, deaf, List.foldlM_nil, pure_bind]
      have one (w : G.Str) := asks_lacks hX (c := .reply j n w y) rfl h
      split
      exacts [one (I.fill ..), one e]
    | _ => exact asks_lacks hX hc h
  rcases c with c | _ | _ | _ | _ | _
  · have := tk (c := c) hc
    cases c <;> first | exact h | exact Ends.map' (Ends.via this _) fun _ => id
  · refine Ends.map' (P := fun r => AllLack i t r.2) ?_ fun _ => id
    unfold salted
    split_ifs
    exacts [fun _ _ => h, h]
  · exact h
  all_goals exact Ends.map _ fun _ => h
end Steps

omit [G.Chosen] in
theorem hashing_apart {α : Type} (q : Prog G.Hash (Hash.Ans G) α) : (hashing q).Calls isAside 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun z => .call_zero (x := Call.hash z) rfl _) (.none q 0)

theorem sends_apart {ν v f} (h : ∀ j, (f j).Calls isAside 0) (y) : (p.sends X ν v f y).Calls isAside 0 :=
  inTurn_calls (m := 0) fun j => .ite (h j) (.ite (.map (hashing_apart _)) trivial)

theorem rounds_apart {ν} : ∀ n v o a, (rounds X p wrap ν n v o a).Calls isAside 0
  | 0, _, _, _ => trivial
  | n + 1, v, o, a => by
    refine .bind (b := 0) (hashing_apart _) fun x => ?_
    cases x with
    | none => trivial
    | some v' => exact .bind (b := 0) (sends_apart (fun _ => .call_zero rfl _) _) fun _ => rounds_apart n _ _ _

variable (X I i t) in
/-- From each state in which the runs lack the reply, the program keeps this so, and its result meets `E`. -/
def Keeping (C : Finset G.Sets) (F : S.short.Fn) {α : Type} (q : S.Holder α) (E : α → Prop) : Prop :=
  ∀ s : G.Real × Option S.short.Named, AllLack i t s.1 →
    Common.Leaves (fun r => AllLack i t r.2.1 ∧ E r.1) (q.serve (opened X I C F) s)

/-- Let all programs of the profile have a private reply toward `i`. If parties read no reply from their strings, `i` gets no result. -/
theorem deaf_fails (hX : ∀ x y, X.parse x = some y → y.prog.target t = some i) (deaf : ∀ P j r e, I.split P j r e = []) (C)
    (F : S.short.Fn) (T k z) : ∀ r ∈ (keyed X I C F T (keyedRun X p wrap F k z)).support, r.2.2 i = none := by
  have keep {α : Type} {q : S.Holder α} (h : q.Calls (Act.mark isAside) 0) : Keeping X I i t C F q fun _ => True := by
    induction q with
    | ret a => exact fun s hs => ⟨hs, trivial⟩
    | draw l f ih => exact fun s hs b => ih b (h b) s hs
    | ask c f ih =>
      have hc : Act.mark isAside c = false := by have := h.1; cases e : Act.mark isAside c <;> simp_all
      exact fun s hs => Ends.bind (opened_lacks hX deaf C F c hc hs) fun r hr => ih r.1 (by simpa [hc] using h.2 r.1) r.2 hr
  have seq {α β : Type} {q : S.Holder α} {f : α → S.Holder β} {E} (h : q.Calls (Act.mark isAside) 0) (hf : ∀ a, Keeping X I i t C F (f a) E) :
      Keeping X I i t C F (q >>= f) E := fun s hs => by rw [serve_seq]; exact Ends.bind (keep h s hs) fun r hr => hf r.1 r.2 hr.1
  have lift {α : Type} {q : Prog G.Call (Call.Ans G) α} (h : q.Calls isAside 0) : (q.via (lifted S z)).Calls (Act.mark isAside) 0 :=
    Prog.Calls.via (k := 1) (m := 0) (fun c => by cases c <;> exact ⟨le_rfl, fun _ => trivial⟩) h
  have last : Keeping X I i t C F ((p.ask none fun w => call (Call.result w 1)).via (lifted S z)) fun o => o i = none := fun s hs => by
    have e (w) : ((if p.Honest w then call (Call.result w 1) else pure none : Prog G.Call (Call.Ans G) _).via (lifted S z)).serve
        (opened X I C F) s = pure (if p.Honest w then (s.1.runs w 1).result else none, s) := by split_ifs <;> rfl
    have all : ∀ (n : ℕ) (f : Fin n → S.Holder (Option G.Result)) (v), (∀ j, (f j).serve (opened X I C F) s = pure (v j, s)) →
        (each n f).serve (opened X I C F) s = pure (v, s) := by
      intro n
      induction n with
      | zero => intro _ v _; rw [Subsingleton.elim v Fin.elim0]; rfl
      | succ n ih =>
        intro f v h
        simp only [each_succ, serve_seq, h 0, pure_bind, ih _ _ fun j => h j.succ, serve_pure]
        exact congrArg (fun a : Fin (n + 1) → Option G.Result => pure (a, s)) (Fin.cons_self_tail v)
    rw [Plan.ask, inTurn, via_map, via_each, serve_map, all _ _ _ fun _ => e _]
    refine ⟨hs, ?_⟩
    have := hs 1
    simp only [Equiv.symm_apply_apply]
    split_ifs
    · cases k : s.1.runs i 1 <;> first | rfl | exact (k ▸ this : Lacks i t (.passed ..)).elim
    · rfl
  have whole : Keeping X I i t C F (keyedRun X p wrap F k z) fun r => r.2.2 i = none := by
    unfold keyedRun batch
    refine seq (α := Unit) (β := Outcome G) (q := call (R := Act.Ans) (.fix k)) (.call_zero rfl _) fun _ => ?_
    refine seq (q := (opening p).via _) (lift ?_) fun x => seq (q := seen ..) ?_ fun u => ?_
    · refine .bind (a := 0) (b := 0) (inTurn_calls (m := 0) fun l => ?_) fun _ => .bind (a := 0) (b := 0)
        (ask_calls (m := 0) _ fun j => .call_zero (x := Call.draw j) rfl _) fun _ => .bind (a := 0) (b := 0) (.call_zero rfl _) fun _ =>
        .map (ask_calls (m := 0) _ fun _ => .call_zero rfl _)
      cases p.lasting l.1 l.2
      exacts [trivial, .call_zero rfl _]
    · exact .map (.map (.each (a := 0) fun _ => .ite (.map (Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0)
        (fun w => .call_zero (x := Act.hash w) rfl _) (.none _ 0))) trivial))
    · simp only [finishing, via_bind]
      refine seq (lift (sends_apart (fun _ => .call_zero rfl _) _)) fun o => seq (lift (rounds_apart ..)) fun y => ?_
      rcases y with ⟨a, _ | y⟩
      · exact fun s hs => ⟨hs, rfl⟩
      · simp only [closing, via_map, via_bind, map_bind]
        refine seq (lift (ask_calls (m := 0) _ fun _ => .call_zero rfl _)) fun _ s hs => ?_
        rw [serve_map]
        exact Ends.map' (last s hs) fun _ => id
  intro r hr
  simp only [keyed, PMF.mem_support_bind_iff, Env.law, PMF.mem_support_map_iff] at hr
  obtain ⟨_, -, _, -, _, -, y, hy, rfl⟩ := hr
  exact lawWith_leaves (P := fun r : Outcome G => r.2.2 i = none)
    (Ends.via (Ends.map' (whole (.first (Classical.arbitrary _), none) fun _ => trivial) fun _ h => h.2) _) _ y hy

open SeedEngine.Witness SeedEngine.Witness.Late in
/-- **Control: the private replies must be read from the strings.** In the batch of `tag_passes`, let parties complete their strings as before but
read no private reply from them. Then holder 1 never gets a result. -/
theorem tag_fails (Z : SeedEngine.Witness.Sizes) (x : Fin Z.N → ZMod q) (Y : Hashing (Late.G Z)) (S : Streaming Y) (F : S.short.Fn) (T k z) :
    let p := tagPlan Z x
    ∀ r ∈ (keyed (Late.X Z) { coded (G := Late.G Z) asNumber ofNumber with split := fun _ _ _ _ => [] } {(Late.G Z).plus} F T
      (keyedRun (Late.X Z) p (fun j r m => asNumber (toParty p.prog j r m)) F k z)).support, r.2.2 1 = none :=
  deaf_fails (t := Late.Place.tag) (by rintro ⟨_, _, _⟩ _ ⟨⟩; rfl) (fun _ _ _ _ => rfl) _ F T k z

end SeedEngine.Specified.Witness
