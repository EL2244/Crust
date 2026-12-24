import ExactSeeds.Witness.Game
/-! # Controls for the online game

The reduction does ask its signer, and a released pair does not win the strong game. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Common Online Proof
open LowerBounds.Exact (fixedHash Plain)

/-! ## The count of requests is reached -/
section Path
variable {Q α β : Type} {R : Q → Type}
/-- Some values of the draws lead the program to the result `a` with no call. -/
inductive Path : Prog Q R α → α → Prop
  | ret (a : α) : Path (.ret a) a
  | draw {β : Type} {p : PMF β} {k : β → Prog Q R α} {a : α} (b : β) : Path (k b) a → Path (.draw p k) a
theorem Path.calls {o : Q → Bool} {p : Prog Q R α} {a : α} {f : α → Prog Q R β} {n : ℕ} (h : Path p a)
    (c : (p >>= f).Calls o n) : (f a).Calls o n := by
  induction h with
  | ret => exact c
  | draw b _ ih => exact ih (c b)
theorem Path.bind {p : Prog Q R α} {a : α} {f : α → Prog Q R β} {b : β} (h : Path p a) (h' : Path (f a) b) :
    Path (p >>= f) b := by
  induction h with
  | ret => exact h'
  | draw c _ ih => exact .draw c (ih h')
theorem round_path (hash : Bytes → Prog Q R Out) (L : ℕ) (t : Vec 6 Fq) (mu : Bytes) :
    Path (LowerBounds.Exact.round hash L t mu) (some true) := by
  refine .draw false (.draw 0 ?_)
  have : Path (.ret (some (decide ((0 : Fin (L + 1)) = 0))) : Prog Q R _) (some true) := by
    rw [decide_eq_true rfl]; exact .ret _
  exact this
theorem firstSome_path {p : Prog Q R (Option α)} {a : α} (h : Path p (some a)) (n : ℕ) :
    Path (firstSome p (n + 1)) (some a) := h.bind (.ret _)
end Path

/-- A string that no verifier accepts as a signature, since its commitment hash is empty. -/
def junk : Sig := ⟨[], 0, fun _ => false⟩
/-- A forger that gives one message to one attempt. -/
def asker (W : World) : Forger W := echo W [] fun _ _ => pure junk
theorem asker_starts (W : World) : Starts W (asker W) 1 := fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
/-- Control: for a forger with one attempt, the reduction does ask its signer on some path, so the count of one request
for each attempt cannot be lowered. -/
theorem asks_once (H : Bytes → Out) (e : Rho → Mat) (S : Setting) (L : ℕ) (pk : Key) :
    Starts _ (asker (.plain H e)) 1 ∧ ¬ (toStock _ S L (asker (.plain H e)) pk).Calls Sum.isRight 0 := by
  refine ⟨asker_starts _, fun h => ?_⟩
  have h := h.of_map
  simp only [asker, echo, step, serve_seq, serve_call, host, simulated, pure_bind, List.nil_append,
    List.getElem?_cons_zero, bind_assoc] at h
  have h := Path.calls (.ret _) h
  have h := Path.calls (firstSome_path (round_path ..) 299) h
  rw [if_pos rfl] at h
  exact absurd h.1 (by simp)

/-! ## A released pair is given -/
/-- A forger that drives one attempt with no lie and outputs what it releases. -/
def replay (W : World) (msg : Bytes) : Forger W := fun _ =>
  step (.attempt none) >>= fun _ => step (.top 0 msg) >>= fun _ => step (.low 0 none) >>= fun _ =>
    step (.nonce 0 none) >>= fun _ => step (.window 0 0) >>= fun _ => step (.release 0) >>= fun o =>
      pure (msg, (Option.join o).getD junk)
theorem junk_refused (W : World) (pk : PK) (msg : Bytes) : Leaves (fun P : Prop => ¬ P) (accepts W.hash 55 pk msg junk) := by
  refine factor_leaves_bind (P := fun P : Prop => ¬ P) (leaves_seq _ fun _ => leaves_seq _ fun o h => ?_) fun _ h h' => h h'.1
  have := congrArg List.length h.2
  rw [take, List.length_take, List.length_ofFn] at this
  exact absurd this (by decide)
/-- In every world, the strong game is lost by a forger that outputs the signature that its attempt released. -/
theorem replay_loses (W : World) (S : Setting) (msg : Bytes) : W.Pr (game W S true (replay W msg)) = 0 := by
  have lost : Leaves (fun P : Prop => ¬ P) (game W S true (replay W msg)) := by
    refine leaves_seq _ fun a => leaves_seq _ fun s => factor_leaves_bind
      (P := fun r => r.1.1 = msg ∧ (r.1.2 = junk ∨ (msg, some r.1.2) ∈ r.2.log)) ?_ ?_
    · let I (st : State Online.Truth) : Prop := ∀ r, st.attempts[0]? = some r → r.msg = msg
      have put {st : State Online.Truth} {h g more} : I (st.put 0 ⟨h, g, msg⟩ more) := fun r e => by
        simp only [State.put, List.getElem?_set_self', Option.map_eq_map, Option.map_eq_some_iff] at e
        obtain ⟨_, _, rfl⟩ := e; rfl
      simp only [replay, step, serve_seq, serve_call, serve_pure]
      refine factor_leaves_bind (P := fun r => ∃ h, r.2 = ⟨[⟨h, .ready, []⟩], []⟩) (leaves_seq _ fun h => ⟨h, rfl⟩) ?_
      rintro ⟨_, _⟩ ⟨h, rfl⟩
      refine factor_leaves_bind (P := fun r : _ × State Online.Truth => I r.2) (leaves_seq _ fun _ => leaves_pure put) fun r1 i1 => ?_
      refine factor_leaves_bind (P := fun r : _ × State Online.Truth => I r.2) ?_ fun r2 i2 =>
        factor_leaves_bind (P := fun r : _ × State Online.Truth => I r.2) ?_ fun r3 i3 =>
        factor_leaves_bind (P := fun r : _ × State Online.Truth => I r.2) ?_ fun r4 i4 => ?_
      · simp only [host]; split
        · rename_i e; obtain rfl := i1 _ e; exact leaves_seq _ fun _ => leaves_pure put
        · exact i1
      · simp only [host]; split
        · rename_i e; obtain rfl := i2 _ e; exact leaves_seq _ fun _ => leaves_pure put
        · exact i2
      · have hn : ∀ k, 0 ≤ (0 : Vec 6 ℤ) k ∧ (0 : Vec 6 ℤ) k ≤ S.f * 1023 := fun k => ⟨le_rfl, by positivity⟩
        simp only [host, if_pos hn]; split
        · rename_i e; obtain rfl := i3 _ e; exact leaves_seq _ fun _ => leaves_pure put
        · exact i3
      · simp only [host]; split
        · rename_i d _ e
          obtain rfl := i4 _ e
          refine ⟨rfl, ?_⟩
          cases (real W.hash S a s).release d
          exacts [.inl rfl, .inr List.mem_cons_self]
        · exact ⟨rfl, .inl rfl⟩
    · rintro ⟨⟨m, σ⟩, st⟩ ⟨rfl, rfl | h⟩
      · exact factor_leaves_bind (junk_refused W _ _) fun v hv hw => hv hw.1
      · exact leaves_seq _ fun v hv => hv.2 h
  rw [World.Pr, Env.pr_eq_mean, mean_congr _ fun s _ =>
    (mean_ind_eq_zero _ _).2 (lawWith_leaves (h := W.env.answer) lost s), mean_const, ENNReal.toReal_zero]
end ExactSeeds.Witness
