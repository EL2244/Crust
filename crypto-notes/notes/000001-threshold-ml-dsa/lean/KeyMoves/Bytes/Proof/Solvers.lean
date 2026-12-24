import KeyMoves.Bytes.Proof.PaidLogic

/-! # The queries of the solvers -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {α : Type}

section
attribute [local irreducible] Paid
set_option maxHeartbeats 1000000 in
theorem paid_step (P C k x ev st) : Paid (F := F) (step P C k x ev st) := by
  cases x
  all_goals
    simp only [step, same, enter, keepFirst, badPoint, publish, invite, hear, openCoins, takeTask, disclose, complain, send, roots, accept, Bytes.admit, deal,
      Bytes.bind, openCoin, combine, commit, openShare, echoShare, passOffset, confirm, store, askLine, answer, file, testCell, mend, bare, vouch, holdBare,
      drawSalt, sendTerm, sendVerdict, testVerdict, holdPadded]
    repeat' first
      | with_reducible first
        | apply Paid.seq | apply Paid.ite | apply Paid.orElse | intro _ | apply Paid.failure | apply paid_run | apply paid_rowsRun | apply paid_setupRun
        | apply paid_keepRow | apply paid_hold | apply paid_pure | apply paid_guard | apply paid_need | apply paid_val | apply paid_str | apply paid_hash
        | apply paid_prf | apply paid_nonce | apply paid_decaps | apply paid_encaps | apply paid_signed | apply paid_value | apply paid_mac | apply paid_cover
        | apply paid_tagged | apply paid_fresh | apply paid_saltOf | apply paid_tags | apply paid_hears | apply paid_pairKey | apply paid_stream
        | apply paid_nodeKey | apply paid_entry | apply paid_suOf | apply paid_kid | apply paid_seat | apply paid_member | apply paid_admitted
        | apply paid_seedAt | apply paid_dealt | apply paid_pads | apply paid_seedHash | apply paid_sealOf | apply paid_passing | apply paid_drawn
        | apply paid_padding | apply paid_barePoint | apply paid_sign | apply paid_halves | apply paid_sentLeaf | apply paid_coins | apply paid_map
        | apply paid_mapM | apply paid_all
      | split
end
theorem funded_world (P C) (m : @Move T) (z : State (On T) × (ℕ → T.V)) : Funded (world (F := F) (step P C) m z) := by
  cases m
  case act x ev =>
    simp only [world]; split
    exacts [Funded.map _ (paid_step ..), .pure _]
  case str o => cases o <;> first | exact .pure _ | exact (Funded.call rfl).map _
  case check => exact Funded.map _ (paid_signed ..)
  all_goals exact (Funded.call rfl).map _

theorem calls_aside {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) {o : Z → Bool} {p : Prog (Z ⊕ Z') (Two V V') α} {n : ℕ}
    (h : p.Calls (Sum.elim o fun _ => false) n) : (aside ν p).Calls o n := by
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x s => ?_) h _).mono (one_mul n).le)
  rcases x with z | z
  · exact ((Prog.Calls.call z).map).mono (one_mul _).ge
  · simp only [keeps]; split
    exacts [trivial, fun _ => trivial]
/-- The calls below `serve`, if the KEM and the signers make one marked call at most, and only for calls that `c` marks. -/
theorem calls_serve {Q : Type} {R : Q → Type} {o : Q → Bool} {c : Call F → Bool} {P strict opens kem sign} (hk : ∀ a, (kem a : Prog Q R _).Calls o (c (.kem a)).toNat)
    (hs : ∀ l p d, (sign l p d : Prog Q R _).Calls o (c (.sign p d)).toNat) {p : Prog (Call F) Call.Ans α} {n : ℕ} (h : p.Calls c n) (s) :
    (aside (Table.law F) (p.serve (serve P strict opens kem sign) s)).Calls o n := by
  have out {β} {x : Prog Q R β} {m} (e : x.Calls o m) :
      (x.via fun z => call (R := Two R (Table.Val F)) (.inl z)).Calls (Sum.elim o fun _ => false) (1 * m) :=
    Prog.Calls.via (fun z => (Prog.Calls.call _).mono (one_mul _).ge) e
  refine calls_aside _ ((Prog.Calls.serve (k := 1) (fun x s => ?_) h _).mono (one_mul n).le)
  cases x
  case kem => exact (out (hk _)).map
  case sign => exact (out (hs ..)).map
  case opens | check => trivial
  all_goals exact (Prog.Calls.call_zero rfl _).map
theorem client_calls {code : Public → Prog (Call F) Call.Ans Prop} {n : ℕ} (h : ∀ P, (code P).Calls Call.isOracle n) (strict opens ek) :
    (client code strict opens ek).Calls (fun _ => true) n := by
  have e {β γ : Type} {Q R} (f : β → γ) (p : Prog (Q ⊕ @Table T) (Two R (Table.Val F)) β) :
      aside (Table.law F) (f <$> p) = f <$> aside (Table.law F) p := by simp only [aside, serve_map, Functor.map_map]
  unfold client
  refine Prog.Calls.sample_bind fun links => ?_
  dsimp only; rw [e]
  refine (calls_serve (fun a => Prog.Calls.call_one _) (fun _ p d => ?_) (h _) _).map
  split
  exacts [fun _ => trivial, trivial]
theorem queries {code : Public → Prog (Call F) Call.Ans Prop} {n : ℕ} (h : ∀ P, (code P).Calls Call.isOracle n) (g : ∀ P, Covered (code P)) : Queries code n := by
  refine ⟨fun x w keys links u => (Prog.Calls.via (k := 1) (fun a => ?_) (client_calls h _ _ _)).mono (one_mul n).le, fun p vk => ?_⟩
  · rcases a with _ | ⟨k, c⟩ <;> simp only [GyreHelped.Links.Kem.spared]
    · trivial
    · have elim {Q R β X} {o : Q → Bool} {y : Option X} {a : Prog Q R β} {f : X → β} (e : a.Calls o 1) : (y.elim a fun x => pure (f x)).Calls o 1 := by
        cases y; exacts [e, trivial]
      refine elim ?_
      split
      exacts [(Prog.Calls.call_one _).map, trivial]
  · unfold forger
    refine .sample_bind fun keys => .sample_bind fun coins => .sample_bind fun links => .bind (b := 0) (calls_serve (fun a => ?_) (fun _ q d => ?_) (g _ _ (h _)) _)
      fun _ => trivial
    · cases a <;> trivial
    refine .ite trivial (.ite (Prog.Calls.call_one _).map ?_)
    split
    exacts [fun _ => trivial, trivial]
theorem solverCalls : SolverCalls := fun _ _ _ _ _ =>
  ⟨fun _ h => queries (fun P => (h P).1) fun _ => ((Funded.serve (funded_world _ _) ..).map _).covered,
    fun _ h => queries (fun P => (h P).1) fun _ => ((Funded.serve (funded_world _ _) ..).map _).covered⟩

end KeyMoves.Bytes
