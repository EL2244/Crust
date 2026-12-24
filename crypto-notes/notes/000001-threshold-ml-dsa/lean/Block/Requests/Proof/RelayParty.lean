import Block.Requests.Statement.Relay
import Block.Controls.Proof.Delivers
/-! # The steps of party 0 in a batch and in any attempt, under any run numbers -/
noncomputable section
namespace Block.Requests.Relay
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Controls
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open Witness (pub_zero)

variable [Drew] {g : Table} {k : Key} {K : Auth} {β : Batch} {msg : Bytes} {m M : Machine} {x : Keying} {r : ℕ} {a : Slot}
/-- The batch read at attempt `a`. -/
def focus (β : Batch) (a : Slot) : Batch := ⟨β.M, β.Δ, fun _ => β.tries a⟩
variable (g k K β m r) in
def loadedAt : Machine := { (m1 true true β m).set r none with loaded := update m.loaded 2 (some ⟨bat 0 0 k, r, 0, ⟨k, Controls.com 0⟩, loadOf K 0 β, dwOf g k β⟩) }
variable (k β m r) in
def batchAt (L : List In) : Machine := (m1 true true β m).set r (Run.batch 2 (bat 0 0 k) 0 ⟨k, Controls.com 0⟩ L)
section
variable (z : Prep × Pair) {σ : Type} {A : Acts σ} (B : σ)
theorem c₀ (H : Holder m 0 0 k x 0) : RunOn (edit true true) g 0 A ((m1 true true β m).batch 0 r 2 (bat 0 0 k) 0 ⟨k, Controls.com 0⟩ []) z B =
    .pure (((none, []), batchAt k β m r []), z, (A (.send (Place.at ⟨2, bat 0 0 k, none, []⟩)
      (Field.load.of (x.M + 0 + 0 - β.M) + Field.dw.of (dwOf g k β))) B).2) := by
  refine (run_ora ..).trans (run_send _ ?_ _)
  simp only [got_2, first_i, lifted_eq]
  rw [show (bat 0 0 k).weight Fp 0 = 2 from lagrange_two Fp, (H.m1 two_pos).sh]; rfl
theorem batch_step (L y) : (batchAt k β m r L).step 0 r (.inr y) = (batchAt k β m r L).batch 0 r 2 (bat 0 0 k) 0 ⟨k, Controls.com 0⟩ (y :: L) := by
  simp only [Machine.step, batchAt, set_runs]
theorem c₁ : RunOn (edit true true) g 0 A ((batchAt k β m r []).step 0 r (.inr (yL g k K 0 β))) z B =
    RunOn (edit true true) g 0 A (batchAt k β m r [yL g k K 0 β]).quiet z
      (A (.commit (Place.at ⟨2, bat 0 0 k, none, [yL g k K 0 β]⟩) (loadCheck true K 0 β)) B).2 := by
  rw [batch_step, batchAt, batchAt, ← set_set _ r (Run.batch 2 (bat 0 0 k) 0 ⟨k, Controls.com 0⟩ []) (Run.batch 2 (bat 0 0 k) 0 ⟨k, Controls.com 0⟩ [_])]
  refine run_commit _ ?_ _
  rw [show ((m1 true true β m).set r _).got = (m1 true true β m).got from rfl, got_2]
  exact Batch.check_total β row _
theorem c₂ (y) : (batchAt k β m r [y]).step 0 r (.inr .committed) = (batchAt k β m r [y]).given
    (act (.release (Place.at ⟨2, bat 0 0 k, none, [y]⟩))) (batchAt k β m r [.committed, y]).quiet := by
  rw [batch_step, batchAt, batchAt, ← set_set _ r (Run.batch 2 (bat 0 0 k) 0 ⟨k, Controls.com 0⟩ [y]) (Run.batch 2 (bat 0 0 k) 0 ⟨k, Controls.com 0⟩ [_, y])]; rfl
theorem c₃ {y} (p : (A (.passes (Place.at ⟨2, bat 0 0 k, none, [yL g k K 0 β]⟩)) B).1) :
    RunOn (edit true true) g 0 A ((batchAt k β m r [y, yL g k K 0 β]).step 0 r (.inr .go)) z B =
    .pure (((none, []), loadedAt g k K β m r), z, (A (.passes (Place.at ⟨2, bat 0 0 k, none, [yL g k K 0 β]⟩)) B).2) := by
  rw [batch_step]; exact (run_passes p).trans (by rw [batchAt, set_set]; rfl)
end

/-! ## Attempts, with their acts caught -/
variable (g k K β x) in
/-- The batch is loaded in run 1, and the party holds its points of the key. -/
structure Armed (M : Machine) : Prop where
  loaded : M.loaded 2 = some ⟨bat 0 0 k, run 1 none, 0, ⟨k, Controls.com 0⟩, loadOf K 0 β, dwOf g k β⟩
  got : M.got 2 false = edit true true (raw β)
  holder : Holder M 0 0 k x 0
theorem Armed.set (h : Armed g k K β x M) (r y) : Armed g k K β x (M.set r y) := ⟨h.loaded, h.got, ⟨h.holder.stored⟩⟩
variable (g) in
def catcher : (c : PCall) → List (Act rounds Val F) → PMF (PAns c × List (Act rounds Val F))
  | .inl (.inl z), l => .pure (g z, l)
  | .inl (.inr (.name ..)), l => .pure ((), l)
  | .inl (.inr (.fetch ..)), l => .pure (none, l)
  | .inl (.inr (.join _)), l => .pure ((), l)
  | .inl (.inr (.coin _)), l => .pure (none, l)
  | .inr y, l => .pure (Act.idle (τ := τ) y, l ++ [y])
theorem caught_eq {p : Machine.Result} {y M l} (h : lawWith (catcher g) p [] = .pure ((y, M), l)) : fixed g (caught p) = .pure (l, M) := by
  rw [caught, fixed_map, fixed_serve]
  refine (congrArg (PMF.map _) ((congrArg (lawWith · p []) ?_).trans h)).trans (PMF.pure_map ..)
  funext c l; rcases c with (_ | _ | _ | _ | _) | _ <;> rfl
theorem catch_ora {γ} (y) (f : y.Answer → Party γ) (l) : lawWith (catcher g) (ora y >>= f) l = lawWith (catcher g) (f (g y)) l :=
  law_then (law_ora (fun _ _ => rfl) ..) f
theorem catch_act {γ} (y) (f : y.Ans → Party γ) (l) : lawWith (catcher g) (act y >>= f) l = lawWith (catcher g) (f (Act.idle (τ := τ) y)) (l ++ [y]) :=
  law_then (H := catcher g) (p := act y) (PMF.bind_pure _) f
theorem catch_send {γ p v} (v') (h : v = v') (f : Unit → Party γ) (l) :
    lawWith (catcher g) (act (.send p v) >>= f) l = lawWith (catcher g) (f ()) (l ++ [.send p v']) := h ▸ catch_act ..
variable (g k K β msg a) in
abbrev spotAt (L : List In) : rounds.At := Place.at ⟨2, bat 0 0 k, some (a, msg), L ++ [yL g k K 0 β]⟩
theorem a₀ (h : Armed g k K β x M) (new : (2, a) ∉ M.spent) :
    fixed g (caught (M.step 0 r (.inl (.sign ⟨⟨k, Controls.com 0⟩, {0, 1}, msg, .attempt 2 a⟩)))) =
    .pure ([.follow (run 1 none), .send (spotAt g k K β msg a []) (Field.W.of (wOf g k β a))],
      ({ M with spent := insert (2, a) M.spent } : Machine).set r (Run.online 2 a msg none [])) := by
  refine caught_eq (y := (none, [.release []])) ?_
  rw [show M.step 0 r (.inl (.sign ⟨⟨k, Controls.com 0⟩, {0, 1}, msg, .attempt 2 a⟩)) = ({ M with spent := insert (2, a) M.spent } : Machine).online 0 r 2 a msg none [] from if_pos ⟨⟨_, h.loaded, rfl, rfl⟩, new⟩,
    Machine.online, show ({ M with spent := insert (2, a) M.spent } : Machine).loaded 2 = _ from h.loaded]
  refine (catch_ora ..).trans ((catch_act ..).trans (catch_send _ ?_ ..))
  rw [show ({ M with spent := insert (2, a) M.spent } : Machine).got = M.got from rfl, h.got, first_i]
  exact congrArg _ (add_sub_cancel ..)
theorem a₁ (h : Armed g k K β x M) (run : M.runs r = some (.online 2 a msg none [])) :
    fixed g (caught (M.step 0 r (.inr (.W (wOf g k β a))))) = .pure ((pickOf g k (focus β a) msg).elim ([], M.set r none) fun p =>
      ([.send (spotAt g k K β msg a [.W (wOf g k β a)]) (Field.v.of (vOf K 0 (focus β a) p.c))], M.set r (Run.online 2 a msg p [.W (wOf g k β a)]))) := by
  have : lawWith (catcher g) (M.step 0 r (.inr (.W (wOf g k β a)))) [] = .pure ((pickOf g k (focus β a) msg).elim (((none, []), M.set r none), [])
      fun p => (((none, []), M.set r (Run.online 2 a msg p [.W (wOf g k β a)])),
        [.send (spotAt g k K β msg a [.W (wOf g k β a)]) (Field.v.of (vOf K 0 (focus β a) p.c))])) := by
    simp only [Machine.step, run]
    rw [Machine.online, h.loaded]
    refine (catch_ora ..).trans ((law_then (law_digest (fun _ _ => rfl) ..) _).trans ?_)
    simp only [Attempt.openV, LawfulMonad.bind_assoc, pure_bind]
    refine (law_then (law_pick (fun _ _ => rfl) ..) _).trans ?_
    rw [show ∀ (f : Fetched) a c d, (f.attempt a c d).pub = pubDigits c (f.pub d) from fun _ _ _ _ => rfl, h.got,
      show (edit true true (raw β)).pub a = 0 from rfl, pub_zero, add_zero, show unpack (wOf g k β a) = _ from unpack_w (β := focus β a),
      show Hop.eval g (pick _ _ _ _) = pickOf g k (focus β a) msg by simp only [pickOf, pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_call]]
    cases pickOf g k (focus β a) msg
    · rfl
    · refine (catch_send _ ?_ ..).trans rfl
      rw [first_i]; exact congrArg _ (add_comm ..)
  cases hp : pickOf g k (focus β a) msg <;> rw [hp] at this <;> exact caught_eq this
theorem a₂ {p} (h : Armed g k K β x M) (run : M.runs r = some (.online 2 a msg (some p) [.W (wOf g k β a)])) :
    fixed g (caught (M.step 0 r (.inr (.v (vOf K 0 (focus β a) p.c))))) =
    .pure ([.send (spotAt g k K β msg a [.v (vOf K 0 (focus β a) p.c), .W (wOf g k β a)])
      (Field.masked.of (tryCheck K 0 (focus β a) p.c - (β.tries a).Δ.2.1))],
      M.set r (Run.online 2 a msg p [.v (vOf K 0 (focus β a) p.c), .W (wOf g k β a)])) := by
  refine caught_eq (y := (none, [])) ?_
  simp only [Machine.step, run]
  rw [Machine.online, h.loaded]
  refine (catch_ora ..).trans ((catch_send _ ?_ ..).trans rfl)
  rw [h.got]
  refine congrArg _ ((Batch.masked_total β row a _ _ (wOf g k β a - dwOf g k β a) _).trans ?_)
  rw [dwOf, sub_sub_cancel]; rfl
theorem a₃ {p v} (h : Armed g k K β x M) (run : M.runs r = some (.online 2 a msg (some p) [.v v, .W (wOf g k β a)])) :
    let σ := tryCheck K 0 (focus β a) p.c - (β.tries a).Δ.2.1
    fixed g (caught (M.step 0 r (.inr (.sum σ)))) = .pure ([.send (spotAt g k K β msg a [.sum σ, .v v, .W (wOf g k β a)])
      (Field.z.of (embed ((nonce (β.tries a)).1 + scale p.c (modq x.wide.1 + modq (dqOf 0 (conv x).1) + modq (dqOf 0 (conv x).1))) +
        coverOf true K 0 (focus β a) p.c))], M.set r none) := by
  intro σ
  refine caught_eq (y := (none, [])) ?_
  simp only [Machine.step, run]
  rw [Machine.online, h.loaded]
  refine (catch_ora ..).trans ((catch_send _ ?_ ..).trans rfl)
  have cv : (((edit true true (raw β)).batch.2.2 a).1).cover σ = coverOf true K 0 (focus β a) p.c :=
    (Batch.cover_total β row a σ).trans (by rw [add_sub_cancel]; rfl)
  simp only [h.got, Attempt.respond, Fetched.attempt, first_i, lifted_eq, cv]
  rw [show (bat 0 0 k).weight Fq 0 = 2 from lagrange_two Fq, h.holder.sq, show (edit true true (raw β)).pads.2 = 0 from rfl, add_zero]
theorem a_none {y} (run : M.runs r = none) : fixed g (caught (M.step 0 r (.inr y))) = .pure ([], M) := by
  refine caught_eq (y := (none, [])) ?_
  simp only [Machine.step, run]; rfl
/-- Each attempt of a list takes its step in its own run. -/
theorem turns_pure {V : Type} {step : Slot → Machine → Prog Oracle Oracle.Answer (List V × Machine)} {I : Machine → Prop}
    {pre post : Slot → Machine → Prop} {acts : Slot → List V} (l : List Slot) (nd : l.Nodup)
    (h : ∀ a ∈ l, ∀ m, I m → pre a m → ∃ m', fixed g (step a m) = .pure (acts a, m') ∧ I m' ∧ post a m' ∧
      ∀ b ≠ a, (pre b m → pre b m') ∧ (post b m → post b m')) (m) (i : I m) (p : ∀ a ∈ l, pre a m) :
    ∃ m', fixed g (turns step l m) = .pure (l.flatMap fun a => (acts a).map (a, ·), m') ∧ I m' ∧ (∀ a ∈ l, post a m') ∧
      ∀ b ∉ l, post b m → post b m' := by
  induction l generalizing m with
  | nil => exact ⟨m, rfl, i, nofun, fun _ _ => id⟩
  | cons a l ih =>
    obtain ⟨na, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨m₁, e₁, i₁, p₁, f₁⟩ := h a List.mem_cons_self m i (p a List.mem_cons_self)
    obtain ⟨m₂, e₂, i₂, p₂, f₂⟩ := ih nd (fun b hb => h b (List.mem_cons_of_mem _ hb)) m₁ i₁
      fun b hb => (f₁ b fun e => na (e ▸ hb)).1 (p b (List.mem_cons_of_mem _ hb))
    refine ⟨m₂, ?_, i₂, fun b hb => ?_, fun b hb q => ?_⟩
    · refine (fixed_bind' ..).trans ?_
      rw [e₁, PMF.pure_bind]; refine (fixed_bind' ..).trans ?_
      rw [e₂, PMF.pure_bind]; rfl
    · rcases List.mem_cons.1 hb with rfl | hb; exacts [f₂ _ na p₁, p₂ b hb]
    · exact f₂ b (fun x => hb (List.mem_cons_of_mem _ x)) ((f₁ b fun e => hb (e ▸ List.mem_cons_self)).2 q)
end Block.Requests.Relay
