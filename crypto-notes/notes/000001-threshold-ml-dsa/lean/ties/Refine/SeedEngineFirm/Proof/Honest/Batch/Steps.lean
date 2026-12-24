import Refine.SeedEngineFirm.Proof.Honest.Batch.Reply
/-! # Honest batches: the steps of the machine -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Parts
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem operand_bit local_bit)
open Refine.SeedEngineFirm.Proof.Safe (batch_of flows moves mem_moves has_public public_in link_ok now_eq no_second bang_set bang_sub)
open Rows (linear_congr add_left allDrawn_eq drawnAt halts_loop Fed coefficient_lt formed_eq formable_fed)
variable {aes : Cipher} {k : keys.Keys} {P : Plan} {c c' : ℕ} {y : Mem} {x z : Member}

/-- Sums wait in the round after which they stand. -/
def Queued (P : Plan) (wait : List (List ℕ)) : Prop :=
  ∀ r : ℕ, ∀ w ∈ wait[r]!, w < P.nodes.val.length ∧ Local (node P w).op ∧ (node P w).ready.val = r
/-- A part of the step to a message. -/
structure Along (y : Mem) (a b : Party) : Prop where
  same : b.plan = a.plan ∧ b.me = a.me ∧ b.rid = a.rid ∧ b.done = a.done
  moves : Entered a.plan → Queued a.plan a.waiting → Queued a.plan b.waiting ∧ Moves a.plan a.me y (a.done + 1) a.done (a.done + 1) a.done a.mem b.mem
theorem ite_bind {α β : Type} {p : Prop} [Decidable p] {a b : Halts α} {f : α → Halts β} {r} (e : (if p then a >>= f else b >>= f) = .ok r) :
    ∃ s, (a = .ok s ∨ b = .ok s) ∧ f s = .ok r := by
  split at e <;> obtain ⟨s, q, e⟩ := halts_bind.1 e
  exacts [⟨s, .inl q, e⟩, ⟨s, .inr q, e⟩]
section
variable {a b e : Party}
theorem Along.trans (h : Along y a b) (g : Along y b e) : Along y a e := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h⟩ := h
  obtain ⟨⟨g1, g2, g3, g4⟩, g⟩ := g
  rw [h1, h2, h4] at g
  exact ⟨⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4⟩, fun E q => (g E (h E q).1).imp_right (h E q).2.trans⟩
theorem Along.quiet (q : Quiet a.plan a.mem b.mem) (s : b.plan = a.plan ∧ b.me = a.me ∧ b.rid = a.rid ∧ b.done = a.done := by exact ⟨rfl, rfl, rfl, rfl⟩)
    (w : b.waiting = a.waiting := by rfl) : Along y a b := ⟨s, fun _ h => ⟨w ▸ h, q.moves⟩⟩
theorem along_form (F : Framed a.plan) : Along y a a.form := ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ Q => by
  have := List.foldlRecOn (motive := fun s : Mem × List ℕ => Moves a.plan a.me y (a.done + 1) a.done (a.done + 1) a.done a.mem s.1 ∧
      ∀ w ∈ s.2, w ∈ a.waiting[a.done]!) a.waiting[a.done]!
    (fun s w => if Formable a.plan s.1 w a.me then (formed a.plan s.1 w a.me, s.2) else (s.1, s.2 ++ [w]))
    (b := (a.mem, [])) ⟨.refl le_rfl, nofun⟩ fun s h w hw => by
      obtain ⟨q1, q2, q3⟩ := Q _ w hw
      split
      · exact ⟨h.1.trans (formed_moves F q1 q2 (by omega) ‹_›), h.2⟩
      · exact ⟨h.1, fun u m => (List.mem_append.1 m).elim (h.2 u) fun m => List.mem_singleton.1 m ▸ hw⟩
  refine ⟨fun r w hw => Q r w ?_, this.1⟩
  simp only [Party.form, bang_set] at hw
  split at hw
  · next e => exact e.1 ▸ this.2 w hw
  · exact hw⟩
theorem along_engine (F : FirmOk a.plan) {r} (e : a.prepare = .ok r) : Along y a r.2 := by
  have f := along_form (y := y) F.toFramed
  unfold Party.prepare at e
  split at e
  · cases halts_pure.1 e; exact .quiet .refl
  dsimp only at e
  split at e
  · cases halts_pure.1 e; exact f
  obtain ⟨s, e1, e⟩ := ite_bind e
  have l : Along y a s.2 := by
    rcases e1 with e1 | e1
    · obtain ⟨m, o, q, t⟩ := quiet_link (x := a.form) F e1
      exact f.trans (q ▸ ⟨⟨rfl, rfl, rfl, rfl⟩, fun E h => ⟨h, (t E).moves⟩⟩)
    · cases halts_pure.1 e1; exact f
  split at e
  · cases halts_pure.1 e; exact l
  split at e
  · cases halts_pure.1 e; exact l
  obtain ⟨u, e2, e⟩ := ite_bind e
  have l' : Along y s.2 u := by
    rcases e2 with e2 | e2
    · unfold Party.weighRows at e2
      split at e2
      · cases halts_pure.1 e2; exact .quiet .refl
      · obtain ⟨_, -, e2⟩ := draws_bind.1 (need_bind.1 e2).2
        cases halts_pure.1 e2; exact .quiet .refl
    · cases halts_pure.1 e2; exact .quiet .refl
  cases halts_pure.1 (need_bind.1 e).2
  exact (l.trans l').trans (.quiet ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
end
theorem along_prepare (F : FirmOk x.plan) {r} (e : x.prepare = .ok r) : Along y x.toParty r.2.toParty := by
  unfold Member.prepare at e
  obtain ⟨a, e1, e⟩ := halts_bind.1 e
  have l := along_engine (y := y) F e1
  dsimp only at e
  split at e
  · cases halts_pure.1 e; exact l
  obtain ⟨u, e2, e⟩ := halts_bind.1 e
  have : u.toParty = a.2 := halts_loop _ _ (fun u : Member => u.toParty = a.2) rfl (fun _ _ _ _ h e => halts_loop _ _ (fun u : Member => u.toParty = a.2) h
    (fun _ _ _ _ h e => by
      unfold Member.weigh at e
      dsimp only at e
      split at e
      · obtain ⟨_, -, e⟩ := draws_bind.1 (need_bind.1 e).2
        cases halts_pure.1 e; exact h
      · cases halts_pure.1 e; exact h) e) e2
  obtain ⟨m, e3, e⟩ := halts_bind.1 e
  obtain ⟨hd, rfl, -⟩ := Rows.hands_run e3
  cases halts_pure.1 e
  exact (this ▸ l).trans (.quiet ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
theorem along_vectors {w r} (e : x.vectors w = .ok r) : Along y x.toParty r.2.toParty := by
  unfold Member.vectors at e
  replace e := (need_bind.1 e).2
  dsimp only at e
  split at e <;> cases halts_pure.1 e <;> exact .quiet ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem along_tail (F : FirmOk x.plan) (b : x.plan.run = false) {n w r} (e : x.tail aes k n w = .ok r) :
    Along (allDrawn aes x.plan k [x.rid]) x.toParty r.2.toParty := by
  unfold Member.tail at e
  obtain ⟨⟨s, u⟩, e1, e⟩ := halts_bind.1 e
  have : Along (allDrawn aes x.plan k [x.rid]) x.toParty u.toParty := by
    cases q : commitIn x.plan n <;> rw [q] at e1
    · cases halts_pure.1 e1; exact .quiet .refl
    · obtain ⟨z, e2, e1⟩ := halts_bind.1 e1
      unfold Member.sums at e2
      cases halts_pure.1 (need_bind.1 e2).2
      cases halts_pure.1 e1
      simp only [b, Bool.false_eq_true, if_false]
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ q => ⟨q, drawn_moves F b _⟩⟩
  cases halts_pure.1 e
  split
  · obtain ⟨t', e'⟩ := Safe.reveal_keeps u
    dsimp only; rw [e']; exact this
  · exact this
theorem along_round (F : FirmOk x.plan) (b : x.plan.run = false) {r} (e : x.round aes k = .ok r) :
    Along (allDrawn aes x.plan k [x.rid]) x.toParty r.2.toParty ∧ ∀ o, r.1 = .ok o → r.2.stage = .Sent := by
  unfold Member.round at e
  dsimp only at e
  split at e
  · cases halts_pure.1 e; exact ⟨.quiet .refl, nofun⟩
  obtain ⟨s, e1, e⟩ := ite_bind e
  have l : Along (allDrawn aes x.plan k [x.rid]) x.toParty s.2.toParty :=
    e1.elim (fun e1 => halts_pure.1 e1 ▸ .quiet .refl) (along_prepare F)
  clear e1
  obtain ⟨_ | _, s⟩ := s
  · cases halts_pure.1 e; exact ⟨l, nofun⟩
  obtain ⟨⟨_ | _, u⟩, e2, e⟩ := halts_bind.1 e <;> replace l := l.trans (along_vectors e2)
  · cases halts_pure.1 e; exact ⟨l, nofun⟩
  obtain ⟨⟨_ | _, v⟩, e3, e⟩ := halts_bind.1 e <;> replace l := l.trans (l.same.1 ▸ l.same.2.2.1 ▸ along_tail (l.same.1 ▸ F) (l.same.1 ▸ b) e3)
  · cases halts_pure.1 e; exact ⟨l, nofun⟩
  cases halts_pure.1 e
  dsimp only
  split
  · unfold Member.close; split <;> exact ⟨l.trans (.quiet .refl), fun _ _ => rfl⟩
  · exact ⟨l.trans (.quiet .refl), fun _ _ => rfl⟩

/-! ## The invariant -/
/-- The passes over the sums, and the replies that may stand. -/
def passes (x : Member) : ℕ := if x.stage = .Sent then x.done + 1 else x.done
def heard (x : Member) : ℕ := if x.stage = .Stopped then rounds x.plan else x.done
def Inv (aes : Cipher) (k : keys.Keys) (x : Member) : Prop :=
  Queued x.plan x.waiting ∧ Sound x.plan x.me (allDrawn aes x.plan k [x.rid]) (passes x) (heard x) x.mem
/-- What a step keeps. -/
def Next (aes : Cipher) (k : keys.Keys) (x z : Member) : Prop := (z.plan = x.plan ∧ z.me = x.me ∧ z.rid = x.rid) ∧
  (Entered x.plan → Inv aes k x → Inv aes k z ∧ (∀ u, (x.mem.publics u).There ∨ (shown x.plan u).given → z.mem.publics u = x.mem.publics u) ∧
    (z.stage ≠ .Stopped → Stays x.plan x.plan.own_wires.val x.mem z.mem))
theorem Next.refl : Next aes k x x := ⟨⟨rfl, rfl, rfl⟩, fun _ I => ⟨I, fun _ _ => rfl, fun _ => .refl⟩⟩
theorem next_stop (F : FirmOk x.plan) (s : z.plan = x.plan ∧ z.me = x.me ∧ z.rid = x.rid) (h : Entered x.plan → Inv aes k x → Queued x.plan z.waiting ∧
    ∀ u, (x.mem.publics u).There ∨ (shown x.plan u).given → z.mem.publics u = x.mem.publics u) : Next aes k x z.stop :=
  ⟨s, fun E I => ⟨⟨s.1 ▸ (h E I).1, fun _ _ _ t => absurd rfl t, fun _ _ _ t => absurd rfl t,
    fun p hp _ _ _ => (Safe.round_in ((s.1 ▸ F : FirmOk z.plan).steps p hp)).2.trans_eq (if_pos rfl).symm⟩, (h E I).2, fun t => absurd rfl t⟩⟩
/-- A step on the memory, after which the party goes on or stops. -/
theorem next_moves (F : FirmOk x.plan) (n : x.stage ≠ .Stopped) (s : z.plan = x.plan ∧ z.me = x.me ∧ z.rid = x.rid) (le : passes x ≤ c)
    (h : Entered x.plan → Queued x.plan x.waiting → Queued x.plan z.waiting ∧
      Moves x.plan x.me (allDrawn aes x.plan k [x.rid]) c x.done c' z.done x.mem z.mem) :
    Next aes k x z.stop ∧ (z.stage ≠ .Stopped → c' ≤ passes z → Next aes k x z) := by
  have m (E) (I : Inv aes k x) := ((Moves.refl le).trans (h E I.1).2) (by simpa only [heard, if_neg n] using I.2)
  refine ⟨next_stop F s fun E I => ⟨(h E I.1).1, ((m E I).2 0).publics⟩, fun n' le' => ⟨s, fun E I => ⟨⟨s.1 ▸ (h E I.1).1, ?_⟩,
    ((m E I).2 0).publics, fun _ => (m E I).2 _⟩⟩⟩
  rw [heard, if_neg n', s.1, s.2.1, s.2.2]
  exact (Moves.refl le' (m E I).1).1
theorem next_ends {α : Type} {a : Member.Move α} (h : Next aes k x a.2.stop) (g : ∀ o, a.1 = .ok o → Next aes k x a.2) :
    Next aes k x (Member.ends a).2 := by
  obtain ⟨_ | o, z⟩ := a
  exacts [h, g o rfl]
theorem passes_le : x.done ≤ passes x ∧ passes x ≤ x.done + 1 := by unfold passes; split <;> omega
/-- A step that leaves memory, round and stage alone. -/
theorem next_same (F : FirmOk x.plan) (n : x.stage ≠ .Stopped) (e : z.toParty = x.toParty) : Next aes k x z.stop ∧ Next aes k x z := by
  have := next_moves (aes := aes) (k := k) (z := z) (c' := passes x) F n (by simp [e]) le_rfl fun _ q => by rw [e]; exact ⟨q, .refl le_rfl⟩
  exact ⟨this.1, this.2 (e ▸ n) (by simp [passes, e])⟩
theorem next_send (G : Safe.Good x) (b : x.plan.run = false) {a} (e : x.send aes k = .ok a) : Next aes k x a.2 := by
  have F := G.1.1
  unfold Member.send at e
  split at e
  · cases halts_pure.1 e; exact .refl
  split at e
  · rename_i c
    cases halts_pure.1 e
    exact (next_moves (z := { x with stage := .Verdict }) (c' := x.done) F (by simp [c.2]) ⟨rfl, rfl, rfl⟩ (by simp [passes, c.2])
      fun _ q => ⟨q, .refl le_rfl⟩).2 nofun (by simp [passes])
  split at e
  · have n := (now_eq ‹x.now = .Joining› nofun).1
    obtain ⟨t, q⟩ := Safe.reveal_keeps x
    generalize x.reveal = r at e q
    obtain ⟨_ | out, y⟩ := r <;> dsimp only at q <;> subst q <;> cases halts_pure.1 e
    exacts [(next_same F n rfl).1, (next_same F n rfl).2]
  split at e
  swap
  · cases halts_pure.1 e; exact .refl
  obtain ⟨r, q, rfl⟩ := halts_map.1 e
  obtain ⟨⟨s, l⟩, t⟩ := along_round F b q
  have := next_moves (aes := aes) (k := k) (c' := x.done + 1) F (now_eq ‹x.now = .Working› nofun).1 ⟨s.1, s.2.1, s.2.2.1⟩ passes_le.2
    (by rw [s.2.2.2]; exact l)
  exact next_ends this.1 fun o e => this.2 (by simp [t o e]) (by simp [passes, t o e, s.2.2.2])
theorem next_joining (G : Safe.Good x) (n : x.now = .Joining) {reply a} (e : x.joining aes k reply = .ok a) :
    Next aes k x a.2.stop ∧ Next aes k x a.2 := by
  have F := G.1.1
  obtain ⟨ns, ph⟩ := now_eq n nofun
  obtain ⟨st, b, -⟩ := (G.2 ns).1 ph
  unfold Member.joining at e
  split at e
  · obtain ⟨t, q⟩ := Safe.takeRoot_keeps x reply
    cases halts_pure.1 e
    exact next_same F ns (by rw [q])
  split at e
  swap
  · cases halts_pure.1 e; exact next_same F ns rfl
  cases halts_pure.1 (need_bind.1 e).2
  refine And.imp_right (fun h => h nofun (by simp [passes])) (next_moves (c := x.done) (c' := x.done) F ns (by exact ⟨rfl, rfl, rfl⟩)
    (by simp [passes, st]) fun E q => ⟨q, ?_⟩)
  refine ((drawn_moves F b .Source).trans (drawn_moves F b .Mask)).trans (Quiet.moves (.trans ?_ ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩))
  split
  exacts [quiet_start E, .refl]
theorem next_taken (G : Safe.Good x) (b : x.plan.run = false) (n : x.now = .Working) {reply a} (e : x.taken reply = .ok a) :
    Next aes k x a.2.stop ∧ (a.2.phase ≠ x.phase ∨ (∃ o, a.1 = .ok o) → Next aes k x a.2) := by
  have F := G.1.1
  obtain ⟨ns, ph⟩ := now_eq n nofun
  unfold Member.taken at e
  dsimp only at e
  split at e
  · cases halts_pure.1 e; exact (next_same F ns rfl).imp_right fun h _ => h
  have st := not_not.1 ‹¬ x.stage ≠ .Sent›
  have hd := (((G.2 ns).2.2 ph).2.2 st).1
  split at e
  · cases halts_pure.1 e; exact (next_same F ns rfl).imp_right fun h _ => h
  obtain ⟨E, l, q, sub, all⟩ := after_eq F hd reply
  rw [q] at e
  split at e
  · cases halts_pure.1 e
    exact ⟨next_stop F ⟨rfl, rfl, rfl⟩ fun _ I => ⟨I.1, fun u => shown_keeps F (by simpa only [heard, if_neg ns] using I.2)
      fun p hp => (F.mem_places (by omega) hd).1 (sub p hp)⟩, by simp⟩
  obtain ⟨rfl, there⟩ := all ‹_›
  obtain ⟨o, -, e⟩ := halts_bind.1 e
  generalize hy : Member.takeTail _ _ _ = z at e
  obtain ⟨t, p, f, ez, -⟩ := hy ▸ Safe.takeTail_keeps _ (x.done + 1) _
  suffices a.2.toParty = z.2.toParty by
    refine (next_moves (c := x.done + 1) (c' := x.done + 1) F ns (by simp [this, ez]) passes_le.2 fun _ q => ?_).imp_right
      fun h _ => h (by simp [this, ez]) (by simp [passes, this, ez])
    rw [this, ez]
    exact ⟨q, shown_moves F b hd there⟩
  split at e
  · cases halts_pure.1 e; rfl
  · obtain ⟨r, -, e⟩ := halts_bind.1 e
    cases halts_pure.1 e; rfl
theorem next_take (G : Safe.Good x) (b : x.plan.run = false) {reply a} (e : x.take aes k reply = .ok a) : Next aes k x a.2 := by
  unfold Member.take at e
  split at e
  swap
  · cases halts_pure.1 e; exact .refl
  rename_i c
  obtain ⟨r, q, rfl⟩ := halts_map.1 e
  have : Next aes k x r.2.stop ∧ (r.2.phase ≠ x.phase ∨ (∃ o, r.1 = .ok o) → Next aes k x r.2) := by
    split at q
    exacts [(next_joining G ‹_› q).imp_right fun h _ => h, next_taken G b (c.2.resolve_left ‹_›) q]
  split
  exacts [next_ends this.1 fun o e => this.2 (.inr ⟨o, e⟩), this.2 (.inl ‹_›)]
theorem next_finish {reply a} (e : x.finish reply = .ok a) : Next aes k x a.2 := by
  unfold Member.finish at e
  dsimp only at e
  split at e
  · cases halts_pure.1 e; exact .refl
  have st : x.stage = .Verdict := not_not.1 fun c => ‹¬ (_ ∨ _)› (.inr c)
  split at e
  · cases halts_pure.1 e; exact .refl
  replace e := (need_bind.1 e).2
  split at e <;> cases halts_pure.1 e
  swap
  · exact .refl
  refine ⟨⟨rfl, rfl, rfl⟩, fun _ I => ?_⟩
  have s : Stays x.plan x.plan.own_wires.val x.mem { x.mem with
      points := fun w => if x.plan.own_wires.val ≤ w then .none else x.mem.points w
      values := fun w => if x.plan.own_wires.val ≤ w then .none else x.mem.values w } :=
    ⟨fun _ _ => rfl, fun _ h _ _ => if_neg h.not_ge, fun _ h _ _ => if_neg h.not_ge⟩
  have low {v : ℕ → Vec} {w} (t : (if x.plan.own_wires.val ≤ w then Vec.none else v w).There) : ¬ x.plan.own_wires.val ≤ w :=
    fun c => t (if_pos c)
  exact ⟨⟨I.1, I.2.next s.keeps (by simp [passes, st]) (by simp [heard, st]) (fun _ _ _ t => .inl ⟨not_le.1 (low t), if_neg (low t)⟩)
    (fun _ _ _ t => .inl (if_neg (low t))) fun _ _ _ _ => .inl⟩, s.publics, fun _ => s⟩
theorem next_steps (G : Safe.Good x) (b : x.plan.run = false) (e : Steps aes k x z) : Next aes k x z := by
  rcases e with ⟨_, e⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩
  exacts [next_send G b e, next_take G b e, next_finish e]

/-! ## All states -/
theorem batched_reached (K : Either k) (h : Batched aes k x) : Member.Reached aes x := by
  induction h with
  | start c s q held P coins x out F M b e => exact .start k c s q held P coins x out K F M b e
  | step x z _ e ih =>
    rcases e with ⟨_, e⟩ | ⟨b, ⟨_, e⟩ | ⟨_, e⟩⟩
    exacts [.send x k _ ih K e, .take x k b _ ih K e, .finish x b _ ih e]
  | gift x z _ g ih => exact .gift x z ih g
  | «open» x _ ih => exact .openBatch x ih
theorem inv_gift (F : FirmOk x.plan) {a} (g : Gift x.toParty a) : ∃ m, x.on a = { x with mem := m } ∧ (Inv aes k x → Inv aes k { x with mem := m }) := by
  have late {r} (u : x.Until r) : ¬ r < passes x := by rcases u with ⟨s | s, u⟩ <;> simpa [passes, s] using u
  have shows {p v} (q : (shown x.plan p).given) (u : x.Until (shown x.plan p).ready.val) (I : Inv aes k x) :
      Inv aes k { x with mem.publics := update x.mem.publics p v } :=
    ⟨I.1, I.2.next (n := x.plan.nodes.val.length) ⟨fun u' _ t => update_of_ne (fun e : u' = p => by
        subst e; exact t.elim (by simp [q]) (late u)) .., fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ le_rfl le_rfl (fun _ h _ _ => .inl ⟨h, rfl⟩)
      (fun _ _ _ _ => .inl rfl) fun s hs u' hu (t : (update x.mem.publics p v u'.val).There) => .inl (by
        rwa [update_of_ne fun e => by simp [← e, (F.fresh s hs u' hu).1] at q] at t)⟩
  cases g with
  | give w ring c d v h =>
    exact ⟨_, rfl, fun I => ⟨I.1, I.2.next (n := x.plan.nodes.val.length) ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun u _ _ r _ =>
      update_of_ne (fun e : u = w => late h.2.2 (e ▸ r)) ..⟩ le_rfl le_rfl
      (fun u hu g _ => .inl ⟨hu, update_of_ne (fun e : u = w => g (e ▸ h.2.1)) ..⟩) (fun _ _ _ _ => .inl rfl) fun _ _ _ _ => .inl⟩⟩
  | «show» p c d v h => exact ⟨_, rfl, shows h.2.1 h.2.2⟩
  | picks p l h => exact ⟨_, rfl, shows h.2.1.1 h.2.2.2⟩
  | enter w ring c d v h =>
    have h := h.2.2
    exact ⟨_, rfl, fun I => ⟨I.1, I.2.next (n := x.plan.nodes.val.length) ⟨fun _ _ _ => rfl, fun u _ U q r _ =>
      update_of_ne (fun e : u = w => by subst e; rw [q] at h; exact late h r) .., fun _ _ _ _ _ => rfl⟩ le_rfl le_rfl (fun _ hu _ _ => .inl ⟨hu, rfl⟩)
      (fun u _ ⟨_, _, q⟩ _ => .inl (update_of_ne (fun e : u = w => by subst e; rw [q] at h; exact h) ..)) fun _ _ _ _ => .inl⟩⟩
  | hand => exact ⟨_, rfl, fun I => ⟨I.1, (Quiet.moves (by exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩) I.2).1⟩⟩
  | factors i l h => exact (Safe.no_factors F h).elim
theorem batched_inv (K : Either k) (h : Batched aes k x) :
    (x.plan.run = false ∧ x.me = k.me.val ∧ k.terms = x.plan.terms) ∧ (Entered x.plan → Inv aes k x) := by
  induction h with
  | start c s q held P coins x out F M b e =>
    unfold Member.start at e
    split at e <;> cases e
    rename_i c
    refine ⟨⟨c.2.2.2.2.2.2.1, rfl, c.2.2.2.2.2.2.2.1.symm⟩, fun _ => ⟨fun r w hw => ?_, fun _ _ _ t => absurd rfl t, fun _ _ _ t => absurd rfl t,
      fun _ _ _ _ t => absurd rfl t⟩⟩
    obtain ⟨lt, -⟩ := bang_sub hw
    simp only [Member.commit, Member.fresh, List.length_map, List.length_range] at lt hw
    rw [bang (by simpa using lt), List.getElem_map, List.getElem_range] at hw
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hw
    exact ⟨List.mem_range.1 h1, (of_decide_eq_true h2).symm⟩
  | step x z h e ih =>
    obtain ⟨s, N⟩ := next_steps (Safe.reached_good (batched_reached K h)) ih.1.1 e
    exact ⟨by rw [s.1, s.2.1]; exact ih.1, fun E => (N (s.1 ▸ E) (ih.2 (s.1 ▸ E))).1⟩
  | gift x z h g ih =>
    obtain ⟨m, e, I⟩ := inv_gift (aes := aes) (k := k) (Safe.reached_good (batched_reached K h)).1.1 g
    rw [e]
    exact ⟨ih.1, fun E => I (ih.2 E)⟩
  | «open» x _ ih =>
    unfold Member.openBatch
    split
    swap
    · exact ih
    exact ⟨ih.1, fun E => ⟨(ih.2 E).1, (ih.2 E).2.next (n := x.plan.nodes.val.length) ⟨fun _ _ _ => rfl, fun _ _ _ _ _ t => absurd rfl t,
      fun _ _ _ _ _ => rfl⟩ le_rfl le_rfl (fun _ h _ _ => .inl ⟨h, rfl⟩) (fun _ _ _ t => absurd rfl t) fun _ _ _ _ => .inl⟩⟩
theorem keeps : BatchKeeps := fun aes k x z K h E e => by
  have G := Safe.reached_good (batched_reached K h)
  obtain ⟨b, I⟩ := batched_inv K h
  obtain ⟨s, N⟩ := next_steps G b.1 e
  obtain ⟨-, p, S⟩ := N E (I E)
  exact ⟨s.1, s.2.2, fun u _ => p u, fun n w hw => ⟨fun g => (S n).points w hw g fun r =>
    (((batch_of G.1.1 b.1).search.plain.2.2 w hw).1 g).1 (.inl (.inl r)), (S n).values w hw⟩⟩

end Refine.SeedEngineFirm.Honest.Parts
