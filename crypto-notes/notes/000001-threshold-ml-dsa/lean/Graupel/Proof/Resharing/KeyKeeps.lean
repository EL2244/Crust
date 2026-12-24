import Graupel.Proof.Resharing.KeySends
open Common.Hop Graupel.Reshare.Out
/-! # Graupel across resharing: the machines that store keys, counted by the cap on requests -/
noncomputable section
namespace Graupel.Reshare.Keys
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Reshare.Out
open Common (onBelow)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT α β : Type}

def keepCall : StoreCall L CT → Bool | (_, .keep ..) => true | _ => false
def isKeep : Reshare.Ask E L CT → Bool | .key (.keep ..) => true | _ => false
/-- One if the machine holds no share and has a run under way. -/
def pending (c : Core E L) : ℕ := if c.held = none ∧ ∃ r, c.runs r ≠ .idle then 1 else 0
theorem pending_le (c : Core E L) : pending c ≤ 1 := by unfold pending; split_ifs <;> omega
theorem pending_held {c : Core E L} (h : c.held.isSome) : pending c = 0 := if_neg fun z => by simp [z.1] at h
/-- The program pays one for a stored key, and leaves what the machine may still need. -/
def Paid (p : Steps E L CT (β × Core E L)) (n : ℕ) : Prop := Law.Spends isKeep p n fun y m => pending y.2 ≤ m
theorem paid_bind {p : Steps E L CT α} {f : α → Steps E L CT (β × Core E L)} {n} (h : Law.Calls isKeep p 0) (h' : ∀ a, Paid (f a) n) :
    Paid (p >>= f) n := Law.spends_bind.2 (Law.spends_of_calls h (Nat.zero_le _) fun a m l => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ m from l)
  exact ((h' a).add k).imp fun _ _ ⟨_, u, e⟩ => by omega)
theorem paid_map {p : Steps E L CT α} {f : α → β × Core E L} {n} (h : Law.Calls isKeep p 0) (h' : ∀ a, pending (f a).2 ≤ n) :
    Paid (f <$> p) n := paid_bind h h'
theorem paid_advance (c : Core E L) (r) (x : Msg CT) : Paid (advance c r x) (pending c) := by
  have tags (o : Role L) (P rid name view) : Law.Calls (isKeep (E := E) (CT := CT)) (o.tags r P rid name view) 0 :=
    free_whenever fun _ => free_call rfl
  have heard (o : Role L) (P rid name view t) : Law.Calls (isKeep (E := E) (CT := CT)) (o.heard r P rid name view t) 0 :=
    Law.calls_map.2 (free_whenever fun _ => free_call rfl)
  have put (live : c.runs r ≠ .idle) (z) : pending (c.put r z) ≤ pending c := by
    unfold pending; split_ifs with a b; exacts [le_rfl, (b ⟨a.1, r, live⟩).elim, Nat.zero_le _, le_rfl]
  unfold advance
  dsimp only
  split
  case h_7 => exact le_rfl
  all_goals have put := put (by rw [‹c.runs r = _›]; nofun)
  case h_6 e =>
    refine spends_ite (fun ok => paid_bind (free_call rfl) fun _ => ?_) fun _ => put _
    rw [show pending c = 1 from if_pos ⟨Option.isNone_iff_eq_none.1 ok.2.2.2, r, by rw [e]; nofun⟩]
    refine ⟨le_rfl, fun _ => ?_⟩
    show Paid (digestOf _ >>= _) 0
    exact paid_bind (free_call rfl) fun _ => paid_map (tags ..) fun _ => (pending_held rfl).le
  case h_1 =>
    refine spends_ite (fun _ => paid_bind (free_call rfl) fun _ => paid_bind (calls_each (n := 0) fun j => ?_) fun _ =>
      paid_map (tags ..) fun _ => put _) fun _ => put _
    cases (‹Number → Option CT› j); exacts [calls_pure _, free_call rfl]
  all_goals
    repeat' first
      | exact put _ | exact paid_map (tags ..) fun _ => put _ | refine spends_ite (fun _ => ?_) fun _ => ?_
      | refine paid_bind (free_call rfl) fun _ => ?_ | refine paid_bind (heard ..) fun _ => ?_
      | refine paid_bind (free_whenever fun _ => free_call rfl) fun _ => ?_
theorem paid_step (c : Core E L) (r) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) : Paid (c.step r x) (starts x + pending c) := by
  unfold Core.step
  dsimp only
  split
  · exact Nat.le_add_left ..
  · cases c.held
    exacts [Nat.le_add_left .., paid_map (calls_via (k := 0) (Out.calls_none _) fun y => by cases y <;> exact calls_call _ le_rfl)
      fun _ => (pending_held rfl).trans_le (Nat.zero_le _)]
  next q e =>
    obtain ⟨_, _, _, rfl⟩ := Runs.Book.start_left e
    refine spends_ite (fun _ => ?_) fun _ => Nat.le_add_left ..
    cases c.role _
    · exact Nat.le_add_left ..
    refine paid_map ?_ fun _ => (pending_le _).trans (Nat.le_add_right ..)
    unfold greet
    exact calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_add (n := 0) (m := 0) (free_call rfl) fun _ =>
      calls_add (n := 0) (m := 0) (free_call rfl) fun _ => calls_add (n := 0) (m := 0) (free_whenever fun _ => free_call rfl) fun _ => calls_pure _
  · rw [Nat.add_comm]
    exact Law.spends_map.2 (((paid_advance c r _).add _).imp fun _ _ ⟨_, u, e⟩ => e ▸ u.trans (Nat.le_add_right ..))
theorem spends_serveBy {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x u, Law.Calls c' (h x u) (c x).toNat) {φ : α → ℕ} {k : ℕ} (p : Prog Q R α) :
    ∀ n N u, Law.Spends c p n (fun a m => φ a ≤ m) → n + k ≤ N → Law.Spends c' (p.serve h u) N fun r m => φ r.1 + k ≤ m := by
  induction p with
  | ret a => exact fun n N u hp l => (Nat.add_le_add_right hp k).trans l
  | draw q f ih => exact fun n N u hp l b hb => ih b n N u (hp b hb) l
  | ask x f ih => exact fun n N u hp l => Law.spends_bind.2 (Law.spends_of_calls (hh x u) (by have := hp.1; omega)
      fun r m hm => ih r.1 _ m r.2 (hp.2 r.1) (by have := hp.1; omega))
variable (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)
theorem host_keeps (y : Move (scheme F)) (g : Players F) (inv : requests g.log ≤ 2 ^ 32) :
    Law.Spends (onBelow keepCall) ((players F C (verdict F moment (Apart F))).host y g)
      (2 ^ 32 - requests g.log + ∑ s, pending (g.core s))
      fun r m => requests r.2.log ≤ 2 ^ 32 ∧ 2 ^ 32 - requests r.2.log + ∑ s, pending (r.2.core s) ≤ m := by
  rcases y with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · exact Law.spends_map.2 ⟨Nat.zero_le _, fun _ => ⟨inv, le_rfl⟩⟩
  · refine spends_ite (fun ok => ?_) fun _ => ⟨inv, le_rfl⟩
    have cap := (requests_step F g.log i run x _ _).symm.trans_le ok.2.1.2.2
    refine Law.spends_map.2 ((spends_serveBy (c := isKeep) (fun a u => ?_) (φ := fun y : _ × Core E L => pending y.2)
      (k := 2 ^ 32 - (starts x + requests g.log) + ∑ s ∈ univ.erase i, pending (g.core s)) _ _ _ _ (paid_step _ run x) ?_).imp fun y m hm => ?_)
    · rcases a with z | (a | a) | (_ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _) <;>
        first | exact calls_pure _ | exact Law.calls_map.2 (calls_call _ le_rfl)
    · rw [← sum_erase_add _ _ (mem_univ i)]; omega
    · have e := requests_step F g.log i run x y.1.1 (notes g.log.pub.1.pk y.1.1)
      dsimp only
      simp only [e]
      rw [← sum_erase_add _ _ (mem_univ i), update_self, sum_congr rfl fun s m => by rw [update_of_ne (mem_erase.1 m).1]]
      exact ⟨cap, by omega⟩
  · show Law.Spends _ (pure (none, g)) _ _; exact ⟨inv, le_rfl⟩
  · exact x.elim
theorem caller_keeps (A : Adversary F) (x) : Law.Calls keepCall (caller F C moment A x) (2 ^ 32) := by
  unfold caller Layer.run
  refine calls_aside _ (Law.calls_bind.2 (Law.spends_map.2 (Law.spends_of_calls (k := 0)
    (calls_via (k := 0) (Out.calls_none _) fun z => calls_call _ (Nat.zero_le _)) (Nat.zero_le _) fun y m hm => ?_)))
  refine Law.calls_bind.2 ((calls_budget (c := onBelow keepCall)
    (fun g : Players F => 2 ^ 32 - requests g.log + ∑ s, pending (g.core s)) (fun g => requests g.log ≤ 2 ^ 32)
    (host_keeps F C moment) _ _ _ (by rw [requests_start]; omega) ?_).imp fun r m _ => ?_)
  · have none : ∑ s, pending (cores F x.1 y.1 y.2 s) = 0 := sum_eq_zero fun s _ => if_neg fun ⟨_, _, z⟩ => z rfl
    rw [requests_start]; exact (congrArg _ none).trans_le hm
  · exact Law.calls_mono (calls_via (k := 0) (Out.calls_none _) fun z => calls_call _ (Nat.zero_le _)) (Nat.zero_le _)
end Graupel.Reshare.Keys
