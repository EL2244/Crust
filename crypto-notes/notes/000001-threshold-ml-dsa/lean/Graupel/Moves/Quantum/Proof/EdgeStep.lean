import Graupel.Moves.Proof.CountPlay
import Graupel.Moves.Proof.OuterShape
import Graupel.Moves.Quantum.Proof.UpperPlan
/-! # Across resharing, with calls in superposition: the form of a machine's calls, and its pair keys and kept shares -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Edge
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Proof Graupel.Reshare.Moves.Count
open Graupel.Proof.Whole (costs_call costs_map costs_add costs_ite costs_elim costs_each costs_via costs_drawn)
open Graupel.Proof.Text (leaves_then)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT EK Q Q' σ α β γ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## A test on all calls -/
/-- Each call on each path meets ok. -/
def All (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, All ok (k b) | .ask x k => ok x ∧ ∀ r, All ok (k r)
section
variable {ok : Q → Prop} {ok' : Q' → Prop} {p p' : Prog Q R α}
theorem All.next {f : α → Prog Q R β} {P} (h : All ok p) (l : Leaves P p) (k : ∀ a, P a → All ok (f a)) : All ok (p >>= f) := by
  induction p with
  | ret a => exact k a l
  | draw _ _ ih => exact fun b => ih b (h b) (l b)
  | ask _ _ ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
theorem All.bind {f : α → Prog Q R β} (h : All ok p) (k : ∀ a, All ok (f a)) : All ok (p >>= f) := h.next (leaves_true p) fun a _ => k a
theorem All.map (f : α → β) (h : All ok p) : All ok (f <$> p) := h.bind fun _ => trivial
theorem all_pure {a : α} : All ok (pure a : Prog Q R α) := trivial
theorem all_call {x : Q} (h : ok x) : All ok (call x : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem all_ite {c : Prop} [Decidable c] (h : c → All ok p) (h' : All ok p') : All ok (if c then p else p') := by
  split_ifs with u; exacts [h u, h']
theorem all_elim {o : Option β} {f : β → Prog Q R α} (h : All ok p) (h' : ∀ b, All ok (f b)) : All ok (o.elim p f) := by
  cases o; exacts [h, h' _]
theorem all_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, All ok (f i)) : All ok (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem all_mapM {f : β → Prog Q R α} (h : ∀ b, All ok (f b)) : ∀ l : List β, All ok (l.mapM f)
  | [] => trivial
  | b :: l => List.mapM_cons (f := f) ▸ (h b).bind fun _ => (all_mapM h l).bind fun _ => trivial
theorem all_true (p : Prog Q R α) : All (fun _ => True) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨trivial, ih⟩
theorem All.serve {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (a : ∀ x s, ok x → I s → All ok' (H x s))
    (l : ∀ x s, I s → Leaves (I ·.2) (H x s)) (h : All ok p) : ∀ s, I s → All ok' (p.serve H s) := by
  induction p with
  | ret => exact fun _ _ => trivial
  | draw _ _ ih => exact fun s i b => ih b (h b) s i
  | ask x _ ih => exact fun s i => (a x s h.1 i).next (l x s i) fun r => ih r.1 (h.2 r.1) r.2
theorem All.via {r : (x : Q) → Prog Q' R' (R x)} (a : ∀ x, ok x → All ok' (r x)) (h : All ok p) : All ok' (p.via r) := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih => exact (a x h.1).bind fun y => ih y (h.2 y)
theorem All.fed (h : All ok p) (u) : All ok (fed u p) := by
  induction p with
  | ret => trivial
  | draw q k ih => unfold Moves.fed; split; exacts [ih _ (h _), fun b => ih b (h b)]
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem All.costs {w w' : Q → ℕ} {n} (h : All ok p) (c : Whole.Costs w p n) (le : ∀ x, ok x → w' x ≤ w x) : Whole.Costs w' p n := by
  induction p generalizing n with
  | ret => trivial
  | draw _ _ ih => exact fun b m => ih b (h b) (c b m)
  | ask x _ ih => exact ⟨(le x h.1).trans c.1, fun r => (ih r (h.2 r) (c.2 r)).mono (Nat.sub_le_sub_left (le x h.1) _)⟩
end

/-! ## The code of signing -/
/-- The call has the form that Shaped asks of the machine s. -/
def Formed (s : Seat L) : Ask E L CT → Prop | .key x => Shaped s x | _ => True
def Signed (CT : Type) (s : Seat L) : Graupel.Call E → Prop | .prf j x => Shaped (CT := CT) s (.sign j x) | _ => True
section
variable {s : Seat L} {p : Secrets} (h : p.id = s.2) (S : Finset Party)
theorem all_forEach {n : ℕ} {l : Fin n → Option β} {f : Fin n → β → Code E α} (h : ∀ k, ∀ v ∈ l k, All (Signed CT s) (f k v)) :
    All (Signed CT s) (forEach l f) := all_each fun k => by cases e : l k; exacts [trivial, (h k _ e).map _]
theorem all_openAll {commit : Party → Opener → Code E (Digest × β)} (h : ∀ j o, All (Signed CT s) (commit j o)) (l r) :
    All (Signed CT s) (openAll S commit l r) := .map _ (all_each fun _ => all_ite (fun _ => (h ..).map _) trivial)
theorem all_pick (A μ w) : All (Signed (E := E) CT s) (pickChallenge A μ w) :=
  .bind (all_each fun _ => all_call trivial) fun _ => .bind (all_each fun _ => .map _ (all_call trivial)) fun _ => trivial
include h
theorem all_coins (string u x) : All (Signed (E := E) CT s) (coins p string u x) := all_call ⟨h, h⟩
theorem all_pad (m x) : All (Signed (E := E) CT s) (pad p S m x) :=
  .map _ (all_each fun _ => all_ite (fun u => all_call ⟨h ▸ rfl, h ▸ ne_of_mem_erase u⟩) trivial)
theorem all_gated (view r) : All (Signed (E := E) CT s) (gated p S view r) := by
  have value (t : Party → Party) : All (Signed (E := E) CT s) (forEach (fun j => if j ∈ S.erase p.id then some () else none) fun j _ =>
      call (Call.prf j (.gate (min p.id j) (max p.id j) view (t j)))) :=
    all_forEach fun j _ u => all_call ⟨h ▸ rfl, h ▸ ne_of_mem_erase (by_contra fun z => by rw [if_neg z] at u; cases u)⟩
  exact .bind (value _) fun _ => .bind (value _) fun _ => .map _ (all_forEach fun _ _ _ => .map _ (all_call trivial))
theorem all_shares : (∀ string rid a b, All (Signed (E := E) CT s) (commitW p S string rid a b)) ∧
    (∀ view a k, All (Signed (E := E) CT s) (shareValue p S view a k)) ∧ ∀ rid view a k, All (Signed (E := E) CT s) (shareResponse p S rid view a k) := by
  unfold commitW shareValue shareResponse
  refine ⟨fun _ _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_⟩ <;> dsimp only <;> repeat' first
    | exact all_pure | exact all_call trivial | exact all_coins h .. | exact all_pad h .. | exact (all_pad h ..).map _
    | exact all_each fun _ => all_call trivial | refine All.bind ?_ fun _ => ?_
end
theorem all_sign {s : Seat L} (t : State E) (h : t.secrets.id = s.2) (r x) :
    All (Signed CT s) (Graupel.step t r x) ∧ Leaves (·.2.secrets = t.secrets) (Graupel.step t r x) := by
  unfold Graupel.step; dsimp only
  constructor
  · repeat' first
      | with_reducible exact all_pure
      | with_reducible refine all_ite (fun _ => ?_) ?_
      | (with_reducible first | refine All.bind ?_ fun _ => ?_ | refine All.map _ ?_
         · first
           | exact all_call trivial | exact fun _ => trivial | exact all_coins h .. | exact all_gated h ..
           | exact (all_call trivial).bind fun _ => (all_call trivial).bind fun _ => trivial
           | exact all_openAll _ (fun _ _ => all_call trivial) .. | exact all_mapM (by exact fun _ => all_call trivial) _
           | exact all_each fun _ => (all_call trivial).bind fun _ => all_call trivial
           | exact all_forEach fun _ _ _ => (all_shares h _).1 .. | exact all_forEach fun _ _ _ => (all_shares h _).2.1 ..
           | exact all_forEach fun _ _ _ => (all_shares h _).2.2 ..
           | exact all_forEach fun _ _ _ => (all_openAll _ (fun _ _ => all_call trivial) ..).bind fun y =>
               Option.rec trivial (fun _ => (all_pick ..).map _) y)
      | split
  · repeat' first
      | exact (rfl : t.secrets = t.secrets) | exact leaves_map _ fun _ => rfl | split | refine leaves_bind (leaves_true _) fun _ _ => ?_

/-! ## One step of a machine -/
/-- The role of a run that is under way. -/
def role : Stage L → Option (Role L)
  | .idle => none | .greeted o .. | .joined o _ | .added o .. | .weighed o .. | .listed o .. => some o
/-- The core belongs to the machine s. -/
structure Sits (s : Seat L) (c : Core E L) : Prop where
  (seat : c.seat = s) (held : ∀ t ∈ c.held, t.secrets.id = s.2) (runs : ∀ r, ∀ o ∈ role (c.runs r), o.me.party = s.2)
variable {s : Seat L} {c : Core E L}
theorem Sits.put (h : Sits s c) (r) {x : Stage L} (u : ∀ o ∈ role x, o.me.party = s.2) : Sits s (c.put r x) :=
  ⟨h.seat, h.held, fun r' => by
    by_cases e : r' = r; exacts [by subst e; simpa only [Core.put, update_self] using u, by simpa only [Core.put, update_of_ne e] using h.runs r']⟩
theorem shaped_tag {o : Role L} (h : o.me.party = s.2) (r rid name view) {k} (u : (o.q.Old k ∨ o.q.New k) ∧ k ≠ o.me) (sender t) :
    Shaped (CT := CT) s (.tag (o.ref r k) (o.tagIn rid name view k sender)) ∧ Shaped (CT := CT) s (.test (o.ref r k) (o.tagIn rid name view k sender) t) := by
  have ends : ({(min o.me k).party, (max o.me k).party} : Finset Party) = {s.2, k.party} := by
    rcases le_total o.me k with l | l
    exacts [by rw [min_eq_left l, max_eq_right l, h], by rw [min_eq_right l, max_eq_left l, h, pair_comm]]
  unfold Role.ref; split_ifs with z; · exact ⟨ends, ends⟩
  have : k.party ≠ s.2 := fun e => by
    have a : k.val % 128 = o.me.val % 128 := congrArg Fin.val (e.trans h.symm)
    have b := Fin.val_ne_of_ne u.2
    simp only [Request.Keyed, not_and_or, not_or, not_not] at z
    obtain ⟨n, m⟩ := z.resolve_left u.2
    have old := u.1.resolve_right n
    have := m.resolve_left (not_not.2 old); have := old.1; omega
  exact ⟨⟨ends, this⟩, ends, this⟩
theorem all_whenever {n : ℕ} {p : Fin n → Prop} {f : Fin n → Reshare.Steps E L CT α} (h : ∀ i, p i → All (Formed s) (f i)) :
    All (Formed s) (whenever p f) := all_each fun i => all_ite (fun u => (h i u).map _) trivial
theorem all_tags {o : Role L} (h : o.me.party = s.2) {r P rid name view} (u : ∀ k, P k → o.q.Old k ∨ o.q.New k) :
    All (Formed (E := E) (CT := CT) s) (o.tags r P rid name view) ∧ ∀ t, All (Formed (E := E) (CT := CT) s) (o.heard r P rid name view t) :=
  ⟨all_whenever fun k v => all_call (shaped_tag h r rid name view ⟨u k v.1, v.2⟩ _ 0).1,
    fun _ => .map _ (all_whenever fun k v => all_call (shaped_tag h r rid name view ⟨u k v.1, v.2⟩ ..).2)⟩
theorem all_advance (h : Sits s c) (r) (x : Msg CT) : All (Formed s) (advance c r x) ∧ Leaves (Sits s ·.2) (advance c r x) := by
  have stop := h.put r (x := .idle) nofun
  unfold advance; dsimp only; split
  case h_7 => exact ⟨trivial, h⟩
  all_goals
    rename_i e
    have me := h.runs r _ (congrArg role e)
    constructor
    · repeat' first
        | with_reducible exact all_pure
        | with_reducible refine all_ite (fun _ => ?_) ?_
        | (with_reducible first | refine All.bind ?_ fun _ => ?_ | refine All.map _ ?_
           · first
             | exact all_call trivial | exact all_call me | exact all_whenever fun _ _ => all_call me
             | exact (all_tags me fun _ => .inl).1 | exact (all_tags me fun _ => .inr).1 | exact (all_tags me fun _ => id).2 _
             | exact (all_tags me fun _ => .inl).2 _ | exact (all_tags me fun _ => .inr).2 _
             | exact all_each fun k => all_elim trivial fun _ => all_call me)
    · repeat' first
        | exact stop | exact h.put r (by rintro _ ⟨⟩; exact me) | exact leaves_map _ fun _ => stop
        | exact leaves_map _ fun _ => h.put r (by rintro _ ⟨⟩; exact me)
        | exact leaves_map _ fun _ => ⟨h.seat, by rintro _ ⟨⟩; exact me, stop.runs⟩
        | split_ifs | refine leaves_bind (leaves_true _) fun _ _ => ?_
theorem all_step (h : Sits s c) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) :
    All (Formed s) (c.step r x) ∧ Leaves (Sits s ·.2) (c.step r x) := by
  unfold Core.step; dsimp only; split
  · exact ⟨trivial, h⟩
  · cases e : c.held; · exact ⟨trivial, h⟩
    have := all_sign (CT := CT) _ (h.held _ e) r ‹_›
    exact ⟨(this.1.via fun | .oracle _, _ | .hash _, _ => all_call trivial | .prf .., u => all_call u).map _,
      leaves_then (Text.leaves_via this.2 _) fun _ u => ⟨h.seat, by rintro _ ⟨⟩; exact u ▸ h.held _ e, h.runs⟩⟩
  · split_ifs; swap; · exact ⟨trivial, h⟩
    cases e : c.role _; · exact ⟨trivial, h⟩
    rename_i me
    have me : me.party = s.2 := by
      unfold Core.role at e; split_ifs at e <;> cases e <;> rw [h.seat]
      exacts [Fin.ext (Nat.mod_eq_of_lt s.2.2), Fin.ext ((Nat.add_mod_left ..).trans (Nat.mod_eq_of_lt s.2.2))]
    refine ⟨.map _ ?_, leaves_then (P := (Sits s ·.2)) ?_ fun _ => id⟩ <;> unfold greet
    · exact .bind (fun _ => trivial) fun _ => .bind (all_call trivial) fun _ => .bind (all_call me) fun _ =>
        .bind (all_whenever fun _ _ => all_call ⟨me, rfl⟩) fun _ => trivial
    · iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
      exact h.put r (by rintro _ ⟨⟩; exact me)
  · exact ⟨(all_advance h ..).1.map _, leaves_then (all_advance h ..).2 fun _ => id⟩

/-! ## Pair keys and kept shares -/
variable {f : Number → ℕ} {a b : ℕ}
/-- A pair key with k weighs f k, and a kept share b. -/
def fee (f : Number → ℕ) (b : ℕ) : Ask E L CT → ℕ | .key (.link _ _ k ..) => f k | .key (.keep ..) => b | _ => 0
/-- What a run still owes, if its pair keys weigh a in all. -/
def owed (a b : ℕ) : Stage L → ℕ | .idle => 0 | .greeted .. => a + b | _ => b
theorem free_whenever {n : ℕ} {p : Fin n → Prop} {g : Fin n → Reshare.Steps E L CT α} (h : ∀ i, Whole.Costs (fee f b) (g i) 0) :
    Whole.Costs (fee f b) (whenever p g) 0 := costs_each (n := 0) fun _ => costs_ite (fun _ => costs_map (h _)) costs_pure
/-- The step pays n, changes run r alone, and adds at most d to what it owes. -/
def Pays (a b : ℕ) (c : Core E L) (r n d : ℕ) (c' : Core E L) : Prop :=
  n + owed a b (c'.runs r) ≤ owed a b (c.runs r) + d ∧ ∀ r' ≠ r, c'.runs r' = c.runs r'
theorem pays_put {r n d x} (h : n + owed a b x ≤ owed a b (c.runs r) + d) : Pays a b c r n d (c.put r x) :=
  ⟨by simpa only [Core.put, update_self] using h, fun _ u => update_of_ne u ..⟩
theorem pays_advance (sum : ∑ k, f k ≤ a) (c : Core E L) (r) (x : Msg CT) : ∃ n ≤ owed a b (c.runs r),
    Whole.Costs (fee f b) (advance c r x) n ∧ Leaves (Pays a b c r n 0 ·.2) (advance c r x) := by
  unfold advance; dsimp only; split
  case h_7 => exact ⟨0, Nat.zero_le _, trivial, (zero_add _).le, fun _ _ => rfl⟩
  case' h_1 => refine ⟨a, ?_, ?_, ?_⟩
  case' h_6 => refine ⟨b, ?_, ?_, ?_⟩
  case' h_2 | h_3 | h_4 | h_5 => refine ⟨0, Nat.zero_le _, ?_, ?_⟩
  all_goals rename_i e
  all_goals first
    | (rw [e]; first | exact Nat.le_add_right .. | exact le_rfl)
    | (show Leaves _ _
       repeat' first
        | exact pays_put (by simp [e, owed]) | exact leaves_map _ fun _ => pays_put (by simp [e, owed])
        | split_ifs | refine leaves_bind (leaves_true _) fun _ _ => ?_)
    | repeat' first
      | with_reducible exact costs_pure
      | with_reducible refine costs_ite (fun _ => ?_) ?_
      | (with_reducible first | apply costs_next | apply Whole.costs_then
         · first
           | exact costs_call (n := 0) _ le_rfl | exact costs_call (n := b) _ le_rfl | exact free_whenever fun _ => costs_call _ le_rfl
           | exact costs_map (free_whenever fun _ => costs_call _ le_rfl)
           | exact .mono (Whole.costs_sum (b := f) fun k => costs_elim costs_pure fun _ => costs_call _ le_rfl) sum
         · omega
         try intro _)
/-- A request to reshare weighs n. -/
def begins (n : ℕ) : Command (types L EK) ⊕ Input ⊕ Msg CT → ℕ | .inl (.reshare ..) => n | _ => 0
theorem pays_step (sum : ∑ k, f k ≤ a) (c : Core E L) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) : ∃ n ≤ owed a b (c.runs r),
    Whole.Costs (fee f b) (c.step r x) n ∧
    Leaves (Pays a b c r n (begins (a + b) x) ·.2) (c.step r x) := by
  have same {d} : Pays a b c r 0 d c := ⟨by omega, fun _ _ => rfl⟩
  unfold Core.step; dsimp only; split
  · exact ⟨0, Nat.zero_le _, trivial, same⟩
  · refine ⟨0, Nat.zero_le _, ?_⟩
    cases c.held; · exact ⟨trivial, same⟩
    exact ⟨costs_map (costs_via (fun x => by cases x <;> exact costs_call _ le_rfl) (costs_none _)), leaves_map _ fun _ => same⟩
  · obtain ⟨_, _, _, rfl⟩ := Outside.action_start ‹_›
    refine ⟨0, Nat.zero_le _, ?_⟩
    split_ifs; swap; · exact ⟨trivial, same⟩
    cases c.role _; · exact ⟨trivial, same⟩
    exact ⟨costs_map (costs_drawn fun _ => costs_add (n := 0) (m := 0) (costs_call _ le_rfl) fun _ => costs_add (n := 0) (m := 0) (costs_call _ le_rfl)
        fun _ => costs_add (n := 0) (m := 0) (free_whenever fun _ => costs_call _ le_rfl) fun _ => trivial),
      leaves_then (P := (Pays a b c r 0 (a + b) ·.2)) (by
        unfold greet; iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
        exact pays_put (by simp [owed])) fun _ => id⟩
  · obtain ⟨n, le, u, v⟩ := pays_advance (b := b) sum c r ‹_›
    exact ⟨n, le, costs_map u, leaves_then v fun _ z => ⟨z.1.trans (by omega), z.2⟩⟩
end Graupel.Reshare.Moves.Steady.Edge
