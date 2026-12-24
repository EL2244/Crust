import Graupel.Proof.Resharing.OutBase
import Graupel.Proof.Resharing.OutCount
open Common.Hop
/-! # Graupel across resharing: what a step changes in a machine and in the log -/
noncomputable section
namespace Graupel.Reshare.Out
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map laws right)
open Common.Hop (play val raise)
open Common (Nothing Layer Game)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT EK Z τ : Type} {V : Z → Type}

/-! ## A machine -/
theorem action_start {c : Core E L} {x : Command (types L EK) ⊕ Input ⊕ Msg CT} {q} (h : action c x = some (.start q)) :
    ∃ g new aux, x = .inl (.reshare g new aux) := by
  unfold action at h
  split at h <;> first | exact ⟨_, _, _, rfl⟩ | (split_ifs at h <;> cases h) | cases h
theorem action_batch {c : Core E L} {x : Command (types L EK) ⊕ Input ⊕ Msg CT} {t} (h : action c x = some (.sign (.start t))) :
    x = .inl (.other (.inl (.inl t))) := by
  rcases x with (_ | ⟨_, _, _ | _⟩ | ⟨_, _, _, (_ | _) | _⟩ | _ | ((_ | _) | _)) | (x | _)
  case inl.other.inl.inl => cases h; rfl
  case inr.inl => cases x <;> cases h
  all_goals first | cases h | (simp only [action] at h; split_ifs at h; cases h)
theorem role_seat {c : Core E L} {q : Request L} {me} (h : c.role q = some me) : q.seat me = c.seat := by
  have two (j : Party) : (oldNo j).party = j ∧ (newNo j).party = j :=
    ⟨Fin.ext (Nat.mod_eq_of_lt j.2), Fin.ext ((Nat.add_mod_left ..).trans (Nat.mod_eq_of_lt j.2))⟩
  unfold Core.role at h
  split_ifs at h with a b <;> cases h
  · exact Prod.ext ((if_pos c.seat.2.2).trans a.1.symm) (two _).1
  · exact Prod.ext ((if_neg (Nat.not_lt.2 (Nat.le_add_right ..))).trans b.1.symm) (two _).2
theorem leaves_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Z V α) := h
/-- What each step keeps. -/
structure Kept (c : Core E L) (r : ℕ) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) (y : Moved E L CT) : Prop where
  (seat : y.2.seat = c.seat) (table : y.2.table = c.table) (runs : ∀ r' ≠ r, y.2.runs r' = c.runs r')
  born : y.2.runs r ≠ .idle → c.runs r ≠ .idle ∨ ∃ g new aux, x = .inl (.reshare g new aux)
  stored : ∀ t, y.1 = .inr (.stored t) → c.runs r ≠ .idle
  names : y.2.names = c.names
theorem advance_names (c : Core E L) (r) (x : Msg CT) : Leaves (·.2.names = c.names) (advance c r x) := by
  unfold advance
  dsimp only
  split <;> repeat' first
    | exact leaves_pure rfl | exact leaves_map _ fun _ => rfl | split_ifs | refine leaves_bind (leaves_true _) fun _ _ => ?_
theorem leaves_and {α : Type} {P Q : α → Prop} {p : Prog Z V α} (a : Leaves P p) (b : Leaves Q p) : Leaves (fun y => P y ∧ Q y) p := by
  induction p with
  | ret => exact ⟨a, b⟩
  | draw _ _ ih => exact fun y => ih y (a y) (b y)
  | ask _ _ ih => exact fun y => ih y (a y) (b y)
theorem advance_kept (c : Core E L) (r) (x : Msg CT) : Leaves (fun y => y.2.seat = c.seat ∧ y.2.table = c.table ∧
    (∀ r' ≠ r, y.2.runs r' = c.runs r') ∧ (c.runs r = .idle → y = (.refused, c)) ∧
    ∀ o tid n, y.2.runs r = .greeted o tid n → c.runs r = .greeted o tid n) (advance c r x) := by
  unfold advance
  dsimp only
  split
  case h_7 => exact ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => id⟩
  all_goals
    rename_i e
    repeat' first
      | exact leaves_pure ⟨rfl, rfl, fun _ h => update_of_ne h .., fun h => (by rw [e] at h; cases h), fun _ _ _ h => by
          simp [Core.put] at h⟩
      | exact leaves_map _ fun _ => ⟨rfl, rfl, fun _ h => update_of_ne h .., fun h => (by rw [e] at h; cases h),
          fun _ _ _ h => by simp [Core.put] at h⟩
      | split_ifs | refine leaves_bind (leaves_true _) fun _ _ => ?_
theorem step_kept (c : Core E L) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) : Leaves (Kept c r x) (c.step r x) := by
  have same : Kept c r x (.inr .refused, c) := ⟨rfl, rfl, fun _ _ => rfl, .inl, nofun, rfl⟩
  unfold Core.step
  dsimp only
  split
  · exact same
  · cases c.held; exacts [same, leaves_map _ fun _ => ⟨rfl, rfl, fun _ _ => rfl, .inl, nofun, rfl⟩]
  · rename_i q e
    split_ifs; swap; exact same
    cases c.role q; exact same
    refine leaves_then (P := fun y => ∃ a b s, y = (.greeting a b, c.put r s)) ?_ ?_
    · unfold greet
      iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
      exact ⟨_, _, _, rfl⟩
    · rintro _ ⟨a, b, s, rfl⟩
      exact ⟨rfl, rfl, fun _ h => update_of_ne h .., fun _ => .inr (action_start e), nofun, rfl⟩
  · refine leaves_then (leaves_and (advance_kept c r _) (advance_names c r _)) fun y ⟨h, n⟩ =>
      ⟨h.1, h.2.1, h.2.2.1, fun u => .inl fun e => u ?_, fun t u e => ?_, n⟩
    · rw [h.2.2.2.1 e]; exact e
    · rw [h.2.2.2.1 e] at u; cases u

/-! ## The three kinds of steps -/
/-- The calls of rounds 1 and 2 that other steps do not make. -/
def loud : Ask E L CT → Bool
  | .key (.send ..) | .key (.link ..) | .key (.draw _ _ .nonce _) | .hash (.inr (.run ..)) => true | _ => false
/-- Round 2, once its tests have passed. -/
def joining (c : Core E L) (r : ℕ) (o : Role L) (tid : Digest) (u : Number → Option Digest) (caps : Number → Option CT) :
    Steps E L CT (Reply CT × Core E L) := digestOf (.run tid u) >>= fun rid =>
  (each 256 fun k => (caps k).elim (pure ()) fun got => keys (.link r o.me k tid got)) >>= fun _ =>
  (fun t => (.tags t, c.put r (.joined o rid))) <$> o.tags r o.q.Old rid .joined rid
theorem quiet_tags (o : Role L) (r P rid name view) : Law.Calls loud (o.tags r P rid name view : Steps E L CT _) 0 :=
  free_whenever fun _ => free_call rfl
theorem step_kinds (c : Core E L) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) :
    (Law.Calls loud (c.step r x) 0 ∧ Leaves (fun y => ∀ o tid n, y.2.runs r = .greeted o tid n → c.runs r = .greeted o tid n)
      (c.step r x)) ∨
    (∃ q me, (∃ g new aux, x = .inl (.reshare g new aux)) ∧ q.seat me = c.seat ∧ c.step r x = Prod.map .inr id <$> greet c r q me) ∨
    ∃ o tid n u caps, c.runs r = .greeted o tid n ∧ On (o.q.Keyed o.me) caps ∧
      c.step r x = Prod.map .inr id <$> joining c r o tid u caps := by
  unfold Core.step
  dsimp only
  split
  · exact .inl ⟨trivial, fun _ _ _ => id⟩
  · refine .inl ?_
    cases c.held; exact ⟨trivial, fun _ _ _ => id⟩
    exact ⟨Law.calls_map.2 (calls_via (k := 0) (calls_none _) fun y => by cases y <;> exact calls_call _ le_rfl),
      leaves_map _ fun _ _ _ _ => id⟩
  · rename_i q e
    split_ifs; swap; exact .inl ⟨trivial, fun _ _ _ => id⟩
    cases h : c.role q; exact .inl ⟨trivial, fun _ _ _ => id⟩
    exact .inr (.inl ⟨q, _, action_start e, role_seat h, rfl⟩)
  · rename_i y _
    have keep := leaves_then (f := Prod.map (Sum.inr (α := Output)) id) (advance_kept c r y)
      (P' := fun y => ∀ o tid n, y.2.runs r = .greeted o tid n → c.runs r = .greeted o tid n) fun _ h => h.2.2.2.2
    revert keep
    unfold advance
    dsimp only
    split
    case h_1 =>
      split_ifs with ok
      exacts [fun _ => .inr (.inr ⟨_, _, _, _, _, ‹c.runs r = _›, ok.2.2, rfl⟩), fun keep => .inl ⟨trivial, keep⟩]
    all_goals
      refine fun keep => .inl ⟨Law.calls_map.2 ?_, keep⟩
      repeat' first
        | exact calls_pure _ | exact free_call rfl | exact free_whenever fun _ => free_call rfl
        | exact Law.calls_map.2 (free_whenever fun _ => free_call rfl)
        | refine calls_ite ?_ ?_ | refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_

/-! ## The log -/
variable {F : Prims E L kem.CT}
section
variable {w : Log (scheme F)} {e : Event (scheme F)}
theorem started_add {i r t} (h : w.Started i r t) : (w.add e).Started i r t :=
  let ⟨a, b, m⟩ := h; ⟨a, b, List.mem_cons_of_mem _ m⟩
theorem noted_add {i r y} (h : w.Noted i r y) : (w.add e).Noted i r y :=
  let ⟨a, b, c, m, n⟩ := h; ⟨a, b, c, List.mem_cons_of_mem _ m, n⟩
theorem honest_iff {g c} : (model F).Honest w g c ↔ ¬ w.Corrupt c :=
  ⟨fun h b => h.2 ⟨c, rfl, b, fun u => u.1⟩, fun h => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, b, _⟩ => h (by rw [← show _ = c from e]; exact b)⟩⟩
theorem line_add {g₀ g} (h : (model F).Line w true g₀ g) : (model F).Line (w.add e) true g₀ g := by
  induction h with
  | first => exact .first
  | next _ agreed mem did ih =>
    obtain ⟨aux, agreed⟩ := agreed
    obtain ⟨i, a, run, aux', b, d⟩ := did
    refine .next ih ⟨aux, le_trans agreed (Finset.card_le_card fun c m => ?_)⟩ mem ⟨i, a, run, aux', started_add b, noted_add d⟩
    simp only [Finset.mem_filter, honest_iff, not_not] at m ⊢
    exact ⟨m.1, m.2.imp (fun ⟨i, a, run, b⟩ => ⟨i, a, run, started_add b⟩) (List.mem_cons_of_mem _)⟩
variable (w) (i : Seat L) (r : ℕ) (x : Command (types L kem.EK) ⊕ (scheme F).In) (o o' : (scheme F).Out) (n n' : List (Note (types L kem.EK)))
theorem blocks_add : blocks (w.add (.step i r x o n)) = blocks (w.add (.step i r x o' n')) := by
  rcases x with (_ | _ | _ | _ | ((_ | _) | _)) | _ <;> rfl
theorem requests_add : requests (w.add (.step i r x o n)) = requests (w.add (.step i r x o' n')) := by
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem blocks_le : blocks w ≤ blocks (w.add (.step i r x o n)) := Nat.le_add_left ..
theorem requests_le : requests w ≤ requests (w.add (.step i r x o n)) := Nat.le_add_left ..
end
/-- What holds of the players in each state of the game. -/
structure Tidy (C : Finset (Seat L)) (g : Players F) : Prop where
  corrupt : ∀ i, g.log.Corrupt i ↔ i ∈ C
  seat : ∀ i, (g.core i).seat = i
  table : ∀ i, (g.core i).table = g.log.pub.1
  once : ∀ i r t t', g.log.Started i r t → g.log.Started i r t' → t = t'
  live : ∀ i r, (g.core i).runs r ≠ .idle → ∃ h new aux, g.log.Started i r (.reshare h new aux)
  keyed : ∀ i r k, g.log.Noted i r (.key k) → ∃ h new aux, g.log.Started i r (.reshare h new aux)
  blocks : blocks g.log ≤ 2 ^ 64
  requests : requests g.log ≤ 2 ^ 32
variable {C : Finset (Seat L)} {g : Players F}
theorem tidy_begun (k d) : Tidy C (begun F C k d).2 := by
  have none {i r x o n} : Event.step (S := scheme F) i r x o n ∉ C.toList.map (Event.corrupt (S := scheme F)) := by simp
  have zero {f : Event (scheme F) → ℕ} (h : ∀ i, f (.corrupt i) = 0) : ((C.toList.map (Event.corrupt (S := scheme F))).map f).sum = 0 := by
    simp [h]
  exact ⟨fun i => by simp [begun, Log.Corrupt], fun _ => rfl, fun _ => rfl, fun _ _ _ _ ⟨_, _, m⟩ => (none m).elim,
    fun _ _ h => (h rfl).elim, fun _ _ _ ⟨_, _, _, m, _⟩ => (none m).elim,
    (zero fun _ => rfl).trans_le (Nat.zero_le _), (zero fun _ => rfl).trans_le (Nat.zero_le _)⟩
theorem Tidy.after (h : Tidy C g) {i r x y} (ok : Allowed F g.log i r x) (u : Kept (g.core i) r x y) (l) :
    Tidy C (Out.after F g i r x y l) := by
  have core (j) : (Out.after F g i r x y l).core j = if j = i then y.2 else g.core j := update_apply ..
  have now {t} (e : x = .inl t) : (Out.after F g i r x y l).log.Started i r t := by
    subst e; exact ⟨_, _, List.mem_cons_self ..⟩
  have old {j a} (v : ∃ h new aux, g.log.Started j a (.reshare h new aux)) :
      ∃ h new aux, (Out.after F g i r x y l).log.Started j a (.reshare h new aux) := let ⟨a, b, c, d⟩ := v; ⟨a, b, c, started_add d⟩
  refine ⟨fun j => Iff.trans ?_ (h.corrupt j), fun j => ?_, fun j => ?_, ?_, fun j a v => ?_, ?_,
    (blocks_add ..).trans_le ok.2.1.1, (requests_add ..).trans_le ok.2.1.2.2⟩
  · exact ⟨fun m => (List.mem_cons.1 m).resolve_left nofun, List.mem_cons_of_mem _⟩
  · rw [core]; split_ifs with e; exacts [e ▸ u.seat.trans (h.seat i), h.seat j]
  · rw [core]; split_ifs with e; exacts [u.table.trans (h.table i), h.table j]
  · rintro j a t t' ⟨o, n, m⟩ ⟨o', n', m'⟩
    rcases List.mem_cons.1 m with e | z <;> rcases List.mem_cons.1 m' with e' | z'
    · cases e; cases e'; rfl
    · cases e; exact (ok.2.2 rfl _ ⟨_, _, z'⟩).elim
    · cases e'; exact (ok.2.2 rfl _ ⟨_, _, z⟩).elim
    · exact h.once _ _ _ _ ⟨_, _, z⟩ ⟨_, _, z'⟩
  · rw [core] at v
    split_ifs at v with e
    · subst e
      by_cases b : a = r
      · subst b
        exact (u.born v).elim (fun v => old (h.live _ _ v)) fun ⟨a, b, c, d⟩ => ⟨a, b, c, now d⟩
      · exact old (h.live _ _ (u.runs a b ▸ v))
    · exact old (h.live _ _ v)
  · rintro j a k ⟨x', o, n, m, v⟩
    rcases List.mem_cons.1 m with e | m
    · cases e
      rcases e : y.1 with o | o <;> rw [e] at v <;> cases o <;> try (simp [notes] at v; done)
      exact old (h.live _ _ (u.stored _ e))
    · exact old (h.keyed _ _ _ ⟨_, _, _, m, v⟩)
/-- The only key that is born is the dealer's. -/
theorem Tidy.origin (h : Tidy C g) {o} (b : g.log.Born o) : o = ⟨g.log.pub.1.pk, committee 0⟩ := by
  rcases b with b | ⟨c, -, i, -, run, aux, a, b⟩
  · exact b
  · obtain ⟨_, _, _, d⟩ := h.keyed _ _ _ b
    cases h.once _ _ _ _ a d
end Graupel.Reshare.Out
