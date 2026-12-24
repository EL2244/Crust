import Rime.Estimates.Repair.Proof.Identity.Base
import Rime.Estimates.Repair.Proof.Identity.Form
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufTop
import Rime.Proof.Identity.OnceLog
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Identity.Once
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shell
open Rime.Identity (asks_map asks_mono asks_route hedged)
open Rime.Identity.Once (Spot)
set_option linter.unusedSectionVars false
variable [Spares]
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type}
abbrev Ans (T : Signer G) : (Ora T ⊕ Cell G) ⊕ Spot → Type := Two (Below T) fun _ => Key
def outer : Reading T (Ans T) := fun z => call (Sum.inl z)
def marked (m : ℕ) : Reading T (Ans T)
  | .inl (.h (.draw _ U .sig)) => call (Sum.inr (m, U))
  | .inl (.h (.draw _ U x)) => call (Sum.inl (Sum.inr (Cell.draw m U x)))
  | z => call (Sum.inl z)
def spot (c : Spot) : Ora T ⊕ Cell G := .inr (.draw c.1 c.2 .sig)
def stored : (y : (Ora T ⊕ Cell G) ⊕ Spot) → Low T (Ans T y) | .inl z => call z | .inr c => call (spot c)
def drawnNew : (y : (Ora T ⊕ Cell G) ⊕ Spot) → Low T (Ans T y) | .inl z => call z | .inr _ => sample (unif Key)
def note : (y : (Ora T ⊕ Cell G) ⊕ Spot) → List Spot → Low T (Ans T y × List Spot)
  | .inl z, l => .ask z fun v => .ret (v, l)
  | .inr c, l => .ask (spot c) fun v => .ret (v, c :: l)
theorem marked_stored (m : ℕ) (z : Ora T ⊕ Cell G) : (marked m z).via stored = late m z := by
  rcases z with (x | _ | _ | _) | _
  · cases x <;> first | rfl | (rename_i x; cases x <;> rfl)
  all_goals rfl
theorem marked_new (m : ℕ) (z : Ora T ⊕ Cell G) : (marked m z).via drawnNew = fresh m z := by
  rcases z with (x | _ | _ | _) | _
  · cases x <;> first | rfl | (rename_i x; cases x <;> rfl)
  all_goals rfl
theorem played_stored (i : HonestParty G) (A : Attacker T) : (played outer marked i A).via stored = played call late i A := by
  rw [played_via]; simp only [marked_stored]; rfl
theorem played_new (i : HonestParty G) (A : Attacker T) : (played outer marked i A).via drawnNew = played call fresh i A := by
  rw [played_via]; simp only [marked_new]; rfl

def Bare : (Ora T ⊕ Cell G) ⊕ Spot → Prop | .inl z => ∀ c, z ≠ spot c | .inr _ => True
def Own : Ora T ⊕ Cell G → Prop | .inl _ | .inr (.seed ..) => True | _ => False
theorem own_quiet (z : Ora T ⊕ Cell G) (h : Quiet z) : Own z := by
  rcases z with _ | x
  · trivial
  · cases x <;> first | exact trivial | exact h.elim
theorem own_priv (i : Party G) (p : X T α) : Rime.Keygen.Asks Own (p.via (priv i)) :=
  Rime.Keygen.asks_via (fun z => by unfold priv; split <;> exact ⟨trivial, fun _ => trivial⟩) p
theorem own_step {c : Call T} (h : ∀ j x, c = .away j x → ∀ z r, x ≠ .run z r) (t : St T) : Rime.Keygen.Asks Own (step c t) := by
  cases c with
  | ora z => exact ⟨trivial, fun _ => trivial⟩
  | name p => exact asks_mono (step_quiet (c := .name p) trivial t) own_quiet
  | recover j r => exact asks_mono (step_quiet (c := .recover j r) trivial t) own_quiet
  | request n l x => exact asks_mono (step_quiet (c := .request n l x) trivial t) own_quiet
  | spare n o q => exact asks_mono (step_quiet (c := .spare n o q) trivial t) own_quiet
  | adopt r q l => exact asks_mono (step_quiet (c := .adopt r q l) trivial t) own_quiet
  | away j x => exact asks_mono (step_quiet (c := .away j x) (by cases x <;> first | trivial | exact (h j _ rfl _ _ rfl).elim) t) own_quiet
  | start j =>
    rw [step_start]
    cases t.1.1.description with
    | none => trivial
    | some p =>
      rw [Option.elim_some]; split_ifs
      · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ => asks_map _ (own_priv ..)⟩⟩
      · trivial
  | step m r =>
    rw [step_step]; split_ifs
    · trivial
    refine Rime.Keygen.asks_bind (asks_mono (quiet_brought ..) own_quiet) fun l => ?_
    split
    · trivial
    split
    · refine Rime.Keygen.asks_bind (own_priv ..) fun y => Rime.Keygen.asks_bind ?_ fun j => asks_map _ ?_
      · rcases y with _ | ⟨_ | _, _⟩
        exacts [trivial, trivial, ⟨trivial, fun _ => trivial⟩]
      · cases (job _ _ _ _ _).1.1
        exacts [own_priv .., trivial]
    · trivial
theorem bare_outer (z : Ora T ⊕ Cell G) (h : Own z) : Rime.Keygen.Asks Bare (outer z) :=
  ⟨fun c e => by subst e; exact h, fun _ => trivial⟩
theorem bare_ne {z : Ora T ⊕ Cell G} (h : ∀ a b, z ≠ spot (a, b)) : Bare (T := T) (.inl z) := fun c => h c.1 c.2
theorem bare_marked (m : ℕ) (z : Ora T ⊕ Cell G) (h : Own z) : Rime.Keygen.Asks Bare (marked m z) := by
  rcases z with (x | _ | _ | _) | x
  · cases x
    case draw s U x => cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | exact ⟨bare_ne fun _ _ e => (by cases e), fun _ => trivial⟩
    all_goals exact ⟨bare_ne fun _ _ e => (by cases e), fun _ => trivial⟩
  all_goals exact bare_outer _ h
theorem bare_played (i : HonestParty G) (A : Attacker T) : Rime.Keygen.Asks Bare (played outer marked i A) := by
  have rd {c : Call T} (h : ∀ j x, c = .away j x → ∀ z r, x ≠ .run z r) (t : St T) : Rime.Keygen.Asks Bare (read outer marked c t) :=
    asks_route (fun z u => by split_ifs; exacts [bare_outer z u, bare_marked _ z u]) (own_step h t)
  have ho (c : Call T) (t : St T) : Rime.Keygen.Asks Bare (host outer marked c t) := by
    by_cases e : ∃ j x, c = .away j x
    · obtain ⟨j, x, rfl⟩ := e
      have nr (x' : Away G) (u : ∀ z r, x' ≠ .run z r) : ∀ j' x'', Call.away (T := T) j x' = .away j' x'' → ∀ z r, x'' ≠ .run z r :=
        fun _ _ e => by cases e; exact u
      cases x with
      | ack gid y => rw [host_ack]; exact fun _ => rd (nr _ fun _ _ u => by cases u) t
      | round U k n ee y => rw [host_round]; exact fun _ => rd (nr _ fun _ _ u => by cases u) t
      | certify z U pub n sc tl y => rw [host_close]; exact fun _ => rd (nr _ fun _ _ u => by cases u) t
      | reopen z U pub n b sg => rw [host_reopen]; exact rd (nr _ fun _ _ u => by cases u) t
      | run z r => rw [host_run]; trivial
    · rw [host_read _ _ _ fun j x k => e ⟨j, x, k⟩]; exact rd (fun j x k => (e ⟨j, x, k⟩).elim) t
  have run (p : Prog (Call T) Call.Reply (Forgery G)) (t : St T) : Rime.Keygen.Asks Bare (p.serve (host outer marked) t) := by
    induction p generalizing t with
    | ret a => trivial
    | draw q k ih => exact fun b => ih b t
    | ask c k ih => exact Rime.Keygen.asks_bind (ho c t) fun r => ih r.1 r.2
  exact Rime.Keygen.asks_bind (fun _ => trivial) fun _ => Rime.Keygen.asks_bind (run ..) fun r =>
    asks_map _ (asks_route (fun z u => bare_outer z (own_quiet z u)) (quiet_found ..))

theorem note_grows (p : Prog _ (Ans T) α) (l : List Spot) : Leaves (fun r => l <:+ r.2) (p.serve note l) := by
  induction p generalizing l with
  | ret a => exact List.suffix_refl l
  | draw q k ih => exact fun b => ih b l
  | ask y k ih =>
    rcases y with z | c
    · exact fun v => ih v l
    · exact fun v => Rime.Keygen.leaves_mono (ih v (c :: l)) fun _ h => (List.suffix_cons c l).trans h
theorem once_le (p : Prog _ (Ans T) Bool) (a : Rime.Keygen.Asks Bare p) (l : List Spot) (U U' : Tab (Below T))
    (off : ∀ z, (∀ c, z ≠ spot c) → U z = U' z) (new : ∀ c ∉ l, U (spot c) = none) :
    lazy (Shell.law T) ((fun r => r.1 && decide r.2.Nodup) <$> p.serve note l) U true ≤ lazy (Shell.law T) (p.via drawnNew) U' true := by
  induction p generalizing l U U' with
  | ret b => cases b <;> simp [Prog.serve, Prog.via, lazy_map, lazy_ret, PMF.pure_map, PMF.pure_apply]; split_ifs <;> simp
  | draw q k ih => exact (bind_true ..).trans_le ((avg_le_avg fun b _ => ih b (a b) l U U' off new).trans_eq (bind_true ..).symm)
  | ask y k ih =>
    rcases y with z | c
    · change lazy _ (.ask z fun v => _ <$> (k v).serve note l) U true ≤ lazy _ (.ask z fun v => (k v).via drawnNew) U' true
      cases e : U z with
      | some v => rw [lazy_ask_some _ e, lazy_ask_some _ ((off z a.1).symm.trans e)]; exact ih v (a.2 v) l U U' off new
      | none =>
        rw [lazy_ask_none _ e, lazy_ask_none _ ((off z a.1).symm.trans e), bind_true, bind_true]
        refine avg_le_avg fun v _ => ih v (a.2 v) l _ _ (fun y t => ?_) fun c hc => ?_
        · by_cases c : y = z
          · subst c; rw [Moment.upd_self, Moment.upd_self]
          · rw [Moment.upd_ne c, Moment.upd_ne c, off y t]
        · rw [Moment.upd_ne (a.1 c).symm, new c hc]
    · by_cases m : c ∈ l
      · have dead : Leaves (· = false) ((fun r => r.1 && decide r.2.Nodup) <$> (Prog.ask (.inr c) k).serve note l) :=
          fun v => Rime.Keygen.leaves_fmap (Rime.Keygen.leaves_mono (note_grows (k v) (c :: l)) fun r h => by
            have : ¬ r.2.Nodup := fun n => (List.nodup_cons.1 (n.sublist h.sublist)).1 m
            simp [this])
        refine le_of_eq_of_le ((PMF.apply_eq_zero_iff ..).2 fun h => ?_) zero_le
        cases leaves_lazy _ dead U true h
      · change lazy _ (.ask (spot c) fun v => _ <$> (k v).serve note (c :: l)) U true ≤
          ((unif Key).bind fun v => lazy _ ((k v).via drawnNew) U') true
        rw [lazy_ask_none _ (new c m), bind_true, bind_true]
        refine avg_le_avg fun v _ => ih v (a.2 v) _ _ _ (fun y t => ?_) fun d hd => ?_
        · rw [Moment.upd_ne (t c), off y t]
        · rw [Moment.upd_ne fun e => hd (by cases c; cases d; cases e; exact List.mem_cons_self),
            new d fun e => hd (List.mem_cons_of_mem _ e)]
end Rime.Estimates.Repair.Still.Identity.Once
