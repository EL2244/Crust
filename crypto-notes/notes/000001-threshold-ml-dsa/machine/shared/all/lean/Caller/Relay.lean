import Caller.Fronts
import Caller.Shadow
import CallerProg.Kit
/-! The adversary in the game: it runs the tests on the shadow of the world and sends the command that they order. -/
namespace Threshold.Caller
open Skel hiding upd
open Lang Moulin Classical

variable (tests : Test → Lang.Proc) (W : Num → Com)
noncomputable def command (t : World Unit) : Move XQ → Option (Cmd XQ)
  | .frame f => if ¬ Honest W f.who then none else match f.order tests W t with
    | .start e other .. => if f.asked.entry ∈ [1, 2, 3, 4] ∧ e = entryOf f.asked.entry then some (.start f.who e other f.pub f.sec f.inp f.coins) else none
    | .call e msg _ => some (.call f.slot e f.inp msg)
    | .none => none
  | c => some c.counts
noncomputable def relay (t : World Unit) (c : Move XQ) : Prog (Cmd XQ) Ans (Ans × World Unit) :=
  (command tests W t c).elim (.ret (.seen [], t)) fun c => .ask c fun a => .ret (a, after W t c a)
noncomputable def front (A : Prog (Move XQ) Ans Forgery) : Adv XQ := (A.via (relay tests W) (shadow (Moulin.start Unit))).map (·.1)

theorem front_budget {c : Cmd XQ → Nat} (hc : c ∈ [Cmd.isXof, Cmd.isCall, Cmd.isMake, Cmd.isKeyRun, Cmd.isKeygen]) {A : Prog (Move XQ) Ans Forgery} {n : Nat}
    (h : A.Budget (c ·.counts) n) : (front tests W A).Budget c n := by
  refine Prog.Budget.bind (m := 0) (Prog.Budget.via (fun t q => ?_) h _) fun _ => trivial
  unfold relay
  cases k : command tests W t q with
  | none => trivial
  | some d =>
    refine ⟨?_, fun _ => trivial⟩
    cases q with
    | frame f =>
      simp only [command] at k
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      split at k
      · cases k
      split at k
      · split at k <;> cases k
        next y => obtain ⟨y, rfl⟩ := y; simp only [Move.counts, if_pos y]; rcases hc with rfl | rfl | rfl | rfl | rfl <;> first | exact Nat.le_refl _ | (cases entryOf _ <;> exact Nat.le_refl _)
      · cases k; simp only [Move.counts]; split <;> rcases hc with rfl | rfl | rfl | rfl | rfl <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
      · cases k
    | _ => cases k; exact Nat.le_refl _

theorem says_eq {p : Lang.Proc} {may f} (h : Answers p may f) {x : Args} (ok : x.Ok) :
    let r := (replies (marks keccakOracle p [x.pub, [], x.inp, x.msg, x.priv, x.coins])).headD ([], [])
    f x = some r ∨ f x = none ∧ ∃ c ≥ 16, r.1 = [c] := by
  obtain ⟨s, o, t, -, e, k⟩ := h keccakOracle x ok
  have : (replies (marks keccakOracle p [x.pub, [], x.inp, x.msg, x.priv, x.coins])).headD ([], []) = (o, t) := by
    rw [e]; clear e
    induction s with
    | nil => rfl
    | cons a s ih => exact ih
  rw [this]
  cases y : f x <;> rw [y] at k
  · exact .inr ⟨rfl, k.2⟩
  · exact .inl (congrArg _ k.symm)
/-- A first byte below 16 comes from the reply that the statement names. -/
theorem says_head {tests : Test → Lang.Proc} (h : Decides tests) {e : Test} {x : Args} (ok : x.Ok) {c : Nat} (hc : c < 16) :
    ((says tests e x).1.head? = some c ↔ ∃ r, e.reply x = some r ∧ r.1.head? = some c) ∧
      ((says tests e x).1.head? = some c → e.reply x = some (says tests e x)) := by
  rcases says_eq (h e) ok with k | ⟨k, d, hd, y⟩
  · exact ⟨⟨fun a => ⟨_, k, a⟩, fun ⟨r, a, b⟩ => by rw [k] at a; cases a; exact b⟩, fun _ => k⟩
  · have : (says tests e x).1.head? ≠ some c := fun a => by rw [show (says tests e x).1 = [d] from y] at a; cases a; omega
    exact ⟨⟨fun a => absurd a this, fun ⟨r, a, _⟩ => by rw [k] at a; cases a⟩, fun a => absurd a this⟩
theorem sha3_bytes (M : Bytes) : ∀ v ∈ sha3 M, v < 256 := by unfold sha3; exact OnLists.nats_lt _
theorem sealed_ok {k : Option Bytes} {b c : Bytes} (l : c.length = b.length) (hc : ∀ v ∈ c, v < 256) (h : (sealed k b).length < 2 ^ 32) :
    (sealed k c).length < 2 ^ 32 ∧ ∀ v ∈ sealed k c, v < 256 := by
  simp only [sealed, List.length_append, CCode.length_closing, List.mem_append] at *
  exact ⟨by omega, fun v m => m.elim (hc v) (by cases k <;> exact sha3_bytes _ v)⟩
open CCode in
theorem guard_some {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  by_cases h : p <;> simp [guard, h, failure]
open CCode in
theorem opened_sealed {k : Option Bytes} {n : Nat} {b : Bytes} : opened k n (sealed k b) = if b.length = n then some b else none := by
  unfold opened sealed
  by_cases h : b.length = n
  · subst h; simp [length_closing]
  · rw [if_neg h, if_neg fun c => h (by have := c.1; simp [length_closing] at this; omega)]
open CCode in
theorem secret_sealed {mk ek sk t : Bytes} {i : Nat} (he : ek.length = EK) (ht : t.length = 64) (hm : mk.length = ML) :
    secret mk (sealed none (ek ++ sk ++ i :: t ++ mk)) = if sk.length = SK then some ⟨ek, sk, i, t⟩ else none := by
  simp only [secret, opened_sealed, List.length_append, List.length_cons, he, ht, hm]
  by_cases h : sk.length = SK
  · rw [if_pos (by omega), if_pos h]
    have a : (ek ++ sk ++ i :: t ++ mk).drop (EK + SK) = i :: t ++ mk := by rw [List.append_assoc]; exact List.drop_left' (by simp [he, h])
    have b : (ek ++ sk ++ i :: t ++ mk).drop (EK + SK + 65) = mk := List.drop_left' (by simp [he, h, ht]; omega)
    have c : (ek ++ sk ++ i :: t ++ mk).drop EK = sk ++ (i :: t ++ mk) := by rw [List.append_assoc, List.append_assoc]; exact List.drop_left' he
    simp only [Option.bind_eq_bind, Option.bind_some, b, guard_pos, Option.pure_def, cut, c, Option.some.injEq, Secret.mk.injEq]
    refine ⟨by rw [List.append_assoc, List.append_assoc]; exact List.take_left' he, List.take_left' h, ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, ← Nat.add_zero (EK + SK), ← List.getElem?_drop, a]; rfl
    · rw [← List.drop_drop, a]; exact List.take_left' ht
  · rw [if_neg (by omega), if_neg h]; rfl
theorem opened_nil {k : Option Bytes} {n : Nat} : opened k n [] = none := if_neg fun c => by have := c.1; simp at this
theorem few_bad {L bad : List Nat} (h : L.Nodup) : (L.filter (· ∈ bad)).length ≤ bad.length := by
  have k : ∀ (bad l : List Nat), l.Nodup → (∀ x ∈ l, x ∈ bad) → l.length ≤ bad.length := fun bad => by
    induction bad with
    | nil => intro l _ s; cases l with | nil => exact Nat.le_refl _ | cons a l => cases s a List.mem_cons_self
    | cons b bad ih =>
      intro l n s
      have := ih (l.erase b) (n.erase b) fun x m => by
        have := (n.mem_erase_iff).1 m
        exact (List.mem_cons.1 (s x this.2)).resolve_left this.1
      have := List.length_erase (a := b) (l := l)
      simp only [List.length_cons]; split at this <;> omega
  exact k _ _ (h.filter _) fun x m => by simpa using (List.mem_filter.1 m).2
theorem zero_bytes (b : Bytes) : ∀ v ∈ zero b, v < 256 := fun v m => by rw [(List.mem_replicate.1 m).2]; decide

variable {code : Entry → Lang.Proc} {I : World Store → List Approval → Prop}
/-- The relation between the two plays; I joins the phases begun to the approvals. -/
def Joined (I : World Store → List Approval → Prop) (s : (World Store × List Approval) × Table XQ E2E.Y) (s' : World Unit × World Store × Table XQ E2E.Y) : Prop :=
  s'.2 = (s.1.1, s.2) ∧ s'.1 = shadow s.1.1 ∧ I s.1.1 s.1.2
/-- A move ends the play, changes nothing, or is the command that the adversary in the game sends. -/
def Matches (I : World Store → List Approval → Prop) (w : World Store) (log : List Approval) (q : Move XQ) : Prop :=
  serve tests (codeMachine code) W (w, log) q = .fail ∨
  (serve tests (codeMachine code) W (w, log) q = .ret (.seen [], w, log) ∧
    ∀ c ∈ command tests W (shadow w) q, step (codeMachine code) W w c = .ret (.seen [], w) ∧ after W (shadow w) c (.seen []) = shadow w) ∨
  ∃ c log', command tests W (shadow w) q = some c ∧
    serve tests (codeMachine code) W (w, log) q = (step (codeMachine code) W w c).map (fun r => (r.1, r.2, log')) ∧
    Always (fun r => Follows W w c r ∧ I r.2 log') (step (codeMachine code) W w c)
theorem le_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
theorem served_le (h0 : I (Moulin.start Store) []) (hs : ∀ w log q, I w log → Matches tests W (code := code) I w log q)
    (hw : ∀ w log pk M, I w log → w.Signed W pk M → Approved W log pk M) (A : Prog (Move XQ) Ans Forgery) :
    served tests (codeMachine code) W Fips.verify A ≤ succ (codeMachine code) W Fips.verify (front tests W A) := by
  unfold served succ front Dist.Pr
  generalize @lazy XQ E2E.Y (fun a b => propDecidable (a = b)) (MM.univ E2E.Y) = st
  generalize Fips.verify = v
  rw [Prog.E_run_bind, Prog.E_run_bind]
  refine Rat.le_trans (le_eq (Prog.E_run_via _ _ A _ _ fun r => ((forged (codeMachine code) W v r.2.1 r.1).run st r.2.2).E fun x => ind x.1)) ?_
  refine Rat.le_trans ?_ (le_eq (Prog.E_run_via _ _ _ _ _ fun r => ((won (codeMachine code) W r.2.1 v r.1).run st r.2.2).E fun x => ind x.1).symm)
  rw [Prog.E_run_map]
  refine Rat.le_trans ?_ (le_eq (Prog.E_run_via _ _ A _ _ fun r : Forgery × World Unit × World Store × Table XQ E2E.Y => ((won (codeMachine code) W r.2.2.1 v r.1).run st r.2.2.2).E fun x => ind x.1).symm)
  have pos : ∀ b : Bool, (0 : Rat) ≤ ind b := fun b => by cases b <;> decide
  refine Prog.run_sim (Joined I) ?_ A _ _ ⟨rfl, rfl, h0⟩ _ _ ?_ fun _ => Dist.E_nonneg _ fun _ => pos _
  · rintro ⟨⟨w, log⟩, τ⟩ ⟨_, _⟩ q ⟨rfl, rfl, i⟩ f f' hf hf'
    simp only [Prog.wrap, Dist.E_map, relay]
    rcases hs w log q i with k | ⟨k, y⟩ | ⟨c, log', y, k, a⟩ <;> rw [k]
    · rw [E_run_fail]; exact Dist.E_nonneg _ fun _ => hf' _
    · cases z : command tests W (shadow w) q with
      | none => simp only [Option.elim_none, Prog.run, Dist.E_pure]; exact hf _ _ _ ⟨rfl, rfl, i⟩
      | some c =>
        simp only [Option.elim_some, Prog.run, Dist.E_pure, Dist.E_bind, Prog.wrap, Dist.E_map, (y c z).1, (y c z).2]
        exact hf _ _ _ ⟨rfl, rfl, i⟩
    · simp only [y, Option.elim_some, Prog.run, Dist.E_pure, Dist.E_bind, Prog.wrap, Dist.E_map, Prog.E_run_map]
      exact a.le _ _ fun r t b => hf _ _ _ ⟨rfl, b.1.symm, b.2⟩
  · rintro o ⟨⟨w, log⟩, τ⟩ ⟨_, _⟩ ⟨rfl, rfl, i⟩
    simp only [forged, won]
    split
    · exact Rat.le_refl
    split
    · next y => rw [if_pos ⟨y.1, y.2.1, fun s => y.2.2 (hw _ _ _ _ i s)⟩]; exact Rat.le_refl
    · simp only [Prog.run, Dist.E_pure]; exact Dist.E_nonneg _ fun _ => pos _
end Threshold.Caller
