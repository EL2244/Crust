import Glaze.Game.Proof.Generated.WireServiceCountWired
import Glaze.Game.Proof.Generated.WireServiceGame
/-! # The calls of the client

A budget lies in the state of one party. Each run of key generation adds to it, and a party starts at most `R₀` runs. -/
noncomputable section
namespace Glaze.Game.Generated.WireService
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Views (Starts starts starts_add)
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)}
  {list : Party Γ.ρ → π.sig.PK × π.kem.EK → π.sig.PK × π.kem.EK}

/-- Marks calls of the service among all calls of the game. -/
def lifted (o : Service π R₀ → Bool) : Service π R₀ ⊕ Hash₆ Γ → Bool | .inl x => o x | .inr _ => false
theorem register₀ {Q : Type} {R : Q → Type} {o : Q → Bool} (bad c) (x : Ask₆ π) (z) {n} : (register (R := R) bad c x z).Calls o n := by
  cases x with
  | coins x y => exact .ite (Prog.Calls.sample _ _).map (Prog.Calls.sample _ _).map
  | _ => trivial
theorem service_calls {o : Service π R₀ → Bool} (x : Service π R₀) {n} (h : (o x).toNat ≤ n) : (service x).Calls (lifted o) n :=
  (Prog.Calls.call _).mono h
theorem checkBy₀ {o : Service π R₀ → Bool} (hv : ∀ l m s, o (.verify l m s) = false) (l vk m s) {n} : (checkBy C l vk m s).Calls (lifted o) n :=
  .ite (.pure _ _) (service_calls _ (by simp [hv]))
theorem starts_step (i l run) (x : Command (types₅ Γ) ⊕ In₆ π) (y notes) (w : Log (remote R₀ test C list)) :
    starts i (unsigned (w.add (.step l run x y notes))) = starts i (unsigned w) + if l = i ∧ Begins x then 1 else 0 := by
  refine (starts_add i l (unsigned w) run _ y.1 notes).trans ?_
  rcases x with (_ | _ | _ | _ | _) | (_ | _ | _) <;> rfl

section Budget
variable {o : Service π R₀ → Bool} {κ : Crypt π → Bool} {i : Party Γ.ρ} {I : Inner₆ π test → ℕ → Prop} {c : ℕ}
  (hv : ∀ l m s, o (.verify l m s) = false)
  (own : ∀ k y, (byService C i k y).Calls (lifted o) (κ y).toNat) (other : ∀ l ≠ i, ∀ k y, (byService C l k y).Calls (lifted o) 0)
  (step : ∀ run x s m, I s m → Owes (uses κ) (wired test i run x s) (m + if Begins x then c else 0) fun r => I r.2)
/-- The budget covers the state of the party and the runs that it may still start. -/
def Covers (I : Inner₆ π test → ℕ → Prop) (i : Party Γ.ρ) (c : ℕ) (g : Config (remote R₀ test C list)) (m : ℕ) : Prop :=
  ∃ m₀, I (g.state i).2 m₀ ∧ m₀ + c * (R₀ - starts i (unsigned g.log)) ≤ m
theorem step_linked {l : Party Γ.ρ} {κ : Crypt π → Bool} (h : ∀ k y, (byService C l k y).Calls (lifted o) (κ y).toNat) {run x s n P}
    (p : Owes (uses κ) (wired test l run x s.2) n P) (bad z) :
    Owes (lifted o) (((remote R₀ test C list).step l run x () s).serve ((remote R₀ test C list).link bad l) z) n fun r => P (r.1.1, r.1.2.2) := by
  let o' : (Service π R₀ ⊕ Hash₆ Γ) ⊕ Ask₆ π → Bool := fun | .inl y => lifted o y | .inr _ => false
  have up {β : Type} {q : OnService π R₀ β} {k} (hq : q.Calls (lifted o) k) : (onOracles (Ans := Ask₆.Ans) q).Calls o' k := by
    have := Prog.Calls.via (k := 1) (o' := o') (g := fun x => call (R := Two (Two Service.Reply (Hashes₆ Γ)) (Ask₆.Ans (π := π))) (.inl x))
      (fun x => (Prog.Calls.call _).mono (Nat.one_mul _).ge) hq
    rwa [Nat.one_mul] at this
  refine Owes.serve (o := o') (P := fun (r : _ × (remote R₀ test C list).State) => P (r.1, r.2.2)) (fun y z => ?_) (Owes.map (Owes.via (fun y => ?_) p) fun _ _ h => h) z
  · rcases y with y | y
    exacts [(Prog.Calls.call _).map, register₀ ..]
  · rcases y with (y | y) | y
    exacts [up (Prog.Calls.call_zero rfl _), Prog.Calls.call_zero rfl _, up (h _ y)]
include own other step in
theorem answer_owes (Qa Qs Qr : ℕ) (x : Move (scheme₆ π test)) (g : Config (remote R₀ test C list)) (m : ℕ) (h : Covers I i c g m) :
    Owes (lifted o) ((relayed R₀ test C list x).serve (modelOn test _ _ _ R₀ Qa Qs Qr).answer g) m fun r => Covers I i c r.2 := by
  rcases x with z | ⟨l, run, x⟩ | l | ⟨d, x⟩ <;> simp only [relayed, serve_call] <;> rw [Model.answer]
  · exact .mapped (Prog.Calls.call_zero rfl _) le_rfl fun _ => h
  · refine .branch (fun ok => .free (Prog.Calls.sample _ _) fun u => ?_) fun _ => .ret h le_rfl
    obtain ⟨m₀, a, b⟩ := h
    by_cases e : l = i
    · subst e
      have lt : Begins x → starts l (unsigned g.log) < R₀ := fun s => by
        rcases x with (_ | _ | _ | _ | _) | _
        exacts [ok.2.1, s.elim, s.elim, s.elim, s.elim, s.elim]
      refine ((step_linked own (step run x _ m₀ a) _ _).frame (k := c * (R₀ - (starts l (unsigned g.log) + if Begins x then 1 else 0))) ?_
        (P' := fun r m => ∃ m₀, I r.1.2.2 m₀ ∧ m₀ + c * (R₀ - (starts l (unsigned g.log) + if Begins x then 1 else 0)) ≤ m)
        fun r m k => ⟨_, le_rfl, m, k, le_rfl⟩).seq fun r m k => .ret ?_ le_rfl
      · refine le_trans ?_ b
        split
        next s => 
          have e : R₀ - starts l (unsigned g.log) = R₀ - (starts l (unsigned g.log) + 1) + 1 := by have := lt s; omega
          rw [e, Nat.mul_succ]; omega
        next => simp
      · simpa only [Covers, update_self, starts_step, true_and] using k
    · have zero := step_linked (κ := fun _ => false) (list := list) (P := fun _ _ => True) (n := 0) (run := run) (x := x) (s := g.state l) (other l e)
        ((Owes.of_leaves (n := 0) (Prog.Calls.of_le (o₂ := fun _ => false) (by rintro (_ | _) k <;> exact k) (Prog.Calls.none _ 0)) (Views.any _) le_rfl).within
          fun _ _ _ => trivial) g.log.Corrupt g.shared
      refine .free zero.calls fun r => .ret ⟨m₀, ?_, ?_⟩ le_rfl
      · show I (@update _ _ (_) g.state l r.1.2 i).2 m₀
        rwa [@update_of_ne _ _ (_) _ _ (Ne.symm e)]
      · simpa only [starts_step, e, false_and, if_false, Nat.add_zero] using b
  · split
    next k => exact k.1.elim
    next => exact .ret h le_rfl
  · split
    exacts [.mapped (register₀ ..) le_rfl fun _ => h, .ret h le_rfl]
include hv own other step in
theorem client_calls {m : ℕ} (start : I ((fun _ => (none, {}), fun _ => none), fun _ => {}, 0) m) (n : Numbers) (Qr R : ℕ)
    (A : Adversary (scheme₆ π test) (Claimed π)) (keys) : Law.Calls o (client R₀ C test n Qr R A keys) (m + c * R₀) := by
  refine Prog.Calls.law ?_
  rw [client_eq, aside, ← Nat.one_mul (m + c * R₀)]
  refine (Prog.Calls.serve (o := lifted o) (fun y T => ?_) ?_ _).map
  · rcases y with y | y
    · exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map
    · simp only [keeps]; split
      exacts [trivial, (Prog.Calls.sample _ _).map]
  simp only [Model.game, Model.play, bind_assoc, pure_bind, serve_via]
  refine bind₀ (each₀ fun _ => closed₀ _) fun id => bind₀ (each₀ fun _ => closed₀ _) fun kem => ?_
  refine ((Owes.kept (I := Covers I i c) (answer_owes own other step _ _ _) _ ⟨m, start, ?_⟩).calls).bind_le (b := 0) ?_ le_rfl
  · simp [starts, unsigned, List.countP_map, Function.comp_def]
  · rintro ⟨⟨x, sigs, M, σ⟩, g⟩
    refine bind₀ (each₀ fun l => checkBy₀ hv ..) fun _ => bind₀ ?_ fun _ => trivial
    exact Prog.Calls.accepts (k := 0) (fun _ => Prog.Calls.call_zero rfl _) ..
end Budget

/-- The runs of a party need at most `m` in all. -/
def Needs (φ : Option (Run Γ.ρ) → ℕ) (s : Inner₆ π test) (m : ℕ) : Prop :=
  ∃ F : Finset ℕ, (∀ n ∉ F, φ (s.1.1 n).1 = 0) ∧ ∑ n ∈ F, φ (s.1.1 n).1 ≤ m
theorem needs_step {φ : Option (Run Γ.ρ) → ℕ} {κ : Crypt π → Bool} {i run x k} {s : Inner₆ π test}
    (h : Owes (uses κ) (wired test i run x s) (φ (s.1.1 run).1 + k) fun r m => φ (r.2.1.1 run).1 ≤ m ∧ ∀ n ≠ run, r.2.1.1 n = s.1.1 n)
    (m : ℕ) (a : Needs φ s m) : Owes (uses κ) (wired test i run x s) (m + k) fun r => Needs φ r.2 := by
  obtain ⟨F, out, sum⟩ := a
  have e : φ (s.1.1 run).1 + ∑ n ∈ F.erase run, φ (s.1.1 n).1 = ∑ n ∈ F, φ (s.1.1 n).1 := by
    by_cases r : run ∈ F
    · exact add_sum_erase F (fun n => φ (s.1.1 n).1) r
    · rw [out run r, erase_eq_of_notMem r, Nat.zero_add]
  refine h.frame (k := ∑ n ∈ F.erase run, φ (s.1.1 n).1) (by omega) fun r m' k => ⟨_, le_rfl, insert run (F.erase run), fun n hn => ?_, ?_⟩
  · have ne : n ≠ run := fun c => hn (c ▸ mem_insert_self _ _)
    rw [k.2 n ne]; exact out n fun c => hn (mem_insert_of_mem (mem_erase.2 ⟨ne, c⟩))
  · rw [sum_insert (notMem_erase _ _), sum_congr rfl fun n hn => by rw [k.2 n (mem_erase.1 hn).1]]
    exact Nat.add_le_add_right k.1 _
theorem encaps_calls {o : Service π R₀ → Bool} (i k) (j : ℕ) (l ek) {n} (h : ∀ j' : Fin R₀, j'.val = j → (o (.link (j', i, l))).toNat ≤ n) :
    (byService C i k (.encaps j l ek)).Calls (lifted o) n := by
  simp only [byService]; split
  exacts [service_calls _ (h _ rfl), closed₀ _]

theorem clientCalls : ClientCalls := by
  intro Γ π test C n Qr R R₀ A keys i B
  constructor
  · refine Nat.zero_add (8 * R₀) ▸ client_calls (κ := signing) (i := i) (I := Needs left) (fun _ _ _ => rfl) (fun k y => ?_) (fun l e k y => ?_)
      (fun run x s => needs_step (wired_signs i run x s)) ⟨∅, fun _ _ => rfl, le_rfl⟩ n Qr R A keys
    all_goals cases y
    exacts [service_calls _ (Bool.toNat_le _), checkBy₀ (fun _ _ _ => rfl) .., encaps_calls _ _ _ _ _ fun _ _ => le_rfl, service_calls _ le_rfl,
      service_calls _ (by simp [e]), checkBy₀ (fun _ _ _ => rfl) .., encaps_calls _ _ _ _ _ fun _ _ => le_rfl, service_calls _ le_rfl]
  · refine Nat.zero_add (Γ.ρ.N * R₀) ▸ client_calls (κ := opening) (i := i) (I := Needs waits) (fun _ _ _ => rfl) (fun k y => ?_) (fun l e k y => ?_)
      (fun run x s => needs_step (wired_opens i run x s)) ⟨∅, fun _ _ => if_neg not_fresh, le_rfl⟩ n Qr R A keys
    all_goals cases y
    exacts [service_calls _ le_rfl, checkBy₀ (fun _ _ _ => rfl) .., encaps_calls _ _ _ _ _ fun _ _ => le_rfl, service_calls _ (Bool.toNat_le _),
      service_calls _ le_rfl, checkBy₀ (fun _ _ _ => rfl) .., encaps_calls _ _ _ _ _ fun _ _ => le_rfl, service_calls _ (by simp [e])]
theorem client_once (Γ : Setting) (π : Suite Γ.ρ) (test C n Qr R R₀) (A : Adversary (scheme₆ π test) _) : Once (client R₀ C test n Qr R A) := by
  rintro keys ⟨k, i, l⟩
  refine client_calls (κ := sealing k l) (i := i) (I := fun s m => (if s.2.2 ≤ k then 1 else 0) ≤ m) (c := 0) (m := 1) (fun _ _ _ => rfl)
    (fun k y => ?_) (fun l e k y => ?_) (fun run x s m a => (wired_seals i run x s k l).mono (a.trans (Nat.le_add_right _ _))) (by simp) n Qr R A keys |>
    (by simpa using ·)
  all_goals cases y
  exacts [service_calls _ le_rfl, checkBy₀ (fun _ _ _ => rfl) .., encaps_calls _ _ _ _ _ fun _ e => by
      subst e; exact le_of_eq (congrArg Bool.toNat (decide_eq_decide.2 (by simp [Fin.ext_iff]))),
    service_calls _ le_rfl, service_calls _ le_rfl, checkBy₀ (fun _ _ _ => rfl) .., encaps_calls _ _ _ _ _ fun _ _ => by simp [isLink, e], service_calls _ le_rfl]

end Glaze.Game.Generated.WireService
