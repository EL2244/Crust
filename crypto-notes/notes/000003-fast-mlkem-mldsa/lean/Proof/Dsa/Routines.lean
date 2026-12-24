import Proof.Dsa.Targets
import Proof.Dsa.C.Spread
import Proof.Dsa.C.Pack
import Proof.Dsa.C.Unpack
import Proof.Top.Command
import Proof.Top.Worlds
import Proof.Top.Past
/-! # The calls that a function may make -/
namespace PQ.Dsa
open Top Spec.Dsa NistP.Edge
variable [Perm]

variable (B : Build)

def Build.T : Target := B.shape.target
def Build.table (n : Nat) : List Nat → Meaning := Dsa.table B.T (setOf n) B.common
def Build.sigOf (n : Nat) (tag : List Nat) : Sig := (@Build.table Spec.Keccak.onLanes B n tag).sig

theorem Build.sig_eq (n tag) : (B.table n tag).sig = B.sigOf n tag := table_sig tag

def readyingC (T : Target) : Meaning := readied (fun _ => True) fun i o => Math.Dsa.Below 2 (small i) → T.C o (small i)

/-- The contracts of the routines. -/
inductive Build.Routines : String → Meaning → Prop
  | own {e} : e ∈ B.own → Routines e.1 (e.2.meaning B.T B.stack)
  | pool {e} : e ∈ B.commons → Routines e.1 (e.2.1.meaning e.2.2)
  | wipe {n} : 0 < n → n % 64 = 0 → n ≤ 131072 → Routines B.wipe ((Common.wipe B.shape.a64 n).meaning 0)
  | memcmp {n} : Routines "memcmp" (memcmp n)
  | spoil {n} : Routines "spoil" (spoil n)
  | verify : Routines "verify_c" (readyingC B.T)

/-- The tag belongs to the function. -/
def Build.named (n : Nat) (f : String) : List Nat → Bool
  | [0, i] => B.commons[i]?.any (·.1 = f)
  | [1, k] => f = B.wipe && 0 < k && k % 64 = 0 && k ≤ 131072
  | [2, _] => f = "memcmp"
  | [3, _] => f = "spoil"
  | [115] => f = "verify_c"
  | [117] => f = "spread"
  | [118] => f = "pack_hints"
  | [119] => f = "unpack_hints"
  | [120] => f = "message_state"
  | tag => (ownOf n tag).any fun c => B.own.any fun e => e.2 = c && e.1 = f

/-- Decided for the calls that a symbolic execution has made. -/
def Build.admits (n : Nat) (P : Program) (used : Used) : Bool :=
  used.all fun e => B.named n e.1 e.2.2 &&
    (strict e.2.2 || (P.funcs.lookup e.1).isNone && (B.sigOf n e.2.2).params.all (!isFree ·))

abbrev Build.World := Top.World fun π => @Build.Routines π B

/-- The functions that are proved separately from their callers. -/
def Build.Apart (P : Program) : Prop := Program.Extends P C.plain ∧ ∀ g, Like (@messageState Spec.Keccak.real B.T 0).sig g →
  Steadily P World.X World.Λ "message_state" fun w : B.World => { @messageState w.π B.T 0 with sig := g }

variable {B}

theorem Common.restack {X Λ f} {c : Common} {s : Nat} (h : Obeys X f (c.meaning s) ∧ Shows Λ f (c.meaning s)) :
    Obeys X f (c.meaning 0) ∧ Shows Λ f (c.meaning 0) := by cases c <;> exact h

theorem ownOf_ok {X Λ f n tag c s} (hn : n ∈ [44, 65, 87]) (e : ownOf n tag = some c) (h : Obeys X f (c.meaning B.T s) ∧ Shows Λ f (c.meaning B.T s)) :
    Obeys X f (B.table n tag) ∧ Shows Λ f (B.table n tag) := by
  unfold ownOf at e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  split at e <;> cases e <;> rcases hn with rfl | rfl | rfl <;> exact h

omit [Perm] in
theorem Build.env_ok {n P globs g used hints q} (hn : n ∈ [44, 65, 87]) (hg : globsOf P.data 0 = globs) (h : B.admits n P used = true) (ap : B.Apart P) :
    (envOf globs g used (B.sigOf n) strict hints).All P World.X World.Λ (fun w : B.World => @Build.table w.π B n) q where
  globs _ _ e := hg ▸ e
  sig w _ _ t _ := @Build.sig_eq w.π B n t ▸ ⟨rfl, rfl⟩
  called f l tag e := by
    have := List.all_eq_true.1 h _ (pickIn_mem e)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at this
    obtain ⟨nm, st⟩ := this
    have sz : (setOf n).τ ≤ 64 ∧ (setOf n).k ≤ 8 ∧ (setOf n).ω ≤ 255 := by clear * - hn; revert n; decide
    change if strict tag = true then _ else _
    by_cases s : strict tag = true
    · rw [ite_eq_left s]
      have c {μ : B.World → Meaning} (k : Steadily P World.X World.Λ f μ) :
          (∀ w : B.World, Serves P w.X w.Λ f (μ w)) ∧ (q → Steadily P World.X World.Λ f μ) := ⟨k.serves, fun _ => k⟩
      unfold strict at s
      split at s <;> first | cases s | skip
      all_goals
        obtain rfl := of_decide_eq_true nm
        refine ⟨fun _ _ => id, fun g l _ => And.imp_right (fun s x => .inl (s x)) (c ?_)⟩
      · exact (C.spread_serves (Λ := fun _ _ _ => []) ap.1 sz.1 g l).2.alone
      · exact (C.pack_serves (Λ := fun _ _ _ => []) ap.1 sz.2.1 sz.2.2 g l).2.alone
      · exact (C.unpack_serves (Λ := fun _ _ _ => []) ap.1 sz.2.1 sz.2.2 g l).2.alone
      · exact ap.2 g l
    rw [ite_eq_right s]
    refine ⟨(st.resolve_left s).1, fun ⟨π, X, Λ, k⟩ => ?_⟩
    suffices o : Obeys X f (B.table n tag) ∧ Shows Λ f (B.table n tag) from ⟨o.1, B.sig_eq n tag ▸ (st.resolve_left s).2, fun _ => o.2⟩
    unfold Build.named at nm
    split at nm
    · obtain ⟨x, hx, e⟩ := (Option.any_eq_true ..).1 nm
      obtain rfl := of_decide_eq_true e
      change Obeys X _ (Common.meaning 0 (B.commons.getD _ _).2.1) ∧ Shows Λ _ (Common.meaning 0 (B.commons.getD _ _).2.1)
      rw [List.getD_eq_getElem?_getD, hx]
      exact Common.restack (k _ _ (.pool (List.mem_of_getElem? hx)))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at nm
      exact nm.1.1.1 ▸ k _ _ (.wipe nm.1.1.2 nm.1.2 nm.2)
    · exact of_decide_eq_true nm ▸ k _ _ .memcmp
    · exact of_decide_eq_true nm ▸ k _ _ .spoil
    · obtain rfl := of_decide_eq_true nm
      have := k _ _ .verify
      exact this
    iterate 4 exact (s rfl).elim
    obtain ⟨c, hc, e⟩ := (Option.any_eq_true ..).1 nm
    obtain ⟨x, hx, e⟩ := List.any_eq_true.1 e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ownOf_ok hn hc (k _ _ (.own hx))

end PQ.Dsa
