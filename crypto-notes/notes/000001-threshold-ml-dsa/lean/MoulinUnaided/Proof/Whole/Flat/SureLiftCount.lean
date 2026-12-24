import Moulin.Proof.Engine.EndCountCost
import MoulinUnaided.Proof.Whole.Committees.ToldAboveTop
import MoulinUnaided.Proof.Whole.Flat.SurePlan
import MoulinUnaided.Proof.Whole.Kem.Lift
import MoulinUnaided.Proof.Whole.Kem.MeanBase
open Moulin.Proof MoulinUnaided.Whole.Committees.Register
noncomputable section
namespace MoulinUnaided.Whole.Real.Listed
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.KemCode (Site marks)
open MoulinUnaided.Whole.Pairwise.OnHosts (Up)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (hosts)
open _root_.Common (Layer onBelow)
open Common.Hop (calls_via calls_add calls_call)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α β : Type} (l : Places) (k : Kit G) (last : α → State G → FirmUp.Book → X Bool)

theorem taking_reads : ∃ ans, (taking (β := β) l k last).Reads (mark l k last) (marks Up.isOra) (fun _ => ()) ans id := by
  refine ⟨fun _ => fun | .inl (.take _) => pure none | .inl (.act x) => call (Sum.inl (Sum.inl x)) | .inr z => call (Sum.inl (Sum.inr z)),
    fun t x hx => ?_, fun t x n hx => ?_⟩ <;> rcases x with (b | x) | z
  · cases hx
  · cases x <;> first | rfl | cases hx
  · rfl
  · cases hx
  · cases x <;> first | exact ⟨rfl, le_rfl, fun _ => trivial⟩ | cases hx
  · exact ⟨rfl, le_rfl, fun _ => trivial⟩
theorem taking_cases (x t) : (∃ y e, x = .act (.go (y, none) e)) ∨ (taking (β := β) l k last).host (.inl x) t =
    ((Committees.Register.registering (β := β) k.base (family l k last)).host x t).via
      fun | .inl y => call (Sum.inl (Sum.inl y)) | .inr e => e.elim := by
  rcases x with b | x
  · exact .inr rfl
  cases x with
  | go y e =>
    rcases y with ⟨y, _ | z⟩
    exacts [.inl ⟨_, _, rfl⟩, .inr rfl]
  | _ => exact .inr rfl
theorem taking_steps (c : (Up (net l k last) k.N ⊕ Site) ⊕ Empty → Bool) (w : ℕ)
    (hc : ∀ y, Up.isOra y = false → (c (.inl (.inl y))).toNat ≤ w) :
    (taking (β := β) l k last).Steps (mark l k last) c (fun _ => True) w := by
  refine ⟨fun _ => trivial, ?_, fun _ _ _ => trivial⟩
  rintro (x | z) t hx -
  swap
  · exact (hx rfl).elim
  have h := (Committees.Register.taking_steps (β := β) k.base (family l k last) (Sum.elim (fun y => c (.inl (.inl y))) fun _ => false) w hc).host
    x t hx trivial
  obtain ⟨y, e, rfl⟩ | e := taking_cases (β := β) l k last x t
  · trivial
  rw [e]
  refine Law.calls_iff.1 (one_mul w ▸ calls_via (k := 1) (Law.calls_iff.2 h) ?_)
  rintro (y | e)
  exacts [calls_call _ (one_mul _).ge, e.elim]

theorem asks_reads : ∃ ans, (toAsks l k last).Reads (marks (net l k last).free) (wide l k last) (fun _ => ()) ans id := by
  refine ⟨fun _ x => (asks l k last x).via fun y => call (Sum.inl y), fun _ _ _ => rfl, fun _ x n hx => ?_⟩
  rcases x with c | _ | _
  · simp only [asks]
    split_ifs
    exacts [⟨hx, le_rfl, fun _ => trivial⟩, trivial]
  all_goals exact ⟨rfl, le_rfl, fun _ => trivial⟩
variable {l k last} {c : ExpandA.Ask (Whole l k last) → Bool} {n j w : ℕ}
theorem up_calls {γ : Type} {p : Prog _ (Asks l k last) γ} (h : Law.Calls c p n) : Law.Calls (onBelow c)
    (p.via fun y => (call (Sum.inl y) : Prog (_ ⊕ Empty) (Two (Asks l k last) Nothing) _)) n :=
  one_mul n ▸ calls_via (k := 1) h fun _ => calls_call _ (one_mul _).ge
theorem asks_first (h : Law.Calls (fun _ => true) (hosts (N := k.N) k.K call) n) (hz : ∀ z, Law.Calls c (asks l k last (.inr z)) j)
    (hn : ∀ p e, (c (.send (.inr p) e)).toNat ≤ w) (i) : Law.Calls (onBelow c) ((toAsks l k last).first i) (j * n + w) := by
  refine up_calls (calls_add ?_ fun d => ⟨hn _ _, fun _ => trivial⟩)
  have e : hosts (N := k.N) k.K (fun z => asks l k last (.inr z)) = (hosts k.K call).via fun z => asks l k last (.inr z) :=
    congrArg (Prog.draw _) (funext fun _ => Eq.symm ((Called.via_via ..).trans
      (congrArg (Prog.via · _) (funext fun _ => Pairwise.KemCode.call_via ..))))
  exact e ▸ calls_via h fun z => (mul_one j).symm ▸ hz z
theorem asks_host (hc : ∀ y e, ¬ (net l k last).free y → (c (.send (.inl y) e)).toNat ≤ w) (x) (hx : ¬ marks (net l k last).free x) (t) :
    Law.Calls (onBelow c) ((toAsks l k last).host x t) w := by
  refine Law.calls_map.2 (up_calls ?_)
  rcases x with y | z
  · simp only [asks]
    split_ifs
    exacts [⟨hc _ _ hx, fun _ => trivial⟩, trivial]
  · exact (hx rfl).elim
variable (h : Law.Calls (fun _ => true) (hosts (N := k.N) k.K call) n)
include h
theorem asks_budget (M) : (toAsks l k last).Budget (marks (net l k last).free) (onBelow (wide l k last)) (fun _ _ => 0) M n :=
  ⟨fun i => Law.spends_of_calls (asks_first (j := 1) (w := 0) h (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩)
      (fun _ _ => le_rfl) i) (by omega) fun _ _ _ => Nat.zero_le _,
    fun x t _ hx => Law.spends_of_calls (asks_host (w := 0) (fun _ _ e => (congrArg Bool.toNat (Bool.eq_false_iff.2 e)).le) x hx t)
      le_rfl fun _ _ _ => Nat.zero_le _, fun _ _ _ => trivial⟩
theorem asks_sends : (toAsks l k last).Steps (marks (net l k last).free) (onBelow (!wide l k last ·)) (fun _ => True) 1 :=
  ⟨fun i => Law.calls_iff.1 (Law.calls_mono (asks_first (j := 0) (w := 1) h (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩)
      (fun _ _ => le_rfl) i) (by omega)),
    fun x t hx _ => Law.calls_iff.1 (asks_host (fun _ _ _ => Bool.toNat_le _) x hx t), fun _ _ _ => trivial⟩
end MoulinUnaided.Whole.Real.Listed
