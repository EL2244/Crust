import MoulinMajority.Sealed.Keys.RealKem.OneKey.Proof
import MoulinMajority.StandardKem.Main
/-! # Counts for one key -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.RealKem
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup opening moves Room Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Sealed.Shape (source Single single_source pay_serve)
variable {G : Setup} {α β : Type} {K : MoulinMajority.Kem} {W : Wire G} {pick : Pick G α}
def toward (j₀ : Party G) : Wish G → ℕ | .send _ _ j => if j = j₀ then 1 else 0 | _ => 0
theorem one_list (j₀ : Party G) (s t) : ∀ l : List (Party G), l.Nodup → Pay (toward j₀) (l.mapM fun j => wish (.send s t j)) (if j₀ ∈ l then 1 else 0) fun _ => True
  | [], _ => by simpa using (Pay.ret trivial)
  | a :: l, n => by
    rw [List.mapM_cons]
    refine Pay.up (n := (if a = j₀ then 1 else 0) + ((if j₀ ∈ l then 1 else 0) + 0)) (Pay.bind (pay_wish _ le_rfl) fun _ _ =>
      Pay.bind (one_list j₀ s t l n.of_cons) fun _ _ => .ret trivial) ?_
    have := (List.nodup_cons.1 n).1
    by_cases e : a = j₀
    · subst e; simp [this]
    · simp [e, Ne.symm e]
theorem one_step (j₀ i : Party G) (q : Desk G) (x) : Pay (toward j₀) (q.step i W x) ((starts x).toNat * 1) fun _ => True := by
  have h : ∀ x : Wish G, (x matches .send ..) = false → toward j₀ x = 0 := fun x u => by cases x <;> first | rfl | cases u
  rcases x with x | ⟨p, t, s⟩ | ⟨p, p'⟩ | ⟨p, z⟩
  · cases x <;> exact .ret trivial
  · rw [Desk.step]; split
    swap; · exact .ret trivial
    refine pay_ite (fun m => ?_) fun _ => .ret trivial
    refine Pay.up (n := 0 + ((if j₀ ∈ (mates i t).sort (· ≤ ·) then 1 else 0) + 0)) (Pay.bind (pay_wish _ (h _ rfl).le) fun _ _ =>
      Pay.bind (one_list j₀ s t _ (Finset.sort_nodup ..)) fun _ _ => .ret trivial) ?_
    cases t
    · simp only [starts]; split_ifs <;> simp
    · simp [mates]
    · simp only [starts]; split_ifs <;> simp
  · exact .ret trivial
  · rw [Desk.step]; split
    swap; · exact .ret trivial
    refine Pay.up (n := 0 + 0) (Pay.bind (free_take h ..) fun r _ => ?_) (Nat.zero_le _)
    rcases r with _ | ⟨_, _, _⟩ <;> exact .ret trivial
theorem per_key (named) (win : Goal (layered W) α) (M S A) (p : Paced A M S) (j₀ : Party G) (pk) :
    Law.Calls (toKey j₀) ((solver K named W win).run A pk) (1 * S) := by
  refine run_calls (solver K named W win) (fun _ => (solver_first _).mono le_rfl fun _ _ => trivial) (fun x s => ?_) (solver_last _) p.2 pk
  cases x with
  | oracle z => exact .map _ (.ask (Sum.inr (Sum.inl z)) id (Nat.zero_le _) fun _ => trivial)
  | step i run x =>
    refine pay_ite (fun _ => Pay.map _ ?_) fun _ => .ret trivial
    rw [keyStart_step]
    refine (one_step j₀ i _ x).serve (fun y s => ?_) _
    have g := pay_served (K := K) (named := named) (w := fun x => (onBelow (toKey j₀) x).toNat) (a := 0) (d := 0) (e := 1) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => Bool.toNat_le _) i y s
    rcases y with ⟨_, y⟩ | _ | ⟨u, t, j⟩ | _ | _
    · exact g.up (by cases y <;> simp [toll, toward])
    · exact g
    · rw [Held.serve]; split
      · exact .ret trivial
      · exact .map _ (pay_ite (fun _ => .map _ fun _ _ => trivial) fun _ => .ask _ _ (by show (decide (j = j₀)).toNat ≤ if j = j₀ then 1 else 0; by_cases e : j = j₀ <;> simp [e]) fun _ => trivial)
    · exact g
    · exact g
  | _ => exact .ret trivial
theorem perKey : PerKey := fun _ _ _ _ named win M S A j pk p => Nat.one_mul S ▸ per_key named win M S A p j pk
theorem singleCounted : SingleCounted := fun G K W α named win M S A m c j ok p => by
  have o := Main.one_key_calls G K W α named win M S A m c j ok p
  refine (StandardKem.Main.step K _ _ fun y => ?_).2
  exact StandardKem.fewer (o y)
end MoulinMajority.Sealed.Keys.RealKem
