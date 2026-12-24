import Gyre.Party.Many.Witness.Moved
import Gyre.Party.Many.Witness.Counted
/-! # The approvals in a signing batch, as moves of the game -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Polynomial Function
variable {w : Cast} {wide : Bool} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {seeds : List (Fin w.p.N × Bytes)} {procs pre : List (Proc w.p Member)} {disk : List (Entry w.p Share)}
  {ap : List (Fin w.p.N × Bytes × (Rho × Vec 6 Fq) × Bytes)} {n : ℕ} {old new : Sharing} {xs : ℕ → Member}

theorem can_approve {z : Proc w.p Member} (hz : procs[n]? = some z) {name B a} (hj : z.job = .sign name B a) {ctx m : Bytes} (hc : ctx.length ≤ 255)
    (hm : m.length < 2 ^ 31) {h} (hh : (w.st seeds procs disk).stored (·.sharing) z.party name = some h) :
    ∃ r, (r, (⟨seeds, procs.set n { z with member := z.member.approve w.O ctx m }, disk, [],
        (z.party, z.record.name w.O, (h.1.held.sharing.rho, h.1.held.sharing.t), formatted ctx m) :: ap, []⟩ : w.St)) ∈
      (Env.closed.law (w.answer wide H E Ends (.approve n ctx m) ⟨seeds, procs, disk, [], ap, []⟩)).support := by
  simp only [Cast.answer, answer, machine]
  rw [if_neg (by omega)]
  erw [hz]
  simp only [Option.elim_some, hj]
  erw [hh]
  simp only [Option.elim_some, if_pos hc]
  exact ⟨pure [], of_eq (by rw [← hj])⟩
theorem play_approvals (nd : w.here₂.Nodup) {a : ℕ → Bytes × Bytes} (ha : ∀ j, (a j).1.length ≤ 255 ∧ (a j).2.length < 2 ^ 31)
    (hh : ∀ j ∈ w.here₂, ∀ procs, ∃ h, (w.st seeds procs disk).stored (·.sharing) (w.a₂ j) new.name = some h ∧ h.1.held.sharing = new) {l}
    (p : Reach w wide H E Ends l (w.st seeds (pre ++ w.here₂.map (seat (w.c₂ old) w.a₂ w.slot₂ (.sign new.name 1 1) xs)) disk))
    (L : List ℕ) (ndL : L.Nodup) (hL : L ⊆ w.here₂) :
    Reach w wide H E Ends (l ++ L.map fun j => .approve (pre.length + w.here₂.idxOf j) (a j).1 (a j).2)
      ⟨seeds, pre ++ w.here₂.map (seat (w.c₂ old) w.a₂ w.slot₂ (.sign new.name 1 1) fun j => if j ∈ L then (xs j).approve w.O (a j).1 (a j).2 else xs j),
        disk, [], (L.map fun j => (w.a₂ j, (w.c₂ old).name w.O, (new.rho, new.t), formatted (a j).1 (a j).2)).reverse, []⟩ := by
  induction L using List.reverseRecOn with
  | nil => simpa using p
  | append_singleton L i ih =>
    obtain ⟨nd', -, no⟩ := List.nodup_append.1 ndL
    have hi := hL (List.mem_append_right _ List.mem_cons_self)
    have out : i ∉ L := fun m => no i m i List.mem_cons_self rfl
    obtain ⟨y, hy, ey⟩ := hh i hi (pre ++ w.here₂.map (seat (w.c₂ old) w.a₂ w.slot₂ (.sign new.name 1 1)
      fun j => if j ∈ L then (xs j).approve w.O (a j).1 (a j).2 else xs j))
    obtain ⟨r, hr⟩ := can_approve (wide := wide) (H := H) (E := E) (Ends := Ends)
      (ap := (L.map fun j => (w.a₂ j, (w.c₂ old).name w.O, (new.rho, new.t), formatted (a j).1 (a j).2)).reverse) (seat_at hi) rfl (ha i).1 (ha i).2 hy
    erw [seat_set nd hi (Member.approve w.O (if i ∈ L then _ else _) (a i).1 (a i).2), ey] at hr
    have up : (fun j => if j ∈ L ++ [i] then (xs j).approve w.O (a j).1 (a j).2 else xs j) =
        update (fun j => if j ∈ L then (xs j).approve w.O (a j).1 (a j).2 else xs j) i ((xs i).approve w.O (a i).1 (a i).2) := funext fun j => by
      by_cases d : j = i <;> simp [d]
    rw [up]
    simpa [seat, out] using Reach.move _ (r, _) (ih nd' fun _ x => hL (List.mem_append_left _ x)) trivial hr
end Gyre.Party.Many.Witness
