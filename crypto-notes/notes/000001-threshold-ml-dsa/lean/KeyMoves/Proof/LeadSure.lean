import KeyMoves.Proof.LeadCast

/-! # Steps of key runs and set-ups that pass their tests are taken -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {s : State T} {p n : ℕ} {v : Invite T} {j l : Role} {r : Run T} {K : Com T} {kind : Kind} {I : Finset ℕ}

theorem sure_invite {point} (sits : s.Sits D p (v.side j.new) j.index) (me : j ∈ v.invited) (sides : ∀ b, (v.side b).Admissible D)
    (lines : ∀ l ∈ v.invited, ((v.side l.new).line l.index).isSome) (loads : (s.place p).Loads v j.new point) : Sure (invite D s p v j.new) := by
  refine .is sits.code (.guard ⟨rfl, me, sides _, sides _, lines⟩ ?_)
  cases v with
  | setup => exact .pure _
  | rows =>
    obtain ⟨a, b⟩ := loads
    obtain ⟨G, a⟩ := Option.isSome_iff_exists.1 a
    refine .some a ?_
    split
    · exact .pure _
    · next e =>
      rw [if_neg e] at b
      obtain ⟨row, b, -⟩ := b
      rw [show _ = some row from b]
      exact .pure _
theorem sure_hear {list leaf} (live : s.Live D p n r) (step : r.step = 0) (nodup : (list.map Prod.fst).Nodup) (invited : ∀ y ∈ list, y.1 ∈ r.invite.invited)
    (me : (r.me, (p, n)) ∈ list) (leaves : ∀ y ∈ list, y.1 ∈ r.invite.peers r.me → (leaf y.1).src = y.1 ∧ (leaf y.1).dst = r.me ∧ (leaf y.1).ek = p ∧
      s.Signed D (r.invite.side y.1.new) y.1.index (.leaf r.invite y.2 (leaf y.1))) : Sure (hear D s p n list leaf) :=
  .is (live.at step) (.guard ⟨nodup, invited, me, fun y hy => leaves y (List.mem_filter.1 hy).1 (of_decide_eq_true (List.mem_filter.1 hy).2)⟩ (.pure _))
theorem sure_openCoins {a} (live : s.Live D p n r) (step : r.step = 1) (out : r.out l = some a)
    (signed : s.Signed D (r.invite.side l.new) l.index (.dispute r.invite (p, n) a)) : Sure (openCoins D s p n l) := by
  refine .is (a := r) ?_ (.some out (.guard signed (.pure _)))
  obtain ⟨K, j, sits⟩ := live.sits
  have : s.run D p n 0 = failure := by
    simp only [State.run, sits.code, live.run]
    show (guard (r.step = 0) >>= fun _ => pure r : Code T _) = _
    rw [guard, if_neg (by omega)]; rfl
  rw [this, live.at step]; rfl
theorem sure_send (live : s.Live D p n r) (step : r.step = 2) (iv : r.invite = .setup K kind I) : Sure (send D s p n) := .is (live.setup step iv) (.pure _)
theorem sure_roots {part} (live : s.Live D p n r) (step : r.step = 3) (iv : r.invite = .setup K kind I)
    (parts : ∀ g ∈ r.givers (D.forest K kind r.sets.1), (part g).stream = r.stream D g g r.me.index ∧
      (part g).keys.length = ((D.forest K kind r.sets.1).part r.sets.1 g r.me.index).length ∧ s.Wrapped D (part g) ∧ r.Hears D s 2 ⟨false, g⟩ (.part (part g))) :
    Sure (roots D s p n part) := .is (live.setup step iv) (.guard parts (.pure _))
theorem sure_accept {list} (live : s.Live D p n r) (step : r.step = 4) (iv : r.invite = .setup K kind I) (all : list.map Prod.fst = pairs r.sets.1)
    (own : ∀ l ∈ r.sets.1.erase r.me.index, r.entry D (D.forest K kind r.sets.1) l ∈ list) : Sure (accept D s p n list) :=
  .is (live.setup step iv) (.guard ⟨all, own⟩ (.pure _))
theorem sure_admit {i L heard list x} (sits : s.Sits D p K i) (setup : (s.place p).setups (suOf D K kind L heard list) = some x)
    (signed : ∀ l ∈ L, s.Signed D K l (.claim K l .accept (suOf D K kind L heard list))) : Sure (admit D s p kind L heard list) :=
  .is sits.code (.some setup (.guard signed (.pure _)))
theorem mem_pairs {L : Finset ℕ} {z : ℕ × ℕ} : z ∈ pairs L ↔ z.1 ∈ L ∧ z.2 ∈ L ∧ z.1 < z.2 := by
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, mem_rising, decide_eq_true_eq]
  exact ⟨by rintro ⟨a, h, b, ⟨u, w⟩, rfl⟩; exact ⟨h, u, w⟩, fun ⟨a, b, c⟩ => ⟨_, a, _, ⟨b, c⟩, rfl⟩⟩

end KeyMoves
