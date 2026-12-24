import Sylvanite.Witness.CountOnce
import Sylvanite.Witness.PaidTools
/-! The careful client pays for its last queries; the cost of its calls. -/
namespace Sylvanite.Witness.Twice
open Final Final.Model Final.Scheme
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R}
  {parse : Q → Option (Bytes × Bytes × Bytes)} {S S' : Scheme Q R Leak} {t : Bytes}

theorem paid_send (Y : Tidy parse S' t S.nOut) {o : Bytes × S'.St} (hs : Y.Under o.2) (xs) {g : Spent}
    (hn : (0, t, S.reqId o.1) ∉ g.1.seen) (hg : g.2 t ≤ g.1.cnt 0 t * S.nOut) :
    Tr (paidPre (M := M) S parse) (paidStep S parse) (fun p g' => p.isSome →
      g'.1.seen = (0, t, S.reqId o.1) :: g.1.seen ∧ g'.2 t ≤ g'.1.cnt 0 t * S.nOut)
      (send S' M t o xs) g := by
  refine (paid_call _ _).bind ?_
  rintro ⟨l, _ | resp⟩ _ rfl; · exact nofun
  have e : S.note g.1 (.eval 0 t o.1) (l, some resp) = g.1.answer (0, t, S.reqId o.1) := rfl
  have c : (g.1.answer (0, t, S.reqId o.1)).cnt 0 t = g.1.cnt 0 t + 1 := by simp [Book.answer, hn]
  have k : g.2 t + S.nOut ≤ (g.1.answer (0, t, S.reqId o.1)).cnt 0 t * S.nOut := by
    rw [c, Nat.succ_mul]; omega
  refine (paid_alone_spend (Y.finalize ..) (Y.tagged _ _ hs) (any_always _) (.inr k)).bind ?_
  rintro ⟨⟨_, _ | ys⟩, _⟩ g' ⟨-, a, b⟩; · exact nofun
  exact fun _ => ⟨by rw [a, e]; simp [Book.answer, hn], a ▸ b.trans k⟩

theorem paid_careful (Y : Tidy parse S' t S.nOut) (xs xs' k) :
    Paid S parse (careful S' M S.reqId t xs xs' k) := by
  refine (paid_call _ _).bind ?_
  rintro ⟨l, _ | ⟨pk, ref⟩⟩ _ rfl; · trivial
  refine (paid_alone_quiet (Y.validate ..) (any_always _)).bind ?_
  rintro ⟨_, _ | ck⟩ _ ⟨-, rfl⟩; · trivial
  refine (paid_alone_quiet (Y.blind ..) (Y.state ..)).bind ?_
  rintro ⟨_, _ | o⟩ _ ⟨hs, rfl⟩; · trivial
  refine (paid_alone_quiet (Y.blind ..) (Y.state ..)).bind ?_
  rintro ⟨_, _ | o'⟩ _ ⟨hs', rfl⟩; · trivial
  dsimp only
  split_ifs with e; · trivial
  refine (paid_send Y (hs _ rfl) xs (by simp [note]) (by simp)).bind ?_
  rintro (_ | p) g h; · trivial
  obtain ⟨a, b⟩ := h rfl
  refine (paid_send Y (hs' _ rfl) xs' (by simp [a, note, Ne.symm e]) b).bind ?_
  rintro (_ | p') _ - <;> trivial

theorem send_cost {v : (M.E ⊕ Q) ⊕ Srv → ℕ} {f e : ℕ}
    (hf : ∀ st r, (alone (hon (S.finalize st r)) : M.Adv Srv (Srv.Ans Leak) _).Cost v f)
    (he : ∀ r, v (.inr (.eval 0 t r)) ≤ e) (o xs) : (send S M t o xs).Cost v (e + f) := by
  refine .bind ((Cost.ask _).mono (he _)) fun ⟨_, a⟩ => ?_
  cases a; · exact .pure _ _
  refine .bind' (m := 0) (hf ..) (fun ⟨⟨_, a⟩, _⟩ => ?_) le_rfl
  cases a <;> exact .pure _ _

/-- One key, one validation, two calls of Blind, two requests and two calls of Finalize. -/
theorem careful_cost {v : (M.E ⊕ Q) ⊕ Srv → ℕ} {a b f e : ℕ}
    (ha : ∀ pk r, (alone (hon (S.validate pk r)) : M.Adv Srv (Srv.Ans Leak) _).Cost v a)
    (hb : ∀ ck xs, (alone (hon (S.blind ck t xs)) : M.Adv Srv (Srv.Ans Leak) _).Cost v b)
    (hf : ∀ st r, (alone (hon (S.finalize st r)) : M.Adv Srv (Srv.Ans Leak) _).Cost v f)
    (he : ∀ r, v (.inr (.eval 0 t r)) ≤ e) (ident xs xs' k) :
    (careful S M ident t xs xs' k).Cost v (v (.inr (.key none)) + (a + (b + (b + (e + f + (e + f)))))) := by
  refine .bind (Cost.ask _) fun ⟨_, o⟩ => ?_
  rcases o with _ | ⟨pk, ref⟩; · exact .pure _ _
  refine .bind (ha ..) fun ⟨_, o⟩ => ?_
  cases o; · exact .pure _ _
  refine .bind (hb ..) fun ⟨_, o⟩ => ?_
  cases o; · exact .pure _ _
  refine .bind (hb ..) fun ⟨_, o⟩ => ?_
  cases o; · exact .pure _ _
  dsimp only
  split_ifs; · exact .pure _ _
  refine .bind (send_cost hf he ..) fun o => ?_
  cases o; · exact .pure _ _
  refine .bind' (m := 0) (send_cost hf he ..) (fun o => ?_) le_rfl
  cases o <;> exact .pure _ _

end Sylvanite.Witness.Twice
