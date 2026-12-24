import MoulinMajority.Witness.Bytes.RunKeysMoves
open Common.Hop MoulinMajority.Approvals MoulinMajority.ByteMove.Wit
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.Run (kit)
open MoulinMajority.Approvals (Path)
variable {β : Type}

def HAct (g : ByteMove.Wit.Tab kit) (q : Vault ByteMove.Run.Tri) (m : ByteMove.Run.Below) (r : q.Reply) (m' : ByteMove.Run.Below) : Prop :=
  (r, m') ∈ (fixed g (raise (handler kit q m))).support

theorem path_of_walk {g : ByteMove.Wit.Tab kit} : ∀ {p : Prog (Vault ByteMove.Run.Tri) Vault.Reply β},
    ByteMove.Run.OnBytes.Still p → ∀ {m b m'}, Walk kit g m p b m' → Approvals.Path (HAct g) p m b m'
  | .ret a, _, m, b, m', t => by
    unfold Walk at t
    have := (PMF.mem_support_pure_iff _ _).1 t
    exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  | .draw .., s, _, _, _, _ => s.elim
  | .ask q K, s, m, b, m', t => by
    unfold Walk at t
    change _ ∈ (fixed g (raise (handler kit q m >>= fun r => (K r.1).serve (handler kit) r.2))).support at t
    erw [raise_bind, fixed_bind, PMF.mem_support_bind_iff] at t
    obtain ⟨⟨r, m₁⟩, h1, h2⟩ := t
    exact ⟨r, m₁, h1, path_of_walk (s r) h2⟩

theorem walk_of_answers {g : ByteMove.Wit.Tab kit} {w w' : Wires ByteMove.Run.Tri} {m m' : ByteMove.Run.Below} {x : ByteMove ByteMove.Run.Tri}
    {y : x.Reply} (a : ByteMove.Wit.Answers kit g ((w, m.1), m.2) x y ((w', m'.1), m'.2)) :
    Walk kit g (m.1, m.2) (Wires.answer kit x w) (y, w') (m'.1, m'.2) := by
  unfold ByteMove.Wit.Answers at a
  erw [host_serve] at a
  erw [raise_map] at a
  erw [← bind_pure_comp, fixed_bind, PMF.mem_support_bind_iff] at a
  obtain ⟨⟨⟨y₁, w₁⟩, st1, st2⟩, h1, h2⟩ := a
  have e := (PMF.mem_support_pure_iff _ _).1 h2
  obtain ⟨e1, e23⟩ := Prod.mk.inj e
  obtain ⟨e2', e4⟩ := Prod.mk.inj e23
  obtain ⟨e2, e3⟩ := Prod.mk.inj e2'
  subst e1 e2
  rw [e3, e4]
  exact h1

theorem pr_path_act {g : ByteMove.Wit.Tab kit} (ht : PrZero kit g) :
    ∀ (p : Prog (Vault ByteMove.Run.Tri) Vault.Reply β) (m : ByteMove.Run.Below) (b : β) (m' : ByteMove.Run.Below),
      Approvals.Path (HAct g) p m b m' → PrGrow kit m.2 m'.2 := by
  intro p
  induction p with
  | ret a => rintro m b m' ⟨-, e⟩; rw [e]; exact pr_grow_refl kit m.2
  | draw q f ih => rintro m b m' ⟨c, u⟩; exact ih c m b m' u
  | ask x f ih =>
    rintro m b m' ⟨y, m₁, a, u⟩
    exact pr_grow_trans kit _ _ _ (pr_step kit ht a) (ih y m₁ b m' u)

theorem pr_grow_answers {g : ByteMove.Wit.Tab kit} (ht : PrZero kit g) {w w' : Wires ByteMove.Run.Tri} {m m' : ByteMove.Run.Below}
    {x : ByteMove ByteMove.Run.Tri} (px : ByteMove.Run.OnBytes.Plainly x) {y : x.Reply}
    (a : ByteMove.Wit.Answers kit g ((w, m.1), m.2) x y ((w', m'.1), m'.2)) : PrGrow kit m.2 m'.2 :=
  pr_path_act ht _ (m.1, m.2) _ (m'.1, m'.2)
    (path_of_walk (ByteMove.Run.OnBytes.still_answer kit x px w) (walk_of_answers a))

theorem not_unequal_grow {w w' : Wires ByteMove.Run.Tri} {m m' : ByteMove.Run.Below} (hk : KInv w m)
    (gr : PrGrow kit m.2 m'.2) (er : w'.stored = w.stored) : ¬ ByteMove.Unequal w' m'.2.1 := by
  have k' := kinv_grow hk gr
  refine not_unequal_of_kinv (w := { w' with links := [] }) ⟨k'.1, fun l ml => by simp at ml, fun x mx => ?_⟩
  rw [show ({ w' with links := [] } : Wires ByteMove.Run.Tri).stored = w.stored from er] at mx
  exact k'.2.2 x mx
end MoulinMajority.OnBytes.Witness
