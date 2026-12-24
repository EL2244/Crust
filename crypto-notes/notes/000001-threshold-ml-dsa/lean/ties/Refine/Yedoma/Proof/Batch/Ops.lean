import Refine.Yedoma.Proof.Batch.Base
import Refine.Yedoma.Proof.Pieces.Follow
import Refine.Yedoma.Proof.Pieces.Return
/-! # The calls on a run, read back as equations -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

variable {r t : X.Run}
theorem of_count {w n} (e : count w r = some (n, t)) :
    t = r ∧ ∃ P k, X.run_plan r = ok P ∧ X.plan_count P w = ok k ∧ k.val = n ∧ n < lanes := by
  obtain ⟨k, ek, hk, rfl⟩ := Pieces.of_reads e
  obtain ⟨P, eP, ek⟩ := Pieces.of_bind ek
  exact ⟨rfl, P, k, eP, ek, Pieces.of_under hk⟩
theorem of_preparers {U} (e : preparers r = some (U, t)) : t = r ∧ ∃ P p, X.run_plan r = ok P ∧ X.plan_parties P = ok p ∧ p.preparers = U := by
  obtain ⟨k, ek, hk, rfl⟩ := Pieces.of_reads e
  obtain ⟨P, eP, ek⟩ := Pieces.of_bind ek
  exact ⟨rfl, P, k, eP, ek, Option.some.inj hk⟩
omit X in
theorem of_words {s : Slice U64} {l} (e : someWords s = some l) : s.val = l ∧ l.length < lanes := by
  unfold someWords at e; split at e <;> simp_all
omit X in
theorem of_under {m} {s : Slice U32} {l} (e : someUnder m s = some l) : nats s.val = l ∧ l.length < lanes ∧ Under m l := by
  unfold someUnder at e
  split at e <;> simp only [Option.some.injEq, reduceCtorEq] at e
  next h => subst e; exact ⟨rfl, by simpa [nats] using h.1, fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h.2 y hy⟩
theorem of_knownBits {w l} (e : knownBits w r = some (l, t)) : t = r ∧ ∃ s, X.run_known_bits r w = ok s ∧ s.val = l ∧ l.length < lanes := by
  obtain ⟨s, es, hs, rfl⟩ := Pieces.of_reads e
  exact ⟨rfl, s, es, of_words hs⟩
theorem of_residues {m w l} (e : residues m w r = some (l, t)) :
    t = r ∧ ∃ s, X.run_residues r w = ok s ∧ nats s.val = l ∧ l.length < lanes ∧ Under m l := by
  obtain ⟨s, es, hs, rfl⟩ := Pieces.of_reads e
  exact ⟨rfl, s, es, of_under hs⟩
theorem of_shown {y} (e : shown r = some (y, t)) : t = r ∧ y = replies r := by cases e; exact ⟨rfl, rfl⟩
theorem of_replied {m p l} (e : (replies r).residues m p = some l) :
    ∃ s, X.run_public_residues r p = ok s ∧ nats s.val = l ∧ l.length < lanes ∧ Under m l := by
  obtain ⟨s, es, hs⟩ := Option.bind_eq_some_iff.1 e
  exact ⟨s, returns_eq_some.1 es, of_under hs⟩
theorem of_giveResidues {w} {v : alloc.vec.Vec U32} (e : giveResidues w (nats v.val) r = some ((), t)) :
    X.run_give_residues r w v = ok t := by simpa using (Pieces.of_changes e).2
theorem of_handResidues {w} {v : alloc.vec.Vec U32} (e : handResidues w (nats v.val) r = some ((), t)) :
    X.run_hand_residues r w v = ok t := by simpa using (Pieces.of_changes e).2
theorem of_givePicks {w} {v : alloc.vec.Vec U32} (e : givePicks w (nats v.val) r = some ((), t)) :
    X.run_give_picks r w v = ok t ∧ v.val.length < lanes := ⟨by simpa using (Pieces.of_changes e).2, by simpa [nats] using (Pieces.of_changes e).1.1⟩
theorem of_givePublic {w} {v : alloc.vec.Vec U64} (e : givePublic w v.val r = some ((), t)) :
    X.run_give_public r w v = ok t := by simpa using (Pieces.of_changes e).2
theorem shown_inst (r : X.Run) : Replies.of (seed_engine.run.Run.Insts.YedomaSignShown.bits r)
    (seed_engine.run.Run.Insts.YedomaSignShown.residues r) = replies r := rfl
omit X in
theorem lend {T : Type} (v : alloc.vec.Vec T) : lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ t, (back t).val = t.val ⦄ :=
  (spec_ok _).2 ⟨rfl, fun _ => rfl⟩

/-- The fields of a layout that the code holds. -/
theorem Is.fields {c : batch.Batch} {b : Mind} (h : Is c b) : b.p = .of c.layout.profile ∧ b.o = .of c.layout.order ∧
    b.layout.slots = slotsOf c.layout.slots.val ∧ b.layout.powers = c.layout.powers.val.map (columnsOf ·.val) ∧
    b.layout.gates = c.layout.gates.val.map .of ∧ b.me = c.me.val ∧ Deal.IsDealing c.layout.dealing b.d := by
  obtain ⟨-, ⟨hd, e⟩, hm, -⟩ := h.is
  exact ⟨congrArg (·.profile) e, congrArg (·.order) e, congrArg (·.slots) e, congrArg (·.powers) e, congrArg (·.gates) e, hm.symm, hd⟩

/-! ## Reads that return -/
section Reads
variable {E : Sight} {x : Seen} {α : Type}
theorem Stays.runs {s : Plays α} {post} (h : ∀ r, E.Runs r x → Stays E x s post) : Stays E x s post := fun r hr => h r hr r hr
theorem Stays.replied (S : Serves E) (h : x.stage ≠ .joined) :
    Stays E x Play.shown fun y => y.Stand x.net x.done ∧ ∃ r : X.Run, y = replies r := fun r hr =>
  ⟨_, r, rfl, hr, (S.state r x hr).2.2.2.2.2.2.2.2.2.2.2.2.2 h, r, rfl⟩
theorem Stays.counts (S : Serves E) {ring c k made w} (h : x.net.Is ring c k made w) : Stays E x (count w) (· = c) := by
  obtain ⟨y, hy, -, rfl, hc, -⟩ := h
  exact Stays.reads fun r hr => (S.points r x w y hr hy hc).1
theorem Stays.drawn (S : Serves E) (now : x.stage ≠ .joined) {c k w} (h : x.net.Is .Residue c k .drawn w) :
    Stays E x (residues q w) (Residues q c) := by
  obtain ⟨y, hy, hr, rfl, hc, -, hm⟩ := h
  refine Stays.reads fun r hr' => ?_
  obtain ⟨l, e, hl⟩ := ((S.points r x w y hr' hy hc).2 ⟨now, .inl hm⟩).1 (.inl hr)
  rw [hr] at e
  exact ⟨l, e, hl, (of_residues e).2.choose_spec.2.2.2⟩
theorem Stays.gives (S : Serves E) {ring c k w l} (h : x.net.Is ring c k .given w) (hr : ring = .Residue ∨ ring = .Short) (now : x.Until k)
    (hl : Residues (modulus ring) c l) : Stays E x (giveResidues w l) fun _ => True := by
  obtain ⟨y, hy, rfl, rfl, hc, rfl, hm⟩ := h
  exact Stays.of ((S.gives x w y hy hc).2.1 l hr hm now hl.1 hl.2)
end Reads

end Refine.Yedoma.Proof.Batch
