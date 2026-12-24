import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ActsLawWire
import MoulinMajority.Adaptive.OnBytes.Proof.ByteReduced
import MoulinMajority.Adaptive.Counted.Proof.Law
/-! # The stored steps over the book have the distribution of the simulator -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code
open Classical Shared.Games Moulin.Proof Common MoulinMajority.Counted.Programs.Mask
open Adaptive.Stored (Par Book begun grown run_plain par_answer serve_up up)
variable {G : Setup} {Q Q' T α σ τ : Type} {R : Q → Type} {R' : Q' → Type}

namespace Mask
/-- A program that does not read what the mask hides runs alike over a host and over its masked twin. -/
theorem par_blind {S : Ghost R T} {E : σ → τ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (g : τ → T) (u : ∀ x s t, E s t →
      Par (fun a b => b.1 = S.mask (g t) x a.1 ∧ E a.2 b.2 ∧ S.step x (g t) a.1 (g b.2)) (h x s) (h' x t))
    {p : Prog Q R α} {P s t} (b : Blind S p (g t) P) (e : E s t) : Par (fun a b => a.1 = b.1 ∧ E a.2 b.2) (p.serve h s) (p.serve h' t) := by
  induction p generalizing s t with
  | ret a => exact .ret ⟨rfl, e⟩
  | draw q f ih => exact .draw q fun c => ih c (b c) e
  | ask x f ih => exact (u x s t e).bind fun y y' r => by rw [r.1, b.2.1]; exact ih y.1 (b.2.2 _ _ r.2.2) r.2.1
theorem masked_eq (x : Act G) (z : Stand G) (y : x.Reply) : Stored.masked x z y = (acts G).mask (begun z) x y := by
  rcases x with (_ | _ | c | _ | _) | _ <;> try rfl
  cases y <;> try rfl
  refine congrArg (Response.disclosed · _) (funext fun j => if_congr ?_ rfl rfl)
  rw [begun, List.getElem?_map]
  cases z.w.runs[c]? <;> simp
theorem grown_step {x : Act G} (h : x ≠ .move .look) (l : Begun G) (y : x.Reply) : (acts G).step x l y (grown l x y) := by
  rcases x with (_ | _ | c | _ | _) | _ <;> try rfl
  · cases y <;> first | exact .inl rfl | exact .inr ⟨rfl, nofun⟩
  · exact absurd rfl h
end Mask
open Mask

theorem actsLaw (k : Kit G) : Stored.ActsLaw k := fun all B hG => by
  have blind := relay_run (k := k) fun i => vault_run true (wire_run (k := k) B i)
  rw [← Byte.reduced_eq] at blind
  generalize reduced (k := k) B = A at blind ⊢
  let h' (x : Act G) (z) := (fun r => (Stored.masked x z r.1, r.2)) <$> Adaptive.Stored.answer x z
  let last (o) (z : Stand G) : OverIdeal Box.Output := if z.Counts o then (letI := Bad.of z.fallen; Sim.last o z.s) else pure ⟨none, []⟩
  have e₁ := run_plain (fun _ => pure ()) (.init, ⟨[], []⟩) (Sim.answer ∅) (fun o z => last (trim all o) z.1) A
  have e₂ := (run_plain (fun _ => pure ()) ⟨[], fun _ => none⟩ Book.answer (fun o _ => pure o) ((Stored.acts G all).run A)).trans
    (congrArg (fun p => Prog.serve _ p _ >>= _) (run_plain (fun _ => pure ()) Stand.init h' (fun o z => up (last (trim all o) z)) A))
  refine .of_eq (e₁.trans (Eq.trans ?_ ((Hop.run_comp ..).trans e₂).symm))
  simp only [serve_seq, serve_serve_pair, serve_up, bind_map_left, LawfulMonad.bind_assoc, bind_pure]
  refine ((par_blind (E := fun s t => s.1 = t.1 ∧ Adaptive.Stored.Good t.1 s.2 t.2) (fun t => begun t.1) ?_ blind ?_).bind fun a b r => ?_).eq
  · rintro x ⟨z, n⟩ ⟨_, b⟩ ⟨rfl, ok⟩
    simp only [h', serve_map, Functor.map_map]
    by_cases e : x = .move .look
    · subst e
      exact .ret ⟨rfl, ⟨rfl, ok⟩, (List.length_map _).symm, rfl⟩
    rw [← bind_pure (Sim.answer ..), ← bind_pure_comp]
    refine (par_answer hG x ok).bind ?_
    rintro ⟨y, z', n'⟩ ⟨_, b'⟩ ⟨rfl, f, e', ok'⟩
    exact .ret ⟨masked_eq .., ⟨rfl, f, (show begun z' = _ from e') ▸ ok'⟩, (show begun z' = _ from e') ▸ grown_step e _ y⟩
  · exact ⟨rfl, ⟨List.nodup_nil, rfl, nofun, fun _ => rfl, rfl, nofun⟩, nofun⟩
  · rw [r.1, r.2.1]
    simpa using Par.maps (R := Eq) (f := id) (g := id) _ fun _ => rfl
end MoulinMajority.Adaptive.OnBytes.Code
