import MoulinBinary.TopKeep
import Small.Keep
import MoulinBinary.Replace
import Small.TopVoid
import Small.WalkFn
/-! A binary that passes the checks carries out its program and keeps the store. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] fuel

variable {D : Data} {keeps : List (Nat × EntryInfo)} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {S : Source} {ε : Type} {code : ε → Proc}
  {bare : ε → Prop}
theorem calls_sure {c : Call} {O : Oracle} {s0 : State} {ins} (h : c.Ready s0 ins) (hd : c.durable = fun _ => true) {N : Next}
    (hN : ∀ s l s', sure c O s 1 l s' → N s 1 l s') (G) : Calls c N (fun _ _ _ _ => False) G :=
  ⟨(calls_of h hN G).1, fun _ _ _ _ _ _ d => by rw [hd] at d; cases d⟩
theorem holds_of (hL : Lowers (D.cfg vec)) (hS : S.Ok) (h : D.Ok vec S) (he : ∀ e, (key (code e).head.name, code e) ∈ S.E)
    (hk : ∀ e, D.keepOk keeps (code e) = true) (ho : ∀ e, onStore true (code e).body = true)
    (hb : ∀ e, D.endsOk vec (code e) = true ∨ bare e) :
    InPlace (D.keeping keeps code) code bare fun e => D.held keeps vec S (code e) := by
  have fit : ∀ {e ins O} {c : Call} {s u}, c.Ready s ins → Ev.fault ∉ trace O (code e) ins → noLeak u = marks O (code e) ins →
      Lengths (ins.getD 0 []).length (ins.getD 1 []).length u := fun {e ins O c s u} r n k => by
    have l := lens_six r (hS.entry _ (he e)).2.1 n
    rw [r.lens.1, List.length_map] at l
    match ins, l with
    | a :: b :: l, _ => exact (trace_fit O (ho e) a b l).congr k
  have ideal : ∀ e P ins junk s O, let c := (D.keeping keeps code).call code e P ins (fun _ => true) junk true
      c.Ready s ins → (bare e → ins.take 2 = [[], []]) → Ev.fault ∉ trace O (code e) ins →
      ∃ u, (D.keeping keeps code).kept code e P ins junk true O s = u ++ [.leak c.swept] ∧
        ((D.held keeps vec S (code e) P c.lens).feed (trace O (code e) ins)).1 = u ++ [.leak c.swept] ∧ noLeak u = marks O (code e) ins := by
    intro e P ins junk s O c hR z hn
    obtain ⟨n, u, m, h0, h1, h2, h3, h4, h5⟩ := entire_kept (c := c) hL walks hS h (he e) (hk e) ⟨rfl, rfl, rfl, rfl, rfl⟩ hR O hn (ho e)
      ((hb e).imp_right z) (covers_sure hR) (calls_sure hR rfl (fun _ _ _ h => h) _) id fun f a d k i hk hi vs fp s r hr => by
        obtain ⟨rfl, k1, k2, k3⟩ := hook_at h hk hi
        exact hook_runs hR h.two rfl k1 k2 k3 _ vs fp s r hr
    obtain ⟨k, hk⟩ : ∃ k, fuel = n + (k + 1) := ⟨fuel - n - 1, by omega⟩
    refine ⟨u, ?_, h4, h5⟩
    show settle _ (c.runs O fuel s) = _
    rw [hk, runs_steps h1, runs_succ, if_pos h2, h3]
    exact settle_ends _ _ (fit hR hn h5) _
  refine ⟨D.sponge S, fun e P ins junk s O hR z => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · obtain ⟨u, a, b, d⟩ := ideal e P ins junk s O hR z hn
    exact ⟨by rw [a, noLeak_append, d]; exact List.append_nil _, a.trans b.symm⟩
  · let c := (D.keeping keeps code).call code e P ins (fun _ => true) junk true
    let c' := (D.keeping keeps code).call code e P ins (fun _ => true) junk false
    have hR' : c'.Ready s ins := { hR with }
    have k := calls_sure (c := c') (O := O) (N := lumped c' O (D.sponge S)) hR' rfl (fun _ _ _ h => .inl h) (D.failed P.code)
    obtain ⟨n, u, m, h0, h1, h2, h3, h4, h5⟩ := entire_kept (c := c) (N := lumped c' O (D.sponge S)) (F := fun _ _ _ _ => False) hL walks hS h (he e) (hk e)
      ⟨rfl, rfl, rfl, rfl, rfl⟩ hR keccakOracle hn (ho e) ((hb e).imp_right z)
      (fun s pc l s' a b _ d => .inl (covers_sure hR' s pc l s' a b nofun d)) ⟨k.1, k.2⟩ id
      fun f a d k i hk hi vs fp s r hr => sponge_runs walks hS h hR rfl rfl O _ hk hi _ vs fp s r hr
    obtain ⟨u', a, b, -⟩ := ideal e P ins junk s keccakOracle hR z hn
    obtain ⟨j, hj⟩ : ∃ k, fuel = n + (k + 1) := ⟨fuel - n - 1, by omega⟩
    suffices y : (D.keeping keeps code).kept code e P ins junk false O s = replace (D.sponge S) u ++ [.leak c.swept] from
      ⟨by rw [y, a, b.symm.trans h4, replace_last], by rw [y]; exact List.getLast?_concat ..⟩
    show settle _ (c'.runs O fuel s) = _
    obtain ⟨-, v, b1, c1⟩ := runs_lumped rfl h1 (j + 1) [] nofun
    have e3 : c'.runs O (j + 1) m = c.last m := by rw [runs_succ, if_pos (show m.ip = c'.P.back from h2)]; rfl
    rw [List.append_nil, replace, List.append_nil] at c1
    rw [hj, b1, e3, h3, ← c1, ← final_congr (marks_replace (D.sponge S) u)]
    exact settle_ends _ _ (fit hR hn ((marks_replace _ u).trans h5)) _

end Small
