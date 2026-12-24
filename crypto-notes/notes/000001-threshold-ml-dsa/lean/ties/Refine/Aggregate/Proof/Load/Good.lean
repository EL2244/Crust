import Refine.Aggregate.Proof.Load.ChkSys
import Rust.AggregateVerify.Funs.TableTerms
open Refine.Aggregate.Packed aggregate_verify.table
namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify

structure Good (t : terms.Terms 4#usize) : Prop where
  stacked : (absTerms t).Stacked
  typed : ∀ x ∈ t.terms.val, ∃ d ∈ t.types.val[x.ty.val]?, ∃ p ∈ t.templates.val[x.tpl.val]?, p.rb.val = d.rb.val
  terms : t.terms.val.length ≤ 2 ^ 22
  tpls : t.templates.val.length ≤ 2 ^ 22

def FormSpec : Prop := ∀ t : terms.Terms 4#usize, terms.Terms.check_form t ⦃ r => r = .Ok () → Good t ⦄

theorem good_of_formed {t : terms.Terms 4#usize} (h : (Chk.printed t).formed = true) (h1 : t.terms.val.length ≤ 2 ^ 22)
    (h2 : t.templates.val.length ≤ 2 ^ 22) : Good t := by
  refine ⟨Chk.toLst_printed t ▸ formed_stacked h, fun x hx => ?_, h1, h2⟩
  obtain ⟨d, p, hd, hp, e, -⟩ := formed_term h (List.mem_map_of_mem (f := fun x : terms.Term 4#usize =>
    (⟨x.ty.val, x.tpl.val, x.run.r0.val, x.run.sr.val, x.run.c0.val, x.run.sc.val, x.run.len.val, Chk.limbsOf x.coef⟩ :
      RTerm)) hx)
  simp only [Chk.printed, List.getElem?_map, Option.map_eq_some_iff] at hd hp
  obtain ⟨d', hd', rfl⟩ := hd
  obtain ⟨p', hp', rfl⟩ := hp
  exact ⟨d', hd', p', hp', e⟩

end Refine.Aggregate.Load
