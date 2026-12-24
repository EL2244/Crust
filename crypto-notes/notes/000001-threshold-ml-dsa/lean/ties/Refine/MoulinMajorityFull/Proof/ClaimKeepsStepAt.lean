import Refine.MoulinMajorityFull.Proof.LocalRulesChain
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)

theorem chain_step_at {D O E β : Type} (X : Tables) (run : D → Line → Aeneas.Std.Result (Aeneas.Std.core.result.Result O E × Line))
    (kind : Aeneas.Std.core.result.Result O E → Halt → Prop) (P : Prg β) (R : Aeneas.Std.core.result.Result O E → Line → β → Prop)
    (hkind : ∀ t e, kind t e → ∃ y, t = .Err y) (hR : ∀ t L b, R t L b → ∃ o, t = .Ok o)
    (c : Chain D) (m : Option Bytes) (k : Got → Prog Query Query.Ans (Except Halt β)) (l₀ : Line)
    (hc : upto X P.run (Line.start c.tape none) = (.waits m k, l₀)) (r : Got) (h : Host)
    (hm0 : Meets X id kind (run c.duty (Line.start (c.tape ++ [.got r]) (some h))) P (Line.start (c.tape ++ [.got r]) (some h)) R)
    (hgood : ∀ z ∈ pointsAsked X P.run (Line.start (c.tape ++ [.got r]) (some h)), Risky z → ¬ Bad X z) :
    match resume X k r h l₀.left with
    | (.waits m' _, l) => c.step run h (some r) = .ok (.waiting m', { c with tape := c.tape ++ .got r :: l.made, left := l.left }, l.host.getD h)
    | (.done (.ok b), l) => ∃ o, c.step run h (some r) = .ok (.done o, { c with tape := c.tape ++ .got r :: l.made, left := l.left }, l.host.getD h) ∧ R (.Ok o) l b
    | (.done (.error e), l) => ∃ y, c.step run h (some r) = .ok (.ended y, { c with tape := c.tape ++ .got r :: l.made, left := l.left }, l.host.getD h) ∧ kind (.Err y) e
    | (.stop, _) => True
    | (.spent, _) => True := by
  have hm := hm0
  unfold Meets at hm
  have hm := hm hgood
  rw [show (Line.start (c.tape ++ [.got r]) (some h)) = Line.start (c.tape ++ .got r :: []) (some h) from rfl,
    replay X P.run c.tape [] (some h) m k l₀ hc r, exec_upto] at hm
  have ho := upto_out X (k r) { Line.start [] (some h) with left := l₀.left } rfl
  unfold resume
  rcases hu : upto X (k r) { Line.start [] (some h) with left := l₀.left } with ⟨_ | _ | _ | _, l⟩
  · rename_i x
    rcases x with e | b
    · simp only [hu] at hm ho
      obtain ⟨t, L', hc', rfl, hr⟩ := hm
      obtain ⟨y, rfl⟩ := hkind _ _ hr
      refine ⟨y, ?_, hr⟩
      try simp only [id] at ho
      unfold Chain.step
      simp only [Option.map_some, Option.toList_some]
      erw [hc']
      simp only [Aeneas.Std.bind_tc_ok, id, List.append_assoc, List.singleton_append]
      obtain ⟨_, _, _, out, _, _⟩ := L'
      simp only at ho
      subst ho
      rfl
    · simp only [hu] at hm ho
      obtain ⟨t, L', hc', rfl, hr⟩ := hm
      obtain ⟨o, rfl⟩ := hR _ _ _ hr
      refine ⟨o, ?_, hr⟩
      try simp only [id] at ho
      unfold Chain.step
      simp only [Option.map_some, Option.toList_some]
      erw [hc']
      simp only [Aeneas.Std.bind_tc_ok, id, List.append_assoc, List.singleton_append]
      obtain ⟨_, _, _, out, _, _⟩ := L'
      simp only at ho
      subst ho
      rfl
  · simp only [hu] at hm ho
    obtain ⟨t, L', hc', rfl, _⟩ := hm (by rw [ho]; exact Option.some_ne_none _)
    try simp only [id] at ho
    unfold Chain.step
    simp only [Option.map_some, Option.toList_some]
    erw [hc']
    simp only [Aeneas.Std.bind_tc_ok, id, List.append_assoc, List.singleton_append]
    obtain ⟨_, _, _, out, _, _⟩ := L'
    simp only at ho
    subst ho
    rfl
  · trivial
  · trivial
end Refine.MoulinMajorityFull
