import Rime.Witness.OpenForm.Run
import Rime.Witness.OpenForm.Spec
open Rime.OpenForm.Blame
noncomputable section
namespace Rime.Witness.OpenForm
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open Rime.Live (fine)
variable {ok tw : Bool} {off : Option Rule} {lie : Lie two (world ok tw)} (l : List (C ok tw)) (t : St ok tw)
  {v : Fin 256} {ks : Key} {out : List (Request two (world ok tw))} {back : List (Dig × Value two (world ok tw))}
  {u : Option Dig} {b : Option (Batch two (world ok tw))} {drawn : List Seed} {g : Bool} {k n : ℕ}
abbrev cms0 : Fin 2 → Dig := fun _ => cm0
abbrev asked (sealed : Fin 9 → Wrap 2) : Asked two := ⟨0, cms0, sealed, [], []⟩
abbrev sigs : Fin 2 → Key × Bytes × Bytes := fun _ => (0, ctxOpen, signed (tag 6 0 0) 2 (tag 9 0 0))
abbrev r1 : Request two (world ok tw) := (.offer, 0)
abbrev r2 (f : Seed) : Request two (world ok tw) := (.commit (uOf tw f) 0 S0, 0)
abbrev r3 (f : Seed) (sealed : Fin 9 → Wrap 2) : Request two (world ok tw) := (.reveal (uOf tw f) 0 cms0 sealed [] [], 0)
abbrev r4 (f : Seed) : Request two (world ok tw) := (.sign (uOf tw f) (fun _ => 0) sigs, 0)
abbrev tok (f : Seed) : Token two (world ok tw) := ⟨f, uOf tw f, 0, S0⟩
abbrev con (sealed : Fin 9 → Wrap 2) : Content two := ⟨take 64 fine, 0, tag 9 0 (bit sealed), cms0, sealed⟩
abbrev msg (ok : Bool) (v : Fin 256) (sealed : Fin 9 → Wrap 2) : Bytes :=
  if ok then signed (tag 6 0 v) 1 (tag 9 0 (bit sealed)) else []
theorem last_get {α : Type} {x : List α} {a : α} (h : x.length = k) : (x ++ [a])[k]? = some a := by simp [← h]
theorem path_take {s r w} {P : Prop} [Decidable P] (hn : back.length = n) (hj : fixed low (judge off (grp 0) 0 r.1 b w) = PMF.pure P) :
    Path off lie (.bring 0 n :: l) (st (wire v ks s out (back ++ [(echoOf r.1, w)]) (some r) u b drawn) g) t ↔ Path off lie l
      (if P then st { (wire v ks s out (back ++ [(echoOf r.1, w)]) (some r) u b drawn).keep w with opened := none } g
        else st (wire v ks s out (back ++ [(echoOf r.1, w)]) (some r) u b drawn) true) t := by
  rw [path_bring _ _ (last_get hn) hj, if_pos (show Holds off .echo (echoOf r.1 = echoOf r.1) from .inr rfl)]
  by_cases h : P <;> simp only [h, if_true, if_false]
theorem carry_offer {o r} (hk : out[k]? = some r1) :
    Path off lie (.carry 0 k yes :: l) (st (wire v ks ⟨none, o⟩ out back r u b drawn) g) t ↔
    ∃ f, Path off lie l (st (wire v ks ⟨some (f, uOf tw f), o⟩ out (back ++ [(tag 7 0 0, lie (.offer (uOf tw f)))]) r u b
      (f :: drawn)) g) t := by
  rw [path_carry _ _ hk (step_offer v ks o)]
  simp only [PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype, true_and, exists_exists_eq_and]
  rfl
theorem phase_offer {o} (hk : out.length = k) (hn : back.length = n) (h : ∀ x, lie (.offer x) = .offer x) :
    Path off lie (.ask 0 (.offer 0) :: .carry 0 k yes :: .bring 0 n :: l) (st (wire v ks ⟨none, o⟩ out back none u b drawn) g) t ↔
    ∃ f, Path off lie l (st (wire v ks ⟨some (f, uOf tw f), o⟩ (out ++ [r1]) (back ++ [(tag 7 0 0, .offer (uOf tw f))]) none
      (some (uOf tw f)) b (f :: drawn)) g) t := by
  rw [path_ask _ _ (r := r1) rfl, carry_offer _ _ (last_get hk)]
  refine exists_congr fun f => ?_
  rw [h]
  exact (path_take _ _ (r := r1) (w := .offer (uOf tw f)) (P := True) hn rfl).trans (by rw [if_pos trivial]; rfl)
theorem carry_commit {o f r} (hk : out[k]? = some (r2 f)) :
    Path off lie (.carry 0 k yes :: l) (st (wire v ks ⟨some (f, uOf tw f), o⟩ out back r u b drawn) g) t ↔
    ∃ f', Path off lie l (st (wire v ks ⟨some (f', uOf tw f'), some (tok f, none)⟩ out
      (back ++ [(tag 7 1 0, lie (.commit (cm0, 0, listOf (byte tw f), uOf tw f')))]) r u b (f' :: drawn)) g) t := by
  rw [path_carry _ _ hk (step_commit v ks f 0 o)]
  simp only [PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype, true_and, exists_exists_eq_and]
  rfl
theorem phase_commit {o f sw list} (hk : out.length = k) (hn : back.length = n)
    (h : ∀ x, lie (.commit (cm0, 0, listOf (byte tw f), x)) = .commit (cm0, sw, list, x)) :
    Path off lie (.ask 0 (.commit 0 S0) :: .carry 0 k yes :: .bring 0 n :: l)
      (st (wire v ks ⟨some (f, uOf tw f), o⟩ out back none (some (uOf tw f)) b drawn) g) t ↔
    ∃ f', Path off lie l (if Holds off .handle ((list 0).1 2 = byte tw f) then
      st (wire v ks ⟨some (f', uOf tw f'), some (tok f, none)⟩ (out ++ [r2 f]) (back ++ [(tag 7 1 0, .commit (cm0, sw, list, uOf tw f'))])
        none (some (uOf tw f')) (some ⟨uOf tw f, 0, S0, some (cm0, sw, list), none, none⟩) (f' :: drawn)) g
      else st (wire v ks ⟨some (f', uOf tw f'), some (tok f, none)⟩ (out ++ [r2 f])
        (back ++ [(tag 7 1 0, .commit (cm0, sw, list, uOf tw f'))]) (some (r2 f)) none
        (some ⟨uOf tw f, 0, S0, none, none, none⟩) (f' :: drawn)) true) t := by
  rw [path_ask _ _ (r := r2 f) rfl, carry_commit _ _ (last_get hk)]
  refine exists_congr fun f' => ?_
  rw [h]
  refine (path_take _ _ (r := r2 f) hn (judge_commit ..)).trans ?_
  simp only [tag_inj, true_and]; rfl
theorem carry_reveal {o f r sealed} (hk : out[k]? = some (r3 f sealed)) :
    Path off lie (.carry 0 k yes :: l) (st (wire v ks ⟨o, some (tok f, none)⟩ out back r u b drawn) g) t ↔
    Path off lie l (st (wire v ks ⟨o, some (tok f, some (con sealed))⟩ out
      (back ++ [(tag 7 2 (bit sealed), lie (.reveal (0, nsOf (byte tw f), ks, ctxOpen, msg ok v sealed)))]) r u b drawn) g) t := by
  rw [path_carry _ _ hk (step_reveal v ks o (tok f) cms0 sealed rfl)]
  simp only [PMF.mem_support_pure_iff, exists_eq_left]
  rfl
theorem phase_reveal {o f sw sealed sd c sig} (hk : out.length = k) (hn : back.length = n)
    (h : lie (.reveal (0, nsOf (byte tw f), ks, ctxOpen, msg ok v sealed)) = .reveal (sd, nsOf c, sig)) :
    Path off lie (.ask 0 (.reveal (asked sealed)) :: .carry 0 k yes :: .bring 0 n :: l) (st (wire v ks ⟨o, some (tok f, none)⟩
      out back none u (some ⟨uOf tw f, 0, S0, some (cm0, sw, listOf (byte tw f)), none, none⟩) drawn) g) t ↔
    Path off lie l (if Holds off .cm (sd 0 = 0) ∧ Holds off .range (∀ k, (unwrap (sw k)).isSome) ∧
        Holds off .sig (sig = (0, ctxOpen, signed (tag 6 0 0) 1 (tag 9 0 (bit sealed)))) ∧ Holds off .seed (c = byte tw f) ∧
        Holds off .nonce (∀ k ∈ audited 9 0, sw k = 0) then
      st (wire v ks ⟨o, some (tok f, some (con sealed))⟩ (out ++ [r3 f sealed]) (back ++ [(tag 7 2 (bit sealed), .reveal (sd, nsOf c, sig))])
        none u (some ⟨uOf tw f, 0, S0, some (cm0, sw, listOf (byte tw f)), some (asked sealed), some sd⟩) drawn) g
      else st (wire v ks ⟨o, some (tok f, some (con sealed))⟩ (out ++ [r3 f sealed])
        (back ++ [(tag 7 2 (bit sealed), .reveal (sd, nsOf c, sig))]) (some (r3 f sealed)) u
        (some ⟨uOf tw f, 0, S0, some (cm0, sw, listOf (byte tw f)), some (asked sealed), none⟩) drawn) true) t := by
  rw [path_ask _ _ (r := r3 f sealed) (u' := u) (b' := some ⟨uOf tw f, 0, S0, some (cm0, sw, listOf (byte tw f)),
    some (asked sealed), none⟩) (by simp [Wire.order, wire, guard]), carry_reveal _ _ (last_get hk), h]
  exact path_take _ _ (r := r3 f sealed) hn (judge_reveal off 0 _ _ _ _ _ _ _ _ sw (byte tw f) c _ _ _ sd sig)
theorem phase_sign {o f f₀ sealed w} (hk : out.length = k) (hn : back.length = n) (hf : uOf tw f₀ = uOf tw f)
    (h : lie (.sign (outs (byte tw f₀))) = .sign w) :
    Path off lie (.ask 0 (.sign (fun _ => 0) sigs) :: .carry 0 k yes :: .bring 0 n :: l)
      (st (wire 0 ks ⟨o, some (tok f₀, some (con 0))⟩ out back none u
        (some ⟨uOf tw f, 0, S0, some (cm0, 0, listOf (byte tw f)), some (asked sealed), some 0⟩) drawn) g) t ↔
    Path off lie l (if (∀ m, Per off (byte tw f) (bit sealed) m (w m)) ∧ Holds off .sum (sumTest P0 (answers w)) then
      st (wire 0 ks ⟨o, none⟩ (out ++ [r4 f]) (back ++ [(tag 7 3 0, .sign w)]) none u none drawn) g
      else st (wire 0 ks ⟨o, none⟩ (out ++ [r4 f]) (back ++ [(tag 7 3 0, .sign w)]) (some (r4 f)) u
        (some ⟨uOf tw f, 0, S0, some (cm0, 0, listOf (byte tw f)), some (asked sealed), some 0⟩) drawn) true) t := by
  obtain ⟨x, hx⟩ := step_sign (ok := ok) (tw := tw) 0 ks o f₀ (uOf tw f) 0 0 sigs rfl
  have e : bit 0 = 0 := if_pos rfl
  rw [path_ask _ _ (r := r4 f) (u' := u) (b' := some ⟨uOf tw f, 0, S0, some (cm0, 0, listOf (byte tw f)), some (asked sealed),
    some 0⟩) (by simp [Wire.order, wire]), path_carry _ _ (last_get hk) (by simpa only [tok, con, e, hf] using hx)]
  simp only [PMF.mem_support_pure_iff, exists_eq_left, Option.map_some, Value.of, h]
  exact path_take _ _ (r := r4 f) hn (judge_sign off 0 _ _ _ _ _ (byte tw f) _ sealed _ w)

def canon (v : Fin 256) (d : Dig) : OpenForm.Blame.Point two (world ok tw) :=
  if d 0 = 1 then .inl (.s (.offer (tag 6 0 v) 0 fun _ => d 2)) else if d 0 = 2 then .inl (.s (.ns (tag 6 0 v) 0 (.ofNat _ (d 1)) fun _ => d 2))
  else if d 0 = 3 then .inl (.s (.cs (tag 6 0 v) 0 (.ofNat _ (d 1)) fun _ => d 2)) else if d 0 = 4 then .inl (.s (.handle (listOf (d 2))))
  else if d 0 = 5 then .inl (.h (.publicValues pub0)) else .inl (.h (.group 0 (fun _ => d 2) (tag 5 0 0)))
theorem back_index : ∀ k : Fin 13, Fin.ofNat 13 (Fin.ofNat 256 k).val = k := by decide
theorem not_clash {s o} (hd : ∀ f ∈ drawn, ∃ c, f = fun _ => c) (ho : ∀ r ∈ out, ∀ r' ∈ out, echoOf r.1 = echoOf r'.1 → r = r') :
    ¬ Clash (τ ok tw) (st (wire v ks s out back o u b drawn) g) := by
  have key : ∀ x ∈ named (τ ok tw) (st (wire v ks s out back o u b drawn) g), ∀ d, mark x (τ ok tw x) = some d →
      (d 0 ≠ 7 ∧ x = canon v d) ∨ (d 0 = 7 ∧ ∃ r ∈ out, x = .inr (tag 6 0 v, r) ∧ d = echoOf r.1) := by
    have hr : ∀ c, ∀ x ∈ ofRec (τ ok tw) (p0, rec0 c), ∀ d, mark x (τ ok tw x) = some d → d 0 ≠ 7 ∧ x = canon v d := by
      intro c x hx d e
      rcases List.mem_pair.1 hx with rfl | rfl <;> obtain rfl := Option.some.inj e <;> exact ⟨(fun h => by cases h), rfl⟩
    intro x hx d e
    simp only [named, st, wire, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
      List.mem_map, List.mem_flatMap] at hx
    rcases hx with hx | (hx | ⟨r, hr', rfl⟩) | ⟨f, hf, hx⟩
    · exact .inl (hr _ x hx d e)
    · exact .inl (hr _ x hx d e)
    · obtain rfl := Option.some.inj e
      exact .inr ⟨by rcases r with ⟨_ | _ | _ | _, _⟩ <;> rfl, r, hr', rfl, rfl⟩
    · obtain ⟨c, rfl⟩ := hd f hf
      simp only [ofOffer, List.cons_append, List.mem_cons, List.mem_append, List.mem_ofFn] at hx
      refine .inl ?_
      rcases hx with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> obtain rfl := Option.some.inj e
      · exact ⟨(fun h => by cases h), rfl⟩
      · exact ⟨(fun h => by cases h), rfl⟩
      · exact ⟨(fun h => by cases h), congrArg (fun j => (.inl (.s (.ns _ _ j _)) : OpenForm.Blame.Point two (world ok tw))) (back_index j).symm⟩
      · exact ⟨(fun h => by cases h), congrArg (fun j => (.inl (.s (.cs _ _ j _)) : OpenForm.Blame.Point two (world ok tw))) (back_index j).symm⟩
  rintro ⟨x, hx, y, hy, ne, d, ex, ey⟩
  rcases key x hx d ex with ⟨h, rfl⟩ | ⟨h, r, hr, rfl, e⟩ <;> rcases key y hy d ey with ⟨h', rfl⟩ | ⟨h', r', hr', rfl, e'⟩
  exacts [ne rfl, h h', h' h, ne (by rw [ho r hr r' hr' (e.symm.trans e')])]
theorem clean {out : List (Request two (world ok false))} {s back o b} (hd : ∀ f ∈ drawn, ∃ c, f = fun _ => c) (hn : drawn.Nodup)
    (ho : ∀ r ∈ out, ∀ r' ∈ out, echoOf r.1 = echoOf r'.1 → r = r') :
    Clean (τ ok false) (st (wire v ks s out back o u b drawn) g) := by
  refine ⟨not_clash hd ho, fun ⟨x, hx, h⟩ => ?_, fun ⟨x, hx, f, _, f', _, h, h'⟩ => ?_⟩ <;> obtain rfl := List.mem_singleton.1 hx
  · exact h hn
  · exact h (tag_inj.2 ⟨rfl, rfl, congrFun (congrArg Prod.fst (congrFun h' 0)) 0⟩)
end Rime.Witness.OpenForm
