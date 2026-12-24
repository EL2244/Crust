import Sylvanite.Spec.Math.Tokens.AuthModel
import Sylvanite.Proof.Math.Tokens.Fields
import Sylvanite.Proof.Math.Tokens.JsonModel
/-! A model of the readers in auth.rs. -/
namespace Sylvanite.Tok
/-- The token in an Authorization value, whatever its type, with the parameter that holds extensions. -/
noncomputable def readToken (field : Bytes) : Option (Token × Auth.Slot) :=
  if field.length ≤ 2 ^ 20 then
    match Auth.items field with
    | [p] => p.token.required.bind fun b => (decodeBy Token.WF Token.enc b).map (·, p.extensions)
    | _ => none
  else none

/-- The token and the extensions in an Authorization value. -/
noncomputable def readCredential (field : Bytes) : Option (Token × Bytes) :=
  (readToken field).bind fun x => (kind x.1.kind).bind fun k => (x.2.ext k.tagged).map (x.1, ·)

theorem Auth.Slot.ext_ok {s : Auth.Slot} {v : ℕ} {e : Bytes} (h : s.ext ((kind v).any (·.tagged)) = some e) :
    ExtOk v e := by
  unfold Auth.Slot.ext at h
  split_ifs at h with t
  · obtain ⟨o, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases o with
    | none => exact .inl (Option.some.inj h).symm
    | some b =>
      simp only [Option.elim] at h
      split_ifs at h with hb
      obtain rfl := Option.some.inj h
      exact .inr ⟨hb, by simpa [Option.any_eq_true] using t⟩
  · exact .inl (Option.some.inj h).symm

theorem parseDecimal_lt {s : Bytes} {x : ℕ} (h : parseDecimal s = some x) : x < 2 ^ 64 := by
  unfold parseDecimal at h
  simp only at h
  split_ifs at h with c
  exact Option.some.inj h ▸ c.2.2

theorem readOffers_wf {field : Bytes} {o : Offer} (h : o ∈ readOffers field) : o.WF := by
  unfold readOffers at h
  split_ifs at h
  · obtain ⟨p, -, h⟩ := List.mem_filterMap.1 h
    simp only [Auth.Params.offer, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨b, -, c, hc, k, -, a, ha, e, he, rfl⟩ := h
    refine ⟨(decodeBy_some hc).1, fun x hx => ?_, Auth.Slot.ext_ok he⟩
    obtain rfl : a = some x := hx
    cases hm : p.maxAge <;> simp [hm, Auth.Slot.number] at ha
    exact parseDecimal_lt ha
  · cases h

end Sylvanite.Tok
