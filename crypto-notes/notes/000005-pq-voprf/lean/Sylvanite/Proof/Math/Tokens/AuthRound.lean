import Sylvanite.Proof.Math.Tokens.AuthModel
import Sylvanite.Proof.Math.Tokens.Chars
import Sylvanite.Proof.Math.Tokens.Message
/-! The header readers read back what the writers write. -/
namespace Sylvanite.Tok
open Auth

theorem plain_of_safe {s : Bytes} (h : ∀ c ∈ s, Safe c) : Plain s := fun c hc => by
  obtain ⟨a, -, b, d, e⟩ := h c hc
  refine ⟨b, d, e, ?_, ?_⟩ <;> (rintro rfl; simp at a)

instance (n : Bytes) : Decidable (IsParam n) := by unfold IsParam Plain; infer_instance

theorem paramText_eq (n : String) (v : Bytes) : paramText n v = more [(ascii n, v)] := by
  simp [paramText, more, quoted, show ascii ", " = [44#8, 32#8] by decide, show ascii "=\"" = [61#8, 34#8] by decide,
    show ascii "\"" = [34#8] by decide]

theorem more_append (a b) : more (a ++ b) = more a ++ more b := List.flatMap_append

def extParams (e : Bytes) : List (Bytes × Bytes) := if e = [] then [] else [(ascii "extensions", b64 e)]

theorem extText_eq (e : Bytes) : extText e = more (extParams e) := by
  unfold extText extParams; split_ifs
  · rfl
  · exact paramText_eq _ _

theorem extParams_ok (e : Bytes) : ∀ x ∈ extParams e, IsParam x.1 ∧ Plain x.2 := by
  unfold extParams; split_ifs
  · nofun
  · simpa using ⟨by decide, plain_of_safe (safe_b64 _)⟩

def extSlot (e : Bytes) : Slot := if e = [] then .absent else .one (b64 e)

theorem set_ext (a b c d : Slot) (e : Bytes) :
    (extParams e).foldl (fun p x => p.set x.1 x.2) (⟨a, b, c, .absent, d⟩ : Params) = ⟨a, b, c, extSlot e, d⟩ := by
  unfold extParams extSlot; split_ifs <;> rfl

theorem unb64_b64 (b : Bytes) : unb64 (b64 b) = some b := (decodeBy_eq_some fun _ _ _ _ h => b64_injective h).2 ⟨trivial, rfl⟩

theorem ext_extSlot {v : ℕ} {e : Bytes} (h : ExtOk v e) : (extSlot e).ext ((kind v).any (·.tagged)) = some e := by
  unfold extSlot Slot.ext
  by_cases he : e = []
  · simp [he, Slot.decoded]
  · obtain ⟨h1, k, hk, ht⟩ := h.resolve_left he
    simp [he, hk, ht, Slot.decoded, unb64_b64, h1]

theorem b64_length_le (b : Bytes) : (b64 b).length ≤ 2 * b.length + 2 := by rw [length_b64]; omega

theorem extText_length {v e} (h : ExtOk v e) : (extText e).length ≤ 600 := by
  unfold extText; split_ifs with he
  · decide
  · have := (h.resolve_left he).1.choose_spec.2.2.2
    have := b64_length_le e
    simp [paramText, ascii]; omega

theorem readCredential_headerOf {t : Token} {e : Bytes} (ht : t.WF) (hk : (kind t.kind).isSome) (he : ExtOk t.kind e) :
    readCredential (headerOf t e) = some (t, e) := by
  have h : headerOf t e = quoted (ascii "PrivateToken " ++ ascii "token") (b64 t.enc) ++ more (extParams e) := by
    rw [headerOf, extText_eq, show ascii "PrivateToken token=\"" = ascii "PrivateToken " ++ ascii "token" ++
      [61#8, 34#8] by decide, show ascii "\"" = [34#8] by decide]
    simp [quoted]
  have l : (headerOf t e).length ≤ 2 ^ 20 := by
    have := extText_length he
    have := b64_length_le t.enc
    obtain ⟨-, a, b, c, d⟩ := ht
    simp [headerOf, ascii, Token.enc, Token.input, be, a, b, c, d] at *; omega
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  have x := ext_extSlot he
  rw [readCredential, readToken, if_pos l, h, items_written (by decide) (plain_of_safe (safe_b64 _)) _ (extParams_ok e),
    show noParams.set (ascii "token") (b64 t.enc) = ⟨.absent, .absent, .absent, .absent, .one (b64 t.enc)⟩ from rfl,
    set_ext]
  simp [hk] at x
  simp [Slot.required, Slot.decoded, unb64_b64, (decodeBy_eq_some fun _ _ => Token.enc_inj).2 ⟨ht, rfl⟩, hk, x]

theorem readOffers_text {o : Offer} (ho : o.WF) (l : o.text.length ≤ 2 ^ 20) : readOffers o.text = [o] := by
  obtain ⟨c, k, a, e⟩ := o
  obtain ⟨hc, ha, he⟩ := ho
  have h : Offer.text ⟨c, k, a, e⟩ = quoted (ascii "PrivateToken " ++ ascii "challenge") (b64 c.enc) ++
      more ((k.toList.map fun k => (ascii "token-key", b64 k)) ++ (a.toList.map fun a => (ascii "max-age", decimal a)) ++
        extParams e) := by
    rw [Offer.text, extText_eq, show ascii "PrivateToken challenge=\"" = ascii "PrivateToken " ++ ascii "challenge" ++
      [61#8, 34#8] by decide, show ascii "\"" = [34#8] by decide, more_append, more_append]
    cases k <;> cases a <;> simp [quoted, paramText_eq, show more [] = [] from rfl]
  have x := ext_extSlot he
  rw [readOffers, if_pos l, h, items_written (by decide) (plain_of_safe (safe_b64 _)),
    show noParams.set (ascii "challenge") (b64 c.enc) = ⟨.one (b64 c.enc), .absent, .absent, .absent, .absent⟩ from rfl,
    List.foldl_append, show List.foldl _ _ (_ ++ _) = (⟨.one (b64 c.enc), k.elim .absent fun k => .one (b64 k),
      a.elim .absent fun a => .one (decimal a), .absent, .absent⟩ : Params) by cases k <;> cases a <;> rfl, set_ext]
  · have n : ∀ y ∈ a, parseDecimal (decimal y) = some y := fun y hy => parseDecimal_decimal (ha y hy)
    simp only at x
    cases k <;> cases a <;> simp [Params.offer, Slot.required, Slot.decoded, Slot.number, unb64_b64,
      (decodeBy_eq_some fun _ _ => Challenge.enc_inj).2 ⟨hc, rfl⟩, x, n]
  · simp only [List.forall_mem_append, List.forall_mem_map]
    exact ⟨⟨fun _ _ => ⟨by decide, plain_of_safe (safe_b64 _)⟩, fun _ _ => ⟨by decide, plain_of_safe (safe_decimal _)⟩⟩,
      extParams_ok e⟩

/-- Different tokens or extensions give different headers. -/
theorem headerOf_inj {t t' : Token} {e e' : Bytes} (ht : t.WF) (hk : (kind t.kind).isSome) (he : ExtOk t.kind e)
    (ht' : t'.WF) (hk' : (kind t'.kind).isSome) (he' : ExtOk t'.kind e') (h : headerOf t e = headerOf t' e') :
    t = t' ∧ e = e' := by
  have := readCredential_headerOf ht hk he
  rw [h, readCredential_headerOf ht' hk' he'] at this
  exact Prod.mk.inj (Option.some.inj this).symm

end Sylvanite.Tok
