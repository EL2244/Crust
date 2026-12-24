import Cost.Proof.Nilas.Fields
import Cost.Witness.Nilas
/-! # The caps of the counted claim on Nilas admit the protocol's own requests -/
noncomputable section
set_option maxRecDepth 8000
namespace Cost.Nilas.Witness
open Classical Common _root_.Nilas Val Cost.Ladder
open ShortLived (rows)
open Data (code)

/-- Terms as the specification encodes them. -/
def Plain (τ : Terms) : Prop := τ.notBefore < 2 ^ 64 ∧ τ.notAfter < 2 ^ 64 ∧ τ.free.length ≤ 255
/-- At each row, each request on a list of up to 128 keys fits the `2^26` bits of `Steps`, with numbers of 64 bits and a message of up to `2^22`
bytes. An output with such a list, its certificate, such a message and 8,192 signatures fits `2^29` bits. -/
def Admits : Prop := ∀ r ∈ rows, ∀ T L, ∀ ℓ < 2 ^ 64, ∀ n < 2 ^ 64,
  let fits (x : Move (rowParams r T) (stock L)) := (code x).size ≤ 2 ^ 26
  (∀ C, C.Ok → fits (.offer ℓ C n)) ∧
  (∀ S ds salt sum τ, S.length ≤ 128 → (∀ j ∈ S, j ≤ 128) → ds.length ≤ 128 → Plain τ → fits (.open ℓ S ds salt sum τ)) ∧
  (fits (.commit ℓ) ∧ fits (.corrupt ℓ)) ∧ (∀ ops, ops.length ≤ 128 → fits (.finish ℓ ops) ∧ fits (.answer ℓ n ops)) ∧
  (∀ ctx M : Bytes, ctx.length ≤ 255 → M.length ≤ 2 ^ 22 → fits (.other ℓ ctx M) ∧
    ∀ salt ds sum, ds.length ≤ 128 → fits (.reveal ℓ n salt ds sum ctx M)) ∧
  ∀ o : Output (stock L), o.L.Ok → o.c.S.length ≤ 128 → (∀ j ∈ o.c.S, j ≤ 128) → Plain o.c.terms → o.c.vouches.length ≤ 128 →
    (∀ s ∈ o.c.vouches, (Sig.ct s).length ≤ 48) → o.now < 2 ^ 64 → o.ctx.length ≤ 255 → o.M.length ≤ 2 ^ 22 →
    o.sigs.length ≤ 2 ^ 13 → (∀ s ∈ o.sigs, s.ct.length ≤ 48) → (code o).size ≤ 2 ^ 29

theorem two {α β : Type} [Data α] [Data β] (x : α) (y : β) : (code (x, y)).size = (code x).size + (code y).size + 1 := rfl
theorem string {y : Bytes} {k : ℕ} (h : y.length ≤ k) : (code y).size ≤ 8 * k + 2 :=
  (sized_pack (y := y) (a := 8 * k + 2)).2 ⟨rfl, by omega⟩ |>.2
theorem admits : Admits := fun r hr T L ℓ hℓ n hn => by
  have a := size_nat hℓ; have b := size_nat hn
  have hb : r.b ≤ 16 := by revert r; unfold rows; decide
  have t (k : ℕ) (h : k < 2 ^ 4 := by decide) := size_nat h
  have salted (s : Salt) : (code s).size ≤ 258 := Small.out (α := Salt) _
  have seeds {l : List Seed} (h : l.length ≤ 128) : (code l).size ≤ 128 * (386 + 1) + 1 := size_list h fun x _ => Small.out (α := Seed) x
  refine ⟨fun C ok => ?_, fun S ds salt sum τ h1 h2 h3 h4 => ?_, ⟨?_, ?_⟩, fun ops h => ⟨?_, ?_⟩,
    fun ctx M h1 h2 => ⟨?_, fun salt ds sum h3 => ?_⟩, fun o ok h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => ?_⟩
  · have := size_committee ok; have := t 1
    show (code (1, ℓ, C, n)).size ≤ _
    unfold listBits at *; simp only [two]; omega
  · have := size_places h1 h2; have := size_digs h3; have := salted salt; have := vec_size sum
    have := size_terms (w := code τ) ⟨rfl, h4⟩; have := t 2
    show (code (2, ℓ, S, ds, salt, sum, τ)).size ≤ _
    simp only [two]; omega
  · have := t 3
    show (code (3, ℓ)).size ≤ _
    simp only [two]; omega
  · have := t 8
    show (code (8, ℓ)).size ≤ _
    simp only [two]; omega
  · have := seeds h; have := t 4
    show (code (4, ℓ, ops)).size ≤ _
    simp only [two]; omega
  · have := seeds h; have := t 6
    show (code (6, ℓ, n, ops)).size ≤ _
    simp only [two]; omega
  · have := string h1; have := string h2; have := t 7
    show (code (7, ℓ, ctx, M)).size ≤ _
    simp only [two]; omega
  · have := string h1; have := string h2; have := size_digs h3; have := salted salt; have := t 5
    have (x : Pad r.b) : (code (5, ℓ, n, salt, ds, x, ctx, M)).size ≤ 2 ^ 26 := by
      have := pad_size hb x
      simp only [two]; omega
    exact this sum
  · have := size_committee ok; have := size_places h1 h2; have := size_terms (w := code o.c.terms) ⟨rfl, h3⟩
    have := size_list h9 fun s hs => size_sig (h10 s hs)
    have := size_nat h6; have := string h7; have := string h8; have := size_mat o.c.A
    have : (code o.c.rho).size ≤ 258 := Small.out (α := Fin 32 → Fin 256) _
    have : (code o.c.t1).size ≤ 20000 := (Small.out o.c.t1).trans (by decide +kernel)
    have (v : List Sig) (h : (code v).size ≤ 128 * (40000 + 1) + 1) :
        (code (o.L, (o.c.S, o.c.rho, o.c.A, o.c.t1, o.c.terms, v), o.now, o.ctx, o.M, o.sigs)).size ≤ 2 ^ 29 := by
      unfold listBits at *; simp only [two]; omega
    exact this _ (size_list (α := Sig) h4 fun s hs => size_sig (h5 s hs))
end Cost.Nilas.Witness
