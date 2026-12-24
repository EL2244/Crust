import QuantumLedger.TreeWordToy
import QuantumLedger.MintingChain
import QuantumLedger.RowEquations
import QuantumLedger.FillerRequest
import QuantumLedger.FreeSymbol
/-!
# The statements of the ledger
Read first: toep, TagBinds, share; the definitions and events; Rng, Col; Clr; Ready, Beside, pick, Job; Free, par, enc;
star, mask, GoodPair, word, offset. Col g C: two distinct calls of the list C, with numbers in range, agree under the cut g.
-/
open Finset Classical Polynomial
namespace BindingLedger.LedgerResults
open Par
variable {W : Type} {P : Par W}

/-- The binding count: any finite field k, any L by n Toeplitz matrix on N ≥ L + n - 1 entries, any functions p and key. -/
theorem bind_fail_share_general {k R : Type} [Field k] [Fintype k] [Fintype R] {N L n : ℕ} (h : L + n ≤ N + 1) (p : R → Fin L → k)
    (key : R → Fin n → k) :
    share (fun α : Fin N → k => ¬ TagBinds p key α) ≤ Fintype.card R ^ 2 / (2 * Fintype.card k ^ L) := tag_share h p key
/-- At real widths and for any H, the share of matrices for which binding fails is at most 2^-63. -/
theorem bind_fail_share {m} (D : RealWidths.Free m) : share (fun α => ¬ (D.par α).Bind) ≤ 1 / 2 ^ 63 := RealWidths.bind_share D
/-- The form Com(m; r) = f(r) + alpha m on bits, for any f: seeds of s bits, messages of n, length 2s + n + g. -/
theorem com_binds {R : Type} [Fintype R] {N L n s g : ℕ} (hR : Fintype.card R ≤ 2 ^ s) (hL : 2 * s + n + g ≤ L)
    (h : L + n ≤ N + 1) (f : R → Fin L → ZMod 2) : share (fun α : Fin N → ZMod 2 => ¬ Binds n f α) ≤ 1 / 2 ^ g :=
  binding_bits hR hL h f
/-- At real widths Col is a collision of H on two listed strings. -/
alias col_real := RealWidths.col_real
alias enc_inj := RealWidths.enc_inj
alias enc_len := RealWidths.enc_len

/-- A relation whose word is not valid gives a collision; binding is not used. -/
theorem invalid_col {l : P.Label} {w : P.Wit} (r : Rel l.x l.q w) (h : ¬ Val l w.omega) : Col P.cut (w.calls l.x.f ++ l.calls) :=
  Par.invalid_col r h
/-- Given binding and Ref: any label, any charge, any witness. -/
theorem charge_collides (b : P.Bind) {s} {l : P.Label} {χ : P.Charge} (h : Ref s l χ) {w : P.Wit} (r : Rel l.x l.q w) :
    Col P.cut (w.calls l.x.f ++ χ.calls ++ l.calls) := Par.charge_collides b h r
/-- The case without a Hit, and: a Hit is a collision on omega bytes. -/
theorem no_hit_form {l : P.Label} {w : P.Wit} (r : Rel l.x l.q w) (nh : ¬ Hit l w.omega') :
    (¬ Val l w.omega → Col id (w.calls l.x.f ++ l.calls)) ∧
    (P.Bind → ∀ χ, Ref true l χ → Col id (w.calls l.x.f ++ χ.calls ++ l.calls)) :=
  ⟨fun h => invalid_word_collides_uncut r h nh, fun b _ h => charge_collides_uncut b h r nh⟩
alias hit_collides := hit_col

section Counting
variable {V : View P} (b : P.Bind) (cl : V.Clean)
include b cl
/-- Off Clear and off False, no cm and no transaction id repeats, Sup fails, Dev shows at an astray slot, and Lost implies Miss. -/
theorem no_equal_cm_no_sup (nc : ¬ V.Clr [] []) (nf : ¬ V.Fls) :
    (V.ch.flatMap (·.f.cms)).Nodup ∧ (V.ch.map fun x => P.tid x.f.sd).Nodup ∧ (∀ c ⊆ V.named, ¬ Sup V.ch c) ∧
    (Dev V.A V.lg V.ch V.named → ∃ u ∈ V.items, ∃ z ∈ V.lg, ∃ o ∈ V.named, ∃ i, V.Astray u z i o) ∧
    (Lost V.A V.lg V.ch → Miss V.A V.lg) :=
  let ⟨_, E⟩ := View.ex b cl nc nf
  ⟨E.no_equal, E.one_m, fun _ => E.no_sup, E.dev_at, fun h => by_contra fun c => E.no_lost c h⟩
/-- Charge by charge. Dbl: one of the two named slots is flagged. -/
theorem name_dbl (nc : ¬ V.Clr [] []) (nf : ¬ V.Fls) {k k' : Fin V.items.length} {i i' o} (ho : o ∈ V.named)
    (ne : (k, i) ≠ (k', i')) (h : Shows V.items[k].1.f i o) (h' : Shows V.items[k'].1.f i' o) (s a a') :
    V.Flag s V.items[k] i o a ∨ V.Flag s V.items[k'] i' o a' :=
  let ⟨_, E⟩ := View.ex b cl nc nf
  E.dbl_at ho ne h h' s a a'
/-- Dev, Thf: the named slot; existence is not used. -/
theorem name_dev_thf (nc : ¬ V.Clr [] []) {u} (hu : u ∈ V.items) {o} (ho : o ∈ V.named) (i s) :
    (∀ z ∈ V.lg, V.Astray u z i o → ∀ a, V.Flag s u i o a) ∧
    ∀ a, ThfAt V.A V.lg a o u.1.f i → V.Flag s u i o (some a) ∨ ForgeAt V.A V.lg a o u.1.f u.2 i :=
  have X := View.clear cl ⟨.nil, .nil⟩ nc
  ⟨fun z hz h _ => by_contra fun c => h.2.2 ((X.right b hu ho h.2.1 c).logged z hz h.1), fun _ h => X.thf_at b hu ho h s⟩
/-- Frz: a coin repeats or some slot shows a name of an input, and EVERY such slot is flagged or forges. -/
theorem name_frz {J : Job P} {Rev} (nc : ¬ V.Clr (J.wide V) (J.short V)) (h : J.Frz V Rev) (s) :
    (J.Repeat V ∨ ∃ i < J.r.n, ∃ z, J.r.ins i = some z ∧ ∃ u ∈ V.items, ∃ j, Shows u.1.f j ((V.A J.b).op z)) ∧
    ∀ i < J.r.n, ∀ z, J.r.ins i = some z → ∀ u ∈ V.items, ∀ j, Shows u.1.f j ((V.A J.b).op z) →
      V.Flag s u j ((V.A J.b).op z) (some J.b) ∨ ForgeAt V.A V.lg J.b ((V.A J.b).op z) u.1.f u.2 j := View.frz_at b cl nc h s
/-- The named-slot cases above, together. -/
theorem no_double_spend (J : Job P) (Rev) (nc : ¬ V.Clr (J.wide V) (J.short V)) (nf : ¬ V.Fls) {s} (ng : ¬ V.Flagged s) :
    ¬ Dbl V.ch V.named ∧ ¬ Dev V.A V.lg V.ch V.named ∧ (V.Thf Rev → V.Forge Rev) ∧
    (J.Frz V Rev → V.Forge Rev ∨ J.Repeat V) := View.unflagged_events b cl J Rev nc nf ng
end Counting
/-- All labels of an accepted chain are sound; witnesses for all forms deny False and Flag, or collide. -/
alias labels_sound := View.Clean.sound
alias classical_step := View.witnessed
/-- The rows are sound on words (Add for vx on 51 bits, all of B, tv). -/
alias rows_iff_form := Gate.rows_iff_form
alias rows_sound := Gate.rows_sound
alias restore_approved := sweep_ok
alias restore_credited := scan_sound
alias restore_unlisted := live_unlisted

open FlatLedger.PaymentProof TapeTheorems in
/-- The free symbol. Bad sets of the stated densities; on good pairs the decoder's output is a witness read from a tuple
fixed by the oracle, and Y(g) = <alpha, Omega*> + y_0 for every F-linear Y, with Omega*, y_0 fixed by the oracle. -/
theorem free_symbol {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
    [Fintype K] [Fintype F] (Q : FlatLedger.PaymentProof.Par k B K F Inst) (half : Q.Half) (Y : F[X] →ₗ[F] F) :
    (∀ X f c, c.length < 5 → (Law.uniform Q.Chal).P (Q.Bset X f c) ≤ Q.ε c.length) ∧
    (∀ X f c, (Law.uniform Q.Chal).P (Q.Last X f c) ≤ Q.ε 5) ∧
    ∀ X f e5 e4 e3 e2 e1 ρ, Q.GoodPair X f [e5, e4, e3, e2, e1] ρ →
      (Q.Dec [e5, e4, e3, e2, e1] fun p => if p ∈ range Q.ℓ then some (f p) else none) = Q.wit (Q.star f) ∧
      Q.Rel X (Q.wit (Q.star f)) ∧ Y e1.2.g = ∑ i, e1.1.α i * Q.word Y f i + Q.offset Y f :=
  ⟨(Q.iop half).B_small, Q.last_small, fun _ _ _ _ _ _ _ _ h => Q.symbol_good half Y h⟩
/-- The same for any set of known columns; y = sum kappa_j L_j(g); the entries read; the proof's sizes. -/
alias free_symbol_CK := FlatLedger.PaymentProof.Par.symbol_CK
alias symbol_form := FlatLedger.PaymentProof.symb_map
alias layout := FlatLedger.PaymentProof.Par.word_cell
alias layout_rows := FlatLedger.PaymentProof.Par.word_rows
alias layout_at_size := FlatLedger.PaymentProof.Rows.symbol

/-- Non-vacuity. -/
alias toyA := Toy.toyA
alias toyB := Toy.toyB
/-- One form at real widths, every matrix: clean, off Clear; honest or false. -/
alias real_clean := Mint.clean
alias real_wide := Mint.wide
alias real_short := Mint.short
alias real_honest := Mint.honest
alias real_false := Mint.mints
end BindingLedger.LedgerResults
