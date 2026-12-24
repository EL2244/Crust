import QuantumLedger.MeasuredViewCases
import QuantumLedger.MainLemmas
/-! # The key on the flat ledger: validity of keys, the six events, and planted outputs -/
set_option linter.deprecated false
namespace BindingLedger.LedgerResults
section KeyPart
open FlatLedger FlatLedger.Par
variable {W : Type} {P : FlatLedger.Par W}
/-- The key of a witness in range is valid, or two calls of witness and Z, in range, have one UNCUT output. -/
theorem witness_key_valid {S : Key.KeyCall P} {G : Fm P} {u : Key.Label S} (s : u.Sound G) {w ky} (r : FlatLedger.Par.Rel u.x u.q w)
    (g : w.Rng u.x.f) (c : Key.KeyClause u w ky) : Key.ValidKey u ky ∨ Key.Col G id (w.calls u.x.f ++ u.calls) :=
  or_iff_not_imp_left.mpr (Key.W_col s r g c)
/-- A valid key comes from a witness in range. -/
theorem valid_key_witness {S : Key.KeyCall P} {G : Fm P} {u : Key.Label S} (s : u.Sound G) {ky} (h : Key.ValidKey u ky) :
    ∃ w, FlatLedger.Par.Rel u.x u.q w ∧ w.Rng u.x.f ∧ Key.KeyClause u w ky := Key.valid_key_gives_rel s h
/-- valid_key_witness chained with uncut_cases gives the cases of a key; labels of a chain are sound. -/
alias key_cases := Key.KV.cases
alias key_opens := Key.KV.opens_exist
alias key_sound := Key.KV.sound
/-- A key yields one sw, and validity reads only sw and sigma. -/
alias key_yields := Key.yields
alias key_reads := Key.Rel0.congr
/-- Among calls in range: an uncut collision (X1), X2, a collision on the short calls, or the six events reduce. -/
theorem uncut_cases (G : Fm P) {V : View P} {ws : List P.Wit} (cl : V.Clean) (rg : V.Rng G) (hw : V.WitsR ws) (J : Job P)
    (Rev : ℕ → Prop) : ¬ TapeTheorems.NoColl P.h (G.only (V.all ws ++ J.wide V)) ∨ Key.X2 V ws (G.only (V.all ws ++ J.wide V)) ∨
    ¬ TapeTheorems.NoColl (fun c => P.bits (P.h c)) (G.only (V.short ++ J.short V)) ∨
    ((∀ c ⊆ V.named, ¬ Sup V.ch c) ∧ ¬ Dbl V.ch V.named ∧ ¬ Dev V.A V.lg V.ch V.named ∧
      (Lost V.A V.lg V.ch → Miss V.A V.lg) ∧ (V.Thf Rev → V.Forge Rev) ∧ (J.Frz V Rev → V.Forge Rev ∨ J.Repeat V)) := by
  by_contra c
  simp only [not_or, not_not] at c
  exact c.2.2.2 (Key.six cl rg hw J Rev c.1 c.2.1 c.2.2.1)
end KeyPart
open Par
variable {W : Type} {P : Par W} {x : P.Stmt} {q : P.Ports} {w : P.Wit} (r : Rel x q w) {i d : ℕ} (hi : i < x.f.sd.n)
  (hd : d ≤ (P.pb x.f.l).toNat)
include r hi hd
/-- The witness lists a call under nf or dm with output y^d_i, so a planted y collides. -/
theorem plant_y : w.ycall i (P.ix x.f.l + d) ∈ w.calls x.f ∧ q.y d i = P.h (w.ycall i (P.ix x.f.l + d)) := by
  have ys := (List.append_subset.mp (inSub (List.Subset.refl (w.calls x.f)) hi)).1
  rcases Nat.eq_zero_or_pos d with rfl | c
  · exact ⟨ys (by simp), r.y0 _ hi⟩
  · cases hp : P.pb x.f.l with
    | false => simp [hp] at hd; omega
    | true =>
      obtain rfl : d = 1 := by simp [hp] at hd; omega
      exact ⟨ys (by simp), (r.y1 _ hi).trans (if_pos hp)⟩
/-- For a note that starts at ak, the witness lists a call under ak with this output, or collides. -/
theorem plant_ak (b : P.Bind) (Ω : P.Omega') {f} (y : q.y d i = P.yf (Ω.nk i) (Ω.rcm i) (P.cut (P.h (Ω.call i))) f)
    (nc : NC P (.nf (P.kx (Ω.nk i) (Ω.rcm i) (P.cut (P.h (Ω.call i)))) (P.cut (P.h (Ω.call i))) f :: Ω.call i :: w.calls x.f)) :
    ∃ bl kd, Call.ak bl kd ∈ w.calls x.f ∧ P.h (.ak bl kd) = Ω.ak i := by
  obtain ⟨m, e⟩ := plant_y r hi hd
  have c := nc.full (by simp [m]) (by simp) (e.symm.trans y)
  unfold Wit.ycall at c
  split_ifs at c with hr
  have s := opSub (List.Subset.refl (w.calls x.f)) hi hr
  simp only [Opening.calls, List.cons_subset] at s
  have eo := (ccall_inj (nc _ (by simp [s.2.1]) (Ω.call i) (by simp) (Call.nf.inj c).2.1)).1
  have rc : P.rcs (w.op i).rcm = P.rcs (Ω.rcm i) := congrArg Prod.fst (b _ _ _ (congrArg (·.ow.1) eo))
  have ea := congrArg (fun z : P.Op => P.wxor z.ow.2.1 (P.pa (P.rcs (Ω.rcm i))).1) eo
  simp only [Opening.op, mkOw, rc, P.wxor_cancel] at ea
  exact ⟨_, _, s.1, ea⟩
end BindingLedger.LedgerResults
