import Complete.Defs
import Complete.Touch
import Complete.Stmt
import OnProgram.Fips
import Signer.JoinFacts
/-! What an empty reply and what a signature of the specification mean on the final table. -/
namespace MlDsa.Complete
open Skel Skel.Dist Classical Signer Signer.Spec PPf Lang
open Problems (Y)
attribute [local irreducible] stream hash Fips.expandA rowsA Fips.matrix upTo upToO pass passO unpacked Fips.signMu Fips.verify Fips.keyGen

/-- The loop of signing under sk on the point p, and the points on which it starts. -/
noncomputable def test (rows : List (List Nat)) (sk : Bytes) (p : XQ) : Orc Bool :=
  fails (Fips.matrix rows) (unpacked 3 2 sk 128) (unpacked 13 4096 sk 1568) p.2.1
def Start (sk : Bytes) (p : XQ) : Prop := p = hpt p.2.1 ∧ p.2.1.length = 128 ∧ p.2.1.take 32 = (sk.drop 32).take 32
def Knows (rows : List (List Nat)) (sk : Bytes) (τ : Tab) : Prop := ¬ Short rows ∧ ∀ O, Over O τ → Gives O (Fips.expandA (sk.take 32)) rows
/-- The loop on some point of the table has failed. -/
def Failed (rows : List (List Nat)) (sk : Bytes) (τ : Tab) : Prop :=
  ∃ p, Start sk p ∧ look τ p ≠ none ∧ ∀ O, Over O τ → Gives O (test rows sk p) true
noncomputable def eps (L : Nat) : Rat := 1 / 2 ^ callBits + ((L + 2 ^ 16 : Nat) : Rat) / 2 ^ 240

theorem sound (ha : Accept) (hc : Call) {sk : Bytes} {τ : Tab} (h : Sound sk τ) : ∃ rows, Knows rows sk τ ∧ (∀ e ∈ τ, ¬ Start sk e.1) ∧
    ∀ L p (τ' : Tab), Start sk p → look τ' p = none → τ'.length ≤ L → yes uY (test rows sk p) τ' ≤ eps L := by
  obtain ⟨rows, a, b, c, d, e, f⟩ := h
  refine ⟨rows, ⟨a, e⟩, fun p m s => f p m s.2.1 s.2.2, fun L p τ' s n l => ?_⟩
  refine Rat.le_trans (hc _ _ _ p.2.1 τ' b (ha _ _ _ b c d) (by rw [s.2.1]; decide) (s.1 ▸ n)) (Rat.add_le_add_left.2 ?_)
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (by omega)) (inv_nonneg' (Rat.pow_nonneg (by decide)))
theorem start {sk μ rnd : Bytes} (hs : 64 ≤ sk.length) (hμ : μ.length = 64) (hr : rnd.length = 32) :
    Start sk (hpt ((sk.drop 32).take 32 ++ rnd ++ μ)) ∧
      ((sk.drop 32).take 32 ++ rnd ++ μ).drop (((sk.drop 32).take 32 ++ rnd ++ μ).length - 64) = μ := by
  have k : ((sk.drop 32).take 32).length = 32 := by rw [List.length_take, List.length_drop]; omega
  refine ⟨⟨rfl, by simp only [hpt, List.length_append, k, hμ, hr], ?_⟩, List.drop_left' (by simp only [List.length_append, k, hμ, hr])⟩
  show List.take 32 (_ ++ _ ++ _) = _
  rw [List.append_assoc, List.take_left' k]
theorem sig_ne {p : Pass} (h : p.accepts = true) (w : Sig.Encode.weight p.h ≤ Standards.Fips204.ω) : p.sig ≠ [] := by
  rw [Pass.sig, if_pos h]; exact Sig.Encode.sigEncode_ne w
/-- Under O, the test on K ‖ rnd ‖ μ tells whether the loop ends without a signature. -/
theorem gives_test {O : Oracle} {rows} {sk μ rnd : Bytes} (hs : 64 ≤ sk.length) (hμ : μ.length = 64) (hr : rnd.length = 32)
    (h : Gives O (Fips.expandA (sk.take 32)) rows) :
    Gives O (test rows sk (hpt ((sk.drop 32).take 32 ++ rnd ++ μ))) !(passesO O sk μ rnd).getLast?.any (·.accepts) := by
  unfold test fails passesO
  rw [matA_eq, ← h.unique (gives_expandA O _)]
  show Gives O (Prog.bind _ fun ρ => Prog.map _ (upTo _ (pass _ _ _ (List.drop (List.length (_ ++ _ ++ _) - 64) (_ ++ _ ++ _)) ρ) _ _)) _
  rw [(start hs hμ hr).2]
  exact (hash_gives O ..).bind ((gives_upTo O (gives_pass O _ _ _ _ _) _ _).map _)
theorem empty_of {l : List Pass} (w : ∀ p ∈ l, p.accepts = true → Sig.Encode.weight p.h ≤ Standards.Fips204.ω) (h : l.getLast?.elim [] (·.sig) = []) : (!l.getLast?.any (·.accepts)) = true := by
  cases e : l.getLast? with
  | none => rfl
  | some p =>
    rw [e] at h
    cases a : p.accepts
    · simp [a]
    · exact absurd h (sig_ne a (w p (List.mem_of_getLast? e) a))
theorem reply_signMu (O : Oracle) (q : Bool) (sk μ rnd : Bytes) :
    ∃ r, Gives O (Fips.signMu sk μ rnd) r ∧ (reply (signMuO O q sk μ rnd)).1 = r.getD [] := by
  obtain ⟨r, a, l, e⟩ := fips_signMu O q sk μ rnd
  exact ⟨r, a, by rw [e, Join.reply_append]; rfl⟩
theorem none_test {O : Oracle} {rows} {sk μ rnd : Bytes} {r} (hs : 64 ≤ sk.length) (hμ : μ.length = 64) (hr : rnd.length = 32)
    (n : ¬ Short rows) (h : Gives O (Fips.expandA (sk.take 32)) rows) (g : Gives O (Fips.signMu sk μ rnd) r) (e : r.getD [] = []) :
    Gives O (test rows sk (hpt ((sk.drop 32).take 32 ++ rnd ++ μ))) true := by
  obtain ⟨r', a, -, b⟩ := gives_signMuF O sk μ rnd
  have t := gives_test hs hμ hr h
  rwa [empty_of (fun p m a => by obtain ⟨_, rfl⟩ := mem_upToO m; exact passO_weight O a) ((b (h.unique (gives_expandA O _) ▸ n)).1.symm.trans (a.unique g ▸ e))] at t
theorem signMu_empty {rows q} {sk μ rnd : Bytes} {τ : Tab} {r} (hs : 64 ≤ sk.length) (hμ : μ.length = 64) (hr : rnd.length = 32)
    (k : Knows rows sk τ) (h : ((signMu q sk μ rnd).run (lazy uY) τ).Supp r) (e : (reply r.1).1 = []) : Failed rows sk r.2 := by
  obtain ⟨a, -, b⟩ := run_supp h
  refine ⟨_, (start hs hμ hr).1, ?_, fun O hO => ?_⟩
  · obtain ⟨O, hO⟩ := exists_over (fun _ => 0) r.2
    refine (b O hO).2 _ (Asks.right (k.2 O (a.over hO)) ?_)
    rw [if_neg k.1, Orc.bind_eq, Orc.hash_64]
    exact .inl rfl
  · obtain ⟨v, g, z⟩ := reply_signMu O q sk μ rnd
    rw [(b O hO).1 _ (gives_signMu O q sk μ rnd), e] at z
    exact none_test hs hμ hr k.1 (k.2 O (a.over hO)) g z.symm
theorem sign_eq {sk M rnd : Bytes} (h : Params.signs M = true) (q : Bool) :
    sign q false sk M rnd = ((hash .shake256 ((sk.drop 64).take 64 ++ M) 64).bind fun μ => signMu q sk μ rnd) ∧
      Fips.sign sk M rnd = (hash .shake256 ((sk.drop 64).take 64 ++ M) 64).bind fun μ => Fips.signMu sk μ rnd := by
  have n : M ≠ [] := bne_iff_ne.1 h
  unfold sign Fips.sign
  rw [if_neg Bool.false_ne_true, if_neg n, if_neg n]
  exact ⟨rfl, rfl⟩
theorem sign_ext {sk M rnd : Bytes} (h : M.length = 64) (q : Bool) : sign q true sk M rnd = signMu q sk M rnd := by
  rw [sign, if_pos rfl, if_pos h]
end MlDsa.Complete
