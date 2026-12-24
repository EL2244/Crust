import LedgerRules.SpanMixedTables
/-! The chain theorems end in "for all large R", where R is the number of history reads that a decoded witness of V may list. R sizes those witnesses only. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List
theorem words_nf {W} [DecidableEq W] {o : LedgerRules.Ops W} {P} (H H' : Hist) (e : ∀ x j, HN.nf o P H x j = HN.nf o P H' x j) {Sg J ch Hn Lg} (w : Words o P H Sg J ch Hn Lg) : Words o P H' Sg J ch Hn Lg := by
  have t : HN.hit o P H' = HN.hit o P H := by funext J x g; simp only [HN.hit, e]
  exact { w with short := t ▸ w.short, theft := t ▸ w.theft, listed := t ▸ w.listed, respend := t ▸ w.respend }
variable {cs : ℕ → Cfg} {cy : ℕ → Bool} (h : ∀ t, (cs 0).next (cs t) = true)
/-- What is asked of honest parties, their calls and the validator's, and the meaning of safety are those of the deployed rules, whatever R is.
    screened_X says the same of the clauses on approved bodies. -/
theorem cap_free (R : ℕ) (hon : Hon W4) (U V J ch) : let o := (I0 h).o; let b := cs 0; let F := fam h QuadByteHash.p12; let G := famK cy h R; let H := H0 (csX cs cy R)
    (hon.Ok b.d G ↔ hon.Ok b.d F) ∧ (hon.calls b.d G J = hon.calls b.d F J ∧ clear1 G ch = clear1 F ch ∧ clear2 G ch = clear2 F ch) ∧
    (hon.Safe o b.P H b.d U J ch ↔ hon.Safe o b.P (H0 cs) b.d U J ch) ∧ (Own o b.P H ch hon V J ↔ Own o b.P (H0 cs) ch hon V J) := by
  have e : ∀ l, archS (I0 h).o (cs 0).P (H0 (csX cs cy R)) (famK cy h R).sch l = archS (I0 h).o (cs 0).P (H0 cs) (fam h QuadByteHash.p12).sch l :=
    (arch_re (o := (I0 h).o) (P := (cs 0).P) (Hs := H0 cs) (G := H0 (csX cs cy R)) (c := (fam h QuadByteHash.p12).sch) (c' := (famK cy h R).sch) (fun _ => rfl) :)
  refine ⟨.rfl, ⟨rfl, ?_, rfl⟩, ⟨fun s => ⟨words_nf (H0 (csX cs cy R)) (H0 cs) (fun _ _ => rfl) s.1, s.2⟩, fun s => ⟨words_nf (H0 cs) (H0 (csX cs cy R)) (fun _ _ => rfl) s.1, s.2⟩⟩, .rfl⟩
  unfold clear1 clear; erw [e]; rfl
#print axioms cap_free
end CompiledCircuits.Cfg
