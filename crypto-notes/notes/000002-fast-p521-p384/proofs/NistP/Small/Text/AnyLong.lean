import NistP.Small.Text.Any
/-! # The functions of fastp.h over the portable machine, for all values of cpu and all long digests -/
namespace NistP.Small.Text
variable [Routines]
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym
open NistP.SmallBase.Words (ActsOn)
open NistP.SmallBase.Words.Modulus (Gives)
variable {C : Curve} {D : Dump} {X : Format C.p}

/-- The driver gets the curve from its words. -/
def placed (P : Program) : Program := { P with funcs := P.funcs ++ [("fastp_curve_at", ⟨1, 1, .ret (.get 0)⟩)] }

/-- As Answers, for the driver `anyCaller`: whatever the word for cpu is, and for all lengths from that of a scalar on. -/
def AnswersLong (C : Curve) (D : Dump) (X : Format C.p) (P : Program) (a : ℕ) : Prop := ∀ ι d k h x y r s valid, Strings C D.consts ι (stated D a false) d k h x y r s valid a →
  ActsOn P (anyEntry D a (stated D a false)) (fun w => (a ∈ [2, 3, 4] → D.form.size ≤ (w.getD (moreAt D a + 1) 0).toNat) ∧ ∀ g ∈ given D a (stated D a false), g.Holds X ι w)
    fun _ o => ∃ out, Shows X (o.getLastD 0 :: o.dropLast) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s valid a out

def longReady (D : Dump) (K : Key) (a n : ℕ) : Bool := a < 6 && D.key = K && stated D a false = n && D.form.size ≤ 72 && D.form.bits < 2 ^ 64 && D.has 3 = false

/-- STATUS: if the checks on paths pass, a function of fastp.h over the portable machine answers as the specification says, for all values of cpu that its driver admits and all long digests. -/
theorem long_covered {R : ℕ} (ok : D.Ok C R) {P T jobs lanes le a n A} {K : Key} {means inl laws fine early late} (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (L : Lawful T lanes means inl laws) (S : A.ordered = true) (E : Trees (K.consts true) A a n fine early late) (h : longReady D K a n = true)
    (c : Together inl P rules (taken a (jobs.map (·.sum))) (anyEntry D a n) (context A le means laws .nil (numbered [])) (given D a n)
      (anyAims a false late.paths (portableAims a (outBytes D.form.size a) D.form.size (D.constant 4) early late)) (anyWays D a false late.paths)) : AnswersLong C D X P a := by
  simp only [longReady, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha, k⟩, hn⟩, s72⟩, b64⟩, nt⟩ := h
  subst k
  rw [← D.consts_key] at E
  obtain ⟨more, mo, ws, _, c, q⟩ := c
  obtain ⟨rfl, rfl, rfl⟩ := E
  intro ι d k h x y r s valid St Y m args v ld I pw ⟨len, giv⟩
  rw [hn] at St giv I pw ⊢
  obtain ⟨F, t, G, hs⟩ := U.world
  have V := L.valid (D := D) (R := (R : C.S)) (runs := .nil) (⟨S, [], rfl, nofun⟩ : Stocked D.consts A _) rfl hl G (hb F G) (by simp)
  replace V := V.also (L.inlines G) mo
  simp only [anyWays, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at q
  choose! W m1 m2 using q
  rw [treeFor_paths] at m1 m2 c
  have g (π) (hπ) := ((c _ (m1 π hπ)).1.good (F := F) (Y := Y) t rules_ok fun u hu => hs Y u (List.mem_filter.1 hu).1)
  let mask (π) := (lengthTests a false π).map (·.2)
  obtain ⟨π, hπ, lt, ks, o, oc, s1, s2, ans⟩ := portable_paths ok ha St V giv nt (σ := fun π => (W π).at F v) (rev := fun π => (W π).rev) (outs := fun π => strip (mask π) (W π).outs) (base := fun π => (W π).base)
    fun π hπ => ⟨(g π hπ).sats v, Fn.nodes_in F (W π).fn v, by have := (c _ (m1 π hπ)).2; rwa [anyAims, (m2 π hπ).1.1.1.1] at this⟩
  obtain ⟨⟨⟨⟨-, e1⟩, e2⟩, e3⟩, e4⟩ := m2 π hπ
  have known : ∃ ok, marked ok (mask π) (W π).tests (W π).π = true ∧ ∀ t b, ok t b = true → (den ((W π).at F v) t ≠ 0 ↔ b = true) := by
    by_cases p : a ∈ [2, 3, 4]
    · exact ⟨_, e4, fun t b => lengthTest_sound s72 b64 (by rw [show (W π).at F v _ = _ from Fn.nodes_in F (W π).fn v _ e2]; exact len p)⟩
    · exact ⟨fun _ _ => false, marked_none (by simpa only [p, decide_false, Bool.false_or, Bool.false_eq_true, false_or, Bool.or_eq_true, Bool.not_eq_true'] using e3) e4, nofun⟩
  obtain ⟨ok', k1, k2⟩ := known
  obtain ⟨r1, r2⟩ := strip_all k2 k1 ((g π hπ).tests.2 v)
  have ev : Fn.eval F { (W π).fn with outs := strip (mask π) (W π).outs } v = strip (mask π) ((W π).fn.eval F v) := (strip_map _ _ _).symm
  rw [e1] at r1 r2
  obtain ⟨res, s, call⟩ := conclude' (g := { (W π).fn with outs := strip (mask π) (W π).outs }) lt (fun z => by rw [ev] at z ⊢; exact r1 ▸ (g π hπ).follows m args v ld I pw (r2 z)) oc s1 s2
  exact call.mono fun v m' ⟨a, b, y, e, r⟩ => ⟨a, b, y, ⟨o, e ▸ s, ans⟩, r⟩

end NistP.Small.Text
