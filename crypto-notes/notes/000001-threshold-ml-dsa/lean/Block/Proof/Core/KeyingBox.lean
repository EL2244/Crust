import Block.Proof.Core.Opened
/-! # The call `keying`: what the signer answers, and the state after it -/
noncomputable section
namespace Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle wide)
open scoped ENNReal
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {O : Table} {Q : Caps}

section Signer
variable (C : IdealSigner.Caps) (s : Pair) (σ : MoulinTracked.Signer.State) {n : ℕ} (lab : Dig) {l : List (ℕ × IdealSigner.Run)}
theorem lookup_last (h : ∀ b ∈ l, b.1 ≠ n) (x : IdealSigner.Run) : (l ++ [(n, x)]).lookup n = some x := by
  rw [List.lookup_append, List.lookup_eq_none_iff.2 fun b hb => by simpa using (h b hb).symm]; simp
theorem map_last (h : ∀ b ∈ l, b.1 ≠ n) (x y : IdealSigner.Run) :
    (l ++ [(n, x)]).map (fun b => if b.1 = n then (n, y) else b) = l ++ [(n, y)] := by
  rw [List.map_append, List.map_congr_left (f := fun b => if b.1 = n then (n, y) else b) (g := id) fun b hb => if_neg (h b hb)]; simp
theorem ans_mask (h : σ.Starts C n) : fixed O (MoulinTracked.Signer.answer C s (.mask n lab) σ) =
    (wide _).map fun w => (some (s.1 - w), { σ with runs := σ.runs ++ [(n, ⟨lab, none, false⟩)] }) := by
  simp only [MoulinTracked.Signer.answer, if_pos h, fix_bind, fix_sample]; rfl
theorem ans_seed (h : ∀ b ∈ l, b.1 ≠ n) : fixed O (MoulinTracked.Signer.answer C s (.seed n) { σ with runs := l ++ [(n, ⟨lab, none, false⟩)] }) =
    (unif LateSeed).map fun sd => (some sd, { σ with runs := l ++ [(n, ⟨lab, some sd, false⟩)] }) := by
  simp only [MoulinTracked.Signer.answer, lookup_last h, fix_bind, fix_sample, MoulinTracked.Signer.State.setRun, map_last h]; rfl
theorem ans_sums (h : ∀ b ∈ l, b.1 ≠ n) (sd : LateSeed) :
    fixed O (MoulinTracked.Signer.answer C s (.sums n) { σ with runs := l ++ [(n, ⟨lab, some sd, false⟩)] }) =
    (wide _).map fun w => (some (weigh (O (.weights lab sd)) s.1 + w), { σ with runs := l ++ [(n, ⟨lab, some sd, true⟩)] }) := by
  simp only [MoulinTracked.Signer.answer, lookup_last h, fix_bind, fix_sample, MoulinTracked.Signer.State.setRun, map_last h]
  rw [fix_call, PMF.pure_bind]; rfl
theorem ans_publish (sd : LateSeed) (h : σ.runs = [(0, ⟨lab, some sd, true⟩)]) (h' : σ.published = false) :
    fixed O (MoulinTracked.Signer.answer C s .publish σ) = (unif QuotientMask).map fun κ =>
      let A := O (.expandA sd.rho); let t := maskedImage A s κ
      (some (testBits s, t), { σ with
        published := true, key := if Kept (testBits s) t then some (.of (sd.rho, A) (reduceQ t), reduceQ t) else none }) := by
  simp only [MoulinTracked.Signer.answer, h, h', List.lookup, beq_self_eq_true, fix_bind, fix_sample]
  rw [fix_call, PMF.pure_bind]; rfl
theorem three {β : Type} (st : σ.Starts Q.signer n) (no : ∀ b ∈ σ.runs, b.1 ≠ n) (k : _ → _ → _ → PMF β) :
    ((srv O Q s (call (MoulinTracked.Signer.Call.mask n lab)) σ).bind fun a => (srv O Q s (call (MoulinTracked.Signer.Call.seed n)) a.2).bind fun a' =>
      (srv O Q s (call (MoulinTracked.Signer.Call.sums n)) a'.2).bind fun a'' => k a a' a'') =
    (wide _).bind fun wm => (unif LateSeed).bind fun sd => (wide _).bind fun wb =>
      k (some (s.1 - wm), { σ with runs := σ.runs ++ [(n, ⟨lab, none, false⟩)] })
        (some sd, { σ with runs := σ.runs ++ [(n, ⟨lab, some sd, false⟩)] })
        (some (weigh (O (.weights lab sd)) s.1 + wb), { σ with runs := σ.runs ++ [(n, ⟨lab, some sd, true⟩)] }) := by
  rw [srv_call, ans_mask _ _ _ _ st, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun wm => ?_)
  rw [comp, srv_call, ans_seed _ _ σ _ no, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun sd => ?_)
  rw [comp, srv_call, ans_sums _ _ σ _ no, PMF.bind_map]; rfl
end Signer

variable {sid : ℕ} {old : Option ℕ}
/-- The notes of the new session. -/
def note (O : Table) (s : Pair) (sid : ℕ) (wm : Vec 5 ℤ) (sd : LateSeed) (wb : Fin 21 → ℤ) (bt : (Bool × Bool) × Vec 6 Fp) (ref : Auth)
    (u : Fin 21 → Fp) : KeyingNote := ⟨ref, u, s.1 - wm, sd, weigh (O (.weights (label sid) sd)) s.1 + wb, bt.1, bt.2⟩
def KeyingNote.shown (x : KeyingNote) (load : Val) : Val :=
  load + Field.conv.of (fun k => x.D k - x.ref.1.s1 k, x.u) + Field.seed.of fun ι => group x.sd ι
/-- The state after a key generation has started, and after a resharing has. -/
def Joint.made (J : Joint) (O : Table) (sid : ℕ) (x : KeyingNote) : Joint :=
  ⟨J.p.start sid none, { J.n with keying := update J.n.keying sid x }, J.s, { J.box with
    runs := [(0, ⟨label sid, some x.sd, true⟩)], published := true
    key := if Kept x.b x.t then some (.of (x.sd.rho, O (.expandA x.sd.rho)) (reduceQ x.t), reduceQ x.t) else none }⟩
def Joint.moved (J : Joint) (sid o : ℕ) (x : KeyingNote) : Joint :=
  ⟨J.p.start sid (some o), { J.n with keying := update J.n.keying sid x }, J.s,
    { J.box with runs := J.box.runs ++ [(sid + 1, ⟨label sid, some x.sd, true⟩)] }⟩
theorem both_keying_no {J : Joint} (h : ¬ J.p.Starts Q sid old) : both O Q (.keying sid old) J = PMF.pure (none, J) := by
  simp only [both_eq, simulate, if_neg h]; exact PMF.pure_map ..
theorem real_keying_no {p : Public} (h : ¬ p.Starts Q sid old) (u : Secrets) : real O Q (.keying sid old) (p, u) = PMF.pure (none, p, u) := by
  simp only [real, answer, if_neg h]; rfl
theorem both_keygen {J : Joint} (F : J.Facts O Q) (h : J.p.Starts Q sid none) : both O Q (.keying sid none) J =
    (wide _).bind fun wm => (unif LateSeed).bind fun sd => (wide _).bind fun wb => (unif QuotientMask).bind fun κ =>
      (unif (Fin 21 → Fp)).map fun u =>
        let x := note O J.s sid wm sd wb (testBits J.s, maskedImage (O (.expandA sd.rho)) J.s κ) 0 u
        (some (x.shown 0), J.made O sid x) := by
  obtain ⟨r, pb, -⟩ := F.blank h.2
  have st : J.box.Starts Q.signer 0 := ⟨by rw [r]; rfl, by rw [r]; exact Nat.zero_le _, .inl rfl⟩
  have no : ∀ b ∈ J.box.runs, b.1 ≠ 0 := by rw [r]; nofun
  simp only [both_eq, simulate, if_pos h, Option.isNone_none, if_true, srv_bind, srv_pure, srv_sample,
    PMF.bind_map, comp_def, PMF.map_bind, PMF.pure_bind]
  refine (three J.s J.box (label sid) st no _).trans ?_
  refine congrArg (PMF.bind _) (funext fun wm => congrArg (PMF.bind _) (funext fun sd => congrArg (PMF.bind _) (funext fun wb => ?_)))
  rw [srv_call, ans_publish _ _ { J.box with runs := J.box.runs ++ [(0, ⟨label sid, some sd, true⟩)] } (label sid) sd
    (by rw [r]; rfl) pb, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun κ => congrArg (PMF.bind _) (funext fun u => ?_))
  simp only [comp, PMF.pure_map, r]; rfl
theorem both_reshare {J : Joint} (F : J.Facts O Q) {o : ℕ} (h : J.p.Starts Q sid (some o)) : both O Q (.keying sid (some o)) J =
    (wide _).bind fun wm => (unif LateSeed).bind fun sd => (wide _).bind fun wb => (unif Auth).bind fun ref =>
      (unif (Fin 21 → Fp)).map fun u =>
        let x := note O J.s sid wm sd wb default ref u
        (some (x.shown (Field.load.of (ref - (J.n.keying o).ref))), J.moved sid o x) := by
  obtain ⟨⟨g, ho⟩, cap⟩ := h.2
  have no : ∀ b ∈ J.box.runs, b.1 ≠ sid + 1 := fun b hb e => by
    rcases F.runs.2 b hb with z | ⟨j, z, y⟩
    · omega
    · rw [show j = sid by omega, h.1] at y; cases y
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (F.kept o g _ ho (.inr rfl))
  have st : J.box.Starts Q.signer (sid + 1) := ⟨List.lookup_eq_none_iff.2 fun b hb => by simpa using (no b hb).symm,
    F.runs.1.trans_le (by have := J.p.made.toNat_le; show _ ≤ Q.resharings; omega), .inr (by rw [F.key k hk]; rfl)⟩
  simp only [both_eq, simulate, if_pos h, Option.isNone_some, Bool.false_eq_true, if_false, srv_bind, srv_pure, srv_sample,
    PMF.bind_map, comp_def, PMF.map_bind, PMF.pure_bind, PMF.pure_map]
  exact three J.s J.box (label sid) st no _
/-- The core's answer, as a mean over its draws. -/
theorem real_keying {p : Public} (h : p.Starts Q sid old) (u : Secrets) (G : _ → ℝ≥0∞) :
    mean (real O Q (.keying sid old) (p, u)) G = mean (unif (Fin 21 → Fp)) fun mb => mean (unif LateSeed) fun sd =>
      mean (unif QuotientMask) fun κ => mean (unif KeyingKeys) fun Δ =>
      mean (if old.isNone then authOf u.s <$> unif F else unif Auth) fun M => mean (wide _) fun wm => mean (wide _) fun wb =>
        G (some ((if old.isNone then 0 else Field.load.of ((old.elim 0 fun o => (u.keying o).M) - M)) +
          Field.conv.of (fun k => M.1.s1 k - wm k, fun l => mb l - wb l) + Field.seed.of fun ι => group sd ι),
          p.start sid old, { u with keying := update u.keying sid ⟨M, mb, sd, κ, Δ, wm, wb⟩ }) := by
  simp only [real, answer, if_pos h, fix_bind, fix_sample, fix_pure, mean_bind, mean_pure, Keying.law, mean_bind', mean_pure',
    Keying.first_total, Keying.seed_total, mean_unif_prod (α := Fin 21 → Fp), mean_unif_prod (α := LateSeed),
    mean_unif_prod (α := QuotientMask)]
end Block.Core
