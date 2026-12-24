import Sylvanite.Proof.Math.Passwords.Login.Live
import Sylvanite.Proof.Math.Final.Strings.Correct
import Sylvanite.Proof.Math.Live.EndSuites
import Sylvanite.Proof.Math.Numbers.SizeWire
import Sylvanite.Proof.Math.Final.LazySame
import Sylvanite.Proof.Math.Final.LazyCosts
import Sylvanite.Proof.Math.Final.LawsLast
/-!
Lemmas for correctness of an honest run over Sylvanite's tagged suites: `Describes`, `solid`, transfer between stable
lowerings, and examples that the hypotheses can be met.
-/
open ENNReal Function
namespace Sylvanite.Pw.Login
open Final Suite Seeding Bridge Consts Nizk
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N}

/-- `shape` gives these lengths for the references of the suite. -/
def Describes (C : Consts P) (shape : Bytes → Option Shape) (lo hi : ℕ) : Prop :=
  ∀ kid, ∃ sh, shape (Final.kref C kid) = some sh ∧ sh.minReq ≤ lo ∧ hi ≤ sh.maxReq ∧
    sh.resp = num(fpBytes) * P.nMain + if P.nChk = 0 then 0 else num(digestBytes)

theorem solid (u : T.Uncut) (hL : T.Lens) {shape lo hi} (hs : Describes C shape lo hi) (h32 : hi < 2 ^ 32)
    (req : ∀ H ck t xs rnd n r st, May H ((C.seeding N).blindN ck t xs rnd) (n, some (r, st)) →
      lo ≤ (T.W.req r).length ∧ (T.W.req r).length ≤ hi) (O) :
    Solid (Final.scheme T.W (attempts T.W) T.Good T.β) O shape where
  keyGen s := by
    simp only [Final.scheme, Scheme.lower, Gives, T.eval_subst_lower O, Final.typed]
    split
    · exact ⟨_, rfl⟩
    · refine Det.eval_pure _ (det_liftR (Det.bind ((T.det_keyGen _).map _) fun o => ?_))
      rcases o with ⟨_, _ | _⟩
      exacts [.pure _, Det.bind (.ask _) fun _ => .pure _]
  evaluate sk t x := by
    simp only [Final.scheme, Scheme.lower, Gives, T.eval_subst_lower O, Final.typed]
    exact Det.eval_pure _ ((det_liftR ((T.det_wPrf ..).map _)).map _)
  made s l sk pk h := by
    have c := scheme_correctAt O u h
    simp only [Final.scheme, Scheme.lower, May, T.eval_subst_lower O] at h
    obtain ⟨l', hv⟩ := Setting.loads T.plain_attempts hL h
    obtain ⟨sh, e, a, b, d⟩ := hs sk.1.kid
    refine ⟨l', _, sh, (T.eval_subst_lower ..).trans hv, c, e, by
      change (Final.kref C sk.1.kid).length < 256; exact (congrArg (· + 1) (length_encD _)).trans_lt (by decide),
      fun t x l rq st hb => ?_, fun t rq l resp hb => ?_⟩ <;>
      simp only [Final.scheme, Scheme.lower, May, T.eval_subst_lower O] at hb
    · obtain ⟨rnd, -, hb⟩ := may_bind hb
      obtain ⟨⟨n, o⟩, ho, e⟩ := may_map hb
      replace ho := may_liftR ho
      simp only [attempts, wBlind] at ho
      split at ho
      swap; · cases may_pure ho; cases e
      obtain ⟨⟨_, _ | ⟨r, s⟩⟩, h, e'⟩ := may_map ho <;> cases e' <;> cases e
      have := req _ _ _ _ _ _ _ _ h
      exact ⟨this.2.trans_lt h32, a.trans this.1, this.2.trans b⟩
    · obtain ⟨o, ho, e⟩ := may_map (may_liftR hb)
      cases e
      simp only [wEvaluate] at ho
      split at ho
      swap; · cases may_pure ho
      obtain ⟨_ | rs, ho', e⟩ := may_map ho <;> cases e
      replace ho := may_zlift ho'
      obtain ⟨_, -, ho⟩ := may_bind ho
      split at ho
      swap; · cases may_pure ho
      obtain ⟨_, -, ho⟩ := may_bind ho
      split at ho
      swap; · cases may_pure ho
      obtain ⟨rs', ho, e⟩ := may_map ho
      cases e
      have := Suite.respond_hc _ _ _ _ _ _ _ ho
      refine (length_response (C := C) _ rs).trans (d ▸ congrArg (num(fpBytes) * P.nMain + ·) ?_)
      by_cases h0 : P.nChk = 0
      · exact (if_neg fun a => this.1 a h0).trans (if_pos h0).symm
      · exact (if_pos (this.2 h0)).trans (if_neg h0).symm

open Classical in
theorem req_of {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    {c : ClientCfg P K} {k : KeyCfg P} {h f hc lam a hk ε hf hN w b hB Good hG} (s : C.Small c k) (H ck t xs rnd n r st)
    (e : May H ((C.seeding _).blindN ck t xs rnd) (n, some (r, st))) :
    let T := Setting.of (C := C) (c := c) (k := k) h f hc (lam := lam) (a := a) hk (ε := ε) hf hN
      (w := w) (b := b) hB (Good := Good) hG
    ctBytes P + 8 * clFixed c ≤ (T.W.req r).length ∧
      (T.W.req r).length ≤ ctBytes P + 8 * clFixed c + num(digestBytes) * c.l * c.logN := by
  intro _
  obtain ⟨_, _, _, _, -, -, -, -, -, hπ, -⟩ := facts_blindN (.of_faithful hf (full_supported ..) (mem_coinsCl _ _ _)) e
  have h1 := cl_wf_length (cl_prove_short h f s hπ).1
  obtain ⟨_, -, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 hπ
  have h2 : r.π.sibs.length ≤ c.l * c.logN := Iop.sibs_of_prove (fun _ _ e => (Sampler.run_queries e).2.2) _
    (prove_of_mem (P := (c.tail C.hashes).iop.comap (·, _)) e)
  have h3 := len_wire_req (C := C) (c := c) (k := k) r
  have h4 : 8 * P.ctWords = ctBytes P := (Params.Ct.length_enc (P := P) r.ct).symm.trans (length_ct (P := P) r.ct)
  rw [(clCodec_ok h f).words_eq (cl_prove_short h f s hπ).1] at h3
  change _ ≤ ((C.wire c k).req r).length ∧ ((C.wire c k).req r).length ≤ _
  rw [mul_assoc]; omega

section twin
variable {Q : Type} {R : Q → Type} {Leak : Type} {A : Scheme Q R Leak} {G G' : ∀ q, R q} {O : Bytes → Block}
  {ι ι' : ∀ q, Comp Bytes H (R q)} (st : A.Stable G G') (hι : ∀ q, (ι q).eval O = PMF.pure (G q))
  (hι' : ∀ q, (ι' q).eval O = PMF.pure (G' q))
include st hι hι'

theorem Solid.twin {shape} (h : Solid (A.lower ι') O shape) : Solid (A.lower ι) O shape := by
  have e₁ := fun s => (st.keyGen s).subst hι hι'
  have e₂ := fun a b => (st.validate a b).subst hι hι'
  have e₃ := fun a b c => (st.blind a b c).subst hι hι'
  have e₄ := fun a b c => (st.blindEval a b c).subst hι hι'
  have e₅ := fun a b => (st.finalize a b).subst hι hι'
  have e₆ := fun a b c => (st.evaluate a b c).subst hι hι'
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Gives, May, Scheme.CorrectAt, e₁, e₂, e₃, e₄, e₅, e₆] <;> assumption

theorem honest_twin (ok B) : ((A.lower ι).honest ok B).eval O = ((A.lower ι').honest ok B).eval O := by
  classical
  simp only [Scheme.honest, Comp.eval_bind, (st.keyGen _).subst hι hι']
  congr 1; funext s; congr 1; funext o
  rcases o with ⟨_, _ | ⟨sk, pk⟩⟩
  · rfl
  simp only [Comp.eval_bind]
  congr 1; funext ⟨t, xs⟩
  dsimp only
  split_ifs
  swap; · rfl
  rw [← Scheme.lower_checked, ← Scheme.lower_checked]
  refine SameLaw.subst hι hι' (.bind (.bind (.bind (st.validate ..) ?_) ?_) ?_)
  · rintro ⟨_, _ | _⟩; exacts [.pure _, (st.blind ..).map _]
  · rintro ⟨_, _ | _⟩
    · exact .pure _
    refine (st.blindEval ..).bind ?_
    rintro ⟨_, _ | _⟩; exacts [.pure _, (st.finalize ..).bind fun _ => .pure _]
  · rintro ⟨_, _, _, _ | _⟩
    · exact .pure _
    refine .bind ?_ fun _ => .pure _
    clear * - st
    induction xs with
    | nil => exact .pure _
    | cons x xs ih => rw [List.mapM_cons]; exact ((st.evaluate ..).map _).bind fun _ => ih.bind fun _ => .pure _

theorem onFresh_twin (hard c₁ c₂ c) :
    (onFresh (A.lower ι) hard c₁ c₂ c).eval O = (onFresh (A.lower ι') hard c₁ c₂ c).eval O := by
  have g : ∀ c s, (generated (A.lower ι) c s).eval O = (generated (A.lower ι') c s).eval O := fun c s => by
    simp only [generated, Comp.eval_bind, (st.keyGen _).subst hι hι']
    congr 1; funext ⟨_, o⟩
    rcases o with _ | _
    · rfl
    simp only [Comp.eval_bind, (st.validate ..).subst hι hι']
  have w : ∀ q l, (world (A.lower ι) hard q l).eval O = (world (A.lower ι') hard q l).eval O := by
    rintro (_ | _ | _ | (_ | _ | _ | _ | _ | _)) l
    any_goals rfl
    all_goals simp only [world, Pw.scheme, Comp.eval_bind, Comp.eval_map, (st.keyGen _).subst hι hι', (st.validate ..).subst hι hι',
      (st.blind ..).subst hι hι', (st.blindEval ..).subst hι hι', (st.finalize ..).subst hι hι']
    all_goals rfl
  have s : ∀ {α} (p : Hon A.CK A.St A.SK α) l,
      (p.sim (world (A.lower ι) hard) l).eval O = (p.sim (world (A.lower ι') hard) l).eval O := fun p l => by
    induction p generalizing l with
    | pure a => rfl
    | query q k ih => simp only [sim_query, Comp.eval_bind, w, ih]
    | sample p k ih => simp only [sim_sample, Comp.eval_sample, ih]
  simp only [onFresh, Comp.eval_bind, g]
  congr 1; funext _; congr 1; funext _; congr 1; funext a; congr 1; funext b
  rcases a with _ | a <;> rcases b with _ | b
  iterate 3 rfl
  simp only [Comp.eval_map, s]
end twin

theorem rom_congr {α} {c c' : Comp Bytes H α} (h : ∀ O, c.eval O = c'.eval O) :
    (rom Bytes H).run (Model.hon c) = (rom Bytes H).run (Model.hon c') := by
  rw [rom_hon, rom_hon]; exact ro_eq_of_eval _ fun O _ => h O

theorem three {a b c : ℕ} (x y : ℝ≥0∞) (ha : 72 ≤ a) (hb : 72 ≤ b) (hc : 72 ≤ c) :
    1 / 2 ^ a + 1 / 2 ^ b + x + y + 1 / 2 ^ c ≤ 3 / 2 ^ 72 + x + y := by
  have h : ∀ {a : ℕ}, 72 ≤ a → (1 / 2 ^ a : ℝ≥0∞) ≤ 1 / 2 ^ 72 := fun h => by gcongr; norm_num
  calc _ = 1 / 2 ^ a + 1 / 2 ^ b + 1 / 2 ^ c + x + y := by ring
    _ ≤ 1 / 2 ^ 72 + 1 / 2 ^ 72 + 1 / 2 ^ 72 + x + y := by gcongr ?_ + ?_ + ?_ + _ + _ <;> exact h ‹_›
    _ = _ := by rw [← ENNReal.add_div, ← ENNReal.add_div]; norm_num

open Suites
set_option maxRecDepth 8000

/-- The hypotheses can be met. -/
example : Tables.Room ⟨fun _ => none, 5, false, fun _ => (0, 0)⟩ (⟨10, 360000⟩, ⟨30, 8640000⟩) :=
  ⟨fun _ => rfl, rfl, fun _ n h => by
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    all_goals dsimp only
    exacts [⟨(5, 5), by decide⟩, ⟨(360005, 8640005), by decide⟩, ⟨(720005, 17280005), by decide⟩]⟩
example : (⟨2 ^ 16, 3, 4⟩ : Stretch).ok := by decide
example (lo hi) : Describes consts_P192T (fun _ => some ⟨false, lo, hi, num(fpBytes)⟩) lo hi :=
  fun _ => ⟨_, rfl, le_rfl, le_rfl, show num(fpBytes) = _ by decide⟩
example (lo hi) : Describes consts_V192T (fun _ => some ⟨true, lo, hi, num(fpBytes + digestBytes)⟩) lo hi :=
  fun _ => ⟨_, rfl, le_rfl, le_rfl, show num(fpBytes + digestBytes) = _ by decide⟩

end Sylvanite.Pw.Login
