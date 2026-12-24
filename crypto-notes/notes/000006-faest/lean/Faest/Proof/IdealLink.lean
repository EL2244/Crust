import Faest.Proof.IdealCore
import Faest.Proof.IdealFat
import Faest.Proof.MuPrpIdeal
/-! From the games over the random oracle to runs with a fixed `H₄`. -/
namespace Faest.Ideal.Link
open Prog hiding pure bind
open SimBad
variable {C : Ctx} {S : Sig} {κ : Nat} {σ : Type}

/-- A game oracle: hash calls first, then a program that uses hidden keys. -/
abbrev Oracle (C : Ctx) (S : Sig) := (q : S.Q) → Prog C.O (Prog (ChalSig C.P.lam) (S.R q))

noncomputable abbrev eager (Hf : D4 C → C.Ans) : Handler C.O Sig.empty (Cache C.P.M) := eagerRO (enc4 C) Hf

noncomputable def hOf (G : Oracle C S) (Hf : D4 C → C.Ans) : Handler S (ChalSig C.P.lam) (Cache C.P.M) :=
  fun q c => ((G q).simulate (eager Hf) c).embed.bind fun r => r.1.bind fun a => .pure (a, r.2)

abbrev Answers (C : Ctx) := C.Ciph → C.Key × List Block → Prog Sig.empty (List Block)

def oracle (G : Oracle C S) (ans : Answers C) (E : C.Ciph) (q : S.Q) : Prog C.O (S.R q) :=
  (G q).bind fun P => (P.lift (S := ChalSig C.P.lam) (ans E)).embed

theorem probROM_eager (p : Prog C.O Bool) :
    probROM p = avg fun Hf => (p.simulate (eager Hf) []).expect fun r => ind (r.1 = true) := by
  rw [probROM_eq, ← avgFun_nil (enc := enc4 C), ← wp_avgFun enc4_inj p [] fun r _ => ind (r.1 = true)]
  simp only [avgFun_const]

theorem lift_embed {S S' : Sig} {α} (g : (q : S.Q) → Prog S' (S.R q)) (p : Prog Sig.empty α) :
    (p.embed : Prog S α).lift g = p.embed := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q => exact nomatch q

theorem link (G : Oracle C S) (ans : Answers C) (B : C.Adv S Bool) :
    C.icmProb B (oracle G ans) =
      avg fun Hf => pWith (fun E q s => (hOf G Hf q s).lift (S := ChalSig C.P.lam) (ans E)) B [] := by
  unfold Ctx.icmProb pWith icm
  rw [← expect_avg_comm]
  congr 1; funext E
  rw [probROM_eager]
  refine avg_congr fun Hf => ?_
  rw [simulate_lift]
  congr 2; funext q s
  simp only [oracle, hOf, simulate_bind, lift_bind, lift_embed, pi_simulate_embed, pi_embed_empty, lift_pure]

def realAns : Answers C := fun E c => .pure (c.2.map (E.enc c.1))

theorem link_real (G : Oracle C S) (B : C.Adv S Bool) :
    C.icmProb B (oracle G realAns) = avg fun Hf => pWith (real (hOf G Hf)) B [] := link G _ B

theorem link_plain (G : Oracle C S) (D : Draw) (B : C.Adv S Bool) :
    C.icmProb B (oracle G fun _ c => D c.2) = avg fun Hf => pWith (fun _ => plain (hOf G Hf) D) B [] := link G _ B

theorem icmProb_congr {O O' : C.Ciph → (q : S.Q) → Prog C.O (S.R q)}
    (h : ∀ E q c f, wp (O E q) c f = wp (O' E q) c f) (B : C.Adv S Bool) : C.icmProb B O = C.icmProb B O' := by
  unfold Ctx.icmProb; congr 1; funext E
  rw [probROM_eq, probROM_eq, wp, wp, Faest.run, Faest.run, simulate_lift, simulate_lift]
  exact expect_simulate_congr (I := fun _ => True) (fun _ _ _ => all_of_forall (fun _ => trivial) _)
    (fun q s f _ => h E q s f) _ trivial _

theorem call_hOf (G : Oracle C S) (Hf) (D : Draw) (q c) : call (hOf G Hf) D q c =
    ((G q).simulate (eager Hf) c).bind fun r => (r.1.simulate (logged D) []).bind fun x => .pure ((x.1, r.2), x.2) := by
  simp only [call, hOf, simulate_bind, pi_simulate_embed, pi_embed_empty, bind_assoc', pure_bind', simulate_pure]

theorem atMost_embed {S : Sig} {α} (P : S.Q → Bool) (p : Prog Sig.empty α) : (p.embed : Prog S α).AtMost P 0 :=
  atMost_lift_zero (fun q => Empty.elim q) p

theorem all_embed {S : Sig} {α} {P : α → Prop} {p : Prog Sig.empty α} (h : All P p) : All P (p.embed : Prog S α) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q => exact nomatch q

theorem atMost_hOf {G : Oracle C S} (Hf) {P : (ChalSig C.P.lam).Q → Bool} {q} (h : All (·.AtMost P 0) (G q)) (c) :
    (hOf G Hf q c).AtMost P 0 :=
  AtMost.bind_on (n := 0) (m := 0) (atMost_embed _ _) (all_embed (h.simulate _ c)) fun _ hr => hr.map _

abbrev Inv (Hf : D4 C → C.Ans) (c : Cache C.P.M) : Prop := Consistent (enc4 C) c Hf

theorem inv_nil (Hf : D4 C → C.Ans) : Inv Hf [] := fun _ _ h => nomatch h

theorem all_eager {α} {Hf : D4 C → C.Ans} {c} (h : Inv Hf c) (p : Prog C.O α) :
    All (fun r => Inv Hf r.2) (p.simulate (eager Hf) c) := eagerRO_consistent enc4_inj p h

/-- The IV is read from `Hf`. -/
theorem hash_eager {Hf : D4 C → C.Ans} {c} (h : Inv Hf c) (ivpre mu) : ∃ c', Inv Hf c' ∧
    (C.hash .H4 (C.zH4 ivpre mu) 128).simulate (eager Hf) c = .pure ((Hf (ivpre, mu)).setWidth 128, c') := by
  have e : ∀ a c', eagerRO (enc4 C) Hf (enc4 C (ivpre, mu)) c = .pure (a, c') →
      (C.hash .H4 (C.zH4 ivpre mu) 128).simulate (eager Hf) c = .pure (a.setWidth 128, c') := fun a c' e => by
    show Prog.bind (eagerRO (enc4 C) Hf (enc4 C (ivpre, mu)) c) _ = _
    rw [e]; rfl
  have i := all_eager h (C.hash .H4 (C.zH4 ivpre mu) 128)
  cases hl : c.lookup (enc4 C (ivpre, mu)) with
  | none => have := e _ _ (eagerRO_enc enc4_inj Hf hl); exact ⟨_, by rw [this] at i; exact i, this⟩
  | some a => exact ⟨c, h, by rw [e _ _ (eagerRO_hit Hf hl), h _ _ hl]⟩

theorem pWith_nonneg (h : Cipher κ 128 → Handler S Sig.empty σ) (B s) : 0 ≤ pWith h B s :=
  expect_nonneg _ fun _ => expect_nonneg _ fun _ => ind_nonneg _

theorem pWith_le_one (h : Cipher κ 128 → Handler S Sig.empty σ) (B s) : pWith h B s ≤ 1 :=
  expect_le _ fun _ => expect_le _ fun _ => ind_le_one _

theorem avg_split (hP : Ctx.ParamsOK C.P) (K : Nat) {f g : (D4 C → C.Ans) → Rat} (hf : ∀ H, f H ≤ 1) (hg : ∀ H, 0 ≤ g H)
    (h : ∀ H, ¬FatK K H → f H ≤ g H) : avg f ≤ avg g + C.deltaK K := by
  refine Rat.le_trans (avg_mono (g := fun H => g H + ind (FatK K H)) fun H => ?_) ?_
  · by_cases hH : FatK K H
    · have := hf H; have := hg H; rw [ind_true hH]; grind
    · have := h H hH; rw [ind_false hH]; grind
  · have := avg_fatK hP K
    rw [avg_add]; grind

theorem ivAdd_left_inj {a b : Block} {t j : Nat} (h : Ctx.ivAdd a t j = Ctx.ivAdd b t j) : a = b := by
  obtain ⟨h1, h3⟩ := pi_append_inj h
  obtain ⟨h1, h2⟩ := pi_append_inj h1
  rw [BitVec.add_left_inj] at h1 h3
  ext i hi
  have e1 := congrArg (·.getLsbD (i - 96)) h1
  have e2 := congrArg (·.getLsbD (i - 32)) h2
  have e3 := congrArg (·.getLsbD i) h3
  simp only [BitVec.getLsbD_extractLsb'] at e1 e2 e3
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  by_cases a : i < 32
  · simpa [a] using e3
  by_cases b : i < 96
  · simpa [show i - 32 < 64 by omega, show 32 + (i - 32) = i by omega] using e2
  · simpa [show i - 96 < 32 by omega, show 96 + (i - 96) = i by omega] using e1

/-- A block is rarely one of the inputs `iv ⊞ s`. -/
theorem avg_mem_inputs {K : Nat} {Hf : D4 C → C.Ans} (h : ¬FatK K Hf) (mu : C.Mu) (l : List (Nat × Nat)) (x : Block) :
    avg (fun p => ind (x ∈ l.map fun tj => Ctx.ivAdd ((Hf (p, mu)).setWidth 128) tj.1 tj.2)) ≤ l.length * (K / 2 ^ 128) := by
  refine Rat.le_trans (avg_mono fun p => ind_mono (q := ∃ tj ∈ l,
    Ctx.ivAdd ((Hf (p, mu)).setWidth 128) tj.1 tj.2 = x) List.mem_map.1) (avg_ind_exists_le_mul l _ fun tj _ => ?_)
  obtain ⟨v, hv⟩ := surj_of_inj (f := fun iv => Ctx.ivAdd iv tj.1 tj.2) (fun _ _ => ivAdd_left_inj) x
  exact Rat.le_trans (avg_mono fun p => ind_mono fun e => ivAdd_left_inj (e.trans hv.symm)) (avg_ivK h mu v)

end Faest.Ideal.Link
