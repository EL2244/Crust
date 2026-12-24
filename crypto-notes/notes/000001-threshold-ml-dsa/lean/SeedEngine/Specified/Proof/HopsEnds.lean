import SeedEngine.Specified.Proof.HopsEndsLow
/-! The run over basic calls has the properties that the hops ask for. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α β σ : Type}
variable {X : G.Profile} {I : Intake G} {k : HopsCode S σ} {fx : σ → σ} {st : Staging G σ} {Inv : Set G.Dg → σ → Prop} {short : Finset G.Tail}

/-- The call goes to the hash. -/
def hopsEndsHash : G.Call → Bool
  | .hash _ => true
  | _ => false

/-- The call is a step of an honest party that may call the hash. -/
def hopsEndsStep : G.Call → Bool
  | .start .. | .join .. | .reply .. => true
  | _ => false

theorem hopsEnds_named_serve (fit : HopsFit short k fx st Inv) (p : Prog G.Call (Call.Ans G) α) {D : Set G.Dg} {s : σ} (h : Inv D s) :
    HopsNamed (p.serve k s) D fun r D' => Inv D' r.2 := by
  induction p generalizing D s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b h
  | ask c f ih => exact HopsNamed.bind (fit.named D s c h) fun r D' _ e => ih r.1 e

theorem hopsEnds_blind_serve (fit : HopsFit short k fx st Inv) {p : Prog G.Call (Call.Ans G) α} (hp : p.Calls hopsEndsHash 0)
    {D : Set G.Dg} {s : σ} (h : Inv D s) : HopsBlind short (p.serve k s) := by
  induction p generalizing D s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (hp b) h
  | ask c f ih =>
    refine HopsBlind.bind' (fit.blind D s c (fun z e => ?_) h) (fit.named D s c h).leaves fun r ⟨D', _, e⟩ =>
      ih r.1 (Prog.Calls.mono (hp.2 r.1) (Nat.zero_sub _).le) e
    subst e
    exact absurd hp.1 (by simp [hopsEndsHash])

theorem hopsEnds_code {p : HopsProg S α} {f : α → HopsRun S β} {D : Set G.Dg} {P : α → Set G.Dg → Prop} (b : HopsBlind short p)
    (n : HopsNamed p D P) (hf : ∀ a D', P a D' → HopsRunBlind short (f a) ∧ HopsRunNamed (f a) D') :
    HopsRunBlind short ((p.via fun q => call (R := HopsCore.Ans) (HopsCore.code q)) >>= f) ∧
      HopsRunNamed ((p.via fun q => call (R := HopsCore.Ans) (HopsCore.code q)) >>= f) D := by
  induction p generalizing D with
  | ret a => exact hf a D n
  | draw l t ih => exact ⟨fun x => (ih x (b x) (n x)).1, fun x => (ih x (b x) (n x)).2⟩
  | ask q t ih =>
    cases q with
    | inl z =>
      exact ⟨fun x => ⟨congrArg (fun p : HopsProg S α => (p.via fun q => call (R := HopsCore.Ans) (HopsCore.code q)) >>= f) (b x).1,
        (ih x (b x).2 (n x)).1⟩, fun x => (ih x (b x).2 (n x)).2⟩
    | inr u => exact ⟨fun x => (ih x (b x) (n.2 x)).1, n.1, fun x => (ih x (b x) (n.2 x)).2⟩

theorem hopsEnds_front (fit : HopsFit short k fx st Inv) (c : S.Act) (u : G.Desk × σ) {D : Set G.Dg} (h : Inv D u.2)
    {f : c.Ans × G.Desk × σ → HopsRun S β} (hf : ∀ r D', Inv D' r.2.2 → HopsRunBlind short (f r) ∧ HopsRunNamed (f r) D') :
    HopsRunBlind short (hopsFront X I k fx st c u >>= f) ∧ HopsRunNamed (hopsFront X I k fx st c u >>= f) D := by
  have go (c : G.Call) (hc : hopsEndsHash c = false) {f : Call.Ans G c × G.Desk × σ → HopsRun S β}
      (hf : ∀ r D', Inv D' r.2.2 → HopsRunBlind short (f r) ∧ HopsRunNamed (f r) D') :
      HopsRunBlind short (((fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X I c u.1).serve k u.2).via fun q =>
        call (R := HopsCore.Ans) (HopsCore.code q)) >>= f) ∧
      HopsRunNamed (((fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X I c u.1).serve k u.2).via fun q =>
        call (R := HopsCore.Ans) (HopsCore.code q)) >>= f) D := by
    have n : (intake X I c u.1).Calls hopsEndsHash 0 := by
      have := hopsEnds_intake (X := X) (I := I) (o := hopsEndsHash) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) c u.1
      rwa [hc] at this
    rw [bind_map_left]
    exact hopsEnds_code (hopsEnds_blind_serve fit n h) (hopsEnds_named_serve fit _ h) fun a D' e => hf _ D' e
  rcases c with c | ⟨i, z⟩ | n | ⟨a, x⟩ | z | ⟨i, n, v⟩
  · cases c with
    | fix t => exact hf _ D h
    | draw i => exact hf _ D h
    | hash z => exact ⟨fun a => (hf (a, u) D h).1, fun a => (hf (a, u) D h).2⟩
    | _ => exact go _ rfl hf
  · exact go _ rfl hf
  · exact ⟨fun _ => (hf _ D (fit.fix D _ h)).1, fun _ => (hf _ D (fit.fix D _ h)).2⟩
  · exact ⟨fun a => (hf (a, u) D h).1, fun a => (hf (a, u) D h).2⟩
  · exact ⟨fun a => (hf (a, u) D h).1, fun a => (hf (a, u) D h).2⟩
  · simp only [hopsFront]
    rcases clocked_cases (S := S) (st u.2 i n) i v with e | ⟨t, a, b, e⟩ <;> rw [e]
    · exact hf _ D h
    · refine ⟨fun _ => (hf _ D h).1, fun m U q => ?_, fun _ => (hf _ D h).2⟩
      subst q
      exact (show m = t.rid from b.2) ▸ fit.stage D _ i n t h a

theorem hopsEnds_run (fit : HopsFit short k fx st Inv) (A : S.Holder α) (u : G.Desk × σ) {D : Set G.Dg} (h : Inv D u.2) :
    HopsRunBlind short (Prod.fst <$> A.serve (hopsFront X I k fx st) u) ∧ HopsRunNamed (Prod.fst <$> A.serve (hopsFront X I k fx st) u) D := by
  induction A using Prog.induction_do generalizing u D with
  | hp a => exact ⟨trivial, trivial⟩
  | hs β l f ih => exact ⟨fun b => (ih b u h).1, fun b => (ih b u h).2⟩
  | hc c f ih =>
    rw [serve_seq, serve_call, map_bind]
    exact hopsEnds_front fit c u h fun r D' e => ih r.1 r.2 e

/-! ## Counts -/

theorem hopsEnds_go {o : G.Call → Bool} {o' : HopsQuery G → Bool} {o'' : HopsCore S → Bool} {w : ℕ}
    (h₁ : ∀ i n p y, o (.aside i n p y) = false) (h₂ : ∀ i n e e' y, o (.reply i n e y) = o (.reply i n e' y))
    (h₃ : ∀ c s, (k c s).Calls o' (w * (o c).toNat)) (h₄ : ∀ q, o'' (.code q) = o' q) (c : G.Call) (u : G.Desk × σ) :
    ((fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X I c u.1).serve k u.2).via fun q =>
      call (R := HopsCore.Ans) (HopsCore.code q)).Calls o'' (w * (o c).toNat) := by
  refine .map ((Prog.Calls.via (k := 1) (fun q => ?_) (Prog.Calls.serve h₃ (hopsEnds_intake h₁ h₂ c u.1) u.2)).mono (one_mul _).le)
  rw [one_mul, ← h₄]
  exact .call _

theorem hopsEnds_hashes (fit : HopsFit short k fx st Inv) {A : S.Holder α} {a b c : ℕ} (ha : A.Calls (Act.mark hopsEndsHash) a)
    (hb : A.Calls Act.hashes b) (hc : A.Calls (Act.mark hopsEndsStep) c) (s₀ : σ) :
    (hopsOuter X I k fx st s₀ A).Calls HopsCore.hashes (a + b + 2 * c) := by
  have := Prog.Calls.serve_sum (o' := HopsCore.hashes) (univ : Finset (Fin 3))
    ![Act.mark hopsEndsHash, Act.hashes, Act.mark hopsEndsStep] ![1, 1, 2] (h := hopsFront X I k fx st) (fun x u => ?_)
    (p := A) (m := ![a, b, c]) (fun i _ => by fin_cases i; exacts [ha, hb, hc]) (⟨0, fun _ _ => none⟩, s₀)
  · refine .map (this.mono (le_of_eq ?_))
    simp [Fin.sum_univ_three]
  have go (c : G.Call) := hopsEnds_go (X := X) (I := I) (o'' := HopsCore.hashes) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) fit.tails
    (fun _ => rfl) c u
  rw [Fin.sum_univ_three]
  rcases x with c | ⟨i, z⟩ | n | ⟨a, x⟩ | z | ⟨i, n, v⟩
  · cases c with
    | fix t => trivial
    | draw i => trivial
    | hash z => exact .map (.call_one _)
    | _ => exact go _
  · exact go _
  · exact .map (.call_zero rfl _)
  · exact .map (.call_zero rfl _)
  · exact .map (.call_one _)
  · exact .map (clocked_calls (.call_zero rfl _))

theorem hopsEnds_reads (fit : HopsFit short k fx st Inv) {A : S.Holder α} {m : ℕ} (hm : A.Calls Act.reads m) (s₀ : σ) :
    (hopsOuter X I k fx st s₀ A).Calls HopsCore.reads (3 * Fintype.card G.Sets * m) := by
  refine .map (Prog.Calls.serve (fun x u => ?_) hm _)
  have go (c : G.Call) := hopsEnds_go (X := X) (I := I) (o'' := HopsCore.reads) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) fit.seeds
    (fun _ => rfl) c u
  have pos : 1 ≤ 3 * Fintype.card G.Sets * 1 := by
    have : 0 < Fintype.card G.Sets := Fintype.card_pos_iff.2 ⟨G.plus⟩
    omega
  rcases x with c | ⟨i, z⟩ | n | ⟨a, x⟩ | z | ⟨i, n, v⟩
  · cases c with
    | fix t => trivial
    | draw i => trivial
    | hash z => exact .map (.call_zero rfl _)
    | _ => exact go _
  · exact go _
  · exact .map (.call_zero rfl _)
  · exact .map ((Prog.Calls.call_one _).mono pos)
  · exact .map (.call_zero rfl _)
  · exact .map (clocked_calls ((Prog.Calls.call_one _).mono pos))

theorem hopsEnds : HopsEnds := by
  intro G _ Y S X I C F σ k fx st Inv short fit s₀ h α A
  refine ⟨hopsEnds_high fit.hash s₀ A, hopsEnds_low fit.hash s₀ A, (hopsEnds_run fit A _ h).1, (hopsEnds_run fit A _ h).2,
    fun N p m hN => ?_⟩
  have mark {o o' : G.Call → Bool} (e : ∀ c, o c → o' c) (c : S.Act) : Act.mark o c → Act.mark o' c := by
    cases c <;> first | exact e _ | exact id
  have ha : A.Calls (Act.mark hopsEndsHash) N.hashes := hN.1.1.of_le (mark fun c => by cases c <;> exact id)
  have hc : A.Calls (Act.mark hopsEndsStep) N.steps := hN.1.2.1.of_le (mark fun c => by cases c <;> exact id)
  have hm : A.Calls (Act.mark hopsEndsStep) m := hN.2.2.of_le fun c => by
    rcases c with c | _ | _ | _ | _ | _
    · cases c <;> first | exact id | exact fun _ => rfl
    all_goals exact nofun
  refine ⟨?_, (hopsEnds_hashes fit ha hN.2.1 hc s₀).mono ?_, hopsEnds_reads fit hN.2.2 s₀⟩
  · rcases le_total N.steps m with e | e
    · exact (hopsEnds_hashes fit ha hN.2.1 hc s₀).mono (by omega)
    · exact (hopsEnds_hashes fit ha hN.2.1 hm s₀).mono (by omega)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _

end SeedEngine.Specified.Proof
