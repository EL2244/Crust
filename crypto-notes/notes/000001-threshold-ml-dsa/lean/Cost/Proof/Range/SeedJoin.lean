import Cost.Proof.Range.SeedQueries
import Cost.Proof.Range.Worlds
/-! # The layer for seeds over the solvers of the base game (`lean/Cost/Statement/RangeKeys.lean`) -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range.Seeds
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open Circuit Shape
open Cost.Nilas (left beside)
variable {F : Form} {G : Setting} {k g ρ : ℕ} {β γ I' α' : Type}

/-! ## Further oracles -/
instance : Faithful (More F.G) := ⟨fun x y e => by
  rcases x with x | ⟨a, b⟩ <;> rcases y with y | ⟨c, d⟩
  · exact congrArg _ (code_inj (α := Side F.G) e)
  · cases x <;> exact absurd (num.inj (pair.inj e).1) (by simp)
  · cases y <;> exact absurd (num.inj (pair.inj e).1) (by simp)
  · have := code_inj (α := Label F.G × (Fin 17 → Fq)) (pair.inj e).2; simp only [Prod.mk.injEq] at this; rw [this.1, this.2]⟩
instance : ∀ z : More F.G, Faithful z.Ans := fun | .side z => inferInstanceAs (Faithful z.Ans) | .draw .. => inferInstanceAs (Faithful (Blocks × (Fin 17 → Fq)))
instance : ∀ z : More G, Nonempty z.Ans := fun | .side z => by cases z <;> infer_instance | .draw .. => inferInstance
instance : ∀ z : More G, Countable z.Ans := fun | .side z => by cases z <;> infer_instance | .draw .. => inferInstance
instance : ∀ z : Side G, Countable z.Ans := fun z => by cases z <;> infer_instance
abbrev drawLaw (G : Setting) (_ : Draw G) : PMF (Blocks × (Fin 17 → Fq)) := unif _
def split (G : Setting) : Grouped (More.law (G := G)) (Side.law (G := G)) (drawLaw G) :=
  ⟨fun | .inl z => .side z | .inr z => .draw z.e z.σ, by rintro (x | ⟨_, _⟩) (y | ⟨_, _⟩) e <;> simp_all, fun | .inl _ | .inr _ => rfl, fun _ => PMF.map_id _, fun _ => PMF.map_id _⟩
def more : (x : Bytes ⊕ Side G) → Prog (Bytes ⊕ More G) (Plain G) (Range.Plain G x)
  | .inl y => call (R := Plain G) (.inl y) | .inr z => call (R := Plain G) (.inr (.side z))
def moreSigns : (x : (Bytes ⊕ Side G) ⊕ Bytes) → Prog ((Bytes ⊕ More G) ⊕ Bytes) (Signs G) (Range.Signs G x)
  | .inl (.inl y) => call (R := Signs G) (.inl (.inl y)) | .inl (.inr z) => call (R := Signs G) (.inl (.inr (.side z))) | .inr m => call (R := Signs G) (.inr m)
def drawPlain (z : Draw G) : Prog (Bytes ⊕ More G) (Plain G) (Blocks × (Fin 17 → Fq)) := call (R := Plain G) (.inr (.draw z.e z.σ))
def drawSigns (z : Draw G) : Prog ((Bytes ⊕ More G) ⊕ Bytes) (Signs G) (Blocks × (Fin 17 → Fq)) := call (R := Signs G) (.inl (.inr (.draw z.e z.σ)))
theorem longer_side (x : Bytes ⊕ Side G) : longer g (code x) = long g (code x) := if_neg (by rcases x with _ | _ | _ | _ <;> simp [code, Val.fst, Val.snd])
theorem plain_fits [Fine F] : ∀ (x : Bytes ⊕ More F.G) (r : Plain F.G x), (code r).size ≤ 2 ^ 21
  | .inl _, r => (out_size r).le.trans (by decide) | .inr (.side (.cm ..)), r => (Nilas.dig_size r).trans (by decide)
  | .inr (.side (.pad ..)), r => (cover_size r).trans (by decide) | .inr (.draw ..), r => (size_blocks r).trans (by decide)
  | .inr (.side (.g ..)), r => by have := Nilas.dig_size r.1; have := cover_size r.2; change (code r.1).size + (code r.2).size + 1 ≤ _; omega
theorem side_fits [Fine F] : ∀ (x : Bytes ⊕ Side F.G) (r : Range.Plain F.G x), (code r).size ≤ 2 ^ 17
  | .inl _, r => (out_size r).le.trans (by decide) | .inr (.cm ..), r => (Nilas.dig_size r).trans (by decide) | .inr (.pad ..), r => (cover_size r).trans (by decide)
  | .inr (.g ..), r => by have := Nilas.dig_size r.1; have := cover_size r.2; change (code r.1).size + (code r.2).size + 1 ≤ _; omega
theorem sim_more [Fine F] {T : β → γ → ℕ → Prop} {p : Prog _ (Range.Plain F.G) β} {m : Cost.Run γ} (h : Sim 0 (wire (Range.Plain F.G) g (long g)) T p m) :
    Sim 0 (wireAt ρ (Plain F.G) g (longer g)) T (p.via more) m := by
  induction h with
  | ret h => exact .ret h
  | @ask T x u k k' hc _ ih =>
    have f := congrArg (toll g (code x).size + ·) (longer_side (g := g) x)
    rcases x with y | z
    · exact Sim.ask (J := wireAt ρ (Plain F.G) g (longer g)) (x := .inl y) hc fun r w hr => (ih r w ⟨hr.1, hr.1 ▸ side_fits (F := F) (.inl y) r⟩).mono fun a y j u => (congrArg (fun n => T a y (j + n)) f).mpr u
    · exact Sim.ask (J := wireAt ρ (Plain F.G) g (longer g)) (x := .inr (.side z)) hc fun r w hr => (ih r w ⟨hr.1, hr.1 ▸ side_fits (.inr z) r⟩).mono fun a y j u => (congrArg (fun n => T a y (j + n)) f).mpr u
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
theorem sim_moreSigns {ζ} {T : β → γ → ℕ → Prop} {p : Prog _ (Range.Signs G) β} {m : Cost.Run γ} (h : Sim 0 (wireAt ρ (Range.Signs G) g (Range.signed g ζ)) T p m) :
    Sim 0 (wireAt ρ (Signs G) g (signed g ζ)) T (p.via moreSigns) m := by
  induction h with
  | ret h => exact .ret h
  | @ask T x u k k' hc _ ih =>
    have f (y : Bytes ⊕ Side G) : signed g ζ (pair (num 0) (code y)) = Range.signed g ζ (pair (num 0) (code y)) :=
      (if_neg (by simp [Val.fst])).trans ((longer_side y).trans (signed_left ..).symm)
    rcases x with (y | z) | y
    · exact Sim.ask (J := wireAt ρ (Signs G) g (signed g ζ)) (x := .inl (.inl y)) hc fun r w hr => (ih r w hr).mono fun a b j u =>
        (congrArg (fun n => T a b (j + (toll g (code (.inl (.inl y) : (Bytes ⊕ Side G) ⊕ Bytes)).size + n))) (f (.inl y))).mpr u
    · exact Sim.ask (J := wireAt ρ (Signs G) g (signed g ζ)) (x := .inl (.inr (.side z))) hc fun r w hr => (ih r w hr).mono fun a b j u =>
        (congrArg (fun n => T a b (j + (toll g (code (.inl (.inr z) : (Bytes ⊕ Side G) ⊕ Bytes)).size + n))) (f (.inr z))).mpr u
    · exact Sim.ask (J := wireAt ρ (Signs G) g (signed g ζ)) (x := .inr y) hc fun r w hr => (ih r w hr).mono fun a b j u =>
        (congrArg (fun n => T a b (j + (toll g (pair (num 1) (code y)).size + n))) ((if_pos rfl).trans (if_pos rfl).symm : signed g ζ (pair (num 1) (code y)) = Range.signed g ζ (pair (num 1) (code y)))).mpr u
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih

/-! ## The laws -/
section
variable {r : Row} {E : Fin G.f ↪ Party G} {S : Rep (Noted G (dealing G r k))} (hL : LayerLaw) (A : Full.Adversary G (dealing G r k)) (i : I')
include hL
theorem run_layer {Q' Q'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} (P : Base G I' Q' R' α') (ι : (x : Q') → Prog Q'' R'' (R' x)) (lo : Draw G → Prog Q'' R'' (Blocks × (Fin 17 → Fq))) :
    ∃ Y, Ladder.Same (P.run (Full.toBase E A) i) (aside (drawLaw G) Y) ∧
      ((layer E S).on (P.via ι) lo).run A i = Y.via fun | .inl x => ι x | .inr z => lo z := by
  refine ⟨_, .trans (.right _ fun y => .left (Prog.Same.serve (hL G r k E S A y.1) _ _) _) (.of_eq (run_aside P _ i)), ?_⟩
  have e {δ : Type} (p : Prog Q' R' δ) : (p.via (left fun _ : Draw G => Blocks × (Fin 17 → Fq))).via (fun | .inl x => ι x | .inr z => lo z) = p.via ι :=
    (Common.via_via ..).trans (congrArg (Prog.via · p) (funext fun x => Common.via_call ..))
  simp only [run_on, Common.via_bind, Common.via_serve, e]
  refine congrArg _ (funext fun y => congrArg (fun h => Prog.serve h _ _ >>= _) (funext fun x => funext fun s => ?_))
  rcases x with x | z
  exacts [(e _).symm, ((Common.via_map ..).trans (congrArg _ (Common.via_call ..))).symm]
theorem plain_law (P : Base G I' _ (Range.Plain G) α') :
    Ladder.Same (aside Side.law (P.run (Full.toBase E A) i)) (aside More.law (((layer E S).on (P.via more) drawPlain).run A i)) := by
  obtain ⟨Y, a, b⟩ := run_layer (E := E) (S := S) hL A i P more drawPlain
  rw [b]
  refine .trans (Prog.Same.map (Prog.Same.serve a _ _) _) (.trans ((split G).aside Y).symm (.of_eq (congrArg (fun f => aside More.law (Y.via f)) (funext ?_))))
  rintro ((y | z) | z) <;> rfl
theorem signs_law (P : Base G I' _ (Range.Signs G) α') : Ladder.Same (aside Side.law ((P.run (Full.toBase E A) i).via sorted))
    (aside More.law ((((layer E S).on (P.via moreSigns) drawSigns).run A i).via sorted)) := by
  obtain ⟨Y, a, b⟩ := run_layer (E := E) (S := S) hL A i P moreSigns drawSigns
  rw [b, Common.via_via]
  refine .trans (Prog.Same.map (Prog.Same.serve (Prog.Same.via a _) _ _) _) ?_
  rw [aside_via]
  refine .trans ((split G).aside _).symm (.of_eq (congrArg (aside More.law) ((Common.via_via ..).trans (congrArg (Prog.via · Y) (funext ?_)))))
  rintro (((y | z) | m) | z) <;> rfl
end

/-! ## The certificate -/
def queryFees (g : ℕ) (y : Val) : ℕ := if y.fst = num 1 then 1484 * g + 5000 else queryFee g y.snd + 12
theorem seeded_at [Roomy F] {V : View F} [Data V.Γ.Sig] [Data V.Γ.PK] {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] [Inj Q'] [Data I'] [Data α'] {more : Val → ℕ}
    {M N : Reduction} {P : Base V.G I' Q' R' α'} {φ : Shape} {n₀ w : ℕ} {fine fine' good f f' out room} {lo : Draw V.G → Prog Q' R' (Blocks × (Fin 17 → Fq))} {c : Code}
    {E : Fin V.G.f ↪ Party V.G} {S : Rep (Noted V.G (dealing V.G F.r k))}
    (C : Cert (wireAt (2 ^ 21) R' g more) M P Move.isHash fine Shows φ ⟨n₀, wide F, 2 ^ 17, w⟩ f (fun y => queryFee g (code y)) out room)
    (hc : ∀ z, Ex lib 0 (wireAt (2 ^ 21) R' g more) (pair (num 1) (code z)) (lo z) asCode c (1482 * g + 2000)) (hφ : ∀ t, φ.Writes keyBits t t w)
    (hS : ∀ s w, S s w → ∃ t rest, w = pair t rest ∧ seeds (.plain V) s.1.shown t)
    (D : Over (movePort (fun _ : Draw V.G => Blocks × (Fin 17 → Fq)) Move.isHash fine Shows (wide F) f (fun y => queryFee g (code y)) fun _ => 1482 * g + 2000)
      N (layer E S) Full.Move.isHash fine' good (.node (.table (num 0) seeded) (known (num 0))) ⟨2 ^ 47 + 2 ^ 30, wide F, 0, (F.N * F.Λ + 1) * 2 ^ 23⟩ 1
      f' (fun _ => 10) Eq fun s => #{e | s.1.shown e ≠ none} * 2 ^ 22 + 1) :
    Cert (wireAt (2 ^ 21) R' g more) (stacked N M isQuery c (seedAns M.ans c)) ((layer E S).on P lo) Full.Move.isHash fine' good (atop φ)
      ⟨n₀ + (2 ^ 47 + 2 ^ 30) + 20, wide F, 2 ^ 21, (F.N * F.Λ + 1) * 2 ^ 23 + (2 * 1 + 1) * w + 1⟩ (fun y => f' y + 30) (fun y => queryFees g (code y))
      (fun a => out a + (code a).size + 30) fun s => #{e | s.1.1.shown e ≠ none} * 2 ^ 22 + 1 + room s.2 + 1 :=
  Cert.over (z₁ := ⟨2 ^ 47 + 2 ^ 30, wide F, 2 ^ 21, (F.N * F.Λ + 1) * 2 ^ 23⟩) C wide_min tells_query hc hφ ⟨D.first, D.host, D.last, D.room⟩ (by rintro a _ rfl; omega) (fun _ => by omega)
    fun y s t hy ⟨u, v, e, h₁, h₂⟩ => by
      obtain ⟨t₁, rest, rfl, h₃⟩ := hS _ _ h₁
      subst e
      rcases y with x | ⟨l, σ⟩ | _ | _ | _ <;> try cases hy
      · obtain ⟨p, e, a⟩ := C.ans x s.2 v hy h₂
        refine ⟨p, ?_, (ex_zero (k := 3) rfl (a.after (k := 7) rfl)).mono (fun _ _ => sized_le (show 2 ^ 17 ≤ 2 ^ 21 by decide))
          (by change _ ≤ if num 0 = num 1 then _ else queryFee g (code x) + 12; rw [if_neg (by simp)]; omega)⟩
        have e' : (layer E S).host (.base x) s.1 = (·, s.1) <$> call (R := Under V.G) (.inl x) := by cases x <;> first | rfl | cases hy
        change _ <$> ((layer E S).host (.base x) s.1).serve _ _ = _
        rw [e', Common.serve_map, Common.serve_call, Plays.mid, e]; simp only [Functor.map_map]; rfl
      · refine ⟨(seedAt s.1.1.shown (l, σ)).elim (lo ⟨l, σ⟩) pure, ?_, (seed_ex (j := 1) h₃ (fun _ => ⟨_, _, rfl, rfl, le_rfl⟩) l σ (hc ⟨l, σ⟩)).mono (fun _ _ => id)
          (by rw [queryFees, if_pos (by rfl)]; omega)⟩
        simp only [Plays.on, layer, Full.plays, seedAt]
        cases (s.1.1.shown l).filter (·.1 = σ)
        · exact (bind_bind ..).trans ((bind_bind ..).trans rfl)
        · rfl
end Cost.Range.Seeds
