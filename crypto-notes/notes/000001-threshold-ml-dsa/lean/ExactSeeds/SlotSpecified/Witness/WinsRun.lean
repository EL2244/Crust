import ExactSeeds.SlotSpecified.Witness.WinsForger
import ExactSeeds.SlotBatch.Proof.Prep.KeyHonest
import SeedEngine.Specified.Witness.PassesDealt
import SeedEngine.Specified.Witness.PassesFresh
/-! # The forger wins over each set-up that has stored -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Real Has asks engine)
open SeedEngine.Specified (Joint Top Intake Streaming Hashing Suffices above gate salted taking)
open SeedEngine.Specified.Witness
open SeedEngine.Setup.Setting (Serves Look fromRun)
open SeedEngine.Setup.Proof.Feed (value fromRun_still)
open SeedEngine.Keyed (answering)
open SeedEngine.Keyed.Proof (Inv dressed)
open SeedEngine.Proof.Honest (Hits)
open Joined.Witness.Keygen (Sync Tracks)
open Prep.Key.Honest (inView_eq showing_eq)
open Prep.Key.Design (program)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S}
/-- A host that holds the honest parties in its state moves as the engine does. -/
theorem like_of {σ : Type} {e : (c : S.E.Call) → σ → PMF (Call.Ans S.E c × σ)} {put : S.E.Real → σ} {proj : σ → S.E.Real}
    (pe : ∀ x, proj (put x) = x) {Q : S.E.Program} (one : ∀ x y, S.X.parse x = some y → y.prog = Q) {g val z t k}
    (he : ∀ c x, Inv S.X x ∧ x.known.isSome → e c (put x) =
      (parties' (S := Z.top) S.X (filling Z.fill₀) g val z c x).map fun r => (r.1, put r.2))
    (A : SeedEngine.Specified.Witness.Acts S.X (filling Z.fill₀) e (fun s => dressed (proj s) t k)
      (fun s => ∃ x, (Inv S.X x ∧ x.known.isSome) ∧ s = put x) Q (SeedEngine.Specified.Witness.typed g)) :
    Like e (fun s => dressed (proj s) t k) fun s => ∃ x, (Inv S.X x ∧ x.known.isSome) ∧ s = put x := by
  have still {c : S.E.Call} {a : c.Ans} {x} (hx : Inv S.X x ∧ x.known.isSome)
      (h : parties' (S := Z.top) S.X (filling Z.fill₀) g val z c x = .pure (a, x)) : e c (put x) = .pure (a, put x) := by
    rw [he c x hx, h, PMF.pure_map]
  refine ⟨A.keep, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c _ ⟨x, hx, rfl⟩ r hr
    by_cases f : SeedEngine.Keyed.Proof.IsFix c
    · obtain ⟨_, rfl⟩ := f; trivial
    have s := A.sim c _ ⟨x, hx, rfl⟩ f (fun Q' h => ?_) r hr
    · by_cases l : ∃ i n y v L, c = .reply i n y v ∧ x.runs i n = .live L
      · obtain ⟨i, n, y, v, L, rfl, l⟩ := l
        simp only [SeedEngine.Specified.Witness.taken, pe, show (dressed x t k).runs i n = _ from l, filling, List.foldlM_nil, pure_bind] at s
        have := fixed_leaves _ (engine_moves S.X _ _) _ s
        simp only [pe]
        exact this
      · rw [pe, (taking_plain l).2] at s
        simpa only [pe] using fixed_leaves _ (engine_moves S.X _ _) _ s
    · rw [pe] at h
      have going {i n L} (r : x.runs i n = .joining L ∨ x.runs i n = .live L) : L.req.prog = Q :=
        let ⟨_, _, _, p⟩ := hx.1.runs i n L r; one _ _ p
      cases c <;> simp only [Call.program] at h
      case start => obtain ⟨y, p, rfl⟩ := Option.map_eq_some_iff.1 h; exact one _ _ p
      case peek =>
        obtain ⟨y, p, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨-, -, _, _, a, b⟩ := hx.1.joined _ _ y p
        exact b ▸ one _ _ a
      case join | reply | verdict =>
        split at h
        · exact (Option.some.inj h).symm.trans (going (.inl ‹_›))
        · exact (Option.some.inj h).symm.trans (going (.inr ‹_›))
        · cases h
      all_goals cases h
  · rintro j n y v _ ⟨x, hx, rfl⟩ h
    rw [still (c := .join j n y v) hx (a := .stop)]
    · exact (PMF.mem_support_pure_iff _ _).2 rfl
    · rw [pe] at h
      cases c : x.runs j n <;> first | (simp only [parties', taking, asks, c]; rfl) | exact absurd ⟨_, c⟩ h
  · rintro j n y v _ ⟨x, hx, rfl⟩ h
    rw [still (c := .reply j n y v) hx (a := .stop)]
    · exact (PMF.mem_support_pure_iff _ _).2 rfl
    · rw [pe] at h
      cases c : x.runs j n <;> first | (simp only [parties', taking, asks, c]; rfl) | exact absurd ⟨_, c⟩ h
  · rintro j n y _ ⟨x, hx, rfl⟩ h
    rw [still (c := .verdict j n y) hx (a := ())]
    · exact (PMF.mem_support_pure_iff _ _).2 rfl
    · rw [pe] at h
      cases c : x.runs j n <;> first | (simp only [parties', taking, asks, c]; rfl) | exact absurd ⟨_, c⟩ h
  · rintro j n _ ⟨x, hx, rfl⟩ r hr
    rw [still (c := .result j n) hx (a := (x.runs j n).result) rfl, PMF.mem_support_pure_iff] at hr
    rw [hr]

variable (Z) in
/-- What the run needs: one program for all inputs, a plan that fits it, and streams of seeds on which no test refuses and the key is short. -/
structure Ready (p : S.E.Plan) (wrap : S.E.H → ℕ → S.E.Msg → S.E.Str) (t : S.E.Sets → S.E.Stream) (η : ℝ) : Prop where
  honest : S.E.corrupt = ∅
  ok : S.E.Ok
  order : ∃ y : S.K.Order, p.prog = program y ∧ p.prog.Good y.matching S.X
  one : ∀ x y, S.X.parse x = some y → y.prog = p.prog
  fits : p.Fits S.X
  lasting : ∀ s l, p.lasting s l = none
  lead : p.lead ∈ p.prog.targets
  wraps : Wraps p wrap (filling Z.fill₀)
  enough : Suffices S.X η
  good : ∀ a, ¬ p.Refused t a ∧ ∀ rid out, p.Passed t rid a out →
    ∃ u : Pair, (size u.1 ≤ 4 ∧ size u.2 ≤ 4) ∧ image (S.K.expandA (S.K.decode a).rho) u = (S.K.decode a).t.getD 0
  few : 0 < Γ.approvers
/-- Under each name and key the function gives these streams at the labels of seeds. -/
def Steady {D : Type} (F : D → Z.top.short.Fn) (Q : S.E.Program) (t : S.E.Sets → S.E.Stream) : Prop :=
  ∀ n κ rid U τ, (Z.top.read Q (.seed rid U) (Z.top.lengthened τ (.inl (.seed rid U)) (F n κ (.inl (.seed rid U))))).1 = t U

variable {P : SeedEngine.Setup.Setting} {B β σ : Type} {RB : B → Type} (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn)
  {z : S.E.H → P.Dg → Z.Y₀.Beside} {H : Bytes → Out} {p : S.E.Plan} {wrap t η} {pre : Prog B RB β} {run : S.E.H → P.Id} {cap strong}
theorem whole_count (sh : p.prog.Shape S.X) {o : Above Z P B → Bool} {n : ℕ}
    (h₀ : (pre.via fun c => .ask (.inl (.inl c)) .ret : Joint Z.top P B RB β).Calls o n) (h₁ : ∀ j m, o (.inr (.admit j m)) = false) {a : ℕ}
    (h₂ : ∀ c, (eng (RB := RB) z c).Calls o a) : (whole H ∅ cap strong (forger z H p wrap pre run)).Calls o (n + a * (2 * p.calls)) := by
  have adm : ∀ l, (admitEach (S := Z.top) (B := B) (RB := RB) run l).Calls o 0 := fun l => by
    induction l with
    | nil => trivial
    | cons j l ih => exact Prog.Calls.bind (b := 0) (.call_zero (h₁ j _) 0) fun _ => ih
  have hosts (x : S.Calls) (s : S.Memory × Unit) : (host (call (R := Call.Ans S.E)) ∅ idle x s).Calls (fun _ => true) (2 * true.toNat) := by
    rcases x with _ | x
    · exact .map ((Prog.Calls.call_one _).mono (by decide))
    obtain ⟨m, w⟩ := s
    cases x <;> simp only [host]
    case under kid x =>
      refine .ite (.map ?_) trivial
      rcases x with (_ | _) | _
      exacts [.map fun _ => trivial, .map fun _ => trivial, trivial]
    case verdict =>
      split
      · exact .bind (a := 1) (b := 1) (.call_one _) fun _ => .bind (b := 0) (.call_one _) fun a => by cases a <;> trivial
      · trivial
    case join | round => split <;> first | trivial | exact .map ((Prog.Calls.call_one _).mono (by decide))
    all_goals exact .map ((Prog.Calls.call_one _).mono (by decide))
  rw [whole_eq]
  refine .bind h₀ fun _ => .bind_le (adm _) (fun _ => .map (.via (o := fun _ => true) (k := a) (fun c => by simpa using h₂ c)
    (Prog.Calls.serve (o := fun _ => true) (k := 2) (fun c u => .map ?_) (untilVerdict_count sh _) _))) (by simp)
  exact (Prog.Calls.serve (o := fun _ => true) hosts (mirror_one _ c u.1) _).mono (by decide)

/-- The forger wins, but for a node or a short stream. -/
theorem wins_above (r : Ready Z p wrap t η) (steady : Steady F p.prog t) {h : (c : B ⊕ P.Look) → σ → PMF (Two RB Look.Ans c × σ)} {u₀ : σ}
    {known} (st : ∀ r ∈ (lawWith h (pre.via fun c => .ask (.inl c) .ret) u₀).support, Stored T F known run h r.1 r.2) :
    mean (lawWith h (keyed H ∅ cap strong T F (forger z H p wrap pre run)) u₀) (fun r => ind (¬ r.1)) ≤
      (2 * p.calls : ℕ) * (p.prog.nodeChance + .ofReal η) := by
  obtain ⟨y, ey, good⟩ := r.order
  have out (j : S.E.H) : j ∉ S.E.corrupt := r.honest ▸ notMem_empty j
  rw [keyed, above_eq]
  refine fails_le _ h _ u₀ (¬ ·) _ rawChain (hits_rare r.enough (r.fits.parse p.salt fun _ _ => rfl) good.shape.fair) ?_
    (by have := one_le_calls (p := p); omega) fun g hg w hr => not_not.2 ?_
  · refine (inner_calls T F (fun _ => false) true (n := 2 * p.calls) ?_ _).of_le (by rintro ((_ | _) | _) h <;> exact h)
    refine (whole_count (a := 1) good.shape (low_none fun _ => rfl) (fun _ _ => rfl) fun c => ?_).mono (by simp)
    cases c <;> first | trivial | exact .call_one _ | skip
    exact code_chain (hash := fun w => call (R := Above.Ans RB) (.inr (.hash w))) (fun w => (Prog.Calls.call _).mono (by simp)) (expand_chain _)
  let h₁ (c : (B ⊕ P.Look) ⊕ Z.Y₀.Raw) (u : σ) := lawWith h (answering g c) u
  rw [lawWith_via] at hr
  obtain ⟨r₁, h1, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_serve, PMF.mem_support_map_iff] at h1
  obtain ⟨r₂, h2, rfl⟩ := h1
  obtain ⟨r₃, h3, rfl⟩ := mem_lawWith_map.1 h2
  rw [lawWith_serve, PMF.mem_support_map_iff] at h3
  obtain ⟨r₄, h4, rfl⟩ := h3
  generalize Classical.arbitrary S.E.Table = t₀ at h4
  rw [whole_eq] at h4
  change r₄ ∈ (lawWith (SeedEngine.Specified.Witness.top T S.X (filling Z.fill₀) F h₁) _ (⟨none, fun _ => none, fun _ => False⟩, .first t₀, u₀)).support at h4
  obtain ⟨v, hv, h4⟩ := mem_lawWith_seq.1 h4
  rw [top_messages, PMF.mem_support_map_iff] at hv
  obtain ⟨⟨b, u⟩, hv, rfl⟩ := hv
  obtain ⟨look, n, val, still, res, agree, -⟩ := st (b, u) (by
    rw [lawWith_via]
    simpa only [h₁, answering, lawWith_call, SeedEngine.Setup.Proof.Stored.lawWith_one] using hv)
  have still₁ (c) : h₁ (.inl (.inr c)) u = .pure (look c, u) := (lawWith_call ..).trans (still c)
  obtain ⟨gt, tn, tr, e⟩ := admit_all (X := S.X) (I := filling Z.fill₀) T F still₁ (univ \ S.E.corrupt).toList
    (fun j hj => res j (out j)) ⟨none, fun _ => none, fun _ => False⟩ (.first t₀)
    (.inr ⟨List.ne_nil_of_mem (a := p.lead) (by simpa using out _), rfl, id⟩)
  obtain ⟨v, hv, h4⟩ := mem_lawWith_seq.1 h4
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 (e ▸ hv)
  have i₀ : Inv S.X { Real.first t₀ with known := some fun _ => t₀ } := (Inv.first t₀).dressed t₀ fun _ => rfl
  have hash (w : Z.Y₀.Raw) : lawWith h₁ (.ask (.inr w) .ret) u = .pure (g w, u) := SeedEngine.Setup.Proof.Stored.lawWith_one ..
  have lifts {γ : Type} {q} {l : PMF (γ × S.E.Real)} (k : lawWith h₁ q u = l.map (·, u)) :
      (lawWith h₁ q u).map (fun r => (r.1.1, gt, r.1.2, r.2)) = l.map fun r => (r.1, gt, r.2, u) := by rw [k, PMF.map_comp]; rfl
  let K := SeedEngine.Specified.Witness.top T S.X (filling Z.fill₀) F h₁
  have he (c x) (hx : Inv S.X x ∧ x.known.isSome) : lawWith K (eng z c) (gt, x, u) =
      (parties' (S := Z.top) S.X (filling Z.fill₀) g val (fun i => z i n) c x).map fun r => (r.1, gt, r.2, u) := by
    have st := lifts (step_still (X := S.X) (I := filling Z.fill₀) val hash (under := fun j l => (gt.runs j).elim (pure (Classical.arbitrary _))
      (fromRun T F (fun c => .ask (.inl (.inr c)) .ret) j · l)) (fun j hj w has => by
        rw [tr, if_pos (by simpa using hj), ← agree j hj w has]
        exact fromRun_still T F (h := h₁) (look := fun c => .ask (.inl (.inr c)) .ret)
          (fun c => (SeedEngine.Setup.Proof.Stored.lawWith_one h₁ _ _).trans (still₁ c)) ..) c hx)
    have run' := top_down (X := S.X) (I := filling Z.fill₀) (h := h₁) T F (x := x) (u := u) (c := .run c) (d := .run c gt.runs) (f := id) rfl
    cases c
    case fix => exact (PMF.pure_map (fun r : Unit × S.E.Real => (r.1, gt, r.2, u)) ((), x)).symm
    case draw i =>
      refine (lawWith_call ..).trans ((top_down T F (f := id) (d := .draw i (z i n)) ?_).trans (lifts (salted_still hash ..)))
      exact (if_pos (by rw [tr, if_pos (by simpa using out i)]; rfl)).trans (by rw [tn]; rfl)
    case hash v =>
      refine (code_still (g := g) (h := K) (fun w => ?_) _).trans ?_
      · refine (lawWith_call ..).trans ((top_down T F (c := .hash w) (d := .hash w) (f := id) rfl).trans ?_)
        show (lawWith h₁ ((·, x) <$> Prog.ask (.inr w) .ret) u).map _ = _
        rw [lawWith_map, hash, PMF.pure_map, PMF.pure_map]; rfl
      · rw [fixed_of (expand_pure g v), PMF.pure_map]
        exact (PMF.pure_map (fun r : Hash.Ans S.E v × S.E.Real => (r.1, gt, r.2, u)) (SeedEngine.Specified.Witness.typed g v, x)).symm
    all_goals exact (lawWith_call ..).trans (run'.trans st)
  have A := acts_of (H := fun c s => lawWith K (eng z c) s) g val good.shape (fun i => z i n) (fun x => (gt, x, u)) (·.2.1) (fun _ => rfl) he
  have L := like_of (Z := Z) (fun _ => rfl) r.one he A
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 h4
  rw [lawWith_via] at hv
  obtain ⟨path, -, sync⟩ := path_back (μ := copy₀ S) (m := ⟨0, fun _ => [], fun _ _ => none⟩) L _ (untilVerdict_only r.lasting (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) fun _ _ _ => rfl) ⟨_, ⟨i₀, rfl⟩, rfl⟩ ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl⟩ v hv
  have src (rid) : (values g val p.prog).table.src rid = t := funext fun U => by
    obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card (s := U.1) (t := p.prog.preparers) (by
      have a : 2 * S.E.f + 1 ≤ #p.prog.preparers := good.shape.preparers.2
      have b : #U.1 = S.E.f := U.2
      omega)
    obtain ⟨a, ea, -⟩ := res j (out j)
    have k := agree j (out j) (.seed rid U) hj
    simp only [value, show Z.top.short.keyOf (.inl (.seed rid U)) = .inl U from rfl, ea, Option.elim] at k
    show (Z.top.read p.prog (.seed rid U) (Z.top.lengthened (book g) (.inl (.seed rid U)) (val (.inl (.seed rid U))))).1 = _
    rw [← k]
    exact steady ..
  obtain ⟨rid, res', pass, held⟩ := untilVerdict_all (t := (values g val p.prog).table) r.honest A r.ok good r.fits r.wraps (fun r d e => hg (.inr (.chain r d e)))
    (fun rid a => src rid ▸ (r.good a).1) ⟨_, ⟨i₀, rfl⟩, rfl⟩ rfl (v.1.1, v.2) path
  rw [src] at pass
  obtain ⟨s, short, image'⟩ := (r.good _).2 _ _ pass
  obtain ⟨follows, -, d, pts, -, outs⟩ := pass
  have lead : p.Honest p.lead := ⟨r.lead, out _⟩
  have stored := sync.tracks p.lead 1
  have passed := (outs _ lead).symm.trans (held _ lead)
  dsimp only at passed stored
  cases c : (dressed v.2.2.1 (values g val p.prog).table (some fun _ => (values g val p.prog).table)).runs p.lead 1 <;>
    rw [c] at passed stored <;> try cases passed
  have shown : S.K.decode (p.prog.showing p.lead (p.prog.run (p.hand t) p.priv (p.prog.inView v.1.1.2.1) p.prog.span)
      fun x => some (v.1.1.2.1 x)) = S.K.decode v.1.1.2.1 := by
    rw [SeedEngine.Proof.Honest.run_span good.shape follows, ey, inView_eq, showing_eq]
    rfl
  replace stored := stored.2
  simp only [shown] at stored
  let kid := keyOf p v.1.2.1 v.1.1.2.1
  have k : ∃ s' : Pair, (size s'.1 ≤ 4 ∧ size s'.2 ≤ 4) ∧ image kid.pk.1.2 s' = kid.pk.2 := ⟨s, short, image'⟩
  refine ⟨⟨_, notMem_empty _, stored⟩, ?_, (SlotBatch.Witness.Join.start_attempts ∅ _).trans_le (Nat.zero_le _), ?_⟩
  · have := ExactSeeds.Witness.zeroSig_accepts H kid.pk.1 [] k.choose_spec.1.1 k.choose_spec.1.2
    rwa [k.choose_spec.2, ← show ExactSeeds.Witness.someKey kid.pk = k.choose from dif_pos k] at this
  · split_ifs
    · rintro ⟨_, -, _, k, -⟩
      exact List.not_mem_nil k
    · exact SlotBatch.Witness.Join.start_unsigned ∅ _ r.few _
end ExactSeeds.SlotBatch.Joined.Specified.Witness
