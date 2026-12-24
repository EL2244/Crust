import NistP.Small.Aeneas.Join.Machines
import NistP.Small.Aeneas.Extra.Contract
import NistP.Small.Aeneas.Extra.Clean
/-! # From the theorems on the assembly to Further -/
namespace NistP.Small.Aeneas.Join
open _root_.Aeneas _root_.Aeneas.Std WP fastp Isa Isa.Core Isa.X86
set_option maxRecDepth 20000
variable {env : Isa.Core.Env} {p : Isa.Core.Program} {As : List Abi} {C : Curve} {X : Format C.p} {E D : Dump} {run : Mach} {c₀ : Call} {free more : Run → List ℕ} {deep : Run → ℕ} {all : List ℕ} {R : ℕ}

/-- Run i of the assembly keeps its promise; the one that reads eight digests leaves what it keeps as other runs that read digests do. -/
def Delivers (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (C : Curve) (E : Dump) (X : Format C.p) (i : ℕ) : Prop :=
  ∃ f, Small.Performs env p A (call (E.run i)) (if i = 98 then 100 else i) f ∧ ∀ x, Promise C E X i x (f x)

theorem says_head' {K ι i r} (lo : 20 ≤ i) (m : Meets C K ι i) (s : Says C K ι i r) : r.head? = some [0] ∨ r.head? = some [1] := by
  refine by_contra fun c => m fun r' => ?_
  have no {P : Prop} (h : r.head? = some [0] ∨ r.head? = some [1]) : P := absurd h c
  unfold Says at s ⊢
  split <;> (try omega) <;> simp only [Lift.Says, Lift.Lifts, Batch.Says, Written, Windowed, Spread, refusal] at s ⊢ <;> (try split at s <;> rename_i q <;> first | rw [if_pos q] | rw [if_neg q]) <;>
    (repeat (intro x; specialize s x)) <;> refine no ?_ <;> (try split at s) <;> (try casesm* Exists _, _ ∧ _) <;> subst r <;> first | exact .inl rfl | exact .inr rfl | (split <;> simp)

theorem promise_with {k i x y} (h : ∀ c, c % 10 ≠ 9 → k[c]? = E.constants[c]?) (c : Promise C E X i x y) : Promise C { E with constants := k } X i x y := by
  simpa only [Promise, consts_with h, run_with] using c

/-- P-384 has no third program for tables. -/
def wanted (E : Dump) : List ℕ := further.filter fun i => i != 56 || E.form.bits != 384

def fitRun (E : Dump) (i : ℕ) : Bool := let r := E.run i
  modest ({ r with entry := 0, stack := 0 }) && r.given.all (·.below r.nArg) && r.want.tail.all (seen r) && (!r.secret || r.keeps.isEmpty || i == 98) && brief r.prog
def fitMore (E : Dump) : Bool := 119 < E.constants.length && (wanted E).all (fitRun E) && (List.range 66).all fun l => fitRun (E.strided l) 98

theorem performs (fr : ∀ r : Run, (∃ v, r.consts = (paced E v).constants.zipIdx.map (·.swap)) → Shaped c₀ free more deep all r) {i} (lo : 20 ≤ i)
    (h : ∀ A ∈ As, ∀ v < 16, Delivers env p A (callOf c₀ free more deep) C (paced E v) X i) (fit : fitRun E i) (f5 : 119 < E.constants.length)
    (ext : Extern env p As c₀.entry c₀.stack run) : Aeneas.Performs C E X run all i := fun prog m t a b out ι ask G mt => by
  have s8 (r v) (c : r.consts = (paced E v).constants.zipIdx.map (·.swap)) : deep r % 8 = 0 := (fr r ⟨v, c⟩).2.2.2.2
  obtain ⟨A, hA, ext⟩ := ext prog m t a b out
  obtain ⟨f, pf, cf⟩ := h A hA (pace m) (by have : pace m / 16 = 0 := ask.constants.2; omega)
  have ru := run_with E (E.constants.set 119 (pace m)) i
  have ks : (paced E (pace m)).consts = E.consts := consts_with fun _ => set_spare rfl
  rw [ru] at pf
  simp only [fitRun, Bool.and_eq_true, List.all_eq_true] at fit
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := fit
  obtain ⟨control, rest, k⟩ := (within fr ⟨_, rfl⟩ (by exact g5) ext).performs (g := callOf c₀ free more deep _) (by
    have : (deep { E.run i with consts := (paced E (pace m)).constants.zipIdx.map (·.swap) } % 8 == 0) = (0 % 8 == 0) := by rw [s8 _ (pace m) rfl]
    unfold modest at g1 ⊢; exact this ▸ g1) pf (fits_of fr ask rfl)
  refine spec_mono k fun y ⟨y1, y2, y3, y4, y5⟩ => ?_
  have P := cf _ ι fun g hg => by
    rw [ru] at hg
    have := given_append (rest := control :: wl m.val ++ packed out.val (E.run i).out ++ rest) (args_length ask.tables ▸ g2 g hg) (G g hg)
    simpa only [List.append_assoc, List.cons_append] using this
  rw [ks, ru] at P
  simp only [List.append_assoc, List.cons_append, callOf] at y1 y3 y4
  refine ⟨y2, fun c hc => ?_, fun s => (kept_of fr ask.constants f5 rfl (y5 (.inl (Bool.eq_false_iff.2 s)))).1, ?_⟩
  · refine y5 ?_ c (List.mem_append_left _ (List.mem_append_right _ hc))
    cases s : (E.run i).secret
    · exact .inl s
    · simp only [s, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at g4
      rcases g4 with g | g
      · simp [g] at hc
      · exact .inr (by rw [if_pos g])
  · obtain ⟨r, sh, sy⟩ := P.1 mt
    dsimp only at sh
    rw [(run_consts i).2] at sh ⊢
    exact ⟨r, shows_results (List.all_eq_true.2 g3) sh (says_head' lo mt sy) y1 (y2.trans ask.out) y3 y4, sy⟩

theorem fine_strided (ok : E.Fine C R) (l) : (E.strided l).Fine C R := by
  have pl (x) : ∀ pos, (E.strided l).places pos x = E.places pos x := by
    induction x with
    | nil => exact fun _ => rfl
    | cons a x ih => exact fun pos => by simp only [Dump.places, ih]; rfl
  have h : (E.strided l).has = E.has := rfl
  have w (i) (hi : i ∈ [0, 1, 2, 12]) : ((E.strided l).run i).want = (E.run i).want := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp only [Dump.run, Dump.plain, h] <;> (try split) <;> simp only [Dump.make, pl] <;> rfl
  unfold Dump.Fine at ok ⊢
  rw [w 0 (by simp), w 1 (by simp), w 2 (by simp), w 12 (by simp)]
  exact ok

theorem further_range {i} (h : i ∈ further) : 20 ≤ i ∧ i < 98 := by
  simp only [further, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at h; omega

/-- What the theorems on the assembly give for the further runs, for each convention and each word PACE below 16 -/
def Supplies (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (C : Curve) (E : Dump) (X : Format C.p) : Prop :=
  (∀ i ∈ wanted E, Delivers env p A call C E X i) ∧ ∀ l ≤ 65, Delivers env p A call C (E.strided l) X 98

theorem further_of (fr : ∀ r : Run, (∃ v, r.consts = (paced E v).constants.zipIdx.map (·.swap)) → Shaped c₀ free more deep all r)
    (h : ∀ A ∈ As, ∀ v < 16, Supplies env p A (callOf c₀ free more deep) C (paced E v) X) (fit : fitMore E)
    (ext : Extern env p As c₀.entry c₀.stack run) : Further C E X run all := by
  simp only [fitMore, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at fit
  refine ⟨fun i hi => ?_, fun l hl => performs (E := E.strided l) fr (by decide) (fun A hA v hv => (h A hA v hv).2 l hl) (fit.2 l (by omega)) fit.1.1 ext⟩
  by_cases w : i ∈ wanted E
  · exact performs fr (further_range hi).1 (fun A hA v hv => (h A hA v hv).1 i w) (fit.1.2 i w) fit.1.1 ext
  · obtain ⟨rfl, b⟩ : i = 56 ∧ E.form.bits = 384 := by simpa [wanted, hi] using w
    exact fun _ _ _ _ _ _ _ _ _ mt => absurd (fun r met hs _ c => by rw [show E.consts.bits = 384 from b] at c; exact absurd c (by decide)) mt

/-- The free words of the dump do not matter. -/
theorem _root_.NistP.Small.Aeneas.Further.like {free} (h : Further C E X run free) {k : List ℕ} (len : k.length = E.constants.length) (same : ∀ c ∉ free, k[c]? = E.constants[c]?)
    (sp : ∀ c, c % 10 ≠ 9 → k[c]? = E.constants[c]?) : Further C { E with constants := k } X run free := by
  have one {E : Dump} {i} (len : k.length = E.constants.length) (same : ∀ c ∉ free, k[c]? = E.constants[c]?) (sp : ∀ c, c % 10 ≠ 9 → k[c]? = E.constants[c]?)
      (h : Aeneas.Performs C E X run free i) : Aeneas.Performs C { E with constants := k } X run free i := fun prog m t a b out ι ask G mt => by
    have co {m u} : Constant { E with constants := k } m free u ↔ Constant E m free u := by
      simp only [Constant, len]; exact and_congr_left' (forall₂_congr fun c _ => imp_congr_right fun f => by rw [same c f])
    rw [run_with] at ask G ⊢
    rw [consts_with sp] at mt ⊢
    exact spec_mono (h prog m t a b out ι ⟨ask.1, co.1 ask.2, ask.3, ask.4, ask.5, ask.6⟩ G mt) fun y ⟨a, b, c, d⟩ => ⟨a, b, fun s => co.2 (c s), d⟩
  exact ⟨fun i hi => one len same sp (h.runs i hi), fun l hl => one (E := E.strided l) len same sp (h.digests l hl)⟩

theorem x86_further {call cpu} (fit : fitMore D) (c : call = callOf c₀ free more deep)
    (fr : ∀ r : Run, (∃ v, r.consts = (paced D v).constants.zipIdx.map (·.swap)) → Shaped c₀ free more deep [109, 119, 129] r)
    (h : ∀ v < 16, Supplies env p sysV call C (paced D v) X) (ext : Extern env p [sysV] c₀.entry c₀.stack run) : Further C (forCpu D cpu) X run [109, 119, 129] := by
  subst c
  refine (further_of fr (List.forall_mem_singleton.2 h) fit ext).like (k := (forCpu D cpu).constants) (by simp [forCpu]) (fun c hc => ?_) (spare_cpu cpu)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, ne_comm (a := c)] at hc
  simp [forCpu, List.getElem?_set_ne, hc]

theorem fitRun_with (E : Dump) (k i) : fitRun { E with constants := k } i = fitRun E i := by
  simp only [fitRun, run_with]; rfl

/-- A machine that reads neither CPU nor PACE: k has the word MODE of cpu. -/
theorem a64_further {call g free deep cpu} {k : List ℕ} (fit : fitMore D) (c : call = callOf g free free deep)
    (fr : ∀ r, 109 ∈ free r ∧ 119 ∈ free r) (fc : ∀ (r : Run) l, free { r with consts := l } = free r)
    (dp : ∀ (r : Run) v, deep { r with consts := (k.set 119 v).zipIdx.map (·.swap) } = deep { r with consts := k.zipIdx.map (·.swap) })
    (sh : ∀ r : Run, r.consts = k.zipIdx.map (·.swap) → 0 < deep r ∧ (brief r.prog → deep r ≤ g.stack ∧ (g.stack - deep r) % 16 = 0) ∧ deep r % 8 = 0)
    (len : k.length = D.constants.length) (hk : ∀ c ∉ [109, 119], (forCpu D cpu).constants[c]? = k[c]?)
    (h : ∀ A ∈ As, Supplies env p A call C { D with constants := k } X) (ext : Extern env p As g.entry g.stack run) : Further C (forCpu D cpu) X run [109, 119] := by
  subst c
  have spare (c) (h : c % 10 ≠ 9) : k[c]? = D.constants[c]? := (hk c (by simp; omega)).symm.trans (spare_cpu cpu c h)
  have moved {E : Dump} (ek : E.constants = k) {A i} (v) (d : Delivers env p A (callOf g free free deep) C E X i) :
      Delivers env p A (callOf g free free deep) C (paced E v) X i := by
    obtain ⟨f, a, b⟩ := d
    refine ⟨f, ?_, fun x => promise_with (fun _ => set_spare rfl) (b x)⟩
    have same : callOf g free free deep { E.run i with consts := (paced E v).constants.zipIdx.map (·.swap) } =
        callOf g free free deep { E.run i with consts := E.constants.zipIdx.map (·.swap) } := by
      simp only [callOf, fc, filter_set (fr _).2 v E.constants 119 0 rfl]; rw [ek, dp]
    rwa [run_with, same, ← (run_consts i).1]
  refine (further_of (E := { D with constants := k }) (all := [109, 119]) (fun r ⟨v, e⟩ => ⟨by simp [(fr r).1], fun _ h => .inr h, by
      have := sh { r with consts := k.zipIdx.map (·.swap) } rfl
      rwa [← dp r v, ← e] at this⟩) (fun A hA v _ => ⟨fun i hi => moved rfl v ((h A hA).1 i hi), fun l hl => moved (E := Dump.strided { D with constants := k } l) rfl v ((h A hA).2 l hl)⟩) ?_ ext).like (k := (forCpu D cpu).constants) (by simp [forCpu, len]) hk fun c hc => hk c (by simp; omega)
  have e (l) : fitRun (Dump.strided { D with constants := k } l) 98 = fitRun (D.strided l) 98 := fitRun_with (D.strided l) k 98
  simpa only [fitMore, wanted, funext (fitRun_with D k), e, len] using fit

/-! ## From Serves, on the dumps without routines -/

/-- The trees of the further runs read inputs below rawBase only. -/
def cleanMore (E : Dump) : Bool := (wanted E).all (fun i => clean (Expect.program low E.consts i)) && (List.range 66).all fun l => clean (Expect.program low (E.strided l).consts 98)

theorem Supplies.of [Routines] {A call} (ok : E.Ok C R) (c : cleanMore E) (h : ∀ i ∈ wanted E, Serves env p A call C E R X i)
    (e : ∀ l ≤ 65, ∃ f, Small.Performs env p A (call ((E.strided l).run 98)) 100 f ∧ ∀ x, Computes C (E.strided l) R X 98 x (f x)) : Supplies env p A call C E X := by
  simp only [cleanMore, Bool.and_eq_true, List.all_eq_true, List.mem_range] at c
  refine ⟨fun i hi => ?_, fun l hl => let ⟨f, a, b⟩ := e l hl; ⟨f, a, fun x => (b x).further ⟨fine_strided ok.1 l, ok.2⟩ (by decide) (by decide) (c.2 l (by omega))⟩⟩
  obtain ⟨f, a, b⟩ := h i hi
  have := further_range (List.mem_filter.1 hi).1
  exact ⟨f, by rw [if_neg (by omega)]; rwa [Dump.runOf, if_pos (by omega)] at a, fun x => (b x).further ok this.1 (by omega) (c.1 i hi)⟩

theorem cleanMore_with {k} (sp : ∀ c, c % 10 ≠ 9 → k[c]? = E.constants[c]?) : cleanMore { E with constants := k } = cleanMore E := by
  have e (l) : (Dump.strided { E with constants := k } l).consts = (E.strided l).consts := consts_with (E := E.strided l) sp
  simp only [cleanMore, wanted, e, consts_with sp]

theorem run_choice (E : Dump) (c) {i} (lo : 20 ≤ i) : Dump.run { E with choice := c } i = E.run i := by
  have pl (l) : ∀ pos, Dump.places { E with choice := c } pos l = E.places pos l := by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => exact fun pos => by simp only [Dump.places, ih]; rfl
  have m (j a b k x y z s) (h : j ∉ [0, 1, 2, 15, 18]) : Dump.make { E with choice := c } j a b k x y z s = E.make j a b k x y z s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [Dump.make, Dump.place, pl, h, false_and, if_false, List.mem_cons, List.not_mem_nil, or_false]; rfl
  have bt (j) : Dump.batch { E with choice := c } j = E.batch j := by
    delta Dump.batch; dsimp only; split <;> simp only [m 99 _ _ _ _ _ _ _ (by decide)] <;> rfl
  have k : Dump.cells { E with choice := c } = E.cells := by funext x; cases x <;> rfl
  have q : Dump.plain { E with choice := c } i = E.plain i := by
    simp only [Dump.plain, Dump.lift, bt]; split <;> first | omega | rfl | (rw [m _ _ _ _ _ _ _ _ (by decide)] <;> rfl)
  simp only [Dump.run, q, k]
  congr 2
  split <;> first | rfl | omega

theorem says_choice (K : Consts) (a b o) {i} (lo : 20 ≤ i) (ι r) : Says C { K with base := a, times := b, opens := o } ι i r = Says C K ι i r := by
  unfold Says; split <;> first | omega | rfl

theorem Delivers.choice {A call i} (c) (lo : 20 ≤ i) (h : Delivers env p A call C E X i) : Delivers env p A call C { E with choice := c } X i := by
  have k : Dump.consts { E with choice := c } = { E.consts with base := Dump.has { E with choice := c } 2, times := Dump.has { E with choice := c } 3, opens := Dump.has { E with choice := c } 6 } := rfl
  simpa only [Delivers, Promise, Meets, run_choice E c lo, k, says_choice _ _ _ _ lo] using h

def unrouted (q : Run → Bool) (E : Dump) : Bool := (wanted E).all (fun i => !q (E.run i)) && (List.range 66).all fun l => !q ((E.strided l).run 98)

/-- A call that does not ask for the word CHOICE in these runs serves all sets of routines. -/
theorem Supplies.chosen {A call} (c) (h : Supplies env p A call C E X) {q : Run → Bool}
    (e : ∀ (r : Run) (D : Dump), q r = false → call { r with consts := (D.chosen c).constants.zipIdx.map (·.swap) } = call { r with consts := D.constants.zipIdx.map (·.swap) })
    (n : unrouted q E) : Supplies env p A call C (E.chosen c) X := by
  have one {E : Dump} {i} (lo : 20 ≤ i) (n : q (E.run i) = false) (h : Delivers env p A call C E X i) : Delivers env p A call C (E.chosen c) X i := by
    obtain ⟨f, a, b⟩ := h
    refine Delivers.choice (E := { E with constants := E.constants.set 169 c }) c lo ⟨f, ?_, fun x => promise_with (fun _ => set_spare rfl) (b x)⟩
    rw [run_with]; exact (e _ E n).symm ▸ (run_consts (E := E) i).1 ▸ a
  simp only [unrouted, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.mem_range] at n
  exact ⟨fun i hi => one (further_range (List.mem_filter.1 hi).1).1 (n.1 i hi) (h.1 i hi), fun l hl => one (E := E.strided l) (by decide) (n.2 l (by omega)) (h.2 l hl)⟩

theorem fitMore_chosen (c) (h : fitMore E) : fitMore (E.chosen c) := by
  have one {E : Dump} {i} (lo : 20 ≤ i) : fitRun (E.chosen c) i = fitRun E i := by
    rw [← fitRun_with E (E.constants.set 169 c)]; unfold fitRun; rw [← run_choice { E with constants := E.constants.set 169 c } c lo]; rfl
  simp only [fitMore, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨by simpa [Dump.chosen] using h.1.1, fun i hi => (one (further_range (List.mem_filter.1 hi).1).1).trans (h.1.2 i hi)⟩, fun l hl => (one (E := E.strided l) (by decide)).trans (h.2 l hl)⟩

end NistP.Small.Aeneas.Join
