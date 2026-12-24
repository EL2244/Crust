import SeedEngine.Specified.Witness.PassesKeyed
import SeedEngine.Specified.Statement.Whole
import SeedEngine.Setup.Proof.FeedsAfter
/-! # The honest batch over any set-up whose runs have stored -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Streaming
open SeedEngine.Setting (Has Counts Few)
open Setup.Setting (Serves Gate Look fromRun)
open Setup.Proof.Feed (value fromRun_still admitted)
open Setup.Proof.Stored (Still)
open SeedEngine.Proof.Honest (Hits)
open Keyed.Proof (Inv)
open Keyed (answering)
open scoped ENNReal
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P) {X : E.Profile}
  {I : Intake E} (F : P.Dg → S.short.Fn) {p : E.Plan} {wrap : E.H → ℕ → E.Msg → E.Str} {B β σ : Type} {RB : B → Type}
  (pre : Prog B RB β) (known : β → S.short.Streams) (run : E.H → P.Id) (z : E.H → P.Dg → Y.Beside)

/-- The holders of a list admit their runs in turn. -/
def admitEach : List E.H → Joint S P B RB Unit
  | [] => pure ()
  | j :: l => .ask (.inr (.admit j (run j))) fun _ => admitEach l

/-- Calls of the engine as calls of the environment. -/
def raised : (c : E.Call) → Joint S P B RB c.Ans
  | .draw i => .ask (.inr (.draw i (z i))) .ret
  | c => .ask (.inr (.run c)) .ret

variable (X p wrap) in
/-- The messages `pre` to the set-up, the admissions of all honest holders, and the honest batch. What the corrupt holders read comes from the
answers to the messages. -/
def jointRun : Joint S P B RB (Outcome E) := do
  let b ← pre.via fun c => .ask (.inl (.inl c)) .ret
  admitEach run (univ \ E.corrupt).toList
  batch X p wrap (raised z) (fun w => .ask (.inr (.hash w)) .ret) (known b)

/-- The set-up stands still. All honest holders have stored under one name on terms that fit, and all holders of a key read the same answers. -/
def Stored (h : (c : B ⊕ P.Look) → σ → PMF (Two RB Look.Ans c × σ)) (b : β) (u : σ) : Prop :=
  ∃ (look : (c : P.Look) → c.Ans) (n : P.Dg) (val : S.short.Streams), (∀ c, h (.inr c) u = .pure (look c, u)) ∧
    (∀ j ∉ E.corrupt, ∃ a, look (.result (run j)) = some a ∧ a.party = T.same j ∧ T.fits a.terms ∧ a.name = n) ∧
    (∀ j ∉ E.corrupt, ∀ w : E.Use, Has j w.key → value T F look j (run j) (.inl w) = val (.inl w)) ∧
    ∀ j ∈ E.corrupt, ∀ w : E.Use, Has j w.key → known b (.inl w) = val (.inl w)

variable {pre known run z}

omit [E.Chosen] in
theorem via_none {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool} {k : (c : Q) → Prog Q' R' (R c)} (h : ∀ c, (k c).Calls o 0)
    (q : Prog Q R α) : (q.via k).Calls o 0 := Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) h (.none _ 0)

omit [E.Chosen] in
theorem low_none {o} (h : ∀ c, o (.inl (.inl c)) = false) : (pre.via fun c => .ask (.inl (.inl c)) .ret : Joint S P B RB β).Calls o 0 :=
  via_none (fun c => by exact ⟨by simp [h c], fun _ => trivial⟩) _

theorem jointRun_count (hP : p.prog.Shape X) {o} {a₀ a b m : ℕ}
    (h₀ : (pre.via fun c => .ask (.inl (.inl c)) .ret : Joint S P B RB β).Calls o a₀) (h₁ : ∀ j m, o (.inr (.admit j m)) = false)
    (h₂ : ∀ c, (o (.inr (.run c))).toNat ≤ a) (h₃ : ∀ i z, (o (.inr (.draw i z))).toNat ≤ a)
    (h₄ : ∀ κ n, (o (.inr (.hash (.inr (.page κ n))))).toNat ≤ b) (hm : b = 0 ∨ ∀ l, ∑ i, (S.reach l).count i ≤ m) :
    (jointRun X p wrap pre known run z).Calls o (a₀ + a * p.calls + b * (Fintype.card E.Sets * m)) := by
  have adm : ∀ l, (admitEach (S := S) (B := B) (RB := RB) run l).Calls o 0 := fun l => by
    induction l with
    | nil => trivial
    | cons j l ih => exact Prog.Calls.bind (b := 0) (.call_zero (h₁ j _) 0) fun _ => ih
  refine .bind_le h₀ (fun _ => .bind (adm _) fun _ => batch_count (a := a) hP (fun c => ?_)
    (fun κ n => (Prog.Calls.call _).mono (h₄ κ n)) hm) ?_
  · cases c <;> first | exact (Prog.Calls.call _).mono (h₂ _) | exact (Prog.Calls.call _).mono (h₃ ..)
  · have := Nat.mul_le_mul_left a (Nat.sub_le p.calls 1); omega

/-- The run keeps to the counts of its batch, where a label has at most `b` pages. -/
theorem jointRun_counted (hP : p.prog.Shape X) {b : ℕ} (hb : ∀ l, ∑ i, (S.reach l).count i ≤ b) :
    Counted (jointRun X p wrap pre known run z) (counts p) (p.calls + Fintype.card E.Sets * b) p.calls ∧
      (jointRun X p wrap pre known run z).Calls (Top.mark Act.brings) p.calls := by
  have all {o} (h : ∀ c, o (.inl (.inl c)) = false) (h₁ : ∀ j m, o (.inr (.admit j m)) = false) (h₂ : ∀ w, o (.inr (.hash w)) = false) :
      (jointRun X p wrap pre known run z).Calls o p.calls := by
    simpa using jointRun_count (wrap := wrap) (known := known) (run := run) (z := z) (a := 1) (b := 0) (m := 0) hP (low_none h) h₁
      (fun _ => Bool.toNat_le _) (fun _ _ => Bool.toNat_le _) (fun _ _ => by simp [h₂]) (.inl rfl)
  have one {o : S.Act → Bool} (h : ∀ w, o (.hash w) = false) := all (o := Top.mark o) (fun _ => rfl) (fun _ _ => rfl) h
  refine ⟨⟨⟨one fun _ => rfl, one fun _ => rfl, one fun _ => rfl, one fun _ => rfl, ?_⟩, ?_, one fun _ => rfl⟩, one fun _ => rfl⟩
  · simpa using Few.of_calls (f := Top.taken) (o := fun | .inr (.run _) => true | _ => false)
      (by rintro (_ | _ | _ | _ | _ | _) r h <;> first | rfl | cases h) (all (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl) ∅
  · simpa using jointRun_count (wrap := wrap) (known := known) (run := run) (z := z) (o := Top.mark Act.hashes) (a := 1) (b := 1) hP
      (low_none fun _ => rfl) (fun _ _ => rfl) (fun _ => Bool.toNat_le _) (fun _ _ => Bool.toNat_le _) (fun _ _ => le_rfl) (.inr hb)

/-- A class of calls that the code between the levels hands on as it gets them. -/
theorem gate_calls {o : (B ⊕ P.Look) ⊕ Top S P → Bool} {o' : (B ⊕ P.Look) ⊕ Down S P → Bool} (h₀ : ∀ c, o' (.inl (.inl c)) = o (.inl (.inl c)))
    (h₁ : ∀ c, o' (.inl (.inr c)) = false) (h₂ : ∀ n, o' (.inr (.fix n)) = false) (h₃ : ∀ c r, o' (.inr (.run c r)) = o (.inr (.run c)))
    (h₄ : ∀ i z, o' (.inr (.draw i z)) = false) (h₅ : ∀ i m a x, o' (.inr (.stream i m a x)) = false)
    (h₆ : ∀ w, o' (.inr (.hash w)) = o (.inr (.hash w))) (h₇ : ∀ i n u r, o' (.inr (.clock i n u r)) = false) (c) (t : Gate E P) :
    (gate (RB := RB) T c t).Calls o' (1 * (o c).toNat) := by
  have zero {c} (h : o' c = false) (n) : (.ask c .ret : Between S P B RB _).Calls o' n := Prog.Calls.call_zero h n
  rw [one_mul]
  rcases c with (c | _ | _) | _ | _ | _ | _ | _ | _
  · exact .map ((Prog.Calls.call _).mono (h₀ c ▸ le_rfl))
  · exact .map (zero (h₁ _) _)
  · refine .ite (.bind_le (b := 0) (zero (h₁ _) 0) (fun a => ?_) (Nat.zero_le _)) (.map (zero (h₁ _) _))
    cases a
    exacts [trivial, .ite trivial (.map (zero (h₁ _) _))]
  · exact .map ((Prog.Calls.call _).mono (h₃ _ _ ▸ le_rfl))
  · exact .ite (.map (zero (h₄ ..) _)) trivial
  · refine .bind_le (b := 0) (zero (h₁ _) 0) (fun a => ?_) (Nat.zero_le _)
    cases a
    exacts [trivial, .ite (.map (zero (h₂ _) _)) trivial]
  · simp only [gate]
    split
    exacts [.ite (.map (zero (h₅ ..) _)) trivial, trivial]
  · exact .map ((Prog.Calls.call _).mono (h₆ _ ▸ le_rfl))
  · exact .map (zero (h₇ ..) _)

variable (X I) in
/-- The parties of the engine below this code. -/
def below : (c : (B ⊕ P.Look) ⊕ Down S P) → E.Real →
    Prog ((B ⊕ P.Look) ⊕ Y.Raw) (Two (Two RB Look.Ans) Y.Ans) (Two (Two RB Look.Ans) Down.Ans c × E.Real)
  | .inl c, s => .ask (.inl c) fun a => .ret (a, s)
  | .inr c, s => parties X I (R := Two (Two RB Look.Ans) Y.Ans) (fun z => .ask (.inr z) .ret)
      (fromRun T F fun c => .ask (.inl (.inr c)) .ret) c s

theorem above_eq {α : Type} (A : Joint S P B RB α) :
    above T X I F A = aside Y.law (Prod.fst <$> (gated T A).serve (below T X I F) (.first (Classical.arbitrary _))) := rfl

theorem above_map {α γ : Type} (f : α → γ) (A : Joint S P B RB α) : above T X I F (f <$> A) = f <$> above T X I F A := by
  simp only [above_eq, aside, gated, serve_map, Functor.map_map]

theorem fromRun_calls {Q : Type} {R : Q → Type} {o : Q → Bool} {look : (c : P.Look) → Prog Q R c.Ans} (h : ∀ c, (look c).Calls o 0) (j m l) :
    (fromRun T F look j m l).Calls o 0 := by
  unfold fromRun
  generalize S.short.keyOf l = a
  rcases a with U | a | U
  · exact .map (h _)
  · exact .map (h _)
  · dsimp only
    split_ifs
    exacts [.map (h _), trivial]

theorem below_calls (o : B → Bool) (ch : Bool) (c x) :
    (below (RB := RB) T X I F c x).Calls (Sum.elim (Sum.elim o fun _ => false) fun w => ch && rawChain w) (1 * Bool.toNat (match c with
      | .inl (.inl c) => o c
      | .inr (.run ..) => ch
      | .inr (.hash w) => ch && rawChain w
      | _ => false)) := by
  let o' : (B ⊕ P.Look) ⊕ Y.Raw → Bool := Sum.elim (Sum.elim o fun _ => false) fun w => ch && rawChain w
  have st (j m l) := fromRun_calls T F (R := Two (Two RB Look.Ans) Y.Ans) (o := o') (look := fun c => .ask (.inl (.inr c)) .ret)
    (fun c => ⟨le_rfl, fun _ => trivial⟩) j m l
  have hh (w : Y.Raw) : (.ask (.inr w) .ret : Prog _ (Two (Two RB Look.Ans) Y.Ans) _).Calls o' (rawChain w).toNat :=
    (Prog.Calls.call _).mono (by cases ch <;> simp [o'])
  rw [one_mul]
  have un (r : E.H → Option P.Id) (j l) : ((r j).elim (pure (Classical.arbitrary _)) (fromRun T F (fun c => .ask (.inl (.inr c)) .ret) j · l) :
      Prog _ (Two (Two RB Look.Ans) Y.Ans) (S.short.Ans l)).Calls o' 0 := by cases r j; exacts [trivial, st ..]
  rcases c with (c | c) | _ | ⟨c, r⟩ | _ | _ | w | ⟨i, n, u, r⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
  · have un := un r
    cases ch
    · have zero {α : Type} (q : Y.Code α) : (q.via fun w => .ask (.inr w) .ret : Prog _ (Two (Two RB Look.Ans) Y.Ans) _).Calls o' 0 :=
        via_none (fun w => by exact ⟨le_rfl, fun _ => trivial⟩) _
      cases c <;> first | exact trivial | exact via_none (fun
        | .inl _ => zero _
        | .inr _ => .map (.bind (a := 0) (b := 0) (un ..) fun _ => zero _)) _
    · cases c <;> first | exact trivial | exact step_chain hh un ..
  · exact salted_chain hh ..
  · exact .map (.bind (a := 0) (b := 0) (st ..) fun _ => code_chain hh (lengthen_chain ..))
  · exact .map (.call _)
  · exact .map (Proof.clocked_calls (.bind (a := 0) (b := 0) (un r ..) fun _ => code_chain hh (lengthen_chain ..)))

theorem inner_calls (o : B → Bool) (ch : Bool) {α : Type} {A : Joint S P B RB α} {n : ℕ} (hA : A.Calls (fun
      | .inl (.inl c) => o c
      | .inr (.run _) => ch
      | .inr (.hash w) => ch && rawChain w
      | _ => false) n) (x) :
    (Prod.fst <$> (gated T A).serve (below T X I F) x).Calls (Sum.elim (Sum.elim o fun _ => false) fun w => ch && rawChain w) n :=
  (Prog.Calls.serve (below_calls T F o ch) (Prog.Calls.serve (gate_calls T (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) fun _ _ _ _ => rfl) hA _).map x).map.mono (by simp)

section Hosts
variable {h : (c : (B ⊕ P.Look) ⊕ Y.Raw) → σ → PMF (Two (Two RB Look.Ans) Y.Ans c × σ)}

variable (X I h) in
/-- The host that the environment sees. -/
abbrev top := Common.under (Common.under h (below T X I F)) (gate T)

theorem below_low (c x u) : Common.under h (below T X I F) (.inl c) (x, u) = (h (.inl c) u).map fun r => (r.1, x, r.2) := by
  show (PMF.bind _ _).map _ = _
  rw [PMF.map_bind]
  exact congrArg _ (funext fun _ => PMF.pure_map ..)

theorem top_down {t x u} {c : Top S P} {d : Down S P} {f : d.Ans → c.Ans} (e : gate (RB := RB) T (.inr c) t = (f ·, t) <$> .ask (.inr d) .ret) :
    top T X I F h (.inr c) (t, x, u) = (lawWith h (below T X I F (.inr d) x) u).map fun r => (f r.1.1, t, r.1.2, r.2) := by
  rw [top, Common.under, e, lawWith_map, Setup.Proof.Stored.lawWith_one, Common.under, PMF.map_comp, PMF.map_comp]; rfl

theorem top_low (c t x u) : top T X I F h (.inl (.inl c)) (t, x, u) = (h (.inl (.inl c)) u).map fun r => (r.1, t, x, r.2) := by
  show (lawWith _ ((·, t) <$> Prog.ask _ .ret) _).map _ = _
  rw [lawWith_map, Setup.Proof.Stored.lawWith_one, below_low, PMF.map_comp, PMF.map_comp]; rfl

theorem top_messages (pre : Prog B RB β) (t x u) : lawWith (top T X I F h) (pre.via fun c => .ask (.inl (.inl c)) .ret) (t, x, u) =
    (lawWith (fun c u => h (.inl (.inl c)) u) pre u).map fun r => (r.1, t, x, r.2) := by
  rw [lawWith_via]
  simp only [Setup.Proof.Stored.lawWith_one]
  exact (lawWith_abs (fun u => (t, x, u)) (fun c u => (top_low T F c t x u).symm) pre u).symm

theorem top_admit {t : Gate E P} {x u j m a} (e : h (.inl (.inr (.result m))) u = .pure (some a, u))
    (k : a.party = T.same j ∧ T.fits a.terms ∧ (t.name = some a.name ∨ t.name = none ∧ ¬ t.shown a.name)) :
    top T X I F h (.inr (.admit j m)) (t, x, u) = .pure ((), admitted t j m a.name, { x with known := some fun _ => x.hid }, u) := by
  show (PMF.bind (Common.under h (below T X I F) (.inl (.inr (.result m))) (x, u)) _).map _ = _
  rw [below_low, e, PMF.pure_map, PMF.pure_bind]
  simp only [Prog.bind_ret_left, if_pos k, lawWith_map, Setup.Proof.Stored.lawWith_one]
  exact (congrArg _ (congrArg _ (PMF.pure_map ..))).trans (by rw [PMF.pure_map, PMF.pure_map]; rfl)

theorem admit_all {u n} {look : (c : P.Look) → c.Ans} (still : ∀ c, h (.inl (.inr c)) u = .pure (look c, u)) (l : List E.H)
    (res : ∀ j ∈ l, ∃ a, look (.result (run j)) = some a ∧ a.party = T.same j ∧ T.fits a.terms ∧ a.name = n) (t : Gate E P) (x : E.Real)
    (ht : t.name = some n ∧ x.known = (some fun _ => x.hid) ∨ l ≠ [] ∧ t.name = none ∧ ¬ t.shown n) :
    ∃ t' : Gate E P, t'.name = some n ∧ (∀ j, t'.runs j = if j ∈ l then some (run j) else t.runs j) ∧
      lawWith (top T X I F h) (admitEach run l) (t, x, u) = .pure ((), t', { x with known := some fun _ => x.hid }, u) := by
  induction l generalizing t x with
  | nil =>
    obtain ⟨a, b⟩ := ht.resolve_right fun c => c.1 rfl
    exact ⟨t, a, fun _ => (if_neg List.not_mem_nil).symm, by rw [← b]; rfl⟩
  | cons j l ih =>
    obtain ⟨a, k, a₁, a₂, rfl⟩ := res j (.head _)
    obtain ⟨t', b₁, b₂, b₃⟩ := ih (fun i hi => res i (.tail _ hi)) (admitted t j (run j) a.name) { x with known := some fun _ => x.hid }
      (.inl ⟨rfl, rfl⟩)
    refine ⟨t', b₁, fun i => ?_, ?_⟩
    · rw [b₂]
      by_cases c : i = j <;> by_cases d : i ∈ l <;> simp [admitted, c, d]
    · rw [admitEach, lawWith, top_admit T F ((still _).trans (by rw [k])) ⟨a₁, a₂, ht.imp And.left And.right⟩, PMF.pure_bind]
      exact b₃
end Hosts

variable {h : (c : B ⊕ P.Look) → σ → PMF (Two RB Look.Ans c × σ)}

/-- The batch passes over each set-up that has stored after the messages, but for a node or a short stream. -/
theorem above_passes {N : E.Matching} (ok : E.Ok) (good : p.prog.Good N X) (fits : p.Fits X) (no : ∀ t a, ¬ p.Refused t a)
    (hw : Wraps p wrap I) {η : ℝ} (hη : Suffices X η) {u₀ : σ}
    (st : ∀ r ∈ (lawWith h (pre.via fun c => .ask (.inl c) .ret) u₀).support, Stored T F known run h r.1 r.2) :
    mean (lawWith h (above T X I F (jointRun X p wrap pre known run z)) u₀) (fun r => ind (¬ Done p r.1)) ≤
      p.calls * (p.prog.nodeChance + .ofReal η) := by
  have some' : ∃ j, j ∉ E.corrupt := by
    have a := (card_le_card ok.within).trans_eq E.plus.2
    have b := good.shape.preparers.2
    exact (exists_mem_notMem_of_card_lt_card (s := E.corrupt) (t := p.prog.preparers) (by omega)).imp fun _ h => h.2
  rw [above_eq]
  refine fails_le _ h _ u₀ (¬ Done p ·) _ rawChain (hits_rare hη (fits.parse p.salt fun _ _ => rfl) good.shape.fair) ?_ one_le_calls
    fun g hg r hr => not_not.2 ?_
  · refine (inner_calls T F (fun _ => false) true (n := p.calls) ?_ _).of_le (by rintro ((_ | _) | _) h <;> exact h)
    exact (jointRun_count (a := 1) (b := 0) (m := 0) good.shape (low_none fun _ => rfl)
      (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (.inl rfl)).mono (by simp)
  let h₁ (c : (B ⊕ P.Look) ⊕ Y.Raw) (u : σ) := lawWith h (answering g c) u
  rw [lawWith_via] at hr
  obtain ⟨r₁, h1, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_serve, PMF.mem_support_map_iff] at h1
  obtain ⟨r₂, h2, rfl⟩ := h1
  obtain ⟨r₃, h3, rfl⟩ := mem_lawWith_map.1 h2
  rw [lawWith_serve, PMF.mem_support_map_iff] at h3
  obtain ⟨r₄, h4, rfl⟩ := h3
  generalize Classical.arbitrary E.Table = t₀ at h4
  change r₄ ∈ (lawWith (top T X I F h₁) _ (⟨none, fun _ => none, fun _ => False⟩, .first t₀, u₀)).support at h4
  obtain ⟨y, hy, h4⟩ := mem_lawWith_seq.1 h4
  rw [top_messages, PMF.mem_support_map_iff] at hy
  obtain ⟨⟨b, u⟩, hy, rfl⟩ := hy
  obtain ⟨look, n, val, still, res, agree, hk⟩ := st (b, u) (by
    rw [lawWith_via]
    simpa only [h₁, answering, lawWith_call, Setup.Proof.Stored.lawWith_one] using hy)
  have still₁ (c) : h₁ (.inl (.inr c)) u = .pure (look c, u) := (lawWith_call ..).trans (still c)
  obtain ⟨t, tn, tr, e⟩ := admit_all (X := X) (I := I) T F still₁ (univ \ E.corrupt).toList (fun j hj => res j (by simpa using hj))
    ⟨none, fun _ => none, fun _ => False⟩ (.first t₀) (.inr ⟨some'.elim fun j hj => List.ne_nil_of_mem (a := j) (by simpa using hj), rfl, id⟩)
  obtain ⟨y, hy, h4⟩ := mem_lawWith_seq.1 h4
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 (e ▸ hy)
  have i₀ : Inv X { Setting.Real.first t₀ with known := some fun _ => t₀ } := (Inv.first t₀).dressed t₀ fun _ => rfl
  have hash (w : Y.Raw) : lawWith h₁ (.ask (.inr w) .ret) u = .pure (g w, u) := Setup.Proof.Stored.lawWith_one ..
  have lift {γ : Type} {q} {l : PMF (γ × E.Real)} (k : lawWith h₁ q u = l.map (·, u)) :
      (lawWith h₁ q u).map (fun r => (r.1.1, t, r.1.2, r.2)) = l.map fun r => (r.1, t, r.2, u) := by rw [k, PMF.map_comp]; rfl
  refine batch_all (h := top T X I F h₁) (val := val) ok good fits hw no (acts_of g val good.shape (fun i => z i n) (fun x => (t, x, u))
    (·.2.1) (fun _ => rfl) fun c x hx => ?_) ?_ hk (fun r d e => hg (.inr (.chain r d e))) ⟨_, ⟨i₀, rfl⟩, rfl⟩ rfl r₄ h4
  · have st := lift (step_still (X := X) (I := I) val hash (under := fun j l => (t.runs j).elim (pure (Classical.arbitrary _))
      (fromRun T F (fun c => .ask (.inl (.inr c)) .ret) j · l)) (fun j hj w has => by
        rw [tr, if_pos (by simpa using hj), ← agree j hj w has]
        exact fromRun_still T F (h := h₁) (look := fun c => .ask (.inl (.inr c)) .ret)
          (fun c => (Setup.Proof.Stored.lawWith_one h₁ _ _).trans (still₁ c)) ..) c hx)
    have run' := top_down (X := X) (I := I) (h := h₁) T F (x := x) (u := u) (c := .run c) (d := .run c t.runs) (f := id) rfl
    cases c
    case fix =>
      exact (lawWith_call ..).trans (run'.trans
        ((PMF.pure_map ..).trans (PMF.pure_map (fun r : Unit × E.Real => (r.1, t, r.2, u)) ((), x)).symm))
    case draw i =>
      refine (lawWith_call ..).trans ?_
      by_cases c : i ∈ E.corrupt
      · have : gate (RB := RB) T (.inr (.draw i (z i))) t = pure (none, t) := if_neg (by rw [tr, if_neg (by simpa using c)]; simp)
        rw [top, Common.under, this, parties', salted, if_neg fun k => k.1 c]
        exact (PMF.pure_map ..).trans (PMF.pure_map (fun r : Option E.Dg × E.Real => (r.1, t, r.2, u)) (none, x)).symm
      · refine (top_down T F (f := id) (d := .draw i (z i n)) ?_).trans (lift (salted_still hash ..))
        exact (if_pos (by rw [tr, if_pos (by simpa using c)]; rfl)).trans (by rw [tn]; rfl)
    all_goals exact (lawWith_call ..).trans (run'.trans st)
  · rintro _ ⟨x, -, rfl⟩ w
    refine (lawWith_call ..).trans ((top_down T F (c := .hash w) (d := .hash w) (f := id) rfl).trans ?_)
    show (lawWith h₁ ((·, x) <$> Prog.ask (.inr w) .ret) u).map _ = _
    rw [lawWith_map, hash, PMF.pure_map, PMF.pure_map]; rfl

end SeedEngine.Specified.Witness
