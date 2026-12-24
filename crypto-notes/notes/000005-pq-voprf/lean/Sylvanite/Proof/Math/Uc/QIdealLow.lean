import Sylvanite.Proof.Math.Uc.QIdealInner
/-! The calls of the core, in both worlds. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {K : Kit S O}
  {M : Model Q R} {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] {X : Final.Simulator M (rom Q' R') Leak} {lim : ℕ∞} {α β γ : Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {v : Bool} {T : Triple → O}

variable (K X T) in
noncomputable def evS (A : M.Adv Srv (Srv.Ans Leak) β) (s : PSt X) : PMF (β × PSt X) :=
  (A.sim (stepP K X) s).eval T

@[simp] theorem evS_pure (a : β) (s) : evS K X T (.pure a) s = PMF.pure (a, s) := rfl
@[simp] theorem evS_pure' (a : β) (s) : evS K X T (pure a) s = PMF.pure (a, s) := rfl
@[simp] theorem evS_bind (c : M.Adv Srv (Srv.Ans Leak) β) (k : β → M.Adv Srv (Srv.Ans Leak) γ) (s) :
    evS K X T (c >>= k) s = (evS K X T c s).bind fun o => evS K X T (k o.1) o.2 := by simp [evS]
@[simp] theorem evS_map (c : M.Adv Srv (Srv.Ans Leak) β) (k : β → γ) (s) :
    evS K X T (k <$> c) s = (evS K X T c s).map fun o => (k o.1, o.2) := by simp [evS]
@[simp] theorem evS_coin (p : PMF β) (s) : evS K X T (coin p) s = p.map (·, s) := by
  simp [evS, coin]; rfl

theorem evS_hash (q : M.E ⊕ Q) (s : PSt X) : evS K X T (alone (ask q)) s =
    (exP K T (S.simStepO X s.1.1 (.inl q) s.1.2) s.2.1).map
      fun o => (o.1.1, (s.1.1, o.1.2), o.2, s.2.2 ∨ False) := by
  rw [evS, alone_ask, sim_ask]
  simp [stepP, Scheme.idealStepO, exP, Guess]

theorem evS_srv (q : Srv) (s : PSt X) : evS K X T (srv q) s =
    (exP K T (S.idealCallO X s.1.1 q s.1.2) s.2.1).map fun o =>
      (o.1.1, (S.note s.1.1 q o.1.1, o.1.2), o.2, s.2.2 ∨ Guess (M := M) s.1.1 o.1.2.2 (.inr q) o.1.1) := by
  rw [evS, srv, call, sim_ask]
  simp [stepP, Scheme.idealStepO, exP]

variable {ex : ℕ → Bytes → ℕ} {hs : List Triple} {f₀ F : Fn} {s : PSt X} {n : Inner (O := O) X}
  {u : Tr Q R}

variable (S) in
abbrev DM (ex : ℕ → Bytes → ℕ) (hs : List Triple) (s : PSt X) : Prop := Doom S ex hs s.1.1 s.1.2.2

variable (S T) in
def RM (ex : ℕ → Bytes → ℕ) (hs : List Triple) (f₀ : Fn) (s : PSt X) (n : Inner (O := O) X) (F : Fn)
    (u : Tr Q R) : Prop :=
  n.1 = (s.1.2.1, s.2.1) ∧ Rel S T ex hs f₀ s.1.1 s.1.2.2 n.2 F u.2

/-- One step under a book `b`. -/
theorem RM.step {b : Book} {x : X.σ × Final.Fn} {L g} (h : RM S T ex hs f₀ ((b, x), L, g) n F u) (q) :
    Lift (fun o o' => Doom S ex hs b o.1.2.2 ∨ (o.1.1 = o'.1.1.1 ∧
        ∀ g, RM S T ex hs f₀ ((b, o.1.2), o.2, g) o'.1.1.2 o'.1.2 o'.2)) 0
      (exP K T (S.simStepO X b q x) L) (exU K T (inner (S := S) X q n) F u) := by
  obtain ⟨⟨_, _⟩, g⟩ := n
  obtain ⟨e, h⟩ := h
  cases e
  exact (inner_lift h q L u.1).mono (fun _ _ e => e.imp_right fun e => ⟨e.1, fun _ => e.2⟩) le_rfl

theorem Rel.book {b b' : Book} {f g u} (h : Rel S T ex hs f₀ b f g F u) (h₁ : b'.keys = b.keys)
    (h₂ : b'.corrupt = b.corrupt) (h₃ : b'.seen = b.seen) (h₄ : b'.cnt = b.cnt)
    (hg : b.given ⊆ b'.given) (ht : b.tested ⊆ b'.tested) : Rel S T ex hs f₀ b' f g F u :=
  { h with
    keys := h₁ ▸ h.keys, cor := h₂ ▸ h.cor, seen := h₃ ▸ h.seen, cnt := h₄ ▸ h.cnt
    corF := h₂ ▸ h.corF, hid' := h₂ ▸ h.hid', cached := h₂ ▸ h.cached, tick := h₂ ▸ h₄ ▸ h.tick
    trace := fun n hn => (h.trace n hn).mono (h₂ ▸ fun _ a => a) (fun _ a => a) hg ht }

/-! ### An overdrawn account stays overdrawn -/

variable (K X T) in
def Keeps (A : M.Adv Srv (Srv.Ans Leak) β) : Prop :=
  ∀ ex hs s, DM S ex hs s → ∀ o ∈ (evS K X T A s).support, DM S ex hs o.2

theorem Keeps.pure (a : β) : Keeps K X T (.pure a) := fun _ _ _ h => by simpa using h
theorem Keeps.bind {c : M.Adv Srv (Srv.Ans Leak) β} {k : β → M.Adv Srv (Srv.Ans Leak) γ}
    (h : Keeps K X T c) (hk : ∀ a, Keeps K X T (k a)) : Keeps K X T (c >>= k) := fun ex hs s e o ho => by
  rw [evS_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨a, ha, ho⟩ := ho
  exact hk _ _ _ _ (h _ _ _ e a ha) o ho
theorem Keeps.map {c : M.Adv Srv (Srv.Ans Leak) β} (h : Keeps K X T c) (k : β → γ) :
    Keeps K X T (k <$> c) := h.bind fun _ => .pure _

theorem Keeps.hash (q : M.E ⊕ Q) : Keeps K X T (alone (ask q)) := fun ex hs s e a ha => by
  rw [evS_hash] at ha
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  exact e.grow (step_used o ho)

theorem Keeps.value (i t x) : Keeps K X T (srv (.value i t x)) := fun ex hs s e a ha => by
  rw [evS_srv] at ha
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  simp only [Scheme.idealCallO, exP_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨c, hc, ho⟩ := ho
  have := e.grow (step_used c hc)
  split_ifs at ho <;> simp [PMF.pure_map] at ho <;> subst ho <;> exact this

theorem Keeps.check (i t x y) : Keeps K X T (srv (.check i t x y)) := fun ex hs s e a ha => by
  rw [evS_srv] at ha
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  simp only [Scheme.idealCallO, exP_bind, PMF.mem_support_bind_iff, exP_read, PMF.pure_bind, exP_map,
    PMF.mem_support_map_iff] at ho
  obtain ⟨c, hc, d, hd, rfl⟩ := ho
  exact (e.grow (step_used c hc)).grow (step_used d hd)

theorem Keeps.values (i t) (xs : List Bytes) :
    Keeps K X T (xs.mapM fun x => Prod.snd <$> srv (M := M) (.value i t x)) := by
  induction xs with
  | nil => exact .pure _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact ((Keeps.value _ _ _).map _).bind fun _ => ih.bind fun _ => .pure _

/-! ### Programs that only hash and test -/

inductive Mild (hs : List Triple) {β : Type} : M.Adv Low (Low.Ans Leak) β → Prop
  | pure (a) : Mild hs (.pure a)
  | hash (q k) : (∀ r, Mild hs (k r)) → Mild hs (.query (.inl q) k)
  | test (p y k) : p ∈ hs → (∀ r, Mild hs (k r)) → Mild hs (.query (.inr (.test p y)) k)
  | sample {γ : Type} (p : PMF γ) (k) : (∀ r, Mild hs (k r)) → Mild hs (.sample p k)

theorem Mild.bind {c : M.Adv Low (Low.Ans Leak) β} {k : β → M.Adv Low (Low.Ans Leak) γ}
    (h : Mild hs c) (hk : ∀ a, Mild hs (k a)) : Mild hs (c >>= k) := by
  induction h with
  | pure a => exact hk a
  | hash q _ _ ih => exact .hash _ _ ih
  | test p y _ hp _ ih => exact .test _ _ _ hp ih
  | sample p _ _ ih => exact .sample _ _ ih
theorem Mild.map {c : M.Adv Low (Low.Ans Leak) β} (h : Mild hs c) (k : β → γ) : Mild hs (k <$> c) :=
  h.bind fun _ => .pure _
theorem Mild.alone (c : M.Prog β) : Mild hs (alone c : M.Adv Low (Low.Ans Leak) β) := by
  induction c with
  | pure a => exact .pure _
  | query q k ih => exact .hash _ _ ih
  | sample p k ih => exact .sample _ _ ih
theorem Mild.tests {e : Own S.St} (h : ∀ x ∈ e.xs, (e.i, e.tag, x) ∈ hs) (ys : List Bytes) :
    Mild hs (tests (M := M) e ys) := by
  refine Mild.map ?_ _
  have : ∀ xy ∈ (e.xs.zip ys).take S.nOut, (e.i, e.tag, xy.1) ∈ hs := fun xy a =>
    h _ (List.of_mem_zip (List.mem_of_mem_take a)).1
  generalize (e.xs.zip ys).take S.nOut = l at this
  induction l with
  | nil => exact .pure _
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (Mild.test _ _ _ (this x (.head _)) fun _ => .pure _).bind fun _ =>
      (ih fun a b => this a (.tail _ b)).bind fun _ => .pure _

variable (K X) in
noncomputable def lowH : ∀ q : (M.E ⊕ Q) ⊕ Low, Inner (O := O) X →
    SimProg (Wr K) (SumR (SumR M.RE R) (Low.Ans Leak) q × Inner (O := O) X)
  | .inl q, t => inner (S := S) X (.inl q) t
  | .inr q, t => lowIdeal (S := S) X q t

theorem onInner_eq (q c) (n : Inner (O := O) X) : onInner (W := Wr K) K X q (c, n) =
    (fun o => (o.1.1, o.1.2, o.2)) <$> (core (M := M) K q c).sim (lowH K X) n := by
  unfold onInner; congr 2

theorem test_lift (h : RM S T ex hs f₀ s n F u) {p : Triple} (hp : p ∈ hs) (y) :
    Lift (fun o o' => DM S ex hs o.2 ∨ (o.1.2 = o'.1.1.1 ∧ RM S T ex hs f₀ o.2 o'.1.1.2 o'.1.2 o'.2)) 0
      (evS K X T (srv (.check p.1 p.2.1 p.2.2 y)) s)
      (exU K T (lowIdeal (S := S) X (.test p y) n) F u) := by
  rw [evS_srv]
  refine Lift.map_left ?_
  simp only [Scheme.idealCallO, lowIdeal, exP_bind, exU_bind, exP_read, PMF.pure_bind, exP_map, exU_map]
  refine zero_add (0 : ℝ≥0∞) ▸ (RM.step h _).bind ?_
  rintro a - c - (e | ⟨e, r⟩)
  · refine Lift.of_forall fun o ho _ _ => .inl ?_
    obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact e.grow (step_used d hd)
  · have r := r False
    obtain ⟨m, e', fa⟩ := r.2.peek (K := K) (p := p)
      ((em _).imp_right (r.2.hid' p hp)) c.2.1
    rw [show c.2 = (c.2.1, c.2.2) from rfl, e', PMF.pure_bind, e]
    refine Lift.map_iff ((RM.step (g := False) (u := (c.2.1, m :: c.2.2)) ⟨r.1, r.2.cons fa⟩ _).mono ?_ le_rfl)
    exact fun _ _ e => e.imp_right fun e => ⟨rfl, (e.2 False).1,
      (e.2 False).2.book rfl rfl rfl rfl (fun _ a => a) (List.subset_cons_self ..)⟩

theorem hash_lift (h : RM S T ex hs f₀ s n F u) (q) :
    Lift (fun o o' => DM S ex hs o.2 ∨ (o.1 = o'.1.1.1 ∧ RM S T ex hs f₀ o.2 o'.1.1.2 o'.1.2 o'.2)) 0
      (evS K X T (alone (ask q)) s) (exU K T (inner (S := S) X (.inl q) n) F u) := by
  rw [evS_hash]
  exact Lift.map_left ((RM.step h _).mono (fun _ _ e => e.imp_right fun e => ⟨e.1, e.2 _⟩) le_rfl)

theorem wrap_query {G G' σ : Type} {RG : G → Type} {RG' : G' → Type}
    (k : ∀ q, σ → M.Adv G' RG' (RG q × σ)) (q) (c : _ → M.Adv G RG β) (s : σ) :
    wrap k (.query q c) s = wrapH k q s >>= fun o => wrap k (c o.1) o.2 := by
  simp only [wrap_eq]; rfl

theorem Mild.keeps {c : M.Adv Low (Low.Ans Leak) β} (h : Mild hs c) (l) :
    Keeps K X T (wrap lowReal c l) := by
  induction h generalizing l with
  | pure a => exact .pure _
  | hash q k _ ih => rw [wrap_query]; exact ((Keeps.hash q).map _).bind fun _ => ih _ _
  | test p y k _ _ ih => rw [wrap_query]; exact ((Keeps.check _ _ _ _).map _).bind fun _ => ih _ _
  | sample p k _ ih =>
    intro ex hs s e o ho
    obtain ⟨a, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih a l _ _ _ e o ho

theorem Mild.low {c : M.Adv Low (Low.Ans Leak) β} (h : Mild hs c) (l s) :
    ∀ o ∈ (evS K X T (wrap lowReal c l) s).support, o.1.2 = l := by
  induction h generalizing s with
  | pure a => simp
  | hash q k _ ih | test p y k _ _ ih =>
    simp only [wrap_query, wrapH, lowReal, evS_bind, evS_map, PMF.bind_map, PMF.mem_support_bind_iff]
    rintro o ⟨a, -, ho⟩
    exact ih _ _ o ho
  | sample p k _ ih =>
    intro o ho
    obtain ⟨a, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih a _ o ho

theorem Mild.lift {c : M.Adv Low (Low.Ans Leak) β} (hc : Mild hs c) (l)
    (h : RM S T ex hs f₀ s n F u) :
    Lift (fun o o' => o.1.2 = l ∧ (DM S ex hs o.2 ∨
        (o.1.1 = o'.1.1.1 ∧ RM S T ex hs f₀ o.2 o'.1.1.2 o'.1.2 o'.2))) 0
      (evS K X T (wrap lowReal c l) s) (exU K T (c.sim (lowH K X) n) F u) := by
  refine Lift.mono_support ?_ fun a ha b _ e => ⟨hc.low l s a ha, e⟩
  induction hc generalizing s n F u with
  | pure a => exact .pure (.inr ⟨rfl, h⟩)
  | hash q k hk ih =>
    simp only [wrap_query, wrapH, sim_query, evS_bind, evS_map, exU_bind, PMF.bind_map]
    refine zero_add (0 : ℝ≥0∞) ▸ (hash_lift h q).bind ?_
    rintro a - c - (e | ⟨e, r⟩)
    · exact Lift.of_forall fun o ho _ _ => .inl ((hk _).keeps l _ _ _ e o ho)
    · exact e ▸ ih _ r
  | test p y k hp hk ih =>
    simp only [wrap_query, wrapH, lowReal, sim_query, evS_bind, evS_map, exU_bind, PMF.bind_map]
    refine zero_add (0 : ℝ≥0∞) ▸ (test_lift h hp y).bind ?_
    rintro a - c - (e | ⟨e, r⟩)
    · exact Lift.of_forall fun o ho _ _ => .inl ((hk _).keeps l _ _ _ e o ho)
    · exact e ▸ ih _ r
  | sample p k _ ih => exact Lift.bind_same p fun a _ => ih a h

end Sylvanite.Final.Uc.Wrap
