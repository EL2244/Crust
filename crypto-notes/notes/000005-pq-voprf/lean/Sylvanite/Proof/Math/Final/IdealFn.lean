import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Final.AverageRom
/-! The ideal world of POPRF with the random function as an oracle. -/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure

/-- Handlers that agree along a map of states. -/
theorem sim_map_state {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {σ τ α : Type}
    {h : ∀ q, τ → Comp Q' R' (R q × τ)} {h' : ∀ q, σ → Comp Q' R' (R q × σ)} (φ : σ → τ)
    (e : ∀ q s, h q (φ s) = (fun o => (o.1, φ o.2)) <$> h' q s) (c : Comp Q R α) (s : σ) :
    c.sim h (φ s) = (fun o => (o.1, φ o.2)) <$> c.sim h' s := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih => simp only [sim_query, e, map_def, bind_assoc', pure_bind', ih]
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s)

abbrev Table := Log Triple fun _ => Bytes
/-- Programs of the model `M'` that also read the random function. -/
abbrev FnProg {Q' R'} (M' : Model Q' R') := M'.Adv Triple fun _ => Bytes

namespace Scheme
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} (S : Scheme Q R Leak)
  {M : Model Q R} {M' : Model Q' R'} (X : Simulator M M' Leak) {α : Type}

/-- One value of the random function. -/
def readFn (p : Triple) : FnProg M' Bytes := call (RG := fun _ => Bytes) p

def readsFn (i : ℕ) (t : Bytes) : List Bytes → FnProg M' (List Bytes)
  | [] => .pure []
  | x :: xs => readFn (i, t, x) >>= fun y => (y :: ·) <$> readsFn i t xs

/-- `limited` over the oracle. The table in `f` is not used. -/
def limitedO (b : Book) (p : Triple) (f : Fn) : FnProg M' (Option Bytes × Fn) :=
  if p.1 ∈ b.corrupt ∨ p ∈ f.used then (some ·, f) <$> readFn p
  else if (f.used.countP fun u => (u.1, u.2.1) = (p.1, p.2.1)) < b.cnt p.1 p.2.1 * S.nOut then
    (some ·, { f with used := p :: f.used }) <$> readFn p
  else .pure (none, { f with refused := true })

def simStepO (b : Book) (q : (M.E ⊕ Q) ⊕ SimQ) (s : X.σ × Fn) :
    FnProg M' (SumR (SumR M.RE R) (SimQ.Ans Leak) q × (X.σ × Fn)) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> wrap (S.limitedO b) (X.step q s.1) s.2

def idealCallO (b : Book) : ∀ q : Srv, X.σ × Fn → FnProg M' (q.Ans Leak × (X.σ × Fn))
  | .key src, s => S.simStepO X b (.inr (.key src)) s
  | .corrupt i, s => S.simStepO X (S.note b (.corrupt i) none) (.inr (.corrupt i)) s
  | .upkeep i, s => S.simStepO X b (.inr (.upkeep i)) s
  | .start i t xs, s => S.simStepO X b (.inr (.start i t (xs.map List.length))) s
  | .finish j resp, s => S.simStepO X b (.inr (.finish j resp)) s
  | .eval i t req, s => S.simStepO X b (.inr (.accept i t req)) s >>= fun o =>
    if !o.1.2 then .pure ((o.1.1, none), o.2) else
    (fun o' => ((o.1.1, some o'.1), o'.2)) <$>
      S.simStepO X (b.answer (i, t, S.reqId req)) (.inr (.respond i t req)) o.2
  | .value i t x, s => S.simStepO X b (.inr (.permit i t x.length)) s >>= fun o =>
    if !o.1.2 then .pure ((o.1.1, none), o.2) else
    (fun y => ((o.1.1, some y), o.2)) <$> readFn (i, t, x)
  | .check i t x y, s => S.simStepO X b (.inr (.permit i t x.length)) s >>= fun o =>
    readFn (i, t, x) >>= fun y' =>
    (fun o' => ((o'.1, o.1.2 && decide (y' = y)), o'.2)) <$>
      S.simStepO X b (.inr (.verdict i t x.length y.length (o.1.2 && decide (y' = y)))) o.2
  | .session i t xs shown, s =>
    S.simStepO X b (.inr (.session i t (xs.map List.length))) s >>= fun o =>
    if !(o.1.2.2.2 && shown) then .pure ((o.1.1, o.1.2.1, o.1.2.2.1, none), o.2) else
    (fun ys => ((o.1.1, o.1.2.1, o.1.2.2.1, some ys), o.2)) <$> readsFn i t xs

def idealStepO : ∀ q : (M.E ⊕ Q) ⊕ Srv, Book × X.σ × Fn →
    FnProg M' (SumR (SumR M.RE R) (Srv.Ans Leak) q × (Book × X.σ × Fn))
  | .inl q, s => (fun o => (o.1, s.1, o.2)) <$> S.simStepO X s.1 (.inl q) s.2
  | .inr q, s => (fun o => (o.1, S.note s.1 q o.1, o.2)) <$> S.idealCallO X s.1 q s.2

variable (M') in
/-- The model `M'` beside the lazily sampled random function. -/
noncomputable abbrev lazyFn := prodH M'.step (ro (Q := Triple) (R := fun _ => Bytes) fun _ => S.out)

def _root_.Sylvanite.Final.Fn.put (f : Fn) (L : Table) : Fn := { f with table := L }

/-- `c` keeps the table in its state, and `c'` reads it from the oracle. -/
def ViaFn {β σ τ : Type} (φ : σ → Table → τ) (c : τ → M'.Prog (β × τ)) (c' : σ → FnProg M' (β × σ)) :
    Prop :=
  ∀ s L t, (c (φ s L)).run M'.step t =
    ((c' s).run (S.lazyFn M') (t, L)).map fun o => ((o.1.1, φ o.1.2 o.2.2), o.2.1)

theorem reads_sim {G : Type} {RG : G → Type} {σ τ : Type} {φ : σ → Table → τ}
    {h : ∀ q, τ → M'.Prog (RG q × τ)} {h' : ∀ q, σ → FnProg M' (RG q × σ)}
    (e : ∀ q, S.ViaFn φ (h q) (h' q)) (c : Comp G RG α) : S.ViaFn φ (c.sim h) (c.sim h') := by
  intro s L t
  induction c generalizing s L t with
  | pure a => simp [PMF.pure_map]
  | query q k ih =>
    simp only [sim_query, run_bind, e q s L t, PMF.map_bind, PMF.bind_map, Function.comp_def, ih]
  | sample p k ih => simp only [sim_sample, run_sample, PMF.map_bind, ih]

@[simp] theorem run_readFn (p : Triple) (s : M'.σ × Table) :
    (readFn p : FnProg M' _).run (S.lazyFn M') s =
      (ro (fun _ => S.out) p s.2).map fun o => (o.1, s.1, o.2) := run_ask ..

theorem reads_limited (b : Book) (p : Triple) :
    S.ViaFn (M' := M') Fn.put (fun f => hon (S.limited b p f)) (S.limitedO b p) := by
  intro f L t
  unfold limited limitedO
  dsimp only [Fn.put]
  split_ifs <;> simp [rand, PMF.map_comp, Function.comp_def, PMF.pure_map]

abbrev put₂ (s : X.σ × Fn) (L : Table) : X.σ × Fn := (s.1, s.2.put L)

theorem reads_simStep (b : Book) (q) : S.ViaFn (put₂ X) (S.simStep X b q) (S.simStepO X b q) := by
  intro s L t
  have := S.reads_sim (φ := Fn.put) (h := driveH fun p f => hon (S.limited b p f))
    (h' := wrapH (S.limitedO b)) (by
      rintro (q | p)
      · intro f L t
        simp [driveH, wrapH, alone_ask, prodH, PMF.map_comp, Function.comp_def]
      · exact S.reads_limited b p) (X.step q s.1) s.2 L t
  simp only [simStep, simStepO, serve_eq_drive, wrap_eq, drive, run_map, this, PMF.map_comp,
    Function.comp_def]

theorem rands_eq (i t xs) (f : Fn) (L : Table) (m : M'.σ) :
    (S.rands i t xs (f.put L)).map (·, m) = ((readsFn i t xs : FnProg M' _).run (S.lazyFn M') (m, L)).map
      fun o => ((o.1, f.put o.2.2), o.2.1) := by
  induction xs generalizing L with
  | nil => simp [rands, readsFn, PMF.pure_map]
  | cons x xs ih =>
    simp only [rands, readsFn, run_bind, run_readFn, rand, PMF.map_bind, PMF.bind_map,
      Function.comp_def, run_map, PMF.map_comp]
    congr 1; funext o
    have := congrArg (PMF.map fun u => (Prod.map (o.1 :: ·) id u.1, u.2)) (ih o.2)
    simp only [PMF.map_comp, Function.comp_def] at this
    exact this

theorem reads_idealCall (b : Book) (q) :
    S.ViaFn (put₂ X) (S.idealCall X b q) (S.idealCallO X b q) := by
  intro s L m
  have e := fun b q s L m => S.reads_simStep X b q s L m
  cases q with
  | eval i t req =>
    simp only [idealCall, idealCallO, run_bind, e, PMF.map_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext o
    split_ifs <;> simp [e, PMF.map_comp, Function.comp_def, PMF.pure_map]
  | value i t x =>
    simp only [idealCall, idealCallO, run_bind, e, PMF.map_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext o
    split_ifs <;> simp [rand, Fn.put, put₂, PMF.map_comp, Function.comp_def, PMF.pure_map]
  | check i t x y =>
    simp only [idealCall, idealCallO, run_bind, e, PMF.map_bind, PMF.bind_map, Function.comp_def,
      run_coin, run_readFn, rand]
    congr 1; funext o
    congr 1; funext o'
    have := e b (.inr (.verdict i t x.length y.length (o.1.1.2 && decide (o'.1 = y)))) o.1.2 o'.2 o.2.1
    simp only [run_map, PMF.map_comp, Function.comp_def]
    exact (congrArg (PMF.map _) this).trans (PMF.map_comp ..)
  | session i t xs shown =>
    simp only [idealCall, idealCallO, run_bind, e, PMF.map_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext o
    split_ifs
    · simp [PMF.pure_map]
    · have := congrArg (PMF.map fun u => (((o.1.1.1, o.1.1.2.1, o.1.1.2.2.1, some u.1.1),
        o.1.2.1, u.1.2), u.2)) (S.rands_eq i t xs o.1.2.2 o.2.2 o.2.1)
      simpa only [run_map, run_coin, PMF.map_comp, Function.comp_def] using this
  | _ => exact e ..

abbrev put₃ (s : Book × X.σ × Fn) (L : Table) : Book × X.σ × Fn := (s.1, put₂ X s.2 L)

theorem reads_idealStep (q) : S.ViaFn (put₃ X) (S.idealStep X q) (S.idealStepO X q) := by
  intro s L m
  rcases q with q | q
  · simp only [idealStep, idealStepO, run_map, S.reads_simStep X _ _ s.2 L m, PMF.map_comp,
      Function.comp_def]
  · simp only [idealStep, idealStepO, run_map, S.reads_idealCall X _ _ s.2 L m, PMF.map_comp,
      Function.comp_def]

/-- The ideal world as a program that reads the random function. -/
def idealO (A : M.Adv Srv (Srv.Ans Leak) α) : FnProg M' (α × (Book × X.σ × Fn)) :=
  A.sim (S.idealStepO X) ({}, X.init, {})

theorem ideal_eq (A : M.Adv Srv (Srv.Ans Leak) α) : S.ideal X A =
    M'.init.bind fun m => ((S.idealO X A).run (S.lazyFn M') (m, [])).map fun o => o.1.1 := by
  rw [ideal, run_def]; congr 1; funext m
  have := S.reads_sim (S.reads_idealStep X) A ({}, X.init, {}) [] m
  rw [run_map, PMF.map_comp]
  exact (congrArg (PMF.map _) this).trans (PMF.map_comp ..)

/-- A call entered in a book that equals the ideal world's own. -/
theorem sim_noted {σ G : Type} {RG : G → Type}
    (g : ∀ q : (M.E ⊕ Q) ⊕ Srv, Book × σ → Comp G RG (SumR (SumR M.RE R) (Srv.Ans Leak) q × (Book × σ)))
    (h₁ : ∀ q s, ∃ c : Comp G RG (SumR M.RE R q × σ), g (.inl q) s = (fun o => (o.1, s.1, o.2)) <$> c)
    (h₂ : ∀ q s, ∃ c : Comp G RG (q.Ans Leak × σ), g (.inr q) s = (fun o => (o.1, S.note s.1 q o.1, o.2)) <$> c)
    (A : M.Adv Srv (Srv.Ans Leak) α) (s : Book × σ) :
    (wrap S.noted A s.1).sim g s = (fun o => ((o.1, o.2.1), o.2)) <$> A.sim g s := by
  rw [wrap_eq, sim_sim, sim_map_state (h' := g) (fun s => (s.1, s))]
  · simp only [map_def, bind_assoc', pure_bind']
  rintro (q | q) s
  · obtain ⟨c, hc⟩ := h₁ q s
    simp only [wrapH, alone_ask, sim_map, sim_ask, hc]
    simp only [map_def, bind_assoc', pure_bind']
  · obtain ⟨c, hc⟩ := h₂ q s
    simp only [wrapH, noted, call, sim_map, sim_ask, hc]
    simp only [map_def, bind_assoc', pure_bind']

/-! ### What the table can hold -/

/-- The value at `p` has been handed out or paid for, or its key is corrupt. -/
def Revealed (b : Book) (f : Fn) (p : Triple) : Prop := p.1 ∈ b.corrupt ∨ p ∈ f.used ∨ p ∈ b.given

/-- The points paid for stay within the count. -/
def Paid (b : Book) (f : Fn) : Prop :=
  ∀ i t, (f.used.countP fun u => (u.1, u.2.1) = (i, t)) ≤ b.cnt i t * S.nOut

/-- The table holds revealed points only, apart from those in `Z`, and the points paid for stay within the
counted requests. -/
def FnInv (Z : Triple → Prop) (b : Book) (f : Fn) (L : Table) : Prop :=
  (∀ p, L.get p ≠ none → Revealed b f p ∨ Z p) ∧ S.Paid b f

theorem _root_.Sylvanite.Final.sim_inv {G G' : Type} {RG : G → Type} {RG' : G' → Type} {σ τ : Type}
    {h : ∀ q, σ → Comp G' RG' (RG q × σ)} {g : ∀ q, τ → PMF (RG' q × τ)} (I : σ → τ → Prop)
    (hI : ∀ q s t, I s t → ∀ o ∈ ((h q s).run g t).support, I o.1.2 o.2) (c : Comp G RG α) {s t}
    (hs : I s t) : ∀ o ∈ ((c.sim h s).run g t).support, I o.1.2 o.2 := by
  rw [run_sim]
  intro o ho
  obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  refine run_inv _ (fun x : σ × τ => I x.1 x.2) (fun q s h o ho => ?_) c (s, t) hs o ho'
  obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact hI _ _ _ h o ho'

theorem get_ro {p p' : Triple} {L : Table} {o} (ho : o ∈ (ro (fun _ => S.out) p L).support)
    (h : o.2.get p' ≠ none) : L.get p' ≠ none ∨ p' = p := by
  rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> rw [e] at h
  · exact .inl h
  · by_cases c : p' = p
    · exact .inr c
    · exact .inl (by rwa [Log.get_cons_ne c] at h)

variable {S} {Z : Triple → Prop} {b : Book} {f : Fn}

theorem FnInv.read {p s o} (h : S.FnInv Z b f s.2) (hp : Revealed b f p ∨ Z p)
    (ho : o ∈ ((readFn p : FnProg M' _).run (S.lazyFn M') s).support) : S.FnInv Z b f o.2.2 := by
  rw [run_readFn] at ho
  obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact ⟨fun p' h' => (S.get_ro ho' h').elim (h.1 p') (· ▸ hp), h.2⟩

theorem FnInv.reads {i t xs s o} (h : S.FnInv Z b f s.2) (hp : ∀ x ∈ xs, Z (i, t, x))
    (ho : o ∈ ((readsFn i t xs : FnProg M' _).run (S.lazyFn M') s).support) :
    S.FnInv Z b f o.2.2 := by
  induction xs generalizing s o with
  | nil => simp [readsFn] at ho; subst ho; exact h
  | cons x xs ih =>
    rw [readsFn, run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    rw [run_map] at ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact ih (o := o) (h.read (.inr (hp x (by simp))) ha) (fun x hx => hp x (by simp [hx])) ho'

theorem FnInv.mono {Z' b' L} (h : S.FnInv Z b f L) (hc : b.corrupt ⊆ b'.corrupt)
    (hg : b.given ⊆ b'.given) (hn : ∀ i t, b.cnt i t ≤ b'.cnt i t)
    (hZ : ∀ p, Z p → p ∈ b'.given ∨ Z' p) : S.FnInv Z' b' f L :=
  ⟨fun p hp => by
    rcases h.1 p hp with (a | a | a) | a
    exacts [.inl (.inl (hc a)), .inl (.inr (.inl a)), .inl (.inr (.inr (hg a))),
      (hZ p a).imp_left fun a => .inr (.inr a)],
    fun i t => (h.2 i t).trans (Nat.mul_le_mul_right _ (hn i t))⟩

theorem FnInv.limited {p s o} (h : S.FnInv Z b f s.2)
    (ho : o ∈ ((S.limitedO b p f : FnProg M' _).run (S.lazyFn M') s).support) :
    S.FnInv Z b o.1.2 o.2.2 := by
  unfold limitedO at ho
  split_ifs at ho with c1 c2
  · rw [run_map] at ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact h.read (.inl (c1.imp_right .inl)) ho'
  · rw [run_map] at ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    refine FnInv.read (f := { f with used := p :: f.used }) ⟨fun q hq => (h.1 q hq).imp_left
      (·.imp_right (·.imp_left (List.mem_cons_of_mem _))), fun i t => ?_⟩
      (.inl (.inr (.inl List.mem_cons_self))) ho'
    have := h.2 i t
    dsimp only
    rw [List.countP_cons]
    split_ifs with c
    · obtain ⟨rfl, rfl⟩ : p.1 = i ∧ p.2.1 = t := by simpa using c
      omega
    · exact this
  · simp at ho; subst ho; exact h

theorem FnInv.simStep {q} {s : X.σ × Fn} {u o} (h : S.FnInv Z b s.2 u.2)
    (ho : o ∈ ((S.simStepO X b q s).run (S.lazyFn M') u).support) : S.FnInv Z b o.1.2.2 o.2.2 := by
  rw [simStepO, run_map, wrap_eq] at ho
  obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  refine sim_inv (fun f (u : M'.σ × Table) => S.FnInv Z b f u.2) ?_ _ h o ho'
  rintro (q | p) f u h o ho
  · simp only [wrapH, alone_ask, run_map, run_ask, prodH, PMF.map_comp] at ho
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact h
  · exact h.limited ho

theorem _root_.Sylvanite.Final.Book.answer_le (b : Book) (r : Triple) :
    (b.answer r).corrupt = b.corrupt ∧ (b.answer r).given = b.given ∧
      ∀ i t, b.cnt i t ≤ (b.answer r).cnt i t := by
  unfold Book.answer; split_ifs <;> simp

theorem note_le (b : Book) (q : Srv) (r : q.Ans Leak) : b.corrupt ⊆ (S.note b q r).corrupt ∧
    b.given ⊆ (S.note b q r).given ∧ ∀ i t, b.cnt i t ≤ (S.note b q r).cnt i t := by
  cases q with
  | eval i t req =>
    simp only [note]; split_ifs
    · have := b.answer_le (i, t, S.reqId req); simp [this.1, this.2.1, this.2.2]
    · simp
  | corrupt i => simp only [note]; split_ifs <;> simp
  | _ => simp [note]

theorem FnInv.note {L} (h : S.FnInv Z b f L) (q : Srv) (r : q.Ans Leak) :
    S.FnInv Z (S.note b q r) f L :=
  have := note_le (S := S) b q r
  h.mono this.1 this.2.1 this.2.2 fun _ => .inr

/-- Every call but `check` keeps the invariant. -/
theorem FnInv.call {q : Srv} (hq : q.wCheck = 0) {s : X.σ × Fn} {u o} (h : S.FnInv Z b s.2 u.2)
    (ho : o ∈ ((S.idealCallO X b q s).run (S.lazyFn M') u).support) :
    S.FnInv Z (S.note b q o.1.1) o.1.2.2 o.2.2 := by
  cases q with
  | check => cases hq
  | corrupt i => exact (h.note (.corrupt i) none).simStep X ho
  | eval i t req =>
    rw [idealCallO, run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    have h1 := h.simStep X ha
    split_ifs at ho
    · simp at ho; subst ho; exact h1
    · rw [run_map] at ho
      obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact (h1.note (.eval i t req) ([], some [])).simStep X ho'
  | value i t x =>
    rw [idealCallO, run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    have h1 := h.simStep X ha
    split_ifs at ho
    · simp at ho; subst ho; exact h1.note ..
    · rw [run_map] at ho
      obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact (h1.note (.value i t x) ([], none)).read (.inl (.inr (.inr List.mem_cons_self))) ho'
  | session i t xs shown =>
    rw [idealCallO, run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    have h1 := h.simStep X ha
    split_ifs at ho with c
    · simp at ho; subst ho; exact h1.note ..
    · rw [run_map] at ho
      obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      obtain rfl : shown = true := by simp at c; exact c.2
      have := (h1.mono (Z' := fun p => Z p ∨ p ∈ xs.map (i, t, ·)) (List.Subset.refl _)
        (List.Subset.refl _) (fun _ _ => le_rfl) fun _ a => .inr (.inl a)).reads
        (fun x hx => .inr (List.mem_map_of_mem hx)) ho'
      exact this.mono (List.Subset.refl _) (List.subset_append_right ..) (fun _ _ => le_rfl)
        fun p a => a.symm.imp_left (List.mem_append_left _)
  | key | upkeep | start | finish => exact (h.simStep X ho).note ..

end Scheme

/-- The model `M'` beside the fixed function `F`. -/
noncomputable def fixedFn {Q' R'} (M' : Model Q' R') (F : Triple → Bytes) :
    ∀ q : (M'.E ⊕ Q') ⊕ Triple, M'.σ → PMF (SumR (SumR M'.RE R') (fun _ => Bytes) q × M'.σ)
  | .inl q, m => M'.step q m
  | .inr p, m => PMF.pure (F p, m)

/-- What holds under each fixed function holds under the random function. -/
theorem Scheme.lazyFn_le {Q Q' R R' Leak} (S : Scheme Q R Leak) {M' : Model Q' R'} {α β : Type}
    {c : FnProg M' α} {c' : FnProg M' β} {E : α → Prop} {E' : β → Prop} (m : M'.σ)
    (h : ∀ F : Triple → Bytes, (∀ p, F p ∈ S.out.support) →
      Pr (c.run (fixedFn M' F) m) (E ·.1) ≤ Pr (c'.run (fixedFn M' F) m) (E' ·.1)) :
    Pr (c.run (S.lazyFn M') (m, [])) (E ·.1) ≤ Pr (c'.run (S.lazyFn M') (m, [])) (E' ·.1) := by
  have e : ∀ (F : Triple → Bytes) {γ : Type} (c : FnProg M' γ),
      (c.sim (keepR M'.step) m).eval F = c.run (fixedFn M' F) m := fun F _ c => by
    rw [eval_sim]; congr 1; funext q s
    rcases q with q | q <;> simp [keepR, fixedFn, PMF.pure_map]
  have := ro_le_of_eval (fun _ : Triple => S.out) (c := c.sim (keepR M'.step) m)
    (c' := c'.sim (keepR M'.step) m) (E := (E ·.1)) (E' := (E' ·.1)) fun F hF => by
      rw [e, e]; exact h F hF
  simpa only [Sylvanite.out, run_keepR, Privacy.Pr_map] using this

end Sylvanite.Final
