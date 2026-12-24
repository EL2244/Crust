import Sylvanite.Proof.Math.Uc.QIdealDefs
/-! One step of the POPRF simulator, in both worlds. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {K : Kit S O}
  {M : Model Q R} {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] {X : Final.Simulator M (rom Q' R') Leak} {lim : ℕ∞} {α β γ : Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {v : Bool} {T : Triple → O}

abbrev Tr (Q : Type) (R : Q → Type) := Log Q R × List Point

variable (K T) in
/-- A program of the simulator, run under the functionality. -/
noncomputable def exU (c : SimProg (Wr K) β) (F : Fn) (u : Tr Q R) : PMF ((β × Fn) × Tr Q R) :=
  ((c.sim access F).sim (up K) u).eval T

@[simp] theorem exU_pure (a : β) (F u) : exU K T (.pure a) F u = PMF.pure ((a, F), u) := rfl
@[simp] theorem exU_pure' (a : β) (F u) : exU K T (pure a) F u = PMF.pure ((a, F), u) := rfl
@[simp] theorem exU_bind (c : SimProg (Wr K) β) (k : β → SimProg (Wr K) γ) (F u) :
    exU K T (c >>= k) F u = (exU K T c F u).bind fun o => exU K T (k o.1.1) o.1.2 o.2 := by
  simp [exU]
@[simp] theorem exU_map (c : SimProg (Wr K) β) (k : β → γ) (F u) :
    exU K T (k <$> c) F u = (exU K T c F u).map fun o => ((k o.1.1, o.1.2), o.2) := by
  simp [exU]
@[simp] theorem exU_coin (p : PMF β) (F u) :
    exU K T (coin p) F u = p.map fun a => ((a, F), u) := by
  simp [exU, coin]; rfl

theorem exU_read {n : Point} {F : Fn} (h : ¬ F.locked n) (u : Tr Q R) :
    exU K T (alone (read n)) F u = PMF.pure ((T (back n), F), u.1, n :: u.2) := by
  have : (alone (read (W := Wr K) n) : SimProg (Wr K) O).sim access F = access (.inl (.inr (.inr n))) F :=
    sim_ask ..
  rw [exU, this]
  simp only [access, if_neg h]
  rfl

theorem exU_call (p : Triple) (F : Fn) (u : Tr Q R) :
    exU K T (call (RG := fun _ => Option O) p) F u = PMF.pure (match F.spend p.1 p.2.1 1 with
      | some g => ((some (T p), g), u.1, (.own p.1, p.2) :: u.2)
      | none => ((none, F), u)) := by
  have : (call (RG := fun _ => Option O) p : SimProg (Wr K) _).sim access F = access (.inr p) F :=
    sim_ask ..
  rw [exU, this]
  obtain ⟨i, t, x⟩ := p
  simp only [access]
  cases F.spend i t 1 <;> rfl

theorem exU_sim {G σ : Type} {RG : G → Type} (h : ∀ q, σ → SimProg (Wr K) (RG q × σ))
    (c : Comp G RG β) (s : σ) (F u) : exU K T (c.sim h s) F u =
      (c.run (fun q (s : (σ × Fn) × Tr Q R) =>
        (exU K T (h q s.1.1) s.1.2 s.2).map fun o => (o.1.1.1, (o.1.1.2, o.1.2), o.2)) ((s, F), u)).map
        fun o => (((o.1, o.2.1.1), o.2.1.2), o.2.2) := by
  induction c generalizing s F u with
  | pure a => simp [PMF.pure_map]
  | query q k ih => simp [sim_query, ih, PMF.map_bind, PMF.bind_map, Function.comp_def]
  | sample p k ih =>
    simp only [sim_sample, run_sample, PMF.map_bind, ← ih]; simp [exU]

variable (S) in
/-- More purchases than the functionality has tickets. -/
def Doom (ex : ℕ → Bytes → ℕ) (hs : List Triple) (b : Book) (f : Final.Fn) : Prop :=
  ∃ i ∉ b.corrupt, ∃ t, S.nOut * b.cnt i t < cntU f.used hs i t + ex i t

/-- The point stands for a triple in the one way that the hidden points fix. -/
def Fair (hidden : List Triple) (b : Book) (used : List Triple) (n : Point) : Prop :=
  ∃ p : Triple, (n = (.own p.1, p.2) ∧ p ∉ hidden ∧
    (p.1 ∈ b.corrupt ∨ p ∈ used ∨ p ∈ b.given ∨ p ∈ b.tested)) ∨ (n = spare p ∧ p ∈ hidden)

variable (S T) in
structure Rel (ex : ℕ → Bytes → ℕ) (hs : List Triple) (f₀ : Fn) (b : Book) (f : Final.Fn) (g : Purse O)
    (F : Fn) (u : List Point) : Prop where
  keys : g.book.keys = b.keys
  cor : ∀ i, i ∈ g.book.corrupt ↔ i ∈ b.corrupt
  seen : g.book.seen = b.seen
  cnt : g.book.cnt = b.cnt
  used : g.used = f.used
  fn : F = { f₀ with tickets := F.tickets }
  corF : ∀ i, i ∈ f₀.corrupt ↔ i ∈ b.corrupt
  hid : ∀ p ∈ g.hidden, p ∈ hs
  hid' : ∀ p ∈ hs, p.1 ∉ b.corrupt → p ∈ g.hidden
  val : ∀ p y, g.bought.lookup p = some y → y = T p ∧ p ∈ f.used
  cached : ∀ p ∈ f.used, p ∉ hs → p.1 ∉ b.corrupt → g.bought.lookup p ≠ none
  tick : ∀ i ∉ b.corrupt, ∀ t, F.tickets i t + cntU f.used hs i t + ex i t = S.nOut * b.cnt i t
  trace : ∀ n ∈ u, Fair g.hidden b f.used n

variable {ex : ℕ → Bytes → ℕ} {hs : List Triple} {f₀ F : Fn} {b : Book} {f : Final.Fn} {g : Purse O}
  {u : List Point}

@[simp] theorem back_spare (p : Triple) : back (spare p) = p := by simp [back, spare]

@[simp] theorem back_own (p : Triple) : back (.own p.1, p.2) = p := rfl

theorem Fair.mono {n} {h : List Triple} {b b' : Book} {us us'} (e : Fair h b us n)
    (hc : ∀ i ∈ b.corrupt, i ∈ b'.corrupt) (hu : us ⊆ us') (hg : b.given ⊆ b'.given)
    (ht : b.tested ⊆ b'.tested) : Fair h b' us' n := by
  obtain ⟨p, e⟩ := e
  exact ⟨p, e.imp_left fun e => ⟨e.1, e.2.1, e.2.2.imp (hc _) (.imp (@hu _) (.imp (@hg _) (@ht _)))⟩⟩

theorem Rel.once (h : Rel S T ex hs f₀ b f g F u) : ¬ Twice u := by
  rintro ⟨a, ha, c, hc, ne, e⟩
  obtain ⟨p, ⟨rfl, h1, -⟩ | ⟨rfl, h1⟩⟩ := h.trace a ha <;>
    obtain ⟨p', ⟨rfl, h2, -⟩ | ⟨rfl, h2⟩⟩ := h.trace c hc <;>
    simp only [back_spare, back_own] at e <;> subst e <;> contradiction

theorem Rel.corrupt_iff (h : Rel S T ex hs f₀ b f g F u) (i) : i ∈ F.corrupt ↔ i ∈ b.corrupt := by
  rw [h.fn]; exact h.corF i

/-- A value that needs no ticket. -/
theorem Rel.peek (h : Rel S T ex hs f₀ b f g F u) {p : Triple} (hp : p.1 ∈ b.corrupt ∨ p ∈ g.hidden)
    (L : Log Q R) : ∃ n, exU K T (peek g p) F (L, u) = PMF.pure ((T p, F), L, n :: u) ∧
      Fair g.hidden b f.used n := by
  unfold Wrap.peek
  split_ifs with e
  · exact ⟨_, by rw [exU_read (n := spare p) (F := F) (fun h => h), back_spare], p, .inr ⟨rfl, e⟩⟩
  · have c := hp.resolve_right e
    exact ⟨_, exU_read (n := (.own p.1, p.2)) (F := F) (fun l => l ((h.corrupt_iff _).2 c)) _, p, .inl ⟨rfl, e, .inl c⟩⟩

theorem Rel.cons (h : Rel S T ex hs f₀ b f g F u) {n} (e : Fair g.hidden b f.used n) :
    Rel S T ex hs f₀ b f g F (n :: u) :=
  { h with trace := List.forall_mem_cons.2 ⟨e, h.trace⟩ }

theorem cntU_cons (p : Triple) (us hs : List Triple) (i t) : cntU (p :: us) hs i t =
    cntU us hs i t + if (p.1, p.2.1) = (i, t) ∧ p ∉ hs then 1 else 0 := by
  simp [cntU, List.countP_cons]

theorem Doom.grow {f' : Final.Fn} (h : Doom S ex hs b f) (e : f.used <:+ f'.used) : Doom S ex hs b f' := by
  obtain ⟨i, hi, t, h⟩ := h
  exact ⟨i, hi, t, h.trans_le (Nat.add_le_add_right (e.sublist.countP_le) _)⟩

variable (K T) in
/-- A program of the POPRF game. -/
noncomputable def exP (c : FnProg (rom Q' R') β) (L : Log Q' R') : PMF (β × Log Q' R') :=
  (c.sim (down K) L).eval T

@[simp] theorem exP_pure (a : β) (L : Log Q' R') : exP K T (.pure a) L = PMF.pure (a, L) := rfl
@[simp] theorem exP_bind (c : FnProg (rom Q' R') β) (k : β → FnProg (rom Q' R') γ) (L) :
    exP K T (c >>= k) L = (exP K T c L).bind fun o => exP K T (k o.1) o.2 := by simp [exP]
@[simp] theorem exP_map (c : FnProg (rom Q' R') β) (k : β → γ) (L) :
    exP K T (k <$> c) L = (exP K T c L).map fun o => (k o.1, o.2) := by simp [exP]
@[simp] theorem exP_read (p : Triple) (L : Log Q' R') :
    exP K T (Scheme.readFn p) L = PMF.pure (K.bytes (T p), L) := rfl

theorem exP_sim {G σ : Type} {RG : G → Type} (h : ∀ q, σ → FnProg (rom Q' R') (RG q × σ))
    (c : Comp G RG β) (s : σ) (L) : exP K T (c.sim h s) L =
      (c.run (fun q (s : σ × Log Q' R') => (exP K T (h q s.1) s.2).map fun o => (o.1.1, o.1.2, o.2))
        (s, L)).map fun o => ((o.1, o.2.1), o.2.2) := by
  induction c generalizing s L with
  | pure a => simp [PMF.pure_map]
  | query q k ih => simp [sim_query, ih, PMF.map_bind, PMF.bind_map, Function.comp_def]
  | sample p k ih =>
    simp only [sim_sample, run_sample, PMF.map_bind, ← ih]; simp [exP]

theorem limited_used {p : Triple} {L : Log Q' R'} :
    ∀ o ∈ (exP K T (S.limitedO b p f) L).support, f.used <:+ o.1.2.used := by
  unfold Scheme.limitedO
  split_ifs <;> simp [PMF.pure_map]

theorem purchase_lift (h : Rel S T ex hs f₀ b f g F u) (p : Triple) (L : Log Q' R') (L' : Log Q R) :
    Lift (fun o o' => Doom S ex hs b o.1.2 ∨ (o.1.1 = o'.1.1.1 ∧ o.2 = L ∧
        Rel S T ex hs f₀ b o.1.2 o'.1.1.2 o'.1.2 o'.2.2)) 0
      (exP K T (S.limitedO b p f) L) (exU K T (purchase (S := S) p g) F (L', u)) := by
  unfold Scheme.limitedO purchase
  by_cases c : p.1 ∈ b.corrupt
  · obtain ⟨n, e, fa⟩ := h.peek (K := K) (.inl c) L'
    simp only [c, (h.cor _).2 c, true_or, if_true, exP_map, exP_read, exU_map, e, PMF.pure_map]
    exact .pure (.inr ⟨rfl, rfl, h.cons fa⟩)
  have c' : p.1 ∉ g.book.corrupt := fun e => c ((h.cor _).1 e)
  by_cases us : p ∈ f.used
  · have ins : g.used.insert p = g.used := List.insert_of_mem (h.used ▸ us)
    simp only [c, c', us, h.used ▸ us, or_true, if_true, if_false, not_true, false_and, ins,
      exP_map, exP_read, PMF.pure_map]
    split_ifs with e
    · obtain ⟨n, e', fa⟩ := h.peek (K := K) (.inr e) L'
      simp only [exU_map, e', PMF.pure_map]
      exact .pure (.inr ⟨rfl, rfl, h.cons fa⟩)
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h.cached p us (fun a => e (h.hid' p a c)) c)
      simp only [hy, exU_pure', (h.val p y hy).1]
      exact .pure (.inr ⟨rfl, rfl, h⟩)
  simp only [c, c', us, or_self, if_false, not_false_eq_true, true_and, h.cnt, h.used, ← not_lt,
    ite_not, List.insert_of_not_mem us]
  split_ifs with lt e
  · have h' : Rel S T ex hs f₀ b { f with used := p :: f.used } { g with used := p :: f.used } F u :=
      { h with
        used := rfl
        val := fun q y e => (h.val q y e).imp_right (.tail _)
        cached := fun q hq h1 h2 => h.cached q ((List.mem_cons.1 hq).resolve_left
          (by rintro rfl; exact h1 (h.hid _ e))) h1 h2
        tick := fun i hi t => by simpa [cntU_cons, h.hid _ e] using h.tick i hi t
        trace := fun n hn => (h.trace n hn).mono (fun _ a => a) (List.subset_cons_self ..)
          (fun _ a => a) fun _ a => a }
    obtain ⟨n, e', fa⟩ := h'.peek (K := K) (.inr e) L'
    simp only [exP_map, exP_read, exU_map, e', PMF.pure_map]
    exact .pure (.inr ⟨rfl, rfl, h'.cons fa⟩)
  · have nh : p ∉ hs := fun a => e (h.hid' p a c)
    have nb : g.bought.lookup p = none := by
      by_contra a
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 a
      exact us (h.val p y hy).2
    have cF : p.1 ∉ F.corrupt := fun a => c ((h.corrupt_iff _).1 a)
    simp only [nb, exP_map, exP_read, exU_map, exU_call, PMF.pure_map, Fn.spend, cF, if_false]
    split_ifs with z
    · refine .pure (.inl ⟨p.1, c, p.2.1, ?_⟩)
      have := h.tick _ c p.2.1
      simp only [cntU_cons, nh, not_false_eq_true, and_self, if_true]; omega
    · refine .pure (.inr ⟨rfl, rfl, { h with
        used := rfl
        fn := by rw [h.fn]
        val := fun q y e => ?_
        cached := fun q hq h1 h2 => ?_
        tick := fun i hi t => ?_
        trace := List.forall_mem_cons.2 ⟨⟨p, .inl ⟨rfl, e, .inr (.inl (.head _))⟩⟩,
          fun n hn => (h.trace n hn).mono (fun _ a => a) (List.subset_cons_self ..)
          (fun _ a => a) fun _ a => a⟩ }⟩)
      · by_cases a : q = p
        · subst a; simpa [eq_comm] using e
        · simp only [Option.toList, List.map, List.singleton_append, List.lookup_cons,
            show (q == p) = false by simpa using a] at e
          exact (h.val q y e).imp_right (.tail _)
      · by_cases a : q = p
        · subst a; simp
        · simp only [Option.toList, List.map, List.singleton_append, List.lookup_cons,
            show (q == p) = false by simpa using a]
          exact h.cached q ((List.mem_cons.1 hq).resolve_left a) h1 h2
      · have := h.tick i hi t
        simp only [cntU_cons, nh, not_false_eq_true, and_true]
        by_cases a : (p.1, p.2.1) = (i, t)
        · cases a; simp only [if_true]; omega
        · simp only [a, Ne.symm a, if_false]; omega
  · simp only [exP_pure, exU_pure']
    exact .pure (.inr ⟨rfl, rfl, { h with }⟩)

theorem step_used {q x} {L : Log Q' R'} :
    ∀ o ∈ (exP K T (S.simStepO X b q x) L).support, x.2.used <:+ o.1.2.2.used := by
  simp only [Scheme.simStepO, exP_map, wrap_eq, exP_sim, PMF.map_comp, PMF.mem_support_map_iff]
  rintro _ ⟨o, ho, rfl⟩
  refine run_inv _ (fun s : Final.Fn × Log Q' R' => x.2.used <:+ s.1.used) ?_ _ _ (List.suffix_refl _) o ho
  rintro (q | p) s h a ha <;> obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  · simp only [wrapH, exP_map, PMF.mem_support_map_iff] at ho
    obtain ⟨c, -, rfl⟩ := ho; exact h
  · exact h.trans (limited_used o ho)

/-- **One step of the simulator.** -/
theorem inner_lift {x : X.σ} (h : Rel S T ex hs f₀ b f g F u) (q) (L : Log Q' R') (L' : Log Q R) :
    Lift (fun o o' => Doom S ex hs b o.1.2.2 ∨ (o.1.1 = o'.1.1.1 ∧ o'.1.1.2.1 = (o.1.2.1, o.2) ∧
        Rel S T ex hs f₀ b o.1.2.2 o'.1.1.2.2 o'.1.2 o'.2.2)) 0
      (exP K T (S.simStepO X b q (x, f)) L) (exU K T (inner (S := S) X q ((x, L), g)) F (L', u)) := by
  simp only [Scheme.simStepO, inner, exP_map, exU_map, wrap_eq, exP_sim, exU_sim, PMF.map_comp]
  refine Lift.map_iff ((run_until_bad
    (fun (s : Final.Fn × Log Q' R') (t : ((Log Q' R' × Purse O) × Fn) × Tr Q R) =>
      s.2 = t.1.1.1 ∧ Rel S T ex hs f₀ b s.1 t.1.1.2 t.1.2 t.2.2)
    (fun s => Doom S ex hs b s.1) (fun _ => False) ?_ (by simp) ?_ _ ⟨rfl, h⟩).mono ?_ le_rfl)
  · rintro (q | p) s h a ha <;> obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    · simp only [wrapH, exP_map, PMF.mem_support_map_iff] at ho
      obtain ⟨c, -, rfl⟩ := ho; exact h
    · exact h.grow (limited_used o ho)
  · rintro ((e | q) | p) ⟨f, L⟩ ⟨⟨⟨_, g⟩, F⟩, L', u⟩ ⟨rfl, h⟩ - -
    · exact e.elim
    · have : exP K T (alone (ask (Q := (rom Q' R').E ⊕ Q') (R := SumR (rom Q' R').RE R') (.inr q))) L =
          ro (unif R') q L := by
        rw [exP, alone_ask, sim_ask]; exact eval_coin ..
      simp only [wrapH, exP_map, exU_map, exU_coin, this, PMF.map_comp]
      exact Lift.of_map _ _ _ fun c _ => .inr (.inr ⟨rfl, rfl, h⟩)
    · simp only [wrapH, exU_map, PMF.map_comp]
      exact Lift.map_iff ((purchase_lift h p L L').mono
        (fun _ _ e => e.imp_right fun e => .inr ⟨e.1, e.2.1, e.2.2⟩) le_rfl)
  · rintro a c (e | e | e)
    exacts [.inl e, e.elim, .inr ⟨congrArg Prod.fst e.1, Prod.ext (congrArg Prod.snd e.1).symm e.2.1.symm, e.2.2⟩]

end Sylvanite.Final.Uc.Wrap
