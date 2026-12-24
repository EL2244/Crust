import Refine.Stateless.Proof.GameCaps
import Rust.Std.SpecFuns
/-! # The moves of the code are the steps on bytes

Under the claims of Statement.Steps, each move of play returns, and gives what specPlay gives, as long as the sessions that
passed are valid and named alike by both requests. -/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open Refine.Nunatak (H IsTag RustTag)
open nunatak_stateless

variable {α β α' β' : Type}
/-- The move x returns, and its value or its abort is that of y. -/
def Sim (x : Play α) (y : SPlay β) (rel : α → β → Prop) : Prop := ∃ r, x.run = ok r ∧
  match r, y with
  | .ok a, .ok b => rel a b
  | .error e, .error e' => e = e'
  | _, _ => False
theorem run_bind_ok {x : Play α} {f : α → Play β} {a} (e : x.run = ok (.ok a)) : (x >>= f).run = (f a).run := by
  rw [ExceptT.run_bind, e]; exact pure_bind (m := Result) _ _
theorem run_bind_error {x : Play α} {f : α → Play β} {a} (e : x.run = ok (.error a)) : (x >>= f).run = ok (.error a) := by
  rw [ExceptT.run_bind, e]; exact pure_bind (m := Result) _ _
theorem run_lift (a : α) : (lift (ok a)).run = ok (.ok a) := map_pure (f := Result) _ _
theorem Sim.pure {a : α} {b : β} {rel : α → β → Prop} (h : rel a b) : Sim (Pure.pure a) (.ok b) rel := ⟨.ok a, rfl, h⟩
theorem Sim.throw (e : Option Abort) (rel : α → β → Prop) : Sim (MonadExcept.throw e) (.error e) rel := ⟨.error e, rfl, rfl⟩
theorem Sim.bind {x : Play α} {y : SPlay β} {r : α → β → Prop} {f : α → Play α'} {g : β → SPlay β'} {r' : α' → β' → Prop}
    (hx : Sim x y r) (h : ∀ a b, y = .ok b → r a b → Sim (f a) (g b) r') : Sim (x >>= f) (y >>= g) r' := by
  obtain ⟨u, e, k⟩ := hx
  rcases u with u | u <;> rcases y with y | y <;> simp only at k
  · subst k; exact ⟨.error u, run_bind_error e, rfl⟩
  · obtain ⟨v, e', k'⟩ := h u y rfl k
    exact ⟨v, (run_bind_ok e).trans e', k'⟩
theorem Sim.mono {x : Play α} {y : SPlay β} {r r' : α → β → Prop} (hx : Sim x y r) (h : ∀ a b, y = .ok b → r a b → r' a b) :
    Sim x y r' := by
  obtain ⟨u, e, k⟩ := hx
  refine ⟨u, e, ?_⟩
  rcases u with u | u <;> rcases y with y | y <;> simp only at k ⊢
  exacts [k, h _ _ rfl k]
/-- A call of the crate, and then the rest. -/
theorem Sim.call {x : Result α} {P : α → Prop} (hx : x ⦃ a => P a ⦄) {f : α → Play α'} {y : SPlay β'} {r : α' → β' → Prop}
    (h : ∀ a, P a → Sim (f a) y r) : Sim (lift x >>= f) y r := by
  obtain ⟨a, e, k⟩ := spec_imp_exists hx
  obtain ⟨v, e', k'⟩ := h a k
  exact ⟨v, by subst e; exact (run_bind_ok (run_lift a)).trans e', k'⟩
theorem Sim.call' {x : Result α} {P : α → Prop} (hx : x ⦃ a => P a ⦄) {b : β} {r : α → β → Prop} (h : ∀ a, P a → r a b) :
    Sim (lift x) (.ok b) r := by
  obtain ⟨a, e, k⟩ := spec_imp_exists hx
  exact ⟨.ok a, by subst e; exact run_lift a, h a k⟩
theorem Sim.refused {u : core.result.Result α Abort} {e : Except Abort β} {rel : α → β → Prop} (h : Gives u e rel) :
    Sim (refused u) (ofStep e) rel := by
  cases u <;> cases e <;> simp only [Gives] at h
  · exact ⟨.ok _, rfl, h⟩
  · subst h; exact ⟨.error _, rfl, rfl⟩
theorem ofStep_ok {e : Except Abort α} {a} (h : ofStep e = .ok a) : e = .ok a := by cases e <;> cases h; rfl
theorem Sim.silent {x : Play α} {y : SPlay β} {r : α → β → Prop} (hx : Sim x y r) : Sim (silent x) (silentS y) r := by
  obtain ⟨u, e, k⟩ := hx
  have e' : ∃ f, (Code.silent x).run = x.run >>= f ∧ (∀ a, f (.ok a) = ok (.ok a)) ∧ ∀ a, f (.error a) = ok (.error none) :=
    ⟨_, rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨f, e', f1, f2⟩ := e'
  rcases u with u | u <;> rcases y with y | y <;> simp only at k
  · exact ⟨.error none, by rw [e', e, ← f2 u]; exact pure_bind (m := Result) _ _, rfl⟩
  · exact ⟨.ok u, by rw [e', e]; exact (pure_bind (m := Result) _ _).trans (f1 u), k⟩
theorem Sim.map {x : Play α} {y : SPlay β} {r : α → β → Prop} {f : α → α'} {g : β → β'} {r' : α' → β' → Prop}
    (hx : Sim x y r) (h : ∀ a b, r a b → r' (f a) (g b)) : Sim (f <$> x) (g <$> y) r' := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact hx.bind fun a b _ k => .pure (h a b k)
theorem Sim.mapM {γ : Type} {f : γ → Play α} {g : γ → SPlay β} {r : α → β → Prop} :
    ∀ l : List γ, (∀ c ∈ l, Sim (f c) (g c) r) → Sim (l.mapM f) (l.mapM g) (List.Forall₂ r)
  | [], _ => .pure .nil
  | c :: l, h => by
    rw [List.mapM_cons, List.mapM_cons]
    exact (h c List.mem_cons_self).bind fun _ _ _ k =>
      (Sim.mapM l fun c m => h c (List.mem_cons_of_mem _ m)).bind fun _ _ _ k' => .pure (.cons k k')
theorem Sim.forM {γ : Type} {f : γ → Play α} {g : γ → SPlay PUnit} :
    ∀ l : List γ, (∀ c ∈ l, Sim (f c) (g c) fun _ _ => True) → Sim (l.mapM f) (l.forM g) fun _ _ => True
  | [], _ => .pure trivial
  | c :: l, h => by
    rw [List.mapM_cons]
    refine (h c List.mem_cons_self).bind (g := fun _ => l.forM g) fun _ _ _ _ => ?_
    rw [← bind_pure (l.forM g)]
    exact (Sim.forM l fun c m => h c (List.mem_cons_of_mem _ m)).bind fun _ _ _ _ => .pure trivial
theorem Sim.eq {x : Play α} {y : SPlay α} (h : Sim x y Eq) : x.run = ok y := by
  obtain ⟨u, e, k⟩ := h
  rcases u with u | u <;> rcases y with y | y <;> simp only at k <;> rw [e, k]

/-! ## Vectors that the game builds -/

theorem below_fq (x : Fq) : x.val < 2 ^ UScalarTy.U32.numBits := lt_trans x.val_lt (by decide)
theorem exists_tag (τ : Tag) : ∃ t : RustTag, IsTag t τ := by
  obtain ⟨v, -, hv⟩ := spec_imp_exists (words_spec .U32 (.ofFn fun r => (τ r).val) (by simp; scalar_tac)
    (by simp only [List.mem_ofFn]; rintro _ ⟨r, rfl⟩; exact below_fq _))
  exact ⟨.from v.val (by simpa using congrArg List.length hv), by simpa [IsTag, Rust.Below] using hv⟩
theorem exists_tags (l : List Tag) : ∃ v : List RustTag, List.Forall₂ IsTag v l := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons τ l ih => obtain ⟨t, h⟩ := exists_tag τ; obtain ⟨v, k⟩ := ih; exact ⟨t :: v, .cons h k⟩
theorem tagsOf_spec (l : List Tag) (h : l.length ≤ 2 ^ 20) : tagsOf l ⦃ v => List.Forall₂ IsTag v.val l ⦄ := by
  obtain ⟨v, k⟩ := exists_tags l
  have e : ∃ v : alloc.vec.Vec RustTag, List.Forall₂ IsTag v.val l :=
    ⟨.from v (by rw [k.length_eq]; scalar_tac), by simpa using k⟩
  rw [tagsOf, dif_pos e]; exact (spec_ok _).2 e.choose_spec
theorem words_items {m k : ℕ} [NeZero m] (hm : m ≤ 16) (hk : k ≤ 1536) (l : List Item) (hl : l.length ≤ 64)
    (v : Item → Fin k → ZMod m) : words .U32 (l.flatMap fun i => .ofFn fun j => (v i j).val) ⦃ w =>
      nats w.val = l.flatMap fun i => .ofFn fun j => (v i j).val ⦄ := by
  refine words_spec _ _ ?_ fun x hx => ?_
  · have : (l.flatMap fun i => List.ofFn fun j => (v i j).val).length = l.length * k := by
      simp [List.length_flatMap]
    have := Nat.mul_le_mul hl hk
    scalar_tac
  · simp only [List.mem_flatMap, List.mem_ofFn] at hx
    obtain ⟨i, -, j, rfl⟩ := hx
    exact lt_of_lt_of_le (ZMod.val_lt _) (hm.trans (by decide))
theorem maskAt_maskAt (i : Item) (p : Poly) : maskAt (maskAt i p) p = maskAt i p := by
  cases p <;> rfl
theorem listed_length {s : Listing} (h : s.Valid) : s.listed.length ≤ 64 := by simpa [Listing.listed] using h.length_le

/-! ## The calls -/

variable [nunatak_stateless.Ext] {O : Oracles} {J : Party} {D : Live} (RD : Reads)
  (ST : ∀ e, Steps O D.K e (D.stored e))
/-- A request of the crate and its reading. -/
def Names' (x : link.Session × alloc.vec.Vec link.Given) (y : Listing × List Offered) : Prop :=
  listing x.1 = y.1 ∧ List.Forall₂ IsOffered x.2.val y.2
include RD in
theorem sim_request (att : Bool) (rq : Slice U8) : Sim (request att rq) ((started att rq).elim (.error none) .ok) Names' := by
  refine Sim.call (RD.request rq) fun r h => ?_
  unfold started
  cases e : readAsked (bytes rq.val) with
  | none => rw [e] at h; cases r <;> simp only [Option.elim, Gives] at h; exact .throw _ _
  | some z =>
    rw [e] at h
    cases r with
    | Err _ => simp only [Option.elim, Gives] at h
    | Ok y =>
      cases y <;> cases z <;> simp only [Option.elim, Gives, IsAsked] at h <;> try exact .throw _ _
      obtain ⟨rfl, h⟩ := h
      dsimp only; split
      exacts [.pure ⟨rfl, h⟩, .throw _ _]
include ST in
theorem sim_begin {att rq x s l} (hs : started att rq = some (s, l)) (hx : Names' x (s, l)) (v : s.Valid) {e : Party}
    (he : e = s.model.E₁ ∨ e = s.model.E₂) (w1 dealt) : Sim (begin D e x) (ofStep (starts D.K s e l)) fun r g =>
      Begun s (setting O D.K s e g w1 dealt) r ∧ r.report.val = [] ∧ r.reported_until.val = 0 ∧ r.signature = none := by
  obtain ⟨rfl, hl⟩ := hx
  obtain ⟨c1, c2, -⟩ := readAsked_start (started_some hs).1
  have he' : e.val = (listing x.1).E₁ ∨ e.val = (listing x.1).E₂ := by
    rcases he with rfl | rfl; exacts [.inl v.roles.2.1, .inr v.roles.2.2]
  unfold begin
  rw [bind_assoc, ← bind_pure (ofStep _)]
  refine Sim.call ((ST e).start x.1 x.2.deref l w1 dealt he' c1 (by simpa using hl) c2) fun r h => ?_
  exact (Sim.refused h).bind fun y g _ k => .pure ⟨k.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1⟩
include RD ST in
theorem sim_told [WH : Fact (∃ n, D.K.M = .full n)] {e : Party} {r : party.Run} {fs : List Told} {s : Listing} (hm : r.me.val = e)
    (hmu : bytes r.mu.val = muAt D.K.a D.K.t s) (hf : List.Forall₂ IsTold r.report.val fs) (hl : fs.length < 2 ^ 20) :
    Sim (told D e r) (.ok (reportsOf D.toDealt s e (fs.drop r.reported_until.val))) Eq := by
  refine Sim.call ((ST e).reported r fs hm hf hl) fun l h => ?_
  rw [hmu, Keys.report_whole WH.out] at h
  generalize fs.drop r.reported_until.val = gs at h
  generalize l.val = l' at h
  induction h with
  | nil => exact .pure rfl
  | cons k _ ih =>
    rw [List.mapM_cons, bind_assoc]
    refine Sim.call (RD.fact _ _ k.1) fun b hb => ?_
    rw [pure_bind]
    exact ih.bind (g := fun m => .ok (_ :: m)) fun _ _ _ e => .pure (by rw [hb, k.2, e])
omit [nunatak_stateless.Ext] in
theorem begun_withG {s e g g' w1 dealt r} (h : Begun s (setting O D.K s e g w1 dealt) r)
    (hg : ∀ ν ∈ (s.listed.map (·.1)).dedup, g' ν = g ν) : Begun s (setting O D.K s e g' w1 dealt) r := by
  refine ⟨h.session, h.role, ?_, h.xi2⟩
  have k := h.nonces
  have e1 : (setting O D.K s e g' w1 dealt).nonces = (s.listed.map (·.1)).dedup := rfl
  have e2 : (setting O D.K s e g w1 dealt).nonces = (s.listed.map (·.1)).dedup := rfl
  rw [e1]; rw [e2] at k
  rw [List.forall₂_iff_zip] at k ⊢
  refine ⟨k.1, fun {a b} m => ?_⟩
  have := k.2 m
  exact ⟨this.1, fun u => by show Rust.Below 8 _ (g' b); rw [hg b (List.of_mem_zip m).2]; exact this.2.1 u, this.2.2⟩
/-- The sessions that passed are valid, and both requests name them. -/
def Named2 (p : Slice U8 × Slice U8 × Errors) : Prop :=
  ∃ s l₁ l₂, started true p.1 = some (s, l₁) ∧ started true p.2.1 = some (s, l₂) ∧ s.Valid
/-- What a run holds when it is ready. -/
def IsReady (O : Oracles) (J : Party) (D : Live) (err : Errors) (y : Party × party.Run) (z : Party × Listing × Setting) : Prop :=
  y.1 = z.1 ∧ z.2.1.Valid ∧ (∃ g, z.2.2 = settingOf O J D.toDealt z.2.1 err z.1 g) ∧ Ready z.2.1 z.2.2 [] [] y.2 ∧
    y.2.reported_until.val = 0 ∧ y.2.signature = none
include RD ST in
theorem sim_ready {p} (hp : Named2 p) (first : Bool) :
    Sim (ready J D p first) (readyS O J D.toDealt p first) (IsReady O J D p.2.2) := by
  obtain ⟨s, l₁, l₂, h₁, h₂, v⟩ := hp
  obtain ⟨l, hs⟩ : ∃ l, started true (if first then p.1 else p.2.1) = some (s, l) := by cases first; exacts [⟨_, h₂⟩, ⟨_, h₁⟩]
  have hq := sim_request RD true (if first then p.1 else p.2.1)
  unfold ready readyS
  rw [hs] at hq ⊢
  refine hq.bind fun x y e hx => ?_
  cases e
  have hl : listing x.1 = s := hx.1
  dsimp only
  rw [hl]
  generalize he : (if first then s.model.E₁ else s.model.E₂) = e
  have he' : e = s.model.E₁ ∨ e = s.model.E₂ := by cases first <;> simp [← he]
  split
  · exact .throw _ _
  have hb := sim_begin ST hs hx v he' (truthOf D.toDealt s).w1 (dealtOf J D.toDealt s p.2.2 e)
  refine hb.bind fun r g _ ⟨B, r1, r2, r3⟩ => ?_
  have n1 := listed_length v
  have n2 : ((s.listed.map (·.1)).dedup).length ≤ 64 :=
    (List.dedup_sublist _).length_le.trans (by simpa using n1)
  refine Sim.call (tagsOf_spec _ ?_) fun tags ht => ?_
  · simp only [List.length_append, List.length_flatMap, List.length_map, lows, highs, List.length_finRange,
      List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  refine Sim.call (words_items (by norm_num) (by norm_num) _ n1 _) fun h hh => ?_
  have B' := begun_withG B (g' := onListed D.toDealt s g) fun ν m => if_pos m
  refine Sim.call ((ST e).prepare s (onListed D.toDealt s g) _ (dealtOf J D.toDealt s p.2.2 e) { r with dealer_tags := tags }
    h.deref [] (started_some hs).2 ⟨B'.session, B'.role, B'.nonces, B'.xi2⟩ ⟨ht, fun i r => ?_⟩ (by simp [r1])
    (by rw [deref_val]; exact hh)) fun r' ⟨e', R⟩ => .pure ⟨rfl, v, ⟨_, rfl⟩, R, by rw [e']; exact r2, by rw [e']; exact r3⟩
  show dealtOf J D.toDealt s p.2.2 e i r = dealtOf J D.toDealt s p.2.2 e (maskAt i r) r
  cases r
  · simp only [dealtOf, madeOf, itemTags, maskAt_maskAt]
    simp only [maskAt, itemPart, polys, Sum.isLeft, if_true]
  · rfl
omit [nunatak_stateless.Ext] in
theorem corrupt_eq (p) (first : Bool) : Corrupt J p first = CorruptS J p first := rfl
variable [WH : Fact (∃ n, D.K.M = .full n)]
include RD ST in
theorem sim_six {p} (hp : Named2 p) : Sim (run6 J D p) (sixS O J D.toDealt p) fun m z => bytes m.val = z :=
  (sim_ready RD ST hp false).bind fun y z _ ⟨e, _, ⟨g, eL⟩, R, _⟩ => by
    obtain ⟨e', s, L⟩ := z
    obtain ⟨e'', r⟩ := y
    dsimp only at e eL; subst e; subst eL
    exact Sim.call' ((ST _).six _ _ _ _ _ _ _ (Keys.fits_whole WH.out ..) R) fun _ h => h
include RD ST in
theorem sim_seven {p} (hp : Named2 p) (m6 : Slice U8) : Sim (run7 J D p m6) (sevenS O J D.toDealt p (bytes m6.val))
    fun y z => bytes y.1.val = z.1 ∧ y.2.1 = z.2.1 ∧ z.2.2.1.Valid ∧
      (∃ g, z.2.2.2.1 = settingOf O J D.toDealt z.2.2.1 p.2.2 z.2.1 g) ∧ (∃ x, z.2.2.2.1.step7 x = .ok z.2.2.2.2) ∧
      Ready z.2.2.1 z.2.2.2.1 z.2.2.2.2.2.2 z.2.2.2.2.2.1 y.2.2 ∧ y.2.2.reported_until.val = 0 ∧ y.2.2.signature = none :=
  (sim_ready RD ST hp true).bind fun y z _ ⟨e, v, ⟨g, eL⟩, R, r2, r3⟩ => by
    obtain ⟨e', s, L⟩ := z
    obtain ⟨e'', r⟩ := y
    dsimp only at e eL; subst e; subst eL
    refine Sim.bind (r := fun (m : Slice U8) z => bytes m.val = z) ?_ fun x x' _ hx => ?_
    · rw [corrupt_eq]; split
      · exact .pure rfl
      · rw [← id_map (sixS O J D.toDealt p)]; exact (sim_six RD ST hp).map fun _ _ h => by simpa using h
    subst hx
    refine Sim.call ((ST _).seven _ _ _ _ _ x (Keys.fits_whole WH.out ..) R) fun ⟨u, r'⟩ ⟨k1, k2, k3⟩ => (Sim.refused k3).bind fun m z ez k => ?_
    exact .pure ⟨k.1, rfl, v, ⟨_, rfl⟩, ⟨bytes x.val, ofStep_ok ez⟩, k.2, by rw [k1]; exact r2, k2.trans r3⟩
include RD ST in
theorem sim_eight {p} (hp : Named2 p) (m7 : Slice U8) : Sim (run8 J D p m7) (eightS O J D.toDealt p (bytes m7.val))
    fun y z => bytes y.1.val = z.1 ∧ y.2.1 = z.2.1 ∧ y.2.2.me.val = z.2.1 ∧ bytes y.2.2.mu.val = muAt D.K.a D.K.t z.2.2.1 ∧
      List.Forall₂ IsTold y.2.2.report.val z.2.2.2 ∧ z.2.2.2.length < 2 ^ 20 ∧ y.2.2.reported_until.val = 0 :=
  (sim_ready RD ST hp false).bind fun y z _ ⟨e, v, ⟨g, eL⟩, R, r2, r3⟩ => by
    obtain ⟨e', s, L⟩ := z
    obtain ⟨e'', r⟩ := y
    dsimp only at e eL; subst e; subst eL
    refine Sim.bind (r := fun (m : Slice U8) z => bytes m.val = z) ?_ fun x x' _ hx => ?_
    · rw [corrupt_eq]; split
      · exact .pure rfl
      · exact ((sim_seven RD ST hp unnamed).map fun _ _ h => by simpa using h.1).silent
    subst hx
    refine Sim.call ((ST _).eight _ _ _ _ _ x (Keys.fits_whole WH.out ..) R) fun ⟨u, r'⟩ ⟨k1, k2, k3⟩ => (Sim.refused k3).bind fun m z ez k => ?_
    have hz := ofStep_ok ez
    have h1 := Setting.step8_length _ hz
    have h2 : (settingOf O J D.toDealt s p.2.2 e'' g).items.length ≤ 64 := listed_length v
    exact .pure ⟨k.1, rfl, k.2.begun.2.1.session.2.2.2.1, k.2.begun.2.1.session.2.2.2.2, k.2.report,
      lt_of_le_of_lt (h1.trans (Nat.mul_le_mul (Nat.succ_le_succ (Nat.mul_le_mul_left 4 h2)) h2)) (by norm_num),
      by rw [k1]; exact r2⟩
include RD ST in
theorem sim_nine {p} (hp : Named2 p) (m6 m8 : Slice U8) :
    Sim (run9 J D p m6 m8) (nineS O J D.toDealt p (bytes m6.val) (bytes m8.val))
    fun y z => y.1 = z.1 ∧ y.2.me.val = z.1 ∧ bytes y.2.mu.val = muAt D.K.a D.K.t z.2.1 ∧ ∃ fs,
      List.Forall₂ IsTold y.2.report.val fs ∧ fs.length < 2 ^ 20 ∧ fs.drop y.2.reported_until.val = z.2.2.1 ∧
      y.2.signature.map (bytes ·.val) = z.2.2.2 :=
  (sim_seven RD ST hp m6).bind fun y z _ ⟨_, e, v, ⟨g, eL⟩, ⟨x6, h7⟩, R, _, r3⟩ => by
    obtain ⟨m, e', s, L, z⟩ := z
    obtain ⟨m', e'', r⟩ := y
    dsimp only at e eL; subst e; subst eL
    refine Sim.bind (r := fun (m : Slice U8) z => bytes m.val = z) ?_ fun x x' _ hx => ?_
    · rw [corrupt_eq]; split
      · exact .pure rfl
      · exact ((sim_eight RD ST hp unnamed).map fun _ _ h => by simpa using h.1).silent
    subst hx
    refine Sim.call ((ST _).nine _ _ _ _ { r with reported_until := r.report.len } x6 z x (Keys.fits_whole WH.out ..) h7
      ⟨⟨R.begun.1, ⟨R.begun.2.1.session, R.begun.2.1.role, R.begun.2.1.nonces, R.begun.2.1.xi2⟩, R.begun.2.2⟩, R.attempts,
        R.passes, R.report⟩ r3) fun ⟨u, r'⟩ ⟨k1, k3⟩ => (Sim.refused k3).bind fun _ u ez k => ?_
    have hz := ofStep_ok ez
    have h1 := Setting.step9_length _ hz
    have h3 := Setting.step7_length _ h7
    have h2 : (settingOf O J D.toDealt s p.2.2 e'' g).items.length ≤ 64 := listed_length v
    refine .pure ⟨rfl, k.1.begun.2.1.session.2.2.2.1, k.1.begun.2.1.session.2.2.2.2, _, k.1.report, ?_, ?_, k.2⟩
    · have := h1.trans h2; have : z.2.1.length ≤ 2 * 64 := h3.trans (Nat.mul_le_mul_left 2 h2); rw [List.length_append]; omega
    · have : r'.reported_until.val = z.2.1.length := by rw [k1, ← R.report.length_eq]; simp
      simp only [this, List.drop_left]
include RD in
theorem sim_honest (s : link.Session) : Sim (honest J s) (honestS J (listing s)) Eq := by
  refine Sim.call (RD.valid s) fun b h => ?_
  unfold honestS
  cases b
  · rw [if_neg (by simp), if_neg (by simpa using h)]; exact .throw _ _
  · rw [if_pos rfl, if_pos (h.1 rfl)]; exact .pure rfl
omit [nunatak_stateless.Ext] in
theorem honestS_ok {s : Listing} {es} (h : honestS J s = .ok es) :
    s.Valid ∧ es = [s.model.E₁, s.model.E₂].filter (· ≠ J) := by
  unfold honestS at h; split at h <;> cases h; exact ⟨‹_›, rfl⟩
omit [nunatak_stateless.Ext] in
theorem elim_ok {γ : Type} {o : Option γ} {c : γ} (h : (o.elim (.error none) .ok : SPlay γ) = .ok c) : o = some c := by
  cases o <;> cases h; rfl
omit [nunatak_stateless.Ext] in
theorem sim_entry (st : State) (k : ℕ) : Sim (entryAt st k) (entryS st k) Eq := by
  unfold entryAt entryS; cases st.passed[k]?; exacts [.throw _ _, .pure rfl]

include RD ST in
/-- **Each move of the code returns, and is its step on bytes.** -/
theorem play_eq (m : Move) (st : State) (h : ∀ p ∈ st.passed, Named2 p) :
    (play J D m st).run = ok (specPlay O J D.toDealt m st) := by
  have hp {k p} (e : entryS st k = .ok p) : Named2 p := h p (List.mem_of_getElem? (elim_ok e))
  cases m with
  | nonces rq =>
    refine Sim.eq ((sim_request RD false rq).bind fun x ⟨s, l⟩ hs hx => ?_)
    have hl : listing x.1 = s := hx.1
    refine (hl ▸ sim_honest RD x.1).bind fun es _ he e => ?_
    subst e
    obtain ⟨v, he⟩ := honestS_ok he
    dsimp only
    rw [hl]
    refine Sim.call (words_items (by norm_num) (by norm_num) _ (listed_length v) fun i => (truth D s).g i.1) fun w hw => ?_
    have k := Sim.mapM (f := fun e => begin D e x >>= fun r => lift (party.Run.record_roundings r w.deref) >>= told D e)
      (g := fun e => .ok (reportsOf D.toDealt s e (s.listed.map fun i => .rounding i.1 ((truthOf D.toDealt s).g i.1))))
      (r := Eq) es fun e me => by
        have he' : e = s.model.E₁ ∨ e = s.model.E₂ := by rw [he] at me; simpa using (List.mem_filter.1 me).1
        have hb := sim_begin ST (elim_ok hs) hx v he' 0 0
        rw [starts_whole WH.out, if_neg (not_not.2 v), if_neg (by simp [(started_some (elim_ok hs)).2])] at hb
        refine hb.bind (g := fun _ => .ok _) fun r g eg ⟨B, r1, r2, _⟩ => ?_
        refine Sim.call ((ST e).roundings s _ r w.deref (fun i => (truth D s).g i.1) B (started_some (elim_ok hs)).2 r1
          (by rw [deref_val]; exact hw)) fun r' ⟨e', k⟩ => ?_
        have := sim_told RD ST (e := e) (r := r') (s := s) (by rw [e']; exact B.session.2.2.2.1)
          (by rw [e']; exact B.session.2.2.2.2) k (by
            have := listed_length v; rw [List.length_map]; exact lt_of_le_of_lt this (by norm_num))
        rwa [show r'.reported_until.val = 0 by rw [e']; exact r2, List.drop_zero] at this
    have e2 : ∀ (l : List Party) (f : Party → List Bytes), (l.mapM (fun e => .ok (f e)) : SPlay _) = .ok (l.map f) :=
      fun l f => by induction l with
        | nil => rfl
        | cons a l ih => rw [List.mapM_cons, ih]; rfl
    rw [e2] at k
    exact k.bind (g := fun _ => .ok _) fun l l' el kl => .pure (by
      cases el; rw [List.forall₂_eq_eq_eq] at kl; subst kl; rw [List.flatMap_def])
  | attempts rq₁ rq₂ err =>
    refine Sim.eq ((sim_request RD true rq₁).bind fun x ⟨s, l₁⟩ hs hx => (sim_request RD true rq₂).bind fun y ⟨s', l₂⟩ hs' hy => ?_)
    have hl : listing x.1 = s := hx.1
    have hl' : listing y.1 = s' := hy.1
    dsimp only
    rw [hl, hl']
    split
    · exact .throw _ _
    rename_i es; have es := not_not.1 es; subst es
    refine (hl ▸ sim_honest RD x.1).bind fun es _ he e => ?_
    subst e
    obtain ⟨v, he⟩ := honestS_ok he
    refine (Sim.forM es fun e me => ?_).bind fun _ _ _ _ => .pure rfl
    have he' : e = s'.model.E₁ ∨ e = s'.model.E₂ := by rw [he] at me; simpa using (List.mem_filter.1 me).1
    rw [← id_map (begin D e _)]
    split
    · exact (sim_begin ST (elim_ok hs) hx v he' 0 0).map fun _ _ _ => trivial
    · exact (sim_begin ST (elim_ok hs') hy v he' 0 0).map fun _ _ _ => trivial
  | step6 k =>
    show ((entryAt st k >>= run6 J D) >>= _).run = _
    rw [bind_assoc]
    exact Sim.eq ((sim_entry st k).bind fun p _ e ep => by
      subst ep; exact (sim_six RD ST (hp e)).bind fun _ _ _ h => .pure (by rw [h]))
  | step7 k m6 =>
    show ((entryAt st k >>= fun p => run7 J D p m6) >>= _).run = _
    rw [bind_assoc]
    refine Sim.eq ((sim_entry st k).bind fun p _ e ep => ?_)
    subst ep
    refine (sim_seven RD ST (hp e) m6).bind fun y z _ ⟨h1, h2, v, ⟨g, eL⟩, ⟨x, h7⟩, R, r2, _⟩ => ?_
    have h3 := Setting.step7_length _ h7
    have h4 : z.2.2.2.1.items.length ≤ 64 := eL ▸ listed_length v
    have := sim_told RD ST (e := y.2.1) (r := y.2.2) (s := z.2.2.1) (by rw [R.begun.2.1.session.2.2.2.1, eL, h2]; rfl)
      (by rw [R.begun.2.1.session.2.2.2.2, eL]; rfl) R.report (by omega)
    rw [r2, List.drop_zero] at this
    exact this.bind (g := fun _ => .ok _) fun _ _ el kl => .pure (by cases el; rw [h1, kl, h2])
  | step8 k m7 =>
    show ((entryAt st k >>= fun p => run8 J D p m7) >>= _).run = _
    rw [bind_assoc]
    refine Sim.eq ((sim_entry st k).bind fun p _ e ep => ?_)
    subst ep
    refine (sim_eight RD ST (hp e) m7).bind fun y z _ ⟨h1, h2, h3, h4, h5, h6, r2⟩ => ?_
    have := sim_told RD ST (e := y.2.1) (r := y.2.2) (s := z.2.2.1) (h2 ▸ h3) h4 h5 h6
    rw [r2, List.drop_zero] at this
    exact this.bind (g := fun _ => .ok _) fun _ _ el kl => .pure (by cases el; rw [h1, kl, h2])
  | step9 k m6 m8 =>
    show ((entryAt st k >>= fun p => run9 J D p m6 m8) >>= _).run = _
    rw [bind_assoc]
    refine Sim.eq ((sim_entry st k).bind fun p _ e ep => ?_)
    subst ep
    refine (sim_nine RD ST (hp e) m6 m8).bind fun y z _ ⟨h2, h3, h4, fs, h5, h6, h7, h8⟩ => ?_
    have := sim_told RD ST (e := y.1) (r := y.2) (s := z.2.1) (h2 ▸ h3) h4 h5 h6
    rw [h7] at this
    exact this.bind (g := fun _ => .ok _) fun _ _ el kl => .pure (by cases el; rw [kl, h8, h2])

end Refine.Stateless.Code
