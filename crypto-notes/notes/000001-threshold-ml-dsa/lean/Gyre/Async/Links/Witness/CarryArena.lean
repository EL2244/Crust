import Gyre.Async.Links.Witness.CarryLink
import Gyre.Async.Links.Proof.Fit
import Adaptive.Records.Witness.Link
/-! # A script of an arena goes through on records and on lasting links -/
open Gyre.Async.Game Common Adaptive.Records Adaptive.Records.Net
open Quantum hiding mean mean_map mean_bind mean_const serve_map mean_mul mean_mono after
open scoped ENNReal
noncomputable section
namespace Gyre.Async.Links.Witness
open Gyre.Async.Arith Gyre.Async.Base Classical Filter
variable {L : Type} {G : Arena L} {κ : Code G} {last : Last G} {n : ℕ} {t : G.Tb} {σ : State ℕ (V L)} {f : Forgery}

/-- The state after the actions l. -/
def ending (t : G.Tb) (l : List G.A) (σ : State ℕ (V L)) : State ℕ (V L) := l.foldl (fun σ a => (acts G t a σ).2) σ
/-- What links need of an action in the state σ. An arrival goes between honest parties below n, and an injection from a
corrupt party to a process of an honest one. -/
def Laid (n : ℕ) (σ : State ℕ (V L)) (a : G.A) : Prop := match G.base a with
  | .arrive pid i => a = G.lift (.arrive pid i) ∧
      ∃ y ∈ σ.net[i]?, ¬ G.cor y.p ∧ whose G (parties σ) pid = some y.x.1 ∧ y.p < n ∧ y.x.1 < n
  | .inject pid q m => a = G.lift (.inject pid q m) ∧ G.cor q ∧ (whose G (parties σ) pid).isSome
  | _ => True
/-- Each action of the list meets P in the state that it finds. -/
def Along (P : State ℕ (V L) → G.A → Prop) (t : G.Tb) : List G.A → State ℕ (V L) → Prop
  | [], _ => True
  | a :: l, σ => P σ a ∧ Along P t l (acts G t a σ).2
abbrev Lays (n : ℕ) : G.Tb → List G.A → State ℕ (V L) → Prop := Along (Laid n)
theorem net_ending (s : Sound G) (l : List G.A) : σ.net <+: (ending t l σ).net := by
  induction l generalizing σ with
  | nil => exact List.prefix_rfl
  | cons a l ih => exact (s.grows t (G.name a) σ).trans ih

theorem parties_ending (s : Sound G) (l : List G.A) : parties σ <+: parties (ending t l σ) := by
  induction l generalizing σ with
  | nil => exact List.prefix_rfl
  | cons a l ih =>
    refine List.IsPrefix.trans (l₂ := parties (acts G t a σ).2) ?_ ih
    rcases s.act t a σ with e | ⟨v, σ', e, -, -, b⟩ <;> rw [e]
    exact b ▸ List.prefix_append ..
/-- What an arrival or an injection shows when the game takes it. -/
def Taken (σ : State ℕ (V L)) (a : G.A) : Prop := match G.base a with
  | .arrive pid i => a = G.lift (.arrive pid i) ∧ ∃ y ∈ σ.net[i]?, (parties σ)[pid]? = some y.x.1
  | .inject pid q m => a = G.lift (.inject pid q m) ∧ G.cor q ∧ pid < σ.procs.length
  | _ => True
/-- Processes belong to honest parties, and messages come from them. -/
def Kept (cor : ℕ → Bool) (σ : State ℕ (V L)) : Prop := (∀ q ∈ parties σ, ¬ cor q) ∧ ∀ y ∈ σ.net, y.p ∈ parties σ
theorem lays_of (s : Sound G) {l : List G.A} (h : Along Taken t l σ) (k : Kept G.cor (ending t l σ))
    (few : ∀ q ∈ parties (ending t l σ), q < n) : Lays n t l σ := by
  induction l generalizing σ with
  | nil => trivial
  | cons a l ih =>
    refine ⟨?_, ih h.2 k few⟩
    have own {pid q} (e : (parties σ)[pid]? = some q) : whose G (parties σ) pid = some q ∧ q < n :=
      have m := (parties_ending (t := t) s (a :: l)).subset (List.mem_of_getElem? e)
      ⟨Option.filter_eq_some_iff.2 ⟨e, by simpa using k.1 q m⟩, few q m⟩
    have := h.1
    unfold Taken at this
    unfold Laid
    generalize G.base a = b at this
    cases b <;> try trivial
    · obtain ⟨e, y, hy, o⟩ := this
      have m := k.2 y ((net_ending (t := t) s (a :: l)).subset (List.mem_of_getElem? hy))
      exact ⟨e, y, hy, k.1 _ m, (own o).1, few _ m, (own o).2⟩
    · exact ⟨this.1, this.2.1, by rw [(own (List.getElem?_eq_getElem (by simpa using this.2.2))).1]; rfl⟩

/-- The call on ideal frames that stands for an action. -/
def spoken (κ : Code G) (a : G.A) : (net κ).Ideal := match G.base a with
  | .arrive pid i => .arrive pid i
  | .inject pid q m => .pub (.inject pid q ⟨κ.head q 0 m, κ.enc _ m⟩)
  | _ => .pub (.act a)
def voiced (κ : Code G) (f : Forgery) : List G.A → Prog (net κ).Ideal (Ideal.Reply _) Forgery
  | [] => .ret f
  | a :: l => .ask (spoken κ a) fun _ => voiced κ f l
def played (f : Forgery) : List G.A → Coin.Prog G.Q G.R Forgery
  | [] => .ret f
  | a :: l => .ask (G.name a) fun _ => played f l
theorem law_played (l : List G.A) : lawWith (host G t) (ofCoins (played f l)) σ = .pure (f, ending t l σ) := by
  induction l generalizing σ with
  | nil => rfl
  | cons a l ih => exact (PMF.pure_bind ..).trans ih
theorem step_over (s : Sound G) {J : ℕ → ℕ → Prop} (hJ : ∀ i < n, ∀ j < n, ¬ G.cor i → ¬ G.cor j → J i j) {a} (h : Laid n σ a) (ok : κ.admits a)
    (fit : ¬ Misfit κ t σ f) (inj : ∀ pid q m, G.base a = .inject pid q m → κ.dec _ (κ.enc (κ.head q 0 m) m) = some m) :
    ∃ r, done last t (framesOn (N := net κ) J (spoken κ a) σ) = pure (r, (acts G t a σ).2) := by
  have plain (w : ¬ wired (G.base a)) : ∃ r, done last t (framesOn (N := net κ) J (.pub (.act a)) σ) = pure (r, (acts G t a σ).2) := by
    simp only [framesOn, pub, if_neg (not_or.2 ⟨w, not_not.2 ok⟩)]
    exact ⟨_, congrArg Prog.ret (grow_acts s a)⟩
  unfold Laid at h
  unfold spoken
  generalize e : G.base a = b at h plain inj
  cases b
  case arrive pid i =>
    obtain ⟨rfl, y, hy, c, o, l⟩ := h
    have c' : ¬ G.cor y.x.1 := by simpa using (Option.filter_eq_some_iff.1 o).2
    have d : κ.dec _ (κ.write (G.view y) y.x.2).2 = some y.x.2 := by_contra fun n => fit ⟨y, List.mem_of_getElem? hy, c, c', n⟩
    rw [Option.mem_def] at hy
    simp only [framesOn, frames, List.getElem?_map, hy, Option.map_some]
    rw [if_pos (by rintro _ ⟨⟩; exact hJ _ l.1 _ l.2 c c'), if_pos (show (net κ).owner σ pid = _ from o), if_neg (not_or.2 ⟨c, c'⟩)]
    refine ⟨some (acts G t (G.lift (.arrive pid i)) σ).1, ?_⟩
    simp only [d, Option.elim, if_neg fun n : G.cor y.p ∧ _ => c n.1]
    change Prog.ret (Prod.map some id (grow σ (takes G t pid y.p y.x.2 σ))) = _
    rw [takes, if_neg c, ← s.arrive t σ pid i y hy o, grow_acts s]; rfl
  case inject pid q m =>
    obtain ⟨rfl, c, o⟩ := h
    obtain ⟨b, o⟩ := Option.isSome_iff_exists.1 o
    simp only [framesOn, pub]
    rw [if_pos ⟨b, o, .inl c⟩]
    refine ⟨some (acts G t (G.lift (.inject pid q m)) σ).1, ?_⟩
    simp only [inj _ _ _ rfl, Option.elim, if_neg fun n : G.cor q ∧ ¬ _ => n.2 ok]
    change Prog.ret (Prod.map some id (grow σ (takes G t pid q m σ))) = _
    rw [takes, if_pos c, grow_acts s]; rfl
  all_goals exact plain (by simp [wired])
theorem law_over (s : Sound G) {J : ℕ → ℕ → Prop} (hJ : ∀ i < n, ∀ j < n, ¬ G.cor i → ¬ G.cor j → J i j) {l : List G.A} (h : Lays n t l σ)
    (ok : ∀ a ∈ l, κ.admits a) (fit : ¬ Misfit κ t (ending t l σ) f)
    (inj : ∀ a ∈ l, ∀ pid q m, G.base a = .inject pid q m → κ.dec _ (κ.enc (κ.head q 0 m) m) = some m) :
    lawWith (steps last) ((voiced κ f l).serve (framesOn (N := net κ) J) σ) t = .pure ((f, ending t l σ), t) := by
  induction l generalizing σ with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨r, e⟩ := step_over (last := last) (t := t) (f := f) s hJ h.1 (ok a List.mem_cons_self)
      (fun ⟨y, m, k⟩ => fit ⟨y, (net_ending s _).subset m, k⟩) (inj a List.mem_cons_self)
    rw [voiced, Prog.serve, ← Prog.bind_eq, lawWith_seq, law_done, e, lawWith_pure, PMF.pure_bind]
    exact ih h.2 (fun b m => ok b (List.mem_cons_of_mem _ m)) fit fun b m => inj b (List.mem_cons_of_mem _ m)
theorem script_le (s : Sound G) {J : ℕ → ℕ → Prop} (hJ : ∀ i < n, ∀ j < n, ¬ G.cor i → ¬ G.cor j → J i j) {l : List G.A} {S}
    (ok : ∀ a ∈ l, κ.admits a) (fit : ∀ t ∈ (G.tables S).support, ¬ Misfit κ t (ending t l .init) f)
    (inj : ∀ a ∈ l, ∀ pid q m, G.base a = .inject pid q m → κ.dec _ (κ.enc (κ.head q 0 m) m) = some m) :
    Textbook.pr (G.tables S) (fun t => Lays n t l .init ∧ last t (ending t l .init) f) ≤
      (world G last S).Pr (idealOn J fun _ => voiced κ f l) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← mean_ind, Env.law_true]
  refine mean_mono _ fun t ht => ?_
  by_cases h : Lays n t l .init
  · simp only [idealOn, mean_lawWith_seq]
    rw [mean_lawWith_map, lawWith_call, mean_pure, law_over s hJ h ok (fit t ht) inj, mean_pure, lawWith_call, mean_pure]
    exact ind_mono (·.2)
  · simp [ind_neg fun k : _ ∧ _ => h k.1]

/-! ## Counts -/
theorem over_calls {Q : Type} {R : Q → Type} {o : Q → Bool} {w : ℕ} (h : (x : (net κ).Ideal) → Prog Q R (x.Reply _))
    (arr : ∀ p i, (h (.arrive p i)).Calls o w) (inj : ∀ p q m, (h (.pub (.inject p q m))).Calls o w)
    (act : ∀ a, (h (.pub (.act a))).Calls o w) (l : List G.A) : ((voiced κ f l).via h).Calls o (w * l.length) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    refine Prog.Calls.bind_le (a := w) ?_ (fun _ => ih) (by rw [List.length_cons, Nat.mul_succ, Nat.add_comm])
    unfold spoken
    cases G.base a <;> first | exact arr .. | exact inj .. | exact act _
theorem post_calls {T : Type} {o : (net κ).Real ℕ T → Bool} {a b : ℕ} (h0 : o (.pub .look) = false)
    (h1 : ∀ i k, (o (.seal i k)).toNat ≤ a) (h2 : ∀ p k t c, (o (.open p k t c)).toNat ≤ b) (p i) : (post p i).Calls o (a + b) := by
  refine .bind_le (.call_zero h0 0) (fun v => ?_) (Nat.zero_add _).le
  rcases v.heads[i]? with _ | y
  · trivial
  · refine .bind ((Prog.Calls.call _).mono (h1 ..)) ?_
    rintro (_ | w)
    exacts [trivial, (Prog.Calls.call _).mono (h2 ..)]
theorem deliver_calls {K T : Type} [Fintype T] [Nonempty T] {Λ : Link (net κ) K ℕ T} {o : Λ.Call → Bool} {a b : ℕ}
    (h0 : o (.pub .look) = false) (h : ∀ x, o (.admin x) = false) (h1 : ∀ e u i k, (o (.seal e u i k)).toNat ≤ a)
    (h2 : ∀ e u p k t c, (o (.open e u p k t c)).toNat ≤ b) (pub p i) : (deliver Λ pub p i).Calls o (a + b) := by
  refine .bind_le (.call_zero h0 0) (fun v => ?_) (Nat.zero_add _).le
  rcases v.heads[i]? with _ | y
  · trivial
  rw [Option.elim_some]
  dsimp only
  generalize pick _ = e
  rcases e with _ | e
  · trivial
  refine .bind_le (.call_zero (h _) 0) ?_ (Nat.zero_add _).le
  rintro (_ | s)
  · trivial
  refine .bind_le (.call_zero (h _) 0) (fun s' => ?_) (Nat.zero_add _).le
  generalize Option.bind s' _ = s'
  rcases s' with _ | s'
  · trivial
  refine .bind ((Prog.Calls.call _).mono (h1 ..)) ?_
  rintro (_ | w)
  exacts [trivial, (Prog.Calls.call _).mono (h2 ..)]
theorem courier_counted {K T : Type} [Fintype T] [Nonempty T] [Fintype K] [Nonempty K] (Λ : Link (net κ) K ℕ T) (l : List G.A) :
    Counted (courier Λ fun _ => voiced κ f l) 0 0 (2 * l.length) 0 l.length l.length := by
  have meets {o : Λ.Call → Bool} {a b m : ℕ} (h0 : o (.pub .look) = false) (h : ∀ x, o (.admin x) = false)
      (h1 : ∀ e u i k, (o (.seal e u i k)).toNat ≤ a) (h2 : ∀ e u p k t c, (o (.open e u p k t c)).toNat ≤ b)
      (h3 : ∀ p q m, (o (.pub (.inject p q m))).toNat ≤ a + b) (h4 : ∀ x, (o (.pub (.act x))).toNat ≤ a + b) (e : (a + b) * l.length ≤ m) :
      (courier Λ fun _ => voiced κ f l).Meets o (Law.Plain Link.queried · 1) 0 0 m :=
    ⟨Wit.mass_first one_pos, fun v => caps_after.2 (Law.spends_of_calls (over_calls (delivered Λ v.2.1) (deliver_calls h0 h h1 h2 _)
      (fun _ _ _ => (Prog.Calls.call _).mono (h3 ..)) (fun _ => (Prog.Calls.call _).mono (h4 _)) l).law e fun _ _ _ => trivial)⟩
  exact ⟨meets (a := 1) (b := 1) rfl (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
      (fun _ => Nat.zero_le _) le_rfl,
    meets (a := 0) (b := 0) rfl (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun _ => le_rfl) (by simp),
    meets (a := 0) (b := 1) rfl (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun _ => le_rfl) (by simp),
    meets (a := 0) (b := 1) rfl (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
      (fun _ => Nat.zero_le _) (by simp)⟩
theorem poster_calls {T : Type} [Fintype T] [Nonempty T] (l : List G.A) (v : Input) : let A := poster (T := T) (fun _ => voiced κ f l) v
    Law.Calls asks' A 0 ∧ Law.Calls moves' A l.length ∧ Law.Calls opens A l.length := by
  have one {o : (net κ).Real ℕ T → Bool} {b m : ℕ} (h0 : o (.pub .look) = false) (h1 : ∀ i k, (o (.seal i k)).toNat ≤ 0)
      (h2 : ∀ p k t c, (o (.open p k t c)).toNat ≤ b) (h3 : ∀ p q m, (o (.pub (.inject p q m))).toNat ≤ 0 + b)
      (h4 : ∀ x, (o (.pub (.act x))).toNat ≤ 0 + b) (e : (0 + b) * l.length ≤ m) :
      Law.Calls o (poster (T := T) (fun _ => voiced κ f l) v) m :=
    ((over_calls posted (post_calls h0 h1 h2) (fun _ _ _ => (Prog.Calls.call _).mono (h3 ..))
      (fun _ => (Prog.Calls.call _).mono (h4 _)) l).mono e).law
  exact ⟨one (b := 0) rfl (fun _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) (by simp),
    one (b := 1) rfl (fun _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) (by simp),
    one (b := 1) rfl (fun _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (by simp)⟩
theorem over_arrivals (l : List G.A) : Law.Calls arrivals (voiced κ f l) l.length := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨(Bool.toNat_le _).trans (by simp), fun _ => Law.calls_mono ih (by have := Bool.toNat_le (arrivals (spoken κ a)); simp; omega)⟩
theorem played_calls (s : Sound G) {l : List G.A} (ok : ∀ a ∈ l, κ.admits a) :
    (played f l).Calls (!queries G ·) l.length ∧ (played f l).Calls (strange κ) 0 := by
  induction l with
  | nil => exact ⟨trivial, trivial⟩
  | cons a l ih =>
    have q : queries G (G.name a) = false := by simpa [queries, Option.isSome_iff_ne_none] using (s.named _).2 ⟨a, rfl⟩
    have z : strange κ (G.name a) = false := decide_eq_false fun ⟨b, e, k, _⟩ => k (s.inj e ▸ ok a List.mem_cons_self)
    have := ih fun b m => ok b (List.mem_cons_of_mem _ m)
    exact ⟨⟨by simp [q], fun _ => by simpa [q] using this.1⟩, by simp [z], fun _ => by simpa [z] using this.2⟩

/-! ## A link for all pairs, and short slots -/
def marked (n : ℕ) (e : {x : Fin n × Fin n // x.1 ≤ x.2}) : Bytes := List.replicate (Nat.pair e.1.1 e.1.2) 0
/-- Toy primitives: each string passes as a signature, and the public key opens each ciphertext. -/
abbrev allPairs (n : ℕ) (φ : Format L) (B : ℕ) (ok : G.A → Bool) (T : Type) [Fintype T] [Nonempty T] :
    Link (net (padded φ (fun _ _ _ => B) B ok)) (Fin 256) ℕ T where
  n := n
  E := {x : Fin n × Fin n // x.1 ≤ x.2}
  Sd := Fin 256
  Cn := Fin 256
  EK := Fin 256
  DK := Fin 256
  CT := Fin 256
  Y := T × (Fin (B + 1) → ZMod 256)
  Γ := Adaptive.Records.Witness.blank
  who j := j
  lo e := e.1.1
  hi e := e.1.2
  gen d := (d, d)
  enc k c := (c + k, c)
  dec k c := c - k
  text | .card e k => 0 :: k :: marked n e | .capsule e k c => 1 :: k :: c :: marked n e | .other m => 2 :: m
  cut | .tag .. => (·.1) | .pad k _ => fun y i => y.2 (i.castLE k.hd.2)
  apart := by
    rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ e
    simp only [Sym2.eq_iff, Fin.le_def] at e h h'
    exact Subtype.ext (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
  text_inj := by
    have inj {e e'} (h : marked n e = marked n e') : e = e' := by
      have := Nat.pair_eq_pair.1 (List.replicate_left_injective _ h)
      exact Subtype.ext (Prod.ext (Fin.ext this.1) (Fin.ext this.2))
    rintro (_ | _ | _) (_ | _ | _) h <;> simp only [List.cons.injEq] at h
    all_goals first | exact absurd h.1 (by decide) | skip
    · rw [h.2.1, inj h.2.2]
    · rw [h.2.1, h.2.2.1, inj h.2.2.2]
    · rw [h.2]
  cut_law z := by have := (sized φ (fun _ _ _ => B) B ok).2 ℕ T z; cases z <;> exact this
theorem allPairs_works (φ : Format L) (B ok T) [Fintype T] [Nonempty T] :
    (∀ i < n, ∀ j < n, Paired (allPairs (G := G) n φ B ok T) i j) ∧ works (allPairs (G := G) n φ B ok T) 1 = 1 := by
  refine ⟨fun i hi j hj => ?_, ?_⟩
  · rcases le_total i j with h | h
    exacts [⟨⟨(⟨i, hi⟩, ⟨j, hj⟩), h⟩, rfl⟩, ⟨⟨(⟨j, hj⟩, ⟨i, hi⟩), h⟩, Sym2.eq_swap⟩]
  · have all {β : Type} (p : PMF β) {P : β → Prop} (h : ∀ a ∈ p.support, P a) : Textbook.pr p P = 1 := by
      rw [Textbook.pr, ← mean_ind, mean_congr _ fun a m => ind_pos (h a m), mean_const, ENNReal.toReal_one]
    have pass (b j x) : passing (allPairs (G := G) n φ B ok T) b j x = 1 :=
      all _ fun a m => ⟨(), (PMF.mem_support_pure_iff ..).1 m, trivial⟩
    exact all _ fun y _ e => ⟨add_sub_cancel_right .., (pass ..).ge, (pass ..).ge⟩
theorem short_all (l : List (Act ℕ (V L))) : ∃ ℓ, ∀ a ∈ l, Quantum.Lazy.short ℓ a := by
  have each {β : Type} (l : List β) {P : ℕ → β → Prop} (h : ∀ a, ∀ᶠ ℓ in atTop, P ℓ a) : ∀ᶠ ℓ in atTop, ∀ a ∈ l, P ℓ a :=
    (eventually_all_finite l.finite_toSet).2 fun a _ => h a
  refine (each l fun a => ?_).exists
  unfold Quantum.Lazy.short
  split
  swap; · simp
  next s =>
    rcases s.out with _ | o
    · simp
    simp only [Option.all_some, List.all_eq_true]
    refine each _ ?_
    rintro (⟨_, z⟩ | _)
    · simpa using eventually_ge_atTop z.length
    · simp
/-- **A script that passes the test in the arena passes it on records and links.** -/
theorem onLinks_of (s : Sound G) {big : Filter G.Inp} {most} (l : List G.A) (f : Forgery) (len : l.length ≤ most)
    (h : ∀ᶠ S in big, ∃ t ∈ (G.tables S).support, Lays n t l .init ∧ last t (ending t l .init) f) :
    OnLinks G last big n most := by
  intro φ
  obtain ⟨B, inj, fit⟩ := fitting s φ l.toFinset l.length
  obtain ⟨ℓ, short⟩ := short_all (l.map G.base)
  have ok : ∀ a ∈ l, (padded φ (fun _ _ _ => B) B (· ∈ l.toFinset) : Code G).admits a := fun a m => by simpa using m
  have le {J : ℕ → ℕ → Prop} (hJ : ∀ i < n, ∀ j < n, ¬ G.cor i → ¬ G.cor j → J i j) (S) := script_le (last := last) (f := f) (S := S) s hJ ok
    (fun t ht k => by
      have := fit S (fun _ => played f l) fun _ => played_calls s ok
      rw [chance_eq, ENNReal.toReal_eq_zero_iff] at this
      simp only [law_played, mean_pure] at this
      exact (mean_ind_eq_zero _ _).1 (this.resolve_right (mean_ind_ne_top _ _)) t ht k)
    fun a m pid q x e => (sized φ _ _ _).1 _ _ (le_min (inj a (by simpa using m) pid q x e) (inj a (by simpa using m) pid q x e))
  refine ⟨B, ℓ, l.length, l.toFinset, fun S => Textbook.pr (G.tables S) fun t => Lays n t l .init ∧ last t (ending t l .init) f,
    len, fun b m => short _ (List.mem_map_of_mem (by simpa using m)), fit, h.mono fun S ⟨t, ht, k⟩ => ?_,
    fun T _ _ => ⟨poster fun _ => voiced _ f l, poster_calls l, fun S => (le (fun _ _ _ _ _ _ => trivial) S).trans (recordsDeliver ..)⟩,
    fun K T _ _ _ _ Λ hΛ => ⟨_, courier_counted (f := f) Λ l, fun S ρ h0 h1 => le_trans ?_
      (linksDeliver _ _ _ K T _ _ Λ _ _ ρ _ h0 h1 fun _ => over_arrivals l)⟩, fun T _ _ => ⟨_, allPairs_works φ B _ T⟩⟩
  · beta_reduce
    rw [Textbook.pr, ← mean_ind]
    exact ENNReal.toReal_pos (fun z => (mean_ind_eq_zero _ _).1 z t ht k) (mean_ind_ne_top _ _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le hΛ S) ENNReal.toReal_nonneg) (pow_nonneg h0 _)
end Gyre.Async.Links.Witness
