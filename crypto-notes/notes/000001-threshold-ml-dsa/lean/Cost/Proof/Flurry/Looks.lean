import Cost.Proof.Flurry.Plan
import Cost.Proof.Range.Procs
import Cost.Proof.Range.Lattice
import Cost.Proof.Recipe.Self
/-! # Programs on H over a look, acts with a state, the desk, the strings and the KEM -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (onH bare ex_serve)
open Cost.Nilas (ex_then ex_pure ex_if ex_lib)
variable {G : Setting} {F : Form} {Q σ τ α β : Type} {R : Q → Type} {J : Port Q R} {v w : Val} {c c' c'' : Code} {n n' γ : ℕ} {r : Rep α} {r' : Rep β}

/-! ## A program on H alone, over a look that reads a state -/
/-- On (the input of `c`, the state that `lc` reads). -/
abbrev overLook (c lc : Code) : Code := .comp .fst (.serve c (.pair (.comp lc (.pair (.comp .snd .fst) .snd)) .snd))
theorem ex_look {look : Bytes → Prog Q R Out} {lc : Code} (hγ : 16 ≤ γ) (hl : ∀ y, Ex lib 0 J (pair (code y) w) (look y) (sized 2050) lc (toll γ ((code y).size + 2) - 16))
    {p : Prog (bare γ).Q (bare γ).R α} (h : Ex lib 0 (bare γ).port v p r c n) : Ex lib 0 J (pair v w) (onH look p) r (overLook c lc) (n + 3) := by
  let g : (x : (bare γ).Q) → Prog Q R ((bare γ).R x) := fun | .inl y => look y | .inr e => e.elim
  have H : Hosts lib 0 (bare γ).port J (fun k (_ : Unit) t => k = 0 ∧ t = w) (fun x s => (·, s) <$> g x) (.pair (.comp lc (.pair (.comp .snd .fst) .snd)) .snd) := ⟨by
    rintro (y | e) u s t k hc ⟨rfl, rfl⟩
    · obtain rfl : u = code (.inl y : (bare γ).Q) := Sum.inl.inj hc
      have a := (hl y).after (v := pair (code (.inl y : (bare γ).Q)) t) (c' := .pair (.comp .snd .fst) .snd) (k := 5) rfl
      have f : (bare γ).port.fee (.inl y) = toll γ ((code y).size + 2) := (Range.bare_toll ..).trans (congrArg _ (by change 1 + (code y).size + 1 = _; omega))
      have : 32 ≤ toll γ ((code y).size + 2) := le_trans (by omega) (Nat.mul_le_mul_left γ (Nat.le_add_left 2 _))
      exact (a.out.maps (·, s) fun r => (pair r.1 t, r.2 + 1 + 1)).mono (by
        rintro _ _ j ⟨o, z, ⟨p, p'⟩, rfl, rfl⟩
        exact ⟨p.1, 0, ⟨rfl, rfl⟩, by rw [f]; simp only; omega⟩)
    · exact e.elim, fun _ _ _ h => nomatch h⟩
  have a := ex_serve H h.out (s := ()) (t := w) (k := 0) ⟨rfl, rfl⟩
  rw [Common.serve_still] at a
  refine ⟨?_⟩
  rw [run]
  have e : onH look p = Prod.fst <$> (·, ()) <$> p.via g := by rw [Functor.map_map]; exact (id_map _).symm
  rw [e]
  refine (a.maps Prod.fst fun r => (r.1.fst, r.2 + 1 + 1)).mono ?_
  rintro _ _ j ⟨o, z, ⟨y, i, k, ⟨p₁, p₂⟩, p₃, ⟨rfl, -⟩, p₄⟩, rfl, rfl⟩
  exact ⟨p₃ ▸ p₁, by simp only; omega⟩
theorem ex_bare {p : Prog (bare γ).Q (bare γ).R α} (h : Ex (bare γ).library 0 (bare γ).port v p r c n) : Ex lib 0 (bare γ).port v p r c n := (ex_lib _).1 h

/-! ## Acts -/
namespace Front
theorem ex_zero' {p : Prog Q R α} {k : ℕ} (y : Val) (e : y = num 0) (h' : Ex lib 0 J v p r c'' n) (h : run lib c v = pure (y, k) := by rfl) :
    Ex lib 0 J v p r (.ite c c' c'') (k + n + 1) := ex_zero (e ▸ h) h'
theorem pos_of {y : Val} (e : y.fst = num 1) : y ≠ num 0 := by rintro rfl; cases e
/-- From (`v`, a state that `S` holds), the code plays the act, and leaves a result or a refusal beside a state that `S'` holds. -/
def Ac (J : Port Q R) (v : Val) (S : Rep σ) (p : Act σ R α) (r : Rep α) (S' : Rep σ) (c : Code) (n : ℕ) : Prop :=
  ∀ s w, S s w → Ex lib 0 J (pair v w) (p.run s) (both (maybe r) S') c n
variable {S S' S'' : Rep σ} {p : Act σ R α}
theorem Ac.mono (h : Ac J v S p r S' c n) {r₁ : Rep α} {S₀ S₁ : Rep σ} (h₀ : ∀ s w, S₀ s w → S s w) (hr : ∀ a w, r a w → r₁ a w) (h₁ : ∀ s w, S' s w → S₁ s w)
    (hn : n ≤ n') : Ac J v S₀ p r₁ S₁ c n' := fun s w u => (h s w (h₀ _ _ u)).mono (fun a z ⟨x, y⟩ => ⟨by
      rcases a with ⟨_ | a, s⟩; exacts [x, ⟨x.1, hr _ _ x.2⟩], h₁ _ _ y⟩) hn
abbrev acBind (c c' : Code) : Code := .comp (.ite (.comp .fst .snd) (.comp c' (.pair (.pair (.comp .fst .fst) (.comp .snd (.comp .fst .snd))) (.comp .snd .snd)))
  (.pair (.num 0) (.comp .snd .snd))) (.pair .id c)
theorem ac_bind {f : α → Act σ R β} (h : Ac J v S p r S' c n) (hS : ∀ s w, S' s w → S'' s w) (h' : ∀ z : Held r, Ac J (pair v z.w) S' (f z.a) r' S'' c' n') :
    Ac J v S (p >>= f) r' S'' (acBind c c') (n + n' + 24) := fun s w u => by
  rw [act_run_bind]
  refine (ex_then (h s w u) (r' := both (maybe r') S'') (m' := n' + 21) fun z => ?_).mono (fun _ _ => id) (by omega)
  obtain ⟨⟨o, s'⟩, y, h1, h2⟩ := z
  cases o with
  | none => exact (ex_zero' (k := 3) y.fst h1
      (ex_pure (⟨pair (num 0) y.snd, 5, rfl, ⟨rfl, hS _ _ h2⟩, le_rfl⟩ : Ev lib _ _ _ _ 5))).mono (fun _ _ => id) (by omega)
  | some a => exact (ex_pos (w := y.fst) (k := 3) rfl (pos_of h1.1)
      ((h' ⟨a, y.fst.snd, h1.2⟩ s' y.snd h2).after (k := 13) rfl)).mono (fun _ _ => id) (by omega)
/-- An act that reads the state and leaves it. -/
theorem ac_read {o : σ → Option α} (e : ∀ s, p.run s = pure (o s, s)) (h : ∀ s w, S s w → Ev lib (pair v w) (o s) (maybe r) c n) :
    Ac J v S p r S (.pair c .snd) (n + 2) := fun s w u => e s ▸ ex_pure (Short.ev_both (h s w u) (ev_snd u))
theorem ac_pure {a : α} (h : ∀ s w, S s w → Ev lib (pair v w) a r c n) : Ac J v S (pure a) r S (.pair (.pair (.num 1) c) .snd) (n + 5) :=
  (ac_read (o := fun _ => some a) (fun _ => rfl) fun s w u => (h s w u).tag 1 fun _ x => ⟨rfl, x⟩).mono (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (by simp; omega)
theorem ac_test {P : Prop} {b : ℕ} (h : ∀ s w, S s w → Ev lib (pair v w) P (sized b) c n) :
    Ac J v S (test P) (fun _ _ => P) S (.pair (.ite c (.pair (.num 1) (.num 0)) (.num 0)) .snd) (n + 7) :=
  (ac_read (o := fun _ => if P then some () else none) (fun _ => rfl) fun s w u => (h s w u).branch (fun _ => test_zero)
    (fun e => (⟨_, 4, rfl, by rw [if_pos e]; exact ⟨rfl, e⟩, le_rfl⟩ : Ev lib _ _ _ _ 4)) fun e => (⟨_, 1, rfl, by rw [if_neg e]; rfl, le_rfl⟩ : Ev lib _ _ _ _ 1)).mono
    (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (by simp)
theorem ac_ite {P : Prop} {_ : Decidable P} {p' : Act σ R α} {b m : ℕ} (h : ∀ s w, S s w → Ev lib (pair v w) P (sized b) c m) (h₁ : P → Ac J v S p r S' c' n)
    (h₂ : ¬ P → Ac J v S p' r S' c'' n') : Ac J v S (if P then p else p') r S' (.ite c c' c'') (m + max n n' + 1) := fun s w u => by
  rw [act_run_ite]; exact ex_if (h s w u) (fun e => h₁ e s w u) fun e => h₂ e s w u
/-- A change of the state. -/
theorem ac_write {f : σ → σ} {a : α} (e : ∀ s, p.run s = pure (some a, f s)) (ha : r a (num 0)) (h : ∀ s w, S s w → Ev lib (pair v w) (f s) S' c n) :
    Ac J v S p r S' (.pair (.pair (.num 1) (.num 0)) c) (n + 5) := fun s w u => e s ▸ (ex_pure (Short.ev_both
      (⟨_, 4, rfl, ⟨rfl, ha⟩, le_rfl⟩ : Ev lib _ (some a) (maybe r) (.pair (.num 1) (.num 0)) 4) (h s w u))).mono (fun _ _ => id) (by omega)
/-- A program that reads the state and leaves it. -/
theorem ac_up {x : σ → Prog Q R α} (e : ∀ s, p.run s = (fun a => (some a, s)) <$> x s) (h : ∀ s w, S s w → Ex lib 0 J (pair v w) (x s) r c n) :
    Ac J v S p r S (.comp (.pair (.pair (.num 1) .snd) (.comp .snd .fst)) (.pair .id c)) (n + 11) := fun s w u => e s ▸ (Ex.mapBy (h s w u) fun z =>
      (⟨pair (pair (num 1) z.w) w, 8, rfl, ⟨⟨rfl, z.ok⟩, u⟩, le_rfl⟩ : Ev lib _ (some z.a, s) (both (maybe r) S) _ 8)).mono (fun _ _ => id) (by omega)
theorem ac_at {u : Val} {k : ℕ} (h : Ac J u S p r S' c n) (e : run lib c' v = pure (u, k)) : Ac J v S p r S' (.comp c (.pair (.comp c' .fst) .snd)) (n + k + 5) :=
  fun s w x => ((h s w x).after (k := 1 + k + 1 + 1 + 1) (by rw [run, run]; change Prog.bind (Prog.bind (run lib c' v) _) _ = _; rw [e]; rfl)).mono (fun _ _ => id) (by omega)
/-- One round of a loop over an act. -/
def turnOf {k : ℕ} (f : Fin k → Act σ R α) (y : Option (Fin k → α) × σ) (i : Fin k) : Prog Q R (Option (Fin k → α) × σ) :=
  y.1.elim (pure (none, y.2)) fun g => (fun x => (x.1.map (update g i), x.2)) <$> (f i).run y.2
theorem fold_none {k : ℕ} (f : Fin k → Act σ R α) (s : σ) : ∀ l : List (Fin k), l.foldlM (turnOf f) (none, s) = pure (none, s)
  | [] => rfl | _ :: l => fold_none f s l
theorem fold_succ {k : ℕ} (f : Fin (k + 1) → Act σ R α) (a : α) : ∀ (l : List (Fin k)) (y : Option (Fin k → α) × σ),
    (l.map Fin.succ).foldlM (turnOf f) (y.1.map (Fin.cons a), y.2) = (fun x => (x.1.map (Fin.cons a), x.2)) <$> l.foldlM (turnOf fun i => f i.succ) y
  | [], _ => rfl
  | i :: l, (none, s) => by rw [Option.map_none, fold_none, fold_none]; rfl
  | i :: l, (some g, s) => by
    simp only [List.map_cons, List.foldlM_cons, turnOf, Option.map_some, Option.elim_some, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun x => .trans ?_ (fold_succ f a l (x.1.map (update g i), x.2)))
    rcases x with ⟨_ | b, _⟩; exacts [rfl, by simp only [Option.map_some, Fin.cons_update]]
theorem each_fold : ∀ {k : ℕ} (f : Fin k → Act σ R α) (g : Fin k → α) (s : σ), (each k f).run s = (List.finRange k).foldlM (turnOf f) (some g, s)
  | 0, _, g, s => congrArg (fun g => (pure (some g, s) : Prog Q R _)) (Subsingleton.elim _ _)
  | k + 1, f, g, s => by
    rw [each_succ_run, act_run_bind, List.finRange_succ, List.foldlM_cons, turnOf, Option.elim_some, bind_map_left]
    refine congrArg _ (funext fun ⟨o, s'⟩ => ?_)
    cases o with
    | none => exact (fold_none f s' _).symm
    | some a =>
      have e : update g 0 a = Fin.cons a (Fin.tail g) := by ext i; cases i using Fin.cases <;> simp [Fin.tail]
      refine .trans ?_ ((congrArg (fun g => List.foldlM (turnOf f) (some g, s') _) e).trans (fold_succ f a _ (some (Fin.tail g), s'))).symm
      rw [← each_fold, map_eq_pure_bind]
      refine (act_run_bind ..).trans ?_
      exact congrArg _ (funext fun ⟨o, _⟩ => by cases o <;> rfl)
theorem size_place {k : ℕ} (hk : k ≤ 128) (i : Fin k) : (code i).size ≤ 8 := Nilas.size_nat (k := 7) (i.isLt.trans_le hk)
/-- The list of all places, as a constant. -/
theorem places_made (k : ℕ) (hk : k ≤ 128) : Made 1200 fun c => ∀ v, Ev lib v (List.finRange k) (many (sized 8) 128) c 1200 := by
  have m : many (sized 8) 128 (List.finRange k) (code (List.finRange k)) := (many_code fun x _ => ⟨rfl, size_place hk x⟩).le (by simpa using hk)
  have s : (code (List.finRange k)).size ≤ 1200 := (code_of_many m).2.trans (by rw [List.length_finRange]; omega)
  exact ⟨quote (code (List.finRange k)), fun v => ⟨_, _, run_quote lib v _, m, s⟩, (size_quote _).trans_le s⟩
abbrev turnCode (c : Code) : Code := .ite (.comp .fst (.comp .snd .fst))
  (.comp (.pair (.ite (.comp .fst .snd) (.pair (.num 1) (ap .put (.comp .snd (.comp .fst (.comp .snd (.comp .fst .fst))))
      (.pair (.comp .snd .fst) (.comp .snd (.comp .fst .snd))))) (.num 0)) (.comp .snd .snd))
    (.pair .id (.comp c (.pair (.pair (.comp .fst (.comp .fst .fst)) .snd) (.comp .snd (.comp .snd .fst)))))) (.comp .snd .fst)
/-- A loop over at most 128 places. `I i` holds the state when `i` places are left, and some value is held by 0. -/
theorem ac_each {k : ℕ} (hk : k ≤ 128) {f : Fin k → Act σ R α} (I : ℕ → Rep σ) (down : ∀ i s w, I (i + 1) s w → I i s w) {a₀ : α} (h₀ : r a₀ (num 0))
    (h : ∀ i (j : Fin k), Ac J (pair v (code j)) (I (i + 1)) (f j) r (I i) c n) :
    Ac J v (I k) (each k f) (table r) (I 0) (foldCode (places_made k hk).code (.pair (.pair (.num 1) (.num 0)) .snd) (turnCode c)) (k * (n + 200) + 1300) := fun s w u => by
  rw [each_fold f (fun _ => a₀)]
  have l := ((places_made k hk).spec (pair v w)).as (r' := many (sized 8) k) (e' := List.finRange k) fun _ x => x.le (by simp)
  refine (Ex.fold (n'' := n + 100) (fun i => both (maybe (table r)) (I i)) l (⟨pair (pair (num 1) (num 0)) w, 6, rfl,
    ⟨⟨rfl, fun _ => (get_zero _).symm ▸ h₀⟩, by rw [List.length_finRange]; exact u⟩, le_rfl⟩ : Ev lib _ _ _ _ 6) fun i _ y z => ?_).mono (fun _ _ => id) ?_
  · obtain ⟨⟨o, s'⟩, y, h1, h2⟩ := y; obtain ⟨j, _, rfl, sj⟩ := z
    cases o with
    | none => exact (ex_zero' (k := 5) y.fst h1
        (ex_pure (⟨y, 3, rfl, ⟨h1, down _ _ _ h2⟩, le_rfl⟩ : Ev lib _ _ _ _ 3))).mono (fun _ _ => id) (by omega)
    | some g =>
      refine (ex_pos (w := y.fst) (k := 5) rfl (pos_of h1.1)
        (Ex.mapBy (m' := 60) ((h i j s' y.snd h2).after (k := 13) rfl) fun x => ?_)).mono (fun _ _ => id) (by omega)
      obtain ⟨⟨o, s''⟩, x, g1, g2⟩ := x
      refine (Short.ev_both (r := maybe (table r)) (m := 55) ?_ (⟨x.snd, 3, rfl, g2, le_rfl⟩ : Ev lib _ s'' (I i) (.comp .snd .snd) 3)).le (by omega)
      cases o with
      | none => exact ⟨num 0, 5, by rw [run]; change Prog.bind (if x.fst = num 0 then _ else _) _ = _; rw [if_pos (show x.fst = num 0 from g1)]; rfl, rfl, by omega⟩
      | some a => exact ⟨pair (num 1) (y.fst.snd.put (code j).path x.fst.snd), 3 + (2 + (9 + (3 + 5 + 1) + 1 + 2 * (code j).size + 1) + 1) + 1, by
          rw [run]; change Prog.bind (if x.fst = num 0 then _ else _) _ = _
          rw [if_neg (pos_of g1.1)]; rfl, ⟨rfl, Nilas.Core.table_put h1.2 g1.2⟩, by omega⟩
  · have : k.size ≤ 8 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul_left k (show n + 100 + k.size + 23 ≤ n + 200 by omega)
    omega
end Front

/-! ## The desk, the strings and the KEM -/
theorem Laid.mono {W W' : ℕ} {ek own} {d : Board F} (h : Laid W n ek own d w) (hW : W ≤ W') (hn : n ≤ n') : Laid W' n' ek own d w :=
  ⟨h.h, h.vk, h.sent, h.joined, h.signed, h.taken, many_mono (fun _ _ => sized_le (by unfold big; omega)) h.passed (h.passed.1.trans (by omega)), h.ek, h.own⟩
/-- The empty desk, from the three tables of keys. -/
abbrev deskCode (vk ek own : Code) : Code := .pair (.num 0) (.pair vk (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair ek (.pair own (.num 0)))))))))
theorem laid_empty {W : ℕ} {ek own} {vk : Party F.G → Instance} {m m' m'' : ℕ} (h : Ev lib v vk (table asCode) c m) (h' : Ev lib v ek (table fun e u => u = code e ∧ Small e) c' m')
    (h'' : Ev lib v own (table asCode) c'' m'') :
    Ev lib v (⟨none, vk, fun _ _ => none, ∅, [], []⟩ : Board F) (Laid W 0 ek own) (deskCode c c' c'') (m + m' + m'' + 16) := by
  obtain ⟨a, i, e, p, l⟩ := h.out; obtain ⟨a', i', e', p', l'⟩ := h'.out; obtain ⟨a'', i'', e'', p'', l''⟩ := h''.out
  refine ⟨pair (num 0) (pair a (pair (num 0) (pair (num 0) (pair (num 0) (pair (num 0) (pair (num 0) (pair a' (pair a'' (num 0))))))))),
    1 + (i + (1 + (1 + (1 + (1 + (1 + (i' + (i'' + 1 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1, by simp only [run, e, e', e'']; rfl,
    ⟨⟨rfl, nofun⟩, p, ⟨fun _ _ => by simp [at', Val.fst, Val.snd, get_zero, maybe], fun _ _ => nofun⟩, asSet_zero (by simp), asSet_zero (by simp),
      fun h _ => (get_zero _).trans (by simp [Taken, code]), many_nil.2 rfl, p', p''⟩, by omega⟩
def mask (D : Finset (Party G)) : Bytes := List.ofFn fun j => if j ∈ D then 1 else 0
theorem vouch_eq (k : Kit) (h : Bytes) (r : Vouch G) :
    (strings G k).vouch h r = 0 :: 1 :: 0 :: Fin.ofNat 256 h.length :: (h ++ (mask r.D ++ (List.ofFn r.kid ++ (r.pk ++ r.terms)))) := by
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]; rfl
theorem pair_eq (k : Kit) (h : Bytes) (x : Party G × Party G × Bytes) :
    (strings G k).pair h x = 0 :: 1 :: 1 :: Fin.ofNat 256 h.length :: (h ++ (Fin.ofNat 256 x.1 :: Fin.ofNat 256 x.2.1 :: x.2.2)) :=
  List.append_assoc ([0, 1, 1, Fin.ofNat 256 h.length] ++ h) [_, _] _
theorem strings_apart (G : Setting) (k : Kit) (hN : G.N ≤ 256) : (strings G k).Apart := fun h => by
  refine ⟨fun r hr r' hr' e => ?_, fun x y e => ?_, fun r x e => ?_⟩
  · rw [vouch_eq, vouch_eq] at e
    have e := List.append_cancel_left (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).2).2
    obtain ⟨e₁, e⟩ := List.append_inj e (by rw [mask, mask, List.length_ofFn, List.length_ofFn])
    obtain ⟨e₂, e⟩ := List.append_inj e (by rw [List.length_ofFn, List.length_ofFn])
    obtain ⟨e₃, e₄⟩ := List.append_inj e (Eq.trans hr (Eq.symm hr'))
    have e₀ : r.D = r'.D := Finset.ext fun j => by
      have := congrFun (List.ofFn_injective e₁) j
      by_cases u : j ∈ r.D <;> by_cases u' : j ∈ r'.D <;> simp only [u, u', if_true, if_false] at this ⊢ <;> exact absurd this (by decide)
    have e₂ := List.ofFn_injective e₂
    cases r; cases r'; simp only at e₀ e₂ e₃ e₄; rw [e₀, e₂, e₃, e₄]
  · rw [pair_eq, pair_eq] at e
    have e := List.append_cancel_left (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).2).2
    simp only [List.cons.injEq, Fin.ext_iff, Fin.val_ofNat] at e
    have := x.1.isLt; have := y.1.isLt; have := x.2.1.isLt; have := y.2.1.isLt
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) e.2.2)
  · rw [vouch_eq, pair_eq] at e; exact absurd (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1 (by decide)
theorem played_ex [Data α] [Nonempty α] [Faithful α] {t : ℕ} {P : α → Prop} (h : Law.Calls Sum.isRight (link (R' := (alone γ).R) (alone γ).library c v) 0 ∧
    Pays (alone γ).R (alone γ).library (alone γ).ρ c v 0 t fun r _ => ∃ y, r = code y ∧ P y) :
    Ex lib 0 (bare γ).port v ((played c v : Common.P α).via (bare γ).hash) (fun y w => w = code y ∧ P y) c t := by
  have a := sim_self (O := alone γ) h.2 h.1
  have e : (played c v : Common.P α).via (bare γ).hash = (fun r => decode r.1) <$> (run (alone γ).library c v).via (lower (alone γ)) := by
    have e₀ : run (alone 0).library c v = run (alone γ).library c v := (congrFun (Nilas.run_lib (alone 0) c) v).trans (congrFun (Nilas.run_lib (alone γ) c) v).symm
    rw [played, result_eq, e₀, Common.via_map, Common.via_via, Common.via_map, Functor.map_map, Common.via_via]
    refine congrArg (fun g => _ <$> Prog.via g _) (funext fun | .inl u => ?_ | .inr _ => rfl)
    by_cases y : Cost.Codes (alone 0).Q u
    · obtain ⟨x, rfl⟩ := y
      rw [← Common.bind_ret (lower (alone 0) _), ← Common.bind_ret (lower (alone γ) _), lower_code]
      refine .trans ?_ (lower_code (O := alone γ) x _).symm
      rcases x with x | x; exacts [rfl, x.elim]
    · have z (O : Oracles) (y : ¬ Cost.Codes O.Q u) : lower O (.inl u) = pure (num 0) := dif_neg y
      rw [z _ y, z (alone γ) y]; rfl
  refine (ex_lib (bare γ)).1 ⟨e ▸ a.left _ ?_⟩
  rintro _ y j ⟨rfl, l, x, e, p⟩
  exact ⟨by rw [e, decode_code]; exact ⟨rfl, p⟩, by omega⟩
theorem kitCode (F : Form) [Fine F] : KitCode F := fun γ t h =>
  ⟨played_ex (P := fun y : Bytes × Bytes => Small y.1 ∧ Small y.2) h.1, fun e u => played_ex (P := fun y : Bytes × PairKey => Small y.1) (h.2.1 e u), fun dk c u u' =>
    (played_ex (P := fun _ : PairKey => True) ⟨(h.2.2 dk c u u').1, Ends.mono (fun _ _ ⟨a, y, b⟩ => ⟨a, y, b, trivial⟩) (h.2.2 dk c u u').2⟩).mono (fun _ _ x => x.1) le_rfl⟩
end Cost.Flurry
