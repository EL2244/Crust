import Adaptive.Records.Statement.Seeds
import Adaptive.Records.Proof.LinkTop
import Quantum.Puncture.Main
/-! # One seed for each party -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function Tables Net Link Link.Seeds
open Quantum hiding mean mean_map mean_bind mean_const serve_map
open scoped ENNReal
variable {G I α K S T β γ : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T] {L : Link N K S T} {D : L.Seeds}
  {E : Env G RG} {pub : L.box.Public}

abbrev Hashes (L : Link N K S T) := Tab fun _ : (Fin 1 → K) × L.box.X => L.Y
def plainSide (L : Link N K S T) (E : Env G RG) : (x : L.Side) → L.Γ.Book L.n × E.σ → PMF (Side.Reply L x × L.Γ.Book L.n × E.σ) :=
  (L.Γ.beside L.n False E).answer
abbrev evU (E : Env G RG) (q : Under L β) := ev (plainSide L E) (fun _ => unif L.Y) q
def pointed (L : Link N K S T) : (c : L.box.Call L.Side) → L.box.State → Under L (c.Reply L.box (Side.Reply L) × L.box.State) :=
  Box.host Box.State.point (fun b c s => .ret (Box.decaps b c s)) fun y => call (Sum.inl y)
theorem boxed_eq (p : L.Code β) (m) : Seeds.boxed p m = p.serve (pointed L) m := rfl
def bare (p : Prog G RG β) : Under L β := p.via fun y => call (Sum.inl (Sum.inl y))
theorem boxed_machine (p : Prog G RG β) (m) : Seeds.boxed (L := L) (machine p) m = (·, m) <$> bare p := by
  rw [boxed_eq, machine, serve_via, bare, ← serve_still]
  exact congrArg (p.serve · m) (funext fun y => funext fun s => serve_call ..)
theorem boxed_derived (σ : N.St) (sd cn hit) (n : D.Λ) (x m) :
    Seeds.boxed (derived (fun y => machine (N.oracle y σ)) pub sd cn hit n x) m =
      (·, m) <$> derived (fun y => bare (L := L) (N.oracle y σ)) pub sd cn hit n x := by
  have one {β} {y} (f : N.RO y → β) : Seeds.boxed (L := L) (f <$> machine (N.oracle y σ)) m = (·, m) <$> (f <$> bare (N.oracle y σ)) := by
    rw [boxed_eq, serve_map, ← boxed_eq, boxed_machine]; simp only [Functor.map_map]
  rcases x with e | ⟨e, ek⟩ <;> simp only [derived] <;> split_ifs <;> first | rfl | exact one _
theorem boxed_other (σ : N.St) (e ek m) : Seeds.boxed (D.other (fun y => machine (N.oracle y σ)) pub e ek) m =
    (·, m) <$> D.other (fun y => bare (L := L) (N.oracle y σ)) pub e ek := by
  simp only [other]; split_ifs
  · rfl
  · rw [boxed_eq, serve_map, ← boxed_eq, boxed_machine]; simp only [Functor.map_map]
theorem code_ask (y : N.O) (w) : code (L := L) pub (.pub (.ask y)) w = (·, w) <$> machine (N.oracle y w.1) := by
  simp only [code, Net.pub, machine, via_map, Functor.map_map]
theorem served_derived {pub'} (sd cn hit) (n : D.Λ) (x w) :
    (derived (fun y => call (Link.Call.pub (.ask y))) pub' sd cn hit n x).serve (code pub) w =
      (·, w) <$> derived (fun y => machine (N.oracle y w.1)) pub' sd cn hit n x := by
  have one {β} {y} (f : N.RO y → β) : (f <$> call (R := Link.Call.Reply) (Link.Call.pub (.ask y))).serve (code (L := L) pub) w =
      (·, w) <$> (f <$> machine (N.oracle y w.1)) := by
    rw [serve_map, serve_call, code_ask]; simp only [Functor.map_map]
  rcases x with e | ⟨e, ek⟩ <;> simp only [derived] <;> split_ifs <;> first | rfl | exact one _
theorem served_other {pub'} (e ek w) : (D.other (fun y => call (Link.Call.pub (.ask y))) pub' e ek).serve (code pub) w =
    (·, w) <$> D.other (fun y => machine (N.oracle y w.1)) pub' e ek := by
  simp only [other]; split_ifs
  · rfl
  · rw [serve_map, serve_call, code_ask]; simp only [Functor.map_map]

/-! ## A hidden seed is not met -/
def Hits (s : D.State) : D.Call → Prop | .derive n x => n = s.1 x.owner ∧ x.owner ∉ s.2.1 | _ => False
theorem unif_update {J Λ : Type} [Fintype J] [DecidableEq J] [Fintype Λ] [Nonempty Λ] (j : J) (g : (J → Λ) → ℝ≥0∞) :
    mean (unif (J → Λ)) g = mean (unif Λ) fun v => mean (unif (J → Λ)) fun f => g (update f j v) := by
  let e : Λ × (J → Λ) ≃ Λ × (J → Λ) := ⟨fun z => (z.2 j, update z.2 j z.1), fun z => (z.2 j, update z.2 j z.1), fun z => by simp, fun z => by simp⟩
  rw [← mean_unif_prod fun z : Λ × (J → Λ) => g (update z.2 j z.1)]
  exact (((mean_unif_equiv e fun z => g z.2).trans (mean_unif_prod _)).trans (mean_const _ (mean (unif (J → Λ)) g))).symm
def merge {J Λ : Type} (X : Set J) (a b : J → Λ) : J → Λ := fun j => if j ∈ X then a j else b j
theorem unmet (p : Prog D.Call (Seeds.Call.Reply D) (Option D.Call)) (X a w m Y u) :
    mean (unif (Fin L.n → D.Λ)) (fun b => evU E (p.serve (host False) (merge X a b, X, w, m)) Y u
      fun r _ _ => ind (∃ x ∈ r.1, Hits r.2 x)) ≤ (Fintype.card D.Λ : ℝ≥0∞)⁻¹ := by
  induction p using Prog.induction_do generalizing X a w m Y u with
  | hp o =>
    simp only [serve_pure, evU, ev_pure]
    by_cases h : ∃ n x, o = some (.derive n x) ∧ x.owner ∉ X
    · obtain ⟨n, x, rfl, h⟩ := h
      rw [unif_update x.owner]
      refine (mean_mono _ fun v _ => mean_le _ fun b _ => ind_mono (p' := v = n) ?_).trans ((mean_ind_eq ..).trans (unif_apply _)).le
      rintro ⟨_, ⟨rfl⟩, e, -⟩
      simpa [merge, h] using e.symm
    · refine mean_le _ fun b _ => (ind_neg ?_).trans_le zero_le
      rintro ⟨_ | ⟨n, x⟩ | _ | _, e, y⟩ <;> first | exact y | exact h ⟨n, x, e, y.2⟩
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, evU, ev_bind, ev_map, ev_sample]
    rw [mean_comm]; exact mean_le _ fun v _ => ih v X a w m Y u
  | hc x k ih =>
    have swap {δ} (q : Under L δ) (F : (Fin L.n → D.Λ) → δ → Hashes L → L.Γ.Book L.n × E.σ → ℝ≥0∞)
        (h : ∀ v Y u, mean (unif (Fin L.n → D.Λ)) (fun b => F b v Y u) ≤ (Fintype.card D.Λ : ℝ≥0∞)⁻¹) :
        mean (unif (Fin L.n → D.Λ)) (fun b => evU E q Y u (F b)) ≤ (Fintype.card D.Λ : ℝ≥0∞)⁻¹ :=
      (mean_comm ..).trans_le (mean_le _ fun r _ => h ..)
    simp only [serve_seq, serve_call, evU, ev_bind]
    rcases x with x | ⟨n, x⟩ | ⟨e, ek⟩ | j <;> simp only [host, ev_map]
    · exact swap _ _ fun v Y u => ih _ X a _ _ Y u
    · have key (b : Fin L.n → D.Λ) : (n = merge X a b x.owner ∧ (False ∨ x.owner ∈ X)) = (n = a x.owner ∧ x.owner ∈ X) := by
        by_cases h : x.owner ∈ X <;> simp [merge, h]
      simp only [key]
      exact swap _ _ fun v Y u => ih _ X a _ _ Y u
    · exact swap _ _ fun v Y u => ih _ X a _ _ Y u
    · simp only [ev_pure]
      by_cases f : N.fell w.1 (L.who j)
      · simp only [if_pos f]
        by_cases h : j ∈ X
        · simpa only [merge, if_pos h, Set.insert_eq_of_mem h] using ih (some (a j)) X a w m Y u
        · rw [unif_update j]
          refine mean_le _ fun v _ => le_of_eq_of_le (mean_congr _ fun b _ => ?_) (ih (some v) (insert j X) (update a j v) w m Y u)
          have : merge X a (update b j v) = merge (insert j X) (update a j v) b := funext fun i => by
            by_cases e : i = j
            · subst e; simp [merge, h]
            · simp [merge, e]
          rw [this, show merge (insert j X) (update a j v) b j = v by simp [merge]]
      · simp only [if_neg f]; exact ih none X a w m Y u

/-! ## With hidden seeds apart, the game is the game around the wrapper -/
def evQ (E : Env G RG) (q : L.Code β) (m : L.box.State) (Y : Hashes L) (u : L.Γ.Book L.n × E.σ)
    (F : β → L.box.State → Hashes L → L.Γ.Book L.n × E.σ → ℝ≥0∞) : ℝ≥0∞ := evU E (Seeds.boxed q m) Y u fun r => F r.1 r.2
variable {m : L.box.State} {Y : Hashes L} {u : L.Γ.Book L.n × E.σ}
theorem evQ_pure (a : β) (F) : evQ E (pure a) m Y u F = F a m Y u := by simp only [evQ, evU, boxed_eq, serve_pure, ev_pure]
theorem evQ_seed (e : L.E) (F) : evQ E (keys (aux (.seed e))) m Y u F = F (m.coins.1 e) { m with seen := m.seen ∪ {x | x = e} } Y u := by
  simp only [evQ, evU, boxed_eq, keys, aux, via_call, serve_call, pointed, Box.host, ev_ret, id]
theorem evQ_coins (e : L.E) (F) : evQ E (keys (aux (.coins e))) m Y u F = F (m.coins.2 e) { m with seen := insert e m.seen } Y u := by
  simp only [evQ, evU, boxed_eq, keys, aux, via_call, serve_call, pointed, Box.host, ev_ret]
theorem keys_map' (p : Setting L β) (f : β → γ) : keys (f <$> p) = f <$> keys p := via_map ..
theorem evQ_bind (q : L.Code β) (f : β → L.Code γ) (F) :
    evQ E (q >>= f) m Y u F = evQ E q m Y u fun a m Y u => evQ E (f a) m Y u F := by simp only [evQ, evU, boxed_eq, serve_seq, ev_bind]
theorem evQ_map (q : L.Code β) (f : β → γ) (F) : evQ E (f <$> q) m Y u F = evQ E q m Y u fun a => F (f a) := by
  simp only [evQ, evU, boxed_eq, serve_map, ev_map]
theorem evQ_sample (p : PMF β) (F) : evQ E (sample p) m Y u F = mean p fun a => F a m Y u := by
  simp only [evQ, evU, boxed_eq, serve_sample, ev_map, ev_sample]
abbrev seeing (m : L.box.State) (s : Set L.E) : L.box.State := { m with seen := s }
theorem evQ_seen (q : L.Code β) {F F'} (H : ∀ a s s' Y u, F a (seeing m s) Y u = F' a (seeing m s') Y u) (s s') :
    evQ E q (seeing m s) Y u F = evQ E q (seeing m s') Y u F' := by
  induction q using Prog.induction_do generalizing s s' Y u with
  | hp a => exact (evQ_pure ..).trans ((H ..).trans (evQ_pure ..).symm)
  | hs β l k ih => simp only [evQ_bind, evQ_sample]; exact mean_congr _ fun v _ => ih v s s'
  | hc c k ih =>
    simp only [evQ_bind]
    simp only [evQ, evU, boxed_eq, serve_call, pointed] at ih ⊢
    rcases c with ⟨p, x⟩ | ⟨b, c⟩ | e | b | y <;> simp only [Box.host]
    · by_cases al : m.Allows p x
      · rw [if_pos (show (seeing m s).Allows p x from al), if_pos (show (seeing m s').Allows p x from al)]
        refine (ev_bind (cell (m.point p x)) (fun y => pure (some y, seeing m s)) _).trans (.trans ?_
          (ev_bind (cell (m.point p x)) (fun y => pure (some y, seeing m s')) _).symm)
        simp only [ev_pure]; congr 1; funext y Y u; exact ih _ s s'
      · rw [if_neg (show ¬ (seeing m s).Allows p x from al), if_neg (show ¬ (seeing m s').Allows p x from al), ev_ret, ev_ret]
        exact ih _ s s'
    · generalize Box.pickOne _ = o
      rcases o with _ | e
      · simp only [Option.elim, ev_map, ev_ret]; exact ih _ s s'
      · simp only [Option.elim, ev_ret]; exact ih _ s s'
    · simp only [ev_ret]; exact ih _ _ _
    · simp only [ev_ret]; exact ih _ _ _
    · simp only [ev_map]; congr 1; funext y Y u; exact ih _ s s'
theorem evQ_all (c : L.E → Prog L.Call Link.Call.Reply β) (v : L.E → β) (w)
    (h : ∀ e s, ∃ s', ∀ F, evQ E ((c e).serve (code pub) w) (seeing m s) Y u F = F (v e, w) (seeing m s') Y u) (s) :
    ∃ s', ∀ F, evQ E ((Seeds.all c).serve (code pub) w) (seeing m s) Y u F = F (v, w) (seeing m s') Y u := by
  have go (k : ℕ) (f : Fin k → L.E) (s) : ∃ s', ∀ F, evQ E ((each k fun i => c (f i)).serve (code pub) w) (seeing m s) Y u F =
      F (fun i => v (f i), w) (seeing m s') Y u := by
    induction k generalizing s with
    | zero => exact ⟨s, fun F => (evQ_pure ..).trans (by congr 2; exact Subsingleton.elim _ _)⟩
    | succ k ih =>
      obtain ⟨s₁, a⟩ := h (f 0) s
      obtain ⟨s₂, b⟩ := ih (fun i => f i.succ) s₁
      refine ⟨s₂, fun F => ?_⟩
      simp only [each_succ, serve_seq, evQ_bind, a, b, serve_pure, evQ_pure]
      congr 2; exact Fin.cons_self_tail fun i => v (f i)
  obtain ⟨s', a⟩ := go _ (Fintype.equivFin L.E).symm s
  exact ⟨s', fun F => by simp only [Seeds.all, serve_map, evQ_map, a, Equiv.symm_apply_apply]⟩
theorem wrap_run (p : Prog D.Call (Seeds.Call.Reply D) β) (fin : β → N.St × N.Tally S → Hashes L → L.Γ.Book L.n × E.σ → ℝ≥0∞)
    (seed X sd cn w s s') (h1 : ∀ e, L.lo e ∈ X → sd e = m.coins.1 e) (h2 : ∀ e, L.hi e ∈ X → cn e = m.coins.2 e) :
    evU E (p.serve (host False) (seed, X, w, seeing m s)) Y u (fun y => fin y.1 y.2.2.2.1) =
      evQ E ((p.serve (wrapper seed m.pub) (X, sd, cn)).serve (code m.pub) w) (seeing m s') Y u fun y _ => fin y.1.1 y.2 := by
  induction p using Prog.induction_do generalizing X sd cn w s s' Y u with
  | hp a => simp only [serve_pure, evU, ev_pure, evQ_pure]
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, serve_map, evU, ev_bind, ev_map, ev_sample, evQ_bind, evQ_map, evQ_sample]
    exact mean_congr _ fun v _ => ih v X sd cn w s s' h1 h2
  | hc x k ih =>
    simp only [serve_seq, serve_call, evU, ev_bind, evQ_bind]
    rcases x with x | ⟨n, x⟩ | ⟨e, ek⟩ | j <;> simp only [host, wrapper, ev_map, serve_map, serve_call, evQ_map]
    · exact evQ_seen (code m.pub x w) (F := fun a m' Y u => evU E ((k a.1).serve (host False) (seed, X, a.2, m')) Y u _)
        (fun a s s' Y u => ih _ X sd cn _ s s' h1 h2) s s'
    · have : derived (fun y => bare (L := L) (N.oracle y w.1)) m.pub m.coins.1 m.coins.2 (n = seed x.owner ∧ (False ∨ x.owner ∈ X)) n x =
          derived (fun y => bare (N.oracle y w.1)) m.pub sd cn (n = seed x.owner ∧ x.owner ∈ X) n x := by
        rw [false_or]
        rcases x with e | ⟨e, ek⟩ <;> simp only [derived] <;> split_ifs with a <;> first | rfl | rw [h1 e a.2] | rw [h2 e a.2]
      rw [served_derived, evQ_map, evQ, boxed_derived, boxed_derived, this, evU, ev_map, ev_map]
      congr 1; funext v Y u; exact ih _ X sd cn w s s' h1 h2
    · rw [served_other, evQ_map, evQ, boxed_other, boxed_other, evU, ev_map, ev_map]
      congr 1; funext v Y u; exact ih _ X sd cn w s s' h1 h2
    · have look : code (L := L) m.pub (.pub .look) w = pure (N.shown w.1, w) := rfl
      simp only [ev_pure, serve_seq, serve_call, look, evQ_bind, evQ_pure]
      by_cases f : N.fell w.1 (L.who j)
      · rw [if_pos f, if_pos (show (N.shown w.1).fell (L.who j) from f)]
        obtain ⟨s₁, a⟩ := evQ_all (E := E) (pub := m.pub) (m := m) (Y := Y) (u := u) (fun e => call (Link.Call.admin (.seed e)))
          (fun e => if N.fell w.1 (L.who (L.lo e)) then some (m.coins.1 e) else none) w (fun e s => by
            simp only [serve_call, code, admin]; split
            exacts [⟨_, fun F => by rw [keys_map', evQ_map, evQ_map, evQ_seed]⟩, ⟨s, fun F => evQ_pure ..⟩]) s'
        obtain ⟨s₂, b⟩ := evQ_all (E := E) (pub := m.pub) (m := m) (Y := Y) (u := u) (fun e => call (Link.Call.admin (.coins e)))
          (fun e => if N.fell w.1 (L.who (L.hi e)) then some (m.coins.2 e) else none) w (fun e s => by
            simp only [serve_call, code, admin]; split
            exacts [⟨_, fun F => by rw [keys_map', evQ_map, evQ_map, evQ_coins]⟩, ⟨s, fun F => evQ_pure ..⟩]) s₁
        simp only [serve_seq, evQ_bind, a, b, serve_pure, evQ_pure]
        refine ih _ _ _ _ w s s₂ (fun e i => ?_) fun e i => ?_ <;> split
        · rfl
        · next n => exact h1 e (i.resolve_left fun x => n (x ▸ f))
        · rfl
        · next n => exact h2 e (i.resolve_left fun x => n (x ▸ f))
      · rw [if_neg f, if_neg (show ¬ (N.shown w.1).fell (L.who j) from f)]
        simp only [serve_pure, evQ_pure]; exact ih _ X sd cn w s s' h1 h2

/-! ## Counts -/
theorem plain_derived {X : Type} {RX : X → Type} {o : X → Bool} {ask : (y : N.O) → Prog X RX (N.RO y)} (h : ∀ y, Law.Plain o (ask y) 1)
    (sd cn hit) (n : D.Λ) (x) : Law.Plain o (derived ask pub sd cn hit n x) 1 := by
  rcases x with e | ⟨e, ek⟩ <;> simp only [derived] <;> split_ifs <;> first | trivial | exact (plain_map _).2 (h _)
theorem host_points {a : G → Bool} (ho : ∀ y s, Law.Plain a (N.oracle y s) 1) (always : Prop) :
    Law.Pointwise Seeds.queried (Sum.elim (Sum.elim a fun _ => false) fun _ => true) 1 (host (D := D) always) := by
  have b {β} {p : Prog G RG β} {k} (u : Law.Plain a p k) :
      Law.Plain (Sum.elim (Sum.elim a fun _ => false) fun _ => true) (bare (L := L) p) k := by
    induction p generalizing k with
    | ret b => trivial
    | draw l k ih => exact u.elim
    | ask x f ih => exact ⟨u.1, u.2.1, fun y => ih y (u.2.2 y)⟩
  rintro (x | ⟨n, x⟩ | _ | _) s hx <;> try cases hx
  · obtain ⟨f, pf, e⟩ := code_pointwise (pub := s.2.2.2.pub) ho x s.2.2.1 hx
    obtain ⟨g, pg, e'⟩ := Law.Plain.serve (host_pointwise (a' := Sum.elim a fun _ => false) Box.State.point
      (fun b c s => .ret (Box.decaps b c s)) (fun y => call (Sum.inl y)) fun y hy => ⟨hy, one_pos, fun _ => trivial⟩) pf s.2.2.2
    refine ⟨g, pg, ?_⟩
    rw [host, e, boxed_eq, serve_map, pointed, e']; simp only [Functor.map_map]
  · exact ⟨_, plain_derived (fun y => b (ho y _)) _ _ _ n x, by rw [host, boxed_derived, Functor.map_map]⟩
theorem wrapper_points (seed : Fin L.n → D.Λ) : Law.Pointwise Seeds.queried Link.queried 1 (wrapper seed pub) := by
  rintro (x | ⟨n, x⟩ | _ | _) s hx <;> try cases hx
  · exact ⟨call x, ⟨hx, one_pos, fun _ => trivial⟩, rfl⟩
  · exact ⟨_, plain_derived (o := Link.queried) (ask := fun y => call (Link.Call.pub (.ask y))) (fun y => by exact ⟨rfl, one_pos, fun _ => trivial⟩) _ _ _ n x, rfl⟩
theorem calls_wrapper {o : L.Call → Bool} {c : D.Call → Bool} (h1 : o (.pub .look) = false)
    (h2 : ∀ e, o (.admin (.seed e)) = false ∧ o (.admin (.coins e)) = false) (h3 : ∀ x, o x → c (.old x))
    (h4 : ∀ y, o (.pub (.ask y)) → (∀ n x, c (.derive n x)) ∧ ∀ e ek, c (.foreign e ek)) (seed : Fin L.n → D.Λ) (x s) :
    (wrapper seed pub x s).Calls o (c x).toNat := by
  have le {a b : Bool} (h : a → b) : a.toNat ≤ b.toNat := by cases a <;> cases b <;> simp_all
  have many {β} (f : L.E → Prog L.Call Link.Call.Reply β) (h : ∀ e, (f e).Calls o 0) : (Seeds.all f).Calls o 0 :=
    .map ((Prog.Calls.each fun _ => h _).mono (by simp))
  rcases x with x | ⟨n, x⟩ | ⟨e, ek⟩ | j
  · exact .map ((Prog.Calls.call x).mono (le (h3 x)))
  · refine .map ?_
    rcases x with e | ⟨e, ek⟩ <;> simp only [derived] <;> split_ifs <;>
      first | exact .pure _ _ | exact .map ((Prog.Calls.call (Link.Call.pub (.ask _))).mono (le fun a => (h4 _ a).1 _ _))
  · exact .map (.ite (.pure _ _) (.map ((Prog.Calls.call (Link.Call.pub (.ask _))).mono (le fun a => (h4 _ a).2 _ _))))
  · exact .bind_le (.call_zero (x := Link.Call.pub .look) h1 0) (b := 0) (fun _ => .ite (.bind (many _ fun e => .call_zero (h2 e).1 _)
      fun _ => .bind (many _ fun e => .call_zero (h2 e).2 _) fun _ => .pure _ 0) (.pure _ _)) (Nat.zero_le _)
theorem wrap_alike {A : D.Foe} {o ok q d h} (hA : A.Meets o ok q d h) (hok : ∀ f, ok f → Law.Plain Seeds.queried f 1) (i) :
    Alike (.draw (unif (Fin L.n → D.Λ)) fun seed => ((A.shadow i).serve (wrapper seed i.2.1)
      (∅, fun _ => Classical.arbitrary _, fun _ => Classical.arbitrary _)).bind fun r => .ret r.1) ((wrap A).shadow i) :=
  Alike.draw _ fun seed _ => shadow_serve (fun a _ => .ret a) (hA.2 i) (fun f u => stays_plain (wrapper_points seed) (hok f u)) _ _

/-! ## The claim -/
abbrev dealing (z : L.box.Coins) : L.box.State := L.box.deal (fun e => (L.gen (z.1 e)).1) z
abbrev askKeys (L : Link N K S T) : Under L (Fin L.n → L.Γ.PK) := call (Sum.inl (Sum.inr Scheme.Call.keys))
theorem boxed_keys (m : L.box.State) : Seeds.boxed (keys (aux (.sig .keys))) m = (·, m) <$> askKeys L := rfl
def opening (D : L.Seeds) : Under L (L.Input × D.State) := sample (unif L.box.Coins) >>= fun z =>
  Seeds.boxed (machine N.start) (dealing z) >>= fun y => Seeds.boxed (keys (aux (.sig .keys))) (dealing z) >>= fun vk =>
    sample (unif (Fin L.n → D.Λ)) >>= fun b => pure ((y.1.1, (dealing z).pub, vk.1), b, ∅, (y.1.2, fun _ => [], 0), dealing z)
theorem ev_opening (C : L.Input × D.State → Under L γ) (F) : evU E (opening D >>= C) Y u F = mean (unif L.box.Coins) fun z =>
    evU E (bare N.start) Y u fun y Y u => evU E (askKeys L) Y u fun vk Y u => mean (unif (Fin L.n → D.Λ)) fun b =>
      evU E (C ((y.1, (dealing z).pub, vk), b, ∅, (y.2, fun _ => [], 0), dealing z)) Y u F := by
  simp only [opening, evU, ev_bind, ev_sample, boxed_machine, ev_map, ev_pure]
  congr 1; funext z; congr 1; funext y Y u
  exact ev_map (askKeys L) (·, dealing z) _
theorem evQ_keys (F) : evQ E (keys (aux (.sig .keys))) m Y u F = evU E (askKeys L) Y u fun vk => F vk m :=
  ev_map (g := plainSide L E) (ν := fun _ => unif L.Y) (askKeys L) (·, m) fun r => F r.1 r.2
theorem evQ_machine (p : Prog G RG β) (F) : evQ E (machine p) m Y u F = evU E (bare p) Y u fun a => F a m := by
  rw [evQ, boxed_machine, evU, ev_map]
theorem evQ_alike {q q' : L.Code β} (a : Alike q q') (F) : evQ E q m Y u F = evQ E q' m Y u F := by
  simp only [evQ, evU, ev, boxed_eq, mean_lawWith_serve, a.lawWith_eq]
theorem evQ_alike' {q q' : Prog L.Call Link.Call.Reply β} (a : Alike q q') (w F) :
    evQ E (q.serve (code pub) w) m Y u F = evQ E (q'.serve (code pub) w) m Y u F := by
  simp only [evQ, evU, ev, boxed_eq, mean_lawWith_serve, a.lawWith_eq]
theorem late_inner {r : ℕ} {A : D.Foe} {a q d h n} (hA : A.Meets Seeds.keyed (Law.Plain Seeds.queried · 1) q d h)
    (f : Fits E (wrap A) a q d h n) (i : I) (vk) (w : N.St × N.Tally S) (m : L.box.State) :
    mean (unif (Fin L.n → D.Λ)) (fun b => evU E ((A.shadow (i, m.pub, vk)).serve (host False) (b, ∅, w, seeing m ∅) >>= fun y =>
      (·.1 ∧ y.2.2.2.1.2.2 ≤ r) <$> Seeds.boxed (machine (N.win y.1 y.2.2.2.1.1)) y.2.2.2.2) Y u fun b _ _ => ind b) =
    evQ E ((((wrap A).tree (i, m.pub, vk)).serve (code m.pub) (fun a s => (· ∧ s.2.2 ≤ r) <$> machine (N.win a s.1)) w).shadow
      (wrap A).start) (seeing m ∅) Y u fun b _ _ _ => ind b := by
  rw [← evQ_alike (shadow_serve _ (f.counts.2 _) (fun _ u => stays_plain (code_pointwise f.oracle) u) _ _), ← Prog.bind_eq, evQ_bind]
  refine .trans ?_ (evQ_alike' (wrap_alike hA (fun _ => id) (i, m.pub, vk)) _ _)
  simp only [Prog.draw_eq, ← Prog.bind_eq, serve_seq, serve_sample, evQ_bind, evQ_map, evQ_sample, evQ_machine, evU, ev_bind, ev_map,
    boxed_machine]
  refine mean_congr _ fun seed _ => (wrap_run (E := E) (m := m) (A.shadow (i, m.pub, vk))
    (fun a w Y u => evU E (bare (N.win a w.1)) Y u fun b _ _ => ind (b ∧ w.2.2 ≤ r)) seed ∅ (fun _ => Classical.arbitrary _)
    (fun _ => Classical.arbitrary _) w ∅ ∅ (fun _ x => x.elim) fun _ x => x.elim).trans ?_
  congr 1; funext y m Y u
  symm; exact evQ_pure (y.1.1, y.2) _
variable [Fintype K] [Nonempty K]
omit [Fintype K] [Nonempty K] in
theorem late_left {r : ℕ} {always : Prop} (B : L.Input → Prog D.Call (Seeds.Call.Reply D) α) :
    (L.Γ.beside L.n False E).law ((D.game always r).run B ()) True = mean (L.Γ.beside L.n False E).start fun u =>
      evU E (opening D >>= fun y => (B y.1).serve (host always) y.2 >>= fun w =>
        (·.1 ∧ w.2.2.2.1.2.2 ≤ r) <$> Seeds.boxed (machine (N.win w.1 w.2.2.2.1.1)) w.2.2.2.2) (fun _ => none) u fun w _ _ => ind w :=
  pr_aside (L.Γ.beside L.n False E) _
omit [Fintype K] [Nonempty K] in
theorem late_right (B : L.box.Public → L.Code Prop) :
    (L.Γ.beside L.n False E).law ((Box.game Box.State.point Prop).run B ()) True = mean (L.Γ.beside L.n False E).start fun u =>
      mean (unif L.box.Coins) fun z => evQ E (B (dealing z).pub) (dealing z) (fun _ => none) u fun w _ _ _ => ind w := by
  refine (pr_aside (L.Γ.beside L.n False E) _).trans (mean_congr _ fun u _ => (ev_draw ..).trans (mean_congr _ fun z _ => ?_))
  exact (ev_bind (g := plainSide L E) (ν := fun _ => unif L.Y) (Seeds.boxed (B (dealing z).pub) (dealing z))
    (fun w => pure w.1) _).trans (congrArg _ (funext fun _ => funext fun _ => funext fun _ => ev_pure ..))
omit [Fintype K] [Nonempty K] in
theorem late_eq {r : ℕ} {A : D.Foe} {a q d h n} (hA : A.Meets Seeds.keyed (Law.Plain Seeds.queried · 1) q d h)
    (f : Fits E (wrap A) a q d h n) :
    (L.Γ.beside L.n False E).law ((D.game False r).run A.shadow ()) True =
      (L.Γ.beside L.n False E).law ((Box.game Box.State.point Prop).run (player r (wrap A)).shadow ()) True := by
  rw [late_left, late_right]
  refine mean_congr _ fun u _ => (ev_opening _ _).trans (mean_congr _ fun z _ => ?_)
  obtain ⟨b, e⟩ : L.Γ.Book L.n × E.σ := u
  simp only [player, Attacker.shadow, shadow_after, ← Prog.bind_eq, evQ_bind, evQ_machine]
  refine congrArg _ (funext fun y => funext fun Y => funext fun u => .trans ?_ (evQ_keys _).symm)
  exact congrArg _ (funext fun vk => funext fun Y => funext fun u => late_inner hA f y.1 vk (y.2, fun _ => [], 0) (dealing z))
theorem seeded : Seeded := by
  intro G I α K S T RG N _ _ _ _ L D E r A a q d h n hg hA ho hp ht find
  have f : Fits E (wrap A) a q d h n := ⟨hg, ⟨hA.1, fun i seed _ => by
      exact (caps_counted (w := 1) (o := Link.keyed) (fin := fun a _ => .ret a) (fun x s => (calls_wrapper (c := Seeds.keyed)
        rfl (fun _ => ⟨rfl, rfl⟩) (fun _ => id) (fun _ a => by cases a) seed x s).mono (one_mul _).ge) (fun _ _ => trivial) (hA.2 i)
        (fun _ s u => plain_served (wrapper_points seed) u s) _).mono (fun _ => id) le_rfl le_rfl (one_mul _).le⟩,
    fun i => ((wrap_alike hA (fun _ => id) i).calls_iff n).1 fun seed _ => Law.calls_map.2 (law_serve
      (calls_wrapper rfl (fun _ => ⟨rfl, rfl⟩) (by rintro (_ | _ | _ | _ | _) <;> exact id) (fun _ a => by cases a) seed) (ho i) _), hp, ht⟩
  refine ⟨f, ?_⟩
  have F : Puncture.Fits (D.game False r) (L.Γ.beside L.n False E) A Seeds.queried Seeds.keyed (Sum.elim a fun _ => false) 1 q d h :=
    ⟨hA, host_points hp False, tabled_beside ht⟩
  have sc := (Puncture.main.2.2.1 _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ q d h F (host True) Hits id (host_points hp True) (by
    rintro s (x | ⟨m, x⟩ | _ | _) nh <;> try rfl
    have : (m = s.1 x.owner ∧ (True ∨ x.owner ∈ s.2.1)) = (m = s.1 x.owner ∧ (False ∨ x.owner ∈ s.2.1)) :=
      propext ⟨fun y => ⟨y.1, .inr (by_contra fun w => nh ⟨y.1, w⟩)⟩, fun y => ⟨y.1, .inl trivial⟩⟩
    show host True _ _ = host False _ _
    simp only [host, this])).2.1.2.2
  have hd := Puncture.main.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ q d h F Hits (1 / Fintype.card D.Λ)
    (by rintro s (_ | _ | _ | _) x <;> first | rfl | exact x.elim) fun p => by
    rw [Textbook.pr, ← mean_ind, Env.mean_law]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun u _ => ?_)
    rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
    refine le_of_eq_of_le (b := evU E (opening D >>= fun y => (p y.1).serve (host False) y.2) (fun _ => none) u
      fun r _ _ => ind (∃ x ∈ r.1, Hits r.2 x)) ((mean_lawWith_map ..).trans (mean_lawWith_serve ..)) ?_
    refine (ev_opening _ _).trans_le ?_
    refine mean_le _ fun z _ => mean_le _ fun y _ => mean_le _ fun vk _ => ?_
    have := unmet (E := E) (p (y.1.1, (dealing z).pub, vk.1)) ∅ (fun _ => Classical.arbitrary _) (y.1.2, fun _ => [], 0) (dealing z) vk.2.1 vk.2.2
    simpa only [show ∀ a b : Fin L.n → D.Λ, merge ∅ a b = b from fun a b => funext fun j => if_neg id] using this
  simp only [mul_one_div] at hd
  rw [pr_id, pr_id, late_eq hA f] at sc
  have n1 : 0 ≤ Puncture.finds (D.game False r) (L.Γ.beside L.n False E) () A Hits Puncture.none' true := ENNReal.toReal_nonneg
  have n2 : 0 ≤ Puncture.finds (D.game False r) (L.Γ.beside L.n False E) () A Hits Puncture.none' false := ENNReal.toReal_nonneg
  rw [← Real.sq_sqrt (show 0 ≤ Seeds.real E r A from ENNReal.toReal_nonneg), Link.real, Box.chance, pr_id]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (sc.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add_right (by linarith) _)) ?_)) 2
  gcongr; linarith
theorem wraps : Wraps := by
  intro G I α K S T RG N _ _ L D A c q d h hA
  have go {o : L.Call → Bool} {c : D.Call → Bool} {i m} (hc : Law.Calls c (A.shadow i) m)
      (hh : ∀ seed x s, (wrapper seed i.2.1 x s).Calls o (c x).toNat) : Law.Calls o ((wrap A).shadow i) m :=
    ((wrap_alike hA (fun _ => id) i).calls_iff m).1 fun seed _ => Law.calls_map.2 (law_serve (hh seed) hc _)
  refine ⟨fun seed pub => wrapper_points seed, fun i m => ⟨fun a => go a ?_, fun a => go a ?_, fun a => go a ?_⟩⟩
  · exact calls_wrapper rfl (fun _ => ⟨rfl, rfl⟩) (by rintro ((_ | _ | _ | _) | _ | _ | _ | _) <;> exact id)
      fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact calls_wrapper rfl (fun _ => ⟨rfl, rfl⟩) (by rintro ((_ | _ | _ | _) | _ | _ | _ | _) <;> exact id) fun _ a => by cases a
  · exact calls_wrapper rfl (fun _ => ⟨rfl, rfl⟩) (by rintro (_ | _ | (_ | _ | _ | _ | _ | _) | _ | _) <;> exact id) fun _ a => by cases a
end Adaptive.Records
