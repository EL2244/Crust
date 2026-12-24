import SeedEngine.Keyed.Proof.OriginClash
import SeedEngine.Keyed.Proof.Veiled
/-! Each read names a label whose digest comes from a request with the program of the reader. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {K : G.Keying} {S : Finset G.Sets} {α : Type}

/-- The view of a run comes from a name with its request. -/
def Comes (X : G.Profile) (T : G.oracle.σ) (y : G.Request) (v : G.View) : Prop :=
  ∃ x, X.parse x = some y ∧ Origin T x 0 v.rid ∧ Origin T x v.len v.now

/-- Each run and each join comes from a name in the table. -/
structure Rooted (X : G.Profile) (T : G.oracle.σ) (s : G.Real) : Prop where
  runs : ∀ i n L, s.runs i n = .joining L ∨ s.runs i n = .live L → Comes X T L.req L.view
  joined : ∀ i n y, s.joined i n = some y → ∃ x r, X.parse x = some r ∧ r.prog = y.1 ∧ Origin T x 0 y.2

theorem Comes.mono {T T' : G.oracle.σ} (w : Within T T') {y : G.Request} {v : G.View} (h : Comes X T y v) : Comes X T' y v :=
  let ⟨x, a, b, c⟩ := h
  ⟨x, a, b.mono w, c.mono w⟩

theorem Rooted.mono {T T' : G.oracle.σ} (w : Within T T') {s : G.Real} (h : Rooted X T s) : Rooted X T' s :=
  ⟨fun i n L e => (h.runs i n L e).mono w, fun i n y e =>
    let ⟨x, r, a, b, c⟩ := h.joined i n y e
    ⟨x, r, a, b, c.mono w⟩⟩

theorem put_cases {β : Type} {s : G.H → ℕ → β} {i j : G.H} {n m : ℕ} {b : β} {p : β → Prop} (h : p (put s i n b j m)) :
    p b ∨ p (s j m) := by
  unfold put at h
  by_cases hj : j = i
  · subst hj
    rw [update_self] at h
    by_cases hm : m = n
    · subst hm; rw [update_self] at h; exact .inl h
    · rw [update_of_ne hm] at h; exact .inr h
  · rw [update_of_ne hj] at h; exact .inr h

theorem Rooted.same {T : G.oracle.σ} {s s' : G.Real} (h : Rooted X T s) (e : s'.runs = s.runs) (e' : s'.joined = s.joined) :
    Rooted X T s' := ⟨e ▸ h.runs, e' ▸ h.joined⟩

theorem Rooted.put {T : G.oracle.σ} {s s' : G.Real} (h : Rooted X T s) {i : G.H} {n : ℕ} {b : G.Run}
    (e : s'.runs = put s.runs i n b) (e' : s'.joined = s.joined)
    (hb : ∀ L, b = .joining L ∨ b = .live L → Comes X T L.req L.view) : Rooted X T s' :=
  ⟨fun j m L a => by
    rw [e] at a
    rcases put_cases (p := fun b : G.Run => b = .joining L ∨ b = .live L) a with a | a
    exacts [hb L a, h.runs j m L a], e' ▸ h.joined⟩

theorem Rooted.live {T : G.oracle.σ} {s s' : G.Real} (h : Rooted X T s) {i : G.H} {n : ℕ} {L : G.Live}
    (e : s'.runs = Setting.put s.runs i n (.live L)) (e' : s'.joined = s.joined) (hL : Comes X T L.req L.view) :
    Rooted X T s' := h.put e e' fun L' a => by
  rcases a with a | a <;> cases a
  exact hL

theorem Rooted.stop {T : G.oracle.σ} {s s' : G.Real} (h : Rooted X T s) {i : G.H} {n : ℕ}
    (e : s'.runs = Setting.put s.runs i n .stopped) (e' : s'.joined = s.joined) : Rooted X T s' :=
  h.put e e' fun L' a => by rcases a with a | a <;> cases a

theorem send_keeps (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) :
    Common.Leaves (fun o => o.2.req = L.req ∧ o.2.view = L.view) (L.send X t j y) := by
  unfold Live.send
  dsimp only
  split
  · split <;> exact Ends.seq _ fun _ => Ends.pure (by exact ⟨rfl, rfl⟩)
  · exact Ends.pure (by exact ⟨rfl, rfl⟩)

theorem hp_leaves {β : Type} {p : Prog G.Hash (Hash.Ans G) β} {P : β → Prop} (a : Common.Leaves P p) (T : G.oracle.σ) :
    Hp G.oracle.answer p T fun x T' => P x ∧ Within T T' :=
  Hp.of_leaves Within.refl Within.trans Within.answer a T

/-- The call is no start and no reply. -/
def Still : G.Call → Prop
  | .start .. | .reply .. => False
  | _ => True

/-- A step other than a start or a reply keeps requests and views. -/
theorem rooted_engine {T : G.oracle.σ} {s : G.Real} (h : Rooted X T s) (c : G.Call) (hc : Still c) :
    Common.Leaves (fun r => Rooted X T r.2) (engine X c s) := by
  cases c with
  | start i x p => exact hc.elim
  | reply i n e y => exact hc.elim
  | hash z => exact fun _ => h
  | fix k => exact h.same rfl rfl
  | store k l v y => exact h.same rfl rfl
  | draw i =>
    rw [engine]
    split
    · exact Ends.map _ fun _ => h.same rfl rfl
    · exact h
  | join i n y entry =>
    rw [engine]
    split
    · next L hL =>
      split
      · refine Ends.bind (send_keeps ..) fun o ho => Ends.pure ?_
        obtain ⟨x, a, b, c⟩ := h.runs i n L (.inl hL)
        refine ⟨(h.live (s' := { s with runs := put s.runs i n (.live o.2) }) rfl rfl
          (by rw [ho.1, ho.2]; exact ⟨x, a, b, c⟩)).runs, fun j m y e => ?_⟩
        rcases put_cases (p := fun b => b = some y) e with e | e
        · obtain rfl := Option.some.inj e
          exact ⟨x, _, a, rfl, b⟩
        · exact h.joined j m y e
      · exact Ends.pure (h.stop rfl rfl)
    · exact h
  | aside i n p y =>
    rw [engine]
    split
    · next L hL =>
      refine Ends.pure (h.put rfl rfl fun L' a => ?_)
      split_ifs at a
      · rcases a with a | a <;> cases a
        exact h.runs i n L (.inr hL)
      · rcases a with a | a <;> cases a
    · exact h
  | verdict i n y =>
    rw [engine]
    split
    · split
      · exact Ends.pure (h.put rfl rfl fun L' a => by rcases a with a | a <;> cases a)
      · exact Ends.pure (h.stop rfl rfl)
    · exact h
  | result i n => exact h
  | peek i n l => exact h

theorem hp_engine {T : G.oracle.σ} {s : G.Real} (h : Rooted X T s) (c : G.Call) (hc : Still c) :
    Hp G.oracle.answer (engine X c s) T fun r T' => Rooted X T' r.2 :=
  (hp_leaves (rooted_engine h c hc) T).mono fun _ _ e => e.1.mono e.2

theorem hp_start {T : G.oracle.σ} {s : G.Real} (h : Rooted X T s) (i : G.H) (x : G.Name) (p : G.Priv) :
    Hp G.oracle.answer (engine X (.start i x p) s) T fun r T' => Rooted X T' r.2 ∧ ∀ a, r.1 = some a → Origin T' x 0 a.1 := by
  rw [engine]
  split
  · exact ⟨h, nofun⟩
  · next y hy =>
    split
    · intro r hr
      have o : Origin r.2 x 0 r.1 := .name (answer_holds hr)
      refine ⟨(h.mono (Within.answer _ T r hr)).put rfl rfl fun L a => ?_, fun a e => ?_⟩
      · rcases a with a | a <;> cases a
        exact ⟨x, hy, o, o⟩
      · obtain rfl := Option.some.inj e
        exact o
    · exact ⟨h, nofun⟩

theorem hp_advance {T : G.oracle.σ} {y : G.Request} {v : G.View} (h : Comes X T y v) (P : G.Program) (j : G.H) (m : G.Msg)
    (e : G.Str) : Hp G.oracle.answer (advance call X P j v m e) T fun o T' =>
      Within T T' ∧ ∀ v', o = some v' → Comes X T' y v' := by
  unfold advance
  dsimp only
  split
  · exact ⟨Within.refl T, nofun⟩
  · split
    · exact ⟨Within.refl T, nofun⟩
    · refine Hp.call_seq fun r hr => ?_
      have w := Within.answer _ T r hr
      refine (hp_leaves (P := fun o => ∀ v', o = some v' → v'.rid = v.rid ∧ v'.len = v.len + 1 ∧ v'.now = r.1.1) ?_ r.2).mono
        fun o T' a => ⟨Within.trans _ _ _ w a.2, fun v' q => ?_⟩
      · have fin (b : Prop) [Decidable b] (d : G.Step) : ∀ v', (if b then none else
            some (⟨v.rid, v.steps ++ [(d, r.1.1)]⟩ : G.View)) = some v' →
            v'.rid = v.rid ∧ v'.len = v.len + 1 ∧ v'.now = r.1.1 := by
          intro v' q
          split_ifs at q
          obtain rfl := Option.some.inj q
          simp [View.len, View.now]
        repeat' first | exact Ends.pure (fin _ _) | refine Ends.seq _ fun _ => ?_ | split
      · obtain ⟨x, p, o₀, o₁⟩ := h
        obtain ⟨q₁, q₂, q₃⟩ := a.1 v' q
        refine ⟨x, p, q₁ ▸ o₀.mono (Within.trans _ _ _ w a.2), ?_⟩
        rw [q₂, q₃]
        exact (Origin.chain (o₁.mono w) (c := r.1.2) (answer_holds hr)).mono a.2

theorem wp_on {T : G.oracle.σ} {s : G.Real} (h : Rooted X T s) (t : G.Table) (c : G.Call) (hc : Still c) :
    Wp G.oracle.answer (fun T (y : G.H × G.Program × G.Use) => Owns X T y.2.1 y.2.2) (hashOnly (engine X c (s.on t))) T
      fun r T' => Rooted X T' r.2 := Wp.left (hp_engine (s := s.on t) (h.same rfl rfl) c hc)

theorem wp_collect {T : G.oracle.σ} (j : G.H) (P : G.Program) (l : List G.Use) (h : ∀ u ∈ l, Owns X T P u) :
    Wp G.oracle.answer (fun T (y : G.H × G.Program × G.Use) => Owns X T y.2.1 y.2.2) (collect j P l) T fun _ T' => T' = T := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    exact ⟨h u List.mem_cons_self, fun a => Wp.map (ih fun u' e => h u' (List.mem_cons_of_mem _ e)) fun _ _ e => e⟩

theorem wp_reading {T : G.oracle.σ} (j : G.H) (P : G.Program) {p : G.Use → Prop} (h : ∀ u, p u → Owns X T P u) :
    Wp G.oracle.answer (fun T (y : G.H × G.Program × G.Use) => Owns X T y.2.1 y.2.2) (reading j P p) T fun _ T' => T' = T :=
  Wp.map (wp_collect j P _ fun u e => h u (mem_filter.1 (mem_toList.1 e)).2.2) fun _ _ e => e

theorem Comes.wants {T : G.oracle.σ} {L : G.Live} (h : Comes X T L.req L.view) (u : G.Use) (w : L.Wants u) :
    Owns X T L.req.prog u := by
  obtain ⟨x, p, o₀, o₁⟩ := h
  cases u with
  | seed n U => exact ⟨x, _, 0, p, rfl, by rw [digestOf, show n = _ from w]; exact o₀⟩
  | join n j v => exact w.elim
  | pad r g a => exact ⟨x, _, _, p, rfl, by rw [digestOf, w.2.2]; exact o₁⟩
  | verdict g v a => exact ⟨x, _, _, p, rfl, by rw [digestOf, w.2]; exact o₁⟩
  | cover r g a => exact ⟨x, _, _, p, rfl, by rw [digestOf, w.2.2]; exact o₁⟩

theorem wp_asks {T : G.oracle.σ} {s : G.Real} (h : Rooted X T s) (c : G.Call) :
    Wp G.oracle.answer (fun T (y : G.H × G.Program × G.Use) => Owns X T y.2.1 y.2.2) (asks X c s) T
      fun r T' => Rooted X T' r.2 := by
  cases c with
  | start i x p =>
    rw [asks]
    refine Wp.bind (Wp.left (hp_start h i x p)) fun o T' a => ?_
    split
    · next rid m y e hy =>
      refine Wp.bind (wp_reading i y.prog ?_) fun t T'' q => q ▸ Wp.pure a.1
      rintro u ⟨v, rfl⟩
      exact ⟨x, y, 0, hy, rfl, a.2 _ e⟩
    · exact Wp.pure a.1
  | join i n y entry =>
    rw [asks]
    split
    · next L hL =>
      have k := h.runs i n L (.inl hL)
      refine Wp.bind (wp_reading i _ ?_) fun t T' q => by subst q; exact wp_on h t _ trivial
      rintro u (w | ⟨j, rfl⟩)
      · exact k.wants u w
      · obtain ⟨x, p, o₀, -⟩ := k
        exact ⟨x, _, 0, p, rfl, o₀⟩
    · exact Wp.pure h
  | reply i n e entry =>
    rw [asks]
    split
    · next L hL =>
      split
      · refine Wp.bind (Wp.left (hp_advance (h.runs i n L (.inr hL)) ..)) fun o T' a => ?_
        cases o with
        | none => exact Wp.pure ((h.mono a.1).stop rfl rfl)
        | some v =>
          have k : Comes X T' L.req v := a.2 v rfl
          refine Wp.bind (wp_reading i _ (Comes.wants (L := { L with view := v }) k)) fun t T'' q => ?_
          subst q
          refine Wp.bind (Wp.left (hp_leaves (send_keeps ..) _)) fun o T'' b => Wp.pure ?_
          refine (h.mono (Within.trans _ _ _ a.1 b.2)).live rfl rfl ?_
          rw [b.1.1, b.1.2]
          exact k.mono b.2
      · exact Wp.pure (h.stop rfl rfl)
    · exact Wp.pure h
  | verdict i n y =>
    rw [asks]
    split
    · next L hL =>
      exact Wp.bind (wp_reading i _ (h.runs i n L (.inr hL)).wants) fun t T' q =>
        by subst q; exact wp_on h t _ trivial
    · exact Wp.pure h
  | peek i n l =>
    rw [asks]
    split
    · next y hy =>
      refine Wp.bind (wp_reading i _ ?_) fun t T' q => by subst q; exact wp_on h t _ trivial
      rintro u ⟨U, rfl⟩
      obtain ⟨x, r, a, b, c⟩ := h.joined i n y hy
      exact ⟨x, r, 0, a, b, c⟩
    · exact Wp.pure h
  | _ => exact Wp.left (hp_engine h _ trivial)

theorem owned_veiled (F : K.Fn) (g : K.Streams) (A : K.Holder α) :
    Owned G.oracle.answer (Owns X) (veiled X S F g A) fun _ => none := by
  refine Wp.owned (P := fun _ _ => True) (Wp.map (Wp.serve (I := fun T s => Rooted X T s.1) (fun c T s h => ?_) A ?_)
    fun _ _ _ => trivial)
  · have run (c : G.Call) : Wp G.oracle.answer (fun T (y : G.Program × G.Use) => Owns X T y.1 y.2)
        ((fun o => (o.1, o.2, s.2)) <$> (asks X c s.1).via (routeV S F g (s.2.getD (Classical.arbitrary _)))) T
        fun r T' => Rooted X T' r.2.1 := by
      refine Wp.map (Wp.via (g := routeV S F g _) (fun _ => rfl) (fun y T o => ?_) (wp_asks h c)) fun _ _ e => e
      obtain ⟨j, P, u⟩ := y
      rw [routeV]
      split
      · exact ⟨o, fun _ => rfl⟩
      · rfl
    cases c with
    | run c =>
      cases c with
      | fix k => exact h
      | _ => exact run _
    | fix k => exact h.same rfl rfl
    | read a x => exact h
  · exact ⟨fun _ _ _ e => by simp [Real.first] at e, fun _ _ _ e => by simp [Real.first] at e⟩

end SeedEngine.Keyed.Proof
