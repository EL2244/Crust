import Ogive.Proof.Terms.UntilLink
import Ogive.Proof.Terms.Stops
/-! # Terms: a call that meets nothing has linked steps -/
noncomputable section
namespace Ogive.Terms
open Classical Function Common Common.Hop
open scoped ENNReal
variable {𝒯 : Terms} {late : Bool} {s : 𝒯.State} {T : Tab 𝒯.V} {K : Tab 𝒯.W} {U : Tab (Two 𝒯.W 𝒯.V)} {h : 𝒯.H} {z : 𝒯.Z}

theorem lazyT_call_some {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {T : Tab V} {z : Z} {v : V z} (h : T z = some v) :
    lazyT ν (call z) T = .pure (v, T) := lazyT_ask_some _ h
theorem lazyT_call_none {Z : Type} [i : DecidableEq Z] {V : Z → Type} (ν : (z : Z) → PMF (V z)) {T : Tab V} {z : Z} (h : T z = none) :
    lazyT ν (call z) T = (ν z).map fun v => (v, update T z (some v)) := by
  cases Subsingleton.elim i fun a b => propDecidable (a = b)
  exact lazyT_ask_none _ h
/-- The public part of a table. -/
def outer (U : Tab (Two 𝒯.W 𝒯.V)) : Tab 𝒯.W := fun z => U (.inl z)
theorem outer_pub (y : 𝒯.W z) : outer (update U (.inl z) (some y)) = update (outer U) z (some y) := by
  funext x; unfold outer
  by_cases e : x = z
  · subst e; simp
  · rw [update_of_ne e, update_of_ne fun k => e (Sum.inl.inj k)]
theorem outer_cell (v : 𝒯.V h) : outer (update U (.inr h) (some v)) = outer U := by
  funext x; exact update_of_ne Sum.inl_ne_inr ..
/-- The host that keeps values, on its state and the table drawn so far. -/
def keptLaw (late : Bool) (x : 𝒯.Call) (st : (𝒯.State × Tab 𝒯.V) × Tab (Two 𝒯.W 𝒯.V)) : PMF (x.Reply × (𝒯.State × Tab 𝒯.V) × Tab (Two 𝒯.W 𝒯.V)) :=
  (lazyT (laws 𝒯.ν 𝒯.μ) (kept late x st.1) st.2).map fun r => (r.1.1, r.1.2, r.2)
structure Both (late : Bool) (st : (𝒯.State × Tab 𝒯.V) × Tab (Two 𝒯.W 𝒯.V)) (k : 𝒯.Deep) : Prop where
  state : k.s = st.1.1
  vals : k.T = st.1.2
  sane : st.1.1.Sane
  cells : ∀ h ∉ st.1.1.made, st.2 (.inr h) = none
  link : Link late st.1.1 (fill st.1.2) (outer st.2) k.G
theorem cell_pub (U : Tab (Two 𝒯.W 𝒯.V)) (y : 𝒯.W z) (h : 𝒯.H) : update U (.inl z) (some y) (.inr h) = U (.inr h) := update_of_ne Sum.inr_ne_inl ..
theorem Both.drawn (b : Both late ((s, T), U) ⟨s, T, K⟩) (y : 𝒯.W z) (n : ∀ h ∈ s.shut, 𝒯.point h (fill T) ≠ z) (w : front late s z = none)
    (m : z ∈ s.asked ∨ ∃ h ∈ s.made, 𝒯.point h (fill T) = z) : Both late ((s, T), update U (.inl z) (some y)) ⟨s, T, update K z (some y)⟩ :=
  ⟨rfl, rfl, b.sane, fun h k => (cell_pub U y h).trans (b.cells h k), by
    show Link late s (fill T) (outer (update U (.inl z) (some y))) _
    rw [outer_pub]; exact b.link.drawn y n w m⟩

theorem linked_ask (b : Both late ((s, T), U) ⟨s, T, K⟩) (c : s.cost (.ask z) ≠ ⊤) (n : ¬ s.Meets (fill T) (.ask z)) :
    Linked (Both late) (keptLaw late (.ask z) ((s, T), U)) (kernel (.ask z) ⟨s, T, K⟩) := by
  have n : ∀ h ∈ s.shut, 𝒯.point h (fill T) ≠ z := fun h m e => n ⟨h, m, e⟩
  have v : (front late s z <|> outer U z) = K z := b.link.view z n
  have l (y : 𝒯.W z) : Link late (s.next (fill T) (.ask z) y) (fill T) (outer U) K := b.link.same rfl rfl rfl fun _ => List.mem_cons_of_mem _
  have old {y : 𝒯.W z} (e : K z = some y) : Linked (Both late) (.pure (y, (s.next (fill T) (.ask z) y, T), U)) (kernel (.ask z) ⟨s, T, K⟩) := by
    simp only [kernel, lazyT_call_some _ e, PMF.pure_map]
    exact .pure ⟨rfl, rfl, b.sane.next _ _ c, b.cells, l y⟩
  have e : keptLaw late (.ask z) ((s, T), U) = (lazyT (laws 𝒯.ν 𝒯.μ) (((front late s z).elim (call z) pure).via pub) U).map
      fun r => (r.1, (s.next (fill T) (.ask z) r.1, T), r.2) := by
    simp only [keptLaw, kept, reply, lazyT_map, PMF.map_comp]; rfl
  rw [e]
  rcases w : front late s z with _ | y
  · rw [w] at v
    rcases g : outer U z with _ | y
    · have k : K z = none := v.symm.trans g
      have : lazyT (laws 𝒯.ν 𝒯.μ) ((call z : Prog 𝒯.Z 𝒯.W _).via pub) U = (𝒯.ν z).map fun y => (y, update U (.inl z) (some y)) :=
        lazyT_call_none (laws 𝒯.ν 𝒯.μ) (z := .inl z) g
      simp only [Option.elim, this, kernel, lazyT_call_none _ k, PMF.map_comp]
      exact .map _ fun y => ⟨rfl, Both.drawn (s := s.next (fill T) (.ask z) y) ⟨rfl, rfl, b.sane.next _ _ c, b.cells, l y⟩ y n w
        (.inl (List.mem_cons_self ..))⟩
    · have : lazyT (laws 𝒯.ν 𝒯.μ) ((call z : Prog 𝒯.Z 𝒯.W _).via pub) U = .pure (y, U) := lazyT_call_some (laws 𝒯.ν 𝒯.μ) (z := .inl z) g
      simp only [Option.elim, this, PMF.pure_map]
      exact old (v.symm.trans g)
  · rw [w] at v
    exact (PMF.pure_map ..).symm ▸ old v.symm
theorem linked_make (b : Both late ((s, T), U) ⟨s, T, K⟩) (c : s.cost (.make h) ≠ ⊤) (n : ¬ s.Meets (fill T) (.make h)) :
    Linked (Both late) (keptLaw late (.make h) ((s, T), U)) (kernel (.make h) ⟨s, T, K⟩) := by
  by_cases m : h ∈ s.made
  · simp only [keptLaw, kept, kernel, if_pos m, lazyT_pure, PMF.pure_map]
    refine .pure ⟨rfl, rfl, b.sane.next _ _ c, ?_, b.link.same ?_ ?_ ?_ ?_⟩ <;> simp only [State.next, State.note, if_pos m]
    exacts [b.cells, fun _ => id]
  have n₁ : 𝒯.point h (fill T) ∉ s.asked := fun e => n ⟨m, .inl e⟩
  have n₂ : ∀ d ∈ s.made, 𝒯.point h (fill T) ≠ 𝒯.point d (fill T) := fun d hd e => n ⟨m, .inr ⟨d, hd, e⟩⟩
  have key (v : 𝒯.V h) (U' : Tab (Two 𝒯.W 𝒯.V)) (cells : ∀ d, d ≠ h → U' (.inr d) = U (.inr d))
      (off : ∀ z, z ≠ 𝒯.point h (fill T) → outer U' z = outer U z) (new : ¬ (late ∧ 𝒯.own h) → At (outer U') (𝒯.point h (fill T)) v) :
      Both late ((s.next (fill (update T h (some v))) (.make h) (), update T h (some v)), U')
        ⟨s.next (fill (update T h (some v))) (.make h) (), update T h (some v), K⟩ := by
    have p {d} (hd : d ∈ h :: s.made) := point_update_link (T := T) b.sane m v hd
    have p₀ := p (List.mem_cons_self ..)
    refine ⟨rfl, rfl, b.sane.next _ _ c, fun d hd => ?_, (b.link.move b.sane (fun d hd => p (List.mem_cons_of_mem _ hd))
      fun d hd => fill_update_ne v fun e => m (e ▸ hd)).made b.sane m (fun d hd => ?_) (p₀ ▸ off) ?_ ?_ ?_ ?_ ?_⟩
    · simp only [State.next, State.note, if_neg m, List.mem_cons, not_or] at hd
      exact (cells d hd.1).trans (b.cells d hd.2)
    · rw [p₀, p (List.mem_cons_of_mem _ hd)]; exact n₂ d hd
    · rw [p₀, fill_update_link]; exact new
    all_goals simp only [State.next, State.note, if_neg m]
  by_cases o : late ∧ 𝒯.own h
  · have : lazyT (laws 𝒯.ν 𝒯.μ) (cell h) U = (𝒯.μ h).map fun v => (v, update U (.inr h) (some v)) :=
      lazyT_call_none (laws 𝒯.ν 𝒯.μ) (z := .inr h) (b.cells h m)
    simp only [keptLaw, kept, kernel, if_neg m, if_pos o, lazyT_map, this, PMF.map_comp]
    exact .map _ fun v => ⟨rfl, key v _ (fun d e => update_of_ne (fun k => e (Sum.inr.inj k)) ..) (fun z _ => congrFun (outer_cell v) z) fun k => (k o).elim⟩
  · have g : outer U (𝒯.point h (fill T)) = none := by
      by_contra e
      rcases b.link.known _ (Option.isSome_iff_ne_none.2 e) with e | ⟨d, hd, e⟩
      exacts [n₁ e, n₂ d hd e.symm]
    have : lazyT (laws 𝒯.ν 𝒯.μ) (pub (𝒯.point h (fill T))) U = (𝒯.ν _).map fun y => (y, update U (.inl (𝒯.point h (fill T))) (some y)) :=
      lazyT_call_none (laws 𝒯.ν 𝒯.μ) (z := .inl _) g
    simp only [keptLaw, kept, kernel, if_neg m, if_neg o, lazyT_map, this, ← map_law h (fill T), PMF.map_comp]
    refine .map _ fun y => ⟨rfl, key _ (update U (.inl (𝒯.point h (fill T))) (some y)) (fun d _ => cell_pub U y d) (fun z e => ?_) fun _ => ⟨y, ?_, (cast_heq ..).symm⟩⟩
    · exact (congrFun (outer_pub y) z).trans (update_of_ne e ..)
    · exact (congrFun (outer_pub y) _).trans (update_self ..)
theorem linked_bind (b : Both late ((s, T), U) ⟨s, T, K⟩) (c : s.cost (.bind h) ≠ ⊤) (n : ¬ s.Meets (fill T) (.bind h)) :
    Linked (Both late) (keptLaw late (.bind h) ((s, T), U)) (kernel (.bind h) ⟨s, T, K⟩) := by
  by_cases m : h ∈ s.made
  · simp only [keptLaw, kept, kernel, if_pos m, lazyT_pure, PMF.pure_map]
    refine .pure ⟨rfl, rfl, b.sane.next _ _ c, ?_, b.link.same ?_ ?_ ?_ ?_⟩ <;> simp only [State.next, State.note, if_pos m]
    exacts [b.cells, fun _ => id]
  have n₁ : ∀ d ∈ s.shut, 𝒯.point d (fill T) ≠ 𝒯.point h (fill T) := fun d hd e =>
    n ⟨m, d, List.mem_filter.2 ⟨b.sane.shut d hd, by simp [hd]⟩, e.symm⟩
  have w : s.written (𝒯.point h (fill T)) = none := by
    by_contra e
    obtain ⟨d, h₁, -, h₂, h₃⟩ := b.link.wrote _ (Option.isSome_iff_ne_none.2 e)
    exact n ⟨m, d, List.mem_filter.2 ⟨h₁, by simp [h₂]⟩, h₃.symm⟩
  have v : outer U (𝒯.point h (fill T)) = K (𝒯.point h (fill T)) := by
    have := b.link.view _ n₁
    rwa [front_none w] at this
  have l (v : 𝒯.V h) : Link late (s.next (fill (update T h (some v))) (.bind h) ()) (fill (update T h (some v))) (outer U) K := by
    have p {d} (hd : d ∈ h :: s.made) := point_update_link (T := T) b.sane m v hd
    refine (b.link.move b.sane (fun d hd => p (List.mem_cons_of_mem _ hd)) fun d hd => fill_update_ne v fun e => m (e ▸ hd)).bound (h := h)
      (fun d hd => ?_) ?_ ?_ ?_ ?_
    · rw [p (List.mem_cons_self ..), p (List.mem_cons_of_mem _ (b.sane.shut d hd))]; exact (n₁ d hd).symm
    all_goals simp only [State.next, State.note, if_neg m]
  have cells (v : 𝒯.V h) : ∀ d ∉ (s.next (fill (update T h (some v))) (.bind h) ()).made, U (.inr d) = none := fun d hd => by
    simp only [State.next, State.note, if_neg m, List.mem_cons, not_or] at hd
    exact b.cells d hd.2
  rcases g : outer U (𝒯.point h (fill T)) with _ | y
  · have : lazyT (laws 𝒯.ν 𝒯.μ) (pub (𝒯.point h (fill T))) U = (𝒯.ν _).map fun y => (y, update U (.inl (𝒯.point h (fill T))) (some y)) :=
      lazyT_call_none (laws 𝒯.ν 𝒯.μ) (z := .inl _) g
    simp only [keptLaw, kept, kernel, if_neg m, lazyT_map, this, lazyT_call_none _ (v.symm.trans g), PMF.map_comp]
    refine .map _ fun y => ⟨rfl, ?_⟩
    have p {d} (hd : d ∈ h :: s.made) := point_update_link (T := T) b.sane m (cast (𝒯.same h (fill T)) y) hd
    refine Both.drawn (s := s.next (fill (update T h (some (cast (𝒯.same h (fill T)) y)))) (.bind h) ()) (T := update T h (some (cast (𝒯.same h (fill T)) y)))
      ⟨rfl, rfl, b.sane.next _ _ c, cells _, l _⟩ y (fun d hd => ?_) (front_none ?_) (.inr ⟨h, ?_, p (List.mem_cons_self ..)⟩)
    · simp only [State.next, State.note, if_neg m] at hd
      rw [p (List.mem_cons_of_mem _ (b.sane.shut d hd))]; exact n₁ d hd
    · simpa only [State.next, State.note, if_neg m] using w
    · simp only [State.next, State.note, if_neg m]; exact List.mem_cons_self ..
  · have : lazyT (laws 𝒯.ν 𝒯.μ) (pub (𝒯.point h (fill T))) U = .pure (y, U) := lazyT_call_some (laws 𝒯.ν 𝒯.μ) (z := .inl _) g
    simp only [keptLaw, kept, kernel, if_neg m, lazyT_map, this, lazyT_call_some _ (v.symm.trans g), PMF.pure_map]
    exact .pure ⟨rfl, rfl, b.sane.next _ _ c, cells _, l _⟩
/-- **One call.** -/
theorem linked {x : 𝒯.Call} (b : Both late ((s, T), U) ⟨s, T, K⟩) (c : s.cost x ≠ ⊤) (n : ¬ s.Meets (fill T) x) :
    Linked (Both late) (keptLaw late x ((s, T), U)) (kernel x ⟨s, T, K⟩) := by
  have pure (y : x.Reply) (K' : Tab 𝒯.W) (e : (reply (fill T) (if late then s.written else fun _ => none) x).via pub = pure y)
      (k : kept late x (s, T) = (fun y => (y, s.next (fill T) x y, T)) <$> (reply (fill T) (if late then s.written else fun _ => none) x).via pub)
      (m : (s.next (fill T) x y).made = s.made) (l : Link late (s.next (fill T) x y) (fill T) (outer U) K') :
      Linked (Both late) (keptLaw late x ((s, T), U)) (.pure (y, ⟨s.next (fill T) x y, T, K'⟩)) := by
    simp only [keptLaw, k, e, lazyT_map, lazyT_pure, PMF.pure_map]
    exact .pure ⟨rfl, rfl, b.sane.next _ _ c, m ▸ b.cells, l⟩
  cases x with
  | ask z => exact linked_ask b c n
  | make h => exact linked_make b c n
  | bind h => exact linked_bind b c n
  | unlock P => exact pure () _ rfl rfl rfl (b.link.unlocked b.sane P rfl rfl rfl rfl)
  | get h => exact pure _ _ rfl rfl rfl (b.link.same rfl rfl rfl fun _ => id)
  | look h => exact pure _ _ rfl rfl rfl (b.link.same rfl rfl rfl fun _ => id)
  | note h => exact pure _ _ rfl rfl rfl (b.link.same rfl rfl rfl fun _ => id)
  | test t => exact pure false _ (congrArg Prog.ret (decide_eq_false n)) rfl rfl (b.link.same rfl rfl rfl fun _ => id)
end Ogive.Terms
