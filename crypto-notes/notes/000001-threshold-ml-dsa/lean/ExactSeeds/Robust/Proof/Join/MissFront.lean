import ExactSeeds.Robust.Proof.Join.MissCalls
import ExactSeeds.Robust.Proof.Join.MissLayers
import ExactSeeds.Robust.Proof.Join.MissHashStart
import ExactSeeds.Robust.Proof.Join.MissPrep
/-! # The invariant at each act of the simulator of batches -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Miss
open Classical Finset Function Common Setup
open RobustTools (Extra)
open SeedEngine.Setting (put simulator)
open LowerBounds.Exact (law)
open SlotBatch.Joined.Proof.Miss (law_serve mem_law_map)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {l₀ l : Low J h} {want : Option J.E.Dg}

/-- One call below the order of acts. A hash for tallies or locks gives any value. -/
def outer (l₀ : Low J h) (want : Option J.E.Dg) : (c : J.E.Both ⊕ J.extra.Hash) → Low J h → PMF (Upper J c × Low J h)
  | .inl c, l => mid l₀ want c l
  | .inr _, l => (unif J.E.Dg).map (·, l)
/-- The state below the simulator in a state of the watched world. -/
def lowOf (w : J.Inner' h × Flags J) : Low J h := ⟨w.1.pages, w.1.desk, w.2⟩

/-- A call of the batches, as the order of acts over `outer`. -/
theorem unfolds (c : J.extra.Call) (w : J.Inner' h × Flags J) : ∀ r ∈ (law (watch c w)).support,
    ∃ x ∈ (lawWith (outer (lowOf w) (wanted w.1.sim.2 c)) (order c w.1.sim) (lowOf w)).support, ∃ t,
      r.2.1 = ⟨x.1.2, x.2.pages, x.2.desk, t⟩ ∧ r.2.2 = x.2.φ.top c w.1 r.2.1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := mem_law_map.1 hr
  rw [law_serve, layers_eq, lawWith_serve, PMF.mem_support_map_iff] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨_, lawWith_sub (g' := outer (lowOf w) (wanted w.1.sim.2 c)) (fun u => (⟨u.1.1, u.2.1, u.2.2⟩ : Low J h)) (fun c u r hr => ?_)
    _ _ x hx, _, rfl, rfl⟩
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rcases c with c | z
  · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
    exact mem_mid.2 ⟨v, hv, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
    have e : v.2 = u.2 := by
      simp only [keeps] at hv
      split at hv
      · rw [mem_lawWith_pure.1 hv]
      · obtain ⟨v', hv', rfl⟩ := mem_lawWith_map.1 hv
        exact (mem_lawWith_sample.1 hv').2
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨v.1.1, by simp [unif], by rw [← e]⟩

theorem below : Below J h := ⟨stays, hashStep, lightStep, nameStep, passStep, userStep, startStep⟩
theorem outer_stays (c) (l : Low J h) : ∀ r ∈ (outer l₀ want c l).support, (l.φ.clash → r.2.φ.clash) ∧ r.2.φ.guessed = l.φ.guessed := by
  intro r hr
  rcases c with c | z
  · exact stays l₀ want c l r hr
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨id, rfl⟩
theorem lasts (c) (l : Low J h) (a : l.φ.clash) : ∀ r ∈ (outer l₀ want c l).support, r.2.φ.clash :=
  fun r hr => (outer_stays c l r hr).1 a
theorem Tri.acts {α : Type} {p : J.E.Acts α} {post : α → Low J h → Prop} (t : Tri (adv l₀ want) l₀ p l post) :
    Tri (outer l₀ want) l₀ (p.via fun c => up (.inr c)) l post := fun r hr => by
  rw [lawWith_via] at hr
  exact t r (by
    rwa [show adv l₀ want = fun x t => lawWith (outer l₀ want) (up (.inr x)) t from
      funext fun _ => funext fun _ => (PMF.bind_pure _).symm])
/-- A soft step, and then more. -/
theorem Tri.then {α β : Type} {p : Prog _ (Upper J) α} {k : α → Prog _ (Upper J) β} {post : β → Low J h → Prop}
    (t : Tri (outer l₀ want) l₀ p l fun _ l' => Soft l₀ l l')
    (t' : ∀ a l', Fine l₀ l' → Soft l₀ l l' → Tri (outer l₀ want) l₀ (k a) l' post) : Tri (outer l₀ want) l₀ (p >>= k) l post :=
  t.bind lasts t'

variable (f : Fine l₀ l)
include f
/-- A program whose calls are soft steps is a soft step. -/
theorem soft_via {Q α : Type} {R : Q → Type} {k : (x : Q) → Prog _ (Upper J) (R x)}
    (hk : ∀ x l, Fine l₀ l → Tri (outer l₀ want) l₀ (k x) l fun _ l' => Soft l₀ l l') (p : Prog Q R α) :
    Tri (outer l₀ want) l₀ (p.via k) l fun _ l' => Soft l₀ l l' := fun r hr => by
  rw [lawWith_via] at hr
  refine lawWith_inv (Inv := fun l' => After l₀ l' (Soft l₀ l l')) (fun x l₁ a y hy => ?_) p (.inr ⟨f, .refl ..⟩) r hr
  rcases a with a | ⟨f₁, s₁⟩
  · exact .inl (lawWith_inv (Inv := fun l => l.φ.clash) lasts _ a y hy)
  · exact (hk x l₁ f₁ y hy).imp_right fun b => ⟨b.1, s₁.trans b.2⟩
theorem soft_down (z) : Tri (outer l₀ want) l₀ (down z) l fun _ l' => Soft l₀ l l' := .call fun r hr => by
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact .inr ⟨f, .refl ..⟩
theorem soft_hash (z) : Tri (outer l₀ want) l₀ (up (.inr (.hash z))) l fun _ l' => Soft l₀ l l' :=
  .call fun r hr => (hashStep l₀ want z l f r hr).imp_right fun x => ⟨x.1, x.2.1⟩
theorem soft_user (u) (k : ∀ i x p, u ≠ .start i x p) : Tri (outer l₀ want) l₀ (up (.inl u)) l fun _ l' => Soft l₀ l l' :=
  .call (userStep l₀ want u l k f)
theorem soft_latches (m a) : Tri (outer l₀ want) l₀ (Extra.latches down True m a) l fun _ l' => Soft l₀ l l' :=
  .map (soft_via f (fun _ _ f => soft_down f _) _)

theorem core_entry (m i n c u x) : Tri (outer l₀ want) l₀ ((core J).entry m i n c u x) l fun o l' =>
    Soft l₀ l l' ∧ o.2.base = x.base := by
  unfold core Extra.simulator
  dsimp only
  split
  · exact (below.close f i u x).acts.bind lasts fun _ _ f₁ k => (Tri.sample f₁).bind lasts fun _ _ _ e => e ▸ .pure f₁ k
  · exact (Tri.sample f).bind lasts fun _ _ f₁ e => .pure f₁ ⟨e ▸ .refl .., rfl⟩
theorem core_shows (m i n u x) : Tri (outer l₀ want) l₀ ((core J).shows m i n u x) l fun o l' =>
    Soft l₀ l l' ∧ o.2.base = x.base := by
  unfold core Extra.simulator
  dsimp only
  refine Tri.bind lasts (mid := fun x' l' => Soft l₀ l l' ∧ x'.base = x.base) ?_ fun _ _ f₁ k =>
    (Tri.sample f₁).bind lasts fun _ _ _ e => e ▸ .pure f₁ k
  cases x.track u.req.prog u.view.rid with
  | none => exact .pure f ⟨.refl .., rfl⟩
  | some T => exact (below.redraw f _ _ T x).acts
theorem soft_commits (m i n c u x) : Tri (outer l₀ want) l₀ (Extra.commits' J.X down (core J) m i n c u x) l fun o l' =>
    Soft l₀ l l' ∧ o.2.2.base = x.base := by
  unfold Extra.commits'
  dsimp only
  split
  · exact (core_entry f _ _ _ _ _ _).bind lasts fun _ _ f₁ k => Tri.then (soft_via f₁ (fun _ _ f => soft_down f _) _) fun _ _ f₂ s₂ =>
      .pure f₂ ⟨k.1.trans s₂, k.2⟩
  · exact .pure f ⟨.refl .., rfl⟩

variable (N : AllNice J) {x : J.extra.Sim} (ok : TopOk x.base l) (z : Unset l₀ x.base)
include ok z
theorem Soft.sound {l' : Low J h} (sf : Soft l₀ l l') (f' : Fine l₀ l') {s' : J.E.Sim} (e : s' = x.base) : Sound l₀ x.base s' l' :=
  e.symm ▸ .same (ok.soft f.ok f'.ok sf z) z rfl
include N
theorem core_go (i n) : Tri (outer l₀ want) l₀ ((core J).go i n x) l fun o l' => Sound l₀ x.base o.2.base l' := by
  unfold core Extra.simulator
  dsimp only
  split
  · exact .map ((soft_via f (fun _ _ f => soft_hash f _) _).mono fun _ _ f' s => s.sound f ok z f' rfl)
  · split
    · exact .pure f (.same ok z rfl)
    · refine Tri.then (soft_user f _ (by simp)) fun _ l₁ f₁ s₁ => .map (Tri.acts ?_)
      exact (below.join f₁ N (ok.soft f.ok f₁.ok s₁ z) z i n _).bind below.keeps fun o l₂ f₂ k =>
        (below.relay f₂ i n x o).mono fun _ _ f₃ y => y.2 ▸ k.soft f₂.ok f₃.ok y.1
  · exact .pure f (.same ok z rfl)
theorem core_reply (i n e) (pg : ∀ L, x.base.runs i n = .live L → l₀.pages L.view.rid ≠ none) :
    Tri (outer l₀ want) l₀ ((core J).reply i n e x) l fun o l' => Replied l₀ x.base o.2.base l' i n := by
  unfold core Extra.simulator
  dsimp only
  split
  · exact .map ((soft_via f (fun _ _ f => soft_hash f _) _).mono fun _ _ f' s => (s.sound f ok z f' rfl).replied i n)
  · rename_i L _ a
    split
    · exact .pure f ((Sound.same ok z rfl).replied i n)
    · refine Tri.then (soft_user f _ (by simp)) fun _ l₁ f₁ s₁ => Tri.acts ?_
      exact (below.take f₁ N (ok.soft f.ok f₁.ok s₁ z) z a (pg L a) e).bind below.keeps fun o l₂ f₂ k =>
        (below.relay f₂ i n x o).mono fun _ _ f₃ y => y.2 ▸ k.soft f₂.ok f₃.ok y.1
  · exact .pure f ((Sound.same ok z rfl).replied i n)
theorem core_finish (i n pre) : Tri (outer l₀ (wanted x (.inr (.ready i n pre)))) l₀ ((core J).finish i n x) l fun o l' =>
    Sound l₀ x.base o.base l' := by
  unfold core Extra.simulator wanted
  dsimp only
  cases a : x.base.runs i n with
  | live L =>
    dsimp only
    split
    · exact .map (below.verdict f N ok z a _).acts
    · exact .pure f (.same ok z rfl)
  | _ => exact .pure f (.same ok z rfl)
omit f ok z
theorem core_start (lo : LowOk l₀) (ok : TopOk x.base l₀) (z : Unset l₀ x.base) (i y p) :
    Tri (outer l₀ want) l₀ ((core J).start i y p x) l₀ fun o l' => Sound l₀ x.base o.2.base l' := by
  have f := Fine.refl lo
  unfold core Extra.simulator
  dsimp only
  refine Tri.asks lasts (startStep l₀ _ i y p l₀ f) fun ⟨a, l₁⟩ f₁ k => ?_
  match a, k with
  | none, k => exact .pure f₁ (k.sound f ok z f₁ rfl)
  | some (rid, n), ⟨k1, k2, k3, k4, k5, k6, k7, k8, B, b1, b2, b3, b4⟩ =>
    simp only [b2]
    refine .map (Tri.acts ?_)
    rw [simulator]
    simp only [b2]
    refine below.draws f₁ fun u => .pure f₁ ⟨ok.start (T₀ := (x.base.tracks rid).getD _) lo f₁.ok k1 k2 k3 k4 k5 k6 k7 k8 b1 b3 b4
      rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, fun j a => ?_⟩ ?_ (N _ _ b2), fun r a => ?_, fun r U a e => ?_⟩
    · by_cases e : j = i
      exacts [.inl e, .inr (by dsimp only at a; rwa [update_of_ne e] at a)]
    · cases x.base.tracks rid
      exacts [.inr ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, .inl rfl]
    · by_cases e : r = rid
      · subst e
        cases e : x.base.tracks r with
        | none => simp [coinAt, e] at a
        | some T => simpa [coinAt, e, SeedEngine.Setting.Sim.note] using a
      · simpa [coinAt, SeedEngine.Setting.Sim.note, update_of_ne e] using a
    · by_cases k : r = rid
      · subst k
        obtain rfl := Option.some.inj ((track_same _ _ _).symm.trans e)
        cases e : x.base.tracks r with
        | none => rfl
        | some T => exact z r T a e
      · exact z r U a ((track_ne _ _ k).symm.trans e)
end ExactSeeds.Robust.Join.Proof.Miss
