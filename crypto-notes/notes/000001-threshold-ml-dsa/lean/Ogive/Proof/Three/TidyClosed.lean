import Ogive.Proof.Three.TidyDigests
/-! # Closed stages stay tidy, and the whole claim -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front
set_option maxRecDepth 8000
variable {Γ : Setting} {v : Way} {a : Rho × Mat} {x₀ : Option Pair} {β β' : Books Γ} {e e' : Extra Γ} {i : Γ.Party} {d₁ : Hash} {P : Pool Γ}
  {l : Listed (Ask .three Γ)}

theorem expected_twice (c : Option (Closed Γ)) (q q' : Fin 3) (rq : Request Γ) : expected c q (expected c q' rq) = expected c q rq := by cases rq <;> rfl
theorem expected_sizes (c : Option (Closed Γ)) (q : Fin 3) (rq : Request Γ) : (expected c q rq).sizes = rq.sizes := by cases rq <;> rfl
/-- A release reads the books of its own list alone. -/
theorem releases_other {S : Seats Γ} {d n c} (h₁ : β'.closed d = β.closed d) (h₂ : ∀ i, β'.stages (i, d) = β.stages (i, d)) (h₃ : ∀ i, β'.gave (i, d) = β.gave (i, d)) :
    β'.Releases S d n c ↔ β.Releases S d n c := by simp only [Books.Releases, h₁, h₂, h₃]
/-- While a party has not sent Release, its list has no open seal and no release. -/
theorem sealed_waits (t : Tidy v β e) (h : β.at i d₁ = some (l, P)) (gv : β.gave (i, d₁) = none) (g : β'.gave = β.gave) {i' l'} (k : β.lists (i', d₁) = some l') :
    (β.sealed (i', d₁)).isSome ↔ ∃ n c, β'.Releases l'.more.S d₁ n c ∧ (c.st.places[n - 1]?).isSome := by
  obtain ⟨li, S, p, hu⟩ := at_facts t.lists h
  obtain rfl := t.lists.same _ _ _ _ _ li k
  refine iff_of_false (by rw [sealed_none t.lists h gv]; nofun) fun ⟨n, c, r, _⟩ => ?_
  obtain ⟨-, y, hy, -⟩ := r.2.2 P.p (by rw [S, p]; exact hu)
  rw [S, p, g, gv] at hy; cases hy
theorem sealed_frame (b : TidyClosed v β) {i' d l'} (k : β.lists (i', d) = some l') (h₀ : β'.sealed (i', d) = β.sealed (i', d)) (h₁ : β'.closed d = β.closed d)
    (h₂ : ∀ i, β'.stages (i, d) = β.stages (i, d)) (h₃ : ∀ i, β'.gave (i, d) = β.gave (i, d)) :
    (β'.sealed (i', d)).isSome ↔ ∃ n c, β'.Releases l'.more.S d n c ∧ (c.st.places[n - 1]?).isSome := by
  simp only [h₀, releases_other h₁ h₂ h₃]; exact b.sealed i' d l' k
theorem other_list {Y : Type} {f : Γ.Party × Hash → Y} {d y} (m : d ≠ d₁) (i') : update f (i, d₁) y (i', d) = f (i', d) :=
  update_of_ne (fun u => m (congrArg (·.2) u)) ..
theorem closed_frame (t : Tidy v β e) (b : TidyClosed v β) {r places mu live} (pre : Pre β e (.list i r places)) (same : SameList β i d₁ ⟨r.pid, mu, places, r⟩)
    (h₁ : ∀ d, d ≠ d₁ → live d = β.live d) : TidyClosed v { noteList β i d₁ ⟨r.pid, mu, places, r⟩ with live := live } := by
  obtain ⟨P₀, m, sit, S, -⟩ := pre
  have none := live_none t.lists same sit.1 (S ▸ sit.2)
  have nil : β.closed d₁ = [] := by by_contra k; have := b.listed _ k; rw [none] at this; cases this
  have ne {d} (k : β.closed d ≠ []) : d ≠ d₁ := fun u => k (u ▸ nil)
  refine { b with listed := fun d k => ?_, closed := fun i' d l u c k m => ?_, first := fun dir d c k => ?_, sealed := fun i' d l k => ?_ }
  · dsimp only; rw [h₁ d (ne k)]; exact b.listed d k
  · refine b.closed i' d l u c ((update_some k).elim (fun k => (ne (fun o => ?_) (congrArg (·.2) k.1)).elim) (·.2)) m
    rw [show (noteList β i d₁ _).closed = β.closed from rfl, o] at m; cases m
  · dsimp only; rw [h₁ d (ne (List.ne_nil_of_mem k))]; exact b.first dir d c k
  · rcases update_some k with ⟨u, rfl⟩ | ⟨-, o⟩
    · cases u
      refine iff_of_false (by rw [show (noteList β i d₁ _).sealed = β.sealed from rfl, (t.lists.empty _ same.1).2.2.1]; nofun) fun ⟨n, c, h, _⟩ => ?_
      have := h.1
      rw [show (noteList β i d₁ _).closed = β.closed from rfl, nil] at this; cases this
    · exact b.sealed i' d l o
theorem closed_old (b : TidyClosed v β) (g : Grows β e β' e') {i d l t c} (k : β.lists (i, d) = some l) (m : (β.closed d)[t]? = some c) (q) (hq : l.more.S q ≠ Γ.u) :
    ∃ y ∈ (β'.stages (l.more.S q, d))[t]?, y.st.places = c.st.places ∧ y.st.kit = c.st.kit ∧ (Hidden l.more.S q → c.st.o q = y.st.o q) ∧
      ∃ y₀ ∈ (β'.stages (i, d))[t]?, y.rq = expected ((β'.closed d).take t).getLast? q y₀.rq := by
  obtain ⟨y, hy, u₁, u₂, u₃, y₀, hy₀, u⟩ := b.closed i d l t c k m q hq
  obtain ⟨w, hw⟩ := g.closed d
  exact ⟨y, prefix_get (g.stages _) hy, u₁, u₂, u₃, y₀, prefix_get (g.stages _) hy₀, by
    rw [← hw, List.take_append_of_le_length (List.getElem?_eq_some_iff.1 m).1.le]; exact u⟩
theorem tidyClosed (t : Tidy v β e) (nm : v.named) {x r} (pre : Pre β e x) (h : Next v a x₀ β e x r β' e') (fine : e'.Fine) : TidyClosed v β' := by
  have g := grows t pre h fine
  have after := tidyLists t pre h fine
  have b := t.closed nm
  cases h with
  | dead h => exact (h fine).elim
  | idle => exact b
  | list _ _ _ _ _ _ same => exact closed_frame t b pre same fun _ _ => rfl
  | opening _ _ _ _ _ _ _ same => exact closed_frame t b pre same fun _ k => update_of_ne k ..
  | scoreDigest _ _ _ _ _ _ k | releaseDigest _ _ _ _ _ _ k | releaseLast _ _ _ _ _ _ _ k => exact (k nm).elim
  | @scoreName i d₁ rq l P done y _ _ _ h =>
    obtain ⟨_, -, gv, -⟩ := pre
    refine { b with closed := fun _ _ _ _ _ k m => closed_old b g k m, sealed := fun i' d l' k => ?_ }
    by_cases m : d = d₁
    · subst m; exact sealed_waits t h gv (by rfl) k
    · exact sealed_frame b k (by rfl) (by rfl) (by exact other_list m) (by exact fun _ => rfl)
  | @close i d₁ rq l P done y _ _ dg first _ h s cl same hf =>
    obtain ⟨li, S, p, hu⟩ := at_facts t.lists h
    have co := coined_new t.lists li pre s
    obtain ⟨_, -, gv, -⟩ := pre
    have len : (β.closed d₁).length = (β.stages (i, d₁)).length := cl.1
    refine { b with
      listed := fun d k => ?_, before := fun d u c m k => ?_, closed := fun i' d l' u c k m q hq => ?_, first := fun dir d c k => ?_, sealed := fun i' d l' k => ?_ }
    · by_cases m : d = d₁
      · subst m; exact t.lists.coined i d (by rw [co]; rfl)
      · exact b.listed d ((update_of_ne m ..).symm.trans_ne k)
    · dsimp only at m k
      rcases snoc_cases m with o | ⟨rfl, rfl, -⟩
      · by_cases m' : d = d₁
        · subst m'
          rw [update_self, List.length_append, List.length_singleton] at k
          by_cases u' : u + 1 < (β.closed d).length
          · exact b.before d u c o u'
          · exact cl.2.1 c (by rw [show (noteStage β i d y).closed = β.closed from rfl, List.getLast?_eq_getElem?, show (β.closed d).length - 1 = u by omega]; exact o)
        · rw [update_of_ne m'] at k; exact b.before d u c o k
      · simp at k
    · rcases snoc_cases m with o | ⟨rfl, rfl, rfl⟩
      · exact closed_old b g k o q hq
      · obtain rfl := t.lists.same _ _ _ _ _ li k
        obtain ⟨P', -, ⟨hu', q', rfl⟩, -, S', -⟩ := t.lists.lists _ _ _ k
        rw [← S', S] at hu' ⊢
        rw [S] at hq
        obtain ⟨z, hz, u⟩ := Option.map_eq_some_iff.1 (cl.2.2 q hq)
        obtain ⟨z', hz', u'⟩ := Option.map_eq_some_iff.1 (cl.2.2 q' hu')
        dsimp only
        rw [len]
        refine ⟨z, hz, ?_, ?_, fun hid => ?_, z', hz', ?_⟩
        · by_cases o : q = P.p
          · rw [o, p, stage_new] at hz; cases hz; rfl
          · have := same q o hq
            rw [show (noteStage β i d y).stages (P.S q, d) = β.stages (P.S q, d) from
              update_of_ne (fun w => o (seated_inj (at_seated t h) ((congrArg (·.1) w).trans p.symm))) ..] at hz
            rw [hz] at this; exact Option.some.inj this
        · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (after.listed (y := (P.S q, d)) (.inr (.inr fun o => by
            rw [show (noteStage β i d y).stages (P.S q, d) = [] from o] at hz; cases hz)))
          rw [(after.stage _ _ w _ z hw hz).1, u, expected_sizes]
        · unfold Books.shown; rw [if_pos hid, hz]; rfl
        · rw [u, u', update_self, ← len, List.take_left]; exact (expected_twice ..).symm
    · dsimp only at k
      by_cases m : d = d₁
      · subst m
        rw [update_self] at k
        rcases List.mem_append.1 k with o | o
        · exact b.first dir d c o
        · rw [List.mem_singleton.1 o]; exact hf dir
      · rw [update_of_ne m] at k; exact b.first dir d c k
    · by_cases m : d = d₁
      · subst m; exact sealed_waits t h gv (by rfl) k
      · exact sealed_frame b k (by rfl) (by exact update_of_ne m ..) (by exact other_list m) (by exact fun _ => rfl)
  | @releaseName i d₁ n told l P pb z keys _ h no =>
    refine { b with sealed := fun i' d l' k => ?_ }
    by_cases m : d = d₁
    · subst m
      obtain ⟨li, S, p, hu⟩ := at_facts t.lists h
      obtain rfl := t.lists.same _ _ _ _ _ li k
      refine iff_of_false (by rw [show (noteGave β i d _).sealed = β.sealed from rfl, sealed_none t.lists h pre.2.1]; nofun) fun ⟨n', c, r, k⟩ => ?_
      rw [S] at r
      obtain ⟨-, y, hy, rfl, -⟩ := r.2.2 P.p (p ▸ hu)
      rw [p] at hy
      obtain rfl : y = ⟨n, told, pb, z, keys⟩ := Option.some.inj ((Option.mem_def.1 hy).symm.trans (update_self ..))
      rw [no c r] at k; cases k
    · exact sealed_frame b k (by rfl) (by rfl) (by exact fun _ => rfl) (by exact other_list m)
  | @releaseEvent i d₁ n told l P pb z keys c sealed _ h r some =>
    refine { b with sealed := fun i' d l' k => ?_ }
    by_cases m : d = d₁
    · subst m
      obtain ⟨li, S, p, hu⟩ := at_facts t.lists h
      obtain rfl := t.lists.same _ _ _ _ _ li k
      obtain ⟨P', -, ⟨hu', q, rfl⟩, -, S', -⟩ := t.lists.lists _ _ _ k
      rw [← S', S] at hu' ⊢
      exact iff_of_true (unsealed_some hu') ⟨n, c, r, some⟩
    · exact sealed_frame b k (by exact unsealed_at (.inl m)) (by rfl) (by exact fun _ => rfl) (by exact other_list m)
  | _ => exact { b with }
/-- A call that keeps the order of steps keeps the books tidy. -/
theorem Tidy.next (t : Tidy v β e) {x r} (pre : Pre β e x) (h : Next v a x₀ β e x r β' e') (fine : e'.Fine) : Tidy v β' e' :=
  ⟨tidyBlocks t pre h fine, tidyLists t pre h fine, fun nm => tidyDigests t nm pre h fine, fun nm => tidyClosed t nm pre h fine⟩
theorem tidy_start (v : Way) : Tidy v (.start : Books Γ) .start := by
  refine ⟨?_, ?_, fun _ => ?_, fun _ => ?_⟩ <;> constructor <;> simp [Books.start, Extra.start]
theorem tidies : Tidies := fun _ v => ⟨tidy_start v, fun a x₀ x β e =>
  ⟨answer_dead v a x₀ x β, fun lv t => lv_mono (lv_answer v a x₀ x β e) fun _ h fine => t.next ((h fine).2.1.1 lv) (h fine).2.2 fine⟩⟩
end Ogive.Three.Proof
