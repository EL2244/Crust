import ExactSeeds.SlotBatch.Proof.Joined.WholeMirrorHost
import ExactSeeds.SlotBatch.Proof.Joined.RelabelTools
import ExactSeeds.SlotBatch.Proof.Joined.KeysShape
/-! The worlds in query form mirror the one in which all parties hold true points. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call asks hashOnly engine)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)
open Guess (leaves_via law_leaves)
open Label (leaves_serve_result)
open Keys (Mirrors truePoints Allowed coupled_support)

namespace Glass
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {H : Bytes → Out} {C : Finset G.H} {kid : S.Kid}
  {key key' : G.H → G.Wires}

theorem asking_other {x : kid.J.Calls} (n : ¬ Names x) (st) : asking H C kid key x st =
    Setup.hostOn (fun c => call (R := Needs.Ans kid) (.inl c)) H C kid.pk key (gathers kid) x st := by
  rcases x with x | x
  · rfl
  · cases x <;> first | rfl | exact absurd trivial n
theorem names_fix {J : Setup Γ G} {x : J.Calls} (n : Names x) : ∃ a b c, x = .inr (.fix a b c) := by
  rcases x with x | x
  · exact n.elim
  · cases x <;> first | exact ⟨_, _, _, rfl⟩ | exact n.elim
theorem asking_frame (x : kid.J.Calls) (st) : Leaves (fun r => Frame x st r.2) (asking H C kid key x st) := by
  by_cases n : Names x
  · obtain ⟨_, _, _, rfl⟩ := names_fix n
    exact leaves_mono (hostOn_frame (key := key) (read := gathers kid) (.inr (.fix (fun _ => Classical.arbitrary _) (Classical.arbitrary _) 0)) st) fun _ h => h
  · rw [asking_other n]; exact hostOn_frame x st
theorem asking_key {x : kid.J.Calls} {st} (h : ∀ i ∈ whose x, key i = key' i ∨ Blank (st.party i)) :
    asking H C kid key x st = asking H C kid key' x st := by
  by_cases n : Names x
  · obtain ⟨_, _, _, rfl⟩ := names_fix n
    rfl
  · rw [asking_other n, asking_other n]; exact hostOn_key h

/-- No streams are named and no salt is drawn. -/
def Unopened (s : kid.J.E.Real) : Prop := s.known = none ∧ ∀ j, s.salt j = none
def earlyNeed : Needs kid → Prop := Sum.elim early fun _ => True
def refusingNeed : (c : Needs kid) → c.Ans → Prop
  | .inl c, r => refusing c r
  | .inr _, _ => True
theorem asking_blank {x : kid.J.Calls} (n : ¬ Names x) {st} (b : ∀ j, Blank (st.party j)) :
    Within earlyNeed refusingNeed (fun r => ∀ j, Blank (r.2.party j)) (asking H C kid key x st) := by
  rw [asking_other n]
  by_cases r : Runs x
  · obtain ⟨_, _, e, -, k⟩ := hostOn_blank (lift := fun c => call (R := Needs.Ans kid) (.inl c)) (H := H) (C := C) (pk := kid.pk)
      (key := key) (key' := key) (read := gathers kid) r fun i _ => b i
    rw [e]; exact fun j => k j (b j)
  · rw [hostOn_other r]
    exact (host_blank b x n).left (fun _ h => h) fun _ _ h => h
theorem asks_shut (c : kid.J.E.Call) (e : early (J := kid.J) (.inl c)) {s} (u : Unopened s) :
    Leaves (fun r => refusing (J := kid.J) (.inl c) r.1 ∧ r.2 = s) (asks kid.J.X c s) := by
  cases c with
  | hash z => exact fun _ => ⟨trivial, rfl⟩
  | draw i =>
    have : engine kid.J.X (.draw i) s = pure (none, s) := if_neg fun h => by simp [u.1] at h
    show Leaves _ (hashOnly (engine kid.J.X (.draw i) s))
    rw [this]; exact ⟨rfl, rfl⟩
  | start i x p =>
    have : engine kid.J.X (.start i x p) s = pure (none, s) := by
      simp only [engine]
      split
      · rfl
      · exact if_neg fun h => by simpa [u.2 i] using h.2.1
    simp only [asks, this, hashOnly, via_pure, pure_bind]
    exact ⟨rfl, rfl⟩
  | _ => exact e.elim
theorem fills_shut (known : Known kid) (c : Needs kid) (w : Tables kid × Raws Y kid) (e : earlyNeed c) (u : Unopened w.1.1) :
    Leaves (fun r => refusingNeed c r.1 ∧ Unopened r.2.1.1) (fills Y C kid known c w) := by
  obtain ⟨⟨s, T, T'⟩, g⟩ := w
  have any {α : Type} (p : Prog Empty (fun _ => Unit) α) : Leaves (fun _ => True) p := leaves_all (fun _ => trivial) p
  rcases c with (c | z) | ⟨i, l⟩
  · exact leaves_map (leaves_serve_result (asks_shut c e u) _ _) fun r h => ⟨h.1, h.2 ▸ u⟩
  · exact leaves_map (any _) fun _ _ => ⟨trivial, u⟩
  · simp only [fills]
    split
    exacts [leaves_map (any _) fun _ _ => ⟨trivial, u⟩, ⟨trivial, u⟩]

/-- Before the streams are named nothing has happened. -/
def Shut (w : Cell Y kid) : Prop := w.1.1.known = none → Unopened w.1.2.1 ∧ ∀ j, Blank (w.1.1.party j)
theorem answer_moves {x : kid.J.Calls} {w : Cell Y kid} (s : Shut w) :
    ∀ r ∈ (Cell.answer Y H C kid key x w).support, Frame x w.1.1 r.2.1.1 ∧ Shut r.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have f := law_leaves (leaves_serve_result (asking_frame (H := H) (C := C) (key := key) x w.1.1) _ _) y hy
  refine ⟨f, fun k => ?_⟩
  have n : ¬ Names x := fun n => f.2.2 n k
  have k₀ : w.1.1.known = none := (f.2.1.resolve_right fun h => n h.1).symm.trans k
  have := law_leaves ((asking_blank (H := H) (C := C) (key := key) n (s k₀).2).serve (I := fun w => Unopened w.1.1)
    (fills_shut _) (s k₀).1) y hy
  exact ⟨this.2, this.1⟩

variable {rid rid' : S.E.Dg} {rho : Rho} {t : Vec 6 Fq}
theorem rawLaw_eq : rawLaw Y (rid, rho, t) = rawLaw Y (rid', rho, t) := by
  funext l; cases l <;> rfl
theorem fills_eq (known) : fills Y C (rid, rho, t) known = fills Y C (rid', rho, t) known := by
  funext c w
  obtain ⟨⟨s, T, T'⟩, g⟩ := w
  rcases c with (c | z) | ⟨i, l⟩
  · simp only [fills, rawLaw_eq (rid := rid) (rid' := rid')]
    congr 2
    funext c ⟨T, g⟩
    rcases c with z | ⟨j, P, u⟩ <;> rfl
  · rfl
  · rfl
theorem answer_eq {key} (x w) : Cell.answer Y H C (rid, rho, t) key x w = Cell.answer Y H C (rid', rho, t) key x w := by
  have a : asking H C (rid, rho, t) key x = asking H C (rid', rho, t) key x := by
    rcases x with x | x
    · rfl
    · cases x <;> rfl
  have n : noted Y (rid, rho, t) w x = noted Y (rid', rho, t) w x := by
    rcases x with x | x
    · rfl
    · cases x <;> rfl
  simp only [Cell.answer, a, n, fills_eq (rid := rid) (rid' := rid')]

theorem pointed_other {x : kid.J.Calls} (n : ¬ Names x) (st y y') : pointed kid st y y' x = y := by
  rcases x with x | x
  · rfl
  · cases x <;> first | rfl | exact absurd trivial n
theorem allowed_party {J : Setup Γ G} {Z D} {x : J.Calls} (a : Allowed Z D x) {i} (h : whose x = some i) : Z ≠ none ∧ D i := by
  rcases x with x | x
  exacts [(nomatch h), ⟨a.1, a.2 i h⟩]
theorem given_key {J : Setup Γ G} {pk} {st : J.State} {m σ} (h : ∀ j, (st.party j).mind.runs ≠ [] → key j = key' j)
    (g : st.GivenOn H C pk key m σ) : st.GivenOn H C pk key' m σ := by
  obtain ⟨i, hi, u, hu, c, b, x, l, e₁, e₂, e₃, ran, rfl⟩ := g
  refine ⟨i, hi, u, hu, c, b, x, l, e₁, e₂, e₃, ran,
    congrArg _ (funext fun k => sum_congr rfl fun _ _ => sum_congr rfl fun j hj => ?_)⟩
  obtain ⟨⟨⟨v, hv, -⟩, -⟩, -⟩ := ran j hj
  rw [h j (List.ne_nil_of_mem hv)]

theorem forged_key {cap strong} {st : kid.J.State} {m σ} (h : ∀ j, (st.party j).mind.runs ≠ [] → key' j = key j)
    (w : Forged H C cap strong kid key st m σ) : Forged H C cap strong kid key' st m σ := by
  refine ⟨w.1, w.2.1, ?_⟩
  have last := w.2.2
  split_ifs at last ⊢
  exacts [fun g => last (given_key h g), last]

variable (Y H C) (cap : ℕ) (strong : Bool) (rho) (s : Pair)
def mirror : Mirrors (cells Y H C cap strong) (cell Y H C cap strong rho s) s where
  Match _ Z D w u := w.getD (Cell.start Y _) = u.1 ∧ (u.1.1.1.known ≠ none → Z = some u.2) ∧
    (∀ i, ¬ D i → (u.1.1.1.party i).mind.runs = []) ∧ Shut u.1
  first _ := ⟨rfl, fun h => absurd rfl h, fun _ _ => rfl, fun _ => ⟨⟨rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
  more _ Z Z' D D' w u m z d := ⟨m.1, fun k => (z.resolve_left fun e => nomatch e.symm.trans (m.2.1 k)).trans (m.2.1 k),
    fun i h => m.2.2.1 i fun e => h (d i e), m.2.2.2⟩
  step rid Z D w u key x m keys al := by
    obtain ⟨c, y₀⟩ := u
    obtain ⟨e, named, idle, shut⟩ := m
    dsimp only at e named idle shut
    set y' := pointed (kidOf S rho s) c.1.1 y₀ (Z.getD 0) x with hy'
    have first : ((w.elim ((cells Y H C cap strong).start _) pure).bind ((cells Y H C cap strong).answer _ key x)) =
        Cell.answer Y H C (kidOf S rho s) key x c := by
      subst e
      refine Eq.trans ?_ (answer_eq x _)
      cases w <;> exact PMF.pure_bind _ _
    have same : Cell.answer Y H C (kidOf S rho s) key x c =
        Cell.answer Y H C (kidOf S rho s) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y') x c := by
      have := asking_key (H := H) (C := C) (kid := kidOf S rho s) (key := key) (key' := truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y')
        (x := x) (st := c.1.1) fun i hi => by
          by_cases k : c.1.1.known = none
          · exact .inr ((shut k).2 i)
          · have n : ¬ Names x := fun n => by obtain ⟨_, _, _, rfl⟩ := names_fix n; exact nomatch hi
            rw [hy', pointed_other (kid := kidOf S rho s) n]
            exact .inl (keys y₀ (named k) i (allowed_party al hi).2)
      simp only [Cell.answer, this]
    rw [first, same]
    have := coupled_support (Coupled.refl _) (answer_moves (H := H) (C := C) (kid := kidOf S rho s)
      (key := truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y') (x := x) shut)
    intro F F' h1 hF
    have e : mean ((cell Y H C cap strong rho s).hand (Z.getD 0) x (c, y₀)) F' = mean (Cell.answer Y H C (kidOf S rho s)
      (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y') x c) fun r => F' (r.1, r.2, y') := mean_map _ _ _
    rw [e]
    refine this F _ h1 ?_
    rintro r _ ⟨⟨f, shut'⟩, rfl⟩
    refine hF _ _ ⟨rfl, rfl, fun k => ?_, fun i d => ?_, shut'⟩
    · show Z = some y'
      by_cases k₀ : c.1.1.known = none
      · obtain ⟨_, _, _, rfl⟩ := names_fix ((f.2.1.resolve_left fun e => k (e.trans k₀)).1)
        obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 al.1
        rw [hy']; simp [pointed, k₀]
      · rw [named k₀, hy']
        by_cases n : Names x
        · obtain ⟨_, _, _, rfl⟩ := names_fix n
          simp [pointed, k₀]
        · rw [pointed_other (kid := kidOf S rho s) n]
    · show (r.2.1.1.party i).mind.runs = []
      rw [f.1 i fun h => d (allowed_party al h).2]
      exact idle i d
  wins rid y D w u key m σ ma keys won := by
    obtain ⟨e, named, idle, shut⟩ := ma
    have st : w.elim (.start _) (·.1.1) = u.1.1.1 := by rw [← e]; cases w <;> rfl
    have won' : Forged H C cap strong (kidOf S rho s) key u.1.1.1 m σ := st ▸ won
    refine forged_key (fun j h => ?_) won'
    have k : u.1.1.1.known ≠ none := fun k => h ((shut k).2 j).2.2
    have e : y = u.2 := Option.some.inj (named k)
    exact (e ▸ keys j (not_not.1 fun d => h (idle j d))).symm
end Glass

theorem cellsMirror : CellsMirror := fun _ _ _ Y H C cap strong rho s => ⟨Glass.mirror Y H C rho cap strong s⟩
end ExactSeeds.SlotBatch.Joined.Proof.Whole
