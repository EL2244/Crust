import Ogive.Proof.Pairs.MatchPlan
/-! # One live place, in the code on names and in the core -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α : Type} (A : Mat) (s : Pair) (c : Cells slots Γ) (pid : Hash) (S : Seats slots Γ) (d₁ : Hash) (κA : Key)

/-- The coin of a list, and the written values after its first n shifts. -/
def coinAt : Fin 2 → Key := coinWith Γ κA (piece (held A s c) pid S d₁)
def upto (T : Written slots Γ) (n : ℕ) : Written slots Γ := wrote A s c T ((List.range n).map (.shf pid S d₁ κA))
theorem late_shf (n) : late A s c (.shf pid S d₁ κA n) = c (.own (.shf pid S d₁ κA n)) := late_eq A s c _
theorem held_shf (n) : held A s c (.shf pid S d₁ κA n) = c (.own (.shf pid S d₁ κA n)) := (held_late A s c (h := .shf pid S d₁ κA n) trivial).trans (late_shf ..)
theorem point_shf (n) : (Hd.shf pid S d₁ κA n).point (late A s c) = onH (.shift (coinAt A s c pid S d₁ κA) d₁ n) := by
  simp only [Hd.point, coinAt, piece]
  rw [late_held A s c rfl, late_held A s c rfl, late_held A s c (h := .under ..) rfl, late_held A s c (h := .under ..) rfl]
theorem wrote_shf (T : Written slots Γ) (n l) : wrote A s c T (.shf pid S d₁ κA n :: l) =
    update (wrote A s c T l) (onH (.shift (coinAt A s c pid S d₁ κA) d₁ n)) (some (c (.own (.shf pid S d₁ κA n)))) := by
  have key (z : Fin 2 → Key) (e : coinWith Γ κA (piece (late A s c) pid S d₁) = z) : wrote A s c T (.shf pid S d₁ κA n :: l) =
      update (wrote A s c T l) (onH (.shift z d₁ n)) (some (late A s c (.shf pid S d₁ κA n))) := by
    subst e; exact (Terms.write_cons (𝒯 := terms slots Γ A s) ..).trans (by congr; exact Subsingleton.elim _ _)
  rw [← late_shf A s c]
  refine key _ ?_
  have := point_shf A s c pid S d₁ κA n
  simp only [Hd.point, onH, Sum.inr.injEq, Sum.inl.injEq, Point.shift.injEq] at this
  exact this.1
theorem upto_succ (T : Written slots Γ) (n) : upto A s c pid S d₁ κA T (n + 1) =
    update (upto A s c pid S d₁ κA T n) (onH (.shift (coinAt A s c pid S d₁ κA) d₁ n)) (some (c (.own (.shf pid S d₁ κA n)))) := by
  have key (l : List ℕ) (h : n ∉ l) : wrote A s c T ((l ++ [n]).map (.shf pid S d₁ κA)) =
      update (wrote A s c T (l.map (.shf pid S d₁ κA))) (onH (.shift (coinAt A s c pid S d₁ κA) d₁ n)) (some (c (.own (.shf pid S d₁ κA n)))) := by
    induction l with
    | nil => exact wrote_shf ..
    | cons m l ih =>
      rw [List.cons_append, List.map_cons, List.map_cons, wrote_shf, wrote_shf, ih fun k => h (List.mem_cons_of_mem _ k)]
      refine update_comm (fun e => h ?_) _ _ _
      simp only [onH, Sum.inr.injEq, Sum.inl.injEq, Point.shift.injEq] at e
      exact e.2.2 ▸ List.mem_cons_self
  rw [upto, List.range_succ]; exact key _ (by simp)
theorem eval_steer {G : Table slots Γ} (e : ∀ y, G (.inl y) = c (.base (.inl y))) (t mu w y) :
    eval c (Γ.ρ.steer (.pairs slots) (fun y => cell (.base (.inl y))) A t mu w y) = eval G (Γ.ρ.steer (.pairs slots) fips A t mu w y) := by
  have k (y) : eval c (cell (.base (.inl y))) = G (.inl y) := (e y).symm
  have k2 (f : Fin 8 → Bytes) : eval (α := Fin 8 → Out) c (each 8 fun j => cell (.base (.inl (f j)))) = fun j => G (.inl (f j)) :=
    (eval_each c _).trans (funext fun j => k _)
  rw [Row.steer, Row.steer, eval_bind, eval_bind, k2]
  simp only [Row.pickOn, eval_bind, eval_each, eval_map, eval_pure, eval_fips, k]
variable {s c pid S d₁ κA} {t t' : Shade slots Γ} {ℓ : Trace slots Γ} {T : Written slots Γ} {κ : Named.Deep slots Γ}
/-- The left table grows, with any values, by points that are no commitments. -/
theorem Low.aside (h : Low s c t ℓ T t' κ) (G : Table slots Γ) {l : List (Ora slots Γ)} (e : ∀ z ∈ l, NoCommit z) : Low s c (grown G t l) ℓ T t' κ :=
  { h with found := fun pid a K i sd n => by rw [grown_table, if_neg fun m => (e (onH (.commit pid a K i sd)) m).elim, h.found pid a K i sd n] }
/-- The core places an attempt, and the front writes its shift. -/
theorem Low.place (h : Low s c t ℓ T t' κ) {x : Attempt} {mu coin n m} {p : Option Pick} {b : Bool} {next : Core.Stage}
    (f : Sound (.mark (.placed x.pid x.j x.w mu (p.map (·.c)) b) :: ℓ)) (seat : .mark (.seat x.pid S) ∈ ℓ) (made : .make (.shf pid S d₁ κA n) ∈ ℓ)
    (new : .own (.shf pid S d₁ κA n) ∉ κ.2) (num : t.number (x.pid, x.j) = some m)
    (pass : ∀ y, p = some y → b = true → next = .passed ((c (.nonce x.pid S x.j)).1 + scale y.c s.1)) :
    Low s c t (.mark (.placed x.pid x.j x.w mu (p.map (·.c)) b) :: ℓ) (update T (onH (.shift coin d₁ n)) (some (c (.own (.shf pid S d₁ κA n)))))
      { t' with table := update t'.table (.inl (.shift coin d₁ n)) (some (c (.own (.shf pid S d₁ κA n)))) }
      ({ κ.1 with attempts := κ.1.attempts.set m ((), (), next), placed := mu :: κ.1.placed },
        .own (.str x.pid S (.accept x.j)) :: .own (.shf pid S d₁ κA n) :: κ.2) := by
  have i : ℓ ⊆ .mark (.placed x.pid x.j x.w mu (p.map (·.c)) b) :: ℓ := List.subset_cons_self _ _
  have g z (k : t'.table z ≠ none) : update t'.table (.inl (.shift coin d₁ n)) (some (c (.own (.shf pid S d₁ κA n)))) z ≠ none := by
    by_cases e : z = .inl (.shift coin d₁ n)
    · subst e; rw [update_self]; nofun
    · rwa [update_of_ne e]
  refine { h with
    found := fun pid a K i sd e => (update_of_ne (by nofun) _ _).trans (h.found pid a K i sd e)
    tabs := ⟨fun z y e => ?_, fun z e => ?_, fun z e => (update_of_ne (by rintro rfl; exact e trivial) _ _).trans (h.tabs.kind z e)⟩
    fails := fun pid j g b e => let ⟨S, m, e⟩ := h.fails pid j g b e; ⟨S, i m, e⟩
    length := (List.length_set ..).trans h.length
    staged := fun pid' j w e => ?_
    placed := fun mu' e => (List.mem_cons.1 e).elim (fun e => by rw [e]; exact ⟨_, _, _, _, _, List.mem_cons_self⟩) fun e =>
      let ⟨a, b, d, e, f, m⟩ := h.placed mu' e; ⟨a, b, d, e, f, i m⟩
    nodup := List.nodup_cons.2 ⟨fun e => ?_, List.nodup_cons.2 ⟨new, h.nodup⟩⟩
    spent := fun y e => ?_ }
  · by_cases k : z = .inl (.shift coin d₁ n)
    · subst k; simp only [update_self, Option.some.injEq] at e; subst e; simp only [shown, update_self, Option.getD_some]
    · have k' : (Sum.inr z : Ora slots Γ) ≠ onH (.shift coin d₁ n) := fun e => k (Sum.inr.inj e)
      simp only [update_of_ne k] at e; rw [shown, update_of_ne k']; exact h.tabs.some z y e
  · have k : z ≠ .inl (.shift coin d₁ n) := by rintro rfl; simp only [update_self] at e; cases e
    simp only [update_of_ne k] at e
    rw [update_of_ne fun e => k (Sum.inr.inj e)]; exact h.tabs.none z e
  · obtain ⟨S', m', a₁, a₂, a₃, a₄, a₅⟩ := h.staged pid' j w ((List.mem_cons.1 e).resolve_left nofun)
    refine ⟨S', m', i a₁, a₂, a₃, ?_⟩
    by_cases k : (pid', j) = (x.pid, x.j)
    · cases k; cases a₃.symm.trans num; cases f.2.seat_unique a₁ seat
      refine ⟨fun e => (e _ _ _ _ List.mem_cons_self).elim, fun w' mu' y e => ?_⟩
      have e := (List.mem_cons.1 e).resolve_right (f.1.2 _ _ _ _)
      simp only [Op.mark.injEq, Event.placed.injEq, true_and] at e
      obtain ⟨y', rfl, rfl⟩ := Option.map_eq_some_iff.1 e.2.2.1.symm
      rw [← pass y' rfl e.2.2.2.symm]
      exact List.getElem?_set_self (h.length ▸ (h.numbers _ _ num).1)
    · have d : m ≠ m' := fun e => k ((h.numbers _ _ num).2 _ (e ▸ a₃))
      simp only [List.getElem?_set_ne d]
      refine ⟨fun e => a₄ fun _ _ _ _ q => e _ _ _ _ (i q), fun _ _ _ e => a₅ _ _ _ ((List.mem_cons.1 e).resolve_left fun q => k ?_)⟩
      simp only [Op.mark.injEq, Event.placed.injEq] at q; rw [q.1, q.2.1]
  · rcases List.mem_cons.1 e with e | e
    · cases e
    · obtain ⟨_, _, _, _, q⟩ := h.spent _ e; exact f.1.2 _ _ _ _ q
  · rcases List.mem_cons.1 e with rfl | e
    · exact ⟨_, _, _, _, List.mem_cons_self⟩
    rcases List.mem_cons.1 e with rfl | e
    · exact i made
    · exact (h.spent y e).mono i g fun _ => id
end Ogive.Pairs.Sym.Fit
