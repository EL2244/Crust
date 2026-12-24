import Common.Threshold.Proof.Rounds.Obey
import Common.Tools.Calls
/-! # Runs beside cheaters that first lead sessions under another name -/
noncomputable section
namespace Common.Threshold.Rounds.Twin
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {g : (x : O) → RO x} {K : Coordinator S} {s o : ℕ} {M : Model S}

variable (K s) in
/-- A step in a run of the coordinator with the name `s`. -/
def onLink : Move S → Bool | .step _ run _ => decide (K.link run = s) | _ => false
/-- The guard lets a program pass that takes no step in the coordinator's runs. -/
theorem guard_passes {pub past} {p : Prog (Move S) Move.Reply α} (h : p.Calls (onLink K s) 0) (u : Mail S) :
    p.serve (K.guard s pub past) u = (·, u) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih =>
    have e : K.guard s pub past x u = (·, u) <$> call x := by
      cases x with
      | step i run y =>
        have : K.link run ≠ s := fun e => by simpa [onLink, e] using h.1
        simp only [Coordinator.guard, this, false_and, if_false, ne_eq, not_false_eq_true, true_or, if_true]
      | _ => rfl
    show (K.guard s pub past x u >>= fun r => (k r.1).serve _ r.2) = _
    rw [e]
    exact congrArg (Prog.ask x) (funext fun r => ih r ((h.2 r).mono (Nat.sub_le _ _)))
theorem guard_calls (pub past) (x : Move S) (u : Mail S) : (K.guard o pub past x u).Calls (onLink K s) (1 * (onLink K s x).toNat) := by
  rw [one_mul]
  cases x with
  | step i run y =>
    simp only [Coordinator.guard]
    split_ifs
    exacts [(Prog.Calls.call _).map, (Prog.Calls.call _).map, trivial]
  | _ => exact (Prog.Calls.call _).map
theorem obey_calls (i : τ.Id) (p : Prog (O ⊕ S.Ask) (Two RO S.Ans) α) : (obey i p).Calls (onLink K s) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih =>
    cases x with
    | inl x => exact ⟨le_rfl, ih⟩
    | inr x => rw [obey]; exact ⟨le_rfl, fun | some y => ih y | none => trivial⟩
theorem answer_calls {next ask} (h : ∀ c x, ask c = some x → K.link x.1 ≠ s) (b) :
    ((obedient (S := S) o next).answer ask b).Calls (onLink K s) 0 := by
  refine Prog.Calls.map (p := b.2.2.foldlM (obeyAt b.1 ask) (fun _ => none, b.2.1)) ?_
  generalize ((fun _ => none, b.2.1) : (τ.Card → Option S.Out) × (τ.Id → Option S.State)) = y
  induction b.2.2 generalizing y with
  | nil => trivial
  | cons d l ih =>
    rw [List.foldlM_cons]
    refine Prog.Calls.bind (a := 0) (b := 0) ?_ ih
    unfold obeyAt
    split_ifs with hc
    · dsimp only
      split
      · exact (Prog.Calls.call_zero (by simpa [onLink] using h d _ (Option.some_get hc.1).symm) 0).map
      · exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind (a := 0) (b := 0) (obey_calls _ _) fun _ => trivial
    · trivial
theorem lives_calls (ne : o ≠ s) {next pub} (n m b u l) : (K.lives (obedient o next) pub n m b u l).Calls (onLink K s) 0 := by
  induction n generalizing m b u l with
  | zero => trivial
  | succ n ih =>
    rw [Coordinator.lives]
    refine Prog.Calls.bind (a := 0) (b := 0) trivial fun y => Prog.Calls.bind (a := 0) (b := 0) ?_ fun y => ih ..
    refine Prog.Calls.serve (o := fun _ => false) (k := 0) (m := 0) (fun x z => ?_) (Prog.Calls.none _ 0) _
    cases x with
    | oracle x => exact (Prog.Calls.call _).map
    | net x => exact Prog.Calls.ite (Prog.Calls.call _).map trivial
    | round ask =>
      refine Prog.Calls.bind (a := 1 * 0) (b := 0) (Prog.Calls.serve (guard_calls _ _) (answer_calls (fun c x e => ?_) _) _)
        fun _ => trivial
      have := (Option.filter_eq_some_iff.1 e).2
      rw [decide_eq_true_eq] at this
      exact this.2.1 ▸ ne
/-- What holds at the end of a life, with the last state of the cheaters. -/
theorem lives_end (B : Cheaters S) (Inv : ℕ → K.Mem → B.σ → Mail S → List (Record S) → Config S → Prop)
    (session : ∀ k m b u l c, Inv (k + 1) m b u l c → ∀ y ∈ (guarded g K B.name M (l.flatMap (·.frames)) (B.pick l b) u c).support,
      Runs g K M y.1.1.1 l B (K.lead c.log.pub B.name y.1.1.1 m) y.1.1.2 (y.1.2, [], y.2) fun x b z =>
        Inv k x.2 b z.1 (closing y.1.1.1 l x.1 z) z.2.2) (k m b u l) (c : Config S) (h : Inv k m b u l c) :
    ∀ y ∈ (fixed g ((K.lives B c.log.pub k m b u l).serve M.answer c)).support,
      y.2.log.pub = c.log.pub ∧ ∃ m u, Inv 0 m y.1.2 u y.1.1 y.2 := by
  induction k generalizing m b u l c with
  | zero =>
    intro y hy
    have : y = ((l, b), c) := by simpa [Coordinator.lives, Prog.serve] using hy
    subst this; exact ⟨rfl, m, u, h⟩
  | succ k ih =>
    intro y hy
    simp only [Coordinator.lives] at hy
    rw [Pg.serve_bind, mem_support_fixed_bind] at hy
    obtain ⟨a, ha, hy⟩ := hy
    have e : a.2.log.pub = c.log.pub := (plays_of_guarded (g := g) (K := K) (s := B.name) (M := M) _ _ c a ha).pub
    have r := session k m b u l c h a ha
    obtain ⟨⟨⟨t, b'⟩, u'⟩, c'⟩ := a
    dsimp only at e hy r
    rw [Pg.serve_bind, mem_support_fixed_bind] at hy
    obtain ⟨a, ha, hy⟩ := hy
    have := r.support a (by dsimp only; rw [e]; exact ha)
    obtain ⟨⟨⟨v, m'⟩, b'', u'', rs⟩, c''⟩ := a
    have e' : c''.log.pub = c.log.pub := this.2.trans e
    exact (ih m' b'' u'' _ c'' this.1 y (by rw [e']; exact hy)).imp_left (·.trans e')
variable {n : ℕ} {first next : τ.Pub → List (Record S) → Task τ}
/-- In a session the twin answers as obedient cheaters do. -/
theorem runs_twin {t l} {p : Prog (Act S) Act.Reply α} {b q z Q} (h : Runs g K M t l (obedient s next) p b z Q) :
    Runs g K M t l (K.twin s o n first next) p (b, q) z fun a b z => b.2 = q ∧ Q a b.1 z := by
  induction p generalizing z b with
  | ret a => exact ⟨rfl, h⟩
  | draw p k ih => exact fun a ha => ih a (h a ha)
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ h
    | net x =>
      simp only [Runs] at h ⊢
      split_ifs at h ⊢
      exacts [fun r hr => ih _ (h r hr), ih _ h]
    | round ask =>
      intro y hy
      obtain ⟨a, ha, rfl⟩ := (guarded_map (fun y : _ × _ => (y.1, y.2, q))
        ((obedient s next).answer (sent K s t l ask z.2.1) b) _ _).1 hy
      exact ih _ (h a ha)
/-- **The rule for certain wins beside the twin.** `Inv₀` holds in the life under the other name, and `Inv` in the life of
the coordinator, where `q` lists the records of the first life. -/
theorem adv_eq_one (ne : o ≠ s) (C : Finset τ.Id) (N : ℕ) (win : ℕ → Goal S (List (Record S)))
    (Inv₀ : ℕ → K.Mem → (obedient (S := S) o first).σ → Mail S → List (Record S) → Config S → Prop)
    (Inv : List (Record S) → ℕ → K.Mem → (obedient (S := S) s next).σ → Mail S → List (Record S) → Config S → Prop)
    (init : ∀ r ∈ (fixed g S.setup).support, Inv₀ n K.fresh (r.1, fun i => if i ∈ C then some (r.2.1 i) else none, [])
      (fun _ => none) [] (start C r))
    (before : ∀ k m b u l c, Inv₀ (k + 1) m b u l c → Runs g K M (first b.1 l) l (obedient o first)
      (K.lead c.log.pub o (first b.1 l) m) (b.1, b.2.1, (first b.1 l).parties.toList) (u, [], c) fun x b' z =>
        Inv₀ k x.2 b' z.1 (closing (first b.1 l) l x.1 z) z.2.2)
    (change : ∀ m b u q c, Inv₀ 0 m b u q c → Inv q (N + 1) K.fresh b (fun _ => none) [] c)
    (session : ∀ q k m b u l c, Inv q (k + 1) m b u l c → Runs g K M (next b.1 (l ++ q)) l (obedient s next)
      (K.lead c.log.pub s (next b.1 (l ++ q)) m) (b.1, b.2.1, (next b.1 (l ++ q)).parties.toList) (u, [], c) fun x b' z =>
        Inv q k x.2 b' z.1 (closing (next b.1 (l ++ q)) l x.1 z) z.2.2)
    (last : ∀ q m b u l c, Inv q 0 m b u l c → Sure g (win s l c)) :
    K.adv (K.twin s o n first next) M (.fixed g) C (N + 1) win = 1 := by
  refine Rounds.adv_eq_one (K.twin s o n first next) C (N + 1) win (fun k m b u l c => if l = [] then
    k = N + 1 ∧ m = K.fresh ∧ u = (fun _ => none) ∧ b.1.1 = c.log.pub ∧ Inv₀ n K.fresh b.1 (fun _ => none) [] c
    else Inv b.2 k m b.1 u l c) (fun r hr => by rw [if_pos rfl]; exact ⟨rfl, rfl, rfl, rfl, init r hr⟩) ?_ ?_
  · intro k m b u l c h y hy
    have close : ∀ {q t b'} {c' : Config S}, Runs g K M t l (obedient s next) (K.lead c.log.pub s t m) b' (u, [], c') (fun x b' z =>
        Inv q k x.2 b' z.1 (closing t l x.1 z) z.2.2) → Runs g K M t l (K.twin s o n first next) (K.lead c.log.pub s t m) (b', q)
        (u, [], c') fun x b z => if closing t l x.1 z = [] then k = N + 1 ∧ x.2 = K.fresh ∧ z.1 = (fun _ => none) ∧
          b.1.1 = z.2.2.log.pub ∧ Inv₀ n K.fresh b.1 (fun _ => none) [] z.2.2 else Inv b.2 k x.2 b.1 z.1 (closing t l x.1 z) z.2.2 :=
      fun r => (runs_twin r).mono fun x b z ⟨e, i⟩ => by rw [if_neg (List.cons_ne_nil _ _), e]; exact i
    replace hy : y ∈ (guarded g K s M (l.flatMap (·.frames)) ((if l = [] then
        K.lives (obedient o first) b.1.1 n K.fresh b.1 (fun _ => none) [] else pure (b.2, b.1)) >>= fun a =>
        pure (next a.2.1 (l ++ a.1), (a.2.1, a.2.2.1, (next a.2.1 (l ++ a.1)).parties.toList), a.1)) u c).support := by
      convert hy using 3
      simp only [Coordinator.twin]
      split_ifs <;> rfl
    obtain ⟨a, ha, hy⟩ := (guarded_bind _ _ _ _).1 hy
    split_ifs at h ha with e
    · obtain ⟨ek, rfl, rfl, pub, h⟩ := h
      subst e
      unfold guarded at ha
      rw [guard_passes (lives_calls ne ..), Pg.serve_map, fixed_map, PMF.mem_support_map_iff] at ha
      obtain ⟨a, ha, rfl⟩ := ha
      rw [pub] at ha
      obtain ⟨pe, m', u', i⟩ := lives_end (obedient o first) Inv₀ (fun k m b u l c h y hy => by
        obtain rfl := (guarded_pure _ _ _).1 hy; exact before k m b u l c h) n _ _ _ _ c h a ha
      obtain rfl := (guarded_pure _ _ _).1 hy
      refine close ?_
      have := session a.1.1 k K.fresh a.1.2 _ [] a.2 (ek ▸ change _ _ _ _ _ i)
      rwa [pe] at this
    · obtain rfl := (guarded_pure _ _ _).1 ha
      obtain rfl := (guarded_pure _ _ _).1 hy
      exact close (session _ _ _ _ _ _ _ h)
  · intro m b u l c h
    split_ifs at h
    · exact absurd h.1 (by simp)
    · exact last _ _ _ _ _ _ h
end Common.Threshold.Rounds.Twin
