import Graupel.Keygen.Links.Proof.Sim.Store
/-! # The store keeps the relation, and both sides store the same secrets -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Whole
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {v : Early} {W : World Λ} {i : Party}

theorem World.Core.store (c : W.Core T N C v) (hi : i ∈ honest N C) (last : (W.a i).round = 31) {r sealed b}
    (heard : W.Heard N C i (.openings r)) (zero : ∀ k : Party, N ≤ k.val → r k = 0) (faces : Faces W.a b) {m : Mid Λ}
    (d : Mid.Drew i 32 W.m m) (keys : ∀ j, Peer N i j → j ∉ C →
      m.read (keyAt W.m.t i j (W.a i).hist.1) = some (v (.stored (min i j) (max i j)))) :
    let a := (W.a i).after (.openings r) sealed (W.a i).view
    let s := W.s.note i (W.m.t.bare.told T N C b a.face (.openings r))
    World.Core T N C v ⟨W.o, update W.a i { a with round := 32 }, m, { s with round := update s.round i 32 }, W.log⟩ := by
  intro a s
  set W' : World Λ := ⟨W.o, update W.a i { a with round := 32 }, m, { s with round := update s.round i 32 }, W.log⟩
  have n := c.now i
  have seat : ∀ {β : Type} (f : Seat Λ → β) j, f { a with round := 32 } = f (W.a i) → f (W'.a j) = f (W.a j) := fun f j e => by
    by_cases h : j = i
    · subst h; exact (congrArg f (update_self j _ W.a)).trans e
    · exact congrArg f (update_of_ne h ..)
  have ea : W'.a i = { a with round := 32 } := update_self ..
  have et : m.t = W.m.t := congrArg (·.t) d.rest
  have fixed : ∀ ι j, m.fixed ι j = W.m.fixed ι j := fun ι j => congrArg (·.fixed ι j) d.rest
  have shown : ∀ ι j, m.shown ι j = W.m.shown ι j := fun ι j => congrArg (·.shown ι j) d.rest
  have said : ∀ ι j, m.t.said ι j = W.m.t.said ι j := fun ι j => congrArg (·.said ι j) et
  have l : World.Later W W' := by
    refine ⟨.refl _, fun _ _ _ => id, fun j => ?_, fun j e => update_of_ne (by rintro rfl; omega) .., ⟨rfl, rfl, rfl, congrArg (·.sealed) et⟩,
      fun j _ => ⟨congrArg (·.names j) et, congrArg (·.keys j) et, seat (·.hist.1) j rfl, rfl⟩, fun j ι _ => ⟨rfl, rfl, shown ι j⟩,
      fun j ι _ => ⟨fixed ι j, said ι j, congrArg (·.more ι j) d.rest⟩, fun j _ => ⟨rfl, seat (·.dealt) j (if_neg (by omega))⟩,
      fun j _ => ⟨rfl, seat (·.sealed) j (if_neg (by omega))⟩, fun j _ => seat (·.vow) j rfl,
      fun j _ => ⟨seat (·.vows) j rfl, seat (·.opening) j rfl, fun x z y e => (congrArg (·.com (x, j, z)) et).trans e⟩, d.read,
      fun x y e => (congrArg (·.pads x) et).trans e, fun x y e => (congrArg (·.prints x) et).trans e⟩
    by_cases h : j = i
    · subst h; rw [ea]; exact .inr ⟨by omega, by rw [last]; exact Nat.le_succ _⟩
    · rw [show W'.a j = W.a j from update_of_ne h ..]; omega
  have ended : (W'.a i).round = 32 := by rw [ea]
  refine c.step l (fun j => ?_) (fun _ _ _ => .inl) (fun j e => ?_) (fun x e => .inl (et ▸ e)) (et ▸ c.prints)
    (fun x e => (d.due x e).imp id fun q => World.due_of x q (by omega) fun _ => ended)
    (fun x e => (d.spent x e).imp id fun q => World.spent_of x q (by omega) fun _ => ended) (.inr ⟨_, rfl, ?_⟩)
    fun e => c.fine ((congrArg (·.lost) d.rest).mp e)
  · by_cases h : j = i
    swap
    · exact .inl ⟨update_of_ne h .., rfl, ⟨update_of_ne h .., rfl, rfl⟩, fun ι => ⟨shown ι j, fixed ι j, said ι j⟩,
        congrArg (·.vowed j) d.rest⟩
    subst h
    refine .inr ⟨ea ▸ n.me, by omega, ?_, fun _ => hi, ea ▸ n.held, by omega, by omega, fun p _ => ?_, by omega,
      fun _ => ⟨by omega, by omega⟩, fun ι e => ⟨(n.unsent ι e).1, (shown ι j).trans (n.unsent ι e).2⟩,
      fun ι e => ⟨(fixed ι j).trans (n.unfixed ι e).1, (said ι j).trans (n.unfixed ι e).2⟩, fun p => absurd p (by omega)⟩
    · rw [ended, if_neg (by omega)]; exact update_self ..
    · rw [ended, if_neg (by omega), seat (·.draw) j rfl, n.draw p (by omega), if_neg (by omega)]
  · by_cases h : j = i
    swap
    · exact .inl (by rwa [show W'.a j = W.a j from update_of_ne h ..] at e)
    subst h
    obtain ⟨x, y, -⟩ := heard.openings r rfl
    refine .inr ⟨⟨r, by rw [ea]; rfl, zero, fun k hk => ⟨by rw [ea]; exact (x k hk).1, (x k hk).2.trans (seat (·.opening) k rfl).symm⟩,
      fun z hz u => by rw [ea]; exact (congrFun (congrArg (·.prints) et) _).trans (y z hz u)⟩, ?_, fun k hk => ?_⟩
    · rw [ea]; exact last ▸ (n.now (by omega) (by omega)).2
    · obtain ⟨p, q⟩ := mem_erase.1 hk
      rw [ea, show W'.m.t = W.m.t from et]; exact keys k ⟨(mem_honest.1 q).1, p⟩ (mem_honest.1 q).2
  · rcases e : W.s.stored with _ | y
    · refine ⟨⟨i, ended, by rw [ea]; rfl⟩, fun j hj x hx => ?_⟩
      have bad := (mem_honest.1 hj).2
      rw [show W'.m.t = W.m.t from et, seat (·.hist.1) j rfl, ← (faces j).2.1]
      rcases le_total j x with p | p <;> simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, p, Option.getD_none, hx, bad,
        if_true, if_false] <;> rfl
    · exact l.named c (c.full y e)

theorem stores : Storing := by
  intro Λ T N C loads E F v W i r sealed b u c hi last heard zero faces a s
  have n := c.now i
  have me : a.me = i := n.me
  unfold Seat.store
  rw [lawWith_seq]
  refine .left fun x hx => ?_
  rw [me] at hx
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ := stored_keys _ _ _ _ (fun j p q => c.open' last heard p q hi) x hx
  obtain ⟨y, o, m⟩ := x
  dsimp only at x₁ x₂ x₃ x₄ x₅ x₆ ⊢
  subst x₁ x₅
  have new : ∀ z, m.read (.inr (.coinKey a.me a.hist z)) = none := fun z =>
    (x₃ _).trans (by_contra fun q => by have : (W.a a.me).round = 32 := c.due _ q; rw [me] at this; omega)
  have free : ¬ m.used (.coin a.me) := fun q => by
    rw [me, x₄] at q; have : (W.a i).round = 32 := c.spent _ q; omega
  rw [lawWith_seq, lower_prim, Mid.answer, Mid.draw_new (new _) free, PMF.pure_map, PMF.pure_map, PMF.pure_bind, lawWith_seq]
  have d := fun z y => x₂.trans (Mid.drew_new (y := y) (n := .coin a.me) (new z) ⟨me, rfl⟩ ⟨me, rfl⟩)
  have c' := fun z y => c.store (sealed := sealed) hi last heard zero faces (d z y) fun j p q =>
    (Mid.drew_new (i := i) (κ := 32) (y := y) (n := .coin a.me) (new z) ⟨me, rfl⟩ ⟨me, rfl⟩).read _ _ (x₆ j p q)
  have et : m.t = W.m.t := congrArg (·.t) x₂.rest
  have tied := fun z y => tags_tied (loads := loads) (F := F) (c' z y) a (.stored a.group)
    (me ▸ c.logged (j := i) (ι := 23) (by omega) (by omega) (by omega)) u
  rw [← PMF.bind_pure (lawWith (game T N C loads F) _ u), ← et]
  refine (tied _ _).bind fun p _ p' _ ⟨q₁, q₂, q₃⟩ => .pure ⟨by rw [q₁], by rw [q₁], by rw [q₁], q₂, ?_, et ▸ q₃⟩
  obtain ⟨⟨k, k₁, k₂⟩, k₃⟩ := (c' 0 (v (.coin i))).full _ rfl
  obtain ⟨κ, view⟩ := (c.view (by omega) (by omega)).2.2 last
  have group := k₂.trans ((c' 0 (v (.coin i))).group k₁ (k := i) (by dsimp only; rw [update_self]))
  dsimp only at group k₃
  rw [update_self] at group
  have points : a.points = W.s.points T N C i := by
    have := n.points (by omega) (by omega); rwa [if_neg (by omega), if_neg (by omega)] at this
  rw [view, et, cutKeys, Run.secrets]
  dsimp only
  rw [Secrets.mk.injEq]
  refine ⟨me, rfl, rfl, rfl, group.symm, by rw [points]; rfl, funext fun j => ?_⟩
  have keys : s.keys = keyOf v := c.first.2.2.1
  obtain ⟨lt, good⟩ := mem_honest.1 hi
  rw [me, keys, keyOf]
  by_cases e : j = i
  · rw [e, update_self, if_pos lt, if_neg good, min_self, max_self, if_pos rfl]; rfl
  rw [update_of_ne e, keyFor]
  refine if_ctx_congr (and_iff_left e) (fun _ => if_ctx_congr Iff.rfl (fun q => ?_) fun _ => (if_neg fun q => e ?_).symm) fun _ => rfl
  · have := k₃ i hi j q
    rw [update_self, et] at this; exact this.symm
  · exact (inf_eq_sup.1 q).symm
end Graupel.Keygen.Links
