import MoulinUnaided.Proof.Box.EndLeaves
import MoulinUnaided.Proof.Box.KeyFact
open Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
variable {G : Setup} {O : Table} {B : Book G} {l : Log} {r : ℕ} {j : Party G} {u : Run G} {L : Seen G}

structure Book.Given (B : Book G) (r : ℕ) (u : Run G) : Prop where
  run : B.s.runs[r]? = some u
  lead : (lead u.parties).isSome
  gen : ∀ of ρ x, u = .keygen of ρ x → (B.told r).d = 0
  hand : ∀ P key ρ x, u = .reshare P key ρ x → P ⊆ G.on key.home ∧ ρ ≠ key.home
  vouch : ∀ (l c : Listing G) L, B.s.Tagged u.parties r (.coms c :: L) (l ·) → (∀ i ∈ u.parties ∩ G.C, l i = c i) →
    ∑ i ∈ u.parties, l i = 0 → (B.view r u).Holds L
theorem valid_self (row : Moulin.Proof.Row) (s : Pair) (t : Told) : Valid row s t t.d := by
  rw [Valid, sub_self]
  refine ⟨rfl, funext fun b => ?_⟩
  show (0 : Fin 3 → Moulin.Fp) = Moulin.coords (elem 0 * _)
  rw [map_zero, zero_mul, map_zero]

theorem View.record_run {V : View G} (k : V.u.Keying) (d a) : (V.record d a).run = V.r ∧ (V.record d a).dq = V.dq a := by
  unfold View.record; split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · next e => exact (e ▸ k :).elim
theorem Yields.passing {Q α : Type} {R : Q → Type} {P : α → Prop} {e : Prop} [Decidable e] {p : Prog Q R (Option α)}
    (h : e → Yields (fun o => ∀ z ∈ o, P z) p) : Yields (fun o => ∀ z ∈ o, P z) (if e then p else Pure.pure none) := by
  split_ifs with t
  · exact h t
  · exact .pure nofun

section
variable {t : Told} {g g' : Weights} {k : Then G}
theorem Then.Fits.length (h : k.Fits t g u L) : L.length = 1 ∨ L.length = 4 := by
  unfold Then.Fits at h; split at h <;> simp_all
theorem Then.Fits.tee {ρ dq yq} (h : (Then.tee ρ g' dq yq).Fits t g u L) :
    ∃ of ρ' x a b c d dw e, u = .keygen of ρ' x ∧ L = [a, b, c, .sums d dw e] ∧ ρ = rhoOf t.ω ∧ g' = g := by
  generalize hk : Then.tee ρ g' dq yq = k at h
  unfold Then.Fits at h; split at h <;> cases hk
  · exact ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, h⟩
  · exact h.elim
theorem Then.Fits.weights {d dq db tie} (h : (Then.weights d dq db tie).Fits t g u L) : L.length = 1 := by
  generalize hk : Then.weights d dq db tie = k at h
  unfold Then.Fits at h; split at h <;> cases hk
  · rfl
  · exact h.elim
theorem Then.Fits.tie {dq} (h : (Then.tie g' dq).Fits t g u L) : ∃ P key ρ x, u = .reshare P key ρ x := by
  generalize hk : Then.tie g' dq = k at h
  unfold Then.Fits at h; split at h <;> cases hk
  · exact ⟨_, _, _, _, rfl⟩
  · exact h.elim
end

variable (M : B.Mine O l) (e : B.s.runs[r]? = some u)
include M e
theorem Book.Mine.put {a} (fine : (B.view r u).Fine O B.s.stored l.fooled j a) : (B.set (B.s.put r j a)).Mine O l :=
  M.wrote e rfl rfl rfl rfl rfl rfl (fun _ => id) fine (fun _ => .inl) (fun _ => .inl) fun _ => .inl
theorem Book.Mine.echo {a x} (fine : (B.view r u).Fine O B.s.stored l.fooled j a)
    (tag : u.Keying → (B.view r u).Vouched O B.s.stored l.fooled j a.seen x) : (B.set (B.s.echo r j a x)).Mine O l :=
  M.wrote e rfl rfl rfl rfl rfl rfl (fun _ => id) fine
    (fun _ h => (List.mem_cons.1 h).elim (fun h => .inr (h ▸ ⟨rfl, tag⟩)) .inl) (fun _ => .inl) fun _ => .inl
theorem Book.Mine.store {key a yq c L'} (k : u.Keying) (len : L'.length = 5)
    (first : (B.view r u).First O l.fooled (.opens a yq :: .coms c :: L')) (holds : (B.view r u).Holds L')
    (kept : (B.view r u).Kept O ((j, key) :: B.s.stored) l.fooled j (.opens a yq :: .coms c :: L') key) :
    (B.set (B.s.store r j (.opens a yq :: .coms c :: L') key)).Mine O l :=
  M.wrote e rfl rfl rfl rfl rfl rfl (List.subset_cons_self ..)
    ⟨fun _ _ => first, False.elim, k, by simp only [List.length_cons, len], kept⟩
    (fun _ h => (List.mem_cons.1 h).elim (fun h => .inr (h ▸ ⟨rfl, fun _ =>
      ⟨fun _ => first, fun _ _ _ _ _ e => by cases e; exact holds, fun _ _ _ => ⟨key, kept⟩⟩⟩)) .inl) (fun _ => .inl)
    fun _ h => (List.mem_cons.1 h).elim (fun h => .inr (by
      obtain ⟨d, _, a, -, rfl, -, v, -⟩ := kept
      exact h ▸ ⟨(View.record_run k d a).1, v⟩)) .inl
theorem Book.Mine.tag {x} (t : (j, r, L, x) ∈ B.s.tags) (k : u.Keying) : (B.view r u).Vouched O B.s.stored l.fooled j L x := by
  obtain ⟨u', e', y⟩ := M.tags _ t
  cases e.symm.trans e'
  exact y k
omit e
theorem Book.Mine.led (g : B.Given r u) {x} (t : B.s.Tagged u.parties r L x) (k : u.Keying) :
    (B.view r u).First O l.fooled L ∧
      ((∀ i, x i = none) → ∀ a yq c L', L = .opens a yq :: .coms c :: L' → (B.view r u).Holds L') := by
  obtain ⟨h, hl⟩ := Option.isSome_iff_exists.1 g.lead
  have y := M.tag g.run (t h (lead_mem hl)) k
  exact ⟨y.first hl, fun n => y.holds (n h)⟩

theorem Book.Mine.after (g : B.Given r u) {y c k a yq}
    (fine : (B.view r u).Fine O B.s.stored l.fooled j ⟨.coms c :: L, .opens y c k⟩)
    (shape : k.Commits (B.told r) ((B.view r u).g O) u y L) (holds : (B.view r u).Holds L)
    (first : u.Keying → (B.view r u).First O l.fooled (.coms c :: L)) :
    Yields (fun o => ∀ z ∈ o, (B.set z.2).Mine O l) (B.s.after r j u (.opens a yq :: .coms c :: L) y yq k) := by
  have first' (k : u.Keying) := (first k).cons (x := .opens a yq) nofun
  have tag (n : j ∈ G.on u.home → L.length ≠ 5) (k : u.Keying) :
      (B.view r u).Vouched O B.s.stored l.fooled j (.opens a yq :: .coms c :: L) none :=
    ⟨fun _ => first' k, fun _ _ _ _ _ e => by cases e; exact holds, fun _ h e => absurd (by simpa using e) (n h)⟩
  cases k with
  | rho => exact .any fun _ => .any fun _ => .pure (on_some (M.put g.run
      ⟨fun k _ => first' k, fun _ => fine.old trivial, fine.staged.1.cons (x := .opens a yq) nofun⟩))
  | serve => exact .pure (on_some (M.put g.run ⟨fun k _ => first' k, False.elim, trivial⟩))
  | weights =>
    obtain ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, rfl, h⟩ := shape
    exact .any fun _ => .pure (on_some (M.echo g.run ⟨fun k _ => first' k, fun _ => fine.old trivial, trivial⟩
      (tag fun _ => by simp [h.weights])))
  | tie =>
    obtain ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, rfl, h⟩ := shape
    obtain ⟨P, key, ρ, x, rfl⟩ := h.tie
    refine .pure ?_
    split_ifs
    · refine on_some (M.echo g.run ⟨fun k _ => first' k, False.elim, trivial⟩ (tag fun h => ?_))
      have y := g.hand _ _ _ _ rfl
      exact absurd ((mem_filter.1 h).2.symm.trans (mem_filter.1 (y.1 (fine.old trivial))).2) y.2
    · nofun
  | tee ρ g' dq yq' =>
    obtain ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨yq₂, _, rfl, h⟩ := shape
    obtain ⟨of, ρ', x, _, _, _, d, dw, a', rfl, rfl, rfl, rfl⟩ := h.tee
    refine .pure ?_
    split_ifs with t
    swap
    · nofun
    have hd := g.gen _ _ _ rfl
    have hq : dq = (B.view r (.keygen of ρ' x)).dq a' := (fine.staged.1 d dw a' rfl).trans (by
      rw [View.dq, show (B.view r (.keygen of ρ' x)).t.d = 0 from hd]; exact congrArg (shifted _ ·.1) KeyVec.zero_s.symm)
    cases (fine.staged.2 : yq' = yq₂)
    subst hq
    refine on_some (M.store g.run trivial rfl (first' trivial) holds ⟨d, dw, a', rfl, ?_, List.mem_cons_self, ?_,
      first trivial d dw a' rfl nofun, t.2.2.1, ?_⟩)
    · rw [holds.2.2]; rfl
    · exact hd ▸ valid_self _ _ (B.told r)
    · have := t.2.2.2
      rw [holds.1] at this
      exact this

def Stage.Begins : Stage G → Prop | .made .. | .resharing .. => True | _ => False
theorem Book.Mine.step (g : B.Given r u) (x : Item G) (shape : (B.s.place r j).Shaped (B.told r) ((B.view r u).g O) u)
    (fool : lead u.parties = some j → (B.s.place r j).stage.Begins → (B.view r u).First O l.fooled [x]) :
    Yields (fun o => ∀ z ∈ o, (B.set z.2).Mine O l) (B.s.step r j u x) := by
  have fine := M.member r u g.run j
  unfold State.step
  generalize B.s.place r j = b at *
  obtain ⟨L, st⟩ := b
  dsimp only
  split
  · cases shape.2
    exact .pure (on_some (M.put g.run ⟨fun _ h => fool h trivial, fun _ => fine.old trivial, fun _ _ _ e => by cases e; rfl⟩))
  · have n : ¬ u.Keying := by have := shape.1; cases u <;> simp_all [Run.Keying]
    exact .pure (on_some (M.echo g.run ⟨fun k => absurd k n, fun _ => fine.old trivial, trivial, trivial⟩ fun k => absurd k n))
  · cases shape.2
    exact .pure (on_some (M.put g.run ⟨fun _ h => fool h trivial, fun _ => fine.old trivial, trivial⟩))
  · next k =>
    refine .pure (on_some (M.echo g.run ⟨fun k h => (fine.first k h).cons nofun, fun _ => fine.old trivial, ?_⟩ fun k =>
      ⟨fun h => (fine.first k h).cons nofun, nofun, fun _ _ e => ?_⟩))
    · have := Then.Made.cons fine.staged (x := .opened ‹_› ‹_›) nofun
      cases k <;> first | exact ⟨this, rfl⟩ | exact ⟨this, trivial⟩
    · have := shape.1.length
      simp only [List.length_cons] at e this; omega
  · refine .pure ?_
    split_ifs
    · exact on_some (M.echo g.run ⟨fun k h => (fine.first k h).cons nofun, fun _ => fine.old trivial,
        fine.staged.1.cons nofun, fine.staged.2⟩ fun k => ⟨fun h => (fine.first k h).cons nofun, nofun, nofun⟩)
    · nofun
  · split_ifs with t
    · obtain ⟨L', rfl, h⟩ := shape
      exact M.after g fine h (g.vouch _ _ _ t.1 t.2.1 t.2.2) fun k => (M.led g t.1 k).1
    · exact .pure nofun
  · refine .pure ?_
    split_ifs with t
    swap
    · nofun
    obtain ⟨k, len, d, dw, a, h1, rfl, h3, -, h5, -, h7⟩ := fine.staged
    refine on_some (M.wrote g.run rfl rfl rfl rfl rfl rfl (fun _ => id) ⟨fun k h => (fine.first k h).cons nofun, False.elim, trivial⟩
      (fun _ => .inl) (fun x h => (List.mem_cons.1 h).elim (fun h => .inr ?_) .inl) fun _ => .inl)
    have all (i) (hi : i ∈ G.on _ \ G.C) := (M.tag g.run (t i hi) k).kept rfl (mem_sdiff.1 hi).1 len
    subst h
    refine ⟨(View.record_run k d a).1, ⟨j, h3⟩, fun i hi => ?_, h5.imp_right fun safe => ?_⟩
    · obtain ⟨_, _, _, _, e, rfl, y, -⟩ := all i hi
      cases h1.symm.trans e
      exact y
    · rw [(View.record_run k d a).2]
      refine safe fun p => (h7 p).imp fun f y => ⟨y.1, y.2.1, fun i hi => (y.2.2 i (mem_sdiff.1 hi).1).trans ?_⟩
      obtain ⟨_, _, _, _, -, -, -, -, -, z, -⟩ := all i hi
      exact congrFun (z (mem_sdiff.1 hi).1) p
  · exact Yields.passing fun _ => .any fun _ => .pure (on_some (M.wrote g.run rfl rfl rfl rfl rfl rfl (fun _ => id)
      ⟨False.elim, False.elim, trivial⟩
      (fun _ h => (List.mem_cons.1 h).elim (fun h => .inr (by subst h; exact ⟨rfl, False.elim⟩)) .inl) (fun _ => .inl)
      fun _ => .inl))
  · have n : ¬ u.Keying := by have := shape.1; cases u <;> simp_all [Run.Keying]
    exact .pure (on_some (M.put g.run ⟨fun k => absurd k n, fine.old, trivial⟩))
  · exact .pure nofun
theorem Book.Mine.follow (g : B.Given r u) (L : Seen G) (shape : (B.s.place r j).Shaped (B.told r) ((B.view r u).g O) u) :
    Yields (fun o => ∀ z ∈ o, (B.set z.2).Mine O l) (B.s.follow r j u L) := by
  have fine := M.member r u g.run j
  unfold State.follow
  generalize B.s.place r j = b at *
  obtain ⟨old, st⟩ := b
  dsimp only
  split
  · obtain ⟨P, key, ρ, x, rfl⟩ : ∃ P key ρ x, u = .reshare P key ρ x := by have := shape.1; cases u <;> simp_all
    refine Yields.passing fun t => .any fun _ => .pure (on_some (M.put g.run ?_))
    have y := M.led g t trivial
    have v := (y.2 (fun _ => rfl) _ _ _ _ rfl).2
    exact ⟨fun _ _ => y.1, False.elim, _, _, _, _, _, rfl, congrArg (shifted _ ·.s.1) (sub_eq_zero.1 v.1), v⟩
  · refine .pure ?_
    split_ifs with t
    swap
    · nofun
    obtain ⟨rfl, t, m⟩ := t
    obtain ⟨_, _, _, dw, a, rfl, rfl, v⟩ := fine.staged
    cases shape.2.1
    have y := M.led g t trivial
    have h := y.2 (fun _ => rfl) _ _ _ _ rfl
    refine on_some (M.store g.run trivial rfl y.1 h ⟨_, dw, a, rfl, rfl, List.mem_cons_self, v,
      y.1 _ dw a rfl fun _ _ _ _ _ => sub_eq_zero.1 v.1, m.1, ?_⟩)
    have := m.2
    simp only [View.Holds, Book.view, Told.Holds] at h
    rw [h] at this
    exact this
  · exact .pure nofun
end MoulinUnaided.Box
