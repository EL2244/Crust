import Glaze.Game.Quantum.Proof.Pool.TiedSeedsLoop
/-! # Step 4 of a pool -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (pooling)
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
  {i : Party Γ.ρ} {run : ℕ} {id : B32} {d : τ}
variable {c : Clerk Γ} {b : Bureau Γ} {T : Tab (Ora₂.Ans (Γ := Γ))} {u u' : Up Γ} {co co' : CoinSt Γ}
  {own own' : Party Γ.ρ → Label Γ → Dig → Prop} {p p' : Seat Γ} {q : Chair Γ}
/-- An honest secret opens on both sides. -/
theorem Base.opening (B : Base g C K k own (u, co, b) c (u', co', T)) {h cm} (kind : h.1 ≠ 2) (e : c.made h = some cm)
    (fine : ¬ ∀ j : Fin 32, j ≠ 0 → g.salt h j = 0) :
    Base g C K k own (u, co, b.shown h (g.salt h)) { c with opened := update c.opened h (some (g.salt h, 0, cm)) } (u', co', T) ∧
      Later c b.value co { c with opened := update c.opened h (some (g.salt h, 0, cm)) } b.value co := by
  have zero : b.value h = 0 := (B.marks.made h cm e).2.2.1 kind
  have lists : c.toLists = b.toLists := B.lists
  have la := Later.show (co := co) B.marks e
  have ma := B.marks.show e fine
  dsimp only at la ma
  rw [zero] at la ma
  refine ⟨B.still la rfl rfl rfl rfl B.board B.joins B.tr B.tr' B.coins B.lam B.fit ?_ B.keys B.key B.pair ma (B.pages.later la B.marks ma rfl), la⟩
  simp only [Bureau.shown, ← lists, e, zero, Option.map_some]
theorem Base.unmade (B : Base g C K k own (u, co, b) c (u', co', T)) (e : c.chair i id = some q) (lt : q.step < 5) : c.made (2, id, i) = none := by
  by_contra x
  obtain ⟨v, x⟩ := Option.ne_none_iff_exists'.1 x
  obtain ⟨q', y, z⟩ := (B.marks.made _ v x).2.2.2
  cases e.symm.trans y
  exact absurd (z rfl) (by omega)
/-- A party moves on, short of step 5. -/
theorem Base.reseat (B : Base g C K k own (u, co, b) c (u', co', T)) {v v' : Up Γ} (seats : v.seats = (u.sit i id p).seats)
    (seats' : v'.seats = (u'.sit i id p').seats) (board : v'.board = v.board) (joins : v'.joins = v.joins) (tr : v.tr.getD (g.tr k) = g.tr k)
    (tr' : v'.tr.getD (g.tr k) = g.tr k) (z : Sits g C K (c.sit i id q) b.value co i id p p') (free : c.made (2, id, i) = none)
    (ow : ∀ j h cm, own j h cm → own' j h cm) : Base g C K k own' (v, co, b) (c.sit i id q) (v', co', T) := by
  have la : Later c b.value co (c.sit i id q) b.value co := .sit fun x => (x free).elim
  have ma := (B.marks.sit (q := q) fun x => (x free).elim).owners ow
  exact B.next i id la (fun j id' n => ⟨by rw [seats]; exact seats_sit_ne u p n, by rw [seats']; exact seats_sit_ne u' p' n, chair_sit_ne c q n, rfl⟩)
    (.inr ⟨p, p', by rw [seats]; exact seats_sit .., by rw [seats']; exact seats_sit .., z⟩) board joins tr tr' B.coins B.lam B.fit B.lists B.keys B.key B.pair ma
    (B.pages.later la B.marks ma rfl)
theorem seat_cases {v : Up Γ} (seats : v.seats = (u.sit i id p).seats) {j id' p₀} (e : v.seats j id' = some p₀) :
    j = i ∧ id' = id ∧ p₀ = p ∨ ¬ (j = i ∧ id' = id) ∧ u.seats j id' = some p₀ := by
  rw [seats] at e
  by_cases x : j = i ∧ id' = id
  · obtain ⟨rfl, rfl⟩ := x
    exact .inl ⟨rfl, rfl, Option.some.inj (e.symm.trans (seats_sit ..))⟩
  · exact .inr ⟨x, (seats_sit_ne u p x).symm.trans e⟩
theorem pooled4 (N : Γ.ρ.N ≤ 256) (links) : Pooled g C K k D Qa Qs Qr i run id (.pool4 id links) := by
  rintro ⟨wl, u, co, b⟩ c ⟨lo, u', co', T⟩ d q p p' a e e' z one ch f
  have B := a.core
  dsimp only at e e' z B ⊢
  rw [Kit.middle, e, Option.elim_some, clerkPool, Clerk.before]
  dsimp only
  by_cases h : p.step = 3
  swap
  · rw [if_neg fun x => h x.2, if_neg (by rw [f.step]; omega)]
    exact .pure fun _ => ⟨rfl, rfl, .refl _, B, a.owed⟩
  have hq : q.step = 3 := by rw [f.step]; omega
  rw [if_pos ⟨z.honest, h⟩, if_pos hq, pure_bind, lawWith_seq, law_throughPool _ _ z.honest e B.tr, pooling, if_pos h, lawWith_map, law_showL]
  dsimp only
  rw [lawWith_seq, law_passed rfl (by simp) z.honest e' B.tr', pooling, if_pos (z.step.trans h), lawWith_map, (gives_showR _).law]
  simp only [PMF.pure_map, PMF.pure_bind, Option.getD_some, ch, Clerk.after, lawWith_map, PMF.map_comp]
  by_cases fine : ∀ j : Fin 32, j ≠ 0 → g.salt (1, id, i) j = 0
  · refine .bad _ fun r hr => ?_
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact lawWith_leaves ((kit₂ C).checks_keeps (s := b.shown (1, id, i) (g.salt (1, id, i))) (Or.inr fine) _ _) _ y hy
  obtain ⟨B₁, l₁⟩ := B.toBase.opening (h := (1, id, i)) (show (1 : Fin 3) ≠ 2 by decide) (z.first one).2 fine
  obtain ⟨_, x, z₁⟩ := B₁.seat e
  cases e'.symm.trans x
  rw [← f.own] at B₁ l₁ z₁
  have B₂ := B₁.reseat (i := i) (id := id) (v := Up.sit { u with tr := some (g.tr k) } i id { p with step := 4, links })
    (v' := Up.sit { u' with tr := some (g.tr k) } i id { p' with step := 4, links }) (q := { q with step := 4, links }) rfl rfl B.board B.joins rfl rfl
    { z₁ with
      step := rfl, links := rfl, free := fun x => absurd x (by simp), empty := fun x => absurd x (by simp)
      chair := fun _ => ⟨_, chair_sit .., { f with step := rfl, links := rfl, share := fun x => absurd x (by simp) }⟩
      first := fun _ => z₁.first one, fifth := fun x => absurd x (by simp), lines := fun _ => z₁.lines (by omega)
      seeded := fun _ => z₁.seeded (by omega), commits := fun x => absurd x (by simp) } (B₁.unmade ch (by omega))
    (Owner.sit (q := { q with step := 4, links }) fun q₀ x _ => by cases ch.symm.trans x; exact ⟨by simp, rfl⟩)
  have l₂ := l₁.trans (.sit (q := { q with step := 4, links }) fun x => (x (B₁.unmade ch (by omega))).elim)
  refine Until.map ((checks_tied N B₂).mono ?_)
  rintro ⟨b₃, _⟩ ⟨c₃, _⟩ - ⟨⟨rfl, T₃, rfl, B₃, m⟩, done⟩
  refine ⟨rfl, rfl, .logged _ rfl _, ⟨m.owner ▸ B₃, fun j id' p₀ x => ?_, fun j id' p₀ x => ?_⟩,
    a.owed.sit m.block e (seats_sit ..) (fun j id' n => seats_sit_ne _ _ n) rfl rfl (by simp) (by simp)⟩
  · rcases seat_cases (u := u) rfl x with ⟨rfl, rfl, rfl⟩ | ⟨-, x⟩
    · exact fun _ => ((B.tossed' l₂ B₂.marks e fun l => by simp [Clerk.sit]).more m) (by omega)
    · exact (B.tossed' l₂ B₂.marks x fun l => by simp [Clerk.sit]).more m
  · by_cases y : id' = id
    · subst y; exact done j p₀ x
    · rcases seat_cases (u := u) rfl x with ⟨-, y', -⟩ | ⟨-, x⟩
      · exact (y y').elim
      · exact (B.checked' l₂ B₂.marks x fun l => by simp [Clerk.sit, y]).more m
theorem stepped_pool4 (N : Γ.ρ.N ≤ 256) (links) : Stepped g C K k D Qa Qs Qr (.step i run (.inr (.pool4 id links))) :=
  stepped_pool rfl (by simp) (pooled4 N links)
end Glaze.Game.Quantum.Pool
