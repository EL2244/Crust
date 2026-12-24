import SpongeKem.RouteVal
import SpongeKem.RouteBox
import SpongeKem.RoutePre
import Moulin.JUnbox
/-! The chance that a point is asked on both sides, call by call. -/
namespace Threshold.Moulin.Ora.Rt
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open E2E.SK (All)
variable {u : List Big} {D : Dist Tbl} {v w : Rat} {α : Type} {tr js zs : List Bytes} {s : Two} {nk cm n n' : Nat} {τ : Tbl} {cd : Codec} {b : BK}

structure Good (nk : Nat) (tr js zs : List Bytes) (k : KSt K.toKem) (s : Two) : Prop where
  sound : Sound tr js zs s
  new : ∀ p, k.keys p = none → look s.1 (.key p) = none
  old : ∀ p x, k.keys p = some x → zOf x ∈ zs ∧ (zOf x).length = 32
  count : zs.length = k.nk ∧ k.nk ≤ nk
theorem Good.keep {k t tr' js'} (g : Good nk tr js zs k s) (h : Sound tr' js' zs t) (e : ∀ q, look t.1 (.key q) = look s.1 (.key q)) :
    Good nk tr' js' zs k t := ⟨h, fun p a => (e p).trans (g.new p a), g.old, g.count⟩
variable (h : Laws u D v w)
include h
attribute [local irreducible] KemO.keyGen in
theorem key_run {φ : α × BK → Two → Rat} (t : ∀ a, Test (φ a)) {p} {f : BK → Bytes × Bytes → TP (α × BK)}
    (hf : ∀ Z s x, zOf x ∈ Z → (zOf x).length = 32 → Asks (Idle Z) (f s x) ∧ All (·.2.2 = s.2) (f s x)) (g : Good nk tr js zs b.2 s)
    (k : ∀ r s zs, Good nk tr js zs r.2.2 s → φ r s ≤ stake v w nk n n' tr js zs) : Val u φ (keyQ τ nk b p f) s ≤ stake v w nk n n' tr js zs := by
  have go : ∀ {zs} {b : BK} {s x}, Good nk tr js zs b.2 s → b.2.keys p = some x → Val u φ (f b x) s ≤ stake v w nk n n' tr js zs := fun g e =>
    have a := hf _ _ _ (g.old _ _ e).1 (g.old _ _ e).2
    idle_run (stake_nn h.pos) a.1 a.2 _ g.sound fun r s' x y z => k r s' _ (x ▸ g.keep y z)
  unfold keyQ
  split
  · exact go g ‹_›
  next e =>
  split
  · exact Rat.le_trans (le_of_eq' (E_zero_dist _)) (stake_nn h.pos)
  next c =>
  rw [Val, if_neg (by rintro ⟨_, ⟨⟩, -⟩), E_lazy_none (g.new p e)]
  have lt : zs.length < nk := by have := g.count.1; omega
  have l := list_le h.drop (tr.map (·.take 32))
  rw [List.length_map] at l
  refine Rat.le_trans (fresh_le _ (fun _ => (Val_test t _ _).2) (fun y hy => ?_) (stake_nn h.pos) l) (stake_seed h.pos lt [])
  have a := gen_idle τ ((bytesOf y.y).drop 32 :: zs) y.y
  rw [Val_bind]
  refine idle_run (stake_nn h.pos) a.1 a.2 _ ((g.sound.seed hy).left nofun) fun x s' ex m z =>
    go (zs := (bytesOf y.y).drop 32 :: zs) ⟨m, fun q a => ?_, fun q x' a => ?_, ?_⟩ (if_pos rfl)
  · dsimp only [E2E.upd] at a
    split at a
    · cases a
    · next ne => rw [z, look, if_neg fun a => ne (Pt.key.inj a).symm]; exact g.new q a
  · dsimp only [E2E.upd] at a
    split at a
    · cases a; rw [ex]; exact ⟨.head _, by rw [List.length_drop, E2E.PF.bytesOf_length]⟩
    · exact ⟨.tail _ (g.old q x' a).1, (g.old q x' a).2⟩
  · have := g.count.1
    exact ⟨congrArg (· + 1) this, by dsimp only; omega⟩
attribute [local irreducible] boxQ
theorem calm_run {φ : α × BK → Two → Rat} (t : ∀ a, Test (φ a)) {p : α → Prop} {T : AP K α} (hA : Asks calmA T) (hp : All p T)
    (k : ∀ r s zs, p r.1 → Good nk tr js zs r.2.2 s → φ r s ≤ stake v w nk n n' tr js zs) :
    ∀ (b : BK) s zs, Good nk tr js zs b.2 s → Val u φ (T.via (boxQ τ cd nk cm) b) s ≤ stake v w nk n n' tr js zs := by
  induction T with
  | ret a => exact fun b s zs g => k (a, b) s zs hp g
  | coin d f ih => exact fun b s zs g => E_le_const _ (stake_nn h.pos) fun y _ => ih y (hA y) (hp y) b s zs g
  | ask q f ih =>
    intro b s zs g
    rw [via, Val_bind]
    rcases box_shape τ cd nk cm b hA.1 with a | ⟨x, y, e, a⟩
    · exact idle_run (stake_nn h.pos) (a zs).1 (a zs).2 s g.sound fun r s' x y z => ih _ (hA.2 _) (hp _) _ _ _ (x ▸ g.keep y z)
    · rw [e]; exact key_run h (fun _ => Val_test t _) a g fun r s' zs' g' => ih _ (hA.2 _) (hp _) _ _ _ g'
theorem fine_run {φ : α × BK → Two → Rat} (t : ∀ a, Test (φ a)) {Q : α → List Bytes → Prop} {kn m} {T : AP K α} (hT : Fine Q tr kn m T)
    (k : ∀ r tr s zs, Q r.1 tr → Good nk tr js zs r.2.2 s → φ r s ≤ stake v w nk n n' tr js zs) :
    ∀ (b : BK) s, Good nk tr js zs b.2 s → (∀ e ∈ kn, ∃ y, look s.1 (.h e.1) = some y ∧ y.y = e.2) →
      Val u φ (T.via (boxQ τ cd nk cm) b) s ≤ stake v w nk (n + m) n' tr js zs := by
  induction hT with
  | calm a c => exact fun b s g _ => Rat.le_trans (calm_run h t a c (fun r s zs => k r _ s zs) b s zs g) (stake_le h.pos (by omega) (Nat.le_refl _))
  | again a _ ih =>
    intro b s g m
    obtain ⟨y, e, rfl⟩ := m _ a
    rw [via, box_hash, Prog.bind, Val, if_neg fun ⟨x, c, d⟩ => g.sound.far (g.sound.h x (by rw [← c, e]; nofun)) (g.sound.j x d), E_lazy_some e]
    exact ih _ s g m
  | @note tr kn m x f a _ ih =>
    intro b s g kn'
    have le : zs.length ≤ nk := by have := g.count; omega
    have nn : ∀ (l : List Bytes) (z : Rat), 0 ≤ z → 0 ≤ l.length * z := fun _ _ => Rat.mul_nonneg Rat.natCast_nonneg
    rw [via, box_hash, Prog.bind, Val, if_neg fun ⟨y, c, d⟩ => by cases c; exact g.sound.far (a y.2) (g.sound.j y d)]
    by_cases l : x.length = 2592
    · simp only [if_pos l] at ih
      have up := stake_note (n := n + m) (n' := n') (tr := tr) (js := js) h.pos le []
      refine lazy_le (fun y e => Rat.le_trans (ih y.y _ s (g.keep (g.sound.note (g.sound.apart _ (g.sound.noted x y l e))) fun _ => rfl)
        (List.forall_mem_cons.2 ⟨⟨y, e, rfl⟩, kn'⟩)) (Rat.le_trans ?_ up)) fun e => Rat.le_trans
        (fresh_le _ (fun _ => (Val_test t _ _).2) (fun y hy => ?_) (stake_nn h.pos) (either_le (list_le h.all js) (list_le h.take zs))) up
      · exact le_add_nn' (Rat.add_nonneg (nn _ _ h.pos.1) (nn _ _ h.pos.2))
      · refine ih y.y _ _ (g.keep ((g.sound.note ⟨E2E.PF.bytesOf_length _, fun c => hy (.inr c), fun c => hy (.inl c)⟩).left fun z c => ?_)
          fun _ => if_neg nofun) (List.forall_mem_cons.2 ⟨⟨y, if_pos rfl, rfl⟩, fun z c => (kn' z c).imp fun _ d => ⟨?_, d.2⟩⟩)
        · cases c; exact ⟨fun j => .tail _ (a j), fun _ => .head _⟩
        · rw [look, if_neg fun c => by rw [c, d.1] at e; cases e]; exact d.1
    · simp only [if_neg l] at ih
      have up := stake_le (nk := nk) (n := n + m) (n' := n') (tr := tr) (js := js) (zs := zs) h.pos (Nat.le_succ _) (Nat.le_refl _)
      refine lazy_le (fun y e => Rat.le_trans (ih y.y _ s g (List.forall_mem_cons.2 ⟨⟨y, e, rfl⟩, kn'⟩)) up) fun e =>
        E_le_const _ (stake_nn h.pos) fun y _ => Rat.le_trans (ih y.y _ _ (g.keep (g.sound.left fun z c => ?_) fun _ => if_neg nofun)
          (List.forall_mem_cons.2 ⟨⟨y, if_pos rfl, rfl⟩, fun z c => (kn' z c).imp fun _ d => ⟨?_, d.2⟩⟩)) up
      · cases c; exact ⟨a, (absurd · l)⟩
      · rw [look, if_neg fun c => by rw [c, d.1] at e; cases e]; exact d.1
omit h
variable {C R S N : Type} (g : Game C R S N) (τ cd nk cm)
/-- The game with the wrapper, where J is asked on its side. -/
noncomputable def Game.two : Prog C R Out → N → S → BK → TP (Bool × BK)
  | .ret o, n, z, b => (g.ends n z o).via (boxQ τ cd nk cm) b
  | .ask q k, n, z, b => match g.own n q with
    | some x => .ask (.inr x) fun a => two (k (g.ans a.2)) n z b
    | none => (((g.trn τ n q).via g.ctl z).via (boxQ τ cd nk cm) b).bind fun r => two (k r.1.1.1) r.1.1.2 r.1.2 r.2
  | .coin d k, n, z, b => .coin d fun y => two (k y) n z b
variable {g τ cd nk cm} (ok : g.Ok)
include ok
theorem fd_two (j : Tbl) (B : Prog C R Out) : ∀ n z b, onto (fd j) (g.two nk cm τ cd B n z b) =
    (g.bare (g.wrapped (mixJ τ j) B n) z).via (@boxPA (kit (mixJ τ j)) cd nk cm) b := by
  induction B with
  | ret o => exact fun n z b => fd_via ..
  | coin d k ih => exact fun n z b => congrArg (Prog.coin d) (funext fun y => ih y n z b)
  | ask q k ih =>
    intro n z b
    rw [wrapped_ask, Game.two]
    split
    · next x e => rw [(ok.own n q x e).2.2.1, mixJ, if_pos x.2]; exact ih _ n z b
    · next e => simp only [(ok.other n q τ e).1 (mixJ τ j), via_bind, Blk.onto_bind, fd_via, ih]
include h
theorem two_le (B : Prog C R Out) : ∀ a m n z (b : BK) s js zs, B.Budget g.ch a → B.Budget g.cm m → g.I n z → Good nk (g.tr n) js zs b.2 s →
    Val u (fun _ _ => 0) (g.two nk cm τ cd B n z b) s ≤ stake v w nk (a + 2 * m + 2) a (g.tr n) js zs := by
  have t : ∀ _ : Bool × BK, Test fun _ : Two => (0 : Rat) := fun _ _ => ⟨Rat.le_refl, zero_le_one'⟩
  induction B with
  | ret o => exact fun a m n z b s js zs _ _ _ k => fine_run h t (ok.ends n z o).2 (fun _ _ _ _ _ _ => stake_nn h.pos) b s k nofun
  | coin d k ih => exact fun a m n z b s js zs x y i e => E_le_const _ (stake_nn h.pos) fun c hc => ih c a m n z b s js zs (x c hc) (y c hc) i e
  | ask q k ih =>
    intro a m n z b s js zs ha hm i e
    have a1 := ha.1; have m1 := hm.1
    rw [Game.two]
    split
    · next x c =>
      obtain ⟨c1, c2, -⟩ := ok.own n q x c
      exact right_le (e.sound.own c1) (.inr (.inr (.head _))) (stake_nn h.pos) fun y l o =>
        Rat.le_trans (ih _ _ _ n z b _ _ zs (ha.2 _) (hm.2 _) i (e.keep o fun _ => rfl)) (stake_le h.pos (by omega) (by rw [List.length_cons]; omega))
    · next c =>
      rw [Val_bind]
      refine Rat.le_trans (fine_run h (fun _ => Val_test t _) (((ok.other n q τ c).2 z).2 i) (fun r _ s zs x y => ?_) b s e nofun)
        (stake_le (n := a - g.ch q + 2 * (m - g.cm q) + 2 + _) (n' := a - g.ch q) h.pos (by omega) (by omega))
      obtain ⟨rfl, x⟩ := x
      exact ih _ _ _ _ _ _ s js zs (ha.2 _) (hm.2 _) x y
theorem game_le (hu : u ≠ []) {B : Prog C R Out} {a m n z} (ha : B.Budget g.ch a) (hm : B.Budget g.cm m) (i : g.I n z) (e : g.tr n = []) (G : PP Bool)
    (k : ∀ Ω, (under Ω G).E ind ≤ (under Ω ((g.bare B z).via (@boxPA (kit (kor τ Ω)) cd nk cm) ({}, {}))).E hit) :
    (G.run (lazy u) []).E (fun r => ind r.1) ≤ D.E (fun j => (((g.bare (g.wrapped (mixJ τ j) B n) z).via
      (@boxPA (kit (mixJ τ j)) cd nk cm) ({}, {})).run (lazy u) []).E fun r => hit r.1) + cost v w ((a + 2 * m + 2) * a) ((a + 2 * m + 2) * nk) := by
  refine Rat.le_trans (lazy_le_of_under hu G (onto un (g.two nk cm τ cd B n z ({}, {}))) [] ind hit fun Ω _ => Rat.le_trans (k Ω) ?_)
    (Rat.le_trans (split h (g := hit) (fun _ => ⟨ind_nonneg _, ind_le_one _⟩) _ [] ([], []) ⟨fun _ _ => rfl, nofun⟩) ?_)
  · rw [under_un, fd_two ok]
    exact @bare_le _ _ _ _ _ (kit (kor τ Ω)) ok cd nk cm Ω _ (fun x => if_pos x.2) B n z _
  · simp only [patch, fd_two ok]
    refine Rat.add_le_add_left.2 (Rat.le_trans (two_le h ok B a m n z _ _ [] [] ha hm i
      ⟨⟨fun _ a => absurd rfl a, fun _ a => absurd rfl a, by rw [e]; nofun, nofun⟩, fun _ _ => rfl, nofun, rfl, Nat.zero_le _⟩) ?_)
    rw [e]; exact cost_le h.pos (by simp) (by simp)
end Threshold.Moulin.Ora.Rt
