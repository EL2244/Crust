import Ml87.Glaze.Centred.Game.Proof.Sessions.CommitLoop
-- A copy of `Glaze.Centred.Game.Proof.Sessions.CommitEnd` at the constants of ML-DSA-87.
/-! # Sessions: Commit keeps the tie -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

/-- The points of the oracles under one seed. -/
def Under (id : B32) (i : Party Γ.ρ) (b : ℕ) (sd : B32) (y : Ora Γ) : Prop := y = .padCommit id i b sd ∨ ∃ n, y = .cellPad id i b sd n
theorem Under.empty {T : Table Γ} {id i b sd y} (h : ¬ Touched T id i b sd) (u : Under id i b sd y) : T y = none := by
  rcases u with rfl | ⟨n, rfl⟩ <;> by_contra c
  exacts [h (.inl c), h (.inr ⟨n, c⟩)]
variable {U Z d a K K'}
theorem tie_committed {L : Real Γ} {w w' : Watch Γ} {cl T s m m' c t st i id b sd cm p q} {r : Fin p.order.K → Option Drawn × Pad 11} {pad u v dr}
    (ht : Tie U Z d a K K' (((L, w), cl), T) ((s, m), (c, t), st)) (hi : i ∉ U.1) (hp : L.pools id = some p) (hq : s.pools id = some q)
    (made : s.made (id, b, i) = none) (view : s.view (id, b, i) = none) (free : ¬ Touched s.table id i b sd)
    (unproved : ∀ (n : Fin p.order.K) ct ch o, q.proved (p.order.number b n, i, ct, ch, o) = none)
    (h : Midway d a i id b (L.vault i) sd L.pools (update T (.padCommit id i b sd) (some cm)) s c
      { t with law := update t.law (.seed (id, b, i)) (some ((Common.unif B32).map .seed)) }
      (update st (.seed (id, b, i)) (some (.seed sd))) p q (fun n => some (r n, pad n)) u v)
    (d1 : ∀ n : Fin p.order.K, dr (id, p.order.number b n) = (r n).1)
    (d2 : ∀ x, (∀ n : Fin p.order.K, x ≠ (id, p.order.number b n)) → dr x = (L.vault i).drawn x)
    (w1 : w'.stop = none) (w2 : w'.seen = w.seen) (w3 : w'.view = w.view) (w4 : w'.cm = update w.cm (id, b, i) (some cm))
    (m1 : ¬ m'.clash) (m2 : ¬ m'.late) :
    Tie U Z d a K K' (((⟨update L.vault i { L.vault i with seed := update (L.vault i).seed (id, b) sd, drawn := dr }, u.1⟩, w'), cl), u.2)
      (({ v.1 with made := update v.1.made (id, b, i) (some (cm, padWith 0 pad)) }, m'), v.2) := by
  obtain ⟨z, T'⟩ := u; obtain ⟨s', ⟨c', t'⟩, st'⟩ := v
  obtain ⟨tw, rfl, rfl, ext, hc, hr, hl, hT, hx⟩ := h
  dsimp only at hc hr hl hT hx ⊢
  generalize hV : update L.vault i { L.vault i with seed := update (L.vault i).seed (id, b) sd, drawn := dr } = V
  have v1 (l) : (V l).key = (L.vault l).key ∧ (V l).pair = (L.vault l).pair ∧ (V l).listed = (L.vault l).listed := by
    subst hV; by_cases e : l = i
    · subst e; rw [update_self]; exact ⟨rfl, rfl, rfl⟩
    · rw [update_of_ne e]; exact ⟨rfl, rfl, rfl⟩
  have v2 : (V i).seed (id, b) = sd ∧ (V i).drawn = dr := by subst hV; rw [update_self]; exact ⟨update_self .., rfl⟩
  have v3 (id' b' l) (ne : (id', b', l) ≠ (id, b, i)) : (V l).seed (id', b') = (L.vault l).seed (id', b') := by
    subst hV; by_cases e : l = i
    · subst e; rw [update_self]; exact update_of_ne (fun e => ne (by cases e; rfl)) ..
    · rw [update_of_ne e]
  have v4 (id' n' l) (ne : ∀ n : Fin p.order.K, (id', n', l) ≠ (id, p.order.number b n, i)) : (V l).drawn (id', n') = (L.vault l).drawn (id', n') := by
    by_cases e : l = i
    · subst e; rw [v2.2]; exact d2 _ fun n e => ne n (by cases e; rfl)
    · subst hV; rw [update_of_ne e]
  have apart {id' b' l n'} {B : Order Γ} (ne : (id', b', l) ≠ (id, b, i)) (same : id' = id → B = p.order) (hn : n' < B.K)
      (n : Fin p.order.K) : (id', B.number b' n', l) ≠ (id, p.order.number b n, i) := fun e => ne (by
    simp only [Prod.mk.injEq] at e ⊢
    obtain rfl := same e.1
    exact ⟨e.1, (number_inj hn n.2 e.2.1).1, e.2.2⟩)
  have t1 (y) (ne : ¬ Under id i b sd y) : T' y = T y :=
    (hT y fun n _ e => ne (.inr ⟨n, e⟩)).trans (update_of_ne (fun e => ne (.inl e)) ..)
  have t2 {id' b' l} (ne : (id', b', l) ≠ (id, b, i)) (sd') : ¬ Under id i b sd (.padCommit id' l b' sd') ∧
      ∀ n, ¬ Under id i b sd (.cellPad id' l b' sd' n) := by
    refine ⟨?_, fun n => ?_⟩ <;> rintro (e | ⟨_, e⟩) <;> cases e <;> exact ne rfl
  have t3 (key ct n) : T' (.mask key ct n) = T (.mask key ct n) := t1 _ (by rintro (e | ⟨_, e⟩) <;> cases e)
  have l1 (x) (h1 : ∀ n : Fin p.order.K, x ≠ .draw id (p.order.number b n) i) (h2 : x ≠ .seed (id, b, i)) : t'.law x = t.law x ∧ st' x = st x :=
    ⟨(hl x fun n _ => h1 n).1.trans (update_of_ne h2 ..), (hl x fun n _ => h1 n).2.trans (update_of_ne h2 ..)⟩
  have cm0 : w.cm (id, b, i) = none := by have := congrFun ht.ghosts.2.2 (id, b, i); dsimp only at this; rw [this, made]; rfl
  have vw : w.view = s.view := ht.ghosts.2.1
  have pq := (ht.pools id).2 p hp q hq
  have mk {x} (ne : x ≠ (id, b, i)) : update s.made (id, b, i) (some (cm, padWith 0 pad)) x = s.made x := update_of_ne ne ..
  have empty (n) : T (.cellPad id i b sd n) = none :=
    ((ht.table _).trans (if_neg fun h => h.2.1 cm0)).symm.trans (Under.empty free (.inr ⟨n, rfl⟩))
  refine ⟨⟨w1, m1, m2⟩, ht.lone, ⟨ht.ghosts.1, w3.trans vw, ?_⟩, fun y => ?_, by rw [w2]; exact ht.seen,
    fun l => by rw [(v1 l).1, (v1 l).2.1]; exact ht.keys l, fun id' => ?_, fun id' b' l x hx' hv => ?_,
    fun l l' ct n h1 h2 h3 h4 => ht.masks l l' ct n h1 h2 h3 (fun c => h4 ((t3 ..).trans c)), fun ct n l y hy id' ch o q' hq' pr => ?_⟩
  · funext x; dsimp only; rw [w4]
    by_cases e : x = (id, b, i)
    · subst e; rw [update_self, update_self]; rfl
    · rw [update_of_ne e, mk e]; exact congrFun ht.ghosts.2.2 x
  · dsimp only; rw [w3, w4]
    by_cases u : Under id i b sd y
    · rw [u.empty free, if_pos]
      rcases u with rfl | ⟨n, rfl⟩ <;> exact ⟨hi, by simp, vw ▸ view, v2.1⟩
    · rw [t1 y u]; refine (ht.table y).trans (if_congr ?_ rfl rfl)
      have pads (id' l b' sd') (ne : (id', b', l) = (id, b, i) → sd' ≠ sd) :
          (l ∉ U.1 ∧ w.cm (id', b', l) ≠ none ∧ w.view (id', b', l) = none ∧ (L.vault l).seed (id', b') = sd') ↔
          (l ∉ U.1 ∧ update w.cm (id, b, i) (some cm) (id', b', l) ≠ none ∧ w.view (id', b', l) = none ∧ (V l).seed (id', b') = sd') := by
        by_cases e : (id', b', l) = (id, b, i)
        · have := ne e; cases e; exact iff_of_false (fun h => h.2.1 cm0) fun h => this (h.2.2.2.symm.trans v2.1)
        · rw [update_of_ne e, v3 _ _ _ e]
      cases y with
      | padCommit id' l b' sd' => exact pads _ _ _ _ fun e e' => u (by cases e; cases e'; exact .inl rfl)
      | cellPad id' l b' sd' n => exact pads _ _ _ _ fun e e' => u (by cases e; cases e'; exact .inr ⟨n, rfl⟩)
      | content => rfl
      | mask => simp only [Secret, (v1 _).2.1]
  · have draws {p₁ q₁ p' q' : Pool Γ} {l b' n} (h : DrawTie U Z d a L s c t st id' p₁ q₁ l b' n) (ne : (id', b', l) ≠ (id, b, i))
        (same : id' = id → p₁.order = p.order) (hn : n < p₁.order.K) (h1 : p'.set = p₁.set) (ho : p'.order = p₁.order)
        (h2 : p'.entries l = p₁.entries l) (h3 : ∀ w, q₁.twists (p₁.order.number b' n) = some w → q'.twists (p₁.order.number b' n) = some w)
        (z z') : DrawTie U Z d a ⟨V, z⟩ { s with pools := z', made := update s.made (id, b, i) (some (cm, padWith 0 pad)) } c' t' st' id'
          p' q' l b' n :=
      have := l1 (.draw id' (p₁.order.number b' n) l) (fun n' e => apart ne same hn n' (by
        obtain ⟨e1, e2, e3⟩ := Name.draw.inj e; rw [e1, e2, e3])) nofun
      h.frame h1 ho h2 h3 (congrFun (v1 l).2.2 _) (v4 _ _ _ (apart ne same hn)) (mk ne) rfl rfl hc this.2 this.1
    have shares {p₁ q₁ p' q' : Pool Γ} {n} {x : Block Γ (Pad 11)} (h : ShareTie U Z s c t st id' p₁ q₁ n) (h1 : p'.set = p₁.set)
        (ho : p'.order = p₁.order) (h2 : p'.shares = p₁.shares) (h3 : q'.shares = q₁.shares) (z') :
        ShareTie U Z { s with pools := z', made := update s.made (id, b, i) (some (cm, x)) } c' t' st' id' p' q' n :=
      have := l1 (.coin id' n) nofun nofun
      h.frame h1 ho (congrFun h2 _) (congrFun h3 _) rfl rfl hc this.2 this.1 (congrFun hr _)
    dsimp only
    by_cases e : id' = id
    · subst e; rw [update_self, update_self]
      refine ⟨by simp, ?_⟩
      rintro _ ⟨⟩ _ ⟨⟩
      refine ⟨⟨pq.same.1, pq.same.2.1, pq.same.2.2.1, pq.same.2.2.2.1, rfl⟩, pq.entries, pq.proved, fun n => shares (pq.shares n) rfl rfl rfl rfl _,
        fun l h1 h2 b' h3 n hn => ?_⟩
      by_cases e : (id', b', l) = (id', b, i)
      · cases e
        obtain ⟨e, he, k1, k2, -⟩ := pq.draws i h1 h2 b h3 n hn
        obtain ⟨ω, y, e', f1, f2, f3, f4, f5, f6⟩ := hx ⟨n, hn⟩ _ rfl
        obtain rfl : e = e' := Option.some.inj (he.symm.trans f2)
        refine ⟨e, (congrFun (v1 i).2.2 _).trans he, k1, k2, by simp, fun x _ => ⟨ω, f1, y, ?_, fun _ => ⟨f5, f6⟩, fun h => absurd view h⟩⟩
        exact (congrFun v2.2 _).trans ((d1 ⟨n, hn⟩).trans (congrArg Prod.fst f3))
      · exact draws (pq.draws l h1 h2 b' h3 n hn) e (fun _ => rfl) hn rfl rfl rfl (fun w h => ext _ w (pq.same.2.2.2.2 ▸ h)) _ _
    · rw [update_of_ne e, update_of_ne e]
      refine ⟨(ht.pools id').1, fun p' hp' q' hq' => ?_⟩
      have k := (ht.pools id').2 p' hp' q' hq'
      exact ⟨k.same, k.entries, k.proved, fun n => shares (k.shares n) rfl rfl rfl rfl _, fun l h1 h2 b' h3 n hn =>
        draws (k.draws l h1 h2 b' h3 n hn) (fun c => e (congrArg Prod.fst c)) (fun c => absurd c e) hn rfl rfl rfl (fun _ h => h) _ _⟩
  · dsimp only at hx' hv ⊢
    by_cases e : (id', b', l) = (id, b, i)
    · cases e; rw [update_self] at hx'; cases hx'
      have := hl (.seed (id, b, i)) fun _ _ e => by cases e
      rw [v2.1]
      refine ⟨(hT _ fun _ _ e => by cases e).trans (update_self ..), this.2.trans (update_self ..), this.1.trans (update_self ..), _,
        update_self .., ?_⟩
      show Padded U a (V i) T' id i b sd q.order (padWith 0 pad)
      rw [← pq.same.2.1]
      refine ⟨fun n hn => ?_, fun n hn => (hT _ fun m _ e => m.2.not_ge ((Ora.cellPad.inj e).2.2.2.2 ▸ hn)).trans
        ((update_of_ne (fun e => by cases e) ..).trans (empty n)), hi⟩
      obtain ⟨ω, y, e', f1, f2, f3, f4, f5, f6⟩ := hx ⟨n, hn⟩ _ rfl
      exact ⟨y, (congrFun v2.2 _).trans ((d1 ⟨n, hn⟩).trans (congrArg Prod.fst f3)), by rw [padWith_lt _ _ hn]; exact f4⟩
    · rw [mk e] at hx'
      obtain ⟨k1, k2, k3, q₀, hq₀, k4, k5, k6⟩ := ht.pending id' b' l x hx' hv
      have same (c : id' = id) : q₀.order = p.order := by subst c; cases hq.symm.trans hq₀; exact pq.same.2.1.symm
      obtain ⟨q₁, hq₁, o₁⟩ : ∃ q₁ ∈ update s.pools id (some { q with twists := tw }) id', q₁.order = q₀.order := by
        by_cases c : id' = id
        · subst c; cases hq.symm.trans hq₀; exact ⟨_, update_self .., rfl⟩
        · exact ⟨q₀, (update_of_ne c ..).trans hq₀, rfl⟩
      have := l1 (.seed (id', b', l)) nofun fun c => e (Name.seed.inj c)
      rw [v3 _ _ _ e, t1 _ (t2 e _).1, this.1, this.2]
      refine ⟨k1, k2, k3, q₁, hq₁, ?_⟩
      rw [o₁]
      refine ⟨fun n hn => ?_, fun n hn => (t1 _ ((t2 e _).2 n)).trans (k5 n hn), k6⟩
      rw [v4 _ _ _ (apart e same hn), t1 _ ((t2 e _).2 n)]; exact k4 n hn
  · dsimp only at hy hq' ⊢
    obtain ⟨q₀, hq₀, e1, e2⟩ : ∃ q₀ ∈ s.pools id', q'.set = q₀.set ∧ q'.proved = q₀.proved := by
      by_cases e : id' = id
      · subst e; rw [update_self] at hq'; cases hq'; exact ⟨q, hq, rfl, rfl⟩
      · rw [update_of_ne e] at hq'; exact ⟨q', hq', rfl, rfl⟩
    rw [e2] at pr
    rw [e1, v4 id' n l fun n' e => by cases e; cases hq.symm.trans hq₀; exact pr (unproved ..)]
    simp only [t3]
    exact ht.bare ct n l y hy id' ch o q₀ hq₀ pr

end Glaze.Game.Sess
