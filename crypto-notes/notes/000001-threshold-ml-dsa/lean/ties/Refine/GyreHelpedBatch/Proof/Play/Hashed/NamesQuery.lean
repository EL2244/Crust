import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesSignMove
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeQuery
/-! # Each spot is used once: calls of the function -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {T T' : Tab c} {B B' : Back c}

variable {t₁ t₂ : Trace c} {w : Where c}

theorem oquiet_firm {sr sn} : Firm k t { k with strange := sr, seen := sn } :=
  osign_firm rfl rfl ⟨List.Subset.refl _, fun _ h => .inl h⟩ fun _ _ z h => ⟨z, h, rfl⟩
theorem oseen_at (m : Mirror D ω k t B) {z d} : d ∈ (k.seen.find? (·.1 = z)).map (fun w => ofFn w.2) ↔ Spot.dig z ∈ t.read ∧ d = ofFn (D.u (.dig z) : Dig) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => ?_⟩
  · obtain ⟨y, f, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain rfl : y.1 = z := by simpa using List.find?_some f
    obtain ⟨e, r⟩ := m.seen y (List.mem_of_find?_eq_some f)
    exact ⟨r, by rw [e]⟩
  · obtain ⟨y, f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := (·.1 = z)).2 ⟨_, m.noted z h, by simp⟩)
    have e' : y.1 = z := by simpa using List.find?_some f
    refine Option.map_eq_some_iff.2 ⟨y, f, ?_⟩
    rw [e, (m.seen y (List.mem_of_find?_eq_some f)).1, e']
/-- What `Locks` says, in terms of names and chains. -/
theorem olocks_iff (m : Mirror D ω k t B) {x} {y : GIn c.p lock} : Locks k x y ↔ ∃ n S, NameOf D k y.1.1 n S ∧
    k.attempt y.2.1 y.1.1.1.rid.run n = some y.1.1 ∧ Chained D t n y.1.2.1 (repliesOf y) ∧ x = lockInp (linkOf D n y.1.2.1 (repliesOf y)) y.2.1 y.2.2 := by
  refine ⟨fun ⟨r, n, h1, h2, d₁, e1, d₂, e2, d₃, e3, e⟩ => ?_, fun ⟨n, S, nm, h1, ⟨⟨c1, c2⟩, c3⟩, e⟩ => ?_⟩
  · obtain ⟨c1, rfl⟩ := (oseen_at m).1 e1
    obtain ⟨c2, rfl⟩ := (oseen_at m).1 e2
    obtain ⟨c3, rfl⟩ := (oseen_at m).1 e3
    obtain ⟨⟨i, r', l, lab⟩, f, h3⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨rfl, rfl, rfl⟩ : i = y.2.1 ∧ r' = r ∧ l = n.1 := by simpa using List.find?_some f
    have G := m.good _ (.refl _)
    obtain ⟨z, full, rfl, lb, run, -⟩ := G.signers.taken _ _ _ _ (List.mem_of_find?_eq_some f)
    obtain ⟨⟨S, fm⟩, -⟩ := G.labels.formed z full.1
    dsimp only at h3
    split_ifs at h3 with lt
    have ea := Option.some.inj h3
    refine ⟨n, S, ⟨z, full, fm, by rw [← ea], ?_, h2⟩, by rw [← ea, ← run, ea]; exact h1, ⟨⟨c1, c2⟩, c3⟩, e⟩
    rw [← ea, ← lb]
    obtain ⟨n1, n2, n3⟩ := n
    simp only [Fin.ofNat_val_eq_self]
  · obtain ⟨_, -, -, -, -, g⟩ := nm
    exact ⟨_, n, h1, g, _, (oseen_at m).2 ⟨c1, rfl⟩, _, (oseen_at m).2 ⟨c2, rfl⟩, _, (oseen_at m).2 ⟨c3, rfl⟩, e⟩
variable [Wide]
theorem once_stream (x) : OnceStep D (.inr (.val x)) := by
  intro ω k B t v k' B' t' m m' st o g nb
  have l : Later D.u t t' := steady_later.step _ _ _ _ _ _ _ g
  obtain ⟨t₀, t₁, g0, g1, l1, -, nm, bd, e⟩ := osign_step g
  obtain rfl : t = t₀ := (go_pure.1 g0).2
  have W := steady_later (u := D.u).whereOf (τ := false) D.zero k (.inr (.val x))
  have last (u : Upto D k' t' B' t₁) : Upto D k' t' B' t' := by have := u.flags nm bd; rwa [← e] at this
  change Go _ _ (streamAt ω D.zero k x B) _ _ _ at g1
  unfold streamAt at g1
  dsimp only at g1
  split at g1
  · rename_i y hy
    obtain ⟨new, lk⟩ := some?_spec hy
    obtain ⟨n, S, nam, att, ch, rfl⟩ := (olocks_iff m).1 lk
    obtain ⟨⟨u, B₁⟩, t₂, g2, g3⟩ := go_bind.1 g1
    obtain ⟨s, t₃, g4, g5⟩ := go_bind.1 g3
    obtain ⟨e', rfl⟩ := go_pure.1 g5
    cases e'
    obtain ⟨-, rfl⟩ := go_use.1 g4
    have le : B.Le B₁ := ⟨(back_under g2).1, (back_under g2).2.1, (m.solid.back g2).2⟩
    have u0 := o.upto st (oquiet_firm (sr := k.strange) (sn := k.seen)) l.toGrows le
    refine (last (Upto.usedPub ?_ nofun nofun)).once o st l le.1 rfl o.echoes
    obtain ⟨-, -, y', -, g6⟩ := query_ask (x := .g y) (f := id) rfl rfl (fun _ _ => rfl) g2
    rcases go_cached.1 g6 with ⟨_, -, -, -, rfl⟩ | ⟨no, y₂, g7, -, e2⟩
    · exact u0
    obtain ⟨_, t₄, g8, g9⟩ := go_bind.1 g7
    obtain ⟨rfl, rfl⟩ := go_pure.1 g8
    rw [frontAt, dif_pos olock_cut] at g9
    obtain ⟨f, g10, -⟩ := go_map.1 g9
    obtain ⟨-, rfl⟩ := go_fresh.1 g10
    have ch' := ch.mono l.read.subset
    refine u0.takenFront (osign_oldLock m' st o l.read.subset nam ch' ⟨rfl, rfl, rfl⟩ no) (fun f => ?_)
      (.inr ⟨y, n, S, nam, att, ⟨_, rfl, ch', rfl⟩, by rw [e2, update_self]; rfl, new⟩)
    rcases o.fronts _ f with c | c
    · rw [olock_cut] at c; cases c
    · exact new c
  rename_i nolock
  obtain ⟨⟨⟨cv, k₁⟩, B₁⟩, t₂, g2, g3⟩ := go_bind.1 g1
  obtain ⟨s, t₃, g4, g5⟩ := go_bind.1 g3
  obtain ⟨-, rfl⟩ := go_use.1 g4
  have l2 : Later D.u t₂ t' ∧ Spot.back x ∈ t'.read ∧ B' = B₁ ∧ ∃ ak, k' = { k₁ with asked := ak } := by
    cases cv with
    | some _ =>
      obtain ⟨e', rfl⟩ := go_pure.1 g5; cases e'
      exact ⟨(steady_later.used _ _).trans l1, l1.read.subset List.mem_cons_self, rfl, _, rfl⟩
    | none =>
      obtain ⟨f, g6, e'⟩ := go_map.1 g5; cases e'
      have := (steady_later.use _ _ _ _ g6).trans l1
      exact ⟨(steady_later.used _ _).trans this, this.read.subset List.mem_cons_self, rfl, _, rfl⟩
  obtain ⟨l2, bk, rfl, ak, ek⟩ := l2
  have nb2 := l2.good nb
  obtain ⟨-, rd, es, ec, lt, ⟨ls, rfl⟩, nev⟩ := coinAt_spec m (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) g2 nb2
  have le : B.Le B' := ⟨lt, ec ▸ .refl _, es ▸ .refl _⟩
  have same {T ρ V tag z} (h : CoinIs D (k.list ls) T ρ V tag z) : CoinIs D k' T ρ V tag z := by rw [ek]; exact h
  have one {ρ V tag ρ' V' tag' z} (h : CoinIs D k' B'.T ρ V tag z) (h' : CoinIs D k' B'.T ρ' V' tag' z) := h.unique m'.numbered m'.seen h'
  let New (T₁ : Tab c) (s : Spot c) : Prop := ∃ ρ V tag z, s = .front z ∧ CoinIs D k' T₁ ρ V tag z ∧ (T₁ (.coin (.inl (ρ, V), tag))).isSome
  have walk (f : Firm k t k') : Upto D k' t' B' t₂ ∧ ∀ s ∈ t₂.fresh, s ∈ t.fresh ∨ New B'.T s := by
    have := (coinAt_spec m (fun T₁ t₃ => T₁.Le B'.T → Upto D k' t' B' t₃ ∧ t₃.read = t.read ∧ ∀ s ∈ t₃.fresh, s ∈ t.fresh ∨ New T₁ s)
      (fun _ => ⟨o.upto st f l.toGrows le, rfl, fun _ h => .inl h⟩) (fun ρ V tag z T₁ t₃ b1 _ ci no h y le' => ?_) g2 nb2).1 (.refl _)
    · exact ⟨this.1, this.2.2⟩
    have up : T₁.Le (update T₁ (.coin (.inl (ρ, V), tag)) (some y)) := fun q y hq => by
      by_cases e : q = .coin (.inl (ρ, V), tag)
      · subst e; rw [no] at hq; cases hq
      · rwa [update_of_ne e]
    obtain ⟨h1, h2, h3⟩ := h (up.trans le')
    have ci' := (same ci).mono (.refl _) (up.trans le')
    refine ⟨h1.takenFront (fun f => ?_) (fun f => ?_) (.inl ⟨ρ, V, tag, ci', by rw [le' _ y (update_self ..)]; rfl⟩), h2, fun s hs => ?_⟩
    · rcases h3 _ f with f | ⟨_, _, _, _, e, c', f⟩
      · rcases o.fresh _ f with ⟨_, _, _, c', f⟩ | ⟨_, _, _, -, -, ⟨_, -, -, e⟩, -⟩
        · obtain ⟨rfl, rfl, rfl⟩ := one ci' (c'.mono st lt)
          have := b1.isSome f; rw [no] at this; cases this
        · have := ci.cut; rw [e, olock_cut] at this; cases this
      · cases e
        obtain ⟨rfl, rfl, rfl⟩ := one ci' (c'.mono (.refl _) (up.trans le'))
        rw [no] at f; cases f
    · rcases o.fronts _ (h2 ▸ f) with c | c
      · rw [ci.cut] at c; cases c
      · exact (o.asked _ c).2 k' t' B'.T st l nb lt m'.numbered m'.seen _ _ _ ci'
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact .inr ⟨ρ, V, tag, z, rfl, (same ci).mono (.refl _) up, by rw [update_self]; rfl⟩
      · exact (h3 s hs).imp_right fun ⟨ρ, V, tag, z, e, c', f⟩ => ⟨ρ, V, tag, z, e, c'.mono (.refl _) up, up.isSome f⟩
  cases cv with
  | some _ =>
    obtain ⟨e', rfl⟩ := go_pure.1 g5; cases e'
    exact (last ((walk oquiet_firm).1.usedPub nofun nofun)).once o st l lt rfl o.echoes
  | none =>
    obtain ⟨f, g6, e'⟩ := go_map.1 g5; cases e'
    obtain ⟨-, rfl⟩ := go_use.1 g6
    have never : Never D { k.list ls with asked := x :: k.asked } t' B'.T x :=
      (nev rfl t' l2 (fun z hz => by
        rw [e] at hz
        exact rd ▸ ((List.mem_cons.1 ((List.mem_cons.1 hz).resolve_left nofun)).resolve_left nofun)) bk nb).mono (Stable.of List.prefix_rfl rfl rfl (fun _ => rfl) List.prefix_rfl
        (List.Subset.refl _) List.prefix_rfl (List.Subset.refl _)) (.refl _) (.refl _)
    have no {ρ V tag} (h : CoinIs D _ B'.T ρ V tag x) : False := never _ t' B'.T (.refl _) (.refl _) nb (.refl _) m'.numbered m'.seen _ _ _ h
    have old : Spot.front x ∉ t.fresh := fun f => by
      rcases o.fresh _ f with ⟨_, _, _, c', -⟩ | ⟨y, n, S, h1, h2, ⟨_, rfl, h3, h4⟩, -, h5⟩
      · exact no (c'.mono st lt)
      · obtain ⟨_, e, -⟩ := some?_exists (R := fun y => x ∉ k.asked ∧ Locks k x y) ⟨y, h5, (olocks_iff m).2 ⟨n, S, h1, h2, h3, h4⟩⟩
        cases e.symm.trans nolock
    obtain ⟨u1, u2⟩ := walk (osign_firm rfl rfl ⟨List.subset_cons_self _ _, fun z hz => (List.mem_cons.1 hz).elim (fun e : z = x => .inr (e ▸ old)) .inl⟩
      fun _ _ z h => ⟨z, h, rfl⟩)
    have u3 := last ((u1.usedPub (s := .back x) nofun nofun).usedPub (s := .front x) nofun fun y e => by
      cases e
      refine ⟨fun f => ?_, .inr List.mem_cons_self⟩
      rcases u2 _ f with f | ⟨_, _, _, _, e, c', -⟩
      · exact old f
      · cases e; exact no c')
    refine ⟨u3.clean, u3.fresh, u3.read, u3.fronts, fun z hz => ?_, o.echoes⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨l1.read.subset List.mem_cons_self, never⟩
    · exact ⟨l.read.subset (o.asked z hz).1, (o.asked z hz).2.mono st l lt⟩
theorem once_query (z : Point) : OnceStep D (.inr z) := by
  rcases z with x | x | x
  any_goals exact once_stream x
  all_goals
    intro ω k B t v k' B' t' m m' st o g nb
    have l : Later D.u t t' := steady_later.step _ _ _ _ _ _ _ g
    obtain ⟨t₀, t₁, g0, g1, l1, -, nm, bd, e⟩ := osign_step g
    obtain rfl : t = t₀ := (go_pure.1 g0).2
    have fin (sn) (ek : k' = { k with seen := sn }) (eb : B' = B) (p : Barely D t t₁) : Once D k' t' B' := by
      subst ek eb
      have u := (p.upto _ _ _ (o.upto st (oquiet_firm (sr := k.strange)) l.toGrows ⟨.refl _, .refl _, .refl _⟩)).flags nm bd
      rw [← e] at u
      exact u.once o st l (.refl _) rfl o.echoes
  · obtain ⟨a, b, p⟩ := osign_hashed g1
    exact fin _ b a p
  · obtain ⟨_, g2, e'⟩ := serves_map.1 g1
    obtain ⟨eb, g3⟩ := serves_own.1 g2
    obtain ⟨-, rfl⟩ := go_use.1 g3
    exact fin k.seen (Prod.mk.inj e').2.symm eb (.used nofun nofun)
end Refine.GyreHelpedBatch.Play.Hashed
