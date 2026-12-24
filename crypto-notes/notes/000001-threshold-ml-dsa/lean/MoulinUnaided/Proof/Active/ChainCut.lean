import MoulinUnaided.Proof.Active.ChainHops
/-! # From keys and hashed inputs to sides and plain inputs -/
noncomputable section
namespace MoulinUnaided.Crossed
open Classical Function Common Common.Channels Suite
open Exchanges (setAt setAt_self setAt_ne lookup_none lookup_some)
open KeyChain (Plan Context Inner InnerAns Below full full_side lookup_half setAt_apply siding public_serve keeps_inr)
variable {O K₀ K X Y Z α β : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} (hashed : π.H → X)

/-- The name under which a side reads, and the point of its key. -/
def stat (M : Sides π) (b : Bool) (x : π.H) : Option Bool := if ∃ k ∈ π.root x, M.cut (k.1, b) then some b else none
def spot (T : Holds π κ σ) (b : Bool) (x : π.H) : Option (Spot π κ X) :=
  (π.root x).bind fun k => (T (k.1, b)).map fun p => spotOf hashed k.1 p k.2 x
def Clash (W : Option Bool × π.H → Option Y) : Prop :=
  ∃ y : π.H × π.H, (∃ b, W (b, y.1) ≠ none) ∧ (∃ b, W (b, y.2) ≠ none) ∧ y.1 ≠ y.2 ∧ hashed y.1 = hashed y.2
structure Named (T : Holds π κ σ) (M : Sides π) (E : Spot π κ X → Option Y) (W : Option Bool × π.H → Option Y) : Prop where
  same : ∀ b x e, spot hashed T b x = some e → W (stat M b x, x) ≠ none → E e = W (stat M b x, x)
  right : ∀ o x, W (o, x) ≠ none → ∃ b, (spot hashed T b x).isSome ∧ o = stat M b x
  left : ∀ e, E e ≠ none → ∃ b x, spot hashed T b x = some e ∧ W (stat M b x, x) ≠ none
  pair : ∀ s p q, T s = some p → T s.peer = some q → (p.both = q.both ↔ ¬ M.cut s ∧ ¬ M.cut s.peer)
  cut : ∀ s, M.cut s → T s ≠ none ∧ T s.peer ≠ none
  read : ∀ s, M.read s → T s ≠ none
  late : ¬ M.late
variable {hashed} {T : Holds π κ σ} {M : Sides π} {E : Spot π κ X → Option Y} {W : Option Bool × π.H → Option Y}
theorem spot_some {b x e} (h : spot hashed T b x = some e) : ∃ k p, π.root x = some k ∧ T (k.1, b) = some p ∧ e = spotOf hashed k.1 p k.2 x := by
  obtain ⟨k, r, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p, t, h⟩ := Option.map_eq_some_iff.1 h
  exact ⟨k, p, r, t, h.symm⟩
theorem spot_of {b x k p} (r : π.root x = some k) (t : T (k.1, b) = some p) : spot hashed T b x = some (spotOf hashed k.1 p k.2 x) := by
  simp only [spot, r, t, Option.bind_some, Option.map_some]
theorem stat_of {b x k} (r : π.root x = some k) : stat M b x = if M.cut (k.1, b) then some b else none := by simp [stat, r]
theorem Named.pairing (N : Named hashed T M E W) {b b' x e e'} (h : spot hashed T b x = some e) (h' : spot hashed T b' x = some e') :
    e = e' ↔ stat M b x = stat M b' x := by
  by_cases c : b = b'
  · subst c; exact iff_of_true (Option.some.inj (h.symm.trans h')) rfl
  obtain ⟨k, p, r, t, rfl⟩ := spot_some h
  obtain ⟨k', q, r', t', rfl⟩ := spot_some h'
  cases r.symm.trans r'
  obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
  have := N.pair (k.1, b) p q t t'
  rw [stat_of r, stat_of r]
  simp only [spotOf, Prod.mk.injEq, true_and, and_true, this, Side.peer]
  split_ifs <;> simp_all
theorem Named.use (N : Named hashed T M E W) {b x e} (h : spot hashed T b x = some e) (n : W (stat M b x, x) = none) :
    (E e = none → ∀ y, Named hashed T M (setAt E e y) (setAt W (stat M b x, x) y)) ∧
      (E e ≠ none → ∀ y, Clash hashed (setAt W (stat M b x, x) y)) := by
  have keep {y z} (q : W z ≠ none) : setAt W (stat M b x, x) y z = W z := setAt_ne fun c => q (c ▸ n)
  refine ⟨fun n' y => ⟨fun b' x' e' h' q => ?_, fun o x' q => ?_, fun e' q => ?_, N.pair, N.cut, N.read, N.late⟩, fun q y => ?_⟩
  · by_cases c : (stat M b' x', x') = (stat M b x, x)
    · obtain ⟨c, rfl⟩ := Prod.mk.inj c
      rw [c, (N.pairing h' h).2 c, setAt_self, setAt_self]
    · rw [setAt_ne c] at q ⊢
      have := N.same _ _ _ h' q
      rw [setAt_ne fun c : e' = e => q (by rw [← this, c, n']), this]
  · by_cases c : (o, x') = (stat M b x, x)
    · cases c; exact ⟨b, by rw [h]; rfl, rfl⟩
    · exact N.right _ _ fun z => q ((setAt_ne c).trans z)
  · by_cases c : e' = e
    · exact ⟨b, x, c ▸ h, by rw [setAt_self]; nofun⟩
    · obtain ⟨b', x', h', z⟩ := N.left e' fun z => q ((setAt_ne c).trans z)
      exact ⟨b', x', h', by rwa [keep z]⟩
  · obtain ⟨b', x', h', z⟩ := N.left e q
    have ne : x' ≠ x := fun c => by subst c; exact z (((N.pairing h' h).1 rfl) ▸ n)
    refine ⟨(x', x), ⟨_, by rwa [keep z]⟩, ⟨_, by rw [setAt_self]; nofun⟩, ne, ?_⟩
    obtain ⟨_, _, -, -, rfl⟩ := spot_some h
    obtain ⟨_, _, -, -, u⟩ := spot_some h'
    exact (congrArg (·.2.2) u).symm
theorem Named.reads (N : Named hashed T M E W) {b x e} (h : spot hashed T b x = some e) :
    Named hashed T { M with read := fun t => M.read t ∨ ∃ k ∈ π.root x, t = (k.1, b) } E W := by
  refine ⟨N.same, N.right, N.left, N.pair, N.cut, ?_, N.late⟩
  obtain ⟨k, p, r, t, -⟩ := spot_some h
  rintro s (q | ⟨k', r', rfl⟩)
  · exact N.read s q
  · cases r.symm.trans r'; rw [t]; nofun
/-- A side gets its key, and it is cut just when its peer holds other ciphertexts. -/
theorem Named.start (N : Named hashed T M E W) {s} {p : Held κ σ} (n : T s = none) {M' : Sides π} (r : M'.read = M.read) (l : ¬ M'.late)
    (c : ∀ t, M'.cut t ↔ M.cut t ∨ t = s ∧ ∃ q ∈ T s.peer, q.both ≠ p.both) : Named hashed (update T s p) M' E W := by
  have ne (t : Side π) : t.peer ≠ t := fun e => by have := congrArg Prod.snd e; simp [Side.peer] at this
  have back (t : Side π) : t.peer.peer = t := by simp [Side.peer]
  have up {t} (q : T t ≠ none) : update T s (some p) t = T t := update_of_ne (fun e : t = s => q (e ▸ n)) ..
  have more {t} (q : T t ≠ none) : update T s (some p) t ≠ none := by rwa [up q]
  have old {t} (q : T t ≠ none) : M'.cut t ↔ M.cut t := (c t).trans (or_iff_left fun e => q (e.1 ▸ n))
  have keep {b x e} (h : spot hashed T b x = some e) : spot hashed (update T s p) b x = some e ∧ stat M' b x = stat M b x := by
    obtain ⟨k, q, r, t, rfl⟩ := spot_some h
    have z : T (k.1, b) ≠ none := by rw [t]; nofun
    exact ⟨spot_of r ((up z).trans t), by rw [stat_of r, stat_of r, old z]⟩
  have own (q) (t : T s.peer = some q) : p.both = q.both ↔ ¬ M'.cut s ∧ ¬ M'.cut s.peer := by
    have a : ¬ M.cut s := fun a => (N.cut s a).1 n
    have b : ¬ M.cut s.peer := fun a => (N.cut _ a).2 (by rw [back, n])
    simp [c, t, a, b, ne, eq_comm]
  have pair (t u v) (e : update T s (some p) t = some u) (e' : update T s (some p) t.peer = some v) :
      u.both = v.both ↔ ¬ M'.cut t ∧ ¬ M'.cut t.peer := by
    rcases held_get e with ⟨rfl, rfl⟩ | ⟨a, e⟩ <;> rcases held_get e' with ⟨b, rfl⟩ | ⟨b, e'⟩
    · exact absurd b (ne _)
    · exact own v e'
    · subst b; rw [eq_comm, own u (by rwa [back]), back, and_comm]
    · rw [old (by rw [e]; nofun), old (by rw [e']; nofun)]; exact N.pair _ _ _ e e'
  refine ⟨fun b x e h q => ?_, fun o x q => ?_, fun e q => ?_, pair, fun t a => ?_, fun t a => more (N.read t (r ▸ a)), l⟩
  · obtain ⟨b', h', z⟩ := N.right _ _ q
    obtain ⟨e', h'⟩ := Option.isSome_iff_exists.1 h'
    have N' : Named hashed (update T s p) M' (fun _ => none : Spot π κ X → Option Y) fun _ => none :=
      ⟨fun _ _ _ _ => (absurd rfl ·), fun _ _ => (absurd rfl ·), fun _ => (absurd rfl ·), pair, fun t a => ?_, fun t a => more (N.read t (r ▸ a)), l⟩
    · rw [(N'.pairing h (keep h').1).2 (z.trans (keep h').2.symm), z]
      exact N.same _ _ _ h' (z ▸ q)
    · rcases (c t).1 a with a | ⟨rfl, q, a, -⟩
      exacts [⟨more (N.cut t a).1, more (N.cut t a).2⟩, ⟨by rw [update_self]; nofun, more (by rw [a]; nofun)⟩]
  · obtain ⟨b, h, z⟩ := N.right _ _ q
    obtain ⟨e, h⟩ := Option.isSome_iff_exists.1 h
    exact ⟨b, by rw [(keep h).1]; rfl, z.trans (keep h).2.symm⟩
  · obtain ⟨b, x, h, z⟩ := N.left e q
    exact ⟨b, x, (keep h).1, by rwa [(keep h).2]⟩
  · rcases (c t).1 a with a | ⟨rfl, q, a, -⟩
    exacts [⟨more (N.cut t a).1, more (N.cut t a).2⟩, ⟨by rw [update_self]; nofun, more (by rw [a]; nofun)⟩]

/-! ## The game with cut sides as one host -/
variable (hashed) [Fintype K] [Fintype Y] [Inhabited Y] [AddCommGroup K] (party : Fin σ.U → π.Id) (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K)
  (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) (D : Reader π κ σ O RO Z K Y)
abbrev Under (π : Plan) (κ : Capsule K₀) (σ : Slots) (Z K Y : Type) :=
  Origins κ σ (Context π κ σ Z) K × Sides π × (Option Bool × π.H → Option Y)
def beneath : (y : (O ⊕ Public κ σ Z) ⊕ Side π ⊕ Bool × π.H) → Under π κ σ Z K Y →
    Prog O RO (Two (Two RO (Public.Ans κ σ K)) (Two (fun _ => Unit) fun _ => Y) y × Under π κ σ Z K Y)
  | .inl (.inl y), z => .ask y fun r => .ret (r, z)
  | .inl (.inr y), z => (fun r => (r.1, r.2, z.2)) <$> KeyChain.publicSide F₀ w y z.1
  | .inr (.inl s), z => pure ((), z.1, ⟨fun t => z.2.1.cut t ∨ t = s, z.2.1.read, z.2.1.late ∨ z.2.1.read s⟩, z.2.2)
  | .inr (.inr (b, x)), z => (fun r => (r.1, z.1, { z.2.1 with read := fun t => z.2.1.read t ∨ ∃ k ∈ π.root x, t = (k.1, b) }, r.2)) <$>
      lookup z.2.2 (stat z.2.1 b x, x)
theorem beneath_serve (p : Prog ((O ⊕ Public κ σ Z) ⊕ Side π ⊕ Bool × π.H) (Two (Two RO (Public.Ans κ σ K)) (Two (fun _ => Unit) fun _ => Y)) α)
    (z : Under π κ σ Z K Y) : ((p.serve (siding F₀ w) z.1).serve marking z.2.1).serve (keeps fun _ => unif Y) z.2.2 =
      (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$> p.serve (beneath F₀ w) z := by
  induction p using Prog.induction_do generalizing z with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc y f ih =>
    have one : ((siding F₀ w y z.1).serve marking z.2.1).serve (keeps (V := RO) fun _ => unif Y) z.2.2 =
        (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$> beneath F₀ w y z := by
      rcases y with (y | y) | y | ⟨b, x⟩
      · rfl
      · rw [siding, public_serve, serve_map, public_serve, beneath, Functor.map_map, Functor.map_map]
      · rfl
      · simp only [siding, beneath, Prog.serve, marking, Prog.bind_ret_left, Prog.map_eq, Prog.bind_assoc, Prog.bind, keeps_inr]; rfl
    simp only [serve_seq, serve_call, one, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
def judging (y : Outer π κ σ O Z) (v : Holds π κ σ × Under π κ σ Z K Y) : Prog O RO (OuterAns π κ σ RO Z K Y y × Holds π κ σ × Under π κ σ Z K Y) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (judge party y v.1).serve (beneath F₀ w) v.2
def Under.init : Under π κ σ Z K Y := (fun _ => none, ⟨fun _ => False, fun _ => False, False⟩, fun _ => none)
theorem apart_serve [Fintype K₀] [Inhabited K₀] : (apart (judged party F₀ D)).serve (keeps fun _ => unif Y) (fun _ => none) = sample drawAll >>= fun w =>
    (fun r => (r.1 ∧ ¬ r.2.2.2.1.late, r.2.2.2.2)) <$> D.serve (judging party F₀ w) (fun _ => none, .init) := by
  rw [apart, judged, KeyChain.sided, serve_map, serve_seq, serve_sample, bind_map_left, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun w => ?_)
  rw [serve_map, serve_map]
  erw [beneath_serve F₀ w _ .init, serve_map, serve_serve_pair]
  simp only [Functor.map_map]; rfl
theorem lookup_keeps {A : Type} {W : A → Option Y} (x) : Leaves (fun r => ∀ z, W z ≠ none → r.2 z ≠ none) (lookup W x : Prog O RO _) := by
  rcases e : W x with _ | y
  · rw [lookup_none e]; exact fun y z q => by show setAt W x y z ≠ none; rwa [setAt_ne fun c : z = x => q (c ▸ e)]
  · rw [lookup_some e]; exact fun _ => id
theorem clash_stays (y) (v : Holds π κ σ × Under π κ σ Z K Y) (c : Clash hashed v.2.2.2) :
    Leaves (fun r => Clash hashed r.2.2.2.2) (judging (RO := RO) party F₀ w y v) := by
  refine .map _ (Leaves.serve (B := fun z : Under π κ σ Z K Y => Clash hashed z.2.2) _ (fun y z c => ?_) _ _ c)
  rcases y with (y | y) | y | ⟨b, x⟩
  · exact fun _ => c
  · exact .map _ (.of_forall (fun _ => c) _)
  · exact c
  · obtain ⟨u, ⟨a, h⟩, ⟨a', h'⟩, q⟩ := c
    exact .map _ ((lookup_keeps _).mono fun r k => ⟨u, ⟨a, k _ h⟩, ⟨a', k _ h'⟩, q⟩)
theorem spot_le : (world party F₀ w D (bySpot hashed) fun _ => none).Le ((D.serve (judging party F₀ w) (fun _ => none, .init)).bind fun r =>
    .ret (r.1 ∧ ¬ r.2.2.2.1.late ∨ Clash hashed r.2.2.2.2)) := by
  rw [world, gated_serve]
  refine until_end (Lost := fun u : (Holds π κ σ × Prop) × _ => u.1.2) (Won := fun v : Holds π κ σ × Under π κ σ Z K Y => Clash hashed v.2.2.2)
    (φ := fun v => ¬ v.2.2.1.late) (Rel := fun u v => u.1.1 = v.1 ∧ u.2.1 = v.2.1 ∧ Named hashed v.1 v.2.2.1 u.2.2 v.2.2.2) stays
    (clash_stays hashed party F₀ w) ?_ (fun _ _ g _ => g.2.2.late) D
    ⟨rfl, rfl, fun _ _ _ _ => (absurd rfl ·), fun _ _ => (absurd rfl ·), fun _ => (absurd rfl ·), fun _ _ _ => nofun, nofun, nofun, id⟩
  rintro y ⟨⟨T, l⟩, U, E⟩ ⟨_, _, M, W⟩ ⟨rfl, rfl, N⟩
  dsimp only at N
  rcases y with (y | y | ⟨s, a, u, c⟩) | ⟨b, x⟩
  · exact .inr (.ask y fun _ => .ret (.inr ⟨rfl, rfl, rfl, N⟩))
  · simp only [through, gate, ask_through, judging, judge, KeyChain.ask_serve, full, beneath, Functor.map_map]
    exact .inr ((Many.Half.refl _).map fun _ _ e => .inr (e ▸ ⟨rfl, rfl, rfl, N⟩))
  · rw [through_start (ct := fun a => (w.2 a).1) fun _ _ => rfl]
    simp only [judging, judge]
    split_ifs with f
    swap; · exact .inr (.ret (.inr ⟨trivial, rfl, rfl, N⟩))
    show _ ∨ Many.Half _ _ (_ <$> Prog.serve _ (_ <$> ite _ _ _) _)
    split_ifs with q
    · exact .inr (.ret (.inr ⟨trivial, rfl, rfl, N.start f.1 rfl (fun z => z.elim N.late fun z => N.read s z f.1)
        fun t => or_congr_right ⟨fun e => ⟨e, q⟩, And.left⟩⟩))
    · exact .inr (.ret (.inr ⟨trivial, rfl, rfl, N.start f.1 rfl N.late fun t => (or_iff_left fun e => q e.2).symm⟩))
  · unfold through
    rcases gate_cases (RO := RO) (Z := Z) (K := K) (Y := Y) (party := party) (T, l) b x with e | ⟨k, p, r, t, e⟩ <;> rw [e]
    · exact .inl trivial
    have h := spot_of (hashed := hashed) r t
    simp only [ask_through, judging, judge, KeyChain.ask_serve, full, beneath, bySpot, Functor.map_map]
    refine .inr ?_
    rcases q : W (stat M b x, x) with _ | y
    · rcases q' : E (spotOf hashed k.1 p k.2 x) with _ | y'
      · rw [lookup_none q, lookup_none q']
        exact .draw _ fun y => .ret (.inr ⟨rfl, rfl, rfl, ((N.use h q).1 q' y).reads h⟩)
      · rw [lookup_none q, lookup_some q']
        exact fun f f' hf => le_draw _ fun y => hf _ _ (.inl ((N.use h q).2 (by rw [q']; nofun) y))
    · rw [lookup_some q, lookup_some ((N.same _ _ _ h (by rw [q]; nofun)).trans q)]
      exact .ret (.inr ⟨rfl, rfl, rfl, N.reads h⟩)
end MoulinUnaided.Crossed
