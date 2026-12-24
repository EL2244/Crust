import Graupel.Keygen.Program.Proof.Quantum.Streams
import Graupel.Keygen.Program.Proof.Joined
/-! # The real game, the solver against the PRF and the finder of a collision -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Program.QuantumWire
open Classical Common Common.Channels _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.EngineWire
open Graupel.Keygen.Program.Quantum (Relays Plays Fit relays_keeps top Cheap own_of serve_apart calls_up calls_of_le plain_via around_base
  calls_draws)
open Moulin.Engine (Setup Face After Rules Crs Top)
open MoulinUnaided.Joined (Cnt serve_calls via_calls cnt_advance cnt_settle)
open MoulinUnaided.EngineWire.Join (serve_weight)
section
variable {Q G α β σ V : Type} {R : Q → Type} {RG : G → Type} {S : Regs} {o m : Q → Bool} {a : G → Bool} {q d h w w' n n' : ℕ}
  {g : (x : Q) → σ → Prog G RG (R x × σ)} {last : α → σ → Prog G RG β} {ψ : S.Basis → ℂ} {p : Prog Q R α} {t : Tree S Q R α}
theorem calls_or (u : Law.Calls o p n) (u' : Law.Calls m p n') : Law.Calls (fun x => o x || m x) p (n + n') := by
  induction p generalizing n n' with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (u b hb) (u' b hb)
  | ask x f ih =>
    have := u.1; have := u'.1
    have l : (o x || m x).toNat ≤ (o x).toNat + (m x).toNat := by cases o x <;> cases m x <;> simp
    exact ⟨by beta_reduce; omega, fun r => Law.calls_mono (ih r (u.2 r) (u'.2 r)) (by beta_reduce; omega)⟩
/-- A game around a tree, whose answers to the moves that m marks cost w' calls each. -/
theorem live_game (u : Plays o (Law.Plain o · 1) ψ q d h p t) (hm : Law.Calls m p n) (pw : Law.Pointwise o a 1 g)
    (host : ∀ x s, ¬ o x → Law.Calls a (g x s) (w' * (m x).toNat)) (hl : ∀ y s, Law.Calls a (last y s) w) (s) :
    (t.serve g last s).Live a ψ (w' * n + (w + 1 * h)) :=
  live_serve pw hl u.caps (own_of (B := fun _ => True) (fun x s hx _ => Law.spends_of_calls (host x s hx) le_rfl fun _ _ _ => trivial)
    ((u.alike.calls_iff _).1 hm) s trivial)
/-- Code that passes marked calls on keeps their count on live branches. -/
theorem live_relay {enc : (x : Q) → R x → V} {code : (y : G) → RG y → V} (r : Relays o a enc code g)
    (hl : ∀ y s, Law.Calls a (last y s) 0) (ht : t.Caps m (Law.Plain o · 1) q d h) (u : t.Live o ψ n) (s) :
    (t.serve g last s).Live a ψ n := by
  induction t generalizing q d h ψ n s with
  | ret b =>
    have : (after (last b s) (.ret : β → Tree S G RG β)).Live a ψ (0 + n) :=
      live_after ((Law.calls_iff.1 (hl b s)).imp fun _ _ _ => trivial)
    exact this.mono (by omega)
  | draw p f ih => exact fun b hb => ih b (ht b hb) (u b hb) s
  | ask x f ih =>
    rw [← Nat.add_sub_cancel' u.1]
    exact live_after ((Law.calls_iff.1 (r.calls x s)).imp fun y _ _ => (ih y.1 (ht.2 y.1) (u.2 y.1) y.2).mono (Nat.le_add_left ..))
  | act m op f ih => exact fun i hi => ih i (ht.2 i) (u i hi) s
  | layer l f t ih =>
    have v := Live.serve (Live.imp u fun v hv => ih ht.2.2.2 hv s) g s
    rw [serve_every fun x => stays_plain r.pointwise (ht.1 x)] at v
    exact Live.imp (Live.bind_iff.1 v) fun _ y => y
theorem live_first {pre : Prog Q R β} {k : β → Tree S Q R α} (c : Law.Calls o pre n) (u : ∀ y, (k y).Live o ψ n') :
    (after pre k).Live o ψ (n + n') := live_after ((Law.calls_iff.1 c).imp fun y _ _ => (u y).mono (Nat.le_add_left ..))
theorem calls_left {Z : Type} {W : Z → Type} {b : Q ⊕ Z → Bool} (e : ∀ x, b (.inl x) → o x) (u : Law.Calls o p n) :
    Law.Calls b (p.via fun y => (.ask (.inl y) .ret : Prog (Q ⊕ Z) (Two R W) _)) n :=
  via_calls (fun x => by exact ⟨by cases hx : b (.inl x) <;> simp [e x, hx], fun _ => trivial⟩) u
end
variable {G : Setup} {F : Face G} {Γ : Suite G} {α : Type} {K : After F α} {c : F.Q → Bool} {t : Bool} {w q d h M : ℕ}
  (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G)
attribute [local irreducible] Moulin.Engine.crs in
theorem calls_constants {Q : Type} {R : Q → Type} {o : Q → Bool} : Law.Calls o (constants : Prog Q R (Crs G)) 0 :=
  Hop.calls_le (m := 0) calls_draws (fun _ _ _ => trivial) le_rfl
attribute [local irreducible] constants

/-! ## The parties' code -/
theorem parties_base {y : F.Q} (hy : F.outer y) (z) :
    parties ρ s (.base y) z = (fun r => (some r, z)) <$> Coin.call (Top.base y) := by
  rw [parties, Moulin.Engine.answer, if_pos hy]; rfl
theorem cnt_parties (x : Op F) (z) : Cnt (top c t) (parties ρ s x z) (Join.mark (Γ := Γ) c t (.inl x)).toNat := by
  cases x with
  | base x => exact Cnt.map _ (.ite (.map _ (.call le_rfl)) trivial)
  | look => trivial
  | start j t W =>
    refine Cnt.map _ (.ite ((cnt_advance (fun _ _ => rfl) _ _).bind (m := 0) fun r => ?_) trivial)
    cases r
    exacts [cnt_settle (fun _ _ => rfl) _ _ _ _ _, trivial]
  | step i r held v y =>
    refine Law.calls_mono (n := 0) ?_ (Nat.zero_le _)
    show Cnt _ _ 0
    simp only [parties]
    split
    · split
      exacts [.map _ (cnt_settle (fun _ _ => rfl) _ _ _ _ _), trivial]
    · trivial
  | pass i v =>
    simp only [parties, Moulin.Engine.real]
    split
    · refine .ite (.map _ ?_) trivial
      generalize Moulin.Engine.World.entry ρ s _ _ = e
      cases e
      exacts [trivial, .call le_rfl]
    · trivial

/-! ## The solver against the PRF -/
theorem calls_ground (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) (z) : Law.Calls (onBelow (top c t)) (ground ρ s x z) (opMark c t x).toNat := by
  rcases x with (x | x) | x
  · exact Law.calls_map.2 (calls_left (fun _ => id) (cnt_parties ρ s x z.1))
  · refine Law.calls_mono ?_ (Nat.zero_le _)
    cases x with
    | toss x => exact Law.calls_map.2 (serve_calls (c := fun _ => false) (fun _ _ => by exact fun _ _ => trivial) (Prog.Calls.none _ 0).law _)
    | _ => exact Law.calls_map.2 (via_calls (c := fun _ => false) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none _ 0).law)
  · exact fun _ _ => trivial
theorem calls_lines (x : Move F Γ ⊕ Small Γ) (z) : Law.Calls (onBelow (top c t)) (lines Φ ρ L s x z) (2 * (wireMark c t x).toNat) := by
  refine Law.calls_map.2 (serve_weight (c := onBelow (wireMark c t)) (fun y u => ?_)
    (one_mul (wireMark c t x).toNat ▸ (calls_paddingParts Φ (fun _ _ _ _ _ _ => rfl) x _).law) _)
  rcases y with y | y
  exacts [Law.calls_map.2 (serve_calls (calls_ground ρ s) (wiring_le L _ y _).law _), ⟨le_rfl, fun _ => trivial⟩]
variable (K) in
/-- One move of the real game with the streams left open. -/
abbrev wholeHost (x : Move F Γ ⊕ Small Γ) (t : MoulinUnaided.EngineWire.Whole Γ × K.σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lines Φ ρ L s x t.1).serve (atop K) t.2
theorem whole_pointwise (pw : Law.Pointwise c (fun _ => true) 1 K.answer) (out : ∀ y, c y → F.outer y) {a} (ha : ∀ z, a (.inl z)) :
    Law.Pointwise (wireMark c false) a 1 (wholeHost K Φ ρ L s) := fun x t hx => by
  obtain ⟨y, hy, rfl⟩ := wire_of hx
  obtain ⟨f, u, e⟩ := pw y t.2 hy
  have g (z : MoulinUnaided.EngineWire.Held Γ) : ground ρ s (.inl (.inl (.base y))) z = .ask (.inl (Top.base y)) fun r => .ret (some r, z) := by
    rw [ground, parties_base ρ s (out y hy)]; rfl
  have l : lines Φ ρ L s (.inl (.base y)) t.1 = .ask (.inl (Top.base y)) fun r => .ret (some r, t.1) := by
    show _ <$> ((_ <$> ((ground ρ s (.inl (.inl (.base y))) _).bind _)).bind _) = _
    rw [g]; rfl
  refine ⟨some <$> f.via fun y => .ask (.inl y) .ret, (plain_map _).2 (plain_via Sum.inl (fun _ => id) (fun z _ => ha z) u), ?_⟩
  rw [wholeHost, l]
  show _ <$> ((K.answer y t.2).via _ >>= _) = _
  rw [e, via_map, bind_map_left, Functor.map_map]
  exact Law.bind_assoc ..
theorem whole_calls (k : Cheap K c w) (x t) (hx : ¬ wireMark c false x) : Law.Calls (fun _ => true) (wholeHost K Φ ρ L s x t)
    ((2 * w + 5 * G.n) * (wireMark (!c ·) true x).toNat) := by
  have left := serve_apart (a := Sum.isLeft) (g := atop K) (w := w) (fun y u hy => ?_) (zero_of hx 2 ▸ calls_lines (c := c) (t := false) Φ ρ L s x t.1)
    (calls_lines (c := (!c ·)) (t := true) Φ ρ L s x t.1) t.2
  have right := serve_calls (c' := Sum.isRight) (h := atop K) (fun y u => ?_) (streams_lines Φ ρ L s x t.1).law t.2
  · refine Law.calls_map.2 (Law.calls_mono (calls_of_le (fun y _ => by cases y <;> rfl) (calls_or left right)) ?_)
    have : (wireMark (fun _ => false) true x).toNat ≤ (wireMark (!c ·) true x).toNat := by
      rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact le_rfl | exact Nat.zero_le _
    nlinarith [Nat.mul_le_mul_left (5 * G.n) this]
  · rcases y with y | y
    exacts [calls_left (o := fun _ => false) (fun _ => id) (calls_none _), ⟨le_rfl, fun _ => trivial⟩]
  · rcases y with y | y
    exacts [calls_left (fun _ _ => rfl) (k.around y u hy), ⟨Nat.zero_le _, fun _ => trivial⟩]
variable {𝒜 : Caller F Γ α}
theorem plays_toPrf (pw : Law.Pointwise c (fun _ => true) 1 K.answer) (out : ∀ y, c y → F.outer y) (u : 𝒜.Caps (wireMark c false) 1 q d h) :
    Plays (fun _ => false) (Law.Plain Sum.isLeft · 1) 𝒜.start q d 0 (Fixed.wholeGame Φ ρ L K 𝒜.shadow) ((toPrf Φ ρ L K 𝒜).tree ()) :=
  .after (calls_none _) fun s => .after (calls_none _) fun y => Plays.loose (p := 𝒜.shadow (y.1, s)) ⟨.refl _, u.2 _⟩
    (whole_pointwise Φ ρ L s pw out fun _ => rfl) (fun a t => (· = true) <$> (K.last a t.2).via fun y => .ask (.inl y) .ret) _
theorem solves_prf (k : Cheap K c w) (u : 𝒜.Caps (wireMark c false) 1 q d h) (hm : ∀ i, Law.Calls (wireMark (!c ·) true) (𝒜.shadow i) M) :
    Solves (toPrf Φ ρ L K 𝒜) (Fixed.wholeGame Φ ρ L K 𝒜.shadow) Sum.isLeft q d (h + w * (2 * M + 2) + 5 * G.n * M) := by
  have p := plays_toPrf Φ ρ L k.marked k.outer u
  refine ⟨same_of_alike p.alike, ⟨u.1, fun _ => p.caps⟩, fun _ => Tree.Live.mono (live_first calls_constants fun s =>
    live_first (calls_left (fun _ _ => rfl) k.init) fun y => live_game ⟨.refl _, u.2 _⟩ (hm _)
      (whole_pointwise Φ ρ L s k.marked k.outer fun _ => rfl) (whole_calls Φ ρ L s k)
      (fun a t => Law.calls_map.2 (calls_left (fun _ _ => rfl) (k.last a t.2))) _) (le_of_eq (by ring))⟩
omit Φ ρ L s in
theorem keys_pointwise {O H X Y κ : Type} {RO : O → Type} [Fintype κ] [Nonempty κ] (f : κ → X → Y) :
    Law.Pointwise Sum.isLeft (fun _ => true) 1 (underKeys (O := O) (RO := RO) (H := H) f) := by
  rintro (x | x) T hx
  exacts [⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, by cases hx]

/-! ## The finder of a collision -/
theorem below_pointwise (pw : Law.Pointwise c (fun _ => true) 1 K.answer) (out : ∀ y, c y → F.outer y) :
    Law.Pointwise (opMark (Γ := Γ) c false) (onBelow (onBelow fun _ => true)) 1 (belowParts ρ s K) := fun x z hx => by
  obtain ⟨y, hy, rfl⟩ := op_of hx
  obtain ⟨f, u, e⟩ := around_base pw hy (fun r => (some r, z.1.1)) z.1.2
  refine ⟨some <$> toBase (f.via fun y => .ask (.inl y) .ret), (plain_map _).2 (plain_via Sum.inl (fun _ => id) (fun _ => id)
    (plain_via Sum.inl (fun _ => id) (fun _ => id) u)), ?_⟩
  show toBase (_ <$> ((ofCoins (parties ρ s (.base y) z.1.1)).serve K.around z.1.2).via _) = _
  rw [parties_base ρ s (out y hy)]
  erw [e]
  simp only [toBase, via_map, Functor.map_map]
theorem below_calls (k : Cheap K c w) (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) (z) (hx : ¬ opMark c false x) :
    Law.Calls (onBelow (onBelow fun _ => true)) (belowParts ρ s K x z) (w * (opMark (!c ·) true x).toNat) := by
  rcases x with (x | x) | x
  · refine calls_left (fun _ => id) (Law.calls_map.2 (calls_left (fun _ => id) (k.few ⟨?_, cnt_parties ρ s x _⟩ _)))
    exact Law.calls_mono (cnt_parties (Γ := Γ) ρ s x _) (by simpa using hx)
  · refine Law.calls_mono ?_ (Nat.zero_le _)
    cases x with
    | toss x => exact Law.calls_map.2 (via_calls (c := fun _ => false) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (calls_none _))
    | _ => exact calls_left (fun _ => id) (Law.calls_map.2
        (via_calls (c := fun _ => false) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (calls_none _)))
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
variable {A : Asker F Γ α} (u : ∀ i, Plays (wireMark c false) (Fit False (wireMark c false) fun _ _ => 0) 𝒜.start q d h (A i) (𝒜.tree i))
include u
theorem plays_inner (pw : Law.Pointwise c (fun _ => true) 1 K.answer) (out : ∀ y, c y → F.outer y) :
    Plays (fun _ => false) (Law.Plain (onBelow (onBelow fun _ => true)) · 1) 𝒜.start q d 0
      (constants >>= fun s => toBase (K.init.via fun y => .ask (.inl y) .ret) >>= fun y =>
        (Fixed.wiredParts L A (y.1, s)).serve (belowParts ρ s K) ((⟨[], [], 0⟩, y.2), fun _ _ _ => default, .init _) >>= fun r =>
          (· = true) <$> toBase ((K.last r.1 r.2.1.2).via fun y => .ask (.inl y) .ret))
      (after constants fun s => after (toBase (K.init.via fun y => .ask (.inl y) .ret)) fun y => (wired L 𝒜 (y.1, s)).serve
        (belowParts ρ s K) (fun a z => (· = true) <$> toBase ((K.last a z.1.2).via fun y => .ask (.inl y) .ret))
        ((⟨[], [], 0⟩, y.2), fun _ _ _ => default, .init _)) :=
  .after (calls_none _) fun s => .after (calls_none _) fun _ => (plays_wired L u _).plain.loose (below_pointwise ρ s pw out)
    (fun a z => (· = true) <$> toBase ((K.last a z.1.2).via fun y => .ask (.inl y) .ret)) _
theorem plays_opened (pw : Law.Pointwise c (fun _ => true) 1 K.answer) (out : ∀ y, c y → F.outer y) :
    Plays (fun _ => false) (Law.Plain (onBelow fun _ => true) · 1) 𝒜.start q d 0 (Fixed.openParts ρ L K A) (opened ρ L K 𝒜) :=
  (plays_inner ρ L u pw out).loose (relays_keeping (V := Unit) fun _ _ => ()).pointwise (fun a _ => .ret a) _
theorem live_opened (k : Cheap K c w) (hm : ∀ i, Law.Calls (wireMark (!c ·) true) (A i) M) :
    (opened ρ L K 𝒜).Live (onBelow fun _ => true) 𝒜.start (h + w * (2 * M + 2)) := by
  refine live_relay (relays_keeping (V := Unit) fun _ _ => ()) (fun _ _ => by trivial) (plays_inner ρ L u k.marked k.outer).caps
    (Tree.Live.mono (live_first calls_constants fun s => live_first (calls_left (fun _ => id) (calls_left (fun _ => id) k.init)) fun y =>
      live_game (n := 2 * M) (plays_wired L u _).plain ?_ (below_pointwise ρ s k.marked k.outer) (below_calls ρ s k)
        (fun a z => Law.calls_map.2 (calls_left (fun _ => id) (calls_left (fun _ => id) (k.last a _)))) _) (le_of_eq (by ring))) _
  exact Law.calls_map.2 (serve_weight (fun x z => (wiring_le L _ x z).law) (hm _) _)
omit u
theorem plays_toCollision (pw : Law.Pointwise c (fun _ => true) 1 K.answer) (out : ∀ y, c y → F.outer y)
    (u : 𝒜.Caps (wireMark c false) 1 q d h) : Plays (fun _ => false) (Law.Plain (fun _ => true) · 1) 𝒜.start q d 0
      (toHash K (Fixed.openParts ρ L K (drawingParts Φ 𝒜.shadow))) ((toCollision Φ ρ L K 𝒜).tree ()) :=
  (plays_opened (𝒜 := drawing Φ 𝒜) ρ L (plays_drawing Φ (Quantum.plays_caps u _)) pw out).loose
    (relays_keeps (V := Unit) (enc := fun _ _ => ()) (code := fun _ _ => ()) _ fun _ _ => rfl).pointwise (fun _ T => pure (found T)) _
theorem solves_collision (k : Cheap K c w) (u : 𝒜.Caps (wireMark c false) 1 q d h)
    (hm : ∀ i, Law.Calls (wireMark (!c ·) true) (𝒜.shadow i) M) : Solves (toCollision Φ ρ L K 𝒜)
      (toHash K (Fixed.openParts ρ L K (drawingParts Φ 𝒜.shadow))) (fun _ => true) q d (h + w * (2 * M + 2)) := by
  have p := plays_toCollision Φ ρ L k.marked k.outer u
  have v := plays_drawing Φ (Quantum.plays_caps u fun _ _ => 0)
  exact ⟨same_of_alike p.alike, ⟨u.1, fun _ => p.caps⟩, fun _ => live_relay
    (relays_keeps (V := Unit) (enc := fun _ _ => ()) (code := fun _ _ => ()) _ fun _ _ => rfl) (fun _ _ => by trivial)
    (plays_opened (𝒜 := drawing Φ 𝒜) ρ L v k.marked k.outer).caps
    (live_opened (𝒜 := drawing Φ 𝒜) ρ L v k (calls_drawing Φ (fun _ _ _ _ _ _ => rfl) hm)) _⟩
end Graupel.Keygen.Program.QuantumWire
