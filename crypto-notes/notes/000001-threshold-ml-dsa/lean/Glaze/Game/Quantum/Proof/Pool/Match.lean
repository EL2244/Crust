import Glaze.Game.Quantum.Proof.Pool.Seats
/-! # Two desks in step, and the counts behind a desk -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling Paid)
open Sides (Hosts)
open scoped ENNReal
variable {Γ : Setting} {Z Q Q' : Type} {V : Z → Type} {R : Q → Type} {R' : Q' → Type}

/-- The relation J on two desks and their hosts reads the error that is left, a budget and the scene. A step of a pool brings 64 to the budget. -/
structure Match (Qr : ℕ) (H : Hosts R R') (D : Desk Γ V R) (D' : Desk Γ V R') (J : ℝ≥0∞ → ℕ → Scene Γ → D.β × H.σ → D'.β × H.σ' → Prop) : Prop where
  down : ∀ e n m w a a', J e n w a a' → m ≤ n → J e m w a a'
  read : ∀ z e n w b t b' t', J e n w (b, t) (b', t') → H.Twins (fun e t t' => J e n w (b, t) (b', t')) e (D.read b z) t (D'.read b' z) t'
  hash : ∀ z e n w b t b' t', J e n w (b, t) (b', t') → H.Twins (fun e t t' => J e n w (b, t) (b', t')) e (D.hash z) t (D'.hash z) t'
  session : ∀ z e n w b t b' t', J e n w (b, t) (b', t') → H.Twins (fun e t t' => J e n w (b, t) (b', t')) e (D.session z) t (D'.session z) t'
  own : ∀ z e n w b t b' t', J e n w (b, t) (b', t') → H.Twins (fun e t t' => J e n w (b, t) (b', t')) e (D.own z) t (D'.own z) t'
  serve : ∀ x e n w b t b' t', allowed x (w, n) → J e n w (b, t) (b', t') → H.Sim (fun e r r' => r.1.1 = r'.1.1 ∧
    J e (moved x r.1.1 (w, n)).2 (moved x r.1.1 (w, n)).1 (r.1.2, r.2) (r'.1.2, r'.2)) e (D.serve x b) t (D'.serve x b') t'
  accept : ∀ id i p e n w w' b t b' t', w.Opens Qr w' false id i p → J e (n + 64) w (b, t) (b', t') →
    H.Sim (fun e r r' => r.1.1 = r'.1.1 ∧ J e n w' (r.1.2, r.2) (r'.1.2, r'.2)) e (D.accept w' id i p.set p.lines b) t (D'.accept w' id i p.set p.lines b') t'
  opening : ∀ id i p e n w w' b t b' t', w.Opens Qr w' true id i p → J e (n + 64) w (b, t) (b', t') →
    H.Sim (fun e r r' => r.1.1 = r'.1.1 ∧ J e n w' (r.1.2, r.2) (r'.1.2, r'.2)) e (D.opening true w' id i b) t (D'.opening true w' id i b') t'
  hold : ∀ id S cms e n w b t b' t', J e (n + 32) w (b, t) (b', t') → H.Sim (fun e r r' => J e n w r r') e (D.hold 2 id S cms b) t (D'.hold 2 id S cms b') t'
variable {C : Finset (Party Γ.ρ)} {Qa Qs Qr q d h M : ℕ} {𝒜 : Quantal (scheme₂ Γ) V}
section
variable {H : Hosts R R'} {D : Desk Γ V R} {D' : Desk Γ V R'} {J : ℝ≥0∞ → ℕ → Scene Γ → D.β × H.σ → D'.β × H.σ' → Prop}
/-- The relation with the layers above the desks. -/
def Above (Qr : ℕ) (J : ℝ≥0∞ → ℕ → Scene Γ → D.β × H.σ → D'.β × H.σ' → Prop) (e : ℝ≥0∞) (n : ℕ) (a : (Up Γ × CoinSt Γ × D.β) × H.σ)
    (a' : (Up Γ × CoinSt Γ × D'.β) × H.σ') : Prop :=
  a.1.1 = a'.1.1 ∧ a.1.2.1 = a'.1.2.1 ∧ Tidy Qr a.1.1 a.1.2.1 ∧ J e n (scene a.1.1) (a.1.2.2, a.2) (a'.1.2.2, a'.2)
theorem Match.through (m : Match Qr H D D' J) {x : Mid Γ} (h : Passing x) {e n k u c b t b' t'} (l : toll x ≤ n) (l' : k ≤ n - toll x) (tidy : Tidy Qr u c)
    (j : J e n (scene u) (b, t) (b', t')) : H.Sim (fun e r r' => r.1.1 = r'.1.1 ∧ Above Qr J e k (r.1.2, r.2) (r'.1.2, r'.2)) e
      (D.through C Qa Qr x (u, c, b)) t (D'.through C Qa Qr x (u, c, b')) t' := by
  refine .map (((obeys_upper (C := C) (Qa := Qa) h tidy l).serve (J := fun e g => J e g.2 g.1) (fun x e g b t b' t' => m.serve x e g.2 g.1 b t b' t') j).mono ?_)
  rintro e ⟨⟨r, b⟩, t⟩ ⟨⟨r', b'⟩, t'⟩ ⟨rfl, ⟨w, n'⟩, ⟨v₁, rfl, v₃⟩, v⟩
  exact ⟨rfl, rfl, rfl, v₁, m.down _ _ _ _ _ _ v (l'.trans v₃)⟩
theorem Match.middle (m : Match Qr H D D' J) (x e n s t s' t') (l : Hybrid.Count.topCost x ≤ n) (j : Above Qr J e n (s, t) (s', t')) :
    H.Sim (fun e r r' => r.1.1 = r'.1.1 ∧ Above Qr J e (n - Hybrid.Count.topCost x) (r.1.2, r.2) (r'.1.2, r'.2)) e
      (D.middle C Qa Qr x s) t (D'.middle C Qa Qr x s') t' := by
  obtain ⟨u, c, b⟩ := s; obtain ⟨u', c', b'⟩ := s'
  obtain ⟨rfl, rfl, tidy, j⟩ : u = u' ∧ c = c' ∧ Tidy Qr u c ∧ J e n (scene u) (b, t) (b', t') := j
  have stay {e t t'} (j : J e n (scene u) (b, t) (b', t')) : Above Qr J e (n - Hybrid.Count.topCost x) ((u, c, b), t) ((u, c, b'), t') :=
    ⟨rfl, rfl, tidy, m.down _ _ _ _ _ _ j (Nat.sub_le ..)⟩
  rcases x with x | y
  swap; · exact .map ((m.hash y _ _ _ _ _ _ _ j).sim.mono fun _ _ _ v => ⟨v.1, stay v.2⟩)
  have pass (h : Passing x) (l' : toll x ≤ Hybrid.Count.topCost (.inl x)) :=
    m.through (C := C) (Qa := Qa) h (l'.trans l) (Nat.sub_le_sub_left l' _) tidy j
  cases x with
  | ora z => exact .map ((m.session z _ _ _ _ _ _ _ j).sim.mono fun _ _ _ v => ⟨v.1, stay v.2⟩)
  | ora₂ z => exact .map ((m.read z _ _ _ _ _ _ _ j).sim.mono fun _ _ _ v => ⟨v.1, stay v.2⟩)
  | pool i tr id x =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 64 := Nat.exists_eq_add_of_le' l
    simp only [Desk.middle]
    rcases seat : u.seats i id with _ | p
    · exact .pure ⟨rfl, stay j⟩
    cases x <;> simp only [Option.elim_some] <;> (try split_ifs with k) <;> try exact .pure ⟨rfl, stay j⟩
    · obtain ⟨v, w⟩ := opens_second tidy tr seat k.2.1 k.2.2
      exact .map ((m.accept _ _ _ _ _ _ _ _ _ _ _ w j).mono fun _ _ _ x => ⟨congrArg (fun y => some (Said₂.secret y)) x.1, rfl, rfl, v, x.2⟩)
    · exact pass trivial (show 1 ≤ 64 by decide)
    · obtain ⟨v, w⟩ := opens_fourth tidy tr _ seat k.2
      exact .map ((m.opening _ _ _ _ _ _ _ _ _ _ _ w j).mono fun _ _ _ x => ⟨congrArg (fun y => some (Said₂.secret y)) x.1, rfl, rfl, v, x.2⟩)
    · exact pass trivial (show 1 ≤ 64 by decide)
    · exact (m.hold _ _ _ _ (n + 32) _ _ _ _ _ j).bind fun _ _ _ _ _ v => 
        m.through (x := .pool i tr id (.pool6 _ _)) trivial (show 1 ≤ n + 32 by omega) (show n + 64 - 64 ≤ n + 32 - 1 by omega) tidy v
    · exact pass trivial (show 1 ≤ 64 by decide)
  | ask i sent x => exact pass trivial (by cases x <;> simp [toll, Hybrid.Count.topCost, Hybrid.cost])
  | _ => exact pass trivial (Nat.zero_le _)
end
/-- What a world does at an oracle call. -/
def Desk.routine (D : Desk Γ V R) (b : D.β) : (x : Move (scheme₂ Γ) ⊕ Z) → On Γ R (Two Move.Reply V x)
  | .inl (.oracle (.inl y)) => D.hash y
  | .inl (.oracle (.inr (.inl z))) => D.session z
  | .inl (.oracle (.inr (.inr z))) => D.read b z
  | .inl (.step ..) | .inl (.corrupt _) | .inl (.ideal ..) => pure none
  | .inr z => D.own z
theorem Desk.host_call (D : Desk Γ V R) (start fin u x s) (hx : isCall x) :
    (D.world C Qa Qs Qr start fin u).host x s = (·, s) <$> D.routine s.2.2.2 x := by
  rcases x with ((y | z | z) | _ | _ | _) | z <;> try cases hx
  all_goals simp only [Desk.world, calling, Hybrid.oracles, Hybrid.mid, Hybrid.hash, Common.serve_map, serve_call, Desk.middle, Functor.map_map, Desk.routine] <;> rfl
/-- Desks in step give chances in step. -/
theorem Match.le {H : Hosts R R'} {D : Desk Γ V R} {D' : Desk Γ V R'} {J} (m : Match Qr H D D' J) (row : Γ.ρ ∈ rows) (cnt : 𝒜.Counts q d h M)
    {fin fin'} (last : ∀ a e n w b t b' t', J e n w (b, t) (b', t') → fin a b → fin' a b') {e b t b' t'} (j : J e (2 ^ 10 * M) (scene {}) (b, t) (b', t')) (u) :
    D.odds C Qa Qs Qr b fin u 𝒜 H.host t ≤ D'.odds C Qa Qs Qr b' fin' u 𝒜 H.host' t' + e := by
  obtain ⟨hN, hK⟩ := Hybrid.Count.rows_le row
  refine Sides.Along.tree mark₂ (a := isCall) (F := D.world C Qa Qs Qr b fin u) (F' := D'.world C Qa Qs Qr b' fin' u) (E := id) (E' := id)
    (J := fun e n a a' => a.1.1 = a'.1.1 ∧ Above Qr J e (2 ^ 10 * n) (a.1.2, a.2) (a'.1.2, a'.2)) ⟨fun x s s' hx => ?_, ?_, ?_⟩ _
    (cnt.1.2 _) (cnt.2 _) ⟨rfl, rfl, rfl, tidy_start, j⟩ _ _
  · refine ⟨_, _, D.host_call _ _ _ x s hx, D'.host_call _ _ _ x s' hx, fun e n t t' j => ?_⟩
    have up {β : Type} {f : On Γ R β} {f' : On Γ R' β} (h : H.Twins (fun e t t' => J e (2 ^ 10 * n) (scene s.2.1) (s.2.2.2, t) (s'.2.2.2, t')) e f t f' t') :
        H.Twins (fun e t t' => s.1 = s'.1 ∧ Above Qr J e (2 ^ 10 * n) (s.2, t) (s'.2, t')) e f t f' t' :=
      h.imp (.imp_right fun _ => j) fun ⟨g, g', a, a', v⟩ => ⟨g, g', a, a', v.mono fun _ _ _ w => ⟨w.1, j.1, j.2.1, j.2.2.1, j.2.2.2.1, w.2⟩⟩
    rcases x with ((y | z | z) | _ | _ | _) | z <;> try cases hx
    exacts [up (m.hash _ _ _ _ _ _ _ _ j.2.2.2.2), up (m.session _ _ _ _ _ _ _ _ j.2.2.2.2), up (m.read _ _ _ _ _ _ _ _ j.2.2.2.2),
      up (m.own _ _ _ _ _ _ _ _ j.2.2.2.2)]
  · rintro (x | z) e n ⟨g, s⟩ t ⟨g', s'⟩ t' hx ⟨rfl, j⟩
    swap; · exact absurd rfl hx
    have paid := Hybrid.Count.calling_paid C hN hK Qa Qs Qr u.key x g
    rw [if_neg (show ¬ x.isOracle from hx)] at paid
    refine .map (((Sides.obeys_paid paid (show 2 ^ 10 ≤ 2 ^ 10 * (n + 1) by omega)).serve (J := Above Qr J) m.middle j).mono ?_)
    rintro e ⟨⟨r, s⟩, t⟩ ⟨⟨r', s'⟩, t'⟩ ⟨rfl, k, l, v⟩
    exact ⟨rfl, rfl, v.1, v.2.1, v.2.2.1, m.down _ _ _ _ _ _ v.2.2.2 (by omega)⟩
  · rintro f e n ⟨g, s⟩ t ⟨g', s'⟩ t' ⟨rfl, j⟩
    have paid : Paid Hybrid.Count.topCost (((model₂ Γ Qa Qs Qr).unapproved 0 f ⟨g.1, fun i => (dealt u.key u.2.1 0 i, fun _ => none), {}⟩).via Hybrid.oracles) 0 :=
      Hybrid.Count.via Hybrid.Count.oracles_paid (Hybrid.Count.rest (Hybrid.Count.rest (Hybrid.Count.accepted (a := 0) (fun _ => Hybrid.Count.one _ le_rfl) ..)
        fun _ => trivial) fun _ => trivial)
    exact .map (((Sides.obeys_paid paid (Nat.zero_le _)).serve (J := Above Qr J) m.middle j).mono fun _ _ _ v w => last _ _ _ _ _ _ _ _ j.2.2.2 (v.1 ▸ w))

/-- Oracle calls are slots, and the calls that m marks keep within the prices of the bureau. -/
structure Desk.Priced (D : Desk Γ V R) (o : Q → Bool) (m : Call (Cell₂ Γ) (Label Γ × Dig) Q → Bool) (a b c : ℕ) : Prop where
  slots : (∀ s z, Slot o 1 (D.read s z)) ∧ (∀ z, Slot o 1 (D.hash z)) ∧ (∀ z, Slot o 1 (D.session z)) ∧ ∀ z, Slot o 1 (D.own z)
  serve : ∀ x s, Law.Calls m (D.serve x s) (Tally.baseCost (fun _ => c) a c x)
  read : ∀ s z, Law.Calls m (D.read s z) (Tally.readCost a c z)
  hash : ∀ z, Law.Calls m (D.hash z) c
  session : ∀ z, Law.Calls m (D.session z) c
  hold : ∀ k id S cms s, Law.Calls m (D.hold k id S cms s) (20 * b)
  opening : ∀ k w id i s, Law.Calls m (D.opening k w id i s) 0
theorem Desk.Priced.answers {D : Desk Γ V R} {o m a b c} (p : D.Priced o m a b c) (start fin u) :
    (D.world C Qa Qs Qr start fin u).Answers isCall o 1 := fun x s hx => by
  refine ⟨_, ?_, D.host_call _ _ _ x s hx⟩
  rcases x with ((y | z | z) | _ | _ | _) | z <;> try cases hx
  exacts [p.slots.2.1 _, p.slots.2.2.1 _, p.slots.1 _ _, p.slots.2.2.2 _]
theorem paid_of {β : Type} {m : Q → Bool} {p : Prog Q R β} {n : ℕ} (h : Law.Calls m p n) : Paid (fun y => (m y).toNat) p n := by
  induction p generalizing n with
  | ret => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
open Tally Hybrid.Count in
theorem Desk.Priced.middle {D : Desk Γ V R} {o m a b c} (p : D.Priced o m a b c) (hN : Γ.ρ.N ≤ 20) (x) (s : Up Γ × CoinSt Γ × D.β)
    (h : Seats c s.1 ∧ Few c s.2.1) : Both (fun y => (m y).toNat) (D.middle C Qa Qr x s) (Tally.topCost a b c x) fun r => Seats c r.2.1 ∧ Few c r.2.2.1 := by
  have pass (x) {s : Up Γ × CoinSt Γ × D.β} (h : Seats c s.1 ∧ Few c s.2.1) : Both (fun y => (m y).toNat) (D.through C Qa Qr x s) (midCost a 0 c x)
      fun r => Seats c r.2.1 ∧ Few c r.2.2.1 :=
    .map ((Both.serve (J := fun _ => True) (fun x s _ => anyway (paid_of (p.serve x s)) fun _ => trivial) (both_upper hN x h.1 h.2) trivial).imp fun _ e => e.1)
  rcases x with x | y
  swap
  · exact .map (anyway (paid_of (p.hash _)) fun _ => h)
  cases x with
  | ora z => exact .map (anyway (paid_of (p.session _)) fun _ => h)
  | ora₂ z => exact .map (anyway (paid_of (p.read ..)) fun _ => h)
  | pool i tr id x =>
    rw [Desk.middle]
    rcases e : s.1.seats i id with _ | t
    · exact ⟨trivial, h⟩
    rw [Option.elim_some]
    cases x <;> dsimp only <;> try split
    case pool2.isTrue =>
      refine .map (anyway (seq (20 * b) (20 * b) ?_ (paid_of (p.hold ..)) fun _ => rest (paid_of (p.hold ..)) fun _ => paid_of (p.opening ..)) fun _ =>
        ⟨h.1.sit rfl (h.1.imp_right fun h => h _ _ t e), h.2⟩)
      simp only [Tally.topCost, Sum.elim_inl, midCost, poolCost]; omega
    case pool4.isTrue => exact .map (anyway ((paid_of (p.opening ..)).mono (Nat.zero_le _)) fun _ => ⟨h.1.sit rfl (h.1.imp_right fun h => h _ _ t e), h.2⟩)
    case pool6.isTrue =>
      refine .mono ((anyway (paid_of (p.hold ..)) fun _ => trivial).bind fun t _ => pass _ (s := (s.1, s.2.1, t)) h) ?_
      simp only [Tally.topCost, Sum.elim_inl, midCost, poolCost]; omega
    case pool3.isTrue | pool5.isTrue | pool7.isTrue =>
      refine (pass _ h).mono ?_
      simp only [Tally.topCost, Sum.elim_inl, midCost, poolCost]; omega
    all_goals exact ⟨trivial, h⟩
  | _ => exact pass _ h
open Tally Hybrid.Count in
theorem Desk.Priced.caps {D : Desk Γ V R} {o m a b c} (p : D.Priced o m a b c) (row : Γ.ρ ∈ rows) (cnt : 𝒜.Counts q d h M) (start fin u i) :
    ((D.world C Qa Qs Qr start fin u).player 𝒜 i).Caps m (Slot o 1) q d (h + (2 ^ 6 * a + 2 ^ 6 * b + 2 ^ 21 * c) * (M + 1)) := by
  obtain ⟨hN, hK⟩ := rows_le row
  refine caps_of_skel (caps_serve _ (cnt.1.2 i) (fun f s hf => Extract.slot_front (p.answers start fin u) hf s) _) ?_
  rw [Extract.Front.player, skel_served]
  refine calls (c := fun y => (m y).toNat) (fun _ => rfl) (Both.mono (P := fun _ => True) ((Both.serve (J := fun s => Seats c s.2.1 ∧ Few c s.2.2.1)
    (fun x s hs => ?_) (anyway (two 1 (2 ^ 6 * a + 2 ^ 6 * b + 2 ^ 21 * c) (cnt.1.2 i).skel (cnt.2 i)) fun _ => trivial)
    ⟨.inr fun _ _ _ e => (Option.some_ne_none _ e.symm).elim, .inr fun _ _ e => (Option.some_ne_none _ e.symm).elim⟩).bind (n := 4 * c) fun r e =>
      anyway (map (Both.serve (p.middle hN) (anyway (paid_verdict ..) fun _ => trivial) e.2).1) fun _ => trivial) (by ring_nf; omega)).1
  split_ifs with hx
  · obtain ⟨f, hf, e⟩ := p.answers (C := C) (Qa := Qa) (Qs := Qs) (Qr := Qr) start fin u x s hx
    rw [e]
    refine .map (anyway ?_ fun _ => hs)
    rcases hf with ⟨y, g, rfl⟩ | ⟨g, hg, rfl⟩
    · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    · cases g with
      | ret => trivial
      | draw => exact hg.elim
      | ask y k => exact ⟨Bool.toNat_le _, fun r => by have := hg.2.2 r; cases e : k r <;> simp_all [Law.Plain, Extract.lift, Prog.via, Prog.bind, Paid]⟩
  · rcases x with x | z
    · exact .map ((Both.serve (p.middle hN) (anyway (paid_calling hN hK _ x _ hx) fun _ => trivial) hs).imp fun r e => e.2)
    · exact absurd rfl hx
/-- The adversary, the worlds around a desk and the database, as one adversary that gets the set-up. -/
def Desk.whole (D : Desk Γ V R) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (start : Setup Γ → D.β) (fin : Prop → D.β → Prop) (𝒜 : Quantal (scheme₂ Γ) V) :
    Attacker (Setup Γ) Q R Prop :=
  ⟨Extract.regs 𝒜.S (Cell₂ Γ) Dig, Extract.empty 𝒜.start, fun u => Extract.compress mark₂ ((D.world C Qa Qs Qr (start u) fin u).player 𝒜 (handed C u)) ∅⟩
theorem Desk.Priced.whole {D : Desk Γ V R} {o} (p : D.Priced o (fun | .other x => o x | _ => false) 0 0 1) (row : Γ.ρ ∈ rows) (cnt : 𝒜.Counts q d h M)
    (start fin) : (D.whole C Qa Qs Qr start fin 𝒜).Caps o 1 q d (poolReads h M) := by
  unfold Desk.whole Attacker.Caps Attacker.Meets; dsimp only
  exact ⟨(Extract.mass_empty _).trans cnt.1.1, fun u => Extract.caps_compress mark₂ ∅
    (Extract.caps_mark ((p.caps row cnt (start u) fin u _).mono (n' := poolReads h M) (fun _ => id) le_rfl le_rfl (by unfold poolReads; omega))
      (fun x => by cases x <;> rfl) rfl)⟩
theorem Desk.odds_whole (D : Desk Γ V R) (start fin u) {σ : Type} (host : (x : Q) → σ → PMF (R x × σ)) (t : σ) :
    Common.mean (lawWith host ((D.whole C Qa Qs Qr start fin 𝒜).shadow u) t) (fun r => ind r.1) = D.odds C Qa Qs Qr (start u) fin u 𝒜 host t := by
  unfold Desk.odds; rw [played_start]; unfold Desk.whole Attacker.shadow Extract.simulated; dsimp only

end Glaze.Game.Quantum.Pool.Seeds
