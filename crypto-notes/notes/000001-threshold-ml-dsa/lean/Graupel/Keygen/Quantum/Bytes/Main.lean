import Graupel.Keygen.Quantum.Bytes.Statement
import Graupel.Keygen.Links.Bytes.Main
import Graupel.Keygen.Quantum.Main
import Graupel.Keygen.Quantum.Joins.Proof.Layers.Top
/-! # The running digest on bytes, for later games and for quantum calls: the theorems -/
noncomputable section
namespace Graupel.Keygen.Quantum.Bytes
open Classical Function Common Common.Channels Whole Links Links.Bytes
open MoulinUnaided MoulinUnaided.EngineWire

section
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {B : Type}
  {W : Writing J.late.Name (J.late.Past ⊕ Links.Part) B} {H : B ⊕ Digest × B → Digest} {O O' : Type} {RO : O → Type} {RO' : O' → Type}
theorem finder_le (bytes : W.Takes J.late.hash H) (E : Env O RO) (p : Prog (O ⊕ Option Bool × J.Plain) (Two RO fun _ => Broad) Prop) :
    let q := Crossed.toClash (π := J.plan) J.flat p (.inr (0, 0, .stored J.late.neN.default))
    Common.collision E (fun y => pure (J.hash y)) ((fun x => if h : ∃ y : _ × _, Hashes J y.1 x.1 ∧ Hashes J y.2 x.2 ∧ y.1 ≠ y.2 ∧ J.hash y.1 = J.hash y.2
      then h.choose else (.inr closingReply, .inr closingReply)) <$> q) ≤
    onBytes E W H (served <$> q) + E.Pr ((fun x => Links.Bytes.Moves x.1 ∨ Links.Bytes.Moves x.2) <$> q) := by
  refine le_trans ?_ (add_le_add_left (met_le bytes _) _)
  rw [Join.collision_eq, Crossed.toClash]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  simp only [bind_pure_comp]
  refine Env.pr_le_add_of_imp _ _ fun r _ u => or_iff_not_imp_right.2 fun calm => ?_
  unfold served
  split_ifs at u calm ⊢ with some pair pair
  · obtain ⟨h, h', a, b, c⟩ := clash some.choose_spec.2.2.1 some.choose_spec.2.2.2 (calm ∘ .inl) (calm ∘ .inr)
    exact ⟨(h, h'), ⟨some.choose_spec.2.2.1, .inl a⟩, ⟨some.choose_spec.2.2.1, .inr b⟩, c⟩
  · exact (u.1 rfl).elim
  · obtain ⟨y, ⟨_, rfl, _, m, e⟩, ⟨_, rfl, _, m', e'⟩, ne, -⟩ := pair
    obtain rfl := List.mem_singleton.1 m
    obtain rfl := List.mem_singleton.1 m'
    exact (ne (e.trans e'.symm)).elim
  · exact (u.1 rfl).elim
theorem terms_ge (bytes : W.Takes J.late.hash H) (Φ : Rooted J.late) (M : ℕ) (E : Env O RO) (E' : Env O' RO') (Y : Drawer J.late RO)
    (p : Prog (O' ⊕ Option Bool × J.Plain) (Two RO' fun _ => Broad) Prop) (x x' : ℝ) : rootTerms Φ Y E M + x + x' +
      Common.collision E' (fun y => pure (J.hash y)) ((fun x => if h : ∃ y : _ × _, Hashes J y.1 x.1 ∧ Hashes J y.2 x.2 ∧ y.1 ≠ y.2 ∧ J.hash y.1 = J.hash y.2
        then h.choose else (.inr closingReply, .inr closingReply)) <$> Crossed.toClash (π := J.plan) J.flat p (.inr (0, 0, .stored J.late.neN.default))) ≤
    terms W H Φ M E E' Y p (x + x') := by
  have a := hash_le (E := E) bytes Y.reader
  have b := finder_le bytes E' p
  unfold rootTerms terms
  dsimp only at b ⊢
  linarith
theorem walking : Is (walker W H) (fun (X : Unit → Reader J.late J.late.Name J.late.Hist RO Prop) _ => found W H <$> met (X ())) Sum.isLeft
    (fun _ => true) 0 0 0 := by
  refine (Is.behind ?_ ?_ ?_).congr fun _ _ => by rw [met, Functor.map_map]
  all_goals rintro (y | y) T hx
  exacts [Keys.passed rfl, (by cases hx), absurd rfl hx, Keys.stored .., absurd rfl hx, Keys.stored ..]
end

theorem under : Terms := fun T N C R J B W H Φ loads Q L n K₀ κ σ _ _ _ party G bytes M =>
  ⟨fun _ _ => ⟨fun A => (terms_ge bytes ..).trans_eq (by unfold terms byteTerms clashes served; dsimp only; ring), fun _ => terms_ge bytes ..⟩,
    fun _ _ _ => terms_ge bytes .., fun _ _ _ _ _ => terms_ge bytes .., fun _ _ _ _ _ _ => terms_ge bytes ..⟩
theorem holds {b} (u : Claim.Holds b) : Holds b := fun T N C R J B W H Φ loads Q L n K₀ κ σ _ _ _ party G bytes E F A q d h M ε a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ =>
  (u T N C R J loads E F Q L n K₀ κ σ party G Φ A q d h M ε a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈).trans
    (add_le_add_left (add_le_add_left (((under T N C R J B W H Φ loads Q L n K₀ κ σ party G bytes M).1 E F).2 A) _) _)
theorem secure : Secure := ⟨holds Main.secure, fun x hx y hy => holds (Main.from_standard x hx y hy)⟩
theorem carries : Carries := fun T N C R J B W H Φ loads Q L n K₀ κ σ _ _ _ party G bytes O α RO F ρ _ u A q d h M a₁ a₂ a₃ a₄ a₅ =>
  (u Q L n K₀ κ σ party G Φ A q d h M a₁ a₂ a₃ a₄ a₅).trans
    (add_le_add_left (add_le_add_left ((under T N C R J B W H Φ loads Q L n K₀ κ σ party G bytes M).2.2.2 O α RO F ρ A) _) _)
set_option maxRecDepth 8000 in
attribute [local irreducible] Is Joins.Codes Joins.Pays Layer.comp Game.reading Quantum.Solvers.reading Game.real Quantum.Solvers.real Joins.reading
  Joins.Layers.reading Joins.real Joins.Layers.real Drawer.reader Crossed.judged Crossed.apart Crossed.toClash Quantum.Solvers.toClash walker Links.Bytes.met found in
theorem solvers : Solvers := by
  intro T N C R J B W H Φ loads Q L n K₀ κ σ _ _ _ party G _
  refine ⟨fun E F => ⟨?_, ?_⟩, fun O α RO F ρ a k l => ⟨?_, ?_⟩⟩
  · exact (((Game.is_real (loads := loads) (F := F) (Q := Q) L n party G).comp Keys.reader).comp walking).mono le_rfl (by omega) (by omega)
  · simp only [Functor.map_map]
    refine ((Game.is_reading (J := J) (loads := loads) (F := F) (Q := Q) L n).comp
      (Keys.clashing Sum.isLeft party (OnKem.half party G) J.flat _ _)).mono le_rfl ?_ ?_ <;> omega
  · exact ((((Joins.pays_real (loads := loads) (Q := Q) (k := k) (l := l) L n party G a).then Keys.reader).then walking).mono (by omega) (by omega)).codes
  · simp only [Functor.map_map]
    refine (((Joins.pays_reading (loads := loads) (Q := Q) (k := k) (l := l) L n a).then
      (Keys.clashing Sum.isLeft party (OnKem.half party G) J.flat _ _)).mono ?_ ?_).codes <;> omega
set_option exponentiation.threshold 600 in
theorem skips : Met := fun T N C R => by
  have card : Nat.card Moulin.Engine.Piece = Nat.card Digest := by
    rw [Nat.card_zmod, Nat.card_fun, Nat.card_fin, Nat.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
    unfold Moulin.Engine.pieces; rfl
  obtain ⟨e⟩ := Finite.card_eq.1 card
  intro G Reply
  let put (ns : Moulin.Engine.Party G → ℕ ⊕ ℕ) : Reply → Reply := Sum.map (fun r => { r with nonces := ns, handle := 0 }) id
  let roster (ns : Moulin.Engine.Party G → ℕ ⊕ ℕ) : Name G ⊕ Reply := .inr (put ns (.inl closingReply))
  have again (a b c) : put a (put b c) = put a c := by cases c <;> rfl
  let f : Format (Name G) Reply (Name G ⊕ Reply) :=
    { opening := .inl, roster s := roster s.2, part c := .inr (put (fun _ => .inr 0) c)
      lists := Sum.elim (fun r => if ∃ j k, r.nonces j = .inl k then some (roster r.nonces) else none) fun _ => none
      Named _ := True
      Form s k c := if k = 0 then (∃ j k, s.2 j = .inl k) ∧ c.isLeft ∧ put s.2 c = c else put (fun _ => .inr 0) c = c
      name _ _ _ _ := Sum.inl.inj
      reply s k c c' a b u := by
        have u := Sum.inr.inj u
        split_ifs at a b
        · rw [← a.2.2, ← b.2.2, ← again s.2 _ c, u, again]
        · rw [← a, ← b, u]
      first s c a := by
        obtain ⟨h, left, a⟩ := (if_pos rfl).mp a
        rcases c with r | _
        · have : s.2 = r.nonces := congrArg Moulin.Engine.Common.nonces (Sum.inl.inj a)
          rw [this] at h ⊢
          exact if_pos h
        · cases left
      later s k c a := by
        replace a := (if_neg k.succ_ne_zero).mp a
        rcases c with r | _
        · have : (fun _ => .inr 0) = r.nonces := congrArg Moulin.Engine.Common.nonces (Sum.inl.inj a)
          exact if_neg fun ⟨j, k, h⟩ => by rw [← this] at h; cases h
        · rfl }
  refine ⟨f, fun _ => trivial, fun s r l h u => ?_, fun H => ?_⟩
  · induction l with
    | nil => exact ⟨show _ ∧ _ ∧ _ from ⟨h, rfl, rfl⟩, trivial⟩
    | cons c l ih =>
      refine ⟨(if_neg (by simp)).mpr ?_, ih fun r m => u r (List.mem_cons_of_mem _ m)⟩
      rcases c with c | _
      · obtain ⟨a, b⟩ := u c List.mem_cons_self
        exact congrArg Sum.inl (by rw [← a, ← b])
      · rfl
  let J : Links.Joint G := ⟨Moulin.Engine.Piece, .refl _, e, Sum.elim (fun y => e.symm (f.hash H (y.map id (Prod.map e id)))) 0, fun _ _ => (default, 0), 0, 0, 0⟩
  have bytes : J.late.hash = f.hash H := funext fun y => by
    refine (e.apply_symm_apply _).trans (congrArg (f.hash H) ?_)
    rcases y with y | ⟨d, c⟩
    exacts [rfl, congrArg (fun d => Sum.inr (d, c)) (e.apply_symm_apply d)]
  refine ⟨J, bytes, fun d r => ?_⟩
  intro y
  rw [bytes]
  simp [y, Format.hash, f, put]
end Graupel.Keygen.Quantum.Bytes
