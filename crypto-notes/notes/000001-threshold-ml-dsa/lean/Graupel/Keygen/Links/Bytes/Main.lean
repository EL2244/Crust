import Graupel.Keygen.Links.Bytes.Statement
import Graupel.Keygen.Links.Own.Main
/-! # The running digest on bytes: the theorems -/
noncomputable section
namespace Graupel.Keygen.Links.Bytes
open Classical Function Common Common.Channels Whole
open MoulinUnaided MoulinUnaided.EngineWire

theorem walks : Walks := fun _ _ _ _ W _ H x x' takes a b ne same =>
  parting_clash H _ _ _ _ (fun e => ne (W.fixes x x' a b e)) ((takes x a).symm.trans (same.trans (takes x' b)))
theorem shaped {S C B : Type} (f : Format S C B) (s : S) : ∀ l l', f.Shaped s l → f.Shaped s l' → l.map f.part = l'.map f.part → l = l'
  | [], [], _, _, _ => rfl
  | c :: l, c' :: l', a, b, e => by
    obtain rfl := shaped f s l l' a.2 b.2 (List.cons.inj e).2
    rw [f.reply _ _ _ _ a.1 b.1 (List.cons.inj e).1]
theorem specified : Specified := fun S C B f => by
  refine ⟨⟨fun x => (f.opening x.1, if x.2 = [] then [] else x.2.map f.part ++ [f.roster x.1]), fun x => f.Named x.1 ∧ f.Shaped x.1 x.2, ?_⟩,
    fun _ _ => ⟨.rfl, rfl⟩, ?_⟩
  · rintro ⟨s, l⟩ ⟨s', l'⟩ a b e
    obtain rfl := f.name _ _ a.1 b.1 (Prod.mk.inj e).1
    have e := (Prod.mk.inj e).2
    split_ifs at e with u v v
    · rw [show l = [] from u, show l' = [] from v]
    · simp at e
    · simp at e
    · rw [shaped f s l l' a.2 b.2 (List.append_cancel_right e)]
  · rintro D H ⟨s, l⟩ ⟨-, a⟩
    dsimp only at a ⊢
    induction l with
    | nil => rfl
    | cons c l ih =>
      have ih := ih a.2
      cases l with
      | nil => simp [Channels.chain, Format.hash, f.first s c a.1]
      | cons c' l =>
        rw [if_neg (List.cons_ne_nil _ _)] at ih ⊢
        rw [Channels.chain, ih, Format.hash, f.later s _ c a.1]
        rfl
theorem needed : Needed := by
  let H : ℕ ⊕ ℕ × ℕ → ℕ := Encodable.encode
  refine ⟨⟨fun x => (0, x.2.map fun _ => 0), fun x => x.2 = [true] ∨ x.2 = [false, true], ?_⟩,
    Sum.elim (fun _ => H (.inl 0)) fun x => H (.inr (x.1, 0)), H, ?_, Encodable.encode_injective, .inl rfl, .inr rfl, rfl⟩
  · rintro ⟨_, _⟩ ⟨_, _⟩ (a | a) (b | b) e <;> cases a <;> cases b <;> first | rfl | cases e
  · rintro ⟨_, _⟩ (a | a) <;> cases a <;> rfl

section
variable {Λ : Tools} {O B α : Type} {RO : O → Type} {E : Env O RO} {W : Writing Λ.Name (Λ.Past ⊕ Part) B} {H : B ⊕ Digest × B → Digest}
/-- Two histories that were met with one digest cost onBytes. -/
theorem met_le (bytes : W.Takes Λ.hash H) (p : Prog O RO (Λ.Hist → Prop)) :
    E.Pr ((fun Met => ∃ p : _ × _, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ Λ.digest p.1 = Λ.digest p.2) <$> p) ≤ onBytes E W H p := by
  rw [onBytes, Join.collision_eq, Functor.map_map]
  refine Env.pr_le_add_of_imp _ _ fun Met _ clash => or_iff_not_imp_right.2 fun odd => ?_
  obtain ⟨a, b, ne, same⟩ := clash.choose_spec
  rw [found, dif_pos clash]
  exact walks _ _ _ _ W _ H _ _ bytes (by_contra fun n => odd ⟨_, a, n⟩) (by_contra fun n => odd ⟨_, b, n⟩) ne same
/-- A solver that names one input twice unless two such histories were met. -/
theorem parting_le (bytes : W.Takes Λ.hash H) (p : Prog O RO (Λ.Hist → Prop)) : Common.collision E (fun y => pure (Λ.hash y))
    ((fun Met => if e : ∃ p : _ × _, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ Λ.digest p.1 = Λ.digest p.2 then
      parting Λ.hash e.choose.1.1 e.choose.2.1 e.choose.1.2 e.choose.2.2 else (.inl default, .inl default)) <$> p) ≤ onBytes E W H p := by
  rw [Join.collision_eq, Functor.map_map]
  exact (Env.pr_mono_map _ _ fun Met _ u => by_contra fun n => u.1 (by simp only [dif_neg n])).trans (met_le bytes p)
theorem hash_le (bytes : W.Takes Λ.hash H) (X : Reader Λ Λ.Name Λ.Hist RO Prop) :
    Common.collision E (fun y => pure (Λ.hash y)) (toHash X) ≤ onBytes E W H (met X) := by
  refine le_of_eq_of_le (congrArg _ ?_) (parting_le bytes (met X))
  rw [met, Functor.map_map, ← bind_pure_comp]
  rfl
end

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {B : Type}
  {W : Writing J.late.Name (J.late.Past ⊕ Part) B} {H : B ⊕ Digest × B → Digest}
theorem digest_early (s l) : J.late.digest (s, List.map .inl l) = J.bytes (Channels.chain (J.engine.hash ∘ .inl) s l) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    show J.bytes (J.hash (.inl (.inr (J.bytes.symm (J.late.digest (s, List.map .inl l)), .inl c)))) = _
    rw [ih, Equiv.symm_apply_apply]
    rfl
theorem marked_eq {i j} {d : Moulin.Engine.Digest (Program.setup T N C R)} (h : ¬ ∃ a b c e, d.1.kind = .hand a b c e) : (J.engine.marked i j d).2 = d.2 := by
  have fill : J.engine.fill d.1 = id := funext fun r => by
    unfold Suite.fill
    cases e : d.1.kind <;> simp_all
  unfold Suite.marked Moulin.Engine.Digest.near
  split_ifs
  · cases e : d.1.kind <;> simp_all
  · rfl
theorem clash {x x' : J.Plain} (ne : x ≠ x') (e : J.flat x = J.flat x') (a : ¬ Moves x) (b : ¬ Moves x') :
    ∃ h h', Serves h x ∧ Serves h' x' ∧ h ≠ h' ∧ J.late.digest h = J.late.digest h' := by
  have views {i j i' j'} {d d' : Moulin.Engine.Digest (Program.setup T N C R)} (a : ¬ ∃ a b c e, d.1.kind = .hand a b c e) (b : ¬ ∃ a b c e, d'.1.kind = .hand a b c e)
      (ne : d ≠ d') (e : Channels.chain (J.engine.hash ∘ .inl) (nameOf d) (J.engine.marked i j d).2 =
        Channels.chain (J.engine.hash ∘ .inl) (nameOf d') (J.engine.marked i' j' d').2) :
      ((nameOf d, d.2.map .inl) : J.late.Hist) ≠ (nameOf d', d'.2.map .inl) ∧
        J.late.digest (nameOf d, d.2.map .inl) = J.late.digest (nameOf d', d'.2.map .inl) := by
    rw [marked_eq a, marked_eq b] at e
    exact ⟨fun u => ne (Prod.ext (congrArg (·.1.1) u) (Sum.inl_injective.list_map (congrArg (·.2) u))), by rw [digest_early, digest_early, e]⟩
  rcases x with ((⟨k, i, j, d, v⟩ | ⟨s, i, j⟩) | ⟨i, j, d⟩) | x <;> rcases x' with ((⟨k', i', j', d', v'⟩ | ⟨s', i', j'⟩) | ⟨i', j', d'⟩) | x' <;>
    simp only [Joint.flat, EngineWire.Suite.flat, EngineWire.Suite.hashed, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at e
  · obtain ⟨rfl, rfl, rfl, e, rfl⟩ := e
    exact ⟨_, _, rfl, rfl, views a b (fun c => ne (by rw [c])) e⟩
  · obtain ⟨e, rfl, rfl⟩ := e
    exact ⟨_, _, rfl, rfl, fun c => ne (by rw [show s = s' from congrArg Prod.fst c]), congrArg J.bytes e⟩
  · obtain ⟨rfl, rfl, e⟩ := e
    exact ⟨_, _, rfl, rfl, views a b (fun c => ne (by rw [c])) e⟩
  · by_contra no
    cases Tables.hashedAt_eq (Λ := J.late) (x := .inl (default, x)) (x' := .inl (default, x'))
      (congrArg (fun y => Sum.inl (default, y)) e) fun h h' a b c => by_contra fun n => no ⟨h, h', a, b, n, c⟩
    exact ne rfl
theorem clashes_le (bytes : W.Takes J.late.hash H) (p) : collisions p ≤ clashes W H p := by
  refine le_trans ?_ (add_le_add_left (met_le bytes _) _)
  rw [collisions, Join.collision_eq, Crossed.toClash]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  simp only [bind_pure_comp]
  refine Env.pr_le_add_of_imp _ _ fun r _ u => or_iff_not_imp_right.2 fun calm => ?_
  split_ifs at u calm ⊢ with some pair pair
  · obtain ⟨h, h', a, b, c⟩ := clash some.choose_spec.2.2.1 some.choose_spec.2.2.2 (calm ∘ .inl) (calm ∘ .inr)
    exact ⟨(h, h'), ⟨some.choose_spec.2.2.1, .inl a⟩, ⟨some.choose_spec.2.2.1, .inr b⟩, c⟩
  · exact (u.1 rfl).elim
  · obtain ⟨y, ⟨_, rfl, _, m, e⟩, ⟨_, rfl, _, m', e'⟩, ne, -⟩ := pair
    obtain rfl := List.mem_singleton.1 m
    obtain rfl := List.mem_singleton.1 m'
    exact (ne (e.trans e'.symm)).elim
  · exact (u.1 rfl).elim
theorem steps : Steps := ⟨fun _ _ _ _ _ _ _ X bytes => hash_le bytes X, fun _ _ _ _ _ _ _ _ p bytes => clashes_le bytes p⟩
theorem secure : Secure := fun T N C R J loads E F Q L n qH q₂ M m q₁ K₀ κ σ _ _ _ party G A Φ _ W H ε bytes sized inj bounded pos blind right => by
  have := Own.Main.secure T N C R J loads E F Q L n qH q₂ M m q₁ K₀ κ σ party G A Φ sized inj bounded ε pos blind right
  have a := hash_le (E := .random Public.dist) bytes (Drawer.reader (Own.real L n party G A))
  have b := clashes_le bytes (Crossed.apart (Crossed.judged party (OnKem.half party G) (Own.reading L n A)))
  unfold Own.keyTerms rootTerms at this
  unfold byteTerms
  dsimp only
  linarith
end Graupel.Keygen.Links.Bytes
