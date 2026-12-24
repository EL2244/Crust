import Refine.Flat.Proof.Game.Patch
import Refine.Flat.Statement.Named
import Refine.Flat.Statement.Object
/-! # Frames and checks with a named list -/
noncomputable section
namespace Refine.Flat
open Common Aggregate.Iop Aggregate.Iop.Compile Aggregate.Outer Refine.Aggregate

variable {T : Sorts} {Φ : Framing (Option (Fin 8 → Word) × Cell T)} {words : T.Keys → List Word}
/-- An input of the check below the name, as an input of the whole check. -/
def under {I : Type} (j : I) (c : Option I × Cell T) : Option I × Cell (Named T I) := (c.1, nameCell j c.2)

theorem pad_name : (pad "aggregate/flat-name").length = 64 := by decide
theorem pad_keys : (pad "aggregate/flat-keys").length = 64 := by decide
namespace Framing
theorem named_cases (h0 : ∀ k l, Φ.width (k, .keys l) = 0) (z) (hz : 0 < (Φ.named words).width z) :
    (∃ l, z = (none, .keys l)) ∨ ((∀ j, (Φ.named words).frame z j = Φ.frame (z.1, unnamed z.2) j) ∧
      (Φ.named words).width z = Φ.width (z.1, unnamed z.2) ∧ ∀ l, z.2 ≠ .keys l) := by
  rcases z with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, v, m⟩⟩
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | exact absurd (hz.trans_eq (h0 _ _)) (Nat.lt_irrefl 0)
    | exact .inr ⟨fun _ => rfl, rfl, fun _ e => by cases e⟩
theorem list_frame (l j) : (Φ.named words).frame (none, .keys l) j = pad (l.1.elim "aggregate/flat-name" fun _ => "aggregate/flat-keys") ++
    (bytesOf (List.ofFn (l.1.getD 0)) ++ (le 8 (words l.2).length ++ bytesOf (words l.2))) := by
  obtain ⟨_ | nm, l⟩ := l <;> simp only [Framing.named, begun_eq, List.append_assoc] <;> rfl
theorem list_take (l j) : ((Φ.named words).frame (none, .keys l) j).take 64 =
    pad (l.1.elim "aggregate/flat-name" fun _ => "aggregate/flat-keys") := by
  rw [list_frame]
  obtain ⟨_ | nm, l⟩ := l
  exacts [List.take_left' pad_name, List.take_left' pad_keys]
theorem unnamed_inj {I : Type} {a b : Cell (Named T I)} (ha : ∀ l, a ≠ .keys l) (hb : ∀ l, b ≠ .keys l)
    (h : unnamed a = unnamed b) : a = b := by
  cases a <;> cases b <;> first | exact absurd rfl (ha _) | exact absurd rfl (hb _) | (cases h <;> rfl)

theorem Raw.named (h : Φ.Raw) (h0 : ∀ k l, Φ.width (k, .keys l) = 0) (hw : ∀ l, (words l).length ≤ 2 ^ 18)
    (hi : Function.Injective words) (hl : ∀ c j, 0 < Φ.width c → (Φ.frame c j).take 64 ≠ pad "aggregate/flat-name" ∧
      (Φ.frame c j).take 64 ≠ pad "aggregate/flat-keys" ∧ (Φ.frame c j).take 64 ≠ pad "aggregate/flat-pair") :
    (Φ.named words).withStreams.Raw := by
  refine Raw.withStreams ⟨?_, fun c c' j j' h1 h2 e => ?_⟩ fun c j hc => ?_
  · rintro ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, v, m⟩⟩ j
    all_goals first | exact h.1 _ _ | skip
    have := hw l.2
    rw [list_frame]
    obtain ⟨_ | nm, l⟩ := l <;>
      simp only [Option.elim, List.length_append, pad_name, pad_keys, bytesOf_length, le_length, List.length_ofFn] at this ⊢ <;> omega
  · have p1 := Nat.zero_lt_of_lt h1
    have p2 := Nat.zero_lt_of_lt h2
    rcases named_cases h0 c p1 with ⟨l, rfl⟩ | ⟨f, w, n⟩ <;> rcases named_cases h0 c' p2 with ⟨l', rfl⟩ | ⟨f', w', n'⟩
    · have h1 : 8 * j < 8 := h1
      have h2 : 8 * j' < 8 := h2
      have t := (list_take l j).symm.trans ((congrArg (List.take 64) e).trans (list_take l' j'))
      rw [list_frame, list_frame, t, List.append_cancel_left_eq] at e
      obtain ⟨k, e⟩ := key_app e
      have a := hw l.2
      have b := hw l'.2
      obtain ⟨e1, e2⟩ := le_app (by omega) (by omega) e
      obtain rfl : j = j' := by omega
      obtain ⟨_ | nm, l⟩ := l <;> obtain ⟨_ | nm', l'⟩ := l' <;> obtain rfl : l = l' := hi (bytesOf_inj e1 e2)
      · rfl
      · exact absurd (show pad "aggregate/flat-name" = pad "aggregate/flat-keys" from t) (by decide)
      · exact absurd (show pad "aggregate/flat-keys" = pad "aggregate/flat-name" from t) (by decide)
      · obtain rfl : nm = nm' := k
        rfl
    · have t := (congrArg (List.take 64) ((f' j').symm.trans e.symm)).trans (list_take l j)
      have := hl _ j' (p2.trans_eq w')
      obtain ⟨_ | nm, l⟩ := l
      exacts [absurd t this.1, absurd t this.2.1]
    · have t := (congrArg (List.take 64) ((f j).symm.trans e)).trans (list_take l' j')
      have := hl _ j (p1.trans_eq w)
      obtain ⟨_ | nm, l'⟩ := l'
      exacts [absurd t this.1, absurd t this.2.1]
    · obtain ⟨a, rfl⟩ := Prod.mk.inj (h.2 _ _ j j' (h1.trans_eq w) (h2.trans_eq w') (by rwa [← f, ← f']))
      obtain ⟨a, b⟩ := Prod.mk.inj a
      rw [Prod.ext a (unnamed_inj n n' b)]
  · rcases named_cases h0 c hc with ⟨l, rfl⟩ | ⟨f, w, -⟩
    · rw [list_take]
      obtain ⟨_ | nm, l⟩ := l
      exacts [show pad "aggregate/flat-name" ≠ _ by decide, show pad "aggregate/flat-keys" ≠ _ by decide]
    · rw [f]; exact (hl _ j (hc.trans_eq w)).2.2
theorem named_width {w : ℕ} (h8 : 8 ≤ w) (hw : ∀ c, Φ.width c ≤ w) (z) : (Φ.named words).width z ≤ w := by
  rcases z with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, v, m⟩⟩
  all_goals first | exact h8 | exact hw _
/-- Below a name, the frames are those of rounds and trees. -/
theorem frames_under (h0 : ∀ k l, Φ.width (k, .keys l) = 0) {w : ℕ} {h : Sha} {G : _ → Fin w → Word}
    {S : (Fin 8 → Fin 256) → Fin 5474 → Word} (hf : (Φ.named words).withStreams.Frames h (both G S)) (nm) :
    Φ.withStreams.Frames h (both (G ∘ under nm) S) := by
  rintro (⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, v, m⟩⟩ | α) i hi
  all_goals first
    | exact absurd (hi.trans_eq (h0 _ _)) (Nat.not_lt_zero _)
    | exact hf (.inr _) i hi
    | exact hf (.inl (under nm _)) i hi
end Framing

theorem accepts_via {C C' V : Type} (G : C' → V) (f : C → C') : ∀ p : Prog C (fun _ => V) Prop,
    Accepts G (p.via fun c => call (R := fun _ => V) (f c)) = Accepts (G ∘ f) p := fun p => by
  unfold Accepts
  congr 1
  induction p with
  | ret a => rfl
  | ask c k ih => exact ih _
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
/-- The named check accepts exactly if the check below the name does. -/
theorem accepts_named {Stmt I : Type} (X : Check T Stmt) (names : Stmt → T.Keys) (key : T.Val → I) (G) (x π) :
    Accepts G ((X.named names key).verify x π) =
      Accepts (G ∘ under (key (G (none, .keys (none, names x))))) ((X.keyed key).verify x π) := by
  generalize hj : key (G (none, .keys (none, names x))) = j
  have e : Accepts G ((X.named names key).verify x π) = Accepts (fun c => G (keyCell (key (G (none, nameCell j
      (X.name x π (G (none, .keys (some j, X.list x))))))) c))
      ((X.rest x π (G (none, .keys (some j, X.list x)))).via fun c => call (R := fun _ => T.Val) (nameCell j c)) := by
    subst hj
    exact accepts_via G _ _
  rw [e, accepts_via]
  refine Eq.symm ((accepts_via (G ∘ under j) _ _).trans ?_)
  congr 1
  funext c
  cases c <;> rfl

end Refine.Flat
