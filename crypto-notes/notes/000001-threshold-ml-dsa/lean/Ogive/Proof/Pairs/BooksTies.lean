import Ogive.Proof.Pairs.BooksRun
/-! # Books for two pairs: the trace and the box between two calls on names -/
noncomputable section
namespace Ogive.Pairs.Sym.Ledger
open Classical Finset Function Common
open Ogive.Pairs.Front (InB)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {ℓ : Trace slots Γ} {A : Mat} {s : Pair} {G : (terms slots Γ A s).Table} {τ τ' : (terms slots Γ A s).State}
  {x : Op slots Γ} {g : Table slots Γ}

structure Ties (ℓ : Trace slots Γ) (τ : (terms slots Γ A s).State) : Prop where
  pub : ∀ z, .pub z ∈ ℓ ↔ z ∈ τ.asked
  made : ∀ h, .make h ∈ ℓ → h ∈ madeOf τ
  late : ∀ h ∈ madeOf τ, h.late → .make h ∈ ℓ
  note : ∀ cm, .note cm ∈ ℓ → Sum.inr cm ∈ τ.noted
  shut : ∀ h : Hd slots Γ, h.late → (h ∈ shutOf τ ↔ Shut ℓ h)
  void : ∀ pid a K i cm, .mark (.void pid a K i cm) ∈ ℓ → .note cm ∈ ℓ ∧ ¬ InB i
theorem old_mem {y : Op slots Γ} (m : y ∈ x :: ℓ) (n : x ≠ y) : y ∈ ℓ := (List.mem_cons.1 m).resolve_left n.symm
theorem unlocked_made (sd : Sound ℓ) {h} (u : Unlocked ℓ h) : .make h ∈ ℓ := by
  obtain ⟨l, a, b⟩ := u
  obtain ⟨_, sub, f⟩ := fine_of_mem sd a
  exact sub _ (f.2 h b).2.1
theorem shut_cons {h} (n : ∀ l, x ≠ .unlock l) (n' : x ≠ .make h) : Shut (x :: ℓ) h ↔ Shut ℓ h :=
  ⟨fun k => ⟨old_mem k.1 n', fun l m => k.2 l (List.mem_cons_of_mem _ m)⟩, fun k => ⟨List.mem_cons_of_mem _ k.1, fun l m => k.2 l (old_mem m (n l))⟩⟩
theorem sealed_cons {pid a K i} (n : ∀ i l pid a K ct, x ≠ .mark (.opens i l pid a K ct)) (h : Sealed ℓ pid a K i) : Sealed (x :: ℓ) pid a K i :=
  fun l ct m _ _ _ m' => h l ct (old_mem m (n _ _ _ _ _ _)) _ _ _ (old_mem m' (n _ _ _ _ _ _))
theorem secret_cons {S d} (n : ∀ l, x ≠ .unlock l) (n₁ : ∀ d, x ≠ .mark (.opened d)) (n₂ : ∀ i d, x ≠ .mark (.listed i d)) (h : Secret ℓ S d) :
    Secret (x :: ℓ) S d :=
  ⟨fun l m => h.1 l (old_mem m (n l)), fun m => h.2.1 (old_mem m (n₁ _)), let ⟨l, u, k⟩ := h.2.2; ⟨l, u, fun m => k (old_mem m (n₂ _ _))⟩⟩
theorem guarded_plain (c : Guarded ℓ) (n : ∀ l, x ≠ .unlock l) (n₀ : ∀ i l pid a K ct, x ≠ .mark (.opens i l pid a K ct)) (n₁ : ∀ d, x ≠ .mark (.opened d))
    (n₂ : ∀ i d, x ≠ .mark (.listed i d)) (m₁ : ∀ pid S p a K, x = .make (.com pid S p a K) → Sealed ℓ pid a K (S p))
    (m₂ : ∀ pid S d κ k, x = .make (.shf pid S d κ k) → Secret ℓ S d) : Guarded (x :: ℓ) := by
  refine ⟨fun pid S p a K h => sealed_cons n₀ ?_, fun pid S d κ k h => secret_cons n n₁ n₂ ?_⟩
  · by_cases e : x = .make (.com pid S p a K)
    exacts [m₁ _ _ _ _ _ e, c.1 _ _ _ _ _ ((shut_cons n e).1 h)]
  · by_cases e : x = .make (.shf pid S d κ k)
    exacts [m₂ _ _ _ _ _ e, c.2 _ _ _ _ _ ((shut_cons n e).1 h)]
theorem guarded_cons (c : Guarded ℓ) (f : Lawful ℓ g x) : Guarded (x :: ℓ) := by
  cases x with
  | unlock l => exact f.2
  | make h => exact guarded_plain c nofun nofun nofun nofun (fun _ _ _ _ _ e => by cases e; exact f.2.2) fun _ _ _ _ _ e => by cases e; exact f.2.2
  | mark e => cases e <;> first | exact f.2 | exact guarded_plain c nofun nofun nofun nofun nofun nofun
  | _ => exact guarded_plain c nofun nofun nofun nofun nofun nofun
theorem hidden_of_shut (c : Guarded ℓ) {h} (k : h.late → Shut ℓ h) : Hidden ℓ h := by
  cases h with
  | com pid S p a K => exact ⟨c.1 _ _ _ _ _ (k trivial), fun ⟨l, a, b⟩ => (k trivial).2 l a b⟩
  | shf => exact c.2 _ _ _ _ _ (k trivial)
  | _ => trivial
theorem shut_make (sd : Sound ℓ) {h} (t : h.late) (f : Fine ℓ (.make h)) : Shut (.make h :: ℓ) h :=
  ⟨List.mem_cons_self .., fun l m b => f t (unlocked_made sd ⟨l, old_mem m nofun, b⟩)⟩
/-- The link passes to the longer trace, unless the call unlocks. -/
theorem Link.cons (k : Link G ℓ τ) (t : Ties ℓ τ) (c : Guarded ℓ) (f : Lawful ℓ G.pub x) (n : ∀ l, x ≠ .unlock l) : Link G (x :: ℓ) τ := by
  have sub : ∀ z ∈ ℓ, z ∈ x :: ℓ := fun _ => List.mem_cons_of_mem _
  refine ⟨⟨f.1, k.sound⟩, fun h m => proper_mono sub (k.proper h m), fun h m => ⟨(k.shut h m).1, hidden_of_shut (guarded_cons c f) fun u => ?_⟩,
    fun φ m => allowed_mono sub (k.allowed φ m), k.told, k.toks, k.askable⟩
  have := (t.shut h u).1 m
  exact ⟨sub _ this.1, fun l r => this.2 l (old_mem r (n l))⟩
/-- The ties after a call that makes the handles L and does not unlock. -/
theorem Ties.cons (t : Ties ℓ τ) (sd : Sound ℓ) (f : Lawful ℓ g x) (n : ∀ l, x ≠ .unlock l) {L : List (Hd slots Γ)}
    (em : ∀ h, h ∈ madeOf τ' ↔ h ∈ madeOf τ ∨ h ∈ L) (es : ∀ h, h ∈ shutOf τ' ↔ h ∈ shutOf τ ∨ h ∈ L ∧ h ∉ madeOf τ ∧ ¬ h.Open)
    (ea : ∀ z, z ∈ τ'.asked ↔ x = .pub z ∨ z ∈ τ.asked) (en : ∀ cm, x = .note cm ∨ Sum.inr cm ∈ τ.noted → Sum.inr cm ∈ τ'.noted)
    (l₁ : ∀ h, x = .make h → h ∈ L) (l₂ : ∀ h ∈ L, h.late → x = .make h ∨ .make h ∈ ℓ) : Ties (x :: ℓ) τ' := by
  refine ⟨fun z => ?_, fun h m => (em h).2 ?_, fun h m u => ?_, fun cm m => en cm ?_, fun h u => ?_, fun pid a K i cm m => ?_⟩
  · rw [ea, List.mem_cons, t.pub, eq_comm]
  · exact (List.mem_cons.1 m).symm.imp (t.made h) fun e => l₁ h e.symm
  · exact List.mem_cons.2 (((em h).1 m).elim (fun m => .inr (t.late h m u)) fun m => (l₂ h m u).imp_left Eq.symm)
  · exact (List.mem_cons.1 m).imp Eq.symm (t.note cm)
  · by_cases e : x = .make h
    · subst e
      refine iff_of_true ((es h).2 (.inr ⟨l₁ h rfl, fun m => f.1 u (t.late h m u), ?_⟩)) (shut_make sd u f.1)
      cases h <;> first | exact u.elim | exact id
    · rw [shut_cons n e, es, t.shut h u]
      exact or_iff_left fun r => r.2.1 (t.made h ((l₂ h r.1 u).resolve_left e))
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨List.mem_cons_of_mem _ f.2.1, f.2.2.1⟩
    · exact (t.void _ _ _ _ _ m).imp_left (List.mem_cons_of_mem _)
theorem clean_of (k : Kept G τ) (n : ¬ τ.hit) (sd : Sound ℓ) (t : Ties ℓ τ) (c : Guarded ℓ)
    (v : ∀ pid a K i cm sd, .mark (.void pid a K i cm) ∈ ℓ → .pub (onH (.commit pid a K i sd)) ∈ ℓ → (G.pub (onH (.commit pid a K i sd))).1 ≠ cm)
    (u : ∀ y, .test y ∈ ℓ → ¬ y.Holds (Terms.val false G)) : Clean ℓ G.pub (Terms.val false G) := by
  have so := k.sound n
  refine ⟨sd, c, fun z z' m a b e e' => so.asked_apart ((t.pub z).1 a) ((t.pub z').1 b) e e', fun pid S p a K z m r e => ?_, v, u⟩
  have := so.mixed_apart (h := Hd.com pid S p a K) ((t.pub z).1 r) (t.made _ m) e rfl
  exact ⟨this.symm, fun h => (so.lone _ ((t.shut (.com pid S p a K) trivial).2 h)).1 (this ▸ (t.pub z).1 r)⟩
/-- A new public call does not open a digest that had no preimage. -/
theorem void_ask (k : Link G ℓ τ) (t : Ties ℓ τ) {pid a K i cm sd} (n : ¬ (Terms.step false G (.ask (onH (.commit pid a K i sd))) τ).2.hit)
    (m : .mark (.void pid a K i cm) ∈ ℓ) (new : .pub (onH (.commit pid a K i sd)) ∉ ℓ) : (G.pub (onH (.commit pid a K i sd))).1 ≠ cm := by
  intro e
  have e₀ : (terms slots Γ A s).mark (onH (.commit pid a K i sd)) (τ.now false G (onH (.commit pid a K i sd))) = some (Sum.inr cm : Bytes ⊕ Hash) := by
    subst e; rfl
  refine Terms.State.fresh_ask n ⟨fun r => new ((t.pub _).2 r), fun h r e' => ?_⟩ (d := (Sum.inr cm : Bytes ⊕ Hash)) e₀
    (Terms.State.noted_marks (t.note _ (t.void _ _ _ _ _ m).1))
  have kd : kind h = 7 := (kind_point h _).symm.trans (congrArg kindAt e')
  have pr := k.proper h r
  rcases h with _ | _ | _ | _ | _ | _ | _ | ⟨pid', S, p, a', K'⟩ | _ | ⟨_, _, _, _ | _ | _⟩ | _ | _ | _ <;> try exact absurd kd (by simp only [kind]; decide)
  have : S p = i := (Ogive.Point.commit.inj (Sum.inl.inj (Sum.inr.inj e'))).2.2.2.1
  exact (t.void _ _ _ _ _ m).2 (this ▸ (inB_iff (seated k.sound pr.2.1) p).2 pr.1)
end Ogive.Pairs.Sym.Ledger
