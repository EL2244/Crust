import Ogive.Proof.Pairs.BooksTies
/-! # Books for two pairs: lawful calls keep the trace clean and the charge small -/
noncomputable section
namespace Ogive.Pairs.Sym
namespace Ledger
open Classical Finset Function Common
open Ogive.Pairs.Front (InB)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {ℓ : Trace slots Γ} {A : Mat} {s : Pair} {G : (terms slots Γ A s).Table} {τ τ' : (terms slots Γ A s).State}
  {x : Op slots Γ}

def Book (G : (terms slots Γ A s).Table) (ℓ : Trace slots Γ) (τ : (terms slots Γ A s).State) : Prop :=
  Kept G τ ∧ (¬ τ.hit → Link G ℓ τ ∧ Ties ℓ τ ∧ Clean ℓ G.pub (Terms.val false G))
/-- A call that shows a value adds one fact. -/
theorem Link.fact (k : Link G ℓ τ) {φ} (a : Allowed ℓ A s G.pub φ) (e₁ : τ'.made = τ.made) (e₂ : τ'.shut = τ.shut) (e₃ : τ'.facts = φ :: τ.facts)
    (e₄ : τ'.asked = τ.asked) : Link G ℓ τ' :=
  have sub : ∀ ψ ∈ τ.facts, ψ ∈ τ'.facts := fun _ m => e₃ ▸ List.mem_cons_of_mem _ m
  ⟨k.sound, e₁ ▸ k.proper, e₂ ▸ k.shut, e₃ ▸ List.forall_mem_cons.2 ⟨a, k.allowed⟩, fun h m => told_mono sub (k.told h (e₁ ▸ m)),
    fun _ _ _ _ m => told_mono sub (k.toks _ _ _ _ (e₁ ▸ m)), e₄ ▸ k.askable⟩
theorem late_reads {b : Look slots Γ} {h} (m : h ∈ b.reads) (u : h.late) : ∃ pid S p a K, b = .sent pid S p a K ∧ h = .com pid S p a K := by
  cases b with
  | sent pid S p a K =>
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, _, _, _, _, rfl, rfl⟩
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 m; exact u.elim
  | _ => simp only [Look.reads, List.mem_cons, List.not_mem_nil, or_false] at m; (try rcases m with rfl | rfl); all_goals exact u.elim
theorem early_uses {t : Test slots Γ} {h} (m : h ∈ t.uses) : ¬ h.late := by
  cases t <;> simp only [Test.uses, Hd.pieces, List.mem_cons, List.not_mem_nil, or_false] at m <;> (try rcases m with rfl | rfl | rfl | rfl) <;> exact id
section Step
variable (k : Kept G τ) (li : Link G ℓ τ) (t : Ties ℓ τ) (c : Clean ℓ G.pub (Terms.val false G)) (f : Lawful ℓ G.pub x)
include c f in
theorem finish (m : Mid G (x :: ℓ) τ') (t' : Ties (x :: ℓ) τ')
    (v : ¬ τ'.hit → ∀ pid a K i cm sd, x = .pub (onH (.commit pid a K i sd)) → .mark (.void pid a K i cm) ∈ ℓ → (G.pub (onH (.commit pid a K i sd))).1 ≠ cm)
    (u : ¬ τ'.hit → ∀ y, x = .test y → ¬ y.Holds (Terms.val false G)) : Book G (x :: ℓ) τ' := by
  refine ⟨m.1, fun n => ⟨m.2 n, t', clean_of m.1 n (m.2 n).sound t' (guarded_cons c.guarded f) (fun pid a K i cm sd r r' => ?_) fun y r => ?_⟩⟩
  · rcases List.mem_cons.1 r with rfl | r
    · exact f.2.2.2 sd (old_mem r' nofun)
    · exact (List.mem_cons.1 r').elim (fun e => v n _ _ _ _ _ _ e.symm r) (c.void _ _ _ _ _ _ r)
  · exact (List.mem_cons.1 r).elim (fun e => u n y e.symm) (c.tests y)
include k li t c f
/-- The handles that a call names are made first. -/
theorem made_first (n : ∀ l, x ≠ .unlock l) {L : List (Hd slots Γ)} (p : ∀ h ∈ L, Proper ℓ G.pub h) (l₂ : ∀ h ∈ L, h.late → x = .make h ∨ .make h ∈ ℓ) :
    Mid G (x :: ℓ) (makes G (spread L) τ) := by
  refine Mid.use ⟨k, fun _ => li.cons t c.guarded f n⟩ (ℓ₀ := ℓ) (fun _ => List.mem_cons_of_mem _) fun _ => ⟨t.made, fun h m => ⟨p h m, fun r => ?_⟩⟩
  refine hidden_of_shut (guarded_cons c.guarded f) fun u => ?_
  obtain rfl := (l₂ h m u).resolve_right fun e => r (t.made h e)
  exact shut_make c.sound u f.1
/-- A call on names that makes L and then makes one call y that changes only facts and tests. -/
theorem book_show (n : ∀ l, x ≠ .unlock l) (n₁ : ∀ z, x ≠ .pub z) (n₂ : ∀ z, x ≠ .note z) (n₃ : ∀ h, x ≠ .make h) {L : List (Hd slots Γ)}
    (p : ∀ h ∈ L, Proper ℓ G.pub h) (l₂ : ∀ h ∈ L, h.late → .make h ∈ ℓ) {y : (terms slots Γ A s).Call}
    (e : ∀ σ, (Terms.step false G y σ).2.made = σ.made ∧ (Terms.step false G y σ).2.shut = σ.shut ∧ (Terms.step false G y σ).2.asked = σ.asked ∧
      (Terms.step false G y σ).2.noted = σ.noted)
    (fair : ∀ σ, (∀ h ∈ L, h ∈ σ.made) → Link G (x :: ℓ) σ → (tariff A s).Fair σ y ∧ Link G (x :: ℓ) (Terms.step false G y σ).2)
    (u : ∀ σ, ¬ (Terms.step false G y σ).2.hit → ∀ y, x = .test y → ¬ y.Holds (Terms.val false G)) :
    Book G (x :: ℓ) (Terms.step false G y (makes G (spread L) τ)).2 := by
  have gr := grown_makes (G := G) (τ := τ) (spread L)
  obtain ⟨e₁, e₂, e₃, e₄⟩ := e (makes G (spread L) τ)
  refine finish c f ((made_first k li t c f n p fun h m u => .inr (l₂ h m u)).next fun _ => fair _ fun h m => (gr.made h).2 (.inr (mem_spread m)))
    (t.cons c.sound f n (L := spread L) (fun h => ?_) (fun h => ?_) (fun z => ?_) (fun cm r => ?_) (fun h r => (n₃ h r).elim)
      fun h m u => .inr (l₂ h (late_spread m u) u)) (fun _ _ _ _ _ _ _ r => (n₁ _ r).elim) (u _)
  · rw [← gr.made, madeOf, e₁]; rfl
  · rw [← gr.shut, shutOf, e₂]; rfl
  · rw [e₃, gr.asked]; exact (or_iff_right (n₁ z)).symm
  · rw [e₄, gr.noted]; exact r.resolve_left (n₂ cm)
theorem book_step : Book G (x :: ℓ) (Terms.runs false G (route A s x) τ).2 := by
  have sub : ∀ z ∈ ℓ, z ∈ x :: ℓ := fun _ => List.mem_cons_of_mem _
  have after (L : List (Hd slots Γ)) (y : (terms slots Γ A s).Call) :
      (Terms.runs false G (use A s L >>= fun _ => Common.call y) τ).2 = (Terms.step false G y (makes G (spread L) τ)).2 := by
    rw [Terms.runs_bind, runs_use, Terms.runs_call]
  have shows {h : Hd slots Γ} (n : ∀ l, x ≠ .unlock l) (n₁ : ∀ z, x ≠ .pub z) (n₂ : ∀ z, x ≠ .note z) (n₃ : ∀ h, x ≠ .make h) (n₄ : ∀ y, x ≠ .test y)
      (p : Proper ℓ G.pub h) (l : h.late → .make h ∈ ℓ) (a : h.plain ∧ Shows ℓ h ∨ h.single) :
      Book G (x :: ℓ) (Terms.step false G (.get h) (makes G (spread [h]) τ)).2 :=
    book_show k li t c f n n₁ n₂ n₃ (List.forall_mem_singleton.2 p) (List.forall_mem_singleton.2 l) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
      (fun σ m q => ⟨m h (List.mem_singleton_self _), q.fact (φ := .has h _) (.inr (.inr (a.imp_left (And.imp_right (shows_mono sub))))) rfl rfl rfl rfl⟩)
      fun _ _ y r => (n₄ y r).elim
  have still (n : ∀ l, x ≠ .unlock l) (n₁ : ∀ z, x ≠ .pub z) (n₂ : ∀ z, x ≠ .note z) (n₃ : ∀ h, x ≠ .make h) (n₄ : ∀ y, x ≠ .test y) : Book G (x :: ℓ) τ :=
    finish c f ⟨k, fun _ => li.cons t c.guarded f n⟩ (t.cons c.sound f n (L := []) (by simp) (by simp) (fun z => (or_iff_right (n₁ z)).symm)
      (fun cm r => r.resolve_left (n₂ cm)) (fun h r => (n₃ h r).elim) nofun) (fun _ _ _ _ _ _ _ r => (n₁ _ r).elim) fun _ y r => (n₄ y r).elim
  cases x with
  | pub z =>
    refine (congrArg (Book G _) (congrArg Prod.snd (Terms.runs_call (s := τ) G (.ask z)))).mpr ?_
    refine finish c f (Mid.next ⟨k, fun _ => li.cons t c.guarded f nofun⟩ fun _ q => ⟨⟨fun h m => priceAsk _ _ _ q.ctx h z
      (q.proper h (k.paid.tidy.sub.subset m)) (q.shut h m).1 (q.shut h m).2 f.2, peaks.1 z⟩,
      q.sound, q.proper, q.shut, q.allowed, q.told, q.toks, List.forall_mem_cons.2 ⟨f.2, q.askable⟩⟩)
      (t.cons c.sound f nofun (L := []) (fun _ => (or_iff_left nofun).symm) (fun _ => (or_iff_left fun r => nomatch r.1).symm)
        (fun y => List.mem_cons.trans (or_congr_left ⟨fun e => e ▸ rfl, fun e => (Op.pub.inj e).symm⟩)) (fun cm r => r.resolve_left nofun) nofun nofun)
      (fun n pid a K i cm sd e m => ?_) fun _ => nofun
    cases e
    by_cases old : .pub (onH (.commit pid a K i sd)) ∈ ℓ
    exacts [c.void _ _ _ _ _ _ m old, void_ask li t n m old]
  | make h =>
    have gr := grown_makes (G := G) (τ := τ) (spread [h])
    refine (congrArg (Book G _) (congrArg Prod.snd (runs_use [h]))).mpr ?_
    exact finish c f (made_first k li t c f nofun (List.forall_mem_singleton.2 f.2.1) (List.forall_mem_singleton.2 fun _ => .inl rfl))
      (t.cons c.sound f nofun gr.made gr.shut (fun z => gr.asked ▸ (or_iff_right nofun).symm) (fun cm r => gr.noted ▸ r.resolve_left nofun)
        (fun d e => by cases e; exact mem_spread (List.mem_singleton_self _)) fun d m u => .inl (by rw [List.mem_singleton.1 (late_spread m u)]))
      (fun _ => nofun) fun _ => nofun
  | get h =>
    refine (congrArg (Book G _) (after [h] (.get h))).mpr (shows nofun nofun nofun nofun nofun f.2.1 (fun u => ?_) (.inl ⟨f.1, f.2.2⟩))
    cases h <;> first | exact u.elim | exact f.2.2 | exact f.1.elim
  | once h =>
    refine (congrArg (Book G _) (after [h] (.get h))).mpr (shows nofun nofun nofun nofun nofun f.2 (fun u => ?_) (.inr f.1.1))
    cases h <;> first | exact u.elim | exact f.1.1.elim
  | look b =>
    refine (congrArg (Book G _) (after b.reads (.look b))).mpr (book_show k li t c f nofun nofun nofun nofun f.2.1 (fun h m u => ?_)
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun σ m q => ⟨m, q.fact (φ := .seen b _) ⟨fun h m => proper_mono sub (f.2.1 h m), ?_⟩ rfl rfl rfl rfl⟩) fun _ _ => nofun)
    · obtain ⟨_, _, _, _, _, rfl, rfl⟩ := late_reads m u; exact f.2.2
    · cases b <;> first | trivial | exact sub _ f.2.2 | exact f.2.2
  | test y =>
    refine (congrArg (Book G _) (after y.uses (.test y))).mpr (book_show k li t c f nofun nofun nofun nofun f.2.1 (fun h m u => (early_uses m u).elim)
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun σ m q => ⟨⟨m, priceTest _ _ _ q.ctx y (fun h m => proper_mono sub (f.2.1 h m)) ?_⟩,
        q.sound, q.proper, q.shut, q.allowed, q.told, q.toks, q.askable⟩) fun σ n y' e r => n (.inr (.inl (by cases e; exact r))))
    rintro pid S d₁ v rfl; exact secret_cons nofun nofun nofun f.2.2
  | note cm =>
    refine (congrArg (Book G _) (congrArg Prod.snd (Terms.runs_call (s := τ) G (.note (Sum.inr cm))))).mpr ?_
    exact finish c f (Mid.next ⟨k, fun _ => li.cons t c.guarded f nofun⟩ fun _ q => ⟨trivial, q.sound, q.proper, q.shut, q.allowed, q.told, q.toks, q.askable⟩)
      (t.cons c.sound f nofun (L := []) (fun _ => (or_iff_left nofun).symm) (fun _ => (or_iff_left fun r => nomatch r.1).symm)
        (fun y => (or_iff_right nofun).symm) (fun cm' r => List.mem_cons.2 (r.imp_left fun e => by cases e; rfl)) nofun nofun) (fun _ => nofun) fun _ => nofun
  | unlock l =>
    refine (congrArg (Book G _) (congrArg Prod.snd (Terms.runs_call (s := τ) G (.unlock (· ∈ l))))).mpr ?_
    have sh (h : Hd slots Γ) : h ∈ shutOf (Terms.step false G (.unlock (· ∈ l)) τ).2 ↔ h ∈ shutOf τ ∧ h ∉ l := List.mem_filter.trans (and_congr_right fun _ => @decide_eq_true_iff _ (_))
    have sh' (h : Hd slots Γ) : Shut (.unlock l :: ℓ) h ↔ Shut ℓ h ∧ h ∉ l := ⟨fun r => ⟨⟨old_mem r.1 nofun, fun l' m => r.2 l' (sub _ m)⟩, r.2 l (List.mem_cons_self ..)⟩,
      fun r => ⟨sub _ r.1.1, fun l' m => (List.mem_cons.1 m).elim (fun e => by cases e; exact r.2) (r.1.2 l')⟩⟩
    have fs : ∀ φ ∈ τ.facts, φ ∈ (Terms.step false G (.unlock (· ∈ l)) τ).2.facts := τ.facts_subset _ _ _
    have li' : Link G (.unlock l :: ℓ) (Terms.step false G (.unlock (· ∈ l)) τ).2 := by
      refine ⟨⟨f.1, li.sound⟩, fun h m => proper_mono sub (li.proper h m), fun h m => ?_, fun φ m => ?_, fun h m => told_mono fs (li.told h m),
        fun _ _ _ _ m => told_mono fs (li.toks _ _ _ _ m), li.askable⟩
      · have := (sh h).1 m
        exact ⟨(li.shut h this.1).1, hidden_of_shut f.2 fun u => (sh' h).2 ⟨(t.shut h u).1 this.1, this.2⟩⟩
      · have un (h : Hd slots Γ) (m : h ∈ l) : h.late ∧ Unlocked (.unlock l :: ℓ) h := ⟨(f.1.2 h m).1, l, List.mem_cons_self .., m⟩
        rcases List.mem_append.1 m with m | m
        · rcases List.mem_append.1 m with m | m <;> obtain ⟨h, r, rfl⟩ := List.mem_map.1 m <;> have r := List.mem_filter.1 r
          exacts [.inr (.inl (un h (of_decide_eq_true r.2))), ⟨proper_mono sub (li.proper h (k.paid.tidy.sub.subset r.1)), .inr (un h (of_decide_eq_true r.2))⟩]
        · exact allowed_mono sub (li.allowed φ m)
    refine finish c f ⟨k.next (ℓ := .unlock l :: ℓ) fun _ => ⟨trivial, li'.sound, li'.proper⟩, fun _ => li'⟩
      ⟨fun z => ⟨fun m => (t.pub z).1 (old_mem m nofun), fun m => sub _ ((t.pub z).2 m)⟩, fun h m => t.made h (old_mem m nofun), fun h m u => sub _ (t.late h m u),
        fun cm m => t.note cm (old_mem m nofun), fun h u => by rw [sh, sh', t.shut h u],
        fun _ _ _ _ _ m => (t.void _ _ _ _ _ (old_mem m nofun)).imp_left (sub _)⟩ (fun _ => nofun) fun _ => nofun
  | check p => exact still nofun nofun nofun nofun nofun
  | mark e => exact still nofun nofun nofun nofun nofun
end Step
theorem book_start : Book G [] .start := by
  have z {β : Type} {P : Prop} {y : β} (m : y ∈ ([] : List β)) : P := (List.not_mem_nil m).elim
  exact ⟨⟨Terms.State.calm_start, Terms.State.paid_start, zero_le⟩, fun _ =>
    ⟨⟨trivial, fun _ => z, fun _ => z, fun _ => z, fun _ => z, fun _ _ _ _ => z, fun _ => z⟩,
    ⟨fun _ => ⟨z, z⟩, fun _ => z, fun _ => z, fun _ => z, fun _ _ => ⟨z, fun r => z r.1⟩, fun _ _ _ _ _ => z⟩,
    ⟨trivial, ⟨fun _ _ _ _ _ r => z r.1, fun _ _ _ _ _ r => z r.1⟩, fun _ _ _ => z, fun _ _ _ _ _ _ => z, fun _ _ _ _ _ _ => z, fun _ => z⟩⟩⟩
end Ledger
open Ledger in
theorem books : Books := by
  intro slots Γ A s G
  refine ⟨Book G, book_start, fun ℓ τ b => ⟨b.1.le, ?_⟩, fun ℓ τ x b f => ?_⟩
  · by_cases n : τ.hit
    exacts [.inl n, .inr (Terms.val_false G ▸ (b.2 n).2.2)]
  · by_cases n : τ.hit
    · have := Terms.runs_inv G (late := false) (Inv := fun σ => σ.hit ∧ Ledger.Kept G σ)
        (fun y σ i => ⟨.inl i.1, i.2.next (ℓ := []) fun r => (r i.1).elim⟩) (route A s x) ⟨n, b.1⟩
      exact ⟨this.2, fun r => (r this.1).elim⟩
    · exact book_step b.1 (b.2 n).1 (b.2 n).2.1 (b.2 n).2.2 (f n)
end Ogive.Pairs.Sym
