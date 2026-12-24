import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceCore
/-! # Core after a fall, with the shifted pads of deposits -/
open MoulinMajority Moulin
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {s : HiddenStore G}

theorem lk_mem {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp
theorem lk_get {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a} (m : a ∈ l.map (·.1)) : ∃ b, (a, b) ∈ l ∧ l.lookup a = some b := by
  cases e : l.lookup a with
  | none => obtain ⟨y, m₀, rfl⟩ := List.mem_map.1 m; simpa using List.lookup_eq_none_iff.1 e y m₀
  | some b => exact ⟨b, lk_mem e, rfl⟩
theorem lk_off {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a} (m : a ∉ l.map (·.1)) : l.lookup a = none :=
  List.lookup_eq_none_iff.2 fun y q => by simpa using fun e => m (List.mem_map.2 ⟨y, q, e.symm⟩)

/-- Core after a fall. Sh are the shifted pads, which agree with the left store; E is what is stated; H the heads. A pair of S that leaves
leaves through Sh, or it was not drawn. -/
theorem Core.fall' {S S' : Place → Place → Prop} {Fl Fl' : Finset (Party G)} {K O O' U D D'} {s' s₁ : HiddenStore G} {μ}
    (c : Core S Fl K O U D (s, s', μ)) (sub : Fl ⊆ Fl') {Sh E H : List (Place × Stated × ℕ)}
    (shA : ∀ p ∈ Sh, s.fixed.lookup p.1 = some p.2) (agree : ∀ p ∈ E, s.fixed.lookup p.1 = some p.2)
    (fx : s₁.fixed = s.fixed ++ H) (hd : ∀ p ∈ H, Head p.1)
    (o : ∀ x e, O' x e → O x e) (d : ∀ x, D' x → D x) (back : ∀ x e, O x e → e.2.1 ∉ Fl' → e.2.2.1 ∉ Fl' → O' x e)
    (cover : ∀ x, (∀ q, ¬ S x q) → (∃ e, O x e) ∨ D x → ¬ Shown s x → x ∈ E.map (·.1) ∨ ¬ Shown s₁ x ∧ ((∃ e, O' x e) ∨ D' x))
    (ss : ∀ p q, S' p q → S p q) (sd : ∀ p q, S' p q → p ∉ Sh.map (·.1) ∧ ¬ Shown s₁ p)
    (sc : ∀ p q, S p q → (∀ q', ¬ S' p q') → p ∈ Sh.map (·.1) ∨ s'.fixed.lookup p = none) (su : ∀ p q, S p q → U p)
    (nh : ∀ p q, S p q → ¬ Head p) :
    Core S' Fl' K O' U D' (s₁, { s₁ with fixed := Sh ++ s'.fixed ++ E ++ H }, μ) := by
  have inner {x} (i : Inner x) : H.lookup x = none := lk_off fun m => by
    obtain ⟨p, m', rfl⟩ := List.mem_map.1 m; exact i.head (hd p m')
  have hoff {x} (i : ¬ Head x) : H.lookup x = none := lk_off fun m => by obtain ⟨p, m', rfl⟩ := List.mem_map.1 m; exact i (hd p m')
  have keep {x} (i : ¬ Head x) : s₁.fixed.lookup x = s.fixed.lookup x := by
    rw [fx, List.lookup_append, hoff i, Option.or_none]
  have hR (x) : (Sh ++ s'.fixed ++ E ++ H).lookup x = (Sh.lookup x).or ((s'.fixed.lookup x).or ((E.lookup x).or (H.lookup x))) := by
    simp only [List.lookup_append, Option.or_assoc]
  have hL (x) : s₁.fixed.lookup x = (s.fixed.lookup x).or (H.lookup x) := by rw [fx, List.lookup_append]
  have keepI {x} (i : Inner x) : s₁.fixed.lookup x = s.fixed.lookup x := keep i.head
  have told {x} (m : x ∈ E.map (·.1)) : (E.lookup x).isSome ∧ E.lookup x = s.fixed.lookup x := by
    obtain ⟨y, m', w⟩ := lk_get m
    exact ⟨by rw [w]; rfl, w.trans (agree _ m').symm⟩
  have shl {x} (m : x ∈ Sh.map (·.1)) : Sh.lookup x = s.fixed.lookup x := by
    obtain ⟨y, m', w⟩ := lk_get m; exact w.trans (shA _ m').symm
  have eoff {x} (n : s.fixed.lookup x = none) : E.lookup x = none := lk_off fun m => by
    have a := (told m).1; rw [(told m).2, n] at a; exact Bool.false_ne_true a
  refine ⟨rfl, fun x ns => ?_, fun x e y q l => c.held x e y (o x e q) (keepI (c.lab x (.inl ⟨e, o x e q⟩)) ▸ l), c.keys,
    fun e q a b => c.free e (fun x w => keepI (c.lab x (.inl ⟨e, w⟩)) ▸ q x (back x e w a b)) (fun m => a (sub m)) fun m => b (sub m),
    fun x q => ?_, fun x y q => ?_, fun x q => c.lab x (q.imp (fun ⟨e, q⟩ => ⟨e, o x e q⟩) (d x)), fun p q w => ?_⟩
  · show (Sh ++ s'.fixed ++ E ++ H).lookup x = s₁.fixed.lookup x ∨ (Sh ++ s'.fixed ++ E ++ H).lookup x = none ∧ ¬ Shown s₁ x ∧ ((∃ e, O' x e) ∨ D' x)
    rw [hR, hL]
    by_cases m₀ : x ∈ Sh.map (·.1)
    · obtain ⟨y, -, w⟩ := lk_get m₀
      refine .inl ?_
      rw [w, Option.some_or, ← shl m₀, w]; rfl
    rw [lk_off m₀, Option.none_or]
    by_cases so : ∀ q, ¬ S x q
    · have lk := c.look x so
      by_cases m : x ∈ E.map (·.1)
      · obtain ⟨w, w'⟩ := told m
        obtain ⟨y, w⟩ := Option.isSome_iff_exists.1 w
        refine .inl ?_
        rcases lk with u | u
        · rw [u, ← w', w]; rfl
        · rw [u.1, ← w', w]; rfl
      · rw [lk_off m, Option.none_or]
        rcases lk with u | u
        · exact .inl (by rw [u])
        · exact .inr ⟨by rw [u.1, inner (c.lab x u.2.2)]; rfl, (cover x so u.2.2 u.2.1).resolve_left m⟩
    · push_neg at so
      obtain ⟨q, sq⟩ := so
      obtain ⟨⟨p1, pl, -, -⟩, sh⟩ := c.shift x q sq
      rcases (sc x q sq ns).resolve_left m₀ with n
      have ln : s.fixed.lookup x = none := by
        rcases sh with ⟨a, -⟩ | ⟨h, w, u, a, b, -⟩
        · exact a
        · rw [b.1] at n; cases n
      refine .inl ?_
      rw [n, Option.none_or, eoff ln, Option.none_or, hoff (nh x q sq), ln]; rfl
  · rw [hL] at q
    cases w : s.fixed.lookup x with
    | some y =>
      rcases c.used x (by simp only [w]; rfl) with u | u | ⟨q', u⟩
      exacts [.inl u, .inr (.inl u), .inl (su x q' u)]
    | none =>
      rw [w, Option.none_or] at q
      obtain ⟨y, q⟩ := Option.isSome_iff_exists.1 q
      exact .inr (.inl (hd _ (lk_mem q)))
  · rw [hL] at q
    cases w : s.fixed.lookup x with
    | some y' => rw [w, Option.some_or] at q; exact c.good x y (w.trans q)
    | none =>
      rw [w, Option.none_or] at q
      exact .inl (List.map_subset _ (by simp) (hd _ (lk_mem q)).2)
  · obtain ⟨⟨p1, pl, -, no⟩, sh⟩ := c.shift p q (ss p q w)
    obtain ⟨nsh, nsh'⟩ := sd p q w
    refine ⟨⟨p1, pl, nsh', fun e q' => no e (o p e q')⟩, ?_⟩
    have a : s₁.fixed.lookup p = s.fixed.lookup p := keep (nh p q (ss p q w))
    have b : (Sh ++ s'.fixed ++ E ++ H).lookup p = s'.fixed.lookup p := by
      rw [hR, lk_off nsh, Option.none_or]
      cases w' : s'.fixed.lookup p with
      | some y => rfl
      | none =>
        have ln : s.fixed.lookup p = none := by
          rcases sh with ⟨x, -⟩ | ⟨h, w, u, x, y, -⟩
          · exact x
          · rw [y.1] at w'; cases w'
        rw [Option.none_or, eoff ln, Option.none_or, hoff (nh p q (ss p q w))]
    exact sh.of a b fun x y e => by rw [fx, List.lookup_append, e]; rfl
end MoulinHelped.Adaptive.OnBytes.Linking.Place
