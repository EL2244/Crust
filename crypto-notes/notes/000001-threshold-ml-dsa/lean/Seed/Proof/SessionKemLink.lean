import Seed.Proof.SessionKemPlant
/-! # One link: from the game to the reduction -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Uq Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK DK Ct : Type} {k : ℕ} {Y α : Type}
  [Fintype L] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn]

variable (kem : Kem Sd Cn EK DK Ct K) (c : Link Pr F) {W W' : World w} {z : Draws w Dg Y} {σ σ' : State w Dg}
  {xs ys : List (KCall w Dg)} {real : Bool} {N : ℕ}

/-- The world in which the link's ciphertext has the coins m. -/
def MW (x : Secrets w) (m : Cn) : World w :=
  ((x.1, x.2.1, fun r i j b => if c.Is (RW kem x).fr r i j b then m else x.2.2 r i j b), onSeeds kem)
/-- The coins m fail under the key seed sd. -/
def Fails (sd : Sd) (m : Cn) : Prop := kem.decaps (kem.keygen sd).2 (kem.encaps (kem.keygen sd).1 m).1 ≠
  (kem.encaps (kem.keygen sd).1 m).2
variable {kem c}
theorem is_congr (h : ∀ a, W'.fr.ek a = W.fr.ek a) {r i j b} : c.Is W'.fr r i j b ↔ c.Is W.fr r i j b := by
  simp only [Link.Is, keys, h]
  rfl
theorem acts_own (ht : Tidy W z σ) {π y} (h : Acts W z σ π y) : listOf z σ π y (w.point π) = some (W.fr.keys π) := by
  have a := acts_run h
  rw [← a.2]
  exact (step_keeps ht _).1.own π a.1
/-- The link's place is read by its maker alone, under the receiver's key. -/
theorem slot_is (ht : Tidy W z σ) {x : KCall w Dg} {ek r i j t} (h : Op.slot ek r i j t ∈ ops W z σ x)
    (hi : c.Is W.fr r i j t) : ek = W.fr.ek (c.holder w) ∧ ∃ y, x = .game (.round c.1 y) ∧ Acts W z σ c.1 y ∧
      r = (w.attempt c.1, listOf z σ c.1 y) := by
  obtain ⟨π, y, rfl, hA, rfl, rfl, -, h⟩ := slot_mem h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hi
  obtain rfl : π = c.1 := Sum.inl.inj (congrArg Prod.snd (Option.some.inj ((acts_own ht hA).symm.trans h3)))
  refine ⟨?_, y, rfl, hA, rfl⟩
  obtain ⟨π, ρ | l⟩ := c
  · obtain ⟨-, vk, e⟩ := h.resolve_right fun a => by simp [a.1] at h5
    exact congrArg Prod.fst (Option.some.inj (e.symm.trans (h6 ρ rfl)))
  · obtain ⟨-, e⟩ := h.resolve_left fun a => by simp [a.1] at h5
    rw [e, h4]
    rfl
theorem not_is_of_exposed {r i j b} (hi : c.Is W.fr r i j b) (h : i ∈ W.fr.exposedIn σ.book.exposed r) :
    c.1 ∈ σ.book.exposed := by
  obtain ⟨x, hx, hn⟩ := (mem_filter.1 h).2
  by_contra e
  exact hn ⟨c.1, e, hi.1.symm, hi.2.1.symm, Option.some.inj ((Option.mem_def.1 hx).symm.trans hi.2.2.1)⟩
theorem answer_rank {π y m d t a} (h : kout W z σ π y = some (m, d, .answer t, a)) : 2 ≤ (σ.mem π).rank := by
  rcases round_cases (kout_round h).2 with ⟨-, -, -, e⟩ | ⟨e, -⟩
  · exact absurd rfl (e t)
  · exact e

/-! ## From the world with coins of its own to the reduction's -/
variable (kem c)
/-- The draws of the game, the link's coins, and three spare values. -/
abbrev Spared (w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k) (Dg Y : Type) :=
  ((Secrets w × Draws w Dg Y) × Cn) × (Sd × Cn × K)
instance : Fintype (Spared w Dg Y) := .ofFinite _
def toBoth : Spared w Dg Y ≃ Both w Dg Y where
  toFun ω := ((ω.1.1.1.1 (c.holder w), ω.1.2, ω.2.2.2),
    ((Function.update ω.1.1.1.1 (c.holder w) ω.2.1, ω.1.1.1.2), ω.1.1.2), ω.2.2.1)
  invFun ω := ((((Function.update ω.2.1.1.1 (c.holder w) ω.1.1, ω.2.1.1.2), ω.2.1.2), ω.1.2.1),
    ω.2.1.1.1 (c.holder w), ω.2.2, ω.1.2.2)
  left_inv ω := by simp
  right_inv ω := by simp
/-- The coins that an honest process or an answer hands to encapsulation. -/
def Op.coins (W : World w) : Op w → Option Cn
  | .slot _ r i j b => some (W.1.2.2 r i j b) | .named _ m => some m | _ => none
def coinsAt (W : World w) (z : Draws w Dg Y) (xs : List (KCall w Dg)) (x : KCall w Dg) : Finset Cn :=
  (ops W z (kst W z xs) x).biUnion fun o => (o.coins W).toFinset
/-- No other holder has the spare seed, and the link's coins do not fail. -/
def Clean (ω : Spared w Dg Y) : Prop := (∀ a, a ≠ c.holder w → ω.1.1.1.1 a ≠ ω.2.1) ∧
  ¬ Fails kem (ω.1.1.1.1 (c.holder w)) ω.1.2
variable {kem c}
theorem ek_both {ω : Spared w Dg Y} (h : Clean kem c ω) (a : Pr ⊕ P) :
    (QW kem c true (toBoth c ω)).fr.ek a = (MW kem c ω.1.1.1 ω.1.2).fr.ek a := by
  show (if Function.update ω.1.1.1.1 (c.holder w) ω.2.1 a = Function.update ω.1.1.1.1 (c.holder w) ω.2.1 (c.holder w)
    then _ else (kem.keygen (Function.update ω.1.1.1.1 (c.holder w) ω.2.1 a)).1) = _
  by_cases e : a = c.holder w
  · rw [e, if_pos rfl]; rfl
  · rw [Function.update_self, Function.update_of_ne e, if_neg (h.1 a e)]; rfl
theorem alike_both {ω : Spared w Dg Y} (h : Clean kem c ω) {x : KCall w Dg}
    (hc : ω.2.2.1 ∉ coinsAt (MW kem c ω.1.1.1 ω.1.2) ω.1.1.2 xs x)
    (ho : ¬ Opened c (kst (MW kem c ω.1.1.1 ω.1.2) ω.1.1.2 (x :: xs))) :
    Alike (MW kem c ω.1.1.1 ω.1.2) (QW kem c true (toBoth c ω)) ω.1.1.2 ω.1.1.2.key ω.1.1.2.stream xs x := by
  set M := MW kem c ω.1.1.1 ω.1.2 with hM
  set Q := QW kem c true (toBoth c ω) with hQ
  have ht : Tidy M ω.1.1.2 (kst M ω.1.1.2 xs) := tidy_kst
  have ho' : ¬ Opened c (kst M ω.1.1.2 xs) := fun a => ho (a.later c (later_kst (List.suffix_cons _ _)))
  have cQ : ∀ r i j b, Q.1.2.2 r i j b = if c.Is M.fr r i j b then ω.2.2.1 else ω.1.1.1.2.2 r i j b :=
    fun r i j b => ite_congr (propext (is_congr (W' := Q) (ek_both h))) (fun _ => rfl) fun _ => rfl
  have cM : ∀ r i j b, M.1.2.2 r i j b = if c.Is M.fr r i j b then ω.1.2 else ω.1.1.1.2.2 r i j b := fun _ _ _ _ => rfl
  have same : ∀ r i j b, ¬ c.Is M.fr r i j b → Q.1.2.2 r i j b = M.1.2.2 r i j b := fun r i j b e => by
    rw [cQ, cM, if_neg e, if_neg e]
  have enc : ∀ e n, n ≠ ω.2.2.1 → Q.2.encaps e n = M.2.encaps e n := fun e n hn => if_neg fun a => hn (by cases a; rfl)
  refine ⟨fun o hm => ?_, ?_⟩
  · have hn : ∀ n, o.coins M = some n → n ≠ ω.2.2.1 := fun n e e' =>
      hc (mem_biUnion.2 ⟨o, hm, by rw [e, e']; exact Option.mem_toFinset.2 rfl⟩)
    suffices o.ct Q = o.ct M ∧ o.key Q = o.key M from
      ⟨this.1, fun _ _ _ => by rw [this.2], fun _ _ _ _ => by rw [this.2]⟩
    cases o with
    | slot ek r i j b =>
      suffices Q.2.encaps ek (Q.1.2.2 r i j b) = M.2.encaps ek (M.1.2.2 r i j b) by simp only [Op.ct,
          Op.key, this, and_self]
      by_cases e : c.Is M.fr r i j b
      · rw [cQ, cM, if_pos e, if_pos e, (slot_is ht hm e).1]
        exact if_pos rfl
      · rw [same _ _ _ _ e]
        exact enc _ _ (hn _ rfl)
    | named ek m => simp only [Op.ct, Op.key, enc ek m (hn _ rfl), and_self]
    | dec a t =>
      refine ⟨rfl, ?_⟩
      show (if Function.update ω.1.1.1.1 (c.holder w) ω.2.1 a = Function.update ω.1.1.1.1 (c.holder w)
          ω.2.1 (c.holder w)
        then _ else kem.decaps (kem.keygen (Function.update ω.1.1.1.1 (c.holder w) ω.2.1 a)).2 t) = _
      by_cases e : a = c.holder w
      · rw [e, if_pos rfl]
        split_ifs with e'
        · rw [e']; exact (not_not.1 h.2).symm
        · rfl
      · rw [Function.update_self, Function.update_of_ne e, if_neg (h.1 a e)]; rfl
    | _ => exact ⟨rfl, rfl⟩
  · rcases x with x | a | a | a | ⟨r, i, j, b⟩
    · cases x with
      | round π y =>
        refine fun m d t a e j hj => same _ _ _ _ fun hi => ho (.inr (.inr ?_))
        obtain rfl : π = c.1 := Sum.inl.inj (congrArg Prod.snd
          (Option.some.inj ((ht.own π (answer_rank e)).symm.trans hi.2.2.1)))
        refine ⟨Sum.isRight_eq_false.1 hi.2.2.2.2.1.symm, d, t, ?_, by rw [hi.2.2.2.1] at hj; exact hj⟩
        rw [kst_cons, kstep_round, e]
        exact List.mem_cons_self ..
      | _ => trivial
    · trivial
    · exact fun e => Function.update_of_ne (fun e' : a = c.holder w => ho' (.inr (.inl (e' ▸ e)))) ..
    · exact fun _ => rfl
    · exact fun e => same _ _ _ _ fun hi => ho' (.inl (not_is_of_exposed hi e))

theorem flag_couple (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) :
    Tree.prob (repOf real (fun ω : Spared w Dg Y => MW kem c ω.1.1.1 ω.1.2) (·.1.1.2)) 𝒜 (fun _ ω xs =>
      Clean kem c ω ∧ ω.2.2.1 ∉ Tree.seen (coinsAt (MW kem c ω.1.1.1 ω.1.2) ω.1.1.2) xs ∧
        Flag c (MW kem c ω.1.1.1 ω.1.2) ω.1.1.2 (challenge kem true (toBoth c ω).1).2 xs) ≤
    Tree.prob (repOf real (QW kem c true) (·.2.1.2)) 𝒜 fun _ (ω : Both w Dg Y) xs =>
      Flag c (QW kem c true ω) ω.2.1.2 (challenge kem true ω.1).2 xs := by
  refine Tree.prob_le_of_equiv (toBoth c) _ _ 𝒜 _ _ fun ω => ?_
  by_cases h : Clean kem c ω
  swap
  · simp [h, Tree.val_const]
  set M := MW kem c ω.1.1.1 ω.1.2
  set Q := QW kem c true (toBoth c ω)
  have st : ∀ xs, (∀ x ys, x :: ys <:+ xs → Alike M Q ω.1.1.2 ω.1.1.2.key ω.1.1.2.stream ys x) →
      ∀ ys, ys <:+ xs → kst Q ω.1.1.2 ys = kst M ω.1.1.2 ys := fun xs a ys hy =>
    kst_congr (W := M) (W' := Q) (ek_both h) fun y zs hz => a y zs (hz.trans hy)
  refine Tree.val_couple _ _ _ _ (fun xs => ∀ x ys, x :: ys <:+ xs → Alike M Q ω.1.1.2 ω.1.1.2.key ω.1.1.2.stream ys x)
    (fun xs a ⟨_, _, x, ys, h1, h2, h3⟩ => ⟨x, ys, h1, fun e => h2 (st xs a ys ((List.suffix_cons _ _).trans h1) ▸ e),
      h3⟩) (fun xs x a => ?_) 𝒜 [] fun _ _ h => by simp at h
  by_cases h1 : ω.2.2.1 ∈ coinsAt M ω.1.1.2 xs x
  · exact .inr (.inr fun zs hz e => e.2.1 (Tree.mem_seen.2 ⟨x, xs, hz, h1⟩))
  by_cases h2 : Opened c (kst M ω.1.1.2 (x :: xs))
  · by_cases h3 : Flag c M ω.1.1.2 (challenge kem true (toBoth c ω).1).2 (x :: xs)
    · obtain ⟨y, ys, b1, b2, b3⟩ := h3
      have : ys <:+ xs := (List.suffix_cons_iff.1 ((List.suffix_cons _ _).trans b1)).resolve_left fun e => by
        have := b1.length_le
        simp [e] at this
      exact .inr (.inl fun zs hz => ⟨y, ys, b1.trans hz, fun e => b2 (st xs a ys this ▸ e), b3⟩)
    · refine .inr (.inr fun zs hz ⟨_, _, y, ys, b1, b2, b3⟩ => ?_)
      rcases List.suffix_or_suffix_of_suffix b1 hz with e | e
      · exact h3 ⟨y, ys, e, b2, b3⟩
      · rcases List.suffix_cons_iff.1 e with e | e
        · exact h3 ⟨y, ys, e ▸ List.suffix_rfl, b2, b3⟩
        · exact b2 (h2.later c (later_kst e))
  · have a' : ∀ y ys, y :: ys <:+ x :: xs → Alike M Q ω.1.1.2 ω.1.1.2.key ω.1.1.2.stream ys y := fun y ys hy => by
      rcases List.suffix_cons_iff.1 hy with e | e
      · cases e; exact alike_both h h1 h2
      · exact a y ys e
    exact .inl ⟨a', (answer_congr (W := M) (W' := Q) (ek_both h) a').symm⟩
end Seed.Session.Real
