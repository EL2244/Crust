import Refine.Seed.Proof.SessionTop.CarriesHost

/-! # Paths of the machine on bytes, and the reduction to ML-DSA -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed.Session Refine.Seed.SessionTop Finset
open _root_.Seed (Sig share)
open _root_.Seed.Session.Frame (Safe Book)
open _root_.Seed.Session.Real (Secrets Read KCall State step move_grows share_le)
open scoped ENNReal

theorem meet_le {Ω B Pr P Ss VK : Type} [Fintype Ω] [Nonempty Ω] [Finite B] [Nonempty B] [Fintype Pr] [Fintype P]
    [Fintype Ss] [Nonempty Ss] (e₀ : Ω ≃ B × (Pr ⊕ P → Ss)) (f : Ss → VK) :
    (share fun ω => ¬ Function.Injective fun π => f ((e₀ ω).2 (.inl π))) ≤
      Fintype.card Pr ^ 2 * share fun d : Ss × Ss => f d.1 = f d.2 := by
  have := Fintype.ofFinite B
  have pair : ∀ π π' : Pr, π ≠ π' → (share fun ω => f ((e₀ ω).2 (.inl π)) = f ((e₀ ω).2 (.inl π'))) ≤
      share fun d : Ss × Ss => f d.1 = f d.2 := fun π π' h => by
    have n : (Sum.inl π' : Pr ⊕ P) ≠ .inl π := fun e => h (Sum.inl.inj e).symm
    let e : Ω ≃ (B × ({b : {b : Pr ⊕ P // b ≠ .inl π} // b ≠ ⟨_, n⟩} → Ss)) × Ss × Ss := e₀.trans
      (((Equiv.refl _).prodCongr (((Equiv.funSplitAt (.inl π) Ss).trans ((Equiv.refl _).prodCongr
        (Equiv.funSplitAt ⟨_, n⟩ Ss))).trans ((Equiv.prodAssoc ..).symm.trans (.prodComm ..)))).trans
        (Equiv.prodAssoc ..).symm)
    exact share_le e (fun _ d => f d.1 = f d.2) fun _ => le_rfl
  have m0 : 0 ≤ share fun d : Ss × Ss => f d.1 = f d.2 := by unfold share; positivity
  have c0 : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  calc _ ≤ ∑ d : Pr × Pr, share fun ω => d.1 ≠ d.2 ∧ f ((e₀ ω).2 (.inl d.1)) = f ((e₀ ω).2 (.inl d.2)) := by
        unfold share
        rw [← sum_div, ← Nat.cast_sum]
        gcongr
        refine le_trans (card_le_card fun y hy => ?_) card_biUnion_le
        obtain ⟨π, π', h⟩ := Function.not_injective_iff.1 ((@mem_filter _ _ (_) _ _).1 hy).2
        exact mem_biUnion.2 ⟨(π, π'), mem_univ _, by simpa using h.symm⟩
    _ ≤ ∑ _d : Pr × Pr, share fun d : Ss × Ss => f d.1 = f d.2 := sum_le_sum fun d _ => by
        by_cases h : d.1 = d.2
        · simpa [h, share] using m0
        · simpa only [ne_eq, h, not_false_eq_true, true_and] using pair _ _ h
    _ = _ := by simp [sq]

variable {Pr : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr} {vk : Pr ⊕ Party → Vk} {T : Posts}
  {real : Bool} {x : Secrets (frame st G)} {z : Z st G} {g : Ghost x} {a : Pr ⊕ Party} {c : CCall st G}
  {cs ys : List (CCall st G)} {α : Type}

theorem read_book {b : (secured x).Book} (h : Read (secured x) b a) (u : (secured x).Call) :
    Read (secured x) (b.step Safe u) a := by
  unfold Book.step
  split_ifs
  · cases a
    · exact (move_grows b u).2.1 h
    · exact (move_grows b u).1 h
  · exact h
theorem mNext_keeps : (g.met → (mNext vk T z g c).met) ∧
    (Read (secured x) g.σ.book a → Read (secured x) (mNext vk T z g c).σ.book a) ∧
    (mNext vk T z g c).signed = ((asked vk z T g c).map fun r => (r.1, r.2.1)).toList ++ g.signed := by
  unfold mNext
  cases c with
  | kem k =>
    cases k with
    | game u =>
      simp only [moved]
      split_ifs with hb
      · exact ⟨id, id, rfl⟩
      · refine ⟨id, fun h => ?_, rfl⟩
        cases u with
        | round => exact absurd trivial hb
        | fix => exact absurd trivial hb
        | hash i => cases i <;> exact h
        | corrupt a => exact read_book h (.corrupt a)
        | erase ρ a => exact read_book h (.erase ρ a)
        | vote r v j k c => exact read_book h (.vote r v j k c)
        | tail r v => exact read_book h (.tail r v)
        | testSeed r u => exact read_book h (.testSeed r u)
        | testTail r v => exact read_book h (.testTail r v)
        | _ => exact h
    | _ => exact ⟨id, id, rfl⟩
  | round π b =>
    simp only [moved, asked]
    rcases outcome vk z T π g (Rust.nats b.val) with _ | ⟨e, s⟩ | ⟨m, y⟩
    · exact ⟨id, id, rfl⟩
    · exact ⟨.inl, id, rfl⟩
    · exact ⟨.inl, id, rfl⟩
  | fix t b =>
    simp only [moved]
    refine ⟨.inl, fun h => ?_, rfl⟩
    split_ifs <;> exact h
  | _ => exact ⟨id, id, rfl⟩

variable (vk T x z) in
/-- The machine's state after the calls cs. -/
def gAfter (cs : List (CCall st G)) : Ghost x := cs.foldr (fun c g => mNext vk T z g c) {}
theorem gAfter_cons : gAfter vk T x z (c :: cs) = mNext vk T z (gAfter vk T x z cs) c := rfl
theorem later {P : List (CCall st G) → Prop} (hP : ∀ c cs, P cs → P (c :: cs)) (h : ys <:+ cs) (hy : P ys) : P cs := by
  induction cs with
  | nil => rwa [← List.suffix_nil.1 h]
  | cons c cs ih => exact (List.suffix_cons_iff.1 h).elim (fun e => e ▸ hy) fun e => hP _ _ (ih e)
theorem met_later (h : ys <:+ cs) : (gAfter vk T x z ys).met → (gAfter vk T x z cs).met :=
  later (P := fun cs => (gAfter vk T x z cs).met) (fun _ _ => (mNext_keeps (a := .inr 0)).1) h
theorem read_later (h : ys <:+ cs) : Read (secured x) (gAfter vk T x z ys).σ.book a →
    Read (secured x) (gAfter vk T x z cs).σ.book a :=
  later (P := fun cs => Read (secured x) (gAfter vk T x z cs).σ.book a) (fun _ _ => mNext_keeps.2.1) h

instance : Nonempty (CDraws st G) := inferInstance
instance : Nonempty (Key × CDraws st G) := ⟨(0, Classical.arbitrary _)⟩
/-- The machine's state on the draws y. -/
abbrev gOn (y : CDraws st G) (cs : List (CCall st G)) : Ghost y.1.1 := gAfter (keysOf G y.2.1) y.2.2 y.1.1 y.1.2 cs
/-- A call among cs forges a signature under a's key. -/
def ForgedIn (a : Pr ⊕ Party) (y : CDraws st G) (cs : List (CCall st G)) : Prop :=
  ∃ c ys, c :: ys <:+ cs ∧ Forged (keysOf G y.2.1) y.1.2 y.2.2 (gOn y ys) a c

/-- Under A, no inputs have met and a call has forged. -/
def Hit (A : Prop) (a : Pr ⊕ Party) (y : CDraws st G) (cs : List (CCall st G)) : Prop :=
  A ∧ ¬ (gOn y cs).met ∧ ForgedIn a y cs

variable (real a)
/-- The draws with the challenge's seed in a's place. -/
abbrev seeded (u : Key × CDraws st G) : CDraws st G := (u.2.1, Function.update u.2.2.1 a u.1, u.2.2.2)
theorem keys_seeded (u : Key × CDraws st G) :
    Function.update (keysOf G u.2.2.1) a ((sig G a.isRight).keygen u.1).1 = keysOf G (seeded a u).2.1 := by
  funext b
  by_cases e : b = a
  · subst e; simp [keysOf]
  · simp [keysOf, Function.update_of_ne e]
abbrev Noted {x : Secrets (frame st G)} := Ghost x × List Msg × Option (Msg × Option (List ℕ))
/-- The reduction's answers and state under the signer, with the signer's log. -/
def forging (u : Key × CDraws st G) (c : CCall st G) (s : Noted (x := u.2.1.1) × List Msg) :
    c.Reply × Noted (x := u.2.1.1) × List Msg :=
  let vk := keysOf G (seeded a u).2.1
  let found := s.1.2.2 <|> ((offered vk u.2.1.2 u.2.2.2 s.1.1 c).find? fun o =>
    o.1 = a ∧ (sig G a.isRight).verify ((sig G a.isRight).keygen u.1).1 o.2.1 o.2.2 ∧ o.2.1 ∉ s.1.2.1).map (·.2)
  let reply (v : Option (List ℕ)) := answer vk u.2.1.2 u.2.2.2 s.1.1 real u.2.2.1 v c
  let g := mNext vk u.2.2.2 u.2.1.2 s.1.1 c
  match asked vk u.2.1.2 u.2.2.2 s.1.1 c with
  | none => (reply none, (g, s.1.2.1, found), s.2)
  | some r => if r.1 ≠ a then (reply (signWith G u.2.2.1 r), (g, s.1.2.1, found), s.2)
    else if found.isSome then (reply none, (g, s.1.2.1, found), s.2)
    else (reply ((sig G a.isRight).sign ((sig G a.isRight).keygen u.1).2 r.2.1 r.2.2), (g, r.2.1 :: s.1.2.1, found),
      r.2.1 :: s.2)
abbrev forgingAfter (u : Key × CDraws st G) (cs : List (CCall st G)) :=
  _root_.Seed.Tree.run (forging real a u) (({}, [], none), []) cs
/-- The reduction holds a forgery. -/
def Won (u : Key × CDraws st G) (cs : List (CCall st G)) : Prop :=
  ∃ y ∈ (forgingAfter real a u cs).1.2.2, (sig G a.isRight).verify ((sig G a.isRight).keygen u.1).1 y.1 y.2 ∧
    y.1 ∉ (forgingAfter real a u cs).2
instance : Fintype (Key × CDraws st G) := .ofFinite _
theorem euf_eq (𝒜 : Adversary st G α) : (sig G a.isRight).euf (toEuf real a 𝒜) =
    (_root_.Seed.Tree.prob (fun u cs c => (forging real a u c (forgingAfter real a u cs)).1) 𝒜
      fun _ u cs => Won real a u cs).toReal := by
  unfold Sig.euf
  refine _root_.Seed.Tree.chance_joined _ _ [] (fun s y => forger real a y ((sig G a.isRight).keygen s).1)
    (fun _ => ({}, [], none)) (fun _ r => r.2.2.2) (forging real a) (fun u c s t => ?_) 𝒜 _ (fun s => ?_) _
  · unfold forger forging mNext
    dsimp only
    rw [keys_seeded]
    rcases asked (keysOf G (seeded a u).2.1) u.2.1.2 u.2.2.2 s.1 c with _ | r
    · rfl
    · dsimp only
      split_ifs
      · rfl
      · rfl
      · rw [lawWith_map, lawWith_call, PMF.pure_map]
  · unfold toEuf
    rw [lawWith_call_seq, PMF.pure_bind]
    rfl

variable {real a} {u : Key × CDraws st G}
theorem forging_state : (forgingAfter real a u cs).1.1 = gOn (seeded a u) cs ∧
    (forgingAfter real a u cs).1.2.1 = (forgingAfter real a u cs).2 := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    rw [show forgingAfter real a u (c :: cs) = (forging real a u c (forgingAfter real a u cs)).2 from rfl, gOn,
      gAfter_cons, ← gOn, ← ih.1]
    unfold forging
    dsimp only
    split
    · exact ⟨rfl, ih.2⟩
    · split_ifs
      exacts [⟨rfl, ih.2⟩, ⟨rfl, ih.2⟩, ⟨rfl, congrArg _ ih.2⟩]
theorem won_step (h : Won real a u cs) : Won real a u (c :: cs) := by
  obtain ⟨y, hy, h⟩ := h
  unfold Won
  rw [show forgingAfter real a u (c :: cs) = (forging real a u c (forgingAfter real a u cs)).2 from rfl]
  unfold forging
  simp only [Option.mem_def.1 hy, Option.orElse_eq_orElse, Option.orElse_some, Option.isSome_some, if_true]
  split
  · exact ⟨y, rfl, h⟩
  · split_ifs <;> exact ⟨y, rfl, h⟩

theorem forged_le (𝒜 : Adversary st G α) {rep : List (CCall st G) → (c : CCall st G) → c.Reply} {A : Prop}
    (hrep : A → ∀ cs c, ¬ (gOn (seeded a u) (c :: cs)).met → rep cs c =
      mReply G u.2.2.2 real u.2.1.2 (gOn (seeded a u) cs) (seeded a u).2.1 c) :
    _root_.Seed.Tree.val rep (fun _ zs => if Hit A a (seeded a u) zs then 1 else 0)
      𝒜 [] ≤ _root_.Seed.Tree.val (fun cs c => (forging real a u c (forgingAfter real a u cs)).1)
      (fun _ zs => if Won real a u zs then 1 else 0) 𝒜 [] := by
  refine _root_.Seed.Tree.val_couple _ _ (Hit A a (seeded a u)) _ (fun cs => (forgingAfter real a u cs).1.2.2 = none ∧
    (∀ m, m ∈ (forgingAfter real a u cs).2 ↔ (a, m) ∈ (gOn (seeded a u) cs).signed) ∧
    ¬ Read (secured u.2.1.1) (gOn (seeded a u) cs).σ.book a ∧ ¬ ForgedIn a (seeded a u) cs)
    (fun cs h ⟨_, _, e⟩ => absurd e h.2.2.2) (fun cs c ⟨h1, h2, h3, h4⟩ => ?_) 𝒜 []
    ⟨rfl, fun _ => iff_of_false nofun nofun, by cases a <;> exact notMem_empty _, fun ⟨_, _, h, _⟩ => by simp at h⟩
  by_cases hA : A
  swap
  · exact .inr (.inr fun zs _ h => hA h.1)
  by_cases hm : (gOn (seeded a u) (c :: cs)).met
  · exact .inr (.inr fun zs hz h => h.2.1 (met_later hz hm))
  have e : forgingAfter real a u (c :: cs) = (forging real a u c (forgingAfter real a u cs)).2 := rfl
  obtain ⟨s1, s2⟩ := forging_state (real := real) (a := a) (u := u) (cs := cs)
  have kv : keysOf G (seeded a u).2.1 a = ((sig G a.isRight).keygen u.1).1 := by simp [keysOf]
  rcases hf : (offered (keysOf G (seeded a u).2.1) u.2.1.2 u.2.2.2 (forgingAfter real a u cs).1.1 c).find? fun o =>
      o.1 = a ∧ (sig G a.isRight).verify ((sig G a.isRight).keygen u.1).1 o.2.1 o.2.2 ∧
        o.2.1 ∉ (forgingAfter real a u cs).1.2.1 with _ | o
  swap
  · refine .inr (.inl fun zs hz => later (P := Won real a u) (fun _ _ => won_step) hz ?_)
    have ho := List.find?_some hf
    simp only [decide_eq_true_eq] at ho
    unfold Won
    rw [e]
    unfold forging
    simp only [h1, hf, Option.orElse_eq_orElse, Option.orElse_none, Option.map_some, Option.isSome_some, if_true]
    split
    · exact ⟨_, rfl, ho.2.1, s2 ▸ ho.2.2⟩
    · split_ifs <;> exact ⟨_, rfl, ho.2.1, s2 ▸ ho.2.2⟩
  have h5 : ¬ ForgedIn a (seeded a u) (c :: cs) := by
    rintro ⟨y, ys, hy, g⟩
    rcases List.suffix_cons_iff.1 hy with d | d
    · cases d
      obtain ⟨-, o, o1, o2, o3, o4⟩ := g
      exact List.find?_eq_none.1 hf o (s1 ▸ o1) (decide_eq_true ⟨o2, kv ▸ o3, by rw [s2, h2]; exact o4⟩)
    · exact h4 ⟨y, ys, d, g⟩
  by_cases h6 : Read (secured u.2.1.1) (gOn (seeded a u) (c :: cs)).σ.book a
  · refine .inr (.inr fun zs hz ⟨_, _, y, ys, hy, g⟩ => ?_)
    rcases List.suffix_or_suffix_of_suffix hy hz with d | d
    · exact h5 ⟨y, ys, d, g⟩
    · rcases List.suffix_cons_iff.1 d with d | d
      · cases d; exact h5 ⟨_, _, List.suffix_rfl, g⟩
      · exact g.1 (read_later d h6)
  have sd : ∀ s, answer (keysOf G (seeded a u).2.1) u.2.1.2 u.2.2.2 (gOn (seeded a u) cs) real (seeded a u).2.1 s c =
      answer (keysOf G (seeded a u).2.1) u.2.1.2 u.2.2.2 (gOn (seeded a u) cs) real u.2.2.1 s c := fun s => by
    cases c with
    | signSeed b =>
      exact ite_congr rfl (fun d => congrArg some (Function.update_of_ne (fun d' : b = a => h3 (d' ▸ d)) ..)) fun _ => rfl
    | _ => rfl
  have sw : ∀ r, r.1 ≠ a → signWith G (seeded a u).2.1 r = signWith G u.2.2.1 r := fun r h => by
    simp only [signWith, Function.update_of_ne h]
  have sa : ∀ r, r.1 = a → signWith G (seeded a u).2.1 r =
      (sig G a.isRight).sign ((sig G a.isRight).keygen u.1).2 r.2.1 r.2.2 := fun r h => by
    simp only [signWith, h, Function.update_self]
  have sg : (gOn (seeded a u) (c :: cs)).signed = _ :=
    (mNext_keeps (a := a) (g := gOn (seeded a u) cs) (c := c)).2.2
  rw [s1] at hf
  refine .inl ⟨⟨?_, fun m => ?_, h6, h5⟩, ?_⟩
  rotate_left 2
  · rw [hrep hA cs c hm, mReply, sd]
    unfold forging
    simp only [s1, h1, hf, Option.orElse_eq_orElse, Option.orElse_none, Option.map_none, Option.isSome_none]
    rcases asked (keysOf G (seeded a u).2.1) u.2.1.2 u.2.2.2 (gOn (seeded a u) cs) c with _ | r
    · rfl
    · by_cases d : r.1 = a
      · simp [d, sa _ d]
      · simp [d, sw _ d]
  · rw [e]
    unfold forging
    simp only [s1, h1, hf, Option.orElse_eq_orElse, Option.orElse_none, Option.map_none, Option.isSome_none]
    split
    · rfl
    · split_ifs <;> rfl
  · rw [e, sg]
    unfold forging
    simp only [s1, h1, hf, Option.orElse_eq_orElse, Option.orElse_none, Option.map_none, Option.isSome_none]
    rcases asked (keysOf G (seeded a u).2.1) u.2.1.2 u.2.2.2 (gOn (seeded a u) cs) c with _ | r
    · exact h2 m
    · by_cases d : r.1 = a
      · simp [d, h2]
      · simp [d, h2, Ne.symm d, Prod.ext_iff]

end Refine.Seed.SessionTop.Proof.Wrap
