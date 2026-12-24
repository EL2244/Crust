import Seed.Proof.CapsulesHead
/-! # The reduction's game

The reduction for the capsule c plays the second world with the key κ in place of c's key. It raises its flag when κ is
called or decapsulated at c's place while c is hidden. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Caps
open Classical Finset Common Hide
open scoped ENNReal
variable {F S U V P K Y Sd Cn EK DK C α : Type} [Field F] {p : Setup F S U V P} (kem : Kem Sd Cn EK DK C K)
variable (c : S × F × F)

/-- The draws with each capsule's secret the KEM's key, but κ for c. -/
def withKey (r : p.RDraws K Y Sd Cn) (κ : K) : p.Draws K Y := { r.1 with
  secret := fun | .own a => r.1.secret (.own a) | .capsule s j h => if (s, j, h) = c then κ else (cap p kem r.2 s j h).2 }
variable (p) in
/-- Decapsulation, with κ for c's own ciphertext. -/
def decWith (t : Seeds F S P Sd Cn) (κ : K) (a : P) (ct : C) : K :=
  if a = p.party c.1 c.2.1 ∧ ct = (cap p kem t c.1 c.2.1 c.2.2).1 then κ else dec kem t a ct
def wReply (r : p.RDraws K Y Sd Cn) (κ : K) (σ : p.RState K C) : (x : p.RCall K C) → x.Reply Y Sd Cn EK
  | .game (.vote s v j) => vote0 (withKey kem c r κ) (decWith p kem c r.2 κ) σ s v j
  | .game (.fix ..) => none
  | .game y => reply σ.1 false (withKey kem c r κ) y
  | .fix s X => reply σ.1 false (withKey kem c r κ) (.fix s (shape X))
  | .capsule s j h => (cap p kem r.2 s j h).1
  | .kemSeed a => if a ∈ σ.1.corrupt ∧ a ≠ p.party c.1 c.2.1 then some (r.2.1 a) else none
  | .publicKey a => (kem.keygen (r.2.1 a)).1
  | .coins s j h => if h ∈ σ.1.exposed s ∧ (s, j, h) ≠ c then some (r.2.2 s j h) else none
/-- The call holds κ at c's place, or a forged ciphertext there decapsulates to κ. -/
def Meets (t : Seeds F S P Sd Cn) (κ : K) (σ : p.RState K C) : p.RCall K C → Prop
  | .game (.hashKey s _ j h κ') => (s, j, h) = c ∧ κ' = κ
  | .game (.vote s _ j) => (s, j) = (c.1, c.2.1) ∧ ∃ X ∈ σ.2 s, c.2.2 ∈ X.forged ∧ ∃ ct ∈ X.capsule j c.2.2,
      ct ≠ (cap p kem t c.1 c.2.1 c.2.2).1 ∧ (∃ h ∈ X.listed ∩ X.forged, X.capsule j h = some ct) ∧
        dec kem t (p.party c.1 c.2.1) ct = κ
  | _ => False
def Flag (t : Seeds F S P Sd Cn) (κ : K) (xs : List (p.RCall K C)) : Prop := ∃ x ys, x :: ys <:+ xs ∧
  ¬ Known (rafter (x :: ys)).1 (.capsule c.1 c.2.1 c.2.2) ∧ Meets kem c t κ (rafter (x :: ys)) x

theorem flag_cons (t : Seeds F S P Sd Cn) (κ : K) (x : p.RCall K C) (xs : List (p.RCall K C)) :
    Flag kem c t κ (x :: xs) ↔ Flag kem c t κ xs ∨
      ¬ Known (rafter (x :: xs)).1 (.capsule c.1 c.2.1 c.2.2) ∧ Meets kem c t κ (rafter (x :: xs)) x := by
  constructor
  · rintro ⟨y, ys, hs, h⟩
    rcases List.suffix_cons_iff.1 hs with e | hs
    · cases e; exact .inr h
    · exact .inl ⟨y, ys, hs, h⟩
  · rintro (⟨y, ys, hs, h⟩ | h)
    · exact ⟨y, ys, hs.trans (List.suffix_cons x xs), h⟩
    · exact ⟨x, xs, List.suffix_rfl, h⟩

variable (p) in
/-- The draws with the challenge's key seed and coins at c. -/
def plant (r : p.RDraws K Y Sd Cn) (sd : Sd) (cn : Cn) : p.RDraws K Y Sd Cn :=
  (r.1, Function.update r.2.1 (p.party c.1 c.2.1) sd, fun s j h => if (s, j, h) = c then cn else r.2.2 s j h)

/-- The key that the challenge holds. -/
def held (b : Bool) (z : p.RDraws K Y Sd Cn × K) : K := if b then (cap p kem z.1.2 c.1 c.2.1 c.2.2).2 else z.2

/-- The reduction's step as a function of the planted draws. -/
def hostStep (r : p.RDraws K Y Sd Cn) (κ : K) (y : p.RCall K C) (st : p.RState K C × Bool × Bool) :
    y.Reply Y Sd Cn EK × p.RState K C × Bool × Bool :=
  let σ' := rStep Safe y st.1
  let stop := st.2.2 || Known σ'.1 (.capsule c.1 c.2.1 c.2.2) || (p.party c.1 c.2.1 ∈ σ'.1.corrupt)
  (wReply kem c r κ σ' y, σ', st.2.1 || (!stop && decide (Meets kem c r.2 κ σ' y)), stop)

theorem host_state (r : p.RDraws K Y Sd Cn) (κ : K) (xs : List (p.RCall K C)) :
    let st := xs.foldr (fun x s => (hostStep (Y := Y) kem c r κ x s).2) (({}, fun _ => none), false, false)
    st.1 = rafter xs ∧ (st.2.2 = true → Known (rafter xs).1 (.capsule c.1 c.2.1 c.2.2)) ∧
      (st.2.1 = true ↔ Flag kem c r.2 κ xs) := by
  induction xs with
  | nil => exact ⟨rfl, nofun, by simp [Flag]⟩
  | cons x xs ih =>
    have g := (rafter_keeps (List.suffix_cons x xs)).1
    have e : rStep Safe x (rafter xs) = rafter (x :: xs) := rfl
    simp only [List.foldr_cons] at ih ⊢
    generalize xs.foldr (fun x s => (hostStep (Y := Y) kem c r κ x s).2) (({}, fun _ => none), false, false) = st at ih ⊢
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [hostStep, h1, e, flag_cons, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, h3, true_and]
    refine ⟨?_, or_congr_right (and_congr_left fun _ => ⟨fun a => a.1.2, fun a => ⟨⟨?_, a⟩, fun b => a (.inl b)⟩⟩)⟩
    · rintro ((a | a) | a)
      exacts [g.known (h2 a), a, .inl a]
    · exact Bool.eq_false_iff.2 fun b => a (g.known (h2 b))

theorem vote_congr (ω : p.Draws K Y) (d d' : P → C → K) (σ : p.RState K C) (s : S) (v : V) (j : F)
    (h : ∀ X ∈ σ.2 s, ∀ k ∈ X.listed ∩ X.forged, ∀ ct ∈ X.capsule j k, d (p.party s j) ct = d' (p.party s j) ct) :
    vote0 ω d σ s v j = vote0 ω d' σ s v j := by
  funext k
  simp only [vote0]
  refine Option.bind_congr fun D _ => Option.bind_congr fun X hX => ?_
  split_ifs with hv
  · congr 1
    unfold derived0
    by_cases hc : k ≠ 0 ∧ k ∈ X.forged
    · rw [if_pos hc]
      cases hct : X.capsule j k with
      | none => rfl
      | some ct =>
        have : k ∈ X.listed := by
          have := hv.2; unfold places at this; split_ifs at this
          · exact absurd (mem_singleton.1 this) hc.1
          · exact this
        simp only [h X hX k (mem_inter.2 ⟨this, hc.2⟩) ct hct]
    · rw [if_neg hc]
  · rfl

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y]
  [Nonempty Y] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]

/-- The chance that the reduction raises its flag, on the planted draws and the uniform key. -/
def raised (b : Bool) (𝒜 : p.RAdversary K Y Sd Cn EK C α) : ℝ≥0∞ :=
  Tree.prob (fun (z : p.RDraws K Y Sd Cn × K) xs x => wReply kem c z.1 (held kem c b z) (rafter (x :: xs)) x) 𝒜
    fun _ z xs => Flag kem c z.1.2 (held kem c b z) xs

variable (p) in
def replant : ((Sd × Cn × K) × p.RDraws K Y Sd Cn) ≃ (p.RDraws K Y Sd Cn × K) × Sd × Cn where
  toFun z := ((plant p c z.2 z.1.1 z.1.2.1, z.1.2.2), z.2.2.1 (p.party c.1 c.2.1), z.2.2.2 c.1 c.2.1 c.2.2)
  invFun y := ((y.1.1.2.1 (p.party c.1 c.2.1), y.1.1.2.2 c.1 c.2.1 c.2.2, y.1.2), plant p c y.1.1 y.2.1 y.2.2)
  left_inv z := by
    simp only [plant, Function.update_self, if_true, Function.update_idem, Function.update_eq_self]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun s => funext fun j => funext fun h => ?_)))
    dsimp only; split_ifs with e
    · rw [← e]
    · rfl
  right_inv y := by
    simp only [plant, Function.update_self, if_true, Function.update_idem, Function.update_eq_self]
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun s => funext fun j => funext fun h => ?_))) rfl) rfl
    dsimp only; split_ifs with e
    · rw [← e]
    · rfl

theorem cca_eq (b : Bool) (𝒜 : p.RAdversary K Y Sd Cn EK C α) :
    kem.cca (toCca (kem := kem) Safe false 𝒜 c) b = (raised kem c b 𝒜).toReal := by
  unfold Kem.cca toCca
  dsimp only
  refine (Tree.odds_served _ _ (fun z => hostStep kem c (replant p c z).1.1 (held kem c b (replant p c z).1))
    (fun d r y st => ?_) _ (fun st => st.2.1) 𝒜).trans ?_
  · obtain ⟨sd, cn, u⟩ := d
    have hcap : ∀ s j h, cap p kem (plant p c r sd cn).2 s j h = if (s, j, h) = c then kem.encaps (kem.keygen sd).1 cn
        else if p.party s j = p.party c.1 c.2.1 then kem.encaps (kem.keygen sd).1 (r.2.2 s j h)
        else capsuleOf p kem r s j h := fun s j h => by
      simp only [cap, plant, capsuleOf]
      split_ifs with h1 h2
      · subst h1; simp
      · simp [h2]
      · rw [Function.update_of_ne h2]
    have hc : cap p kem (plant p c r sd cn).2 c.1 c.2.1 c.2.2 = kem.encaps (kem.keygen sd).1 cn := by
      rw [hcap, if_pos rfl]
    have hκ : held kem c b (plant p c r sd cn, u) = if b = true then (kem.encaps (kem.keygen sd).1 cn).2 else u := by
      simp only [held, hc]
    show Tree.Gives _ _ (hostStep kem c (plant p c r sd cn) (held kem c b (plant p c r sd cn, u)) y st)
    rw [hκ]
    dsimp only
    generalize (if b = true then (kem.encaps (kem.keygen sd).1 cn).2 else u) = κ
    have hω : ({ r.1 with secret := fun | .own a => r.1.secret (.own a) | .capsule s j h => (if (s, j, h) = c then
          ((kem.encaps (kem.keygen sd).1 cn).1, κ) else if p.party s j = p.party c.1 c.2.1 then
          kem.encaps (kem.keygen sd).1 (r.2.2 s j h) else capsuleOf p kem r s j h).2 } : p.Draws K Y) =
        withKey kem c (plant p c r sd cn) κ := by
      refine congrArg (fun f => ({ r.1 with secret := f } : p.Draws K Y)) (funext fun n => ?_)
      cases n with
      | own => rfl
      | capsule s j h => simp only [hcap]; split_ifs <;> rfl
    have flat : ∀ (a b : Bool) (q : Prop) [Decidable q], ¬ q → a = (a || (b && decide q)) := fun a b q _ h => by simp [h]
    dsimp only at hω
    have same : ∀ {β : Type} {O : C → K} {a a' : β}, a = a' → Tree.Gives O (pure a) a' := fun e => e ▸ .pure _
    cases y with
    | game w =>
      cases w with
      | vote s v j =>
        let g (ct : C) : K := decWith p kem c (plant p c r sd cn).2 κ (p.party s j) ct
        have run := Tree.Gives.mapM (O := fun ct => if ct = (kem.encaps (kem.keygen sd).1 cn).1 then
            Classical.choice ‹Nonempty K› else kem.decaps (kem.keygen sd).2 ct)
          (fun ct => if p.party s j = p.party c.1 c.2.1 then (fun k => (ct, k)) <$>
            (if ct = (kem.encaps (kem.keygen sd).1 cn).1 then pure κ else call ct)
            else pure (ct, kem.decaps (kem.keygen (r.2.1 (p.party s j))).2 ct)) (fun ct => (ct, g ct)) (fun ct => by
          simp only [g, decWith, hc]
          by_cases h1 : p.party s j = p.party c.1 c.2.1
          · rw [if_pos h1]
            refine Tree.Gives.map _ ?_
            by_cases h2 : ct = (kem.encaps (kem.keygen sd).1 cn).1
            · rw [if_pos h2, if_pos ⟨h1, h2⟩]; exact .pure _
            · have := Tree.Gives.call (O := fun ct => if ct = (kem.encaps (kem.keygen sd).1 cn).1 then
                Classical.choice ‹Nonempty K› else kem.decaps (kem.keygen sd).2 ct) ct
              rw [if_neg h2] at this
              rw [if_neg h2, if_neg fun a => h2 a.2]
              simpa only [dec, plant, h1, Function.update_self] using this
          · rw [if_neg h1, if_neg fun a => h1 a.1]
            simp only [dec, plant, Function.update_of_ne h1]
            exact .pure _)
        refine (Tree.Gives.map _ (run _)).trans (congrArg (fun a => PMF.pure (a, ())) ?_)
        refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl))
        · show rVote _ _ _ s v j = vote0 _ _ _ s v j
          refine (vote_elim _ _ _ s v j).trans ?_
          erw [hω]
          refine vote_congr _ _ _ _ s v j fun X hX k hk ct hct => ?_
          have hm : ct ∈ (X.listed ∩ X.forged).toList.filterMap fun h => X.capsule j h :=
            List.mem_filterMap.2 ⟨k, mem_toList.2 hk, hct⟩
          rw [show (rStep Safe (.game (.vote s v j)) st.1).2 s = some X from hX]
          simp only [Option.map_some, Option.getD_some]
          obtain ⟨a, ha⟩ : ∃ a, List.find? (fun x : C × K => decide (x.1 = ct))
              (((X.listed ∩ X.forged).toList.filterMap fun h => X.capsule j h).map fun ct => (ct, g ct)) = some a :=
            Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨(ct, g ct), List.mem_map_of_mem hm, by simp⟩)
          obtain ⟨ct', -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some ha)
          have : ct' = ct := by simpa using List.find?_some ha
          rw [ha, this]; rfl
        · show (st.2.1 || (_ && decide _)) = (st.2.1 || (_ && decide _))
          congr 2
          refine decide_eq_decide.2 (and_congr_right fun hs => ?_)
          have hp : p.party s j = p.party c.1 c.2.1 := by cases hs; rfl
          cases hX : (rStep Safe (.game (.vote s v j)) st.1).2 s with
          | none => simp
          | some X =>
            have hg : ∀ ct, ct ≠ (kem.encaps (kem.keygen sd).1 cn).1 →
                g ct = dec kem (plant p c r sd cn).2 (p.party c.1 c.2.1) ct := fun ct hn => by
              simp only [g, decWith, hc, hn, and_false, if_false, hp]
            simp only [Option.bind_some, Option.map_some, Option.getD_some, Option.mem_def, Option.some.injEq,
              exists_eq_left', hc, Option.any_eq_true, decide_eq_true_eq, List.mem_map, List.mem_filterMap,
              mem_toList, Prod.mk.injEq]
            constructor
            · rintro ⟨ct, h1, h2, ct', h3, rfl, h4⟩
              split_ifs at h1 with h5
              exact ⟨h5, ct', h1, h2, h3, (hg ct' h2).symm.trans h4⟩
            · rintro ⟨h5, ct, h1, h2, h3, h4⟩
              exact ⟨ct, by rw [if_pos h5, h1], h2, ct, h3, rfl, (hg ct h2).trans h4⟩
      | hashKey s v j h k =>
        refine same (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
        show (st.2.1 || (_ && decide _)) = (st.2.1 || (_ && decide _))
        congr 2
        exact decide_eq_decide.2 Iff.rfl
      | fix => exact same (Prod.ext rfl (Prod.ext rfl (Prod.ext (flat _ _ _ not_false) rfl)))
      | _ =>
        refine same (Prod.ext ?_ (Prod.ext rfl (Prod.ext (flat _ _ _ not_false) rfl)))
        first | rfl | (dsimp only; erw [hω]; all_goals rfl)
    | fix s X =>
      refine same (Prod.ext ?_ (Prod.ext rfl (Prod.ext (flat _ _ _ not_false) rfl)))
      dsimp only; erw [hω]; rfl
    | capsule s j h =>
      refine same (Prod.ext ?_ (Prod.ext rfl (Prod.ext (flat _ _ _ not_false) rfl)))
      show _ = (cap p kem (plant p c r sd cn).2 s j h).1
      rw [hcap]; split_ifs <;> rfl
    | kemSeed a =>
      refine same (Prod.ext ?_ (Prod.ext rfl (Prod.ext (flat _ _ _ not_false) rfl)))
      show _ = if _ then some (Function.update r.2.1 (p.party c.1 c.2.1) sd a) else none
      split_ifs with h
      · rw [Function.update_of_ne h.2]
      · rfl
    | publicKey a =>
      refine same (Prod.ext ?_ (Prod.ext rfl (Prod.ext (flat _ _ _ not_false) rfl)))
      show _ = (kem.keygen (Function.update r.2.1 (p.party c.1 c.2.1) sd a)).1
      dsimp only
      split_ifs with h
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h]
    | coins s j h =>
      refine same (Prod.ext ?_ (Prod.ext rfl (Prod.ext (flat _ _ _ not_false) rfl)))
      show _ = if _ then some (if (s, j, h) = c then cn else r.2.2 s j h) else none
      dsimp only
      by_cases e : (s, j, h) = c <;> simp [e]
  · congr 1
    rw [raised, ← Tree.prob_comp (replant p c)]
    unfold Tree.prob
    congr 1
    refine Finset.sum_congr rfl fun z _ => Tree.val_stop _ _ _ _ (fun xs x => ?_) (fun xs => ?_) 𝒜
    · exact congrArg (fun σ => wReply kem c _ _ (rStep Safe x σ) x) (host_state kem c _ _ xs).1
    · exact (host_state kem c _ _ xs).2.2
end Seed.Setup.Caps
