import Seed.Proof.LazyGame
/-! # The reductions for real capsules and long-term secrets are lazy -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz
open Classical Common Function Finset Seed.Setup
variable {D Q α β ι F S U V P K Y Sd Cn EK DK C L : Type} {R : Q → Type} {cells : Cells D} [Field F]
  {p : Setup F S U V P}

theorem reads_mapM {a : ℕ} {f : D → ι → Prog Q R β} (l : List ι) (h : ∀ i, Reads cells a (f · i)) :
    Reads cells (l.length * a) fun d => l.mapM (f d) := by
  induction l with
  | nil => exact reads_pure _
  | cons i l ih =>
    simp only [List.mapM_cons]
    exact Reads.mono (Reads.bind (h i) fun b => Reads.bind (b := 0) ih fun bs => reads_pure (b :: bs))
      (by simp [Nat.succ_mul, Nat.add_comm])
theorem calls_mapM {a : ℕ} {o : Q → Bool} {f : ι → Prog Q R β} (l : List ι) (h : ∀ i, (f i).Calls o a) :
    (l.mapM f).Calls o (l.length * a) := by
  induction l with
  | nil => exact Prog.Calls.pure _ _
  | cons i l ih =>
    simp only [List.mapM_cons]
    exact (h i).bind_le (fun b => ih.bind fun bs => Prog.Calls.pure (b :: bs) 0) (by simp [Nat.succ_mul, Nat.add_comm])
theorem calls_bind_leaves {o : Q → Bool} {t : Prog Q R α} {f : α → Prog Q R β} {A : α → Prop} {a b : ℕ}
    (ht : t.Calls o a) (hA : Leaves A t) (hf : ∀ x, A x → (f x).Calls o b) : (t >>= f).Calls o (a + b) := by
  induction t generalizing a with
  | ret x => exact (hf x hA).mono (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (ht x) (hA x)
  | ask x k ih =>
    refine ⟨ht.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (ht.2 r) (hA r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := ht.1; omega]
/-- Counting calls under a host whose states keep I. -/
theorem calls_serve {Q' σ : Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {c n : ℕ} {I : σ → Prop}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hI : ∀ x s, I s → Leaves (fun r => I r.2) (h x s))
    (hh : ∀ x s, I s → (h x s).Calls o' (c * (o x).toNat)) {t : Prog Q R α} (ht : t.Calls o n) (s : σ) (hs : I s) :
    (t.serve h s).Calls o' (c * n) := by
  induction t generalizing n s with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (ht b) s hs
  | ask x f ih =>
    refine (calls_bind_leaves (hh x s hs) (hI x s hs) fun r hr => ih r.1 (ht.2 r.1) r.2 hr).mono ?_
    rw [← Nat.mul_add, Nat.add_sub_cancel' ht.1]

/-- The records of a reached state, with those of forged ciphertexts, name parties of the committee alone. -/
def RInside (σ : p.RState K C) : Prop :=
  Inside σ.1 ∧ ∀ s, ∀ X ∈ σ.2 s, X.listed ⊆ p.committee s ∧ #X.listed = 2 * p.f s + 1
theorem rInside_init : RInside (({}, fun _ => none) : p.RState K C) := ⟨inside_init, fun _ _ h => by simp at h⟩
theorem RInside.step {σ : p.RState K C} (h : RInside σ) (rule) (x : p.RCall K C) : RInside (rStep rule x σ) := by
  cases x with
  | game y => cases y <;> first | exact ⟨h.1.step _ _, h.2⟩ | exact h
  | fix s X =>
    have hi := h.1.step rule (.fix s (shape X))
    refine ⟨hi, fun s' X' hX => ?_⟩
    simp only [rStep] at hX
    split_ifs at hX with c
    · by_cases e : s' = s
      · subst e
        obtain rfl : X = X' := by simpa using hX
        have : (Setup.step σ.1 rule (.fix s' (shape X))).fix s' = some (shape X) := by
          have c1 := c.1
          unfold Setup.step at c1 ⊢
          split_ifs at c1 ⊢
          · simp only [move] at c1 ⊢
            split_ifs at c1 ⊢ <;> first | exact absurd c.2 c1 | simp
          · exact absurd c.2 c1
        exact hi.fix s' _ this
      · exact h.2 s' X' (by simpa [update_of_ne e] using hX)
    · exact h.2 s' X' hX
  | _ => exact h
theorem forged_length {σ : p.RState K C} (h : RInside σ) (s : S) (j : F) :
    (((σ.2 s).map fun X => (X.listed ∩ X.forged).toList.filterMap fun h => X.capsule j h).getD []).length ≤
      min (#(p.committee s)) (2 * p.f s + 1) := by
  cases hx : σ.2 s with
  | none => simp
  | some X =>
    have := h.2 s X hx
    refine (List.length_filterMap_le _ _).trans ?_
    rw [length_toList]
    exact le_min (card_le_card (inter_subset_left.trans this.1)) (this.2 ▸ card_le_card inter_subset_left)

theorem knows_rVote {ω : D → p.Draws K Y} {m N : ℕ} [Fintype V] (hω : Drawn cells m ω) (hN : ∀ s, #(p.committee s) ≤ N)
    {σ : p.RState K C} (hσ : RInside σ) (s : S) (v : V) (j : F) (φ : C → K) : Knows cells ((N + 1) * (m + m)) fun d =>
      rVote (ω d) (fun h o => o.elim ((ω d).secret (.capsule s j h)) φ) σ s v j := by
  unfold rVote
  cases hd : σ.1.deal s with
  | none => exact knows_const fun _ => none
  | some E =>
    cases hx : σ.2 s with
    | none => exact knows_const fun _ => none
    | some X =>
      refine ((knows_on (a := m + m) (places E (shape (K := K) X) j) (g := fun d h => rDerived (ω d)
        (fun h o => o.elim ((ω d).secret (.capsule s j h)) φ) X s v j h) fun h _ => ?_).of_fixes
          fun d d' e => funext fun h => ?_).mono ?_
      · unfold rDerived
        refine knows_ite _ (knows_trueKey hω s v j 0) ?_
        generalize (if h ∈ X.forged then X.capsule j h else none) = o
        cases o with
        | none => exact (hω.secret _).bind (f := fun κ d => (ω d).key s v j h κ) fun κ => hω.key s v j h κ
        | some ct => exact (hω.key s v j h _).mono (by omega)
      · have := congrFun e h
        simp only [Option.bind_some]
        split_ifs with c
        exacts [by simpa [c.2] using this, rfl]
      · refine Nat.mul_le_mul_right _ ?_
        unfold places
        split_ifs
        exacts [by simp, ((card_le_card (hσ.2 s X hx).1).trans (hN s)).trans (Nat.le_succ _)]

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
  [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype L] [Nonempty L] (kem : Seed.Kem Sd Cn EK DK C K)
  (rule : p.State K → S → V → Bool → Prop)

/-- A host may keep a value k that it read at its start. -/
theorem serve_kept {Q' σ κ β : Type} {R' : Q' → Type} (g : κ → (x : Q) → σ → Prog Q' R' (R x × σ)) (k : κ)
    (t : Prog Q R α) (s : σ) (f : α × σ → Prog Q' R' β) : t.serve (g k) s >>= f =
      t.serve (fun x (u : κ × σ) => (fun r => (r.1, u.1, r.2)) <$> g u.1 x u.2) (k, s) >>= fun r => f (r.1, r.2.2) := by
  rw [← serve_abs (k, ·) (h := g k) (fun _ _ => rfl), bind_map_left]

theorem toFresh_lazy : Local ((Cells.table P (.one L)).prod (.table L (.one (Sd × K)))) (whole _) (fun _ => 3)
    (Fintype.card P)
    (toFresh (p := p) (K := K) (Y := Y) (Sd := Sd) (Cn := Cn) (EK := EK) (C := C) (L := L) (α := α) rule) := by
  let g (T : L → Sd × K) (sec : P → L) (x : p.LCall K C L) (σ : p.RState K C) :
      Prog (p.RCall K C) (RCall.Reply Y Sd Cn EK) (x.Reply Y Sd Cn EK × p.RState K C) := match x with
    | .real y => (·, rStep rule y σ) <$> call y
    | .longTerm a => pure (if a ∈ σ.1.corrupt then some (sec a) else none, σ)
    | .hash l => match owner σ.1.corrupt sec l with
      | none => pure (T l, σ)
      | some a => do
        let sd : Option Sd ← call (R := RCall.Reply Y Sd Cn EK) (.kemSeed a)
        let k : Option K ← call (R := RCall.Reply Y Sd Cn EK) (.game (.secret (.own a)))
        pure ((sd.getD (T l).1, k.getD (T l).2), σ)
  refine local_of ⟨(P → L) × p.RState K C, fun e => pure (e.1, {}, fun _ => none),
    fun e x u => (fun r => (r.1, u.1, r.2)) <$> g e.2 u.1 x u.2, fun _ o => pure o.1, fun _ => True,
    fun 𝒜 => congrArg _ (funext fun e => ?_), ⟨(Classical.arbitrary _, {}, fun _ => none), trivial⟩, fun _ => trivial,
    fun _ _ _ _ => leaves_true _, ?_, fun x u _ => Reads.map ?_ _, fun r => reads_pure _⟩
  · refine Eq.trans ?_ (serve_kept (g e.2) e.1 𝒜 _ fun o => pure o.1)
    rfl
  · simpa using (knows_all (a := 1) fun a => ((knows_one L).row a).fst).map
      (fun s : P → L => (s, (({}, fun _ => none) : p.RState K C))) _ _
  cases x with
  | real y => exact reads_const (a := 3) (brief_ask _ _)
  | longTerm a => exact reads_pure _
  | hash l =>
    have h2 : Knows ((Cells.table P (.one L)).prod (.table L (.one (Sd × K)))) 1 fun e => e.2 l :=
      ((knows_one (Sd × K)).row l).snd
    simp only [g]
    cases owner u.2.1.corrupt u.1 l with
    | none => exact (h2.map (·, u.2)).mono (by omega) _ _
    | some a =>
      exact Reads.bind (b := 2) (reads_call _) fun sd => Reads.bind (b := 1) (reads_call _) fun k =>
        h2.map (fun y => ((Option.getD sd y.1, Option.getD k y.2), u.2)) _ _

theorem cca_calls (𝒜 : p.RAdversary K Y Sd Cn EK C α) (n M : ℕ) (real c ek x) (hM : ∀ s, 2 * p.f s + 1 ≤ M)
    (hn : 𝒜.Calls (· matches .game (.vote ..)) n) :
    (Setup.toCca (kem := kem) rule real 𝒜 c ek x).Calls (fun _ => true) (M * n) := by
  refine Prog.Calls.sample_bind fun r => Prog.Calls.bind_le (calls_serve (I := fun st => RInside st.1)
    (fun y st h => ?_) (fun y st h => ?_) hn _ rInside_init) (fun _ => Prog.Calls.pure _ 0) le_rfl
  · have := h.step rule y
    cases y with
    | game z => cases z <;> first | exact this | exact leaves_map _ fun _ => this
    | _ => exact this
  · cases y with
    | game z =>
      cases z with
      | vote s v j =>
        refine (calls_mapM (a := 1) _ fun ct => Prog.Calls.ite (Prog.Calls.ite (Prog.Calls.pure _ _)
          (Prog.Calls.call_one _)).map (Prog.Calls.pure _ _)).map.mono ?_
        simpa using ((forged_length (h.step rule _) s j).trans (min_le_right _ _)).trans (hM s)
      | _ => exact Prog.Calls.pure _ _
    | _ => exact Prog.Calls.pure _ _

theorem cca_lazy {N : ℕ} (hN : ∀ s, #(p.committee s) ≤ N) (real c ek x) :
    Local ((gameCells K Y p).prod <| (Cells.table P (.one Sd)).prod (.table S (.table F (.table F (.one Cn)))))
      (whole _) (cost (fun | .game y => !isHash y | x => x matches .fix ..) (3 * gameReads V N) 2) 0
      fun 𝒜 : p.RAdversary K Y Sd Cn EK C α => Setup.toCca (kem := kem) rule real 𝒜 c ek x := by
  let cells := (gameCells K Y p).prod <| (Cells.table P (.one Sd)).prod (.table S (.table F (.table F (.one Cn))))
  have hs : ∀ a, Knows cells 1 fun r => r.2.1 a := fun a => ((knows_one Sd).row a).fst.snd
  have hc : ∀ s j h, Knows cells 1 fun r => r.2.2 s j h := fun s j h =>
    ((((knows_one Cn).row h).row j).row s).snd.snd
  have hcap : ∀ s j h, Knows cells 2 fun r => if (s, j, h) = c then x else
      if p.party s j = p.party c.1 c.2.1 then kem.encaps ek (r.2.2 s j h) else capsuleOf p kem r s j h := fun s j h =>
    knows_ite _ (knows_const _) (knows_ite _ (((hc s j h).map _).mono (by omega))
      (((hs (p.party s j)).pair (hc s j h)).map fun y => kem.encaps (kem.keygen y.1).1 y.2))
  have h0 := (drawn (p := p) (K := K) (Y := Y)).fst
    (cells' := (Cells.table P (.one Sd)).prod (.table S (.table F (.table F (.one Cn)))))
  have hω : Drawn cells 2 fun r : p.RDraws K Y Sd Cn => { r.1 with secret := fun
      | .own a => r.1.secret (.own a)
      | .capsule s j h => (if (s, j, h) = c then x else if p.party s j = p.party c.1 c.2.1 then
          kem.encaps ek (r.2.2 s j h) else capsuleOf p kem r s j h).2 } :=
    ⟨fun n => by cases n; exacts [(h0.secret _).mono (by omega), (hcap _ _ _).map Prod.snd],
      fun s i => (h0.part s i).mono (by omega), fun s i => (h0.coef s i).mono (by omega),
      fun s v j h κ => (h0.key s v j h κ).mono (by omega), fun s v j h κ => (h0.pad s v j h κ).mono (by omega),
      fun s u y => (h0.seed s u y).mono (by omega), fun s u => (h0.freshSeed s u).mono (by omega),
      fun s v => (h0.freshTail s v).mono (by omega)⟩
  have l := spare (V := V) (m := 1) (N := N)
  refine local_of ⟨p.RState K C × Bool × Bool, fun _ => pure (({}, fun _ => none), false, false), _,
    fun _ o => pure o.2.2.1, fun st => RInside st.1, fun 𝒜 => rfl, ⟨(_, false, false), rInside_init⟩,
    fun _ => rInside_init,
    fun r y st h => ?_, reads_pure _, fun y st h => ?_, fun _ => reads_pure _⟩
  · have := h.step rule y
    cases y with
    | game z => cases z <;> first | exact this | exact leaves_map _ fun _ => this
    | _ => exact this
  · have hi := h.step rule y
    cases y with
    | game z =>
      have := knows_cost hω hN hi.1 real z
      cases z with
      | vote s v j =>
        show Reads _ (3 * gameReads V N) _
        dsimp only
        refine Reads.mono (Reads.mapKnows (reads_mapM (a := 1) _ fun ct => reads_ite _
          (reads_const (brief_map (brief_ite _ (brief_pure _) (brief_call _)) _))
          ((hs (p.party s j)).map (fun sd => (ct, kem.decaps (kem.keygen sd).2 ct)) _ _))
          fun ks => (knows_rVote hω hN hi s v j _).map fun a => (a, _)) ?_
        have := ((forged_length hi s j).trans (min_le_left _ _)).trans (hN s)
        omega
      | fix s X => dsimp only; exact reads_pure _
      | hashKey s v j i κ => dsimp only; exact ((h0.key s v j i κ).map fun a => (a, _)).mono (by simp [cost, isHash]) _ _
      | _ => dsimp only; exact (this.map fun a => (a, _)).mono (by simp [cost, isHash]; try omega) _ _
    | fix s X =>
      show Reads _ (3 * gameReads V N) _
      dsimp only
      exact ((knows_reply hω hN hi.1 real (.fix s (shape X))).map fun a => (a, _)).mono (by omega) _ _
    | capsule s j i => dsimp only; exact (hcap s j i).map (fun a => (a.1, _)) _ _
    | kemSeed a =>
      dsimp only
      exact ((knows_ite _ ((hs a).map some) (knows_const none)).map fun o => (o, _)).mono one_le_two _ _
    | publicKey a =>
      dsimp only
      exact ((knows_ite _ (knows_const ek) ((hs a).map fun sd => (kem.keygen sd).1)).map fun o => (o, _)).mono
        one_le_two _ _
    | coins s j i =>
      dsimp only
      exact ((knows_ite _ ((hc s j i).map some) (knows_const none)).map fun o => (o, _)).mono one_le_two _ _

theorem capsules (N : ℕ) : CapsulesLazy Y L p kem N := fun _ rule =>
  ⟨fun hN => cca_lazy kem rule hN, cca_calls kem rule, toFresh_lazy rule⟩
end Seed.Lz
