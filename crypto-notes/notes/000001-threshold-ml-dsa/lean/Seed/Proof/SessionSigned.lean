import Seed.Proof.SessionSignedSim
import Seed.Proof.SessionKem
/-! # The term Forge, and the claims with real signatures -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK O Rn Sg : Type} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss]

variable (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (real : Bool) (kem : Kem Sd Cn EK DK Ct K)
  (a : Pr ⊕ P)
/-- The seeds with the challenge's in a's place. -/
abbrev seeds (u : Ss × SDraws w Dg Y Ss) : Pr ⊕ P → Ss := Function.update u.2.2 a u.1
theorem keys_seeds (u : Ss × SDraws w Dg Y Ss) :
    Function.update (keysOf sig u.2.2) a ((sig (some a)).keygen u.1).1 = keysOf sig (seeds a u) := by
  funext b
  by_cases e : b = a
  · subst e; simp [keysOf]
  · simp [keysOf, Function.update_of_ne e]
/-- The reduction's answers and state under the signer, with the signer's log. -/
def forging (u : Ss × SDraws w Dg Y Ss) (x : SCall w Dg O Rn Sg)
    (st : Forging (RW kem u.2.1.1).fr Dg O (Msg w Dg O) Sg × List (Msg w Dg O)) :
    x.Reply Y Ss × Forging (RW kem u.2.1.1).fr Dg O (Msg w Dg O) Sg × List (Msg w Dg O) :=
  let W := RW kem u.2.1.1; let vk := keysOf sig (seeds a u)
  let found := st.1.2.2 <|> ((offered vk W.fr u.2.1.2 st.1.1.1 x).find? fun o =>
    o.1 = a ∧ (sig (some a)).verify ((sig (some a)).keygen u.1).1 o.2.1 o.2.2 ∧ o.2.1 ∉ st.1.2.1).map (·.2)
  let answer (s : Option Sg) := sReply sig vk W.fr real u.2.1.2 st.1.1.1 u.2.2 st.1.1.2 s x
  let σ' := (sStep sig vk W.fr u.2.1.2 st.1.1.1 x, said [x] ++ st.1.1.2)
  match asked sig vk W.fr u.2.1.2 st.1.1.1 x with
  | none => (answer none, (σ', st.1.2.1, found), st.2)
  | some r => if r.1.1 ≠ a then (answer (some (signWith sig u.2.2 r.1 r.2)), (σ', st.1.2.1, found), st.2)
    else if found.isSome then (answer none, (σ', st.1.2.1, found), st.2)
    else (answer (some ((sig (some a)).sign ((sig (some a)).keygen u.1).2 r.1.2 r.2)), (σ', r.1.2 :: st.1.2.1, found),
      r.1.2 :: st.2)
abbrev forgingAfter (u : Ss × SDraws w Dg Y Ss) (xs : List (SCall w Dg O Rn Sg)) :=
  Tree.run (forging sig real kem a u) ((({}, []), [], none), []) xs
/-- The reduction holds a forgery. -/
def Won (u : Ss × SDraws w Dg Y Ss) (xs : List (SCall w Dg O Rn Sg)) : Prop :=
  ∃ y ∈ (forgingAfter sig real kem a u xs).1.2.2, (sig (some a)).verify ((sig (some a)).keygen u.1).1 y.1 y.2 ∧
    y.1 ∉ (forgingAfter sig real kem a u xs).2
instance : Fintype (Ss × SDraws w Dg Y Ss) := .ofFinite _
theorem euf_eq (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) : (sig (some a)).euf (toEuf sig real kem a 𝒜) =
    (Tree.prob (fun u xs x => (forging sig real kem a u x (forgingAfter sig real kem a u xs)).1) 𝒜
      fun _ u xs => Won sig real kem a u xs).toReal := by
  unfold Sig.euf
  refine Tree.chance_joined _ _ [] (fun s y => forger sig real kem a y ((sig (some a)).keygen s).1)
    (fun _ => (({}, []), [], none)) (fun _ r => r.2.2.2) (forging sig real kem a) (fun u x s t => ?_) 𝒜 _
    (fun s => ?_) _
  · unfold forger forging
    dsimp only
    rw [keys_seeds]
    rcases asked sig (keysOf sig (seeds a u)) (RW kem u.2.1.1).fr u.2.1.2 s.1.1 x with _ | r
    · rfl
    · dsimp only
      split_ifs
      · rfl
      · rfl
      · rw [lawWith_map, lawWith_call, PMF.pure_map]
  · unfold toEuf
    rw [lawWith_call_seq, PMF.pure_bind]
    rfl

variable {sig real kem a} {u : Ss × SDraws w Dg Y Ss} {xs : List (SCall w Dg O Rn Sg)} {x : SCall w Dg O Rn Sg}
theorem forging_state : (forgingAfter sig real kem a u xs).1.1 =
      (sAfter sig (keysOf sig (seeds a u)) (RW kem u.2.1.1) u.2.1.2 xs, said xs) ∧
    (forgingAfter sig real kem a u xs).1.2.1 = (forgingAfter sig real kem a u xs).2 := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [show forgingAfter sig real kem a u (x :: xs) =
      (forging sig real kem a u x (forgingAfter sig real kem a u xs)).2 from rfl, sAfter_cons, said_cons,
      ← show _ = sAfter sig _ _ _ xs from congrArg Prod.fst ih.1, ← show _ = said xs from congrArg Prod.snd ih.1]
    unfold forging
    dsimp only
    split
    · exact ⟨rfl, ih.2⟩
    · split_ifs
      exacts [⟨rfl, ih.2⟩, ⟨rfl, ih.2⟩, ⟨rfl, congrArg _ ih.2⟩]
theorem won_step (h : Won sig real kem a u xs) : Won sig real kem a u (x :: xs) := by
  obtain ⟨y, hy, h⟩ := h
  unfold Won
  rw [show forgingAfter sig real kem a u (x :: xs) =
    (forging sig real kem a u x (forgingAfter sig real kem a u xs)).2 from rfl]
  unfold forging
  simp only [Option.mem_def.1 hy, Option.orElse_eq_orElse, Option.orElse_some, Option.isSome_some, if_true]
  split
  · exact ⟨y, rfl, h⟩
  · split_ifs <;> exact ⟨y, rfl, h⟩
theorem won_later {zs} (hz : xs <:+ zs) (h : Won sig real kem a u xs) : Won sig real kem a u zs := by
  induction zs with
  | nil => rwa [← List.suffix_nil.1 hz]
  | cons x zs ih => exact (List.suffix_cons_iff.1 hz).elim (fun e => e ▸ h) fun e => won_step (ih e)

theorem forged_le (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) :
    Tree.val (sRep sig (RW kem u.2.1.1) real u.2.1.2 (seeds a u)) (fun _ zs => if ∃ x ys, x :: ys <:+ zs ∧
      Forged sig (keysOf sig (seeds a u)) (RW kem u.2.1.1) u.2.1.2 a ys x then 1 else 0) 𝒜 [] ≤
    Tree.val (fun xs x => (forging sig real kem a u x (forgingAfter sig real kem a u xs)).1)
      (fun _ zs => if Won sig real kem a u zs then 1 else 0) 𝒜 [] := by
  refine Tree.val_couple _ _ _ _ (fun xs => (forgingAfter sig real kem a u xs).1.2.2 = none ∧
    (forgingAfter sig real kem a u xs).2 = signedBy sig (keysOf sig (seeds a u)) (RW kem u.2.1.1) u.2.1.2 a xs ∧
    ¬ Read (RW kem u.2.1.1).fr (sAfter sig (keysOf sig (seeds a u)) (RW kem u.2.1.1) u.2.1.2 xs).book a ∧
    ¬ ∃ x ys, x :: ys <:+ xs ∧ Forged sig (keysOf sig (seeds a u)) (RW kem u.2.1.1) u.2.1.2 a ys x)
    (fun xs h e => absurd e h.2.2.2) (fun xs x ⟨h1, h2, h3, h4⟩ => ?_) 𝒜 []
    ⟨rfl, rfl, by cases a <;> exact notMem_empty _, fun ⟨_, _, h, _⟩ => by simp at h⟩
  have e : forgingAfter sig real kem a u (x :: xs) =
    (forging sig real kem a u x (forgingAfter sig real kem a u xs)).2 := rfl
  obtain ⟨s0, s2⟩ := forging_state (sig := sig) (real := real) (kem := kem) (a := a) (u := u) (xs := xs)
  have s1 := congrArg Prod.fst s0
  have s3 := congrArg Prod.snd s0
  dsimp only at s1 s3
  have kv : keysOf sig (seeds a u) a = ((sig (some a)).keygen u.1).1 := by simp [keysOf]
  rcases hf : (offered (keysOf sig (seeds a u)) (RW kem u.2.1.1).fr u.2.1.2 (forgingAfter sig real kem a u xs).1.1.1
      x).find? fun o => o.1 = a ∧ (sig (some a)).verify ((sig (some a)).keygen u.1).1 o.2.1 o.2.2 ∧
        o.2.1 ∉ (forgingAfter sig real kem a u xs).1.2.1 with _ | o
  swap
  · refine .inr (.inl fun zs hz => won_later hz ?_)
    have ho := List.find?_some hf
    simp only [decide_eq_true_eq] at ho
    unfold Won
    rw [e]
    unfold forging
    simp only [h1, hf, Option.orElse_eq_orElse, Option.orElse_none, Option.map_some, Option.isSome_some, if_true]
    split
    · exact ⟨_, rfl, ho.2.1, s2 ▸ ho.2.2⟩
    · split_ifs <;> exact ⟨_, rfl, ho.2.1, s2 ▸ ho.2.2⟩
  have h5 : ¬ ∃ y ys, y :: ys <:+ x :: xs ∧ Forged sig (keysOf sig (seeds a u)) (RW kem u.2.1.1) u.2.1.2 a ys y := by
    rintro ⟨y, ys, hy, g⟩
    rcases List.suffix_cons_iff.1 hy with c | c
    · cases c
      obtain ⟨-, o, o1, o2, o3, o4⟩ := g
      exact List.find?_eq_none.1 hf o (s1 ▸ o1) (decide_eq_true ⟨o2, kv ▸ o3, by rw [s2, h2]; exact o4⟩)
    · exact h4 ⟨y, ys, c, g⟩
  by_cases h6 : Read (RW kem u.2.1.1).fr
    (sAfter sig (keysOf sig (seeds a u)) (RW kem u.2.1.1) u.2.1.2 (x :: xs)).book a
  · refine .inr (.inr fun zs hz ⟨y, ys, hy, g⟩ => ?_)
    rcases List.suffix_or_suffix_of_suffix hy hz with c | c
    · exact h5 ⟨y, ys, c, g⟩
    · rcases List.suffix_cons_iff.1 c with c | c
      · cases c; exact h5 ⟨_, _, List.suffix_rfl, g⟩
      · exact g.1 (read_later c h6)
  have sd : ∀ s, sReply sig (keysOf sig (seeds a u)) (RW kem u.2.1.1).fr real u.2.1.2
      (sAfter sig (keysOf sig (seeds a u)) (RW kem u.2.1.1) u.2.1.2 xs) (seeds a u) (said xs) s x =
      sReply sig (keysOf sig (seeds a u)) (RW kem u.2.1.1).fr real u.2.1.2
      (sAfter sig (keysOf sig (seeds a u)) (RW kem u.2.1.1) u.2.1.2 xs) u.2.2 (said xs) s x := fun s => by
    cases x with
    | signSeed b =>
      exact ite_congr rfl (fun c => congrArg some (Function.update_of_ne (fun d : b = a => h3 (d ▸ c)) ..)) fun _ => rfl
    | _ => rfl
  have sw : ∀ r c, r.1 ≠ a → signWith sig (seeds a u) r c = signWith sig u.2.2 r c := fun r c h => by
    simp only [signWith, Function.update_of_ne h]
  have sa : ∀ r c, r.1 = a → signWith sig (seeds a u) r c =
      (sig (some a)).sign ((sig (some a)).keygen u.1).2 r.2 c := fun r c h => by
    simp only [signWith, h, Function.update_self]
  rw [s1] at hf
  refine .inl ⟨⟨?_, ?_, h6, h5⟩, ?_⟩
  all_goals
    simp only [e, sRep, signedBy, sd, ← h2]
    unfold forging
    simp only [s1, s3, h1, hf, Option.orElse_eq_orElse, Option.orElse_none, Option.map_none, Option.isSome_none]
    rcases asked sig (keysOf sig (seeds a u)) (RW kem u.2.1.1).fr u.2.1.2
      (sAfter sig (keysOf sig (seeds a u)) (RW kem u.2.1.1) u.2.1.2 xs) x with _ | r
    · rfl
    · by_cases c : r.1.1 = a
      · simp [c, Option.filter_some, sa _ _ c]
      · simp [c, Option.filter_some, sw _ _ c]

theorem keys_meet_le : (Seed.share fun y : SDraws w Dg Y Ss => ¬ Function.Injective fun π => keysOf sig y.2 (.inl π)) ≤
    keysMeet sig := by
  have pair : ∀ π π' : Pr, π ≠ π' → (Seed.share fun y : SDraws w Dg Y Ss => keysOf sig y.2 (.inl π) =
      keysOf sig y.2 (.inl π')) ≤ (sig (some (.inl π))).meets (sig (some (.inl π'))) := fun π π' h => by
    have n : (Sum.inl π' : Pr ⊕ P) ≠ .inl π := fun e => h (Sum.inl.inj e).symm
    let e : SDraws w Dg Y Ss ≃ ((Secrets w × Draws w Dg Y) × ({b : {b : Pr ⊕ P // b ≠ .inl π} // b ≠ ⟨_, n⟩} → Ss)) ×
        Ss × Ss :=
      ((Equiv.refl _).prodCongr (((Equiv.funSplitAt (.inl π) Ss).trans ((Equiv.refl _).prodCongr
        (Equiv.funSplitAt ⟨_, n⟩ Ss))).trans ((Equiv.prodAssoc ..).symm.trans (.prodComm ..)))).trans
        (Equiv.prodAssoc ..).symm
    exact share_le e (fun _ d => ((sig (some (.inl π))).keygen d.1).1 = ((sig (some (.inl π'))).keygen d.2).1)
      fun _ => le_rfl
  have c0 : (0 : ℝ) < Fintype.card (SDraws w Dg Y Ss) := by exact_mod_cast Fintype.card_pos
  calc _ ≤ ∑ d ∈ (univ : Finset Pr).offDiag, Seed.share fun y : SDraws w Dg Y Ss =>
        keysOf sig y.2 (.inl d.1) = keysOf sig y.2 (.inl d.2) := by
        unfold Seed.share
        rw [← sum_div, ← Nat.cast_sum]
        gcongr
        refine le_trans (card_le_card fun y hy => ?_) card_biUnion_le
        obtain ⟨π, π', h⟩ := Function.not_injective_iff.1 ((@mem_filter _ _ (_) _ _).1 hy).2
        exact mem_biUnion.2 ⟨(π, π'), mem_offDiag.2 ⟨mem_univ _, mem_univ _, h.2⟩, by simpa using h.1⟩
    _ ≤ _ := sum_le_sum fun d hd => pair _ _ (mem_offDiag.1 hd).2.2

theorem carries : Carries Y sig kem := by
  intro α real 𝒜 E
  refine (close_unsign sig real kem 𝒜 E).trans ?_
  set rep := fun y : SDraws w Dg Y Ss => sRep sig (RW kem y.1.1) real y.1.2 y.2
  have one : ∀ a, (Tree.prob rep 𝒜 fun _ y xs => ∃ x ys, x :: ys <:+ xs ∧
      Forged sig (keysOf sig y.2) (RW kem y.1.1) y.1.2 a ys x).toReal ≤ (sig (some a)).euf (toEuf sig real kem a 𝒜) :=
    fun a => by
    let e : Ss × SDraws w Dg Y Ss ≃ SDraws w Dg Y Ss × Ss :=
      ⟨fun u => ((u.2.1, seeds a u), u.2.2 a), fun v => (v.1.2 a, v.1.1, Function.update v.1.2 a v.2),
        fun u => by simp, fun v => by simp [seeds]⟩
    rw [euf_eq, ← Tree.prob_comp e]
    exact ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_le_of_equiv (Equiv.refl _) _ _ 𝒜 _ _
      fun u => forged_le 𝒜)
  have sum := (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => Tree.prob_ne_top _ _ _)
    (Tree.prob_exists_le rep 𝒜 univ fun (a : Pr ⊕ P) _ y xs => ∃ x ys, x :: ys <:+ xs ∧
      Forged sig (keysOf sig y.2) (RW kem y.1.1) y.1.2 a ys x)).trans
    ((ENNReal.toReal_sum fun _ _ => Tree.prob_ne_top _ _ _).trans_le (sum_le_sum fun a _ => one a))
  have col := (prob_share rep 𝒜 _).trans_le (keys_meet_le (sig := sig))
  refine le_trans (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_mono _ _ fun _ y xs h => ?_))
    ((toReal_or ..).trans (add_le_add sum col))
  refine or_iff_not_imp_right.2 fun hi => by_contra fun hn => h ⟨not_not.1 hi, fun x ys hx a g => ?_⟩
  exact hn ⟨a, mem_univ _, x, ys, hx, g⟩

theorem unsign_one {o : SCall w Dg O Rn Sg → Bool} {o' : KCall w Dg → Bool} {n : ℕ}
    {𝒜 : SAdversary w Dg Y Ss O Rn Sg α} (hn : 𝒜.Calls o n)
    (h1 : ∀ y, ¬ y.Bare → (o' y).toNat ≤ 1 * (o (.kem y)).toNat := by
      intro y hy
      rcases y with u | _ | _ | _ | _
      · cases u <;> first | exact le_rfl | exact absurd trivial hy
      all_goals exact le_rfl)
    (h2 : ∀ π y y' sg r, (o' (.game (.round π y'))).toNat ≤ 1 * (o (.round π y sg r)).toNat := by
      exact fun _ _ _ _ _ => le_rfl)
    (h3 : ∀ t sg, (o' (.game (.hash (.root t)))).toNat + (o' (.game (.fix t))).toNat ≤ 1 * (o (.fix t sg)).toNat := by
      exact fun _ _ => le_rfl)
    (h4 : ∀ a, (o' (.keySeed a)).toNat ≤ 1 * (o (.signSeed a)).toNat := by exact fun _ => le_rfl) :
    (unsign sig 𝒜).Calls o' n := Nat.one_mul n ▸ unsign_calls sig h1 h2 h3 h4 hn

variable (sig kem) in
theorem asks : Asks Y sig kem := fun _ real a 𝒜 q hq => by
  unfold toEuf forgeOn
  refine Prog.Calls.bind_le (Prog.Calls.call_one _) (fun key => Prog.Calls.sample_bind fun y => Prog.Calls.bind
    (Prog.Calls.serve (k := 1) (fun x st => ?_) hq _) fun _ => Prog.Calls.pure _ 0) (by omega)
  unfold forger
  dsimp only
  split
  · exact Prog.Calls.pure _ _
  · exact Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.call_one _).map)

variable (sig kem) in
theorem sbounds_of (T : (α : Type) → Bool → SAdversary w Dg Y Ss O Rn Sg α → ℝ)
    (hT : ∀ α real (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) E,
      |sPlay sig real kem 𝒜 E - kPlay real kem (unsign sig 𝒜) E| ≤ T α real 𝒜) : SBounds Y sig kem T := by
  intro N B ε η γ hw hγ h1 h2 h3
  obtain ⟨holds, hidden⟩ := kclaim (Y := Y) w kem N B ε η γ hw hγ h1 h2 h3
  have all : ∀ {α} {𝒜 : SAdversary w Dg Y Ss O Rn Sg α} {q}, 𝒜.Calls (fun _ => true) q →
      (unsign sig 𝒜).Calls (fun _ => true) (2 * q) := fun h => unsign_calls sig (by simp) (by simp) (by simp) (by simp) h
  refine ⟨fun real 𝒜 q c n l hq hc hn hl => ?_, fun 𝒜 q c n l m hq hc hn hl hm => ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := holds real _ _ c n l (all hq) (unsign_one hc) (unsign_one hn) (unsign_one hl)
    have cl := fun E => (abs_le.1 (hT _ real 𝒜 E)).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [cl fun _ _ _ σ => TwoRecords σ]
    · linarith [cl fun _ _ z σ => Untrue z σ]
    · linarith [cl fun _ _ z σ => OtherValue z σ]
    · linarith [cl fun _ _ z σ => FalseField z σ]
  · have b := abs_le.1 (hidden _ _ c n l m (all hq) (unsign_one hc) (unsign_one hn) (unsign_one hl) (unsign_one hm))
    have c1 := abs_le.1 (hT _ true 𝒜 fun b _ _ _ => b = true)
    have c2 := abs_le.1 (hT _ false 𝒜 fun b _ _ _ => b = true)
    rw [Fintype.sum_bool, abs_le]
    constructor <;> linarith [b.1, b.2, c1.1, c1.2, c2.1, c2.2]
variable (sig kem) in
theorem sclaim : SClaim Y sig kem := ⟨carries, asks sig kem, sbounds_of sig kem _ carries⟩
end Seed.Session.Real
