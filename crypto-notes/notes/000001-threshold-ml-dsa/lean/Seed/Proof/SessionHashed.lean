import Seed.Proof.SessionHashedReads
import Seed.Proof.SessionSeeded
import Seed.Proof.Sig
/-! # The claims with signatures on digests -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK X O Rn Sg Dp : Type} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss]

variable (sig : Option (Pr ⊕ P) → Sig Ss VK SK Dp Rn Sg) (real : Bool) (kem : Kem Sd Cn EK DK Ct K)
variable (H : Msg w Dg O → Dp) (a : Pr ⊕ P)
/-- The reduction holds a forgery on a digest. -/
def WonD (u : Ss × SDraws w Dg Y Ss) (xs : List (SCall w Dg O Rn Sg)) : Prop :=
  ∃ y ∈ (forgingAfter (hs sig H) real kem a u xs).1.2.2,
    (sig (some a)).verify ((sig (some a)).keygen u.1).1 (H y.1) y.2 ∧
      H y.1 ∉ (forgingAfter (hs sig H) real kem a u xs).2.map H
theorem eufAt_eq (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) :
    (sig (some a)).euf (Sig.onDigests H (toEuf (hs sig H) real kem a 𝒜)) =
      (Tree.prob (fun u xs x => (forging (hs sig H) real kem a u x (forgingAfter (hs sig H) real kem a u xs)).1)
        𝒜 fun _ u xs => WonD sig real kem H a u xs).toReal := by
  unfold Sig.euf Sig.onDigests
  let h (s : Ss) (x : Option (Msg w Dg O × Rn)) (log : List (Msg w Dg O)) : Sig.Reply VK Sg x × List (Msg w Dg O) :=
    match x with
    | none => (((sig (some a)).keygen s).1, log)
    | some y => ((sig (some a)).sign ((sig (some a)).keygen s).2 (H y.1) y.2, y.1 :: log)
  refine Eq.trans (?_ : _ = chance h [] (toEuf (hs sig H) real kem a 𝒜) fun o s log =>
    ∃ y ∈ o, (sig (some a)).verify ((sig (some a)).keygen s).1 (H y.1) y.2 ∧ H y.1 ∉ log.map H) ?_
  · unfold chance
    congr 3
    funext s
    rw [lawWith_seq, show ([] : List Dp) = List.map H [] from rfl, Tree.law_via (h s) _ _ (List.map H)
      fun x log => by rcases x with _ | ⟨m, c⟩ <;> exact lawWith_call ..]
    simp only [lawWith_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
    refine congrArg _ (funext fun r => congrArg _ (propext ?_))
    obtain ⟨_ | y, log⟩ := r
    · simp only [Option.map_none, Option.mem_def, reduceCtorEq, false_and, exists_false]
    · simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
  refine Tree.chance_joined _ _ [] (fun s y => forger (hs sig H) real kem a y ((hs sig H (some a)).keygen s).1)
    (fun _ => (({}, []), [], none)) (fun _ r => r.2.2.2) (forging (hs sig H) real kem a) (fun u x s t => ?_) _ _
    (fun s => ?_) _
  · unfold forger forging
    dsimp only
    rw [keys_seeds]
    rcases asked (hs sig H) (keysOf (hs sig H) (seeds a u)) (RW kem u.2.1.1).fr u.2.1.2 s.1.1 x with _ | r
    · rfl
    · dsimp only
      split_ifs
      · rfl
      · rfl
      · rw [lawWith_map, lawWith_call, PMF.pure_map]; rfl
  · unfold toEuf
    rw [lawWith_call_seq, PMF.pure_bind]
    rfl

variable {sig real kem H a} {u : Ss × SDraws w Dg Y Ss} {xs : List (SCall w Dg O Rn Sg)} {x : SCall w Dg O Rn Sg}
theorem met_mono {sg : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg} {y : SDraws w Dg Y Ss} {zs m} (hz : xs <:+ zs)
    (h : Met kem sg y xs m) : Met kem sg y zs m := let ⟨x, ys, a, b⟩ := h; ⟨x, ys, a.trans hz, b⟩
theorem met_signed {sg : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg} {y : SDraws w Dg Y Ss} {m}
    (h : m ∈ signedBy sg (keysOf sg y.2) (RW kem y.1.1) y.1.2 a xs) : Met kem sg y xs m := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
      exact ⟨x, xs, List.suffix_rfl, .inr ⟨r, (Option.filter_eq_some_iff.1 hr).1, rfl⟩⟩
    · exact met_mono (List.suffix_cons _ _) (ih h)
theorem wonD_later {zs} (hz : xs <:+ zs) (h : WonD sig real kem H a u xs) : WonD sig real kem H a u zs := by
  induction zs with
  | nil => rwa [← List.suffix_nil.1 hz]
  | cons x zs ih =>
    refine (List.suffix_cons_iff.1 hz).elim (fun e => e ▸ h) fun e => ?_
    obtain ⟨y, hy, h⟩ := ih e
    unfold WonD
    rw [show forgingAfter (hs sig H) real kem a u (x :: zs) =
      (forging (hs sig H) real kem a u x (forgingAfter (hs sig H) real kem a u zs)).2 from rfl]
    unfold forging
    simp only [Option.mem_def.1 hy, Option.orElse_eq_orElse, Option.orElse_some, Option.isSome_some, if_true]
    split
    · exact ⟨y, rfl, h⟩
    · split_ifs <;> exact ⟨y, rfl, h⟩

theorem forgedD_le (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) :
    Tree.val (sRep (hs sig H) (RW kem u.2.1.1) real u.2.1.2 (seeds a u)) (fun _ zs => if ∃ x ys, x :: ys <:+ zs ∧
      Forged (hs sig H) (keysOf (hs sig H) (seeds a u)) (RW kem u.2.1.1) u.2.1.2 a ys x ∧
      Set.InjOn H {m | Met kem (hs sig H) (u.2.1, seeds a u) (x :: ys) m} then 1 else 0) 𝒜 [] ≤
    Tree.val (fun xs x => (forging (hs sig H) real kem a u x (forgingAfter (hs sig H) real kem a u xs)).1)
      (fun _ zs => if WonD sig real kem H a u zs then 1 else 0) 𝒜 [] := by
  refine Tree.val_couple _ _ _ _ (fun xs => (forgingAfter (hs sig H) real kem a u xs).1.2.2 = none ∧
    (forgingAfter (hs sig H) real kem a u xs).2 =
      signedBy (hs sig H) (keysOf (hs sig H) (seeds a u)) (RW kem u.2.1.1) u.2.1.2 a xs ∧
    ¬ Read (RW kem u.2.1.1).fr (sAfter (hs sig H) (keysOf (hs sig H) (seeds a u)) (RW kem u.2.1.1) u.2.1.2 xs).book a ∧
    ¬ ∃ x ys, x :: ys <:+ xs ∧ Forged (hs sig H) (keysOf (hs sig H) (seeds a u)) (RW kem u.2.1.1) u.2.1.2 a ys x)
    (fun xs h ⟨y, ys, b, c, _⟩ => absurd ⟨y, ys, b, c⟩ h.2.2.2) (fun xs x ⟨h1, h2, h3, h4⟩ => ?_) 𝒜 []
    ⟨rfl, rfl, by cases a <;> exact notMem_empty _, fun ⟨_, _, h, _⟩ => by simp at h⟩
  have e : forgingAfter (hs sig H) real kem a u (x :: xs) =
    (forging (hs sig H) real kem a u x (forgingAfter (hs sig H) real kem a u xs)).2 := rfl
  obtain ⟨s0, s2⟩ := forging_state (sig := hs sig H) (real := real) (kem := kem) (a := a) (u := u) (xs := xs)
  have s1 := congrArg Prod.fst s0
  have s3 := congrArg Prod.snd s0
  dsimp only at s1 s3
  have kv : keysOf (hs sig H) (seeds a u) a = ((hs sig H (some a)).keygen u.1).1 := by simp [keysOf]
  rcases hf : (offered (keysOf (hs sig H) (seeds a u)) (RW kem u.2.1.1).fr u.2.1.2
      (forgingAfter (hs sig H) real kem a u xs).1.1.1 x).find? fun o => o.1 = a ∧
        (hs sig H (some a)).verify ((hs sig H (some a)).keygen u.1).1 o.2.1 o.2.2 ∧
        o.2.1 ∉ (forgingAfter (hs sig H) real kem a u xs).1.2.1 with _ | o
  swap
  · have ho := List.find?_some hf
    simp only [decide_eq_true_eq] at ho
    by_cases hc : H o.2.1 ∈ (forgingAfter (hs sig H) real kem a u xs).2.map H
    · obtain ⟨m, hm, em⟩ := List.mem_map.1 hc
      refine .inr (.inr fun zs hz ⟨y, ys, hy, g, inj⟩ => ?_)
      have sub : x :: xs <:+ y :: ys := (List.suffix_or_suffix_of_suffix hy hz).elim (fun c =>
        (List.suffix_cons_iff.1 c).elim (· ▸ List.suffix_rfl) fun c => absurd ⟨y, ys, c, g⟩ h4) id
      have := inj (met_mono sub (met_mono (List.suffix_cons _ _) (met_signed (h2 ▸ hm))))
        (met_mono sub ⟨x, xs, List.suffix_rfl, .inl ⟨o, by
          have t := List.mem_of_find?_eq_some hf
          rw [s1] at t
          exact t, rfl⟩⟩) em
      exact ho.2.2 (s2 ▸ this ▸ hm)
    refine .inr (.inl fun zs hz => wonD_later hz ?_)
    unfold WonD
    rw [e]
    unfold forging
    simp only [h1, hf, Option.orElse_eq_orElse, Option.orElse_none, Option.map_some, Option.isSome_some, if_true]
    split
    · exact ⟨_, rfl, ho.2.1, hc⟩
    · split_ifs <;> exact ⟨_, rfl, ho.2.1, hc⟩
  have h5 : ¬ ∃ y ys, y :: ys <:+ x :: xs ∧
      Forged (hs sig H) (keysOf (hs sig H) (seeds a u)) (RW kem u.2.1.1) u.2.1.2 a ys y := by
    rintro ⟨y, ys, hy, g⟩
    rcases List.suffix_cons_iff.1 hy with c | c
    · cases c
      obtain ⟨-, o, o1, o2, o3, o4⟩ := g
      exact List.find?_eq_none.1 hf o (s1 ▸ o1) (decide_eq_true ⟨o2, kv ▸ o3, by rw [s2, h2]; exact o4⟩)
    · exact h4 ⟨y, ys, c, g⟩
  by_cases h6 : Read (RW kem u.2.1.1).fr
    (sAfter (hs sig H) (keysOf (hs sig H) (seeds a u)) (RW kem u.2.1.1) u.2.1.2 (x :: xs)).book a
  · refine .inr (.inr fun zs hz ⟨y, ys, hy, g, _⟩ => ?_)
    rcases List.suffix_or_suffix_of_suffix hy hz with c | c
    · exact h5 ⟨y, ys, c, g⟩
    · rcases List.suffix_cons_iff.1 c with c | c
      · cases c; exact h5 ⟨_, _, List.suffix_rfl, g⟩
      · exact g.1 (read_later c h6)
  generalize hs sig H = sg at *
  have sd : ∀ s, sReply sg (keysOf sg (seeds a u)) (RW kem u.2.1.1).fr real u.2.1.2
      (sAfter sg (keysOf sg (seeds a u)) (RW kem u.2.1.1) u.2.1.2 xs) (seeds a u) (said xs) s x =
      sReply sg (keysOf sg (seeds a u)) (RW kem u.2.1.1).fr real u.2.1.2
      (sAfter sg (keysOf sg (seeds a u)) (RW kem u.2.1.1) u.2.1.2 xs) u.2.2 (said xs) s x := fun s => by
    cases x with
    | signSeed b =>
      exact ite_congr rfl (fun c => congrArg some (Function.update_of_ne (fun d : b = a => h3 (d ▸ c)) ..)) fun _ => rfl
    | _ => rfl
  have sw : ∀ r c, r.1 ≠ a → signWith sg (seeds a u) r c = signWith sg u.2.2 r c := fun r c h => by
    simp only [signWith, Function.update_of_ne h]
  have sa : ∀ r c, r.1 = a → signWith sg (seeds a u) r c =
      (sg (some a)).sign ((sg (some a)).keygen u.1).2 r.2 c := fun r c h => by
    simp only [signWith, h, Function.update_self]
  rw [s1] at hf
  refine .inl ⟨⟨?_, ?_, h6, h5⟩, ?_⟩
  all_goals
    simp only [e, sRep, signedBy, sd, ← h2]
    unfold forging
    simp only [s1, s3, h1, hf, Option.orElse_eq_orElse, Option.orElse_none, Option.map_none, Option.isSome_none]
    rcases asked sg (keysOf sg (seeds a u)) (RW kem u.2.1.1).fr u.2.1.2
      (sAfter sg (keysOf sg (seeds a u)) (RW kem u.2.1.1) u.2.1.2 xs) x with _ | r
    · rfl
    · by_cases c : r.1.1 = a
      · simp [c, Option.filter_some, sa _ _ c]
      · simp [c, Option.filter_some, sw _ _ c]

variable (sig real kem H) in
/-- At each function H, each event keeps its chance up to Forge at H and a collision among the messages met. -/
theorem close_at (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) (E) :
    |sPlay (hs sig H) real kem 𝒜 E - kPlay real kem (unsign (hs sig H) 𝒜) E| ≤
      ∑ a : Pr ⊕ P, (sig (some a)).euf (Sig.onDigests H (toEuf (hs sig H) real kem a 𝒜)) +
      keysMeet sig +
      (Tree.prob (fun y : SDraws w Dg Y Ss => sRep (hs sig H) (RW kem y.1.1) real y.1.2 y.2) 𝒜 fun _ y xs =>
        ¬ Set.InjOn H {m | Met kem (hs sig H) y xs m}).toReal := by
  refine (close_unsign (hs sig H) real kem 𝒜 E).trans ?_
  let rep := fun y : SDraws w Dg Y Ss => sRep (hs sig H) (RW kem y.1.1) real y.1.2 y.2
  let B (a : Pr ⊕ P) (y : SDraws w Dg Y Ss) (xs : List (SCall w Dg O Rn Sg)) : Prop := ∃ x ys, x :: ys <:+ xs ∧
    Forged (hs sig H) (keysOf (hs sig H) y.2) (RW kem y.1.1) y.1.2 a ys x ∧
    Set.InjOn H {m | Met kem (hs sig H) y (x :: ys) m}
  have one : ∀ a, (Tree.prob rep 𝒜 fun _ y xs => B a y xs).toReal ≤
      (sig (some a)).euf (Sig.onDigests H (toEuf (hs sig H) real kem a 𝒜)) := fun a => by
    let e : Ss × SDraws w Dg Y Ss ≃ SDraws w Dg Y Ss × Ss :=
      ⟨fun u => ((u.2.1, seeds a u), u.2.2 a), fun v => (v.1.2 a, v.1.1, Function.update v.1.2 a v.2),
        fun u => by simp, fun v => by simp [seeds]⟩
    rw [eufAt_eq, ← Tree.prob_comp e]
    exact ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_le_of_equiv (Equiv.refl _) _ _ _ _ _
      fun u => forgedD_le _)
  have sum := (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => Tree.prob_ne_top _ _ _)
    (Tree.prob_exists_le rep 𝒜 univ fun (a : Pr ⊕ P) _ y xs => B a y xs)).trans
    ((ENNReal.toReal_sum fun _ _ => Tree.prob_ne_top _ _ _).trans_le (sum_le_sum fun a _ => one a))
  have col := (prob_share rep 𝒜 _).trans_le (keys_meet_le (sig := hs sig H))
  refine le_trans (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_mono _ _ fun _ ω xs h => ?_))
    ((toReal_or ..).trans (add_le_add ((toReal_or ..).trans (add_le_add sum col)) le_rfl))
  exact or_iff_not_imp_right.2 fun hc => or_iff_not_imp_right.2 fun hi => by_contra fun hn =>
    h ⟨not_not.1 hi, fun x ys hx a g => hn ⟨a, mem_univ _, x, ys, hx, g, (not_not.1 hc).mono fun _ => met_mono hx⟩⟩

section Mixed
variable (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Dp ⊕ O) Rn Sg) (H : Signable w Dg ⊕ X → Dp) (real : Bool)
  (kem : Kem Sd Cn EK DK Ct K) {Gs Lg : Type} [Fintype Gs] [Nonempty Gs] [Fintype Lg] [Nonempty Lg]
theorem clashes_eq (𝒜 : SAdversary w Dg Y Ss (X ⊕ O) Rn Sg α) : clashes sig H real kem 𝒜 =
    (Tree.prob (fun y : SDraws w Dg Y Ss => sRep (hs sig (route H)) (RW kem y.1.1) real y.1.2 y.2) 𝒜
      fun _ y xs => ∃ m m', m ≠ m' ∧ H m = H m' ∧ Met kem (hs sig (route H)) y xs (asMsg m) ∧
        Met kem (hs sig (route H)) y xs (asMsg m')).toReal := Tree.chance_list _ _ _
theorem hcarries (𝒜 : SAdversary w Dg Y Ss (X ⊕ O) Rn Sg α) (E) :
    |sPlay (hashing sig H) real kem 𝒜 E - kPlay real kem (unsign (hashing sig H) 𝒜) E| ≤ hforge sig H real kem 𝒜 := by
  refine (close_at sig real kem (route H) 𝒜 E).trans (add_le_add le_rfl ?_)
  rw [clashes_eq]
  refine ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_mono _ _ fun _ y xs h => by_contra fun hn => ?_)
  refine h fun a ha b hb e => ?_
  rcases msg_cases a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases msg_cases b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    try simp only [route_asMsg] at e
  · exact by_contra fun d => hn ⟨a, b, fun x => d (x ▸ rfl), Sum.inl.inj e, ha, hb⟩
  · cases e
  · cases e
  · cases e; rfl
theorem hclaim : HClaim Y Gs Lg sig H kem := by
  have hS := sbounds_of (Y := Y) (hashing sig H) kem (fun _ real => hforge sig H real kem)
    fun _ real 𝒜 E => hcarries sig H real kem 𝒜 E
  refine ⟨fun α real 𝒜 => ⟨hcarries sig H real kem 𝒜, fun a q hq => ?_⟩, hS, xbounds_of _ kem hS⟩
  refine Prog.Calls.bind_le (a := 1 * (q + 1)) (b := 0) (Prog.Calls.via (k := 1) (fun x => ?_)
    (asks (Y := Y) (hashing sig H) kem α real a 𝒜 q hq)) (fun _ => Prog.Calls.pure _ 0) (by omega)
  rcases x with _ | ⟨m, c⟩ <;> exact Prog.Calls.call_one _
theorem hshaped {Cs Kk Sc : Type} [Fintype Dp] [Fintype O] [Fintype Rn] [Fintype Cs] [Nonempty Cs] [Fintype Kk]
    [Nonempty Kk] [Fintype Sc] [Nonempty Sc] (core : Option (Pr ⊕ P) → Sig Sc VK SK (Dp ⊕ O) Cs Sg)
    (prf : Option (Pr ⊕ P) → Kk → VK × (Dp ⊕ O) × Rn → Cs) (g : Option (Pr ⊕ P) → Ss → Kk × Sc) :
    HShaped H kem core prf g Y := fun _ _ _ =>
  add_le_add (add_le_add (sum_le_sum fun _ _ => Sig.shaped _ (prf _) (g _) _) le_rfl) le_rfl

variable [Fintype Dp] [Nonempty Dp] [Fintype X]
theorem val_hash (ω : HDraws w Dg Y Ss X Dp) (g : α → List (SCall w Dg (X ⊕ O) Rn Sg) → ℝ≥0∞)
    (𝒜 : Prog (HCall w Dg X O Rn Sg) (Two (SCall.Reply Y Ss) fun _ => Dp) α) (xs : List (HCall w Dg X O Rn Sg)) :
    Tree.val (hRep sig real kem ω) (fun a zs => g a (plays zs)) 𝒜 xs =
      Tree.val (sRep (hs sig (mix ω.1)) (RW kem ω.2.1.1) real ω.2.1.2 ω.2.2) g (withHash ω.1 𝒜) (plays xs) := by
  induction 𝒜 generalizing xs with
  | ret a => rfl
  | draw q f ih => exact congrArg tsum (funext fun b => congrArg _ (ih b xs))
  | ask x f ih => cases x <;> exact ih _ _
theorem prob_hash (𝒜 : Prog (HCall w Dg X O Rn Sg) (Two (SCall.Reply Y Ss) fun _ => Dp) α)
    (E : α → HDraws w Dg Y Ss X Dp → List (SCall w Dg (X ⊕ O) Rn Sg) → Prop) :
    (Tree.prob (hRep sig real kem) 𝒜 fun a ω xs => E a ω (plays xs)).toReal =
      Tree.mean (Signable w Dg ⊕ X → Dp) fun H =>
      (Tree.prob (fun y : SDraws w Dg Y Ss => sRep (hs sig (mix H)) (RW kem y.1.1) real y.1.2 y.2) (withHash H 𝒜)
        fun a y xs => E a (H, y) xs).toReal := by
  rw [Tree.prob_toReal, Tree.mean_inst _ (instFintypeProd _ _), Tree.mean_prod]
  refine Tree.mean_congr fun H => ?_
  rw [Tree.prob_toReal]
  exact Tree.mean_congr fun y => congrArg _
    (val_hash sig real kem (H, y) (fun a xs => if E a (H, y) xs then 1 else 0) 𝒜 [])
theorem birthday : Birthday Y w Dg X Gs Lg sig kem := by
  intro α real N q h1 hN
  have one : ∀ (𝒜 : Prog (HCall w Dg X O Rn Sg) (Two (SCall.Reply Y Ss) fun _ => Dp) α) q, 𝒜.Calls (fun _ => true) q →
      meanH (fun H => clashes sig H real kem (withHash H 𝒜)) ≤ clash Dp N q :=
    fun 𝒜 q hq => by
    simp only [clashes_eq, meanH]
    refine le_trans (le_of_eq (prob_hash sig real kem 𝒜 fun _ ω xs => ∃ m m', m ≠ m' ∧ ω.1 m = ω.1 m' ∧
      Met kem (hs sig (mix ω.1)) ω.2 xs (asMsg m) ∧ Met kem (hs sig (mix ω.1)) ω.2 xs (asMsg m')).symm)
      (le_trans (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_mono _ _ ?_))
        (clash_le sig real kem h1 hN 𝒜 q hq))
    rintro _ ω xs ⟨m, m', d, e, a, b⟩ inj
    exact d (inj (seen_plays sig kem ω xs (mem_ins.2 (met_seen a)))
      (seen_plays sig kem ω xs (mem_ins.2 (met_seen b))) e)
  refine ⟨fun 𝒜 => one 𝒜 q, fun 𝒜 hq => ?_⟩
  let lift {β : Type} (t : SAdversary w Dg Y Ss (X ⊕ O) Rn Sg β) :
      Prog (HCall w Dg X O Rn Sg) (Two (SCall.Reply Y Ss) fun _ => Dp) β :=
    t.via fun x => call (R := Two (SCall.Reply Y Ss) fun _ => Dp) (.inl x)
  let ℬ : Prog (HCall w Dg X O Rn Sg) (Two (SCall.Reply Y Ss) fun _ => Dp) α :=
    sample (unif ((Pr → Gs) × (P → Lg) × Expand w Ss Gs Lg)) >>= fun e => 𝒜.via fun
      | .inl x => lift (seededHost e.1 e.2.1 e.2.2 x)
      | .inr m => call (R := Two (SCall.Reply Y Ss) fun _ => Dp) (.inr m)
  have e : ∀ H : Signable w Dg ⊕ X → Dp, toSigned (withHash H 𝒜) = withHash H ℬ := fun H => by
    simp only [toSigned, withHash, ℬ, via_bind, via_sample, via_via]
    refine congrArg _ (funext fun e => congrArg (Prog.via · 𝒜) (funext fun x => ?_))
    cases x with
    | inl x => simp only [lift, via_via, via_call, via_self]
    | inr m => rfl
  simp only [e]
  refine one ℬ _ (Prog.Calls.sample_bind fun e => Prog.Calls.via (k := 3) (fun x => ?_) hq)
  cases x with
  | inl x =>
    have h := toSigned_calls (o := fun _ => true) (o' := fun _ => true) 1 3 (fun _ => by simp) (fun _ => le_rfl)
      (fun _ _ => le_rfl) (fun _ => le_rfl) (Prog.Calls.call_one (R := XCall.Reply Y Ss) x) e
    have h' : (seededHost (Y := Y) e.1 e.2.1 e.2.2 x).Calls (fun _ => true) 3 := by
      rw [← via_call (seededHost e.1 e.2.1 e.2.2) x]
      exact h
    exact Prog.Calls.via (k := 1) (fun y => Prog.Calls.call_one _) h'
  | inr m => exact (Prog.Calls.call_one _).mono (by simp)
theorem mean_hforge (ℬ : (Signable w Dg ⊕ X → Dp) → SAdversary w Dg Y Ss (X ⊕ O) Rn Sg α) {N q : ℕ}
    (h : meanH (fun H => clashes sig H real kem (ℬ H)) ≤ clash Dp N q) :
    meanH (fun H => hforge sig H real kem (ℬ H)) ≤ rforge sig real kem N q ℬ := by
  have c : (0 : ℝ) < Fintype.card (Signable w Dg ⊕ X → Dp) := by exact_mod_cast Fintype.card_pos
  have e : ∀ a, (sig (some a)).euf (toEufDrawn sig real kem a ℬ) =
      meanH fun H => (sig (some a)).euf (toEufAt sig H real kem a (ℬ H)) := fun a => Tree.chance_sample ..
  simp only [meanH, rforge, e] at h ⊢
  simp only [hforge, sum_add_distrib, add_div, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ c.ne', sum_comm, sum_div]
  linarith
theorem hjoined : Joined Y w Dg X Gs Lg sig kem := fun α real N q h1 hN => by
  obtain ⟨a, b⟩ := birthday (Y := Y) (w := w) (Dg := Dg) (Gs := Gs) (Lg := Lg) (X := X) sig kem α real N q h1 hN
  refine ⟨fun 𝒜 hq => ⟨mean_hforge sig real kem _ (a 𝒜 hq), fun E => ?_⟩, fun 𝒜 hq => mean_hforge sig real kem _ (b 𝒜 hq)⟩
  refine le_trans ?_ (mean_hforge sig real kem _ (a 𝒜 hq))
  simp only [meanH]
  rw [← sub_div, ← sum_sub_distrib, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun H _ => hcarries sig H real kem _ E)) (Nat.cast_nonneg _)
end Mixed
end Seed.Session.Real
