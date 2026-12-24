import Seed.Witness.SessionSigned
import Seed.Proof.SessionHashed
/-! # The session with signatures on digests can be played, and needs context strings and digests that do not clash -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Session Seed.Session.Real
section Context
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg Ss SK O Rn Sg Dp : Type}
  [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd]
  [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] (kem : Kem Sd Cn EK DK Ct K) (real : Bool)
  (sig : Option (Pr ⊕ P) → Sig Ss VK SK Dp Rn Sg)
/-- Posts are signed by their digest, and outside messages whole, with no context string between them. -/
def raw (H : Signable w Dg → Dp) : Msg w Dg Dp → Dp := Sum.elim H id
variable (Y Ss) (s : S) (δ : Dg) (c : Rn)
/-- Has each listed party sign the digest of its root as an outside message. -/
def borrowRaw (g : F → Dp) : List F → (F → Sg) → SAdversary w Dg Y Ss Dp Rn Sg Unit
  | [], sg => .ask (.fix (stray w s δ) sg) fun _ => .ret ()
  | j :: l, sg => .ask (.sign (p.party s j) (g j) c) fun r => borrowRaw g l (Function.update sg j (r.getD (sg j)))
def thief (H : Signable w Dg → Dp) (s₀ : Sg) : SAdversary w Dg Y Ss Dp Rn Sg Unit :=
  .ask (.kem (.game (.hash (.root (stray w s δ))))) fun r =>
    borrowRaw Y Ss s δ c (fun j => H (j, .sid s, .inr (.show (r.getD δ)))) (p.committee s).toList fun _ => s₀
variable {Y Ss}
/-- With no context string, for each H and all schemes whose signatures verify, signatures on outside messages make a
false table final with nobody corrupt. -/
theorem needs_context (h0 : ∀ s, (0 : F) ∉ p.committee s) (hT : p.T s ≤ #(p.committee s))
    (ok : ∀ b s m c, (sig b).verify ((sig b).keygen s).1 m ((sig b).sign ((sig b).keygen s).2 m c)) (s₀ : Sg)
    (H : Signable w Dg → Dp) :
    sPlay (hs sig (raw H)) real kem (thief (w := w) Y Ss s δ c H s₀)
      (fun _ _ z σ => FalseTable z σ ∧ σ.book.corrupt = ∅) = 1 := by
  rw [sPlay_eq, Tree.prob_toReal]
  refine (Tree.mean_congr fun y => ?_).trans (Tree.mean_const 1)
  set δ' := y.1.2.hash (.root (stray w s δ)) with hδ
  have key : ∀ (l : List F) (sg : F → Sg) xs,
      Real.sAfter (hs sig (raw H)) (keysOf (hs sig (raw H)) y.2) (RW kem y.1.1) y.1.2 xs = {} →
      (∀ j ∈ p.committee s, j ∉ l → (sig (some (.inr (p.party s j)))).verify
        (keysOf (hs sig (raw H)) y.2 (.inr (p.party s j)))
        (H (j, .sid s, .inr (.show δ'))) (sg j)) →
      Tree.val (sRep (hs sig (raw H)) (RW kem y.1.1) real y.1.2 y.2) (fun _ xs => if FalseTable (y.1.2.to _)
        (Real.sAfter (hs sig (raw H)) (keysOf (hs sig (raw H)) y.2) (RW kem y.1.1) y.1.2 xs) ∧
        (Real.sAfter (hs sig (raw H)) (keysOf (hs sig (raw H)) y.2) (RW kem y.1.1) y.1.2 xs).book.corrupt = ∅
          then 1 else 0)
        (borrowRaw Y Ss s δ c (fun j => H (j, .sid s, .inr (.show δ'))) l sg) xs = 1 := fun l => by
    induction l with
    | nil =>
      intro sg xs e h
      have hc : Certified (hs sig (raw H)) (keysOf (hs sig (raw H)) y.2) (stray w s δ)
          (y.1.2.hash (.root (stray w s δ))) sg :=
        hT.trans (card_le_card fun j hj => mem_filter.2 ⟨hj, h j hj List.not_mem_nil⟩)
      simp only [borrowRaw, Tree.val, Real.sAfter_cons, e, sStep, if_pos hc]
      exact if_pos ⟨stray_false (s := s) (δ := δ) h0 (List.mem_cons.2 (.inl (Prod.ext rfl (by simp)))), trivial⟩
    | cons i l ih =>
      intro sg xs e h
      refine ih _ _ e fun j hj hl => ?_
      by_cases d : j = i
      · subst d
        rw [Function.update_self]
        exact ok ..
      · rw [Function.update_of_ne d]
        exact h j hj (fun a => (List.mem_cons.1 a).elim d hl)
  have e0 : Real.sAfter (hs sig (raw H)) (keysOf (hs sig (raw H)) y.2) (RW kem y.1.1) y.1.2
      [.kem (.game (.hash (.root (stray w s δ))))] = {} := if_neg id
  have e1 : sRep (hs sig (raw H)) (RW kem y.1.1) real y.1.2 y.2 [] (.kem (.game (.hash (.root (stray w s δ))))) =
      some δ' := if_neg id
  have fin := key (p.committee s).toList (fun _ => s₀) _ e0 fun j hj hl => absurd (mem_toList.2 hj) hl
  refine congrArg ENNReal.toReal ((Tree.val_congr _ (fun _ _ => by congr) _ _).trans (Eq.trans ?_ fin))
  simp only [thief, Tree.val, e1, Option.getD_some]
  exact Tree.val_congr _ (fun _ _ => by congr) _ _
end Context

section Live
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds Unit Sd Cn EK Ct) K G Col k} {Dg Ss SK X O Rn Sg Dp : Type}
  [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd]
  [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] (kem : Kem Sd Cn EK DK Ct K) (real : Bool) (s : S) (δ : Dg)
variable (w Y X O Dp) in
def hashPosts (r : Dg) : List F → (F → Option (Dp ⊕ O)) →
    HAdversary w Dg Y Unit X O Unit (Option (Dp ⊕ O)) Dp Unit
  | [], sg => .ask (.inl (.fix (stray w s δ) sg)) fun _ => .ret ()
  | j :: l, sg => .ask (.inr (.inl (j, .sid s, .inr (.show r)))) fun d =>
      hashPosts r l (Function.update sg j (some (.inl d)))
variable (w Y X O Dp) in
/-- Reads the root of a stray table, hashes the T messages by the call hash, and hands in the digests. -/
def hashForger : HAdversary w Dg Y Unit X O Unit (Option (Dp ⊕ O)) Dp Unit :=
  .ask (.inl (.kem (.game (.hash (.root (stray w s δ)))))) fun r : Option Dg =>
    hashPosts Y w X O Dp s δ (r.getD δ) (p.committee s).toList fun _ => none
theorem hashAll_eq (H : Signable w Dg ⊕ X → Dp) (r : Dg) (l : List F) (sg : F → Option (Dp ⊕ O)) :
    withHash H (hashPosts Y w X O Dp s δ r l sg) = .ask (.fix (stray w s δ) fun j =>
      if j ∈ l then some (.inl (H (.inl (j, .sid s, .inr (.show r))))) else sg j) fun _ => .ret () := by
  induction l generalizing sg with
  | nil => exact congrArg (fun g => Prog.ask (SCall.fix (stray w s δ) g) fun _ => .ret ()) (funext fun j => by simp)
  | cons i l ih =>
    refine (ih _).trans ?_
    congr 2
    funext j
    by_cases a : j ∈ l
    · simp [a]
    · by_cases b : j = i
      · subst b; simp [a]
      · simp [a, b]
/-- Calls of H are live: under a scheme whose signature is the message, digests read from H make a false table final. -/
theorem hash_live (H : Signable w Dg ⊕ X → Dp) (h0 : ∀ s, (0 : F) ∉ p.committee s) (hT : p.T s ≤ #(p.committee s)) :
    sPlay (hashing (fun _ => plainSig (Dp ⊕ O)) H) real kem (withHash H (hashForger Y w X O Dp s δ))
      (fun _ _ z σ => FalseTable z σ ∧ σ.book.corrupt = ∅) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun y => ?_).trans share_true
  have e : withHash H (hashForger Y w X O Dp s δ) = .ask (.kem (.game (.hash (.root (stray w s δ))))) fun r : Option Dg =>
      .ask (.fix (stray w s δ) fun j => if j ∈ (p.committee s).toList then
        some (.inl (H (.inl (j, .sid s, .inr (.show (r.getD δ)))))) else none) fun _ => .ret () :=
    congrArg (Prog.ask _) (funext fun r => hashAll_eq s δ H _ _ _)
  rw [e]
  let sg : F → Option (Dp ⊕ O) := fun j => if j ∈ (p.committee s).toList then
        some (.inl (H (.inl (j, .sid s, .inr (.show (y.1.2.hash (.root (stray w s δ)))))))) else none
  have hc : Certified (hashing (fun _ => plainSig (Dp ⊕ O)) H) (keysOf (hashing (fun _ => plainSig (Dp ⊕ O)) H) y.2) (stray w s δ)
      (y.1.2.hash (.root (stray w s δ))) sg :=
    hT.trans (card_le_card fun j hj => mem_filter.2 ⟨hj, if_pos (mem_toList.2 hj)⟩)
  let w' := withSecrets w y.1.1 (onSeeds kem)
  refine ⟨((), [.fix (stray w s δ) sg, .kem (.game (.hash (.root (stray w s δ))))]), ?_, iff_true_intro ?_⟩
  · change Runs (sHost (hashing (fun _ => plainSig (Dp ⊕ O)) H) y.2 w' real y.1.2) _ [] _
    refine Runs.ask ?_
    rw [kem_host (u := .hash (.root (stray w s δ))) id]
    exact Runs.ask (Runs.ret ..)
  · have e1 : Witness.Session.sAfter (hashing (fun _ => plainSig (Dp ⊕ O)) H) y.2 w' y.1.2
        [.kem (.game (.hash (.root (stray w s δ))))] = {} := kem_after id []
    have e3 : Witness.Session.sAfter (hashing (fun _ => plainSig (Dp ⊕ O)) H) y.2 w' y.1.2
        [.fix (stray w s δ) sg, .kem (.game (.hash (.root (stray w s δ))))] =
        sStep (hashing (fun _ => plainSig (Dp ⊕ O)) H) (keysOf (hashing (fun _ => plainSig (Dp ⊕ O)) H) y.2) w' y.1.2 {}
          (.fix (stray w s δ) sg) := by
      rw [← e1]; rfl
    change FalseTable _ (Witness.Session.sAfter (hashing (fun _ => plainSig (Dp ⊕ O)) H) y.2 w' y.1.2 _) ∧
      (Witness.Session.sAfter (hashing (fun _ => plainSig (Dp ⊕ O)) H) y.2 w' y.1.2 _).book.corrupt = ∅
    rw [e3]
    simp only [sStep, if_pos hc]
    exact ⟨stray_false (s := s) (δ := δ) h0 (List.mem_cons.2 (.inl (Prod.ext rfl (by simp)))), trivial⟩
end Live

section Clash
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg Ss SK X O Rn Sg Dp : Type}
  [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd]
  [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] (kem : Kem Sd Cn EK DK Ct K) (real : Bool)
  (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Dp ⊕ O) Rn Sg) (H : Signable w Dg ⊕ X → Dp) (proc : F → Pr) (s : S)
  (δ : Dg) (c : Rn) (s₀ : Sg)
variable (Y Ss O) in
/-- Has each listed party join, and hands in the signatures of the joins for a stray table. -/
def reuse : List F → (F → Sg) → SAdversary w Dg Y Ss O Rn Sg Unit
  | [], sg => .ask (.fix (stray w s δ) sg) fun _ => .ret ()
  | j :: l, sg => .ask (.round (proc j) (fun _ => none) (fun _ => s₀) c) fun r =>
      reuse l (Function.update sg j (r.2.getD s₀))
theorem join_out {sg : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg} {vk W} {z : Draws w Dg Y}
    {σ : Real.State (World.fr (w := w) W) Dg} {π}
    (hb : σ.book = {}) (hl : (σ.mem π).last = none) : ∃ m ek x, m.last = some .join ∧
      sOut sg vk W.fr z σ π (fun _ => none) (fun _ => s₀) = some (m, .sid (w.attempt π), .join ek (.inl π), x) := by
  unfold sOut
  dsimp only
  rw [if_pos ⟨by rw [hb]; exact notMem_empty _, .inl (by rw [hb]; exact notMem_empty _)⟩]
  simp only [Session.round, hl]
  exact ⟨_, _, _, rfl, rfl⟩
/-- With digests of one value, under any schemes whose signatures verify, the signatures of honest joins make a false
table final with nobody corrupt. -/
theorem needs_digests [Subsingleton Dp] (h0 : ∀ s, (0 : F) ∉ p.committee s) (hT : p.T s ≤ #(p.committee s))
    (hp : ∀ j ∈ p.committee s, w.attempt (proc j) = s ∧ w.point (proc j) = j)
    (ok : ∀ b s m c, (sig b).verify ((sig b).keygen s).1 m ((sig b).sign ((sig b).keygen s).2 m c)) :
    sPlay (hashing sig H) real kem (reuse (w := w) Y Ss (X ⊕ O) proc s δ c s₀ (p.committee s).toList fun _ => s₀)
      (fun _ _ z σ => FalseTable z σ ∧ σ.book.corrupt = ∅) = 1 := by
  rw [sPlay_eq, Tree.prob_toReal]
  refine (Tree.mean_congr fun y => ?_).trans (Tree.mean_const 1)
  let st := Real.sAfter (hashing sig H) (keysOf (hashing sig H) y.2) (RW kem y.1.1) y.1.2
  have key : ∀ (l : List F) (sg : F → Sg) xs, l.Nodup → (∀ j ∈ l, j ∈ p.committee s) → (st xs).book = {} →
      (∀ j ∈ l, ((st xs).mem (proc j)).last = none) →
      (∀ j ∈ p.committee s, j ∉ l → ∀ d, (sig (some (.inr (p.party s j)))).verify
        (keysOf (hashing sig H) y.2 (.inr (p.party s j)))
        (.inl d) (sg j)) →
      Tree.val (sRep (hashing sig H) (RW kem y.1.1) real y.1.2 y.2)
        (fun _ xs => if FalseTable (y.1.2.to _) (st xs) ∧ (st xs).book.corrupt = ∅ then 1 else 0)
        (reuse Y Ss (X ⊕ O) proc s δ c s₀ l sg) xs = 1 := fun l => by
    induction l with
    | nil =>
      intro sg xs _ _ e _ h
      have hc : Certified (hashing sig H) (keysOf (hashing sig H) y.2) (stray w s δ)
          (y.1.2.hash (.root (stray w s δ))) sg :=
        hT.trans (card_le_card fun j hj => mem_filter.2 ⟨hj, h j hj List.not_mem_nil _⟩)
      simp only [reuse, Tree.val, st, Real.sAfter_cons, sStep, if_pos hc]
      simp only [st] at e
      exact if_pos ⟨stray_false (s := s) (δ := δ) h0 (List.mem_cons.2 (.inl (Prod.ext rfl (by simp [e])))), by rw [e]⟩
    | cons i l ih =>
      intro sg xs nd hm e hl h
      obtain ⟨m, ek, x, -, eo⟩ := join_out (sg := hashing sig H) (vk := keysOf (hashing sig H) y.2) (z := y.1.2) s₀ e
        (hl i List.mem_cons_self)
      have hi := hp i (hm i List.mem_cons_self)
      have es : st (.round (proc i) (fun _ => none) (fun _ => s₀) c :: xs) =
        sStep (hashing sig H) _ _ y.1.2 (st xs) (.round (proc i) (fun _ => none) (fun _ => s₀) c) := rfl
      refine ih _ _ (List.nodup_cons.1 nd).2 (fun j hj => hm j (List.mem_cons_of_mem _ hj)) ?_ (fun j hj => ?_)
        fun j hj hn d => ?_
      · rw [es]; simp only [sStep, eo]; exact e
      · have ne : proc j ≠ proc i := fun a => (List.nodup_cons.1 nd).1
          (((hp j (hm j (List.mem_cons_of_mem _ hj))).2.symm.trans (a ▸ hi.2)) ▸ hj)
        rw [es]; simp only [sStep, eo, Function.update_of_ne ne]
        exact hl j (List.mem_cons_of_mem _ hj)
      · by_cases a : j = i
        · subst a
          have eo' := eo
          simp only [st] at eo'
          simp only [Function.update_self, sRep, sReply, asked, eo', Option.map_some, Option.getD_some, signWith, toSign,
            hi.1, hi.2, if_true]
          rw [Subsingleton.elim d (H _)]
          exact ok ..
        · rw [Function.update_of_ne a]
          exact h j hj (fun b => (List.mem_cons.1 b).elim a hn) d
  exact congrArg ENNReal.toReal ((Tree.val_congr _ (fun _ _ => by congr) _ _).trans (key _ _ [] (nodup_toList _)
    (fun j => mem_toList.1) rfl (fun _ _ => rfl) fun j hj hl => absurd (mem_toList.2 hj) hl))
/-- The calls that hand in a signature. -/
def offers : SCall w Dg O Rn Sg → Bool | .fix .. | .vouch .. => true | .round _ x .. => x ≠ fun _ => none | _ => false
/-- Joins, posts of other protocols and outside messages may be signed at will: while no signature is handed in, only
the collisions of keys and of digests are left of hforge. -/
theorem quiet_bound (𝒜 : SAdversary w Dg Y Ss (X ⊕ O) Rn Sg α) (h : 𝒜.Calls offers 0) :
    hforge sig H real kem 𝒜 = keysMeet sig + clashes sig H real kem 𝒜 := by
  have zero : ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] (rep : Tree.Rep Ω _ (SCall.Reply Y Ss)) (E : α → Ω → _ → Prop),
      (∀ a ω xs, xs.countP offers ≤ 0 → ¬ E a ω xs) → (Tree.prob rep 𝒜 E).toReal = 0 := fun rep E hE => by
    rw [Tree.prob_within rep 𝒜 E offers 0 h]
    refine le_antisymm (le_trans (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_mono (E' := fun _ _ _ => False)
      _ _ fun a ω xs e => hE a ω xs e.2 e.1)) ((prob_share rep 𝒜 fun _ => False).trans_le ?_)) ENNReal.toReal_nonneg
    simp [share]
  rw [hforge, sum_eq_zero fun a _ => ?_, zero_add]
  refine (eufAt_eq sig real kem (route H) a 𝒜).trans (zero _ _ fun _ u xs hx => ?_)
  suffices e : (forgingAfter (hs sig (route H)) real kem a u xs).1.2.2 = none from
    fun ⟨_, hy, _⟩ => by rw [e] at hy; cases hy
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons] at hx
    have e : offered (keysOf (hs sig (route H)) (seeds a u)) (RW kem u.2.1.1).fr u.2.1.2
        (forgingAfter (hs sig (route H)) real kem a u xs).1.1.1 x = [] := by
      cases x with
      | fix t sg => simp [offers] at hx
      | vouch b o g => simp [offers] at hx
      | round π v sg c =>
        obtain rfl : v = fun _ => none := by by_contra d; simp [offers, d] at hx
        simp [offered]
      | _ => rfl
    rw [show forgingAfter (hs sig (route H)) real kem a u (x :: xs) = (forging (hs sig (route H)) real kem a u x
      (forgingAfter (hs sig (route H)) real kem a u xs)).2 from rfl]
    unfold forging
    simp only [e, ih (by omega), List.find?_nil, Option.map_none, Option.orElse_eq_orElse, Option.orElse_none]
    split
    · rfl
    · split_ifs <;> rfl
/-- With a random oracle of 48 bytes for H, in committees of up to 128 and at 2^64 calls of which none hands in a
signature, so that no process passes its join, the mean of hforge is the collision of keys up to 2^-241. -/
theorem quiet_mean [Fintype Dp] [Nonempty Dp] [Fintype X] (hD : Fintype.card Dp = 2 ^ 384)
    (hN : ∀ s, #(p.committee s) ≤ 128) (𝒜 : HAdversary w Dg Y Ss X O Rn Sg Dp α) (hq : 𝒜.Calls (fun _ => true) (2 ^ 64))
    (h : 𝒜.Calls (Sum.elim offers fun _ => false) 0) :
    meanH (fun H => hforge sig H real kem (withHash H 𝒜)) ≤ keysMeet sig + 1 / 2 ^ 241 := by
  have b := (birthday (Y := Y) (w := w) (Dg := Dg) (Gs := Unit) (Lg := Unit) (X := X) sig kem α real 128 (2 ^ 64)
    (by norm_num) hN).1 𝒜 hq
  have c : (0 : ℝ) < Fintype.card (Signable w Dg ⊕ X → Dp) := by exact_mod_cast Fintype.card_pos
  have s : clash Dp 128 (2 ^ 64) ≤ 1 / 2 ^ 241 := by
    rw [clash, hD]
    set_option exponentiation.threshold 400 in norm_num
  have e : ∀ H : Signable w Dg ⊕ X → Dp, hforge sig H real kem (withHash H 𝒜) =
      keysMeet sig + clashes sig H real kem (withHash H 𝒜) := fun H =>
    quiet_bound kem real sig H _ (Prog.Calls.via (k := 1) (fun x => by
      cases x with
      | inl x => exact ⟨by simp, fun _ => trivial⟩
      | inr m => trivial) h)
  simp only [meanH, e, sum_add_distrib, add_div, sum_const, card_univ, nsmul_eq_mul] at b ⊢
  rw [mul_div_cancel_left₀ _ c.ne']
  linarith
/-- A post of another protocol is signed through H: a long-term key answers the call, and its signature is on the
digest. -/
theorem foreign_signed (y : SDraws w Dg Y Ss) (xs) (a : P) (x : X) :
    sAnswer (hashing sig H) real kem y xs (.sign a (.inl x) c) =
      some ((sig (some (.inr a))).sign ((sig (some (.inr a))).keygen (y.2 (.inr a))).2 (.inl (H (.inr x))) c) := rfl
end Clash

variable {U V : Type} [Fintype U] [Fintype V] [Nonempty V] (row : U → V) (keyed : V → Prop) (u : U)
/-- Four parties, or three with one missing, run the session on signed digests to a final table, a vote and an answered
test, on every draw and for each H. -/
theorem hashed_runs {n : ℕ} (h3 : 3 ≤ n) (h4 : n ≤ 4) (real : Bool) (H) :
    sPlay (hashing (fun _ => plainSig (Digest ⊕ Unit)) H) real (plainKem Key) (signedPlayer (VK := Unit) (Sd := Unit)
      (Cn := Key) (EK := Unit) (Ct := Key) Key (four row keyed) Digest Unit (Unit ⊕ Unit) procOf none () () (pts n) 1 u 0)
      (fun b _ _ σ => b = true ∧ ∃ t, (t, true) ∈ σ.fixed) = 1 := by
  obtain ⟨c⟩ := four_code row keyed
  exact signedPlayer_play _ _ _ _ _ (small_ok 1 row keyed) (finds_all row keyed)
    (team row keyed h3 h4) (by change 1 < 3; norm_num) c _ (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun π => Prod.ext (by simp [procOf, frame]) (Subsingleton.elim _ _)) real
/-- At 128 parties and 2^64 calls on expanded secrets, twice the term Clash is below 2^-237. -/
theorem clash_small : 2 * clash Digest 128 (3 * 2 ^ 64) ≤ 1 / 2 ^ 237 := by
  rw [clash, Fintype.card_fin]
  set_option exponentiation.threshold 400 in norm_num
end Seed.Witness.Session
