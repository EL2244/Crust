import LargeTables.Proof.Wire.Ends.Relay.Tied
import LargeTables.Proof.Wire.Ends.Relay.Walk

/-! # The ideal side of a release: the book, and the asks in order -/
noncomputable section
namespace LargeTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Shares Position)
open MoulinCores (Chal)
open LargeTables.Wire.Ends.Laws (afterRelease)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}

theorem law_seq {X τ β : Type} {Y : X → Type} {h : (x : X) → τ → PMF (Y x × τ)} {m : ℕ} {f : Fin m → Prog X Y β} {z : Fin m → β} (K : ℕ → τ)
    (e : ∀ i : Fin m, lawWith h (f i) (K i) = .pure (z i, K (i + 1))) : lawWith h (each m f) (K 0) = .pure (z, K m) := by
  induction m generalizing K with
  | zero => rw [Subsingleton.elim z Fin.elim0]; rfl
  | succ m ih =>
    have e₀ : lawWith h (f 0) (K 0) = .pure (z 0, K 1) := e 0
    rw [each, lawWith_seq, e₀, PMF.pure_bind, lawWith_seq, ih (fun i => K (i + 1)) fun i => e i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun w => PMF.pure (w, K (m + 1))) (Fin.cons_self_tail z)

variable {K : Book p} {j : p.Party} {n : Name} {o : Open p}
/-- The book after a release, but for records. -/
def released (K : Book p) (j : p.Party) (n : Name) (o : Open p) : Book p := if p.chain then K.send j n o else (K.send j n o).leave j n fun _ => False
variable (C) in
/-- The guard under which a release makes positions ready. -/
def Readies (K : Book p) (j : p.Party) (n : Name) (o : Open p) (r : Record p) : Prop :=
  (K.send j n o).Agreed C o.view ∧ r.true ∧ o.view.numbers = r.numbers.map (·.2)
theorem after_swap (ρ) : afterRelease C (swap K ρ) j n o = swap (released K j n o)
    ((ρ n).elim ρ fun r => if Readies C K j n o r then update ρ n (some { r with ready := o.view.sent }) else ρ) := by
  have e : ((swap K ρ).send j n o).records n = ρ n := rfl
  simp only [afterRelease, released, e]
  cases ρ n with
  | none => dsimp only [Option.elim]; split_ifs <;> rfl
  | some r =>
    dsimp only [Option.elim]
    by_cases z : Readies C K j n o r
    · rw [if_pos z]; erw [if_pos z]; split_ifs <;> rfl
    · rw [if_neg z]; erw [if_neg z]; split_ifs <;> rfl
theorem released_key : (released K j n o).key = K.key := by rw [released]; split_ifs <;> rfl
theorem released_committed : (released K j n o).committed = K.committed := by rw [released]; split_ifs <;> rfl

theorem ask_none (e : ∀ r, K.records n = some r → ¬ (r.asked < r.ready ∧ r.passed = none)) : Book.step C Q (.ask n) K = pure (none, K) := by
  cases hk : K.key with
  | none => exact Laws.step_none hk nofun
  | some k =>
    simp only [Book.step, hk, act]
    cases hr : K.records n with
    | none => rfl
    | some r =>
      dsimp only [Option.elim]
      split
      · rw [if_neg (e r hr)]
      · rfl
theorem ask_some (hk : K.key ≠ none) {r x y} (hr : K.records n = some r) (hx : r.list.positions[r.asked]? = some x) (hy : r.numbers[r.asked]? = some y)
    (a : r.asked < r.ready ∧ r.passed = none) (T : Tbl R) (V : Vault p) :
    let z := if (V.kits x.kit).Passes (index y.2) then some (V.masks x.attempt + modq (scale y.1 key.2.1)) else none
    lawWith (above g C Q ν key) (pass (.ask n)) (T, K, V) = .pure (some z, T, K.note n { r with asked := r.asked + 1, passed := z.map fun _ => r.asked }, V) := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
  intro z
  rw [above_call]
  simp only [Book.step, hk, act, hr, Option.elim, hx, hy, if_pos a, lawWith_map]
  erw [law_vault]
  exact (congrArg (PMF.map _) (PMF.pure_map ..)).trans (PMF.pure_map ..)
theorem passes_cell (κ : Kit) (D : Long) : κ.Passes (Fin.ofNat 128 (index D % 128).toNat).val ↔ κ.Passes (index D) := by
  have a : 0 ≤ index D % 128 := Int.emod_nonneg _ (by norm_num)
  have b : index D % 128 < 128 := Int.emod_lt_of_pos _ (by norm_num)
  have c : (((Fin.ofNat 128 (index D % 128).toNat).val : ℕ) : ℤ) = index D % 128 := by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg a]
  rw [Kit.Passes, Kit.Passes, c, show ((κ.cell : ℤ) - index D % 128 - 5) % 128 = (κ.cell - index D - 5) % 128 by omega]

variable {s : State R} {B : Rec R} {toss : Name → Option p.Toss} {v : View p} {chals : List Chal} {r : Record p}
/-- The replies that the board names. -/
def replies (C : Finset p.Party) (B : Rec R) (J : Job R) (chals : List Chal) (j : p.Party) (v : View p) (i : Fin 16) : Option (Option (Vec 5 Fq)) :=
  if B.Shows C J chals j v i then some (if J.Passes v i then some (J.resp i (chals.getD i 0)) else none) else none
/-- The asks after the last message on a true view. -/
theorem asks_shown (e : Ends C B j (s.listJob key v.list) chals v r) (k : Known C B toss v.list.coin r (s.listJob key v.list))
    (num : r.numbers = chals.zip ((s.listJob key v.list).numbers chals)) (len : chals.length = v.list.positions.length) (hk : K.key ≠ none) (ρ) (T : Tbl R)
    {L : Prop} (hL : L) : let w := walked (B.Shows C (s.listJob key v.list) chals j v) ((s.listJob key v.list).Passes v) { r with ready := v.sent }
    lawWith (above g C Q ν key) (each 16 fun i => if Released v i ∧ L then pass (.ask v.list.coin) else pure none)
      (T, swap K (update ρ v.list.coin (some (w 0))), vaultOf s) =
      .pure (replies C B (s.listJob key v.list) chals j v, T, swap K (update ρ v.list.coin (some (w 16))), vaultOf s) := by
  intro w
  set J := s.listJob key v.list with hJ
  refine law_seq (fun i => (T, swap K (update ρ v.list.coin (some (w i))), vaultOf s)) fun i => ?_
  obtain ⟨w₁, -, w₃, -, w₅⟩ := walked_same (B.Shows C J chals j v) (J.Passes v) { r with ready := v.sent } i
  obtain ⟨p₁, p₂⟩ := e.walk k i
  have rc : (swap K (update ρ v.list.coin (some (w i)))).records v.list.coin = some (w i) := update_self ..
  by_cases x : B.Shows C J chals j v i
  · have x' := (e.shows i).1 x
    have np : (w i).passed = none := Option.eq_none_iff_forall_ne_some.2 fun m c =>
      ((p₁ m).1 c).elim (fun y => e.dead k y _ x) fun y => x'.2 m y.1 y.2.2
    have ai : (w i).asked = i := by rw [p₂ np]; omega
    have lt : i.val < v.list.positions.length := x'.1.2.trans_le e.sent
    have lc : i.val < chals.length := len ▸ lt
    have hx : (w i).list.positions[(w i).asked]? = some (position v i) := by
      rw [ai, w₁, e.list, position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]; rfl
    have nl : (J.numbers chals).length = chals.length := by simp [Job.numbers]
    have hy : (w i).numbers[(w i).asked]? = some (chals.getD i 0, v.numbers.getD i 0) := by
      rw [ai, w₃, num, e.numbers, List.getElem?_zip_eq_some, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lc,
        List.getElem?_eq_getElem (nl ▸ lc)]
      exact ⟨rfl, rfl⟩
    have ps : ((vaultOf s).kits (position v i).kit).Passes (index (v.numbers.getD i 0)) ↔ J.Passes v i :=
      (passes_cell ..).symm.trans (and_iff_right lt).symm
    have rs : (vaultOf s).masks (position v i).attempt + modq (scale (chals.getD i 0) key.2.1) = J.resp i (chals.getD i 0) := (if_pos lt).symm
    rw [if_pos ⟨x.1, hL⟩, ask_some (K := swap K (update ρ v.list.coin (some (w i)))) hk rc hx hy ⟨by rw [ai, w₅]; exact x'.1.2, np⟩]
    simp only [ps, rs, replies, if_pos x, ai]
    refine congrArg (fun K' => PMF.pure (_, T, K', vaultOf s)) ?_
    simp only [w, walked, if_pos x, swap, Book.note, update_idem]
    split_ifs <;> rfl
  · have st : w (i + 1) = w i := if_neg x
    simp only [replies, if_neg x, st]
    split_ifs with y
    · refine above_pure (ask_none fun r' c ⟨_, np⟩ => x ((e.shows i).2 ⟨y.1, fun m lt q => ?_⟩))
      cases rc.symm.trans c
      have ex : ∃ m, J.Passes v m := ⟨m, q⟩
      have le := Nat.find_min' ex q
      have old : r.passed = none := Option.eq_none_iff_forall_ne_some.2 fun m' c => by rw [(p₁ m').2 (.inl c)] at np; cases np
      have lo : v.counts.dropLast.sum ≤ Nat.find ex := by
        by_contra c; exact (k.verdicts v e.list.symm e.true).1 old _ (by rw [k.asked old, e.ready k]; omega) (Nat.find_spec ex)
      have := y.1.2
      rw [(p₁ _).2 (.inr ⟨by omega, (e.shows _).2 ⟨⟨lo, by omega⟩, fun _ => Nat.find_min ex⟩, Nat.find_spec ex⟩)] at np; cases np
    · rfl
/-- No ask answers while each record has been asked up to its ready positions. -/
theorem asks_silent (e : ∀ r, K.records n = some r → r.passed = none → r.asked = r.ready) (P : Fin 16 → Prop) [DecidablePred P] (T : Tbl R) (V : Vault p) :
    lawWith (above g C Q ν key) (each 16 fun i => if P i then pass (.ask n) else pure none) (T, K, V) = .pure (fun _ => none, T, K, V) := by
  refine law_seq (fun _ => (T, K, V)) fun i => ?_
  split_ifs
  · exact above_pure (ask_none fun r c ⟨a, b⟩ => by rw [e r c b] at a; exact lt_irrefl _ a)
  · rfl

end LargeTables.Wire.Ends.Relay
