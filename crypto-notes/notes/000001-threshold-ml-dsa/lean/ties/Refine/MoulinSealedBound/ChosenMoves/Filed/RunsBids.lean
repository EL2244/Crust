import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.LastRun
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.FileRun
/-! # The paths on bytes to the last reply and to a key file, with a test on each bid -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (Sc lvl all_rounds lvl_self lvl_out lvl_other lvl_next)
open MoulinMajority.Witness.More (fineTable)
open MoulinMajority.Witness (servedLog servedW)
open MoulinMajority.Linking (Follows passAt)
open MoulinMajority.Sealed.Seen (eval_send eval_asked)
variable {U : Sequel} {S : Sc} {v : Sit → Vals}

/-- On the bid b, party j stores the key, if its level is the one for the store. -/
def Storing (S : Sc) (n : ℕ) (j : Sit) (b : Bid) (o : Answers) (c : Board) : Prop := n = passAt S.t + S.sto →
  ∃ y, (eval o (rule.answer (.step j 0 (.inr b)) c)).1 = some (y, []) ∧ y.stored = some S.key ∧ y.mark = some (S.t, ridAt S.t, n - 1)
def Along (S : Sc) (v : Sit → Vals) (p : ℕ) (b₀ : Sit → Bid) (P : Sit × Bid → Prop) (n : ℕ) (D : Finset Sit) (l : List (Sit × Bid)) (E : Answers → Board → Prop) : Prop := (∀ x ∈ l, P x) ∧
  ∀ o a T c₀ M, Steps o a → (∀ j, Quiet S.g T j (a j)) →
    (∀ j ∈ sits S.t, ∀ i h out, a j (.flow i h (ridAt S.t) out S.t.receivers) = if out then S.T j i else S.T i j) → M S.t (ridAt S.t) → OpensN S v p b₀ c₀ →
    StandsN S v p c₀ M 0 ∅ c₀ → StandsN S v p c₀ M n D (after o l c₀) ∧ (GatedAt 1 (seen c₀) → GatedAt 1 (seen (after o l c₀))) ∧ E o c₀
variable {p : ℕ} {b₀ : Sit → Bid} {P : Sit × Bid → Prop}
theorem along_step (ok : Plot S v) (form : Forms S.t) (H : Fine S) (h₀ : ∀ j, P (j, b₀ j)) (h₁ : ∀ n j, n < takesOf S.t j → P (j, .feed p (.reply (replyTo S.t (S.B n) n j))))
    {n D j l E} (hD : j ∉ D) (hj : j ∈ sits S.t) (hn : n ≤ takesOf S.t j) (h : Along S v p b₀ P n D l E) :
    Along S v p b₀ P n (insert j D) (l ++ [(j, if n = 0 then b₀ j else .feed p (.reply (replyTo S.t (S.B (n - 1)) (n - 1) j)))])
      fun o c₀ => Storing S n j (if n = 0 then b₀ j else .feed p (.reply (replyTo S.t (S.B (n - 1)) (n - 1) j))) o (after o l c₀) := by
  obtain ⟨hl, h⟩ := h
  refine ⟨fun x m => (List.mem_append.1 m).elim (hl x) fun m => by rw [List.mem_singleton.1 m]; split_ifs; exacts [h₀ j, h₁ _ j (by omega)], fun o a T c₀ M s q f m op z => ?_⟩
  obtain ⟨h, gt, -⟩ := h o a T c₀ M s q f m op z
  rw [after_append, after_cons]
  beta_reduce
  generalize after o l c₀ = c at h gt ⊢
  have dk := h.desk j hj
  rw [levelN, if_pos hj, lvl_out hD, min_eq_left (by omega)] at dk
  show StandsN S v p c₀ M n _ (eval o (rule.answer (.step j 0 (.inr _)) c)).2 ∧ (_ → GatedAt 1 (seen (eval o (rule.answer (.step j 0 (.inr _)) c)).2)) ∧
    Storing S n j _ o c
  rcases n with _ | n
  · obtain ⟨κ₀, nm⟩ := dk.named
    obtain ⟨src, κ, g₁, g₂, g₃⟩ := op.2 j hj _ (nm.trans (by rw [if_neg (by omega), List.append_nil]))
    obtain ⟨x, w, e, cl⟩ := s c j _ _ h.clear g₁
    obtain ⟨d₁, d₂, d₃, d₄⟩ := dk.opens ok form (q j) (mem_inter.1 hj).1 g₂ g₃ src
    rw [if_pos rfl, e]
    exact ⟨h.step hD hj hn m cl d₁ d₂ (fun e => by have := ok.ok.long; omega) fun z u => ⟨(d₄ z u).1, op.1 _ (d₄ z u).2.symm⟩, fun g => gated_add (gt g) _ _ fun k u => (by rw [d₃] at u; cases u),
      fun e => by have := ok.ok.long; omega⟩
  · obtain ⟨x, w, e, cl⟩ := s c j _ _ h.clear (.feed p (replyTo S.t (S.B n) n j))
    obtain ⟨d₁, d₂, d₃, d₄⟩ := dk.feeds ok form (q j) (mem_inter.1 hj).1 (f j hj) hn
    rw [if_neg n.succ_ne_zero, Nat.add_sub_cancel, e]
    refine ⟨h.step hD hj hn m cl d₁ d₂ d₄ fun z u => (by rw [d₃] at u; cases u), fun g => gated_add (gt g) _ _ fun k u hk => ?_, fun e' => ⟨_, congrArg Prod.fst e, (d₄ e').1, d₂⟩⟩
    have st := dk.feeds' ok form (q j) (mem_inter.1 hj).1 (f j hj) hn
    rw [st] at u
    split_ifs at u with b
    swap; · cases u
    obtain rfl : S.key = k := Option.some.inj u
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, six, all⟩ := H j hj (b ▸ hn) hk
    refine ⟨S.t, ridAt S.t, n, d₂, p₁, p₂, p₃, p₄, p₅, p₆, p₇, fun i hi k hk => h.took i k ?_⟩
    obtain ⟨a₁, a₂⟩ := all i (mem_sdiff.1 hi).1
    have : n + 1 ≤ lvl (n + 1) D i := by unfold lvl; split_ifs <;> omega
    rw [levelN, if_pos a₁]; omega
theorem Along.same {n D n' D' l E} (h : Along S v p b₀ P n D l E) (e : ∀ j, levelN S n' D' j = levelN S n D j) : Along S v p b₀ P n' D' l E :=
  ⟨h.1, fun o a T c₀ M s q f m op z => (h.2 o a T c₀ M s q f m op z).imp_left fun u => u.same e⟩
theorem along (ok : Plot S v) (form : Forms S.t) (H : Fine S) (h₀ : ∀ j, P (j, b₀ j)) (h₁ : ∀ n j, n < takesOf S.t j → P (j, .feed p (.reply (replyTo S.t (S.B n) n j)))) (n) (hn : n ≤ 28) :
    ∃ l E, Along S v p b₀ P n ∅ l E := by
  refine all_rounds (N := 28) (X := fun n D => ∃ l E, Along S v p b₀ P n D l E) (fun n _ D j hD ⟨l, E, h⟩ => ?_)
    (fun n _ ⟨l, E, h⟩ => ⟨l, E, h.same fun j => by rw [levelN, levelN, lvl_next]⟩) ⟨[], fun _ _ => True, nofun, fun _ _ _ _ _ _ _ _ _ _ z => ⟨z, id, trivial⟩⟩ n hn
  by_cases u : j ∈ sits S.t ∧ n ≤ takesOf S.t j
  · exact ⟨_, _, along_step ok form H h₀ h₁ hD u.1 u.2 h⟩
  refine ⟨l, E, h.same fun i => ?_⟩
  by_cases e : i = j
  · subst e; unfold levelN; split_ifs with w
    · rw [lvl_self, lvl_out hD]; have := not_and.1 u w; omega
    · rfl
  · exact levelN_other e
theorem handedS {S S' : Sc} (ok : Plot S 0) (ok' : Plot S' fun j => if j ∈ Tri.members 0 then S.v j else 0) (t₁ : S.t = tK) (t₂ : S'.t = tH S.key) (home : S.key.committee = 0)
    (g₂ : S'.g = S.g) (T₂ : S'.T = 0) (k₂ : S'.key = { S.key with runNo := 1, committee := 1 }) (s₁ : S.sto = 4) (s₂ : S'.sto = 3)
    (p₀ : ∀ j t p joins, MoulinMajority.ByteMove.Hand.Kind t → (Option.isSome joins → t ≠ tK) → P (j, .open p (encode (partsOf t)) 0 0 joins (roster 0) (roster 1)))
    (p₁ : ∀ t b n j p, MoulinMajority.ByteMove.Hand.Kind t → n < takesOf t j → P (j, .feed p (.reply (replyTo t b n j)))) :
    ∃ l l' y', l = l' ++ [(⟨3, by decide⟩, .feed 1 (.reply y'))] ∧ (∀ x ∈ l, P x) ∧ ∀ o a, Steps o a → (∀ j, Quiet S.g S.T j (a j)) → Storing S' 6 ⟨3, by decide⟩ (.feed 1 (.reply y')) o (after o l' start) ∧ toldV o (l.map fun x => (x.1, .inr x.2)) start = after o l start ∧ GatedAt 1 (seen (after o l start)) ∧ Handed' S.key S'.key S.v S'.v (after o l start) ∧
      (∀ j ∈ new, ∃ N, Desked S' (fun j => if j ∈ Tri.members 0 then S.v j else 0) 1 N 7 j ((after o l start).state j).1.1.2) ∧ ∃ l₁ l₂, l = l₁ ++ l₂ ∧ (∀ x ∈ l₁, joining (G := Tri) (.inr x.2) = none) ∧
        ((zeros 64, S.key, roster 0) ∈ ((after o l₁ start).state ⟨0, by decide⟩).2.2 ∧ ∀ x ∈ l₂, ∀ p task period seed key old new, x.2 = .open p task period seed (some key) old new → old = roster 0) ∧
        ∀ x ∈ l₂, Vetted (K := kem) (after o l₁ start).log (.inr x.2) ∧ ∀ z ∈ joining (G := Tri) (.inr x.2), z = (zeros 64, S.key) := by
  obtain ⟨l₁, _, pl₁, h₁⟩ := along (p := 0) (b₀ := fun _ => .open 0 (encode (partsOf tK)) 0 0 none (roster 0) (roster 1)) (P := fun x => P x ∧ ((∃ y, x.2 = Bid.feed 0 y) ∨ x.2 = .open 0 (encode (partsOf tK)) 0 0 none (roster 0) (roster 1)))
    ok (formPart _ ok.kind) (fun _ _ _ u => by rw [home] at u; cases u) (fun j => ⟨p₀ j _ _ _ (.inl rfl) nofun, .inr rfl⟩) (fun n j u => ⟨p₁ _ _ n j _ ok.kind u, .inl ⟨_, rfl⟩⟩) 28 le_rfl
  have hl₁ := fun x m => (pl₁ x m).2
  have fine : Fine S' := fun j _ u _ => by
    have fit := kind_ok ok'.kind
    rw [sits, t₂, show seats (tH S.key) = univ from all_seats _] ; rw [t₂, s₂] at u; rw [t₂] at fit; rw [k₂, s₂]
    have hj : j ∈ Tri.members 1 := by
      by_contra x
      have x : j ∈ Tri.members 0 := (by decide : ∀ j : Sit, j ∉ Tri.members 1 → j ∈ Tri.members 0) j x
      have : takesOf (tH S.key) j = 5 := if_pos x
      have : MoulinMajority.Linking.passAt (tH S.key) = 3 := rfl
      omega
    refine ⟨nofun, hj, rfl, code_one.symm, rfl, fit, by rintro _ ⟨⟩; rfl, le_rfl, fun i _ => ⟨by simp, ?_⟩⟩
    show 5 ≤ if i ∈ Tri.members 0 then 5 else 6
    split_ifs <;> omega
  let j₀ : Sit := ⟨0, by decide⟩; let j₁ : Sit := ⟨3, by decide⟩
  have a₁ : sits S.t = Tri.members 0 := by rw [sits, inter_univ]; exact t₁ ▸ MoulinMajority.ByteMove.Hand.Script.Kind.act rfl
  have a₂ : sits S'.t = univ := by rw [sits, show seats S'.t = univ from t₂ ▸ all_seats _, univ_inter]
  have ne : one ≠ 0 := fun e => by have := congrFun e 0; revert this; decide
  have other (j : Sit) : j ∉ Tri.members 0 ↔ j ∈ Tri.members 1 := by revert j; decide
  let b₂ (j : Sit) : Bid := .open 1 (encode (partsOf (tH S.key))) 0 0 (if j ∈ Tri.members 0 then none else some S.key) (roster 0) (roster 1)
  let P₂ (x : Sit × Bid) := P x ∧ ((∃ y, x.2 = Bid.feed 1 y) ∨ x.2 = b₂ x.1)
  have q₀ (j) : P₂ (j, b₂ j) := ⟨p₀ j _ _ _ (t₂ ▸ ok'.kind) fun _ => nofun, .inr rfl⟩
  have q₁ (n j) (u : n < takesOf S'.t j) : P₂ (j, .feed 1 (.reply (replyTo S'.t (S'.B n) n j))) := ⟨p₁ _ _ n j _ ok'.kind u, .inl ⟨_, rfl⟩⟩
  have tk (j : Sit) : takesOf S'.t j = if j ∈ Tri.members 0 then 5 else 6 := by rw [t₂]; rfl
  let j₂ : Sit := ⟨4, by decide⟩; let j₃ : Sit := ⟨5, by decide⟩
  obtain ⟨l₂, l', y', el, pl₂, h₂⟩ : ∃ l l' y, l = l' ++ [(j₁, .feed 1 (.reply y))] ∧ Along S' _ 1 b₂ P₂ 28 ∅ l fun o c₀ => Storing S' 6 j₁ (.feed 1 (.reply y)) o (after o l' c₀) := by
    obtain ⟨l, E, h⟩ := along ok' (formPart _ ok'.kind) fine q₀ q₁ 6 (by decide)
    have one {D j l E} (hD : j ∉ D) (hj : j ∉ Tri.members 0) := @along_step S' _ 1 b₂ P₂ ok' (formPart _ ok'.kind) fine q₀ q₁ 6 D j l E hD (a₂ ▸ mem_univ j) (by rw [tk, if_neg hj])
    refine ⟨_, _, _, rfl, (one (j := j₁) (D := insert j₂ (insert j₃ ∅)) (by decide) (by decide) (one (j := j₂) (D := insert j₃ ∅) (by decide) (by decide) (one (j := j₃) (notMem_empty _) (by decide) h))).same fun j => ?_⟩
    rw [levelN, levelN, a₂, if_pos (mem_univ _), if_pos (mem_univ _), tk]
    revert j; decide
  have hl₂ := fun x m => (pl₂ x m).2
  refine ⟨l₁ ++ l₂, l₁ ++ l', y', by rw [el, List.append_assoc], fun x u => (List.mem_append.1 u).elim (fun u => (pl₁ x u).1) fun u => (pl₂ x u).1, fun o a st q => ?_⟩
  let M (t : Task Tri) (r : Dig) := t = tK ∧ r = 0 ∨ t = tH S.key ∧ r = one
  obtain ⟨z₁, g₁, -⟩ := h₁ _ a S.T start M st q (fun j u i h out => by rw [t₁]; exact (q j).make (a₁ ▸ u) ..) (.inl (by rw [t₁]; exact ⟨rfl, rfl⟩))
    ⟨by rw [t₁]; nofun, fun j u d _ => by
      rw [t₁]
      refine ⟨_, ⟨fun _ => none, ∅⟩, .make (a₁ ▸ u), ?_, rfl⟩
      rw [Desk.holds, (formPart tK (.inl rfl)).shape]; exact if_pos rfl⟩
    ⟨⟨fun _ h => (nomatch h), fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => rfl⟩, fun j u => by
      rw [levelN_none, if_pos u, Nat.zero_min]; exact ⟨rfl, fun _ _ => rfl, nofun, ⟨fun _ => none, ∅⟩, rfl⟩, fun _ _ => rfl, fun _ => id,
      fun l _ _ _ _ _ _ e => (by cases l <;> cases e), fun _ _ _ _ _ h => (nomatch h), fun _ => ⟨fun _ => List.nodup_nil, fun _ h => (nomatch h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [levelN_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [levelN_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [levelN_none] at h; split_ifs at h <;> omega)⟩
  generalize hc : after o l₁ start = c at z₁ g₁
  have lv (j) (u : j ∈ Tri.members 0) : levelN S 28 ∅ j = 28 := by rw [levelN_none, a₁, if_pos u, t₁]; rfl
  have held (j) (u : j ∈ Tri.members 0) : ∃ κ, (c.state j).1.1.2.named = [(zeros 64, S.key, S.v j, κ)] := by
    obtain ⟨κ, w⟩ := (z₁.desk j (a₁ ▸ u)).named
    rw [lv j u, if_pos (by rw [t₁, s₁]; decide)] at w
    exact ⟨κ, w⟩
  have key₁ : Named (seen c).events S.key := z₁.stored ⟨j₀, by rw [lv _ (by decide), t₁, s₁]; decide⟩
  obtain ⟨z₂, g₂', sto⟩ := h₂ _ a S.T c M st (g₂ ▸ q) (fun j _ i h out => by rw [t₂, T₂]; exact ((q j).move ..).trans (by split_ifs <;> rfl)) (.inr (by rw [t₂]; exact ⟨rfl, rfl⟩))
    ⟨by rw [t₂]; rintro _ ⟨⟩; exact key₁, fun j _ d e => by
      rw [t₂, Desk.holds, (formPart _ (t₂ ▸ ok'.kind)).shape]
      by_cases u : j ∈ Tri.members 0
      · obtain ⟨κ, w⟩ := held j u
        have w : d.named.lookup (zeros 64) = some (S.key, S.v j, κ) := by rw [e, w]; exact List.lookup_cons_self
        dsimp only [b₂]
        rw [if_pos u, if_pos u]
        refine ⟨_, ⟨κ, Tri.members 1⟩, .hand _ _ u home w, (if_pos rfl).trans ((if_pos u).trans ?_), rfl⟩
        show (d.named.lookup (zeros 64)).bind _ = _
        rw [w]; exact if_pos rfl
      · dsimp only [b₂]
        rw [if_neg u, if_neg u]
        exact ⟨_, ⟨fun _ => none, Tri.members 1⟩, .join _ ((other j).1 u) home, (if_pos rfl).trans (if_neg u), rfl⟩⟩
    ⟨z₁.clear, fun j u => by
      rw [levelN_none, if_pos u, Nat.zero_min]
      refine ⟨?_, fun r w => ?_, nofun, ⟨fun _ => none, ∅⟩, (List.append_nil _).symm⟩ <;> by_cases x : j ∈ sits S.t
      exacts [(z₁.desk j x).armed, by rw [z₁.rest j x]; rfl, (z₁.desk j x).free r (.inl (by omega)), by rw [z₁.rest j x]; rfl], fun _ _ => rfl, fun _ => id, z₁.trusted, z₁.marks,
      fun j => ⟨(z₁.line j).1, fun k h => (by rw [t₂, (z₁.line j).2.2 _ (by rw [t₁]; exact ne)] at h; cases h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [levelN_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [levelN_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [levelN_none] at h; split_ifs at h <;> omega)⟩
  have v₁ : ∀ x ∈ l₁.map (fun x => (x.1, (.inr x.2 : Command (types Tri Unit) ⊕ Bid))), Vetted (K := kem) start.log x.2 := fun x m z u => by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    rcases hl₁ b mb with ⟨y, e⟩ | e <;> (dsimp only at u; rw [e] at u; cases u)
  have v₂ : ∀ x ∈ l₂.map (fun x => (x.1, (.inr x.2 : Command (types Tri Unit) ⊕ Bid))), Vetted (K := kem) c.log x.2 := fun x m z u => by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    rcases hl₂ b mb with ⟨y, e⟩ | e
    · dsimp only at u; rw [e] at u; cases u
    dsimp only at u e; rw [e] at u
    dsimp only [b₂] at u
    split_ifs at u
    · cases u
    have pf := (parts_fit (t₂ ▸ ok'.kind : MoulinMajority.ByteMove.Hand.Kind (tH S.key))).1
    have ez : z = (zeros 64, S.key) := by
      have : some (((decodeParts (encode (partsOf (tH S.key)))).getD []).getD 5 [], S.key) = some z := u
      rw [pf] at this; exact (Option.some.inj this).symm
    subst ez
    obtain ⟨i, r, x, y, n, w, k₁, k₂⟩ := key₁
    obtain ⟨e₁, w₁, q₁⟩ := List.mem_map.1 w
    obtain ⟨e₂, w₂, rfl⟩ := List.mem_map.1 w₁
    cases e₂ with
    | step => cases q₁; exact ⟨_, _, _, _, _, w₂, k₁, k₂⟩
    | corrupt => cases q₁
  refine ⟨by rw [after_append, hc]; exact sto, by rw [List.map_append, toldV_append, same_of _ _ _ v₁, told_bids, hc, same_of _ _ _ v₂, told_bids, after_append, hc], ?_⟩
  rw [after_append, hc]
  clear sto
  generalize after o l₂ c = c' at z₂ g₂' ⊢
  have lv' (j) (u : j ∈ Tri.members 1) : levelN S' 28 ∅ j = 7 := by rw [levelN_none, a₂, if_pos (mem_univ _), t₂, show takesOf (tH S.key) j = 6 from if_neg ((other j).2 u)]; rfl
  refine ⟨g₂' (g₁ fun l _ _ _ _ _ _ e => by cases l <;> cases e), ?_, fun j u => ⟨_, lv' j u ▸ z₂.desk j (a₂ ▸ mem_univ j)⟩,
    l₁, l₂, rfl, fun x m => by rcases hl₁ x m with ⟨_, e⟩ | e <;> rw [e] <;> rfl, ⟨by
      obtain ⟨κ, w⟩ := held j₀ (by decide)
      rw [hc, z₁.clear.kept, keptOf, w]; exact .head _, fun x m _ _ _ _ _ _ _ u => by
      rcases hl₂ x m with ⟨_, e⟩ | e <;> rw [e] at u
      · cases u
      · exact (Bid.open.inj u).2.2.2.2.2.1.symm⟩, fun x m => ⟨hc ▸ v₂ _ (List.mem_map_of_mem m), fun z u => ?_⟩⟩
  swap
  · rcases hl₂ x m with ⟨y, e⟩ | e <;> rw [e] at u
    · cases u
    dsimp only [b₂] at u
    split_ifs at u
    · cases u
    have : some (((decodeParts (encode (partsOf (tH S.key)))).getD []).getD 5 [], S.key) = some z := u
    rw [(parts_fit (t₂ ▸ ok'.kind : MoulinMajority.ByteMove.Hand.Kind (tH S.key))).1] at this; exact (Option.some.inj this).symm
  refine ⟨z₂.clear, z₂.trusted, fun j => (z₂.line j).1, let ⟨i, r, x, y, n, u, v⟩ := key₁; ⟨i, r, x, y, n, z₂.kept u, v⟩,
    z₂.stored ⟨j₁, by rw [lv' _ (by decide), t₂, s₂]; show 3 + 3 < 7; decide⟩, z₂.marks,
    by have := z₂.ran ⟨j₁, by rw [lv' _ (by decide)]; decide⟩; rwa [t₂] at this, fun i u => ?_, fun i u => ?_⟩
  · obtain ⟨κ, w⟩ := held i u
    obtain ⟨_, w'⟩ := (z₂.desk i (a₂ ▸ mem_univ i)).named
    exact ⟨κ, by rw [w', w]; exact .head _⟩
  · have dk := z₂.desk i (a₂ ▸ mem_univ i)
    obtain ⟨κ, w⟩ := dk.named
    rw [lv' i u, if_pos (by rw [t₂, s₂]; show 3 + 3 < 7; decide), z₁.rest i (by rw [a₁]; exact (other i).2 u)] at w
    exact ⟨dk.armed, dk.free 2 (.inl (by omega)), κ, w⟩
/-- The key has moved within the budget, the caps and the trust, no ciphertext has two secrets, and no name has two values. -/
def Settled (key : KeyInfo) (c : Board) : Prop := Handover (seen c) key 1 one ∧ Budget (seen c) ∧ Capped (seen c) ∧ ¬ RealKem.Twice kem W (asRead c) ∧ ¬ Split c
/-- The reply y with other bytes in its row of hashes. -/
def falsely (y : Bytes) : Bytes := y.take (y.length - 384) ++ List.replicate 384 1
theorem last_long (key b j) : 432 ≤ (replyTo (tH key) b 6 j).length := by
  simp only [replyTo, List.length_append, zeros, List.length_replicate, places, show ¬ 6 ≤ 1 by decide, if_false]; omega
theorem false_step {S : Sc} {v key} (ok : Plot S v) (ht : S.t = tH key) {j : Sit} (hj : j ∈ new) {a : (x : Wish Tri) → x.Ans} {T} (q : Quiet S.g T j a) {N} {d : Desk Tri}
    (h : Desked S v 1 N 7 j d) {y : Bytes} (hy : 432 ≤ y.length) : (eval a (d.step j W (.inr (.feed 1 (.reply (falsely y)))))).1.word = .nothing := by
  obtain ⟨x, hx, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -, h₉⟩ := h.seat 6 rfl
  obtain ⟨len, hd, hr, pr⟩ := h₉ (by decide)
  obtain ⟨bt, wt, le, f₁, f₂, f₃⟩ := hd.shows
  have dp : x.proc.depth = 6 := by simp only [Proc.depth, bt, if_true, len]
  have ev : everyone x.proc.t = univ := by rw [h₁, ht]; show Tri.members 0 ∪ Tri.members 1 = univ; decide
  have sl : (placed x.proc.t (everyone x.proc.t)).length = 6 := by rw [placed, List.length_append, length_sort, length_sort, card_sdiff_add_card_inter, ev]; rfl
  have ix : (placed x.proc.t (everyone x.proc.t)).idxOf j < 6 := sl ▸ List.idxOf_lt_length_iff.2 (by rw [placed, ev]; simp [em'])
  have lt : (y.take (y.length - 384)).length = y.length - 384 := List.length_take_of_le (Nat.sub_le ..)
  have ly : (falsely y).length = y.length := by rw [falsely, List.length_append, lt, List.length_replicate]; omega
  have tk : eval a (x.take j W [] (eval a (x.reads j W (.reply (falsely y))))) = some (.nothing, { x with proc.live := false }, none) := by
    have dr : eval a (x.take j W [] (.layer .drop)) = some (.nothing, { x with proc.live := false }, none) := by
      unfold Seat.take; dsimp only
      rw [if_neg (by rw [h₁, ht]; exact Bool.false_ne_true), if_pos ⟨h₂ (.inr (ht ▸ hj)), .inr (wt _ rfl)⟩]; rfl
    unfold Seat.reads; dsimp only
    rw [if_neg (by rw [h₁, ht]; exact Bool.false_ne_true), eval_pure, sl, dp, ly, if_neg (show ¬ 6 ≤ 1 by decide), if_neg (by omega), if_neg (show ¬ 6 = 0 by decide)]
    split
    swap; · exact dr
    unfold Seat.take; dsimp only
    rw [if_neg (by rw [h₁, ht]; exact Bool.false_ne_true), if_pos ⟨h₂ (.inr (ht ▸ hj)), wt _ rfl⟩, Seat.reply, eval_bind, eval_old, q.part, if_pos]
    · rfl
    intro e
    have := congrFun e 0
    dsimp only at this
    rw [show y.length - 64 * 6 - 48 + 48 = y.length - 384 by omega, falsely, List.drop_left' lt] at this
    generalize (placed x.proc.t (everyone x.proc.t)).idxOf j = k at ix this
    revert this; interval_cases k <;> decide +kernel
  simp only [Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, h.armed, tk, eval_pure]
  rfl
theorem lastS (p₀ : ∀ j t p joins, MoulinMajority.ByteMove.Hand.Kind t → (Option.isSome joins → t ≠ tK) → P (j, .open p (encode (partsOf t)) 0 0 joins (roster 0) (roster 1)))
    (p₁ : ∀ t b n j p, MoulinMajority.ByteMove.Hand.Kind t → n < takesOf t j → P (j, .feed p (.reply (replyTo t b n j)))) :
    ∃ f s l y' b key, key.committee = 0 ∧ (∀ x ∈ l ++ [((⟨3, by decide⟩ : Sit), Bid.feed 1 (.reply y'))], P x) ∧
      let o := tableWith fineTable f s 0; let j : Sit := ⟨3, by decide⟩; let at' (y : Bytes) (c : Board) := eval o (rule.answer (.step j 0 (.inr (.feed 1 (.reply y)))) c)
      let r := at' y' (after o l start)
      (∃ z n, r.1 = some (z, []) ∧ z.stored.isSome ∧ z.mark = some (tH key, one, n)) ∧
      ((at' (replyTo (tH key) b 6 j) r.2).1.map (·.1.word) = some (.octets [1]) ∧ Settled key (at' (replyTo (tH key) b 6 j) r.2).2) ∧
      (at' (falsely (replyTo (tH key) b 6 j)) r.2).1.map (·.1.word) = some .nothing ∧ ¬ RealKem.Twice kem W (asRead (at' (falsely (replyTo (tH key) b 6 j)) r.2).2) ∧ ¬ Split (at' (falsely (replyTo (tH key) b 6 j)) r.2).2 := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂, fine, t0, α, α', α0, α0', li, li'⟩ := keyPart formPart
  obtain ⟨U₀, e₁, e₂, b₀, f₀⟩ := batchPart S'.key S'.v α' (by rw [k₂]) li'
  obtain ⟨BW, qW, σ, ph⟩ := phasePart U₀ α' b₀ f₀ (by rw [e₁, k₂]; exact t0) α0' (e₂ ▸ li')
  let U : Sequel := { U₀ with BW := BW, qW := qW, σ := σ }
  have bt : U.Batch := ⟨b₀.home, b₀.plain, b₀.first, b₀.done, b₀.early, b₀.enter, b₀.late, b₀.ready, b₀.echo⟩
  have uk : U.key = { S.key with runNo := 1, committee := 1 } := e₁.trans k₂
  obtain ⟨l₀, l', y', el, pl, h₀⟩ := handedS ok ok' t₁ t₂ home g₂ T₂ k₂ s₁ s₂ p₀ p₁
  obtain ⟨f, s, -, tb⟩ := tableNext S.T U.T U.key (t₁ ▸ ok.ok.plain) bt.plain
  obtain ⟨a, q, mem, st⟩ := tb 0
  obtain ⟨sto, -, hr, h₀, dk, -⟩ := h₀ _ a (fun c i b x cl g => st c i _ _ cl (.old _ _ g)) fun j => fine ▸ (q j).1
  rw [← e₁, ← e₂] at h₀
  let j₀ : Sit := ⟨0, by decide⟩; let j₁ : Sit := ⟨3, by decide⟩
  have one' (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  have fine' (c₀ : Board) (h₀ : Handed' S.key U.key S.v U.v c₀) (L : Log (layered W)) (ran : ∀ {t rid}, Ran L t rid → t = tK ∧ rid = 0 ∨ t = tH S.key ∧ rid = one)
      (good : ∀ r, ¬ L.Corrupt j₀ ∧ (ages L j₀ r).Nodup) : Budget L ∧ Caps L :=
    ⟨fun t rid v => by rcases ran v with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨j₀, mem_union_left _ (show j₀ ∈ Tri.members 0 by decide), good _⟩,
      one' _ 0 fun y ⟨_, v⟩ => (ran v).elim (·.2) (nomatch ·.1), one' _ one fun y ⟨_, _, _, v⟩ => (ran v).elim (nomatch ·.1) (·.2)⟩
  have clean (c₀ : Board) (h : Clear c₀) (j) (u : Event.corrupt j ∈ (seen c₀).events) : False := by
    obtain ⟨e, u, w⟩ := List.mem_map.1 u
    obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
    cases e' with
    | step => cases w
    | corrupt => cases w; exact h.clean _ u'
  refine ⟨f, s, l', y', S'.B 6, S.key, home, el ▸ pl, ?_⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · obtain ⟨z, u₁, u₂, u₃⟩ := sto (by rw [t₂, s₂]; rfl)
    exact ⟨z, _, u₁, by rw [u₂]; rfl, by rw [u₃, t₂]; rfl⟩
  rw [show (eval (tableWith fineTable f s 0) (rule.answer (.step j₁ 0 (.inr (.feed 1 (.reply y')))) (after (tableWith fineTable f s 0) l' start))).2 = after (tableWith fineTable f s 0) l₀ start by
    rw [el, after_append, after_cons]; rfl, ← t₂]
  clear sto el pl
  generalize after (tableWith fineTable f s 0) l₀ start = c₀ at h₀ hr dk ⊢
  have hand := (uk ▸ h₀ : Handed' S.key _ S.v U.v c₀).handover home hr
  obtain ⟨N, dk⟩ := dk j₁ (by decide)
  obtain ⟨u, w, e, cl⟩ := st c₀ j₁ _ _ h₀.clear (.old _ _ (.feed 1 (replyTo S'.t (S'.B 6) 6 j₁)))
  have ls := last_step ok' t₂ (by decide : j₁ ∈ new) (g₂ ▸ fine ▸ (q j₁).1) dk
  obtain ⟨u', w', e', cl'⟩ := st c₀ j₁ _ _ h₀.clear (.old _ _ (.feed 1 (falsely (replyTo S'.t (S'.B 6) 6 j₁))))
  have es := false_step ok' t₂ (by decide : j₁ ∈ new) (g₂ ▸ fine ▸ (q j₁).1) dk (y := replyTo S'.t (S'.B 6) 6 j₁) (t₂ ▸ last_long ..)
  refine ⟨?_, by rw [e']; exact ⟨congrArg some es, fun ⟨i, _, x, u, y, v, _, w⟩ => w ((cl'.made i x u).trans (cl'.made i y v).symm), fun ⟨i, _, x, u, y, v, q, w⟩ => w ((cl'.tops i x u).trans (q ▸ (cl'.tops i y v).symm))⟩⟩
  clear e' cl' es
  dsimp only at ls ⊢
  rw [e]
  generalize eval (a j₁) (Desk.step j₁ W _ (Sum.inr (Order.feed 1 _))) = z at ls cl ⊢
  obtain ⟨wd, mk, tr⟩ := ls
  rw [t₂] at mk
  let L : Log (layered W) := (seen c₀).add (.step j₁ 0 (.inr (.copy 0 0)) z.1 [])
  refine ⟨congrArg some wd, ?_⟩
  show Handover L _ _ _ ∧ Budget L ∧ Capped L ∧ _
  obtain ⟨bu, ca⟩ := fine' c₀ h₀ L (fun ⟨_, _, _, _, _, _, m, e⟩ => by
      rcases List.mem_cons.1 m with v | v
      · cases v; rw [mk] at e; cases e; exact .inr ⟨rfl, rfl⟩
      · exact (h₀.marks _ _ _ _ _ v).2 _ e)
    fun r => ⟨fun u => clean c₀ h₀.clear _ (by simpa [L, Log.Corrupt, Log.add] using u), by rw [ages_add _ _ _ _ _ _ (k := some 6) mk, if_neg fun u => absurd u.1 (by decide)]; exact h₀.line _ r⟩
  exact ⟨let ⟨b, i, r, x, y, n, b', k, e, v⟩ := hand; ⟨_ :: b, i, r, x, y, n, b', k, congrArg (_ :: ·) e, v⟩, bu,
    ⟨ca, fun _ _ _ _ _ _ v => (List.mem_cons.1 v).elim (fun u => by cases u) (fun v => by cases (h₀.marks _ _ _ _ _ v).1), trusted_add h₀.trusted _ _ fun t m => by rw [tr] at m; cases m⟩,
    fun ⟨i, _, x, u, y, v, _, w⟩ => w ((cl.made i x u).trans (cl.made i y v).symm), fun ⟨i, _, x, u, y, v, q, w⟩ => w ((cl.tops i x u).trans (q ▸ (cl.tops i y v).symm))⟩
theorem fileS {Q : Sit × (Command (types Tri Unit) ⊕ Bid) → Prop}
    (p₀ : ∀ j t p joins, MoulinMajority.ByteMove.Hand.Kind t → (Option.isSome joins → t ≠ tK) → Q (j, .inr (.open p (encode (partsOf t)) 0 0 joins (roster 0) (roster 1))))
    (p₁ : ∀ t b n j p, MoulinMajority.ByteMove.Hand.Kind t → n < takesOf t j → Q (j, .inr (.feed p (.reply (replyTo t b n j))))) (p₂ : ∀ U n j, n < 20 → Q (j, moveAt U n j)) :
    ∃ f s l key, key.committee = 0 ∧ (∃ σ, ∀ msg, fixed fineTable (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True) ∧ (∀ x ∈ l, Q x) ∧
      let o := tableWith fineTable f s 0; let j : Sit := ⟨3, by decide⟩; let key' : KeyInfo := { key with runNo := 1, committee := 1 }
      let r := eval o (rule.answer (.step j 0 (.inl (.sign (filing key')))) (told o l start))
      let a := eval o (rule.answer (.step j 0 (.inr (.file 2 0 (reported key') (encode [List.ofFn two, counted [0], 255 :: zeros 64])))) r.2)
      (∃ report σ, (eval o ((Filed.behind (fun _ => offering report (reported key') σ (l ++ [(j, .inl (.sign (filing key'))),
        (j, .inr (.file 2 0 (reported key') (encode [List.ofFn two, counted [0], 255 :: zeros 64])))])) (([], ()), fun _ => none)).serve rule.answer start)).2 = a.2) ∧
      (seen r.2).Started j 0 (.sign (filing key')) ∧ (∃ z w, a.1 = some (z, []) ∧ z.word = .octets w ∧ z.mark = some (tB key', two, 19) ∧
        ∃ rest, (seen a.2).events = .step j 0 (.inr (.copy 0 0)) z [] :: .step j 0 (.inl (.sign (filing key'))) {} [] :: rest) ∧ Settled key a.2 := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂, fine, t0, α, α', α0, α0', li, li'⟩ := keyPart formPart
  obtain ⟨U₀, e₁, e₂, b₀, f₀⟩ := batchPart S'.key S'.v α' (by rw [k₂]) li'
  obtain ⟨BW, qW, σ, ph⟩ := phasePart U₀ α' b₀ f₀ (by rw [e₁, k₂]; exact t0) α0' (e₂ ▸ li')
  let U : Sequel := { U₀ with BW := BW, qW := qW, σ := σ }
  have bt : U.Batch := ⟨b₀.home, b₀.plain, b₀.first, b₀.done, b₀.early, b₀.enter, b₀.late, b₀.ready, b₀.echo⟩
  have uk : U.key = { S.key with runNo := 1, committee := 1 } := e₁.trans k₂
  obtain ⟨l₀, l', y', -, pl, h₀⟩ := handedS (P := fun x => Q (x.1, .inr x.2)) ok ok' t₁ t₂ home g₂ T₂ k₂ s₁ s₂ p₀ p₁
  obtain ⟨f, s, tz, tb⟩ := tableNext S.T U.T U.key (t₁ ▸ ok.ok.plain) bt.plain
  have first (m) : Handed' S.key U.key S.v U.v (after (tableWith fineTable f s m) l₀ start) := by
    obtain ⟨a, q, -, st⟩ := tb m
    have := (h₀ _ a (fun c i b x cl g => st c i _ _ cl (.old _ _ g)) fun j => fine ▸ (q j).1).2.2.2.1
    rwa [← e₁, ← e₂] at this
  have firstV (m) : toldV (tableWith fineTable f s m) (l₀.map fun x => (x.1, .inr x.2)) start = after (tableWith fineTable f s m) l₀ start ∧ GatedAt 1 (seen (after (tableWith fineTable f s m) l₀ start)) := by
    obtain ⟨a, q, -, st⟩ := tb m
    have := h₀ _ a (fun c i b x cl g => st c i _ _ cl (.old _ _ g)) fun j => fine ▸ (q j).1
    exact ⟨this.2.1, this.2.2.1⟩
  have all := all_rounds (N := 20) (X := fun n D => ∃ l, (∀ x ∈ l, Q x ∧ joining x.2 = none ∧ ∀ r, x.2 ≠ .inl r) ∧ ∀ m, let c₀ := after (tableWith fineTable f s m) l₀ start; Runs U S.key c₀ n D (told (tableWith fineTable f s m) l c₀))
    (fun n hn D j hD ⟨l, hl, h⟩ => by
      by_cases hj : j ∈ new
      swap
      · exact ⟨l, hl, fun m => (h m).same fun i => by by_cases e : i = j; exacts [by rw [e, lev, lev, if_neg hj, if_neg hj], lev_other e]⟩
      refine ⟨l ++ [(j, moveAt U n j)], fun x m => (List.mem_append.1 m).elim (hl x) fun m => by
        rw [List.mem_singleton.1 m]; refine ⟨p₂ U n j hn, ?_⟩; dsimp only; unfold moveAt; rw [if_neg (show ¬ n = 20 by omega)]; split_ifs <;> exact ⟨rfl, nofun⟩, fun m => ?_⟩
      obtain ⟨a, q, -, st⟩ := tb m
      have h := h m
      dsimp only at h ⊢
      generalize after (tableWith fineTable f s m) l₀ start = c₀ at h ⊢
      rw [told_append, told_cons]
      generalize told (tableWith fineTable f s m) l c₀ = c at h ⊢
      obtain ⟨u, w, e, cl⟩ := st c j _ _ h.clear (h.tells hD hj bt.home)
      have dk := h.desk j hj; rw [lev, if_pos hj, lvl_out hD] at dk
      obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := moves bt ph hj formNext (q j).1 (q j).2 (by omega) dk
      show Runs U S.key c₀ n _ (eval _ (rule.answer (.step j 0 (moveAt U n j)) c)).2
      rw [e]
      exact h.step hD hj cl d₁ d₂ d₃ d₄ d₅)
    (fun n _ ⟨l, hl, h⟩ => ⟨l, hl, fun m => (h m).same fun j => by rw [lev, lev, lvl_next]⟩) ⟨[], nofun, fun m => (first m).runs⟩ 20 le_rfl
  obtain ⟨l, hl, h⟩ := all
  let j₀ : Sit := ⟨0, by decide⟩; let j₁ : Sit := ⟨3, by decide⟩
  let x₁ : Command (types Tri Unit) ⊕ Bid := .inl (.sign (filing U.key))
  let x₂ : Command (types Tri Unit) ⊕ Bid := .inr (.file 2 0 (reported U.key) (encode [List.ofFn two, counted [0], 255 :: zeros 64]))
  have via : ∃ report, (eval (tableWith fineTable f s 0) ((Filed.behind (fun _ => offering report (reported U.key) U.σ (l₀.map (fun x => (x.1, .inr x.2)) ++ l ++ [(j₁, x₁), (j₁, x₂)]))
      (([], ()), fun _ => none)).serve rule.answer start)).2 = told (tableWith fineTable f s 0) (l ++ [(j₁, x₁), (j₁, x₂)]) (after (tableWith fineTable f s 0) l₀ start) := by
    obtain ⟨a, q, mem, st⟩ := tb 0
    obtain ⟨-, -, -, -, -, l₁, l₂, el, n₁, ⟨k₀, n₀⟩, n₂⟩ := h₀ _ a (fun c i b x cl g => st c i _ _ cl (.old _ _ g)) fun j => fine ▸ (q j).1
    let o := tableWith fineTable f s 0; let up (l : List (Sit × Bid)) := l.map fun x => (x.1, (.inr x.2 : Command (types Tri Unit) ⊕ Bid))
    let report := encode [List.ofFn (o (.inr (.inl (hashIn "cohort" [roster 0]))) : Dig), zeros 64, List.ofFn S.key.rho, MoulinMajority.pack [(true, 1536)] (ofQ (nth S.key.t)), text "moulin-m-1", []]
    have short : report.length < 2 ^ 64 := lt_of_le_of_lt (encode_le (n := 4416) (by norm_num) (by
      simp only [List.forall_mem_cons]; exact ⟨List.length_ofFn.trans_le (by norm_num), by simp [zeros], by simp, by rw [MoulinMajority.Byte.pack_length]; decide, by decide, by simp, nofun⟩)) (by simp)
    have short' : (reported U.key).length < 2 ^ 64 := (reported_short U.key).trans (by norm_num)
    have br {y : Bytes} (u : y.length < 2 ^ 64) {ρ} (v : ρ ≤ 1) : Brief [y, roster ρ] := ⟨by simp, List.forall_mem_cons.2 ⟨u, List.forall_mem_singleton.2 ((lists_roster v).2.1.trans_lt (by
      have := card_le_univ (Tri.members ρ); rw [Fintype.card_fin] at this; have e : Tri.n = 6 := rfl; omega))⟩⟩
    have co : cohortIn report = List.ofFn (o (.inr (.inl (hashIn "cohort" [roster 0]))) : Dig) := by
      rw [cohortIn, MoulinMajority.Byte.decode_encode _ (short.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]; rfl
    have co' : cohortIn (reported U.key) = List.ofFn (o (.inr (.inl (hashIn "cohort" [roster 1]))) : Dig) := by
      rw [show o _ = _ from (tz 0).1, cohortIn, reported, MoulinMajority.Byte.decode_encode _ (short'.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]; rfl
    have val (m) : eval o ((onBytes kem Tri).verify ([], ()) (S.key.rho, high S.key.t) m U.σ) := by
      have := eval_mem o ((onBytes kem Tri).verify ([], ()) (S.key.rho, high S.key.t) m U.σ)
      have e : fixed o ((onBytes kem Tri).verify ([], ()) (S.key.rho, high S.key.t) m U.σ) = .pure True := by
        show fixed o (Prog.via _ (Prog.via _ _ : Prog _ _ Prop)) = _
        rw [Common.via_via, fixed_through _ fineTable _ fun _ => rfl]
        have := ph.valid m; rw [uk] at this; exact this
      rw [e] at this
      exact of_eq_true ((PMF.mem_support_pure_iff ..).1 this)
    have off := offered (key' := U.key) o (br short (by omega)) (br short' le_rfl) ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ co co' val
    obtain ⟨s₁, h₁, e₁⟩ := off (up l₂ ++ (l ++ [(j₁, x₁), (j₁, x₂)] ++ [])) (up l₁) {} start ⟨fun _ => ⟨nofun, fun ⟨_, _, _, _, _, u, _⟩ => nomatch u⟩,
      fun ⟨a, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ => (by cases a <;> cases e), fun _ _ u => nomatch u⟩
      fun x m => by
        obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
        exact ⟨fun _ _ _ _ _ _ _ u => (by have := n₁ b mb; rw [Sum.inr.inj u] at this; cases this), nofun⟩
    rw [told_bids] at h₁ e₁
    obtain ⟨s₂, h₂, e₂⟩ := off (l ++ [(j₁, x₁), (j₁, x₂)] ++ []) (up l₂) s₁ _ h₁ fun x m => by
      obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
      refine ⟨fun p task period seed k old new u => ⟨?_, h₁.2.2 _ _ k₀⟩, nofun⟩
      have u := Sum.inr.inj u
      have := (n₂ b mb).2 (_, k) (by rw [u]; rfl)
      rw [n₀ b mb _ _ _ _ _ _ _ u, (Prod.mk.inj this).1, (Prod.mk.inj this).2]
    rw [told_bids, ← after_append, ← el] at h₂ e₂
    obtain ⟨s₃, h₃, e₃⟩ := off [] (l ++ [(j₁, x₁), (j₁, x₂)]) s₂ _ h₂ fun x m => by
      rcases List.mem_append.1 m with m | m
      · exact ⟨fun _ _ _ _ _ _ _ u => (by have := (hl x m).2.1; rw [u] at this; cases this), fun r u => ((hl x m).2.2 _ u).elim⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> refine ⟨nofun, fun r u => ?_⟩ <;> cases u
      obtain ⟨-, -, κ, w⟩ := (first 0).desk j₁ (by decide)
      refine ⟨by rw [show o _ = _ from (tz 0).2 _]; exact congrArg _ (List.ofFn_const ..).symm, h₂.2.2 j₁ _ ?_⟩
      rw [(first 0).clear.kept j₁, keptOf, w]; exact List.mem_map.2 ⟨_, .head _, by rw [show Tri.committee j₁ = 1 by decide]⟩
    let B := offering report (reported U.key) U.σ (up l₁ ++ (up l₂ ++ (l ++ [(j₁, x₁), (j₁, x₂)] ++ [])))
    have e : (eval o ((Filed.behind (fun _ => B) (([], ()), fun _ => none)).serve rule.answer start)).2 = told o (l ++ [(j₁, x₁), (j₁, x₂)]) (after o l₀ start) := by
      rw [Filed.behind, MoulinMajority.Threshold.serve_map' _ Prod.fst, eval_map]
      exact e₁.trans (e₂.trans e₃)
    refine ⟨report, ?_⟩
    rw [show l₀.map (fun x => (x.1, .inr x.2)) ++ l ++ [(j₁, x₁), (j₁, x₂)] = up l₁ ++ (up l₂ ++ (l ++ [(j₁, x₁), (j₁, x₂)] ++ [])) by simp [el, up]]
    exact e
  refine ⟨f, s, l₀.map (fun x => (x.1, .inr x.2)) ++ l, S.key, home, ⟨U.σ, fun m => by have := ph.valid m; rw [uk] at this; exact this⟩, fun x m => (List.mem_append.1 m).elim (fun m => by obtain ⟨y, my, rfl⟩ := List.mem_map.1 m; exact pl y my) fun m => (hl x m).1, ?_⟩
  dsimp only
  rw [← uk, told_append, told_bids]
  refine ⟨let ⟨report, e⟩ := via; ⟨report, U.σ, e.trans (by rw [told_append, told_cons, told_cons]; rfl)⟩, ?_⟩
  clear via
  have h := h 0; have h₀ := first 0; have hr := (firstV 0).2
  obtain ⟨a, q, -, st⟩ := tb 0
  dsimp only at h ⊢
  generalize after (tableWith fineTable f s 0) l₀ start = c₀ at h h₀ hr ⊢
  have sf := told_suffix (tableWith fineTable f s 0) l c₀
  generalize told (tableWith fineTable f s 0) l c₀ = c at h sf ⊢
  have hand : Handover (seen c) S.key 1 one := by
    obtain ⟨b, i, r, x, y, n, b', k, e, v⟩ := (uk ▸ h₀ : Handed' S.key _ S.v U.v c₀).handover home hr
    obtain ⟨z, ez⟩ := sf
    exact ⟨z ++ b, i, r, x, y, n, b', k, by rw [← ez, e, List.append_assoc], v⟩
  have hj : j₁ ∈ new := by decide
  have lv (j) : lev 20 ∅ j ≤ 20 := by rw [lev]; split_ifs; exacts [(lvl_out (notMem_empty j)).le, by omega]
  have quiet {i run} {x : Command (types Tri Unit) ⊕ Order Tri} {y n} (v : (.step i run x y n : Event (layered W)) ∈ (seen c).events) : x = .inr (.copy 0 0) := (h.marks _ _ _ _ _ v).1.elim id fun u => by have := lv i; omega
  have dk := h.desk j₁ hj; rw [lev, if_pos hj, lvl_out (notMem_empty _)] at dk
  obtain ⟨u₁, w₁, e₁', cl₁⟩ := st c j₁ _ _ h.clear (.approve (.sign (filing U.key)) fun t ⟨o, n, m⟩ => by
    cases quiet (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, m, rfl⟩, rfl⟩))
  rw [e₁']
  obtain ⟨u₂, w₂, e₂', cl₂⟩ := st _ j₁ _ _ cl₁ (.file (reported U.key))
  rw [e₂']
  have fs := file_step bt hj (q j₁).1 (q j₁).2 dk
  have ed : (eval (a j₁) ((c.state j₁).1.1.2.step j₁ W (.inl (.sign (filing U.key))))) = ({}, { (c.state j₁).1.1.2 with armed := [filing U.key] }) := by
    show (_, ({ (c.state j₁).1.1.2 with armed := _ :: (c.state j₁).1.1.2.armed } : Desk Tri)) = _
    rw [dk.armed]; rfl
  simp only [ed, update_self] at cl₂ ⊢
  dsimp only at fs
  generalize eval (a j₁) (Desk.step j₁ W _ (Sum.inr (Order.feed 2 _))) = z at fs cl₂ ⊢
  obtain ⟨mk, tr, w, wd⟩ := fs
  let L : Log (layered W) := ((seen c).add (.step j₁ 0 (.inl (.sign (filing U.key))) {} [])).add (.step j₁ 0 (.inr (.copy 0 0)) z.1 [])
  refine ⟨⟨_, _, .head _⟩, ⟨_, w, rfl, wd, mk, _, rfl⟩, ?_⟩
  show Handover L _ _ _ ∧ Budget L ∧ Capped L ∧ _
  have marks {i run} {x : Command (types Tri Unit) ⊕ Order Tri} {y : Said Tri} {n} (v : (.step i run x y n : Event (layered W)) ∈ L.events) :
      (x = .inr (.copy 0 0) ∨ x = .inl (.sign (filing U.key))) ∧ ∀ t ∈ y.mark, t.1 = tK ∧ t.2.1 = 0 ∨ t.1 = tH S.key ∧ t.2.1 = one ∨ t.1 = tB U.key ∧ t.2.1 = two := by
    rcases List.mem_cons.1 v with v | v
    · cases v; exact ⟨.inl rfl, fun t m => by rw [mk] at m; cases m; exact .inr (.inr ⟨rfl, rfl⟩)⟩
    rcases List.mem_cons.1 v with v | v
    · cases v; exact ⟨.inr rfl, nofun⟩
    · exact ⟨.inl (quiet v), (h.marks _ _ _ _ _ v).2⟩
  have ran {t rid} (v : Ran L t rid) :
      t = tK ∧ rid = 0 ∨ t = tH S.key ∧ rid = one ∨ t = tB U.key ∧ rid = two := let ⟨_, _, _, _, _, _, m, e⟩ := v; (marks m).2 _ e
  have good (j : Sit) (n : j ≠ j₁) (r) : ¬ L.Corrupt j ∧
      (ages L j r).Nodup := by
    refine ⟨fun u => ?_, ?_⟩
    · obtain ⟨e, u, w⟩ := List.mem_map.1 (show Event.corrupt j ∈ (seen c).events by simpa [L, Log.Corrupt, Log.add] using u)
      obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
      cases e' with
      | step => cases w
      | corrupt => cases w; exact h.clear.clean _ u'
    · rw [ages_add _ _ _ _ _ _ (k := some 19) mk, ages_add _ _ _ _ _ _ (t := tK) (rid := 0) (k := none) rfl, if_neg fun u => n u.1.symm, if_neg fun u => n u.1.symm]
      exact (h.line j).1 r
  have one' (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  refine ⟨let ⟨b, i, r, x, y, n, b', k, e, v⟩ := hand; ⟨_ :: _ :: b, i, r, x, y, n, b', k, congrArg (fun l => _ :: _ :: l) e, v⟩, fun t rid v => ?_,
    ⟨⟨one' _ 0 fun y ⟨_, v⟩ => (ran v).elim (·.2) (·.elim (nomatch ·.1) (nomatch ·.1)), one' _ one fun y ⟨_, _, _, v⟩ => (ran v).elim (nomatch ·.1) (·.elim (·.2) (nomatch ·.1))⟩,
      fun _ _ _ _ _ _ v => (marks v).1.elim nofun nofun, trusted_add (trusted_add (y := {}) h.trusted _ _ fun _ m => nomatch m) _ _ fun t m => by rw [tr] at m; cases m⟩,
    fun ⟨i, _, x, u, y, v, _, w⟩ => w ((cl₂.made i x u).trans (cl₂.made i y v).symm), fun ⟨i, _, x, u, y, v, q, w⟩ => w ((cl₂.tops i x u).trans (q ▸ (cl₂.tops i y v).symm))⟩
  rcases ran v with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [⟨j₀, mem_union_left _ (show j₀ ∈ Tri.members 0 by decide), good _ (by decide) _⟩, ⟨j₀, mem_union_left _ (show j₀ ∈ Tri.members 0 by decide), good _ (by decide) _⟩,
    ⟨⟨4, by decide⟩, show (⟨4, by decide⟩ : Sit) ∈ new by decide, good _ (by decide) _⟩]
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
