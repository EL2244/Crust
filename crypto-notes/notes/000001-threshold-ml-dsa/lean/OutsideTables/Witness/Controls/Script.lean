import OutsideTables.Witness.Controls.Switch
import MoulinTables.Witness.Small
import MoulinTables.Proof.Honest.Point

/-! # Scripts against the true vault, for controls

A script is a list of calls that may read the last seeds and the numbers that have shown. It runs under a fixed hash, beside signers with one rule dropped. -/
noncomputable section
namespace OutsideTables.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment)
open MoulinTables (Name Item Position Fp KeyTest statistic index firstRank)
open MoulinTables.Witness (Steady)
variable {p : Profile} {α β : Type}

variable (p) in
/-- What a script keeps: the last seeds, all numbers, the replies to its asks, and whether each Respond was taken. -/
structure Memory where (seeds : Seeds p := 0) (nums : List Fp := []) (outs : List (Option (Vec 5 Fq)) := []) (oks : List Prop := [])
def Memory.note (m : Memory p) : (x : Call p) → x.Reply → Memory p
  | .list .., some (some e) => { m with seeds := e }
  | .mask .., some (some d) => { m with nums := m.nums ++ [d] }
  | .ask .., some z => { m with outs := m.outs ++ [z] }
  | .respond .., a => { m with oks := m.oks ++ [a] }
  | _, _ => m
abbrev Steps (p : Profile) := List (Memory p → Call p)
/-- The adversary that makes these calls in order. It reads no key and calls no hash. -/
def script : Steps p → Memory p → Adversary p (Memory p)
  | [], m => pure m
  | x :: l, m => call (R := Two (fun _ => Out) Call.Reply) (.inr (x m)) >>= fun a => script l (m.note (x m) a)
/-- The ends of a script under a fixed hash, with no corrupt helper. -/
def played (r : Option Rule) (Cs : Finset p.Holder) (Q : ℕ) (H : Bytes → Out) (key : Key) (l : Steps p) : Set ((Memory p × Book p) × Vault p) :=
  (fixed H ((aroundBy r ∅ Cs Q (script l {})).serve (keeper key) {})).support

/-! ## Runs under a fixed hash -/
def beside (H : Bytes → Out) (key : Key) : (x : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => pure (H x, V)
  | .inr x, V => Vault.answer key x V
variable (H : Bytes → Out) (key : Key)
theorem fixed_serve (c : Code p α) (V : Vault p) : fixed H (c.serve (keeper key) V) = lawWith (beside H key) c V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b V)
  | ask x k ih => cases x with
    | inl x => exact (ih (H x) V).trans (PMF.pure_bind (H x, V) fun r => lawWith (beside H key) (k r.1) r.2).symm
    | inr x => exact congrArg (Vault.answer key x V).bind (funext fun r => ih r.1 r.2)
def Ends (P : α → Vault p → Prop) (c : Code p α) (V : Vault p) : Prop := ∀ r ∈ (lawWith (beside H key) c V).support, P r.1 r.2
def Reaches (P : α → Vault p → Prop) (c : Code p α) (V : Vault p) : Prop := ∃ r ∈ (lawWith (beside H key) c V).support, P r.1 r.2
def Gives (c : Code p α) (V : Vault p) (a : α) : Prop := lawWith (beside H key) c V = pure (a, V)
/-- The two vaults differ in the table of shifts alone. -/
def Same (V V' : Vault p) : Prop := V'.items = V.items ∧ V'.noise = V.noise

variable {H key} {P : β → Vault p → Prop} {V : Vault p}
theorem Same.refl (V : Vault p) : Same V V := ⟨rfl, rfl⟩
theorem Same.trans {V V' V'' : Vault p} (h : Same V V') (h' : Same V' V'') : Same V V'' := ⟨h'.1.trans h.1, h'.2.trans h.2⟩
theorem Ends.reaches {c : Code p β} (h : Ends H key P c V) : Reaches H key P c V :=
  let ⟨r, hr⟩ := (lawWith (beside H key) c V).support_nonempty; ⟨r, hr, h r hr⟩
theorem Ends.mono {P' : β → Vault p → Prop} {c : Code p β} (h : Ends H key P c V) (i : ∀ a V', P a V' → P' a V') : Ends H key P' c V :=
  fun r hr => i _ _ (h r hr)
theorem ends_pure {a : β} (h : P a V) : Ends H key P (pure a) V := fun r hr => by rw [mem_lawWith_pure.1 hr]; exact h
theorem ends_bind {c : Code p α} {f : α → Code p β} (h : Ends H key (fun a V' => Ends H key P (f a) V') c V) : Ends H key P (c >>= f) V :=
  fun r hr => let ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr; h y hy r hr
theorem reaches_bind {c : Code p α} {f : α → Code p β} (h : Reaches H key (fun a V' => Reaches H key P (f a) V') c V) :
    Reaches H key P (c >>= f) V := let ⟨y, hy, r, hr, h⟩ := h; ⟨r, mem_lawWith_seq.2 ⟨y, hy, hr⟩, h⟩
theorem ends_map {c : Code p α} {f : α → β} (h : Ends H key (fun a V' => P (f a) V') c V) : Ends H key P (f <$> c) V :=
  fun r hr => by obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact h y hy
theorem reaches_map {c : Code p α} {f : α → β} (h : Reaches H key (fun a V' => P (f a) V') c V) : Reaches H key P (f <$> c) V :=
  let ⟨y, hy, h⟩ := h; ⟨(f y.1, y.2), mem_lawWith_map.2 ⟨y, hy, rfl⟩, h⟩
theorem law_vault (x : Ask p) (V : Vault p) : lawWith (beside H key) (vault x) V = Vault.answer key x V := lawWith_call ..
theorem Gives.ends {c : Code p β} {a : β} (h : Gives H key c V a) (hp : P a V) : Ends H key P c V := fun r hr => by
  rw [h] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hp
theorem Gives.bind {c : Code p α} {f : α → Code p β} {a b} (h : Gives H key c V a) (h' : Gives H key (f a) V b) : Gives H key (c >>= f) V b := by
  rw [Gives, lawWith_seq, h]; exact (PMF.pure_bind _ _).trans h'
theorem gives_pure (a : α) : Gives H key (pure a : Code p α) V a := rfl
theorem gives_hash (x : Bytes) : Gives H key (hash x) V (H x) := lawWith_call ..
theorem gives_digest (pk : PK) (m : Bytes) : Gives H key (digest hash pk m) V (take 64 (H (take 64 (H pk.encode) ++ m))) :=
  (gives_hash _).bind (Gives.bind (f := fun o => pure (take 64 o)) (gives_hash _) (gives_pure _))
theorem gives_challenge (mu : Bytes) (w : High) : Gives H key (challengeOf hash mu w) V
    (take 48 (H (mu ++ w1Encode w)), sampleInBall (H (take 48 (H (mu ++ w1Encode w))))) :=
  (gives_hash _).bind (Gives.bind (f := fun o => pure (take 48 (H (mu ++ w1Encode w)), sampleInBall o)) (gives_hash _) (gives_pure _))
theorem gives_each {n : ℕ} {f : Fin n → Code p α} {a : Fin n → α} (h : ∀ i, Gives H key (f i) V (a i)) : Gives H key (each n f) V a := by
  induction n with
  | zero => rw [each_zero, Subsingleton.elim a Fin.elim0]; exact gives_pure _
  | succ n ih =>
    rw [each_succ]
    exact (h 0).bind ((ih (a := fun i => a i.succ) fun i => h i.succ).bind
      (by rw [show Fin.cons (a 0) (fun i => a i.succ) = a from Fin.cons_self_tail a]; exact gives_pure _))

attribute [local irreducible] firstRank in
/-- Under a steady hash Pick gives the challenge `c`. -/
theorem ends_pick {l : Listing p} {c : Chal} (hc : Steady H key l.msg c) (e : Seeds p) (i : ℕ) :
    Ends H key (fun a V' => (∃ t o, a = some ⟨t, o, c⟩) ∧ Same V V') (pick key.pub l e i) V := by
  simp only [pick]
  refine ends_bind fun r hr => ?_
  have same : Same V r.2 := by
    rw [law_vault] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨rfl, rfl⟩
  have e (w : High) : sampleInBall (H (take 48 (H (take 64 (H (take 64 (H key.pub.pk.encode) ++ l.msg)) ++ w1Encode w)))) = c := hc.2 w
  refine Gives.ends ((gives_digest _ _).bind ((gives_each fun j => gives_challenge _ _).bind (gives_pure _))) ⟨?_, same⟩
  simp only [e]
  rw [MoulinTables.Honest.firstRank_zero (c := fun _ => c) hc.1]
  exact ⟨_, _, rfl⟩
/-- The true number of a position. -/
def number (key : Key) (V : Vault p) (c : Chal) (x : Position) : Fp := statistic key.2 (V.items.nonces x.attempt) c + (V.items.kits x.kit).mask
/-- What a verdict at the number `v` shows. -/
def shown (key : Key) (V : Vault p) (c : Chal) (x : Position) (v : Fp) : Option (Vec 5 Fq) :=
  if (V.items.kits x.kit).Passes .three (index p.seeds v) then some (V.noise x.attempt + modq (scale c key.2.1)) else none
theorem Same.number {V V' : Vault p} (h : Same V V') (c x) : number key V' c x = number key V c x := by simp only [Controls.number, h.1]
theorem Same.shown {V V' : Vault p} (h : Same V V') (c x v) : shown key V' c x v = shown key V c x v := by simp only [Controls.shown, h.1, h.2]
theorem shown_sure {x : Position} (h : (V.items.kits x.kit).coin.2 = 123) (c : Chal) (v : Fp) :
    shown key V c x v = some (V.noise x.attempt + modq (scale c key.2.1)) := if_pos (MoulinTables.Witness.top_passes h _)
/-- Two releases on one attempt show the difference of the shifts. -/
theorem two_shown {c c' : Chal} {x x' : Position} {v v' z z'} (e : x'.attempt = x.attempt) (h : shown key V c x v = some z)
    (h' : shown key V c' x' v' = some z') : z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1) := by
  unfold shown at h h'
  split_ifs at h h'
  rw [← Option.some.inj h, ← Option.some.inj h', e, add_sub_add_left_eq_sub]

/-- One helper, which is honest, and `N` holders of whom `T` sign. -/
abbrev few (N T : ℕ) : Profile where
  M := 1
  h := 0
  N := N
  T := T
  T₁ := 1
  T₂ := 1
  seeds := 0
  most := 4
  wide _ := univ
  narrow _ := univ
  keeper _ _ := 0
  dev := (10 ^ 6, 10 ^ 6)
  rank _ _ j := j.castLE (by norm_num)
theorem few_ok (N T : ℕ) : (few N T).Ok :=
  ⟨MoulinTables.Witness.one_ok, fun _ => Subset.rfl, fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _, fun _ _ => mem_univ _⟩
/-- The one helper holds the whole nonce. -/
def whole (N T : ℕ) : MoulinTables.Split (few N T).helpers := MoulinTables.Witness.points 0
theorem whole_sums (N T a : ℕ) : (whole N T).Sums ∅ a := MoulinTables.Witness.points_sums 0 a

end OutsideTables.Controls
