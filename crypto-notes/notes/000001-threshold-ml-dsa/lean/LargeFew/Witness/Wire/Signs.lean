import LargeFew.Witness.Wire.Rounds
import LargeFew.Proof.Wire.Fresh.Pads

/-! # Honest parties sign on messages

A written coordinator runs batches, salts, the hand-off, Take, List, the seeds, Mask, Open, Answer and Respond for a list of one position. It reads messages only. No party
is corrupt. One point shows that all tests can pass together, so the claim carries no rate. -/
noncomputable section
namespace LargeFew.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical LargeFew.Wire LargeFew.Wire.Fresh LargeFew.Wire.Ends LargeFew.Plays
open MoulinTables (Name Item KeyTest Position Plus Admitted committed offset firstRank)
open MoulinTables.Honest (still)
open MoulinCores (Chal signature commitment Valid)
variable {p : Profile} {R : Rings p}

/-- From the messages m of Answer on the view v: the keys ξ, the bodies, the keys σ¹, the responses and their locks. It gives the released value Z. -/
def unlock (v : View p) (m : p.Signer → Message R) (σ : Slot R → Rows R) : Player R (Vec 5 Fq) := do
  let S := v.list.coin.1.signers
  let ξ (i : p.Signer) := rounded (∑ j, (m j).1.2.2.1 i + cut ((terms σ v).2.2.1 i))
  let b ← all S 0 fun j => (·.1) <$> play (.hash (.body v 0 j ([], ξ j)))
  let z ← all S 0 fun j => (·.getD 0) <$> play (.respond j v.list.coin 0)
  let r ← all S 0 fun i => id <$> play (.hash (.lock v 0 i (∑ j, ((m j).1.2.2.2 0 i true - b j i true) + (terms σ v).2.2.2 0 i true)))
  pure (∑ j, (z j - r j) + response σ v 0)
/-- Mask, Open, Answer and Respond on the list l with the seeds e, the pick π and the rest σ. -/
def release (l : Listing p) (e : Seeds p) (π : Pick) (σ : Slot R → Rows R) : Player R (Vec 5 Fq) := do
  let n := l.coin; let next (v : View p) (y : p.Said) (picks : List Pick) : View p := { v with steps := v.steps ++ [⟨numbers R v y, picks, y⟩] }
  let y₁ := R.form.symm 0; let v₁ := next ⟨l, some e, []⟩ y₁ [π]
  let m₁ ← round n y₁ 1
  let y₂ := R.form.symm (∑ j, (m₁ j).1.1 + (terms σ v₁).1, 0); let v₂ := next v₁ y₂ []
  let m₂ ← round n y₂ 0
  let y₃ := R.form.symm (0, ∑ j, (m₂ j).1.2.1 + (terms σ v₂).2.1); let v₃ := next v₂ y₃ []
  unlock v₃ (← round n y₃ 0) σ
/-- The coordinator, for the pair of the group g and the wire o in the slot s. -/
def coordinate (x : p.Req) (ν : Named R) (g o : Fin p.most) (s : Slot R) (msg : Bytes) : Player R (Option Sig) := do
  let k ← prepare ∅ x; let S := x.signers; let a := nameOf x.attempts g s; let κ := nameOf x.kits o s
  k.elim (pure none) fun k => do
    let root ← all S (0 : Digest) fun j => (fun r => (r.map (·.2 ⟨0, g.pos⟩)).getD 0) <$> play (.draw j 1)
    let v ← handing ∅ x ν
    let w := committed 16 k.1.2 0 [∑ h, (v h).terms g s]; let y : Position := ⟨a, w, κ⟩; let l : Listing p := ⟨(x, 0), msg, root, [y]⟩
    let _ ← all S False fun j => play (.take j x (fun _ => w) (∑ h, (v h).macs j))
    let e ← all S (0 : Word) fun j => (·.getD 0) <$> play (.list j (x, 0) msg root [(a, κ)])
    let _ ← all S False fun j => play (.seeds j (x, 0) e)
    let u : Plus ← play (.call (.plus e l 0))
    let h ← (digest call k.pk msg >>= fun mu => each 16 fun t => challengeOf call mu (p.makers.base.candidate k.1.2 w u t) : Common.P _).via hashing
    let t := (firstRank fun t => (h t).2).getD 0
    let Z ← release l e ⟨(h t).1, p.makers.base.chosen k.1.2 w u t, (h t).2⟩ (restFrom ∅ x ν v)
    pure (some (p.makers.base.assemble k y u t (h t).1 (h t).2 0 Z))

variable {H : Bytes → Out} {G : Outer R} {C' : Finset p.Helper} {Q : ℕ} {key : Key} {W : Desk R} {J : Job R} {v : View p}
/-- Pads cancel in the sum of all messages. -/
theorem msgs_sum (v : View p) : ∑ j, (if j ∈ v.list.coin.1.signers then msgOf G v j else 0).1 =
    only v (∑ j ∈ v.list.signers, termOf G ∅ (G (.streams v.list.coin.1)) v j) + ∑ j ∈ v.list.signers, (bd G v j).1 := by
  simp only [apply_ite Prod.fst, Prod.fst_zero, sum_ite_mem, univ_inter, msgOf, Prod.fst_add, sum_add_distrib, only_eq, ← map_sum, sdiff_empty]
  rw [show ∑ j ∈ v.list.coin.1.signers, ∑ l ∈ v.list.signers.erase j, signed j l (G (.pads v) s(j, l)) = 0 from Proof.Pad.sum_signed _ _, add_zero]; rfl
def Told (R : Rings p) (v : View p) : Prop := ∀ t, ∀ y ∈ v.steps[t]?, y.numbers = numbers R (upTo v t) y.said ∧ Formed R (upTo v t) y.said ∧
  (upTo v t).told.length + y.numbers.length = (upTo v t).picks.length
theorem Told.next (h : Told R v) {y} (picks) (f : Formed R v y) (len : v.told.length + (numbers R v y).length = v.picks.length) :
    Told R { v with steps := v.steps ++ [⟨numbers R v y, picks, y⟩] } := fun t z hz => by
  rcases lt_trichotomy t v.steps.length with c | rfl | c
  · rw [show upTo { v with steps := v.steps ++ [_] } t = upTo v t by simp only [upTo, List.take_append_of_le_length c.le]]
    exact h t z (by rwa [Option.mem_def, List.getElem?_append_left c] at hz)
  · rw [show upTo { v with steps := v.steps ++ [_] } v.steps.length = v by simp only [upTo, List.take_left']]
    obtain rfl : _ = z := by simpa using hz
    exact ⟨rfl, f, len⟩
  · rw [Option.mem_def, List.getElem?_eq_none (by simpa using c)] at hz; cases hz
section Sums
variable (ok : Fine R ∅ ∅ C') (s₃ : Sound R v) (fit : Fits v.list.coin.1) (hJ : J.Ok ∅ v.list.coin.1)
include ok s₃ fit hJ
theorem sums_all : ∑ j ∈ v.list.signers, terms (weigh v.list.coin.1 ∅ (G (.streams v.list.coin.1) · j)) v + terms (rest ∅ C' ∅ J v.list.coin.1 (fun κ => G (.guards κ))
    (G (.streams v.list.coin.1))) v = only v (totals J v fun i => G (.guards (v.list.at i).kit)) := by simpa only [sdiff_empty] using (terms_sum ok s₃ fit hJ _ _).1
theorem first_sums : let σ := rest ∅ C' ∅ J v.list.coin.1 (fun κ => G (.guards κ)) (G (.streams v.list.coin.1)); let T := only v (totals J v fun i => G (.guards (v.list.at i).kit))
    (∑ j, (if j ∈ v.list.coin.1.signers then msgOf G v j else 0).1.1 + (terms σ v).1 = T.1) ∧ ∑ j, (if j ∈ v.list.coin.1.signers then msgOf G v j else 0).1.2.1 + (terms σ v).2.1 = T.2.1 := by
  dsimp only
  rw [← sums_all ok s₃ fit hJ, ← Prod.fst_sum, ← Prod.fst_sum (f := fun j => (if j ∈ v.list.coin.1.signers then msgOf G v j else 0).1.2), ← Prod.snd_sum, msgs_sum]
  constructor <;> funext i <;> simp [only, terms, termOf, clip, kv, bd, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] <;> exact fun a b => (a b).elim
theorem unlocked (ans : ∀ i : ℕ, Answers v i ↔ i = 0) (told : let Γ : Guards R := G (.guards (v.list.at (0 : Fin 16)).kit); (said R v).2 0 = (-Γ.1.2.2.1, Γ.2.1 + Γ.2.2.1))
    (hm : home v 0 = v) (hk : W.book.key = some key.pub) (h : ∀ j ∈ v.list.coin.1.signers, (mine W.book j).1.lists v.list.coin = some v) :
    Reach H G ∅ C' ∅ Q key (fun Z _ => Z = modq (∑ t, J.vault.noise v.list.coin.1 (v.list.at 0).attempt t).1 + modq (scale (chal v 0) J.key.2.1))
      (unlock v (fun j => if j ∈ v.list.coin.1.signers then msgOf G v j else 0) (rest ∅ C' ∅ J v.list.coin.1 (fun κ => G (.guards κ)) (G (.streams v.list.coin.1)))) W := by
  set σ := rest ∅ C' ∅ J v.list.coin.1 (fun κ => G (.guards κ)) (G (.streams v.list.coin.1))
  let Γ (i : Fin 16) : Guards R := G (.guards (v.list.at i).kit)
  have m := msgs_sum (G := G) v
  have t := sums_all (G := G) ok s₃ fit hJ
  have xi (i) (hi : i ∈ v.list.coin.1.signers) : rounded (∑ j, (if j ∈ v.list.coin.1.signers then msgOf G v j else 0).1.2.2.1 i + cut ((terms σ v).2.2.1 i)) = G (.xi v i) := by
    have c : i ∈ v.list.signers ∧ ∃ k, Answers v k := ⟨hi, 0, (ans 0).2 rfl⟩
    have a := congrArg (fun u : Msg R => u.2.2.1 i) m
    have b := congrArg (fun u : Parts R R.P => u.2.2.1 i) t
    have k := congrArg (fun u : Parts R R.P => u.2.2.1 i) (sum_kv G (Cs := ∅) v)
    simp only [only, if_pos c, bd, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply, sum_const_zero, add_zero, termOf, clip,
      hon, sdiff_empty, if_pos c.1] at a b k
    rw [(keys_show J Γ).2.1 (fun n c => by rw [show n = 0 from Fin.ext ((ans n).1 c), told])] at b
    rw [a]
    refine cut_returns p R ok.rings _ fit.1.1.le _ _ _ ?_
    rw [sum_add_distrib, add_right_comm]; erw [b, k]; rw [zero_add]
  unfold unlock
  refine reach_bind ((reach_reads _ _ _ _).mono ?_)
  rintro _ _ ⟨rfl, rfl⟩
  refine reach_bind ((reach_respond (v := v) ((ans 0).2 rfl).2 hm hk h).mono ?_)
  rintro _ W₄ ⟨rfl, -⟩
  refine reach_bind ((reach_reads _ _ _ _).mono ?_)
  rintro _ _ ⟨rfl, rfl⟩
  refine reach_pure ?_
  have sigma (i) (hi : i ∈ v.list.coin.1.signers) : ∑ j, ((if j ∈ v.list.coin.1.signers then msgOf G v j else 0).1.2.2.2 0 i true - (if j ∈ v.list.coin.1.signers then
      (G (.hash (.body v 0 j ([], rounded (∑ j', (if j' ∈ v.list.coin.1.signers then msgOf G v j' else 0).1.2.2.1 j + cut ((terms σ v).2.2.1 j)))))).1 else 0) i true) +
      (terms σ v).2.2.2 0 i true = G (.sigma v 0 i true) := by
    have c : Answers v (0 : Fin 16) ∧ i ∈ v.list.signers ∧ (True ∨ p.chain = true) := ⟨(ans 0).2 rfl, hi, .inl trivial⟩
    have a := congrArg (fun u : Msg R => u.2.2.2 0 i true) m
    have b := congrArg (fun u : Parts R R.P => u.2.2.2 0 i true) t
    have k := congrArg (fun u : Parts R R.P => u.2.2.2 0 i true) (sum_kv G (Cs := ∅) v)
    simp only [only, if_pos c, if_pos c.1, bd, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply, add_zero, termOf, clip,
      hon, sdiff_empty, if_pos c.2.1, sum_add_distrib] at a b k
    rw [(keys_show J Γ).2.2 0 true (by rw [told]; rfl)] at b
    rw [sum_sub_distrib, a, sum_congr rfl fun j _ => show (if j ∈ v.list.coin.1.signers then _ else (0 : p.Signer → Bool → R.K)) i true =
      if j ∈ v.list.coin.1.signers then (G (.hash (.body v 0 j (chainOf G v 0 j)))).1 i true else 0 from by split_ifs with q; exacts [by rw [xi j q]; rfl, rfl],
      sum_ite_mem, univ_inter]
    erw [add_sub_cancel_right, add_right_comm, b, k]; exact zero_add _
  have z := (terms_sum ok s₃ fit hJ (fun κ => G (.guards κ)) (G (.streams v.list.coin.1))).2 0 (lt_positions s₃ (.inr (.inr ((ans 0).2 rfl))))
  rw [sdiff_empty] at z
  rw [← z]
  refine congrArg (· + _) ((sum_congr rfl fun j _ => ?_).trans ((sum_ite_mem univ v.list.coin.1.signers _).trans (by rw [univ_inter]; rfl)))
  dsimp only
  split_ifs with q
  · rw [sigma j q]; exact add_sub_cancel_right ..
  · exact sub_self _
end Sums
theorem released (ok : Fine R ∅ ∅ C') {l : Listing p} {e π a w κ} (fit : Fits l.coin.1) (pos : l.positions = [⟨a, w, κ⟩]) (pair : l.coin.1.Pairs a κ) (hJ : J.Ok ∅ l.coin.1)
    (sure : (J.vault.kits κ).coin.2 = 123) (hk : W.book.key = some key.pub) (pk : Gives H key (pick key.pub l e 0) W.vault (some π))
    (h : ∀ j ∈ l.coin.1.signers, (mine W.book j).1.lists l.coin = some ⟨l, some e, []⟩) :
    Reach H G ∅ C' ∅ Q key (fun Z _ => Z = modq (∑ t, J.vault.noise l.coin.1 a t).1 + modq (scale π.chal J.key.2.1))
      (release l e π (rest ∅ C' ∅ J l.coin.1 (fun κ => G (.guards κ)) (G (.streams l.coin.1)))) W := by
  have long : 1 ≤ p.longest := by unfold Profile.longest; split_ifs <;> simp
  have sound (st : List (Step p)) (ne : st ≠ []) (len : (st.flatMap (·.picks)).length ≤ 1) (told) : Sound R ⟨l, some e, st⟩ :=
    ⟨ne, by rw [pos]; exact ⟨len, long⟩, ⟨by simp [Listing.items, pos], by simpa [pos] using pair⟩, told⟩
  set σ := rest ∅ C' ∅ J l.coin.1 (fun κ => G (.guards κ)) (G (.streams l.coin.1))
  let Γ (i : Fin 16) : Guards R := G (.guards (l.at i).kit)
  have first {v : View p} (sd : Sound R v) (c : v.list = l) : (∑ j, (if j ∈ l.coin.1.signers then msgOf G v j else 0).1.1 + (terms σ v).1 = (only v (totals J v Γ)).1) ∧
      ∑ j, (if j ∈ l.coin.1.signers then msgOf G v j else 0).1.2.1 + (terms σ v).2.1 = (only v (totals J v Γ)).2.1 := by subst c; exact first_sums ok sd fit hJ
  unfold release
  dsimp only
  set y₁ := R.form.symm 0 with hy₁
  clear_value y₁
  set v₁ : View p := ⟨l, some e, [] ++ [⟨numbers R ⟨l, some e, []⟩ y₁, [π], y₁⟩]⟩ with hv₁
  have f₁ : Formed R ⟨l, some e, []⟩ y₁ := fun i => by simp [hy₁]
  have n₁ : numbers R ⟨l, some e, []⟩ y₁ = [] := rfl
  refine reach_bind ((reach_round [π] hk rfl rfl f₁ (by simp [n₁, View.told, View.picks, pos]) (pk.bind (f := fun a => pure [] >>= fun b => pure (a :: b)) (gives_pure _)) h).mono ?_)
  rintro _ W₁ ⟨rfl, c₁, h₁⟩
  have t₁ : Told R v₁ := Told.next (v := ⟨l, some e, []⟩) nofun _ f₁ rfl
  have s₁ : Sound R v₁ := sound _ (by simp) (by simp) t₁
  rw [← hv₁, (first s₁ rfl).1]
  set y₂ := R.form.symm ((only v₁ (totals J v₁ Γ)).1, 0) with hy₂
  clear_value y₂
  set v₂ : View p := ⟨l, some e, v₁.steps ++ [⟨numbers R v₁ y₂, [], y₂⟩]⟩ with hv₂
  have f₂ : Formed R v₁ y₂ := fun i => by simp only [hy₂, Equiv.apply_symm_apply, only]; exact ⟨fun c => if_neg c, fun _ => rfl⟩
  have n₂ : numbers R v₁ y₂ = [R.wide.number ((R.form y₂).1 0)] := rfl
  simp only [common, Prod.mk.injEq] at c₁
  refine reach_bind ((reach_round (v := v₁) [] (c₁.1.trans hk) rfl rfl f₂ ⟨rfl, Nat.zero_le _, by rw [show v₁.list = l from rfl, pos]; rfl, .inl one_pos⟩ (gives_pure _) h₁).mono ?_)
  rintro _ W₂ ⟨rfl, c₂, h₂⟩
  have t₂ : Told R v₂ := t₁.next _ f₂ rfl
  have s₂ : Sound R v₂ := sound _ (by simp) (by simp [hv₁]) t₂
  rw [show ∑ j, (if j ∈ l.coin.1.signers then msgOf G _ j else 0).1.2.1 + _ = _ from (first s₂ rfl).2]
  set y₃ := R.form.symm (0, (only v₂ (totals J v₂ Γ)).2.1) with hy₃
  clear_value y₃
  set v₃ : View p := ⟨l, some e, v₂.steps ++ [⟨numbers R v₂ y₃, [], y₃⟩]⟩ with hv₃
  have f₃ : Formed R v₂ y₃ := fun i => by simp only [hy₃, Equiv.apply_symm_apply, only]; exact ⟨fun _ => rfl, fun c => if_neg c⟩
  have p₂ : v₂.picks = [π] := by simp [View.picks, hv₂, hv₁]
  have d₂ : v₂.told.length = 1 := by simp only [View.told, hv₂, List.flatMap_append, List.flatMap_singleton, n₂]; rfl
  have a₂ : v₂.answered = 0 := by simp only [View.answered, hv₂, List.dropLast_concat]; rfl
  have n₃ : numbers R v₂ y₃ = [] := by rw [numbers, p₂, d₂]; rfl
  have e₃ : v₂.told.length + (numbers R v₂ y₃).length = v₂.picks.length := by rw [n₃, p₂, d₂]; rfl
  simp only [common, Prod.mk.injEq] at c₂
  refine reach_bind ((reach_round (v := v₂) [] (c₂.1.trans (c₁.1.trans hk)) rfl rfl f₃ ⟨e₃, Nat.zero_le _, by rw [show v₂.list = l from rfl, pos, p₂]; rfl, .inl (by rw [a₂, p₂]; exact one_pos)⟩
    (gives_pure _) h₂).mono ?_)
  rintro _ W₃ ⟨rfl, c₃, h₃⟩
  have s₃ : Sound R v₃ := sound _ (by simp) (by simp [hv₂, hv₁]) (t₂.next _ f₃ e₃)
  simp only [common, Prod.mk.injEq] at c₃
  have back : before v₃ = v₂ := by rw [before, hv₃]; dsimp only; rw [List.dropLast_concat]
  have ans (i : ℕ) : Answers v₃ i ↔ i = 0 := by
    rw [Answers, back, a₂, answered_eq, back, d₂]; omega
  have op : (only v₂ (totals J v₂ Γ)).2.1 0 = (-(Γ 0).1.2.2.1, (Γ 0).2.1 + (Γ 0).2.2.1) := by
    have m : Masks v₁ (0 : Fin 16) := ⟨le_rfl, one_pos⟩
    have pass : J.Passes v₂ (0 : Fin 16) := by
      have : (v₂.list.at 0).kit = κ := by simp [hv₂, Listing.at, pos]
      simp only [Job.Passes, Fin.val_zero, this, LargeTables.Kit.Passes, sure]; omega
    rw [only]; dsimp only
    rw [if_pos (show Opens v₂ (0 : Fin 16) from ⟨a₂.le, d₂ ▸ one_pos⟩), (keys_show J Γ).1 0 (by
      rw [show said R v₂ = R.form y₂ from rfl, hy₂, Equiv.apply_symm_apply, only]; exact if_pos m), if_pos pass]
  have told : (said R v₃).2 0 = (-(Γ 0).1.2.2.1, (Γ 0).2.1 + (Γ 0).2.2.1) := by rw [show said R v₃ = R.form y₃ from rfl, hy₃, Equiv.apply_symm_apply]; exact op
  have u := fun hm => unlocked (H := H) (Q := Q) (v := v₃) ok s₃ fit hJ ans told hm (c₃.1.trans (c₂.1.trans (c₁.1.trans hk))) h₃
  rw [show (v₃.list.at 0).attempt = a by simp [hv₃, Listing.at, pos], show chal v₃ 0 = π.chal by simp [chal, View.picks, hv₃, hv₂, hv₁]] at u
  refine u ?_
  have len : v₃.steps.length = 3 := by simp [hv₃, hv₂, hv₁]
  have top : upTo v₃ 3 = v₃ := by rw [upTo, ← len, List.take_length]
  have two : upTo v₃ 2 = v₂ := by rw [upTo, hv₃]; dsimp only; rw [List.take_left' (by simp [hv₂, hv₁])]
  rw [home, len, show #{t ∈ range (3 + 1) | (upTo v₃ t).answered ≤ 0} = 3 from ?_, top]
  simp only [range_add_one, range_zero, filter_insert, filter_empty]
  rw [if_neg (by rw [top]; exact ((ans 0).2 rfl).2.not_ge), if_pos (by rw [two, a₂]), if_pos (by simp [upTo, View.answered, hv₃, hv₂, hv₁]), if_pos (by simp [upTo, View.answered])]; rfl
theorem look_fresh {X : Type} {T : X → Option Plus} {x : X} (h : T x = none) (y : Plus) : ∃ T', (y, T') ∈ (MoulinTables.lookUp T x).support ∧ T' x = some y := by
  rw [MoulinTables.lookUp, h]; exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨y, PMF.mem_support_uniformOfFintype _, rfl⟩, update_self ..⟩
variable (H) in
def hashAt (k : PK) (msg : Bytes) (w : High) : Bytes × Chal := (commitment H k msg w, sampleInBall (H (commitment H k msg w)))
theorem fixed_challenges (k : PK) (msg : Bytes) (w : Fin 16 → High) : fixed (V := fun _ => Out) H
    (digest call k msg >>= fun mu => each 16 fun t => challengeOf call mu (w t) : Common.P _) = .pure fun t => hashAt H k msg (w t) := by
  rw [fixed_bind, show fixed (V := fun _ => Out) H (digest call k msg) = .pure _ from rfl, PMF.pure_bind, LowBits.fixed_each]; exact each_pure' _
attribute [local irreducible] firstRank in
theorem gives_first {V : Vault p} {l : Listing p} {e i y t} (hy : V.shifts (e, l, i) = some y)
    (first : (firstRank fun t => (hashAt H key.pub.pk l.msg (p.makers.base.candidate key.pub.1.2 (l.at i).commit y t)).2) = some t) :
    let h := hashAt H key.pub.pk l.msg (p.makers.base.candidate key.pub.1.2 (l.at i).commit y t)
    Gives H key (pick key.pub l e i) V (some ⟨h.1, p.makers.base.chosen key.pub.1.2 (l.at i).commit y t, h.2⟩) := by
  have g : Gives H key (vault (.plus e l i)) V y := by
    rw [Plays.Gives, vault, lawWith_call]; simp only [Plays.beside, Vault.answer, MoulinTables.lookUp, hy, Option.elim_some, map_pure]
  have := g.bind (f := fun u => do
    let mu ← digest hash key.pub.pk l.msg
    let c ← each 16 fun t => challengeOf hash mu (p.makers.base.candidate key.pub.1.2 (l.at i).commit u t)
    pure ((firstRank fun t => (c t).2).map fun t => (⟨(c t).1, p.makers.base.chosen key.pub.1.2 (l.at i).commit u t, (c t).2⟩ : Pick)))
    ((gives_digest _ _).bind ((gives_each fun j => gives_challenge _ _).bind (gives_pure _)))
  dsimp only [hashAt, commitment] at first this ⊢
  rw [first] at this
  exact this
/-- **Honest parties sign on messages.** With Moulin's ranking, a short key that passes its test and a hash whose challenge at w₁ = 0 is admitted, some end of the run gives a
signature that the stock verifier accepts, under all functions for the tables. -/
theorem signsOnMessages (ok : Fine R ∅ ∅ C') (rank : p.rank = Moulin.ranked) {x : p.Req} (fits : Fits x) (cap : #x.allAttempts ≤ Q) (salts : ∀ j ∈ x.signers, x.salt j = 1)
    (ν : Named R) {g o : Fin p.most} {s : Slot R} (pair : (g, o) ∈ x.pairs) (hs : s.val < x.slots) (hk : KeyTest key.2) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4)
    {msg : Bytes} (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) :
    ∃ r ∈ (played H G ∅ C' ∅ Q key (coordinate x ν g o s msg) {}).support, ∃ σ ∈ r.1, Valid H key.pub.pk msg σ := by
  obtain ⟨hg, -⟩ := mem_product.1 (fits.2.2.2 pair)
  have ha := mem_all hg hs; have hκ := mem_kits (mem_product.1 (fits.2.2.2 pair)).2 hs
  have one : 0 < p.T₁ := by have := ok.ok.base.sizes.2.1; exact Nat.lt_of_succ_le ((Nat.succ_le_succ (Nat.zero_le _)).trans this)
  have two : 0 < p.T₂ := by have := ok.ok.base.sizes.2.2; exact Nat.lt_of_succ_le ((Nat.succ_le_succ (Nat.zero_le _)).trans this)
  let N (_ : Name) : Fin p.T₂ → Pair := Pi.single ⟨0, two⟩ (centred (-offset 0), 0)
  have hN (n t) : (p.maker x n t ∈ (∅ : Finset p.Helper) → N n t = 0) ∧ (p.T₁ ≤ t.val → (N n t).1 = 0) :=
    ⟨fun h => (notMem_empty _ h).elim, fun h => by rw [show N n t = 0 from Pi.single_eq_of_ne (by rintro rfl; exact one.not_ge h) _]; rfl⟩
  refine reach_bind (P := fun a _ => ∃ σ ∈ a, Valid H key.pub.pk msg σ) ((prepared fits hk).mono ?_)
  rintro _ W₀ ⟨rfl, ready, shifts, -, -, blank⟩
  refine reach_bind ((reach_draw ⟨0, g.pos⟩ ready.key (fun j _ => congrArg Own.salts (blank j)) rfl).mono ?_)
  rintro _ W₁ ⟨rfl, c₁, h₁⟩
  simp only [common, Prod.mk.injEq] at c₁
  obtain ⟨k₁, -, v₁, b₁, s₁, g₁, m₁, n₁⟩ := c₁
  have ready₁ : Ready ∅ key x W₁ := ⟨k₁.trans ready.key, by simpa only [Book.Matches, b₁] using ready.m₁, by simpa only [Book.Matches, b₁] using ready.m₂, s₁ ▸ ready.full,
    g₁.trans ready.begun, m₁.trans ready.committed, n₁ ▸ ready.named, v₁ ▸ ready.sure⟩
  refine reach_bind ((handed_all ok.ok ok.rings fits cap ν ready₁ N hN).mono ?_)
  rintro _ ⟨_, M₂, _⟩ ⟨rfl, S, D, B, K, M, rfl, rfl, done⟩
  set J := jobOf key ν x N W₁.vault
  have hJ : J.Ok ∅ x := fun n _ t => by simpa only [J, jobOf, update_self] using hN n t
  have total : ∑ t, J.vault.noise x (nameOf x.attempts g s) t = (centred (-offset 0), 0) := by simp only [J, jobOf, update_self, N, sum_pi_single', mem_univ, if_true]
  have Ω : ∑ h, (if h ∈ x.helpers \ ∅ then handOf G ∅ C' ∅ J x h else ⟨0, 0, 0⟩).terms g s = key.1.2.app (-offset 0) := by
    have e := sum_noise hJ ha
    rw [total, Common.image] at e
    dsimp only at e
    rw [modq_centred, show modq (0 : Vec 6 ℤ) = 0 from funext fun _ => by simp [modq], add_zero, show J.key = key from rfl] at e
    rw [← e, ← add_zero (∑ _ ∈ makers _ _ _, _), ← Proof.Pad.sum_signed (makers ∅ x (nameOf x.attempts g s)) (G (.makers x (nameOf x.attempts g s))), ← sum_add_distrib,
      ← univ_inter (makers ..), ← sum_ite_mem, univ_inter]
    refine sum_congr rfl fun h _ => ?_
    by_cases c : h ∈ x.helpers \ ∅
    · simp only [if_pos c, handOf, termsOf, padTerms, hg, hs, and_self, if_true]
    · rw [if_neg c, if_neg fun q => c ?_]; · rfl
      obtain ⟨t, -, rfl⟩ := mem_image.1 (mem_sdiff.1 q).1
      exact mem_sdiff.2 ⟨ok.rings.makers x fits.1 _ t, notMem_empty _⟩
  dsimp only
  rw [Ω]
  set y : Position := ⟨nameOf x.attempts g s, committed 16 key.pub.1.2 0 [key.1.2.app (-offset 0)], nameOf x.kits o s⟩
  obtain ⟨chosen, cand, valid⟩ := point_signs (H := H) p.makers.base rank h1 h2 msg y rfl
  refine reach_bind ((reach_take fits.1 salts _ J ha hκ (by exact ready₁.key) (by exact done) (by exact h₁)).mono ?_)
  rintro _ W₃ ⟨c₃, h₃⟩
  simp only [common, Prod.mk.injEq] at c₃
  set l : Listing p := ⟨(x, 0), msg, fun j => if j ∈ x.signers then G (.hash (.commit j 1 0 (G (.seed j 1 0)))) else 0, [y]⟩
  have pairs : x.Pairs (nameOf x.attempts g s) (nameOf x.kits o s) := ⟨_, pair, s, hs, rfl, rfl⟩
  refine reach_bind ((reach_list (l := l) rfl rfl pairs (c₃.1.trans ready₁.key) h₃).mono ?_)
  rintro e W₄ ⟨he, c₄, h₄⟩
  simp only [common, Prod.mk.injEq] at c₄
  refine reach_bind ((reach_seeds (l := l) rfl salts he rfl (c₄.1.trans (c₃.1.trans ready₁.key)) h₄).mono ?_)
  rintro _ W₅ ⟨c₅, h₅⟩
  simp only [common, Prod.mk.injEq] at c₅
  have k₅ := c₅.1.trans (c₄.1.trans (c₃.1.trans ready₁.key))
  have fresh : W₅.vault.shifts (e, l, 0) = none := by rw [c₅.2.2.1, c₄.2.2.1, c₃.2.2.1]; exact congrFun (v₁ ▸ shifts : W₁.vault.shifts = _) _
  obtain ⟨T, hT, eT⟩ := look_fresh fresh still
  let V : Vault p := { W₅.vault with shifts := T }
  refine reach_bind (reach_play (x := .call (.plus e l 0)) ⟨(still, { W₅ with vault := V }), ?_, ?_⟩)
  · rw [move, if_pos (show Wire.Plain (p := p) (.plus ..) from trivial), fx_booked _ id, step_some k₅]
    refine (PMF.mem_support_map_iff ..).2 ⟨((still, W₅.book), V), mem_lawWith_map.2 ⟨(still, V), ?_, rfl⟩, rfl⟩
    rw [vault, lawWith_call]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, hT, rfl⟩
  have first : (firstRank fun t => (hashAt H key.pub.pk msg (p.makers.base.candidate key.pub.1.2 y.commit still t)).2) = some 0 :=
    MoulinTables.Honest.firstRank_zero (by rw [show p.makers.base.candidate key.pub.1.2 y.commit still 0 = 0 from cand]; simpa only [hashAt] using hc)
  refine reach_bind (reach_hash (fixed_challenges ..) ?_)
  have pk := gives_first (V := V) (l := l) (i := 0) eT first
  rw [first, Option.getD_some]
  erw [restFrom_eq ok.rings fits.1 J]
  refine reach_bind ((released (J := J) (l := l) (W := { W₅ with vault := V }) ok fits rfl pairs hJ (ready₁.sure _ hκ) k₅ pk h₅).mono ?_)
  rintro _ _ rfl
  refine reach_pure ⟨_, rfl, ?_⟩
  erw [total]
  rw [MoulinTables.Profile.assemble, show p.makers.base.candidate key.pub.1.2 y.commit still 0 = 0 from cand, show p.makers.base.chosen key.pub.1.2 y.commit still 0 = 0 from chosen,
    MoulinTables.Honest.still_int, modq_centred, show ∀ u : Vec 5 Fq, -offset 0 + u + 0 + 0 + offset 0 = u from fun u => by abel]
  have c : p.makers.base.candidate key.pub.1.2 (committed 16 key.pub.1.2 0 [key.1.2.app (-offset 0)]) still 0 = 0 := cand
  dsimp only [l, Listing.at, y, J, jobOf, hashAt]
  rw [List.getD_cons_zero, c]; exact valid

end LargeFew.Witness
