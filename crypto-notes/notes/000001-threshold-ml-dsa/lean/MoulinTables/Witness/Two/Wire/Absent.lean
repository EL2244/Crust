import MoulinTables.Witness.Two.Wire.Twice
import MoulinTables.Witness.Two.Wire.Run.Keys

/-! # Played with streams that do not read the key `ξ`: an absent party opens an answered attempt again -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness.Controls
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open MoulinTables.Witness (Steady first_const)
open Two.Witness (Same made fresh few few_ok top_coin top_passes)

section
variable {p : Profile} {R : Rings p} {g : (z : Table R) → z.Val} {C C' : Finset p.Party} (σ : Setting R) (o : Values R) (j : p.Party)
theorem no_noise (κ κ' y y' a) : let m := sentAt g C C' ⟨σ, o, κ, y⟩ j (.commit a); let m' := sentAt g C C' ⟨σ, o, κ', y'⟩ j (.commit a)
    m.1.2.2 = m'.1.2.2 ∧ m.2 = m'.2 := ⟨rfl, rfl⟩
theorem no_chal (z : Vec 5 Fq) (c c' : Chal) : response (R := R) ∅ {} {} 0 z c j = response (R := R) ∅ {} {} 0 z c' j := funext fun t => by
  simp [response, Points.fill, scale_zero, show (fun _ : Fin (5 * 256) => (0 : Fq)) = 0 from rfl]
theorem blind_opens (blind : ∀ v i j k, bodyAt g v i j k = bodyAt g v i j (noGate k)) (J : Job R) {v : View p} (rel : Released v (0 : Fin 16)) :
    (sentAt g C C' J j (.step v)).2.1 0 - (bodyAt g v 0 j (0, [])).2 - lockAt g v 0 j (J.setting.bunch C C' v (secretsAt g (.step v)) 0 j true) =
      J.setting.response C' v J.values 0 j := by
  simp only [sentAt, bareAt, streamsAt, streamAt, Prod.snd_add, Prod.fst_add, Pi.add_apply, if_pos rel]
  rw [blind]
  exact (congrArg (· - _) (add_sub_cancel_right _ _)).trans (add_sub_cancel_right _ _)
end

/-- Any two of three holders sign, and no party is corrupt. -/
abbrev trio : Profile := { few 2 with T := 2 }
theorem trio_ok : trio.Ok := let h := few_ok (n := 2) (by norm_num); ⟨by decide, h.sizes, h.panels, h.widths, h.ranks⟩
variable {R : Rings trio} {β : Type} {g : (z : Table R) → z.Val} {H : Bytes → Out} {key : Key} {P : β → Desk R × Vault trio → Prop} {W : Desk R}
  {V : Vault trio} {ε : ℝ} {c c' : Chal} {msg msg' : Bytes}
def present (msg : Bytes) : Listing trio := ⟨{0, 1}, msg, 0, [⟨0, 0, 0⟩]⟩
def absent (msg : Bytes) : Listing trio := ⟨{0, 2}, msg, 1, [⟨0, 0, 0⟩]⟩
def start : Player R Unit := do let _ ← relay' .key; let _ ← relay' (.attempt 0 0)
/-- Parties 0 and 1 answer the attempt, and the coordinator opens it. It gives the accept key of party 2 and the response. -/
def answered (msg : Bytes) (T : Tally R) : Player R (Bunch R × Vec 5 Fq) := do
  let a ← relay' (.list 0 (present msg)); let b ← relay' (.list 1 (present msg))
  let toss := invFun R.enc (coinOf a.2 + coinOf b.2); let v : View trio := ⟨present msg, toss, [1]⟩
  let a ← relay' (.step 0 0 toss 1); let b ← relay' (.step 1 0 toss 1); let T := (T.add 0 a.2).add 1 b.2
  let o ← Tally.opens ∅ { T with gate := fun _ => (T.sum ∅ (.step v) {0, 1}).1 } 0 v
  pure (o.2.1 true 2, o.2.2)
/-- Party 2 alone joins a second list on the attempt. Its point opens under the key `k`, and the part that follows from `z` is taken off. -/
def reopened (msg : Bytes) (k : Bunch R) (z : Vec 5 Fq) : Player R (Vec 5 Fq) := do
  let _ ← relay' (.list 2 (absent msg)); let m := mailOf (← relay' (.step 2 1 0 1)).2; let v : View trio := ⟨absent msg, 0, [1]⟩
  let b : Body R × Vec 5 Fq ← peek (.body v 0 2 (0, [])); let lock : Vec 5 Fq ← peek (.lock v 0 2 k)
  pure (m.2.1 0 - b.2 - lock - response (R := R) ∅ {} {} 0 z 0 2)
def items : Player R Unit := do
  let _ ← relay' (.coin 0); let _ ← relay' (.coin 1)
  let _ ← relay' (.hold 0 (.coin 0)); let _ ← relay' (.hold 1 (.coin 0)); let _ ← relay' (.hold 2 (.coin 1))
  let _ ← relay' (.hold 0 (.attempt 0)); let _ ← relay' (.hold 1 (.attempt 0)); let _ ← relay' (.hold 2 (.attempt 0))
def sends : Player R (Tally R) := do
  let a ← play (.inr (.commit 0 0)); let b ← play (.inr (.commit 1 0)); let d ← play (.inr (.commit 2 0))
  let _ ← relay' (.take 0 0 0); let _ ← relay' (.take 1 0 0); let _ ← relay' (.take 2 0 0)
  pure (((({} : Tally R).add 0 a).add 1 b).add 2 d)
/-- Coins, passes and Commits, and then both lists. -/
def rest (msg msg' : Bytes) : Player R (Vec 5 Fq) := do
  items; let o ← answered msg (← sends); reopened msg' o.1 o.2

theorem on_coin {n f} (h : W.book.key = some key.pub ∧ .coin n ∉ W.book.made)
    (nx : ∀ r V', V'.attempts = V.attempts → Ends 1 g H key P (f r) ({ W with book := made (.coin n) W.book }, V')) :
    Ends 1 g H key P (relay' (.coin n) >>= f) (W, V) := ends_quiet trivial (fun _ _ => rfl) fun y hy => by
  simp only [acts h.1, Book.act, if_neg h.2] at hy
  obtain ⟨r, hr, rfl⟩ := mem_lawWith_map.1 hy
  simp only [vault, lawWith_call, faint, Stays, if_true, Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hr
  obtain ⟨_, -, rfl⟩ := hr
  exact nx _ _ rfl
/-- A pass names zeros. -/
theorem on_zero {j y f} (z : ∀ y, W.at' y = {}) (h : W.book.key = some key.pub ∧ y ∈ W.book.made ∧ W.book.mark j y = none)
    (nx : ∀ r N, (∀ y, (N y).getD {} = {}) → Ends 1 g H key P (f r)
      ({ W with book := W.book.setMarks j (update (W.book.mark j) y (some (fresh y))), named := N }, V)) :
    Ends 1 g H key P (relay' (.hold j y) >>= f) (W, V) := ends_quiet trivial (fun _ _ => rfl) fun r hr => by
  simp only [acts h.1, Book.act, sdiff_empty, mem_univ, true_and, if_pos h.2] at hr
  rw [mem_lawWith_pure.1 hr]
  cases y <;> exact nx _ _ fun k => by have := z k; dsimp only [Desk.at'] at this ⊢; split_ifs; exacts [this, this]
theorem on_sent {j f} (B : Book trio) (h : W.book.key = some key.pub ∧ W.Waits j 0 ∧ 0 ∈ B.committed)
    (e : ∀ s : Split trio, s.Sums ∅ 0 → ∀ y ∈ (lawWith (faint H key) (W.book.act ∅ ∅ 1 key.pub (.commit 0 s)) V).support, y.1.2 = B)
    (hR : R.Ok ε) (nx : ∀ y, Ends 1 g H key P (f (some ⟨.commit 0, sentAt g ∅ ∅ (jobAt key W V [] y) j (.commit 0)⟩))
      ({ W with book := B, committed := insert (j, 0) W.committed }, V)) : Ends 1 g H key P (play (.inr (.commit j 0)) >>= f) (W, V) := ends_seq fun r hr => by
  rw [play, lawWith_call] at hr
  simp only [wire, move, if_pos h.2.1, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  rw [fixed_beside, acts h.1] at hy
  have sums (m : Named R) : (m.split ∅ 0).Sums ∅ 0 := by
    have w {A : Type} [CommRing A] (π : Points trio.Party A) {z : A} (hz : π.Slot z) : ∑ j, π.weight z univ j = 1 := by
      simpa using (Points.Shares.const π z Set.univ 0 1).interpolate (P := univ) (Set.subset_univ _) (by simp)
    exact ⟨fun i => by simp only [Named.split, sdiff_empty, Points.phi, prod_empty, mul_one, ← map_sum, w _ (hR.slots _).2.1, hR.linear.2.1],
      fun i => by simp only [Named.split, sdiff_empty, Points.phi, prod_empty, mul_one, ← map_sum, w _ (hR.slots _).2.2, hR.linear.2.2.2]⟩
  rw [e _ (sums _) y hy, if_pos h.2.2, fixed_bind] at hr
  obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  rw [fixed_bind] at hr
  erw [fixed_send g ∅ ∅ (jobAt key W V [] u) H j (.commit 0)] at hr
  rw [PMF.pure_bind] at hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
  exact nx _
theorem job_eq {B : Book trio} {N M} (hk : B.key = some key.pub) (z : ∀ y, (N y).getD {} = {}) (chals y n) :
    jobAt key (⟨B, N, M⟩ : Desk R) V chals y = { plainJob R key V n chals with coin := 0, noise := fun _ => y } := by
  simp only [jobAt, plainJob, Desk.setting, Desk.at', hk, z]; rfl

theorem on_answered (hR : R.Ok ε) (hc : Steady H key msg c) (hk : W.book.key = some key.pub) (z : ∀ y, W.at' y = {}) {T : Tally R} {B : Book trio}
    (st : Stored g key ∅ ∅ V B T) (ha : 0 ∈ B.committed) (h₀ : Listable W.book 0 (present msg)) (h₁ : Listable W.book 1 (present msg))
    (pass : V.Passes ⟨0, 0, 0⟩ c) : Ends 1 g H key (fun o s => o = (keyOf g ∅ ∅ 0 2 true, (V.attempts 0).mask + scale c (modq key.2.1)) ∧ Same V s.2 ∧
      s.1.named = W.named ∧ s.1.book.key = W.book.key ∧ s.1.book.took = W.book.took ∧ s.1.book.mark 2 = W.book.mark 2) (answered msg T) (W, V) := by
  refine on_list hk h₀ fun _ B₀ a₁ a₂ a₃ a₄ => on_list (a₁.trans hk) (by simpa [Listable, a₂, a₄] using h₁) fun _ B₁ b₁ b₂ b₃ b₄ => ?_
  have k₁ : B₁.key = some key.pub := b₁.trans (a₁.trans hk)
  let U : Tally R := { msg := fun l j => sentAt g ∅ ∅ (plainJob R key V 0 []) j l }
  have toss := sum_list (H := H) (G := 0) (V := V) (key := key) (T := U) (v := { list := present msg }) trio_ok hR Subset.rfl rfl ⟨rfl, fun _ _ => rfl⟩ rfl
  dsimp only
  rw [job_eq (a₁.trans hk) z _ _ 0, job_eq k₁ z _ _ 0, show invFun R.enc (coinOf _ + coinOf _) = V.coins 0 from (congrArg _ (by
    simp [Tally.sum, U, present, coinOf]; rfl)).trans toss]
  refine on_step (l := present msg) hc k₁ (by simp [b₃, a₃, present]) one_pos _ fun B₂ V₂ s₂ c₁ c₂ c₃ c₄ => ?_
  refine on_step (l := present msg) hc (c₁.trans k₁) (by simp [c₃, b₃, present]) one_pos _ fun B₃ V₃ s₃ d₁ d₂ d₃ d₄ => ?_
  let v : View trio := ⟨present msg, V.coins 0, [(present msg).positions.length]⟩
  have ch : chalOf H key 0 v 0 = c := by
    have : chalAt H key (present msg) ⟨0, 0, 0⟩ 0 = fun _ => c := funext fun j => hc.2 _
    simp only [chalOf, pickOf, v, present, List.getElem?_cons_zero, Option.bind_some, Pi.zero_apply] at this ⊢
    rw [this, first_const hc.1]; rfl
  have jb : jobOf R H key 0 V v = plainJob R key V 0 [c] := by simp [jobOf, chalsOf, v, ← ch, present]
  dsimp only
  rw [job_eq (c₁.trans k₁) z _ _ 0, job_eq (d₁.trans (c₁.trans k₁)) z _ _ 0]
  generalize hT : Tally.add (Tally.add T 0 _) 1 _ = T'
  have hd : Heard H g key 0 V ∅ ∅ T' v := ⟨rfl, fun j hj => by
    rw [jb, ← hT, show labelOf v = .step v from if_neg (by simp [v])]
    rcases (by simpa [v, present] using hj : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [Tally.add, update_self, update_of_ne (show (0 : Fin 3) ≠ 1 by decide), v]; rfl
    · simp only [Tally.add, update_self, v, plainJob, values, s₂.1, s₂.2]; rfl⟩
  obtain ⟨keys, k₂, -, op⟩ := law_opens (T := { T' with gate := fun _ => (T'.sum ∅ (.step v) {0, 1}).1 }) trio_ok hR Subset.rfl rfl ⟨hd.size, hd.msg⟩
    (by simp [v]) 1 (B := B) (fun a ha j hj => by rw [← hT]; simpa [Tally.add] using st a ha j hj) (i := 0) (by simp [Released, sent, v, present]) ha (subset_univ _)
    (fun j hj => sum_gate trio_ok hR Subset.rfl rfl hd (by simp [v]) rfl rfl hj) (fun n hn => absurd hn (Nat.not_lt_zero _)) ({ W with book := B₃ }, V₃)
  refine ends_seq fun r hr => ?_
  erw [op] at hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
  have a0 : attemptAt v (0 : Fin 16) = 0 := rfl
  have ch' : chalOf H key 0 v (0 : Fin 16) = c := ch
  simp only [a0, ch', decide_eq_true (show (V.attempts 0).Passes _ from pass)] at k₂ ⊢
  refine ends_pure ⟨Prod.ext (k₂ 2) ?_, s₂.trans s₃, rfl, d₁.trans (c₁.trans (b₁.trans a₁)), d₂.trans (c₂.trans (b₂.trans a₂)), by simp [d₄, c₄, b₄, a₄]⟩
  simp only [k₂, sub_self]
  exact add_eq_left.2 (funext fun i => by simp [decode])
theorem on_reopened (blind : ∀ v i j k, bodyAt g v i j k = bodyAt g v i j (noGate k)) (hc : Steady H key msg' c') (hk : W.book.key = some key.pub)
    (z : ∀ y, W.at' y = {}) (h : Listable W.book 2 (absent msg')) (y : Vec 5 Fq) :
    Ends 1 g H key (fun o _ => ∀ t, o t = form R ∅ 2 t ((V.attempts 0).mask + scale c' (modq key.2.1) - y)) (reopened msg' (keyOf g ∅ ∅ 0 2 true) y) (W, V) := by
  refine on_list hk h fun _ B a₁ a₂ a₃ a₄ => on_step (l := absent msg') hc (a₁.trans hk) (by simp [a₃]) one_pos _ fun B' V' s b₁ _ _ _ => ?_
  refine ends_peek (ends_peek (ends_pure fun t => ?_))
  have rel : Released (⟨absent msg', 0, [(absent msg').positions.length]⟩ : View trio) (0 : Fin 16) := by simp [Released, sent, absent]
  rw [job_eq (b₁.trans (a₁.trans hk)) z _ _ 0]
  exact (congrFun (congrArg₂ (· - ·) (blind_opens 2 blind _ rel) (no_chal 2 y 0 c')) t).trans (response_sub ..)

/-- The coins stand at their parties, and the attempt has the mark `m` at all three. -/
def Held (key : Key) (W : Desk R) (m : Mark) : Prop := W.book.key = some key.pub ∧ (∀ y, W.at' y = {}) ∧ W.book.took = 0 ∧
  W.book.mark 0 (.coin 0) = some .free ∧ W.book.mark 1 (.coin 0) = some .free ∧ W.book.mark 2 (.coin 1) = some .free ∧
  W.book.mark 0 (.attempt 0) = some m ∧ W.book.mark 1 (.attempt 0) = some m ∧ W.book.mark 2 (.attempt 0) = some m
theorem items_end : Ends 1 g H key (fun _ s => s.2.attempts = V.attempts ∧ Held key s.1 .waits ∧ s.1.committed = ∅ ∧ s.1.book.committed = ∅ ∧
    s.1.book.tries = 0 ∧ .attempt 0 ∈ s.1.book.made) items ({ book := made (.attempt 0) { key := some key.pub, keyed := True } }, V) := by
  refine on_coin (by simp [made]) fun _ V₁ e₁ => on_coin (by simp [made]) fun _ V₂ e₂ => on_zero (fun _ => rfl) (by simp [made]) fun _ _ z => ?_
  iterate 5 refine on_zero z (by simp [made, Book.setMarks]) fun _ _ z => ?_
  exact ends_pure ⟨e₂.trans e₁, ⟨rfl, z, rfl, by simp [made, Book.setMarks, fresh]⟩, rfl, rfl, rfl, by simp [made, Book.setMarks]⟩
theorem sends_end (hR : R.Ok ε) (h : Held key W .waits) (h₁ : W.committed = ∅) (h₂ : W.book.committed = ∅) (h₃ : W.book.tries = 0)
    (h₄ : .attempt 0 ∈ W.book.made) : Ends 1 g H key (fun T s => s.2 = V ∧ Held key s.1 .free ∧ Stored g key ∅ ∅ V { committed := {0} } T) sends (W, V) := by
  obtain ⟨k, z, t, m₀, m₁, m₂, n₀, n₁, n₂⟩ := h
  let B : Book trio := { W.book with committed := insert 0 W.book.committed, tries := W.book.tries + 1 }
  have again (s : Split trio) (_ : s.Sums ∅ 0) : ∀ y ∈ (lawWith (faint H key) (B.act ∅ ∅ 1 key.pub (.commit 0 s)) V).support, y.1.2 = B := fun y hy => by
    rw [Book.act, if_neg fun x => x.2.1 (Set.mem_insert ..)] at hy
    rw [mem_lawWith_pure.1 hy]
  refine on_sent B ⟨k, ⟨n₀, by simp [h₁]⟩, Set.mem_insert ..⟩ (fun s hs y hy => by
    rw [Book.act, if_pos ⟨h₄, by simp [h₂], by simp [h₃], hs⟩] at hy
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy; rfl) hR fun y₀ => ?_
  refine on_sent B ⟨k, ⟨n₁, by simp [h₁]⟩, Set.mem_insert ..⟩ again hR fun y₁ => on_sent B ⟨k, ⟨n₂, by simp [h₁]⟩, Set.mem_insert ..⟩ again hR fun y₂ => ?_
  iterate 3 refine on_take (by simp [B, Book.setMarks, k, n₀, n₁, n₂]) fun _ => ?_
  refine ends_pure ⟨rfl, ⟨k, z, by simp [B, Book.setMarks, t], by simp [B, Book.setMarks, m₀, m₁, m₂]⟩, fun a ha j _ => ?_⟩
  obtain rfl : a = 0 := ha
  rw [job_eq k z _ _ 0, job_eq (B := B) k z _ _ 0, job_eq (B := B) k z _ _ 0]
  fin_cases j <;> simp [Tally.add] <;> exact no_noise ..

/-- **Played with streams that do not read `ξ`.** Any two of three holders sign, under true rings and roles, and two messages have the challenges `c` and `c'`. After each
run of `start` whose attempt passes under `c`, each run of `rest` gives the point of party 2 of `c' s₁ - c s₁`, a form that reads each place. Some run of `start` passes. -/
theorem gate_played (hR : R.Ok ε) (blind : ∀ v i j k, bodyAt g v i j k = bodyAt g v i j (noGate k)) (hk : KeyTest key.2) (hc : Steady H key msg c)
    (hc' : Steady H key msg' c') : let run := fixed (oracles H g) (played ∅ ∅ 1 key start)
    trio.Ok ∧ (∀ s ∈ run.support, s.2.2.Passes ⟨0, 0, 0⟩ c → ∀ r ∈ (lawWith (wire H g key ∅ ∅ 1) (rest msg msg') s.2).support,
      ∀ t, r.1 t = form R ∅ 2 t (modq (scale c' key.2.1) - modq (scale c key.2.1))) ∧
    (∀ i : Fin (5 * 256), form R ∅ 2 ⟨i.val / 2, (Nat.div_le_self _ _).trans_lt i.2⟩ (Pi.single i 1) ≠ 0) ∧ ∃ s ∈ run.support, s.2.2.Passes ⟨0, 0, 0⟩ c := by
  intro run
  have law : run = (Vault.answer key (.attempt 0 0) {}).map fun y => ((), { book := made (.attempt 0) { key := some key.pub, keyed := True } }, y.2) := by
    simp only [run, fixed_played, start]
    rw [lawWith_seq, wire_quiet _ _ _ _ _ _ .key _ _ trivial fun _ _ => rfl]
    simp only [Book.step, if_neg id, lawWith_map, vault, lawWith_call, faint, Stays, if_true, Vault.answer, if_pos hk, pure, PMF.pure_map, PMF.pure_bind]
    rw [lawWith_seq, wire_quiet _ _ _ _ _ _ (.attempt 0 0) _ _ trivial fun _ _ => rfl]
    simp only [Desk.note, Book.step, Book.act, Set.mem_empty_iff_false, if_false, lawWith_map, vault, lawWith_call, faint, Stays, if_true, PMF.map_comp,
      PMF.bind_map]
    rfl
  refine ⟨trio_ok, fun s hs pass => ?_, form_single hR (notMem_empty _), ?_⟩
  · rw [law] at hs
    obtain ⟨⟨_, V⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
    show Ends 1 g H key (fun (o : Vec 5 Fq) _ => ∀ t, o t = form R ∅ 2 t (modq (scale c' key.2.1) - modq (scale c key.2.1))) _ _
    refine ends_then items_end fun _ W₁ V₁ ⟨e, h₀, h₁, h₂, h₃, h₄⟩ => ends_then (sends_end hR h₀ h₁ h₂ h₃ h₄) ?_
    rintro T W₂ _ ⟨rfl, ⟨k, z, t, m₀, m₁, m₂, n₀, n₁, n₂⟩, st⟩
    dsimp only at *
    refine ends_then (on_answered hR hc k z st rfl (by simp [Listable, present, t, m₀, n₀]) (by simp [Listable, present, t, m₁, n₁])
      (by simpa only [Vault.Passes, e] using pass)) ?_
    rintro _ W₃ V₃ ⟨rfl, same, a₁, a₂, a₃, a₄⟩
    dsimp only at same a₁ a₂ a₃ a₄
    refine fun r hr u => (on_reopened blind hc' (a₂.trans k) (fun y => by simpa only [Desk.at', a₁] using z y)
      (by simp [Listable, absent, a₃, a₄, t, m₂, n₂]) _ r hr u).trans ?_
    rw [same.1, modq_scale, modq_scale, add_sub_add_left_eq_sub]
  · obtain ⟨y, hy, t, e, h⟩ : ∃ r ∈ (Vault.answer key (.attempt 0 0) ({} : Vault trio)).support, ∃ t, r.2.attempts = update ({} : Vault trio).attempts 0 t ∧
        t.coin.2 = 14 := by
      obtain ⟨E, hE, e⟩ := top_coin
      obtain ⟨x, hx⟩ := Row.two.table.support_nonempty
      simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
      exact ⟨_, ⟨x, hx, 0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, E, hE,
        0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, rfl⟩, _, rfl, e⟩
    rw [law]
    exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩, top_passes (by simp [e, h]) _⟩
/-- The premises of `gate_played` hold with a stock key, and the value under the form is not zero. -/
theorem gate_met : ∃ (R : Rings trio) (g : (z : Table R) → z.Val) (H : Bytes → Out) (key : Key) (m m' : Bytes) (c c' : Chal), R.Ok (MoulinCores.bits 256) ∧
    (∀ v i j k, bodyAt g v i j k = bodyAt g v i j (noGate k)) ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ Steady H key m c ∧ Steady H key m' c' ∧
    modq (scale c key.2.1) - modq (scale c' key.2.1) ≠ 0 := by
  obtain ⟨R, hR, -⟩ := rings_exist trio 8 256 0 (by norm_num) le_rfl (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨H, key, m, m', _, c, a, b, _, _, _, d, e, _, f⟩ := MoulinTables.Witness.steady_met
  let g (z : Table R) : z.Val := (Table.law z).support_nonempty.choose
  exact ⟨R, g, H, key, m, m', c, -c, hR, fun _ _ _ _ => rfl, a, b, d, e, f⟩

end MoulinTables.Two.Wire.Witness.Controls
