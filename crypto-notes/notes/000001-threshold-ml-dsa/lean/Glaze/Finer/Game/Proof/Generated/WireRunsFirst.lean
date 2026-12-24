import Glaze.Finer.Game.Proof.Generated.WireRunsSteps
import Glaze.Finer.Game.Proof.Generated.Runs
-- A copy of `Glaze.Game.Proof.Generated.WireRunsFirst` for cells of 11 bits and more signers.
/-! # Honest key generation on signatures and a KEM: steps 1 to 4 -/
noncomputable section
namespace Glaze.Game.Generated.WireRuns
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical Runs
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {test : Pair → Prop} {K : Keys π} {bad : Party Γ.ρ → Prop} {i l : Party Γ.ρ} {es : Entries Γ.ρ}
  {sigs : Party Γ.ρ → Option π.sig.Sig} {R₀ Qa Qs Qr : ℕ} {z : Outer π test} {r : Said₆ π} {e₁ e₂ e₃ e₄ v : Entries Γ.ρ}
  {sec : Party Γ.ρ → Secrets Γ.ρ} {W W' : Party Γ.ρ → Wire π} {x : PieceSet Γ.ρ → B32} {κ : Party Γ.ρ → Party Γ.ρ → Shared32} {T T' : Whole Γ}
  {k : Secret π} {w : Desk π} {u : Near π} {a : Wire π}

/-! ## The keys of pairs -/
/-- Party `i` holds the keys that it sent and those that were sent to it. Here `κ i l` is the key that `i` sent to `l`. -/
def Linked (κ : Party Γ.ρ → Party Γ.ρ → Shared32) (i : Party Γ.ρ) (a : Wire π) : Prop := a.sent = κ i ∧ ∀ l ≠ i, a.got l = κ l i
theorem Same.linked (s : Same W W') (h : ∀ i, Linked κ i (W i)) (i) : Linked κ i (W' i) := by
  rw [Linked, (s i).1, (s i).2]; exact h i
/-- The table holds the key of the pair. -/
def Paired (κ : Party Γ.ρ → Party Γ.ρ → Shared32) (v : Entries Γ.ρ) (i l : Party Γ.ρ) (y : B32) (T : Whole Γ) : Prop :=
  T (.inr (.link v (min i l) (max i l) (κ (min i l) (max i l)) (κ (max i l) (min i l)))) = some y
theorem Paired.symm {y} (h : Paired κ v i l y T) : Paired κ v l i y T := by rwa [Paired, min_comm, max_comm]
theorem keyOf_eq (ne : l ≠ i) (h : Linked κ i a) :
    keyOf i v l a = ora₆ (.inr (.link v (min i l) (max i l) (κ (min i l) (max i l)) (κ (max i l) (min i l)))) := by
  unfold keyOf; rw [h.1, h.2 l ne]
  split
  · next c => rw [min_eq_left c.le, max_eq_right c.le]
  · next c => rw [min_eq_right (not_lt.1 c), max_eq_left (not_lt.1 c)]
theorem sat_key (ne : l ≠ i) (h : Linked κ i a) : Sat (code bad i k) (keyOf i v l a) w fun y w' => Runs.Keeps w.2 w'.2 ∧ Paired κ v i l y w'.2 := by
  rw [keyOf_eq ne h]; exact (adds_six (n := fun _ => True)).mono fun _ _ c => ⟨c.1.table, c.2⟩
theorem gives_six {y : Ora₆ Γ.ρ} {b} (e : w.2 (.inr y) = some b) : Gives (code bad i k) (ora₆ (.inr y)) w b := sat_hash fun r hr => by
  rw [ro_some (z := .inr y) (T := w.2) (v := b) laws₆ e, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨rfl, rfl⟩
/-- The table holds the pad of the pair for `U`. -/
def Padded (κ : Party Γ.ρ → Party Γ.ρ → Shared32) (v : Entries Γ.ρ) (i l : Party Γ.ρ) (U : PieceSet Γ.ρ) (p : B32) (T : Whole Γ) : Prop :=
  ∃ y, Paired κ v i l y T ∧ T (.inr (.pad y U)) = some p
theorem Padded.mono {U p} (h : Padded κ v i l U p T) (e : Runs.Keeps T T') : Padded κ v i l U p T' :=
  let ⟨y, a, b⟩ := h; ⟨y, e _ _ a, e _ _ b⟩
/-- The seed `s` of `U` went from `i` to `l`. -/
def Sent (κ : Party Γ.ρ → Party Γ.ρ → Shared32) (v : Entries Γ.ρ) (i l : Party Γ.ρ) (U : PieceSet Γ.ρ) (s kept sealed : B32) (T : Whole Γ) : Prop :=
  (l = i → kept = s) ∧ (l ≠ i → ∃ p, Padded κ v i l U p T ∧ sealed = s + p)
theorem Sent.mono {U s b c} (h : Sent κ v i l U s b c T) (e : Runs.Keeps T T') : Sent κ v i l U s b c T' :=
  ⟨h.1, fun n => let ⟨p, a, b⟩ := h.2 n; ⟨p, a.mono e, b⟩⟩
theorem sat_send {U s} (h : Linked κ i u.1) : Sat (low (seat K bad i es sigs)) (ask₅ (.send v U l s)) u fun _ u' => Linked κ i u'.1 ∧
    Sent κ v i l U s (u'.1.kept U) (u'.1.sealed (U, l)) u'.2.2 ∧ Runs.Keeps u.2.2 u'.2.2 ∧
    ∀ U' l', (U', l') ≠ (U, l) → (l' = i → u'.1.kept U' = u.1.kept U') ∧ u'.1.sealed (U', l') = u.1.sealed (U', l') := by
  refine sat_under.2 ?_
  change Sat _ (ite _ _ _) _ _
  split
  · next e =>
    exact sat_pure.2 ⟨h, ⟨fun _ => update_self .., fun n => (n e).elim⟩, fun _ _ => id,
      fun U' l' n => ⟨fun c => update_of_ne (fun d => n (by rw [d, c, e])) .., rfl⟩⟩
  · next e =>
    exact (sat_key e h).bind fun y _ a => (adds_six (n := fun _ => True)).bind fun p _ b => sat_pure.2
      ⟨h, ⟨fun c => (e c).elim, fun _ => ⟨p, ⟨y, b.1.table _ _ a.2, b.2⟩, update_self ..⟩⟩, fun _ _ c => b.1.table _ _ (a.1 _ _ c),
        fun U' l' n => ⟨fun _ => rfl, update_of_ne n ..⟩⟩
theorem gives_read {U s d} (deals : Deals d U) (h : Linked κ i u.1) (sent : Sent κ v d i U s (u.1.kept U) ((es d).tag.2 (U, i)) u.2.2) :
    Gives (low (seat K bad i es sigs)) (ask₅ (.read v U)) u (some s) := by
  refine sat_under.2 ?_
  change Sat _ (Option.elim _ _ _) _ _
  rw [anyOf_eq (P := (Deals · U)) deals fun _ c => deals_unique c deals]
  change Sat _ (ite _ _ _) _ _
  split
  · next e => exact sat_pure.2 ⟨congrArg some (sent.1 e.symm), rfl⟩
  · next e =>
    obtain ⟨p, ⟨y, a, b⟩, c⟩ := sent.2 (Ne.symm e)
    refine sat_bind.2 (Gives.sat (a := y) (show Gives _ (keyOf i v d u.1) _ _ by rw [keyOf_eq e h]; exact gives_six a.symm) (sat_bind.2 ((gives_six b).sat (sat_pure.2 ⟨?_, rfl⟩))))
    exact congrArg some (by rw [c, add_sub_cancel_right])

/-! ## The steps -/
theorem lets_keygen {c a} (pos : 0 < R₀) (empty : z.1.log.events = []) (i) : Lets (model₆ π test R₀ Qa Qs Qr) (.inl (.keygen c a)) i z.1.log :=
  ⟨lt_of_eq_of_lt (by simp [unsigned, empty]) pos, fun _ t ⟨o, n, m⟩ => by simp [empty] at m⟩
theorem still_keygen {c a} (i j w o n) (ne : j ≠ i) (l : Lets (model₆ π test R₀ Qa Qs Qr) (.inl (.keygen c a)) i w) :
    Lets (model₆ π test R₀ Qa Qs Qr) (.inl (.keygen c a)) i (w.add (.step j 0 (.inl (.keygen c a)) o n)) :=
  ⟨lt_of_eq_of_lt (List.countP_cons_of_neg (by simpa using ne)) l.1, fun c t ⟨o, n, m⟩ =>
    (List.mem_cons.1 m).elim (fun m => ne (by injection m with m; exact m.symm)) fun m => l.2 c t ⟨o, n, m⟩⟩
theorem first_step {c a} (sure : K.Sure) (inj : Injective (K.listed · |>.1) ∧ Injective (K.listed · |>.2)) (pos : 0 < R₀) (h : Calm K z)
    (empty : z.1.log.events = []) :
    Sat (net (model₆ π test R₀ Qa Qs Qr)) (everyone₆ (.inl (.keygen c a))) z fun r y => ∃ es sec W, At K [] es sec W r y ∧
      Adds (fun _ => False) z.desk y.desk ∧ ∀ i, five y.2 (.coin i (sec i).coin) = some (es i).digest ∧
        ∀ l ≠ i, π.opens (K.kem l).2 (π.ofBytes ((es i).tag.1 l)) = (W i).sent l := by
  let F (i : Party Γ.ρ) (b : Body Γ.ρ) (s : Secrets Γ.ρ) (u : Near π) : Prop := five u.2.2 (.coin i s.coin) = some b.digest ∧
    ∀ l ≠ i, π.opens (K.kem l).2 (π.ofBytes (b.tag.1 l)) = u.1.sent l
  refine (round (Adds fun _ => False) .refl (fun _ _ _ => .trans) (fun i o s w => o.2 = (s.2.1 0).sig ∧ Posted K i [] (F i) o.1 (s.1.1 0) (s.2.1 0, w))
    h.honest (lets_keygen pos empty) still_keygen
    (fun i _ _ _ _ g ⟨e, b, p⟩ => ⟨e, b, p.1, p.2.1, p.2.2.1, five_keeps g.table _ _ p.2.2.2.1, p.2.2.2.2⟩) fun i bad w _ g => ?_).mono fun r y c => ?_
  · rw [wired_keygen, h.secret]
    refine (sat_describe (n := fun _ => False)).bind ?_
    rintro _ w' ⟨rfl, g'⟩
    rw [g.keys, h.keys, if_pos inj]
    refine (sat_each (· = w') (fun l e _ => l ≠ i → π.opens (K.kem l).2 (π.ofBytes e.1) = e.2) (fun l _ e => ?_) rfl).bind ?_
    · subst e
      split
      · next e => exact sat_pure.2 ⟨rfl, fun n => (n e).elim, fun _ _ _ => id⟩
      · exact sat_map.2 (sat_encaps fun s m => ⟨rfl, fun _ => (congrArg _ (π.back _)).trans (sure.opens l s m), fun _ _ _ => id⟩)
    rintro e _ ⟨rfl, c⟩
    refine sat_map.2 ((sat_inner (n := fun _ => False) (P := fun r w => Posted K i [] (F i) r.1.1.1 (r.1.2.1 0) (r.2, w))
      (only_step (only_bind (only_call trivial) fun _ => only_post ..)) (sat_turn (P := fun y r _ u => Posted K i [] (F i) y r u) ?_)).mono
      fun _ _ p => ⟨g'.trans p.2.1, by simp [out], by simpa [out] using p.1⟩)
    exact does_bind (does_op (sat_bind.2 (sat_sample fun _ => sat_map.2 (sat_holds.mono fun _ _ d => does_post sure fun _ => ⟨d.1, by
      rw [d.2.2]; exact c⟩))))
  · obtain ⟨es, sec, W, a, -, p⟩ := (h.next c.1).at (F := F) (W := fun i => (y.1.state i).2.2.1 0) fun i => ⟨⟨(c.2 i).1, rfl, rfl⟩, (c.2 i).2⟩
    exact ⟨es, sec, W, a, c.1.2.1, p⟩

theorem second_step (sure : K.Sure) (lt : Γ.ρ.T < Γ.ρ.N) (h : At K [] e₁ sec W r z)
    (opens : ∀ i, ∀ l ≠ i, π.opens (K.kem l).2 (π.ofBytes ((e₁ i).tag.1 l)) = (W i).sent l) :
    Sat (net (model₆ π test R₀ Qa Qs Qr)) (next r) z fun r y => ∃ e₂ W' κ, ∃ x : PieceSet Γ.ρ → B32, At K [e₁] e₂ sec W' r y ∧
      Adds (· = 0) z.desk y.desk ∧ (∀ i, Linked κ i (W' i)) ∧ ∀ (U : PieceSet Γ.ρ) d l, Deals d U → l ∉ U.1 →
        Sent κ e₁ d l U (x U) ((W' l).kept U) ((e₂ d).tag.2 (U, l)) y.2 := by
  let κ (i : Party Γ.ρ) := (W i).sent
  let D (i : Party Γ.ρ) (kept : PieceSet Γ.ρ → B32) (sealed : PieceSet Γ.ρ × Party Γ.ρ → B32) (T : Whole Γ) : Prop :=
    ∃ x : PieceSet Γ.ρ → B32, ∀ U l, Deals i U → l ∉ U.1 → Sent κ e₁ i l U (x U) (kept U) (sealed (U, l)) T
  let F (i : Party Γ.ρ) (b : Body Γ.ρ) (s : Secrets Γ.ρ) (u : Near π) : Prop := s = sec i ∧ Linked κ i u.1 ∧ D i u.1.kept b.tag.2 u.2.2
  rw [next, h.bodies]
  refine (round (Adds (· = 0)) .refl (fun _ _ _ => .trans) (fun i o s w => o.2 = (s.2.1 0).sig ∧ Posted K i [e₁] (F i) o.1 (s.1.1 0) (s.2.1 0, w))
    h.honest (fun _ => lets_next) (fun _ _ _ _ _ _ _ => lets_next) (fun i _ _ _ _ g ⟨e, b, p₁, p₂, p₃, p₄, p₅, x, p⟩ =>
      ⟨e, b, p₁, p₂, p₃, p₄, p₅, x, fun U l a b => (p U l a b).mono g.table⟩) fun i bad w _ g => ?_).mono fun r y c => ?_
  · rw [wired_next, h.secret, if_pos (by simp [h.run]), h.wire]
    refine (sat_describe (n := (· = 0))).bind ?_
    rintro _ w' ⟨rfl, g'⟩
    rw [g.keys, h.keys]
    refine sat_bind.2 ((gives_each (v := fun l => if l = i then 0 else κ l i) fun l => ?_).sat ?_)
    · split
      · exact sat_pure.2 ⟨rfl, rfl⟩
      · next n => exact gives_decaps.sat ⟨opens l i (Ne.symm n), rfl⟩
    refine (sat_inner (n := (· = 0)) (P := fun r w => r.1.2.1 0 = (some ⟨[e₁], e₁ i, none, true⟩, sec i) ∧ Linked κ i r.2 ∧ D i r.2.kept r.2.sealed w.2)
      (only_next (r := ⟨[], e₁ i, none, false⟩) (by rw [h.run])) (sat_turn (P := fun _ r _ u => r = (some ⟨[e₁], e₁ i, none, true⟩, sec i) ∧
        Linked κ i u.1 ∧ D i u.1.kept u.1.sealed u.2.2) ?_)).bind fun a w'' ⟨⟨e, link, d⟩, g'', _⟩ => sat_map.2 ?_
    · rw [h.run]
      refine (via_advance (L := .pure ()) h.valid (Sat.via ?_)).sat.mono fun _ _ ⟨_, c⟩ => c
      refine does_bind (does_op (sat_bind.2 (sat_sample fun x => sat_bind.2 ((sat_across (fun u => Linked κ i u.1)
        (fun p _ u => Deals i p.1 → p.2 ∉ p.1.1 → Sent κ e₁ i p.2 p.1 (x p.1) (u.1.kept p.1) (u.1.sealed p) u.2.2) (fun ⟨U, l⟩ u link => ?_)
        ⟨rfl, fun l n => if_neg n⟩).mono fun _ u c => sat_pure.2 (sat_pure.2 ⟨rfl, c.1, x, fun U l => c.2 (U, l)⟩)))))
      dsimp only
      split
      · refine (sat_send link).mono fun _ u' c => ⟨c.1, fun _ _ => c.2.1, fun p ne _ d a b => ?_⟩
        have e := c.2.2.2 p.1 p.2 ne
        exact ⟨fun n => (e.1 n).trans ((d a b).1 n), fun n => e.2 ▸ ((d a b).mono c.2.2.1).2 n⟩
      · next d => exact sat_pure.2 ⟨link, fun a b => (d ⟨a, b⟩).elim, fun _ _ _ => id⟩
    · rw [if_pos (by simp [e])]
      refine (sat_inner (n := (· = 0)) (P := fun r w => Posted K i [e₁] (F i) r.1.1.1 (r.1.2.1 0) (r.2, w))
        (only_step (only_elim only_pure fun _ => only_post ..)) (sat_turn (P := fun y r _ u => Posted K i [e₁] (F i) y r u) ?_)).mono
        fun _ _ p => ⟨g'.trans (g''.trans p.2.1), by simp [out], by simpa [out] using p.1⟩
      rw [e]
      exact does_post sure fun _ => ⟨rfl, link, d⟩
  · obtain ⟨es, sec', W', a, -, p⟩ := (h.toCalm.next c.1).at (F := F) (W := fun i => (y.1.state i).2.2.1 0) fun i => ⟨⟨(c.2 i).1, rfl, rfl⟩, (c.2 i).2⟩
    choose e link x p using p
    obtain rfl : sec' = sec := funext e
    choose d hd using exists_deals lt
    refine ⟨es, W', κ, fun U => x (d U) U, a, c.1.2.1, link, fun U j l m n => ?_⟩
    obtain rfl := deals_unique m (hd U)
    exact ⟨fun e => by rw [e]; exact (p _ U l m n).1 e, (p _ U l m n).2⟩

theorem third_step (sure : K.Sure) (lt : Γ.ρ.T < Γ.ρ.N) (h : At K [e₁] e₂ sec W r z) (link : ∀ i, Linked κ i (W i))
    (sent : ∀ (U : PieceSet Γ.ρ) d l, Deals d U → l ∉ U.1 → Sent κ e₁ d l U (x U) ((W l).kept U) ((e₂ d).tag.2 (U, l)) z.2) :
    Sat (net (model₆ π test R₀ Qa Qs Qr)) (next r) z fun r y => ∃ e₃ W', At K [e₁, e₂] e₃ (fun i => { sec i with seeds := Runs.held x i }) W' r y ∧
      Adds (· = 1) z.desk y.desk ∧ Same W W' ∧ ∀ i U, i ∉ U.1 → five y.2 (.digest e₁ U (x U)) = some ((e₃ i).digests U) := by
  refine (h.next (by simp) (fun i b s T => s = { sec i with seeds := Runs.held x i } ∧ ∀ U, i ∉ U.1 → five T (.digest e₁ U (x U)) = some (b.digests U))
    (fun i b s _ _ k p => ⟨p.1, fun U m => five_keeps k _ _ (p.2 U m)⟩) fun i bad ld w g => ?_).mono fun r y ⟨es, sec', W', a, g, s, p⟩ => ?_
  · refine does_bind (does_op (sat_bind.2 ((gives_across (v := Runs.held x i) fun U => ?_).sat ?_)))
    · unfold Runs.held; split
      · exact sat_pure.2 ⟨rfl, rfl⟩
      · next m => exact let ⟨d, c⟩ := exists_deals lt U; gives_read c (link i) ((sent U d i c m).mono g)
    rw [if_pos fun U m => by simp [Runs.held, m]]
    refine sat_map.2 ((sat_across (fun _ => True) (fun U v u => i ∉ U.1 → five u.2.2 (.digest e₁ U (x U)) = some v) (fun U w _ => ?_) trivial).mono
      fun d w' c => does_post sure fun _ => ⟨rfl, c.2⟩)
    unfold Runs.held; split
    · next m => exact sat_pure.2 ⟨trivial, fun n => (n m).elim, fun _ _ _ => id⟩
    · exact sat_holds.mono fun _ _ c => ⟨trivial, fun _ => c.1, fun _ _ _ a m => five_keeps c.2.1 _ _ (a m)⟩
  · obtain rfl : sec' = _ := funext fun i => (p i).1
    exact ⟨es, W', a, g, s, fun i => (p i).2⟩

theorem fourth_step (sure : K.Sure) (h : At K [e₁, e₂] e₃ sec W r z)
    (same : ∀ i U, i ∉ U.1 → five z.2 (.digest e₁ U (x U)) = some ((e₃ i).digests U)) :
    Sat (net (model₆ π test R₀ Qa Qs Qr)) (next r) z fun r y => ∃ e₄ W', At K [e₁, e₂, e₃] e₄ sec W' r y ∧
      Adds (· = 2) z.desk y.desk ∧ Same W W' ∧ ∀ i, (e₄ i).bytes = (sec i).coin := by
  refine (h.next (by simp) (fun i b s _ => s = sec i ∧ b.bytes = s.coin) (fun _ _ _ _ _ _ => id)
    fun i bad ld w g => ?_).mono fun r y ⟨es, sec', W', a, g, s, p⟩ => ?_
  · change Does test _ (ite _ _ _) _ _ _
    rw [if_pos fun U m l n => Option.some.inj ((same l U n).symm.trans (same i U m))]
    exact does_bind (does_op (sat_pure.2 (does_post sure fun _ => ⟨rfl, rfl⟩)))
  · obtain rfl : sec' = _ := funext fun i => (p i).1
    exact ⟨es, W', a, g, s, fun i => (p i).2⟩

/-- The coins are open, and all parties hold their seeds and the keys of their channels. -/
structure Opened (K : Keys π) (e₁ e₂ e₃ e₄ : Entries Γ.ρ) (sec : Party Γ.ρ → Secrets Γ.ρ) (W : Party Γ.ρ → Wire π)
    (κ : Party Γ.ρ → Party Γ.ρ → Shared32) (x : PieceSet Γ.ρ → B32) (r : Said₆ π) (z : Outer π test) : Prop where
  stage : At K [e₁, e₂, e₃] e₄ sec W r z
  linked : ∀ i, Linked κ i (W i)
  seeds : ∀ i, (sec i).seeds = Runs.held x i
  coins : ∀ i, five z.2 (.coin i (e₄ i).bytes) = some (e₁ i).digest
theorem relayed_three : relayed₆ (π := π) (test := test) 3 = relayed₆ 0 >>= fun r => next r >>= fun r => next r >>= next := by
  simp only [relayed₆, bind_assoc]
theorem four_steps (sure : K.Sure) (inj : Injective (K.listed · |>.1) ∧ Injective (K.listed · |>.2)) (lt : Γ.ρ.T < Γ.ρ.N) (pos : 0 < R₀)
    (h : Calm K z) (empty : z.1.log.events = []) (fresh : Fresh (five z.2)) :
    Sat (net (model₆ π test R₀ Qa Qs Qr)) (relayed₆ 3) z fun r y =>
      ∃ e₁ e₂ e₃ e₄ sec W κ x, Opened K e₁ e₂ e₃ e₄ sec W κ x r y ∧ Fresh (five y.2) := by
  rw [relayed_three]
  refine (first_step sure inj pos h empty).bind fun _ _ ⟨e₁, sec, _, a, g₁, c⟩ => (second_step sure lt a fun i => (c i).2).bind
    fun _ _ ⟨e₂, _, κ, x, a, g₂, link, sent⟩ => (third_step sure lt a link sent).bind fun _ _ ⟨e₃, _, a, g₃, s₃, d⟩ =>
    (fourth_step sure a d).mono fun _ _ ⟨e₄, W, a, g₄, s₄, b⟩ => ⟨e₁, e₂, e₃, e₄, _, W, κ, x, ⟨a, s₄.linked (s₃.linked link), fun _ => rfl, fun i => ?_⟩,
      g₄.fresh (by simp) (g₃.fresh (by simp) (g₂.fresh (by simp) (g₁.fresh (by simp) fresh)))⟩
  rw [b]
  exact five_keeps g₄.table _ _ (five_keeps g₃.table _ _ (five_keeps g₂.table _ _ (c i).1))

end Glaze.Game.Generated.WireRuns
