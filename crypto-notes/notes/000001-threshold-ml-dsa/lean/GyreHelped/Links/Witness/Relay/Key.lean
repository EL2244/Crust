import GyreHelped.Links.Witness.Relay.Rows
import GyreHelped.Links.Witness.Relay.Links
import GyreHelped.Links.Proof.Follow.FactsShape
/-! # The relay of key generation on real links makes the key

On every table whose pair keys meet, on which batch 1 is not void and no coin that the relay reads falls on a node, all parties link, the
run counts, and each helper and each holder keeps its share of the key of the draw that batch 1 gives in the clear (`key_runs`). -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels Polynomial GyreHelped.Engine
open Finset hiding image
open GyreHelped.Engine.Witness (Desk keyCrew keySeats keyBase keyShare formSpec formsP KeptFor DrawsKey heldP stream_honest)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ} {C : Choice p L κ S} {σ : Fin S} {r : Run p} {rid : Digest}
  {cap : ℕ} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {keys : Party p → κ.EK} {w : Engine.Witness.Own p L}

theorem keyProc_at {s : State p L} {n : ℕ} {x : Proc p L 1} {a} (hx : s.keys[n]? = some x) (ha : x.core.party = a) (hr : x.core.run = r)
    (one : ∀ (m : ℕ) (y : Proc p L 1), s.keys[m]? = some y → y.core.party = a → m = n) : s.keyProc a r = some x := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun y : Proc p L 1 => decide (y.core.party = a ∧ y.core.run = r))).2
    ⟨x, List.mem_of_getElem? hx, by simp [ha, hr]⟩)
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hy)
  have := List.find?_some hy
  simp only [decide_eq_true_eq] at this
  obtain rfl := one m y hm this.1
  rw [State.keyProc, hy, ← hm, hx]
variable (C r) in
/-- A new process of key generation. -/
abbrev fresh (x : Role p) : Proc p L 1 := ⟨.start x r 0 (fun _ => 0, 0), 0, 0, 0, none, none, C.digest (.name r), []⟩

variable (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hS : 0 < S) (hm : C.Meets ⟨0, hS⟩ r) (hM : p.M + p.N ≤ cap) {two : Second p κ} {B₀ : Wires p L κ}
  (h₀ : ∀ a, AtSecond C ⟨0, hS⟩ r (two (party a)) B₀ (party a))
include hm hM h₀ in
/-- The helpers take step 3. -/
theorem helpers_link (hB : B₀.2 = [r]) : let y := exec (step C cap H E sl) (each p.M fun j => third r keys two (.inl j)) (.empty, B₀)
    y.1 = (fun j => some j.val) ∧ y.2.2.2 = [r] ∧ y.2.1 = { (State.empty : State p L) with keys := y.2.1.keys } ∧ y.2.1.keys.length = p.M ∧
      (∀ j : Fin p.M, y.2.1.keys[j.val]? = some (fresh C r (.inl j)) ∧ C.Tied ⟨0, hS⟩ r y.2.2 (.inl j)) ∧
      ∀ x, (∀ j, party x ≠ party (.inl j)) → y.2.2.1 r (party x) = B₀.1 r (party x) := by
  obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := exec_loop (h := step C cap H E sl) (f := fun j => third r keys two (.inl j))
    (fun m u => u.2.2 = [r] ∧ u.1 = { (State.empty : State p L) with keys := u.1.keys } ∧ u.1.keys.length = m ∧
      ∀ x, (∀ j : Fin p.M, j.val < m → party x ≠ party (.inl j)) → u.2.1 r (party x) = B₀.1 r (party x))
    (fun j a u => a = some j.val ∧ u.1.keys[j.val]? = some (fresh C r (.inl j)) ∧ C.Tied ⟨0, hS⟩ r u.2 (.inl j))
    (fun j ⟨s, B, l⟩ ⟨h1, h2, h3, h4⟩ => by
      obtain rfl : l = [r] := h1
      replace h3 : s.keys.length = j.val := h3
      obtain ⟨lk, k, e, t⟩ := third_runs (keys := keys) (H := H) (E := E) (sl := sl) hS hm h₀ (x := .inl j) (s := s) (B := B)
        (h4 _ fun i hi e => by have := party_inl_inj e; omega) (fun _ => rfl) (show _ < cap by omega)
      rw [e]
      refine ⟨⟨rfl, by rw [show s = _ from h2], by simp [h3], fun x hx => (put_other (hx j (by omega))).trans (h4 x fun i hi => hx i (by omega))⟩,
        ⟨by rw [h3], by rw [← h3]; exact List.getElem?_concat_length, lk, k, put_self, t⟩, fun i hi b h =>
          ⟨h.1, (List.getElem?_append_left (by omega)).trans h.2.1, tied_put h.2.2 t⟩⟩) (s := (.empty, B₀)) ⟨hB, rfl, rfl, fun _ _ => rfl⟩
  exact ⟨funext fun j => (a5 j).1, a1, a2, a3, fun j => (a5 j).2, fun x hx => a4 x fun j _ => hx j⟩
include hp hC hm hM h₀ in
/-- The holders of setting B take step 3 and deal their keys. -/
theorem holders_link {s : State p L} {B : Wires p L κ} (h1 : B.2 = [r]) (h2 : s.keys.length = p.M) (h3 : ∀ j, C.Tied ⟨0, hS⟩ r B (.inl j))
    (h4 : ∀ x, (∀ j, party x ≠ party (.inl j)) → B.1 r (party x) = B₀.1 r (party x)) :
    let y := exec (step C cap H E sl) (dealKeys r keys two) (s, B)
    y.2.1 = { s with keys := y.2.1.keys } ∧ (∀ n < p.M, y.2.1.keys[n]? = s.keys[n]?) ∧ (∀ a, C.Tied ⟨0, hS⟩ r y.2.2 a) ∧
      (∀ i, (fun b : Fin p.M => (y.1 i).getD b.val []) = formSpec sl w (C.table ⟨0, hS⟩ r rid) r (.inr i)) ∧
      (∀ n x, p.M ≤ n → y.2.1.keys[n]? = some x → ∃ i, n = p.M + i.val ∧ x.core.party = .inr i) ∧ (p.settingA = false → ∀ i : Fin p.N,
        y.2.1.keys[p.M + i.val]? = some (Proc.read (C.table ⟨0, hS⟩ r rid) (.inr ()) (fresh C r (.inr i)) true)) := by
  by_cases hA : p.settingA = true
  · have e : exec (step C cap H E sl) (dealKeys r keys two) (s, B) = (fun _ => [], s, B) := exec_each fun i => by rw [if_pos hA]; rfl
    rw [e]
    refine ⟨rfl, fun _ _ => rfl, fun a => ?_, fun i => funext fun b => by simp [formSpec, hA],
      fun n x hn hx => by have := (List.getElem?_eq_some_iff.1 hx).1; simp at this; omega, by simp [hA]⟩
    cases a with
    | inl j => exact h3 j
    | inr i =>
      have lt : i.val < p.M := by rw [(hp.2.2.2.2.2.2.2.2.1 hA).1]; exact i.2
      unfold Choice.Tied
      rw [← party_keyDealer, keyDealer, dif_pos ⟨hA, lt⟩]
      exact h3 _
  have ne (i : Fin p.N) (j : Fin p.M) : party (p := p) (.inr i) ≠ party (.inl j) := fun e => by
    have := congrArg role e
    rw [role_party_inl, role_party_inr, keyDealer, dif_neg fun h => hA h.1] at this
    cases this
  obtain ⟨⟨-, a1, a2, a3, a4, a5, -⟩, a6⟩ := exec_loop (h := step C cap H E sl) (f := fun i : Fin p.N => if p.settingA then pure [] else do
      let n ← third r keys two (.inr i)
      Prod.fst <$> play (.step (.inr (n.getD 0)) .deal))
    (fun m u => u.2.2 = [r] ∧ u.1 = { s with keys := u.1.keys } ∧ u.1.keys.length = p.M + m ∧ (∀ n < p.M, u.1.keys[n]? = s.keys[n]?) ∧
      (∀ j, C.Tied ⟨0, hS⟩ r u.2 (.inl j)) ∧ (∀ n x, p.M ≤ n → u.1.keys[n]? = some x → ∃ i, n = p.M + i.val ∧ x.core.party = .inr i) ∧
      ∀ i : Fin p.N, m ≤ i.val → u.2.1 r (party (.inr i)) = B₀.1 r (party (.inr i)))
    (fun i a u => (fun b : Fin p.M => a.getD b.val []) = formSpec sl w (C.table ⟨0, hS⟩ r rid) r (.inr i) ∧ C.Tied ⟨0, hS⟩ r u.2 (.inr i) ∧
      u.1.keys[p.M + i.val]? = some (Proc.read (C.table ⟨0, hS⟩ r rid) (.inr ()) (fresh C r (.inr i)) true))
    (fun i ⟨s₁, B₁, l⟩ ⟨b1, b2, b3, b4, b5, b6, b7⟩ => by
      obtain rfl : l = [r] := b1
      replace b3 : s₁.keys.length = p.M + i.val := b3
      obtain ⟨lk, k, e, t⟩ := third_runs (keys := keys) (H := H) (E := E) (sl := sl) hS hm h₀ (x := .inr i) (s := s₁) (B := B₁)
        (b7 i le_rfl) (fun h => (hA h).elim) (show _ < cap by omega)
      have sd : Seated C ⟨0, hS⟩ r rid (.inr ()) (B₁.put r (party (.inr i)) (.linked lk k), [r]) (fresh C r (.inr i)) :=
        ⟨hm, rfl, ⟨lk, k, put_self, t⟩, .inl ⟨rfl, rfl⟩⟩
      let y := Proc.read (C.table ⟨0, hS⟩ r rid) (.inr ()) (fresh C r (.inr i)) true
      have e' : exec (step C cap H E sl) (Prod.fst <$> play (.step (.inr s₁.keys.length) .deal))
          ({ s₁ with keys := s₁.keys ++ [fresh C r (.inr i)] }, B₁.put r (party (.inr i)) (.linked lk k), [r]) =
          ((List.finRange p.M).map (formsSent sl y.table y.core), { s₁ with keys := s₁.keys ++ [y] }, B₁.put r (party (.inr i)) (.linked lk k), [r]) := by
        rw [exec_map, run_play]
        simp only [step, answerWith, procStep, List.getElem?_concat_length, show (Engine.Proc.start (κ := 1) (.inr i) r 0 (fun _ => 0, 0)).party = .inr i from rfl]
        erw [if_pos ⟨rfl, rfl⟩, exec_bind, sd.prepare, exec_bind, run_signal]
        simp only [exec_pure, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
        rfl
      rw [if_neg hA, exec_bind, e]
      erw [e']
      have old (n : ℕ) (hn : n < p.M + i.val) : (s₁.keys ++ [y])[n]? = s₁.keys[n]? := List.getElem?_append_left (by omega)
      refine ⟨⟨rfl, by rw [show s₁ = _ from b2], by simp [b3]; omega, fun n hn => (old n (by omega)).trans (b4 n hn),
        fun j => tied_put (b5 j) t, fun n x hn hx => ?_, fun j hj => (put_other fun q => ?_).trans (b7 j (by omega))⟩,
        ⟨funext fun b => ?_, ⟨lk, k, put_self, t⟩, by rw [← b3]; exact List.getElem?_concat_length⟩,
        fun j hj b h => ⟨h.1, tied_put h.2.1 t, (old _ (by omega)).trans h.2.2⟩⟩
      · by_cases q : n < p.M + i.val
        · exact b6 n x hn ((old n q).symm.trans hx)
        · have := (List.getElem?_eq_some_iff.1 hx).1
          obtain rfl : n = s₁.keys.length := by simp at this; omega
          obtain rfl : y = x := by simpa using hx
          exact ⟨i, b3, rfl⟩
      · have := party_inr_inj q; omega
      · rw [Key.getD_map_finRange, formsSent_tie sl (read_true ⟨by simp [Engine.Proc.start], by simp [Engine.Proc.start]⟩ true) (good hC _)
          (.inr (by simpa using hA)) (by simp [Proc.read]) (fun _ h => by cases h; rfl) (fun _ h => by cases h), formSpec,
          if_neg fun h => hA h.1, show w.tab _ (.inr i) = _ from if_neg (good hC _)]
        simp only [formsSent, stream_honest hC, Engine.Witness.Own.mix, good hC, or_self, if_false]
        rfl) (s := (s, B)) ⟨h1, rfl, h2, fun _ _ => rfl, h3, fun n x hn hx => by
          have : n < s.keys.length := (List.getElem?_eq_some_iff.1 hx).1; omega, fun i _ => h4 _ (ne i)⟩
  exact ⟨a1, a3, fun a => a.rec a4 fun i => (a6 i).2.1, fun i => (a6 i).1, a5, fun _ i => (a6 i).2.2⟩
/-- The key of the ideal game's run along the same stages. -/
theorem ideal_key (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hP : p.M ≤ p.procs) {ω : Table p L} {O : Engine.Witness.Fix p L} {hold c o D}
    (T : Trace (keySeats E sl r Fin.val hold) w ω O (fun j => Key.Held.map (evalAt (helperPt j))) c Desk.empty o D)
    (pass : ∀ j, ((keyCrew r Fin.val hold).proc w D j).keyAt E sl ω D.V = .pass (o.map (evalAt (helperPt j)))) : ∃ I : Engine.State p L,
      (∀ j, I.keyProc (.inl j) r = some ((keyCrew r Fin.val hold).proc w D j)) ∧ keyOf E ω I r = ((o.rho, E o.rho), o.t) := by
  obtain ⟨_, s₀, ⟨-, a⟩, l₀⟩ := (Engine.Witness.must_each (O := O) (H := fun _ => 0) (E := E) (sl := sl) (ω := ω)
    (f := fun j => Engine.Witness.move (.keygen (.inl j) r)) (fun m s => s.keys.length = m ∧ ∀ x ∈ s.keys, ∃ j : Fin p.M, j.val < m ∧ x.party = .inl j)
    (fun j _ s => s.keys[j.val]? = some (keyBase r j)) (fun i s ⟨a1, a2⟩ => Engine.Witness.keygen_must (a := .inl i) (good hC _) (fun _ => rfl)
      (fun x hx e => by obtain ⟨j, h1, h2⟩ := a2 x hx; cases h2.symm.trans e; omega) (by omega)
      ⟨⟨by simp [a1], fun x hx => (List.mem_append.1 hx).elim (fun h => (a2 x h).imp fun j h => ⟨by omega, h.2⟩)
        fun h => ⟨i, by omega, by rw [List.mem_singleton.1 h]; rfl⟩⟩, by rw [← a1]; exact List.getElem?_concat_length,
        fun j hj _ h => (List.getElem?_append_left (by omega)).trans h⟩) (s := .empty) ⟨rfl, by simp [Engine.State.empty]⟩).later.some
  obtain ⟨_, I, b, l₁⟩ := (T.ideal (H := fun _ => 0) (Engine.Witness.keySteps r (fun _ _ _ _ => Fin.ext) hold) hp (Key.Held.map fun _ => ())
    fun j _ => a j).later.some
  have hB := (Engine.reaches p L sl _ E ω hp).2 I (l₀.trans l₁)
  have e (j) : I.keyProc (.inl j) r = some ((keyCrew r Fin.val hold).proc w D j) := (hB.keys _ _ (b j (by simp [hC.1]))).2.1
  let j : Fin p.M := ⟨0, by have := hp.1.2.2.1; omega⟩
  exact ⟨I, e, (OneKey.helperKey_eq_keyOf hp hB (j := j) (by
    rw [helperKey, e]; exact Engine.Witness.firstPass_of_pass rfl (pass j))).symm⟩

variable (C σ r rid E sl) in
/-- All parties are linked, the run counts, and each helper and holder keeps its points of the key `o` under the name `kid`. -/
structure Keyed (kid : Digest) (o : Key.Held Fq[X] p.N L.ℓ sl.d) (f : Fq → Layer.KeyShare L p.N) (u : Both p L κ) : Prop where
  tied : ∀ a, C.Tied σ r u.2 a
  rest : u.1 = { (State.empty : State p L) with keys := u.1.keys, born := [r], accepted := u.1.accepted }
  helper : ∀ j, u.1.helperKey E sl j r = some (kid, o.map (evalAt (helperPt j)))
  holder : ∀ i, u.1.holderKey E sl i r = some (kid, f (helperPt i), o.rho, o.t)
  own : ∀ i, ((u.1.keyProc (keyDealer i) r).map (·.key)).getD 0 = (C.table σ r rid).key r i
  key : u.1.keyOf E r = ((o.rho, E o.rho), o.t)

include hm in
/-- The holders of setting B store. -/
theorem holders_store (hA : p.settingA = false) {s : State p L} {B : Wires p L κ} (ht : ∀ i, C.Tied ⟨0, hS⟩ r B (.inr i)) (ha : s.accepted = [])
    (hk : ∀ i, ∃ x, s.keyProc (.inr i) r = some x ∧ x.core.dealNamed ≠ []) {kid pk} {last : Fin p.M → Sent p}
    (hl : ∀ a i, (last a).2 (.inr i) = C.mac ⟨0, hS⟩ r (.inl a) (.inr i) (.toHolder r kid pk ((last a).1.headD []) ((last a).1.getD (i.val + 1) []))) :
    ∃ y acc, Runs C B cap H E sl (each p.N fun i => if p.settingA then pure false else play (.receive i r kid pk (fun a => (last a).1.headD [])
      (fun a => (last a).1.getD (i.val + 1) []) fun a => (last a).2 (.inr i))) s y { s with accepted := acc } ∧
      ∀ i, acc.find? (fun y => y.1 = i ∧ y.2.1 = r) = some (i, r, kid, keyShare sl (Deal.holderShare (fun a c => ((last a).1.headD []).getD c 0)
        fun a => Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) (fun _ => (C.table ⟨0, hS⟩ r rid).streams r (.inr ()) 0 (.inl a) (.inr i)) i
          ((last a).1.getD (i.val + 1) [])), pk) := by
  obtain ⟨⟨a1, a2, -⟩, a3⟩ := exec_loop (h := step C cap H E sl) (f := fun i => if p.settingA then pure false else
      play (.receive i r kid pk (fun a => (last a).1.headD []) (fun a => (last a).1.getD (i.val + 1) []) fun a => (last a).2 (.inr i)))
    (fun m u => u.2 = B ∧ u.1 = { s with accepted := u.1.accepted } ∧ ∀ y ∈ u.1.accepted, y.1.val < m)
    (fun i _ u => u.1.accepted.find? (fun y => y.1 = i ∧ y.2.1 = r) = some (i, r, kid, keyShare sl (Deal.holderShare
      (fun a c => ((last a).1.headD []).getD c 0) fun a => Deal.maskTaken (Deal.maskSeeds p.N p.T a.val)
        (fun _ => (C.table ⟨0, hS⟩ r rid).streams r (.inr ()) 0 (.inl a) (.inr i)) i ((last a).1.getD (i.val + 1) [])), pk))
    (fun i ⟨s₁, B₁⟩ ⟨b1, b2, b3⟩ => by
      obtain rfl : B₁ = B := b1
      have hn : s₁.accepted.find? (fun y => y.1 = i ∧ y.2.1 = r) = none :=
        List.find?_eq_none.2 fun y hy => by have := b3 y hy; simp; intro e; omega
      obtain ⟨x, hx, hd⟩ := hk i
      have hx' : s₁.keyProc (.inr i) r = some x := by rw [show s₁ = _ from b2]; exact hx
      rw [if_neg (by simp [hA]), run_play]
      simp only [step, answerWith]
      rw [if_pos ⟨hA, by rw [hx']; simpa using hd, by rw [hn]; rfl⟩, exec_bind, run_tested hm (ht i) fun a _ => hl a i, if_pos trivial, exec_bind,
        read_streams (rid := rid) hm (ht i) (.inl ⟨rfl, rfl⟩)]
      refine ⟨⟨rfl, by rw [show s₁ = _ from b2]; rfl, fun y hy => ?_⟩, ?_, fun j _ _ h => by
        erw [List.find?_append, show s₁.accepted.find? _ = _ from h]; rfl⟩
      · rcases List.mem_append.1 hy with h | h
        · have := b3 y h; omega
        · rw [List.mem_singleton.1 h]; exact Nat.lt_succ_self _
      · erw [List.find?_append, hn]
        simp [streamsOf]
        rfl) (s := (s, B)) ⟨rfl, rfl, by simp [ha]⟩
  exact ⟨_, _, Prod.ext rfl (Prod.ext a2 a1), a3⟩

include hp hC hm hM in
attribute [local irreducible] Engine.Witness.keySkeleton drive in
/-- **The relay of key generation makes the key.** -/
theorem key_runs (hP : p.M ≤ p.procs) (hd : sl.d ≤ 32) {k : Gyre.Circuit.KeyDraw}
    (hk : DrawsKey (w.lanes (C.table ⟨0, hS⟩ r rid) 1 r (.inr ()) 1) k)
    (hN : Never C cap H E sl onNode (relayKey E sl r keys) (.empty, .start)) :
    ∃ kid o f u, exec (step C cap H E sl) (relayKey E sl r keys) (.empty, .start) = ((kid, o.rho, o.t), u) ∧
      KeptFor sl E p.h k (w.key (C.table ⟨0, hS⟩ r rid) r) (formsP sl w (C.table ⟨0, hS⟩ r rid) r) o ∧ Parts.Low (p.T - 1) f ∧
      f 0 = (modq k.key.1, fun i => Layer.sigma L (E k.2.2) k.key (w.key (C.table ⟨0, hS⟩ r rid) r i)) ∧ Keyed C ⟨0, hS⟩ r rid E sl kid o f u := by
  set ω := C.table ⟨0, hS⟩ r rid
  have tab (j : Fin p.M) : w.tab ω (.inl j) = ω := Engine.Witness.Own.tab_honest (by simp [hC.1])
  unfold relayKey at hN ⊢
  obtain ⟨a1, a2, a3⟩ := link_up (C := C) (r := r) (cap := cap) (H := H) (E := E) (sl := sl) (keys := keys) hp hC hS
  replace hN := hN.split.2
  rw [exec_bind]
  generalize exec (step C cap H E sl) (linkUp₂ r keys) _ = y at a1 a2 a3 hN ⊢
  obtain ⟨two, _, B₀⟩ := y
  obtain rfl : _ = State.empty := a1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := helpers_link (keys := keys) (H := H) (E := E) (sl := sl) hS hm hM a3 a2
  replace hN := hN.split.2
  rw [exec_bind]
  generalize exec (step C cap H E sl) (each p.M fun j => third r keys two (.inl j)) _ = y at b1 b2 b3 b4 b5 b6 hN ⊢
  obtain ⟨_, s₁, B₁⟩ := y
  obtain rfl : _ = fun j : Fin p.M => some j.val := b1
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := holders_link (keys := keys) (H := H) (E := E) (sl := sl) (w := w) (rid := rid) hp hC hS hm hM a3 b2 b4
    (fun j => (b5 j).2) b6
  replace hN := hN.split.2
  rw [exec_bind]
  generalize exec (step C cap H E sl) (dealKeys r keys two) _ = y at c1 c2 c3 c4 c5 c6 hN ⊢
  obtain ⟨hold, s₂, B⟩ := y
  let X := keyRow C ⟨0, hS⟩ r rid B cap H E sl w Fin.val fun i b => (hold i).getD b.val []
  have hX : X.Ok := keyRow_ok hp hC hm (fun _ => c3 _) Fin.val_injective _
  obtain ⟨c, o, D, hc, ho, T⟩ := key_trace (E := E) hp hd (fix_off C r rid) hk Fin.val c4
  obtain ⟨R, kid', s₃, d, ⟨⟨e₃, born⟩, keep⟩, sy, pass⟩ := hX.follows (R := .start (C.digest (.name r))) (kid := none) (s := s₂)
    (Key.Held.map fun _ => ()) (fun _ _ _ => rfl) T ⟨⟨rfl, le_rfl, rfl⟩, rfl, rfl, fun j => ⟨_, (c2 _ j.2).trans (b5 j).1,
      ⟨⟨[], [], rfl, rfl, rfl⟩, by simp [Engine.Proc.start], by simp [Engine.Proc.start]⟩, rfl, rfl, rfl, fun _ h => (h rfl).elim⟩,
      by simp [Desk.empty], by simp [Desk.empty]⟩ (hc ▸ hN.split.2.split.1)
  rw [hc] at d
  have pass' (j) : ((keyCrew r Fin.val fun i b => (hold i).getD b.val []).proc w D j).keyAt E sl ω D.V = .pass (o.map (evalAt (helperPt j))) := by
    rw [← tab j]; exact pass j
  have j₀ : Fin p.M := ⟨0, by have := hp.1.2.2.1; omega⟩
  obtain ⟨hb, hl⟩ := sy.last _ (Engine.Witness.echo_of_pass rfl (pass' j₀)).1
  have hW (j) := (Engine.Witness.echo_of_pass rfl (pass' j)).2
  obtain rfl := (hl j₀).2.2 _ (by rw [← tab j₀] at hW; exact hW j₀) _ rfl
  rw [← hb] at sy
  choose x hx like using sy.procs
  have one (a : Role p) (n : ℕ) (ha : ∀ j, a = .inl j → n = j.val) (ha' : ∀ i, a = .inr i → n = p.M + i.val) (m : ℕ) (y : Proc p L 1) (hy : s₃.keys[m]? = some y)
      (e : y.core.party = a) : m = n := by
    by_cases q : m < p.M
    · cases (hx ⟨m, q⟩).symm.trans hy
      exact (ha _ (e.symm.trans (like ⟨m, q⟩).core.1)).symm
    · obtain ⟨i, rfl, e'⟩ := c5 m y (by omega) ((keep m fun j e => q (e ▸ j.2)).symm.trans hy)
      exact (ha' i (e.symm.trans e')).symm
  have kp (j) : s₃.keyProc (.inl j) r = some (x j) :=
    keyProc_at (hx j) (like j).core.1 (like j).core.2.1 (one _ _ (fun _ e => by cases e; rfl) (by simp))
  have kh (hA : p.settingA = false) (i : Fin p.N) : s₃.keyProc (.inr i) r = some (Proc.read ω (.inr ()) (fresh C r (.inr i)) true) :=
    keyProc_at ((keep _ fun j e => by have := j.2; have : j.val = _ := e; omega).trans (c6 hA i)) rfl rfl (one _ _ (by simp) fun _ e => by cases e; rfl)
  have ne (j) : (x j).core.dealNamed ≠ [] := List.length_pos_iff.1 (by
    have := (last_counts (.inr (pass' j))).1; have := (like j).core.2.2.2.2; have := sy.tidy.1; have := sy.tidy.2.1; omega)
  have helper (j) : s₃.helperKey E sl j r = some (C.digest (.kid r R.before (o.rho, o.t)), o.map (evalAt (helperPt j))) := by
    have : firstPass ((x j).keyAt E sl) (x j).core.view = some (o.map (evalAt (helperPt j))) := by
      rw [← Engine.Witness.firstPass_of_pass rfl (pass' j), (like j).core.2.2.1]
      refine findSome_congr fun W hW => ?_
      rw [(key_like hp hC (like j) sy.tidy ((List.mem_inits _ _).1 hW)).1]
    simp only [State.helperKey, kp, Option.bind_some, this, (like j).kid]; rfl
  have key : s₃.keyOf E r = ((o.rho, E o.rho), o.t) := by
    obtain ⟨I, i1, i2⟩ := ideal_key hp hC hP T pass'
    have e (j : Fin p.M) : ((s₃.keyProc (.inl j) r).bind fun x =>
        (lastOut (fun W => (keyBatch1 x.table x.core j W).run (W.drop 2)) x.core.view).join) = batch1Out ω I j r := by
      rw [batch1Out, kp, i1, Option.bind_some, Option.bind_some, (like j).core.2.2.1]
      refine congrArg Option.join (findSome_congr fun W hW => ?_)
      dsimp only
      rw [(key_like hp hC (like j) sy.tidy ((List.mem_inits _ _).1 hW)).2]
    rw [← i2]
    simp only [State.keyOf, Engine.keyOf, e]
  have e₀ : s₃ = { (State.empty : State p L) with keys := s₃.keys, born := [r] } := by
    obtain ⟨U, ps, hU⟩ := sealed_prefix (V := D.V) (by rw [(last_counts (.inr (pass' j₀))).2]; omega)
    have hr : r ∈ s₃.born := sy.born ⟨ps, hU.subset (by simp)⟩
    have h0 : s₂.born = [] := by rw [show s₂ = _ from c1, show s₁ = _ from b3]; rfl
    rw [h0] at born
    rw [e₃, show s₂ = _ from c1, show s₁ = _ from b3, show s₃.born = [r] from born.elim (fun e => by simp [e] at hr) (·.2)]
  have own (j) := (like j).own (like j).rid (ne j)
  by_cases hA : p.settingA = true
  · obtain ⟨h1, h2, -⟩ := hp.2.2.2.2.2.2.2.2.1 hA
    have lt (i : Fin p.N) : i.val < p.M := by rw [h1]; exact i.2
    refine ⟨_, o, _, (s₃, B), d.bind (Runs.bind (a := C.digest _) rfl (Runs.bind (a := fun _ => false) (s' := s₃)
      (exec_each fun i => by rw [if_pos hA]; rfl) rfl)), ho, h2 ▸ Engine.Witness.low_keyShare (Engine.Witness.heldP_degree ho),
      Engine.Witness.keyShare_zero ho, c3, by rw [e₀], helper, fun i => ?_, fun i => ?_, key⟩
    · simp only [State.holderKey, hA, if_true, dif_pos (lt i), helper, Option.map_some, Engine.Witness.heldValues_map]
      rfl
    · rw [keyDealer, dif_pos ⟨hA, lt i⟩, kp]
      refine ((own _).1 i ?_).trans (by rw [(like _).core.2.1]; rfl)
      rw [hX.party (like _)]; simp [holderOf, hA]
  replace hA : p.settingA = false := by simpa using hA
  obtain ⟨z, acc, d', hacc⟩ := holders_store (rid := rid) (cap := cap) (H := H) (E := E) (sl := sl) hS hm hA (fun _ => c3 _) (s := s₃) (by rw [e₀]; rfl)
    (fun i => ⟨_, kh hA i, by simp [Proc.read]⟩) (last := R.last) (kid := C.digest (.kid r R.before (o.rho, o.t))) (pk := (o.rho, o.t))
    fun a i => hb ▸ (hl a).2.1 hA _ (hW a) i
  let Sd (a : Fin p.M) := Deal.maskSeeds p.N p.T a.val
  let st (a : Fin p.M) (j : Fin p.N) := ω.streams r (.inr ()) 0 (.inl a) (.inr j)
  let v (a : Fin p.M) (u : ℕ) := (heldP o u).eval (helperPt a)
  choose Q hQ using Deal.holderShares p.M p.N p.T (heldCount p.N sl.d) Sd st v hp.2.1 hp.2.2.2.1 fun a => Deal.card_within hp.2.2.1
  have last (a) : (R.last a).1 = ((List.range (heldCount p.N sl.d)).map (Deal.masked (Sd a) (st a) (v a))) ::
      (List.finRange p.N).map (Deal.maskSent (Sd a) (st a) (heldCount p.N sl.d)) := by
    rw [(hl a).1]
    simp only [X, keyRow, keySeats, Engine.Witness.keyEchoOut]
    erw [tab, hW a]
    simp only [hA, Bool.false_eq_true, if_false, Engine.Proc.toHolders, Engine.Witness.heldValues_map]
    unfold Engine.Proc.maskStreams
    simp only [stream_honest hC]
    rfl
  refine ⟨_, o, fun x => keyShare sl fun u => (if h : u < heldCount p.N sl.d then Q u h else 0).eval x, ({ s₃ with accepted := acc }, B),
    d.bind (Runs.bind (a := C.digest _) rfl (d'.bind rfl)), ho, Engine.Witness.low_keyShare fun u => ?_,
    (Engine.Witness.keyShare_congr fun u hu => ?_).trans (Engine.Witness.keyShare_zero ho), c3, by rw [e₀], helper, fun i => ?_, fun i => ?_, key⟩
  · split_ifs with h
    · have := (hQ u h).1; omega
    · simp
  · rw [dif_pos hu, (hQ u hu).2.1]
    have := OneKey.h_lt_M hp
    exact sum_helperWeight_of_fit (by have := hp.1.2.2.2; norm_num [q]; omega)
      (Deal.degree_lt_of_natDegree_le (Engine.Witness.heldP_degree ho u) (by simp; omega)) (fun _ _ => rfl) 0
  · simp only [State.holderKey, hA, Bool.false_eq_true, if_false, hacc, Option.map_some]
    refine congrArg (fun z => some (_, z, o.rho, o.t)) (Engine.Witness.keyShare_congr fun u hu => ?_)
    rw [dif_pos hu, ← (hQ u hu).2.2 i]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [last, List.headD_cons, List.getD_cons_succ, Key.getD_map_finRange, Engine.Witness.getD_range_map, if_pos hu]
    rfl
  · rw [keyDealer, dif_neg (by simp [hA])]
    erw [kh hA]
    rfl
end GyreHelped.Links.Witness
