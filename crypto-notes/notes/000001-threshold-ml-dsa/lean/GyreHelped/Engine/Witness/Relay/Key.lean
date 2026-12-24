import GyreHelped.Engine.Witness.Relay.Forms
import GyreHelped.Engine.Witness.Relay.Twin
import GyreHelped.Engine.Witness.Relay.KeyFlow
import GyreHelped.Engine.Witness.Relay.Chance
/-! # The relay of key generation makes the key

On every table on which batch 1 is not void, with any corrupt parties that the rules allow, room for all processes (`M + N ≤ procs`) and
a lock field of degree `d ≤ 32`, every path of the relay of key generation with coins off the nodes ends with the run counted, the key of
the draw that batch 1 gives in the clear, and each helper's and each holder's shares of that key stored (`key_relays`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
open Finset hiding image
open Gyre.Circuit (KeyDraw)
open Parts (Low)

variable {p : Setup} {L : Layer.LockField}
variable {O : Fix p L} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {w : Own p L} {ω : Table p L} {r : Run p}

theorem keygen_must {s : State p L} {a : Role p} (ha : ¬ a.Bad) (hA : p.settingA = true → a.isLeft) (hn : ∀ x ∈ s.keys, x.party ≠ a)
    (hl : s.keys.length < p.procs) {Φ : Option ℕ → State p L → Prop}
    (h : Φ (some s.keys.length) { s with keys := s.keys ++ [Proc.start a r 0 (fun _ => 0, 0)] }) :
    Must O H E sl ω (move (.keygen a r)) s Φ := by
  have h2 : (s.keyProc a r).isNone := by
    simp only [State.keyProc, Option.isNone_iff_eq_none, List.find?_eq_none]
    exact fun x hx => by simp [hn x hx]
  rw [must_move]
  simp only [answer, answerWith]
  rw [if_pos ⟨ha, hA, h2, hl⟩]
  exact h

/-- The honest helpers start. -/
theorem helpers_start (hM : p.M ≤ p.procs) :
    Must O H E sl ω (each p.M fun j => if j ∈ p.Ch then pure none else move (.keygen (.inl j) r)) State.empty fun ns s =>
      s = { (State.empty : State p L) with keys := s.keys } ∧ s.keys.length ≤ p.M ∧ (∀ x ∈ s.keys, x.party.isLeft) ∧
        ∀ j, j ∉ p.Ch → s.keys[(ns j).getD 0]? = some (keyBase r j) := by
  refine (must_each (fun m s => s = { (State.empty : State p L) with keys := s.keys } ∧ s.keys.length ≤ m ∧
      ∀ x ∈ s.keys, ∃ j : Fin p.M, j.val < m ∧ x.party = .inl j)
    (fun j a s => j ∉ p.Ch → s.keys[a.getD 0]? = some (keyBase r j)) (fun i s ⟨a1, a2, a3⟩ => ?_) ⟨rfl, le_rfl, by simp [State.empty]⟩).mono
    fun ns s ⟨⟨b1, b2, b3⟩, b4⟩ => ⟨b1, b2, fun x hx => by obtain ⟨j, -, e⟩ := b3 x hx; rw [e]; rfl, b4⟩
  split_ifs with hi
  · exact ⟨⟨a1, by omega, fun x hx => (a3 x hx).imp fun j h => ⟨by omega, h.2⟩⟩, fun h => (h hi).elim, fun _ _ _ h => h⟩
  refine keygen_must (a := .inl i) hi (fun _ => rfl) (fun x hx e => ?_) (by omega) ⟨⟨by rw [a1], by simp; omega, fun x hx => ?_⟩, fun _ => by simp,
    fun j _ b h hj => ?_⟩
  · obtain ⟨j, h1, h2⟩ := a3 x hx
    obtain rfl := Sum.inl.inj (h2.symm.trans e)
    omega
  · rcases List.mem_append.1 hx with h | h
    · exact (a3 x h).imp fun j h => ⟨by omega, h.2⟩
    · exact ⟨i, by omega, by rw [List.mem_singleton.1 h]; rfl⟩
  · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 (h hj)).1).trans (h hj)

theorem holder_deal {s : State p L} {n : ℕ} {i : Fin p.N} (hx : s.keys[n]? = some (Proc.start (.inr i) r 0 (fun _ => 0, 0)))
    (hA : ¬ p.settingA = true) : ∃ y, stepOn E sl (w.tab ω (.inr i)) (.deal (w.stream r (.inr ()) 0 (.inr i))) (.inr n) s =
      pure (y, { s with keys := (s.keys.set n
        { Proc.start (.inr i) r 0 (fun _ => 0, 0) with dealNamed := [w.stream r (.inr ()) 0 (.inr i)] }) }) ∧
      (fun b : Fin p.M => y.getD b.val []) = formSpec sl w ω r (.inr i) := by
  refine ⟨_, by simp only [stepOn, Step.move, procStep, hx]; rfl, funext fun b => ?_⟩
  rw [Key.getD_map_finRange, formSpec, if_neg fun h => hA h.1, formsSent]
  congr 1
  exact funext fun b => stream_mix rfl rfl (.inl rfl) (fun h => by cases h) fun _ _ => rfl

/-- The holders of setting B start and deal their keys. -/
theorem holders_deal' (hM : p.M + p.N ≤ p.procs) {s : State p L} (h1 : s.keys.length ≤ p.M) (h2 : ∀ x ∈ s.keys, x.party.isLeft) :
    Must O H E sl ω (dealKeys E sl w r) s fun hold s' => s' = { s with keys := s'.keys } ∧
      (∀ (n : ℕ) (x : Proc p 1), s.keys[n]? = some x → s'.keys[n]? = some x) ∧ ∀ i, (fun b : Fin p.M => (hold i).getD b.val []) = formSpec sl w ω r (.inr i) ∧
        (¬ p.settingA = true → i ∉ p.Cs → ∃ (n : ℕ) (x : Proc p 1), s'.keys[n]? = some x ∧ x.party = .inr i ∧ x.run = r ∧ x.dealNamed ≠ []) := by
  refine (must_each (fun m s' => s' = { s with keys := s'.keys } ∧ s'.keys.length ≤ p.M + m ∧
      (∀ x ∈ s'.keys, ∀ i, x.party = .inr i → i.val < m) ∧ ∀ (n : ℕ) (x : Proc p 1), s.keys[n]? = some x → s'.keys[n]? = some x)
    (fun i a s' => (fun b : Fin p.M => a.getD b.val []) = formSpec sl w ω r (.inr i) ∧
      (¬ p.settingA = true → i ∉ p.Cs → ∃ (n : ℕ) (x : Proc p 1), s'.keys[n]? = some x ∧ x.party = .inr i ∧ x.run = r ∧ x.dealNamed ≠ []))
    (fun i s' ⟨a1, a2, a3, a4⟩ => ?_) ⟨rfl, h1, fun x hx i e => (by have := h2 x hx; rw [e] at this; cases this), fun _ _ h => h⟩).mono
    fun hold s' h => ⟨h.1.1, h.1.2.2.2, h.2⟩
  have stay : s' = { s with keys := s'.keys } ∧ s'.keys.length ≤ p.M + (i + 1) ∧
      (∀ x ∈ s'.keys, ∀ j, x.party = .inr j → j.val < i + 1) ∧ ∀ (n : ℕ) (x : Proc p 1), s.keys[n]? = some x → s'.keys[n]? = some x :=
    ⟨a1, by omega, fun x hx j e => by have := a3 x hx j e; omega, a4⟩
  split_ifs with hA hi
  · exact ⟨stay, ⟨funext fun b => by simp [formSpec, hA], fun h => (h hA).elim⟩, fun _ _ _ h => h⟩
  · obtain ⟨y, e1, e2⟩ := holder_deal (E := E) (sl := sl) (w := w) (ω := ω) (n := 0) (s := (keyAlone (Proc.start (.inr i) r 0 (fun _ => 0, 0))).2) rfl hA
    rw [show w.tab ω (.inr i) = w.ω from if_pos hi] at e1
    refine ⟨stay, ⟨?_, fun _ h => (h hi).elim⟩, fun _ _ _ h => h⟩
    rw [← e2, Own.reply, show (keyAlone (L := L) (Proc.start (.inr i) r 0 (fun _ => 0, 0))).1 = .inr 0 from rfl, e1]
    rfl
  refine must_bind.2 (keygen_must (a := .inr i) hi (fun h => (hA h).elim) (fun x hx e => lt_irrefl _ (a3 x hx i e)) (by omega) ?_)
  obtain ⟨y, e1, e2⟩ := holder_deal (E := E) (sl := sl) (w := w) (ω := ω) (n := s'.keys.length)
    (s := { s' with keys := s'.keys ++ [Proc.start (.inr i) r 0 (fun _ => 0, 0)] }) List.getElem?_concat_length hA
  rw [show w.tab ω (.inr i) = ω from if_neg hi] at e1
  rw [Option.getD_some, must_ask, e1]
  simp only [goes_pure, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
  have keep (n : ℕ) (x : Proc p 1) (h : s'.keys[n]? = some x) (z : Proc p 1) : (s'.keys ++ [z])[n]? = some x :=
    (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h
  refine ⟨⟨by rw [a1], by simp; omega, fun x hx j e => ?_, fun n x h => keep n x (a4 n x h) _⟩,
    ⟨e2, fun _ _ => ⟨_, _, List.getElem?_concat_length, rfl, rfl, by simp⟩⟩,
    fun j _ b h => ⟨h.1, fun c d => let ⟨n, x, h1, h2⟩ := h.2 c d; ⟨n, x, keep n x h1 _, h2⟩⟩⟩
  rcases List.mem_append.1 hx with h | h
  · have := a3 x h j e; omega
  · rw [List.mem_singleton.1 h] at e
    obtain rfl := Sum.inr.inj e
    omega

/-- The honest holders of setting B store. -/
theorem holders_store' (rc : Fin p.N → Received p) {s : State p L} (ha : s.accepted = [])
    (hk : ¬ p.settingA = true → ∀ i, i ∉ p.Cs → (∃ x, s.keyProc (.inr i) r = some x ∧ x.dealNamed ≠ []) ∧
      ∀ a, a ∉ p.Ch → (a, .toHolder r (rc i).view i) ∈ s.said) :
    Must O H E sl ω (each p.N fun i => if p.settingA ∨ i ∈ p.Cs then pure false else move (.receive i r (rc i))) s fun _ s' =>
      s' = { s with accepted := s'.accepted } ∧ (¬ p.settingA = true → ∀ i, i ∉ p.Cs →
        s'.accepted.find? (fun y => y.1 = i ∧ y.2.1 = r) = some (i, r, rc i)) := by
  refine (must_each (fun m s' => s' = { s with accepted := s'.accepted } ∧ ∀ y ∈ s'.accepted, y.1.val < m)
    (fun i _ s' => ¬ p.settingA = true → i ∉ p.Cs → s'.accepted.find? (fun y => y.1 = i ∧ y.2.1 = r) = some (i, r, rc i))
    (fun i s' ⟨a1, a2⟩ => ?_) ⟨rfl, by simp [ha]⟩).mono fun _ s' h => ⟨h.1.1, fun hA i => h.2 i hA⟩
  split_ifs with hi
  · exact ⟨⟨a1, fun y hy => by have := a2 y hy; omega⟩, fun c d => (hi.elim c d).elim, fun _ _ _ h => h⟩
  obtain ⟨hA, hi⟩ := not_or.1 hi
  obtain ⟨⟨x, hx, hd⟩, hs⟩ := hk hA i hi
  have hn : s'.accepted.find? (fun y => y.1 = i ∧ y.2.1 = r) = none :=
    List.find?_eq_none.2 fun y hy => by have := a2 y hy; simp; intro e; omega
  have hx' : s'.keyProc (.inr i) r = some x := by rw [a1]; exact hx
  rw [must_move]
  simp only [answer, answerWith]
  rw [if_pos ⟨hi, by simpa using hA, by simp [hx', hd], by rw [hn]; rfl, fun a h => by rw [a1]; exact hs a h⟩]
  refine ⟨⟨by rw [a1], fun y hy => ?_⟩, fun _ _ => by rw [List.find?_append, hn]; simp,
    fun j _ _ h c d => by rw [List.find?_append, h c d]; rfl⟩
  rcases List.mem_append.1 hy with h | h
  · have := a2 y h; omega
  · rw [List.mem_singleton.1 h]; exact Nat.lt_succ_self _

attribute [local irreducible] Key.plan in
/-- The helpers follow their plan to its pass. -/
theorem key_drive (hp : p.Ok) (hd : sl.d ≤ 32) (hO : ∀ z, Off (O (.coin z))) {k : KeyDraw} (hk : DrawsKey (w.lanes ω 1 r (.inr ()) 1) k)
    {ns : Fin p.M → ℕ} {hold : Fin p.N → Fin p.M → List Fq} (hh : ∀ i, hold i = formSpec sl w ω r (.inr i)) {s : State p L}
    (hs : ∀ j, j ∉ p.Ch → s.keys[ns j]? = some (keyBase r j)) :
    Must O H E sl ω ((keyCrew r ns hold).drive E sl w (keySkeleton p E sl) Desk.empty) s fun y s' =>
      ∃ o, KeptFor sl E p.h k (w.key ω r) (formsP sl w ω r) o ∧ y.1 = some (o.map fun _ => ()) ∧ (keySeats E sl r ns hold).On s s' ∧
        (keySeats E sl r ns hold).Holds w s' y.2 ∧ y.2.Good (keySpec sl w ω r) ∧ (keySeats E sl r ns hold).Left w ω s' y.2 ∧
        ∀ j, ((keyCrew r ns hold).proc w y.2 j).keyAt E sl (w.tab ω (.inl j)) y.2.V = .pass (o.map (evalAt (helperPt j))) := by
  have hi (i j) (a : i ∉ p.Ch) (b : j ∉ p.Ch) (e : ns i = ns j) : i = j := by
    have h := hs i a
    rw [e, hs j b] at h
    exact (Sum.inl.inj (congrArg Proc.party (Option.some.inj h))).symm
  have hg {D : Desk p 1} (hD : D.Good (keySpec sl w ω r)) {k : ℕ} (hk : k < D.gs.length) (h0 : k ≠ 0) (i j : Fin p.M) :
      D.gs.getD k (fun _ _ => []) (.inl i) j = Deal.sent ⟨p.M, p.h, 1⟩ (D.cs.getD k ⟨0, 0⟩) (w.among ω r (.inr ()) k) i j := by
    rw [hD.2.2 k hk]; exact if_neg h0
  rw [← skeleton_key (formsP sl w ω r) (w.tape ω 1 r (.inr ()))]
  refine Seats.drive (keySteps r hi hold) hp hO (𝕋 := Key.Forms Fq p.N p.M L.ℓ sl.d × (ℕ → ℕ → Fq))
    (fun j τ => .deal 0 0 (Key.plan sl p.N p.M p.h p.levels E (pubAt j) τ.1 (τ.2 1) (τ.2 2) (τ.2 3) (τ.2 4)))
    (fun j τ k m => if k = 0 then (formsP sl w ω r).map (evalAt (helperPt j)) = τ.1
      else ∀ u < m, (w.tape ω 1 r (.inr ()) k u).eval (helperPt j) = τ.2 k u)
    (fun j D => (((keyCrew r ns hold).proc w D j).forms sl (w.tab ω (.inl j)) D.V,
      fun k => (((keyCrew r ns hold).proc w D j).held (w.tab ω (.inl j)) (.inr ()) D.V k).1)) 1 (keySpec sl w ω r)
    (fun j => Key.Held.map (evalAt (helperPt j))) _ (fun _ _ => rfl) (fun D j hD k hk => ?_) (fun D c hc => ?_)
    (fun D hD k hk h1 x hx => proc_covers keyCrew_base hk (hk.trans_le hD.2.1) (hg hD hk (by omega)) (hD.1 ▸ hk) (geo_ok hp) hx) _
    (flow_key hp hd (formsP_for hp) (w.tape ω 1 r (.inr ())) (fun k x => tapePoly_natDegree (geo_ok hp) _ x) hk) Desk.empty s none 0 hs
    ⟨⟨rfl, le_rfl, fun _ h => (by cases h)⟩, fun _ => rfl, fun _ h => (by cases h), fun h => (by cases h)⟩
    ⟨fun ⟨_, h⟩ => (by cases h), fun W h => (by simp [Desk.empty] at h)⟩ fun j τ _ => ?_
  · split_ifs with h0
    · subst h0; exact (proc_forms hp hD hk j).symm
    · exact fun u hu => (proc_tape keyCrew_base hk (hk.trans_le hD.2.1) (hg hD hk h0) (hD.1 ▸ hk) (geo_ok hp) j hu).symm
  · funext a b
    rcases a with i | i
    swap; · exact congrFun (hh i) b
    have hl : ((keyCrew (L := L) r ns hold).proc w D i).dealNamed.length = D.cs.length := by simp [Crew.proc]
    show (keyDealOut sl _ _ i _ c).getD b.val [] = if D.cs.length = 0 then _ else _
    unfold keyDealOut
    rw [hl]
    split_ifs with h0
    · rw [Key.getD_map_finRange, formSpec, if_neg (by simp), formsSent]
      congr 1
      exact funext fun b => h0 ▸ proc_dealing (w := w) (ω := ω) keyCrew_base D i (.inl b)
    · exact proc_sent keyCrew_base D c i b
  · rw [show (Plan.deal 0 0 _).map (evalAt (helperPt j)) (Key.Held.map (evalAt (helperPt j))) = _ from
      congrArg (Plan.deal 0 0) (Key.plan_natural Check.natural (evalAt (helperPt j)) sl p.N p.M p.h p.levels E (lanePoly 1) _ _ _ _ _)]
    exact twin_key sl p.N p.M p.h p.levels E (pubAt j) _ τ.1 (fun k => evalAt (helperPt j) ∘ w.tape ω 1 r (.inr ()) k) τ.2 _
      (fun m h => (if_pos rfl).mp h) fun k m hk h => (if_neg (by omega)).mp h

theorem holderKey_B (hA : ¬ p.settingA = true) {s : State p L} {i : Fin p.N} {rc : Received p}
    (hc : s.accepted.find? (fun y => y.1 = i ∧ y.2.1 = r) = some (i, r, rc)) (x : Fin p.M → Proc p 1) (o : Fin p.M → KeyOut p L sl)
    (hx : ∀ a, a ∉ p.Ch → s.keyProc (.inl a) r = some (x a) ∧ (x a).keyAt E sl ω rc.view = .echo (.pass (o a))) {a₀ : Fin p.M}
    (h0 : (p.J 1).toList.head? = some a₀) (ha₀ : a₀ ∉ p.Ch) :
    holderKey E sl ω s i r = some (keyShare sl (Deal.holderShare
      (fun a => if a ∈ p.Ch then rc.y a else Deal.masked (Deal.maskSeeds p.N p.T a.val) ((x a).maskStreams ω) (heldValues (o a)))
      fun a => if a ∈ p.Ch then Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) (fun _ => rc.named a) i (rc.got a) else
        Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) ((x a).maskStreams ω) i
          (Deal.maskSent (Deal.maskSeeds p.N p.T a.val) ((x a).maskStreams ω) (heldCount p.N sl.d) i)), (o a₀).rho, (o a₀).t) := by
  simp only [holderKey, if_neg hA, hc, Option.bind_some, h0, (hx a₀ ha₀).1, (hx a₀ ha₀).2, Option.map_some]
  refine congrArg (fun v => some (keyShare sl v, (o a₀).rho, (o a₀).t)) ?_
  congr 1 <;> funext a <;> by_cases h : a ∈ p.Ch <;> simp only [h, if_true, if_false]
  all_goals rw [(hx a h).1, Option.bind_some, (hx a h).2]; rfl

variable (H E sl w) in
/-- **The relay of key generation makes the key.** -/
theorem key_relays (hp : p.Ok) (hM : p.M + p.N ≤ p.procs) (hd : sl.d ≤ 32) (r : Run p) : KeyRelays H E sl w r := by
  intro ω k O hk _ hO
  have hh := OneKey.h_lt_M hp
  unfold relayKey
  refine (helpers_start (le_of_add_le_left hM)).later.bind fun ns s₁ ⟨⟨a1, a2, a3, a4⟩, l₁⟩ => ?_
  refine (holders_deal' hM a2 a3).later.bind fun hold s₂ ⟨⟨b1, b2, b3⟩, l₂⟩ => ?_
  refine (key_drive hp hd hO hk (fun i => (b3 i).1) fun j hj => b2 _ _ (a4 j hj)).later.bind
    fun y s₃ ⟨⟨o, ho, c1, c2, c3, c4, c5, c6⟩, l₃⟩ => ?_
  generalize hC : keyCrew (L := L) r (fun j => (ns j).getD 0) (fun i b => (hold i).getD b.val []) = C at c6 ⊢
  have hb : ∀ j, (C.base j).party = .inl j ∧ (C.base j).run = C.run := hC ▸ keyCrew_base
  obtain ⟨y, D⟩ := y
  dsimp only at c1 c3 c4 c5 c6 ⊢
  subst c1
  have hB := (reaches p L sl H E ω hp).2 s₃ ((l₁.trans l₂).trans l₃)
  have hx (j) : (C.proc w D j).party = .inl j := (hb j).1
  have hproc (j) (hj : j ∉ p.Ch) : s₃.keyProc (.inl j) r = some (C.proc w D j) := by subst hC; exact (hB.keys _ _ (c3 j hj)).2.1
  obtain ⟨a₀, h0, ha₀⟩ : ∃ a, (p.J 1).toList.head? = some a ∧ a ∉ p.Ch := by
    have h2 : #(p.J 1) = 1 := OneKey.card_firstOut _ (by
      have := OneKey.card_firstOut p.Ch (n := p.h - #p.Ch) (by omega)
      have : #p.C' ≤ p.h := (Finset.card_union_le _ _).trans (by have := hp.2.2.2.2.1; omega)
      omega)
    cases h : (p.J 1).toList with
    | nil => rw [← Finset.length_toList, h] at h2; cases h2
    | cons a _ => exact ⟨a, rfl, OneKey.J_honest (Finset.mem_toList.1 (h ▸ List.mem_cons_self))⟩
  have hV := (echo_of_pass (hx a₀) (c6 a₀)).1
  have hW (j) := (echo_of_pass (hx j) (c6 j)).2
  have h5 : 0 < D.cs.length := by have := keyAt_takes (hx a₀) (c6 a₀); have := c4.1; have := c4.2.1; omega
  have hlast := c5.2 _ hV
  -- the run counts
  have hborn : s₃.born = [r] := by
    have hr : r ∈ s₃.born := by
      obtain ⟨W₁, U', o₁, hV, -, hr⟩ := OneKey.keyAt_split (hx a₀) (c6 a₀) (.inr ⟨_, .inr rfl⟩)
      obtain ⟨c, δ, f, pr, pt, U'', hU, -⟩ := OneKey.rest_final (Or.inr hr)
      exact c5.1 ⟨pr, by rw [hV, hU]; simp⟩
    have h0 : s₂.born = [] := by rw [b1, a1]; rfl
    rcases c2.1.2 with e | ⟨-, e⟩ <;> rw [h0] at e
    · rw [e] at hr; cases hr
    · exact e
  have e₃ : s₃ = { (State.empty : State p L) with keys := s₃.keys, said := s₃.said, born := [r] } := by
    rw [← hborn]; have := c2.1.1; rw [b1, a1] at this; exact this
  refine (holders_store' (r := r) (fun i => ⟨D.V.dropLast, lastAll D.last, lastTo D.last i,
    fun a => w.stream r (.inr ()) 0 (.inl a) (.inr i)⟩) (by rw [e₃]; rfl) fun hA i hi => ⟨?_, fun a ha => ?_⟩).later.bind
    fun _ s₄ ⟨⟨d1, d2⟩, l₄⟩ => ?_
  · obtain ⟨n, x, h1, h2, h3, h4⟩ := (b3 i).2 hA hi
    have := (hB.keys n x ((c2.2.2 n fun j hj e => by
      have := b2 _ _ (a4 j hj)
      rw [show (ns j).getD 0 = n from e, h1] at this
      cases h2.symm.trans (congrArg Proc.party (Option.some.inj this))).trans h1)).2.1
    rw [h2, h3] at this
    exact ⟨x, this, h4⟩
  · subst hC
    exact (hlast a).2 ha (by simpa using hA) ⟨_, Own.tab_honest (w := w) (ω := ω) ha ▸ hW a⟩ i
  have hproc' (j) (hj : j ∉ p.Ch) : s₄.keyProc (.inl j) r = some (C.proc w D j) := by rw [d1]; exact hproc j hj
  have hkey (j : Fin p.M) : if j ∈ p.Ch then helperKey E sl w.ω (keyAlone (C.proc w D j)).2 j r = some (o.map (evalAt (helperPt j)))
      else helperKey E sl ω s₄ j r = some (o.map (evalAt (helperPt j))) := by
    have := firstPass_of_pass (hx j) (c6 j)
    split_ifs with hj
    · rw [Own.tab_bad hj] at this
      rw [← this]; subst hC
      simp [helperKey, State.keyProc, keyAlone, Crew.proc, keyCrew, Proc.start]
    · rw [Own.tab_honest hj] at this
      rw [helperKey, hproc' j hj]; exact this
  refine ⟨by rw [d1, e₃], by simp [Key.Held.map, ho.rho, ho.t], ?_,
    ⟨_, o, formsP_for hp, ho, hkey⟩, ?_⟩
  · have := OneKey.helperKey_eq_keyOf hp ((reaches p L sl H E ω hp).2 s₄ (((l₁.trans l₂).trans l₃).trans l₄))
      ((if_neg ha₀).mp (hkey a₀))
    rw [← this]; simp [Key.Held.map, ho.rho, ho.t]
  by_cases hA : p.settingA = true
  · obtain ⟨h1, h2, h3⟩ := hp.2.2.2.2.2.2.2.2.1 hA
    refine ⟨_, h2 ▸ low_keyShare (heldP_degree ho), keyShare_zero ho, fun i => ?_⟩
    have hi : i.val < p.M := by rw [h1]; exact i.2
    have := hkey ⟨i.val, hi⟩
    rw [if_congr (h3 _ i rfl) rfl rfl] at this
    split_ifs at this ⊢
    · simp only [ownKey, holderKey, hA, if_true, dif_pos hi, this, Option.map_some, heldValues_map]
      rfl
    · rw [← ho.t, ← ho.rho]
      simp only [holderKey, hA, if_true, dif_pos hi, this, Option.map_some, heldValues_map]
      rfl
  -- setting B
  let S (a : Fin p.M) := Deal.maskSeeds p.N p.T a.val
  let st (a : Fin p.M) (j : Fin p.N) := w.mix ω r (.inr ()) 0 (.inl a) (.inr j)
  let v (a : Fin p.M) (u : ℕ) := (heldP o u).eval (helperPt a)
  choose Q hQ using Deal.holderShares p.M p.N p.T (heldCount p.N sl.d) S st v hp.2.1 hp.2.2.2.1 fun a => Deal.card_within hp.2.2.1
  have hms (a) (D' : Desk p 1) (h : 0 < D'.cs.length) : (C.proc w D' a).maskStreams (w.tab ω (.inl a)) = st a := by
    subst hC; exact funext fun j => proc_from keyCrew_base D' a h (.inr j)
  have hl (a) : D.last a = ((List.range (heldCount p.N sl.d)).map (Deal.masked (S a) (st a) (v a))) ::
      (List.finRange p.N).map (Deal.maskSent (S a) (st a) (heldCount p.N sl.d)) := by
    have h1 := hms a { D with V := D.V.dropLast } h5
    have h2 : (C.proc w { D with V := D.V.dropLast } a).keyAt E sl (w.tab ω (.inl a)) D.V.dropLast = _ := hW a
    have h3 := (hlast a).1
    subst hC
    rw [h3]
    simp only [keySeats, keyEchoOut]
    erw [h2]
    simp only [if_neg hA, Proc.toHolders, h1, heldValues_map]
    rfl
  have hy (a) (u) (hu : u < heldCount p.N sl.d) : lastAll D.last a u = Deal.masked (S a) (st a) (v a) u := by
    simp only [lastAll, hl, List.headD_cons, getD_range_map, if_pos hu]
  have hm (a i) : lastTo D.last i a = Deal.maskSent (S a) (st a) (heldCount p.N sl.d) i := by
    simp only [lastTo, hl, List.getD_cons_succ, Key.getD_map_finRange]
  refine ⟨fun x => keyShare sl fun u => (if h : u < heldCount p.N sl.d then Q u h else 0).eval x, low_keyShare fun u => ?_,
    (keyShare_congr fun u hu => ?_).trans (keyShare_zero ho), fun i => ?_⟩
  · split_ifs with h
    · have := (hQ u h).1; omega
    · simp
  · rw [dif_pos hu, (hQ u hu).2.1]
    exact sum_helperWeight_of_fit (by have := hp.1.2.2.2; norm_num [q]; omega)
      (Deal.degree_lt_of_natDegree_le (heldP_degree ho u) (by simp; omega)) (fun _ _ => rfl) 0
  split_ifs with hi
  · rw [ownKey, if_neg hA]
    refine keyShare_congr fun u hu => ?_
    rw [dif_pos hu, ← (hQ u hu).2.2 i]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [hy a u hu, hm, show w.stream r (.inr ()) 0 (.inl a) (.inr i) = st a i from (if_pos (.inr hi)).symm]
    rfl
  · rw [holderKey_B hA (d2 hA i hi) (C.proc w D) (fun a => o.map (evalAt (helperPt a)))
      (fun a ha => ⟨hproc' a ha, Own.tab_honest (w := w) (ω := ω) ha ▸ hW a⟩) h0 ha₀, ← ho.t, ← ho.rho]
    refine congrArg (fun z => some (z, o.rho, o.t)) (keyShare_congr fun u hu => ?_)
    rw [dif_pos hu, ← (hQ u hu).2.2 i]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ p.Ch
    · simp only [if_pos ha]
      rw [hy a u hu, hm, show w.stream r (.inr ()) 0 (.inl a) (.inr i) = st a i from (if_pos (.inl ha)).symm]
      rfl
    · have := hms a D h5
      rw [Own.tab_honest ha] at this
      simp only [if_neg ha, this, heldValues_map]
      rfl
end GyreHelped.Engine.Witness
