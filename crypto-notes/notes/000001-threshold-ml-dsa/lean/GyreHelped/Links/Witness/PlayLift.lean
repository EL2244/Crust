import GyreHelped.Links.Witness.PlayProc
/-! # A path of the ideal game, lifted to real links

With no corrupt party, each move of a path of the ideal game through key generation and one signing batch has moves on real links
that take the parties to the same places (`lift_leads`). -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open GyreHelped.Engine.Witness (offNode Can Fix Plays Leads)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ} (X : Stage p L κ S)

/-- The ideal state has one run and one batch within the caps, and no hand-off, nonce of a holder or take. -/
structure Small (I : Engine.State p L) : Prop where
  spent : I.spent = []
  nonces : I.nonces = []
  takes : I.takes = []
  caps : I.keys.length ≤ X.cap ∧ I.batches.length ≤ X.cap
  keys : ∀ w ∈ I.keys, w.run = X.r
  batches : ∀ w ∈ I.batches, w.run = X.r ∧ ∀ ns, w.nonces = some ns → X.d = .inl (w.task, ns)
/-- Two lists whose members stand beside each other. -/
def Beside {α β : Type} (R : α → β → Prop) (l : List α) (l' : List β) : Prop :=
  l'.length = l.length ∧ ∀ (n : ℕ) a, l[n]? = some a → ∃ b, l'[n]? = some b ∧ R a b
/-- The parties on real links stand where those of the ideal game do. -/
structure Lift (u : Both p L κ) (I : Engine.State p L) : Prop where
  keys : Beside (KeyLike X u.2) I.keys u.1.keys
  batches : Beside (BatchLike X u.2) I.batches u.1.batches
  born : u.1.born = I.born
  accepted : (u.1.accepted.map fun e => (e.1, e.2.1)) = I.accepted.map fun e => (e.1, e.2.1)
  rest : u.1.spent = [] ∧ u.1.nonces = [] ∧ u.1.takes = [] ∧ u.1.msg1 = fun _ => none
  idle : ∀ x, (p.settingA = true → x.isLeft) → I.keyProc x X.r = none → u.2.1 X.r (party x) = .idle
  started : u.2.2 = [] ∨ u.2.2 = [X.r]
  held : ∀ e ∈ u.1.accepted, Up u.2 e.2.1 (.inr e.1)
variable {X}
section Lists
variable {α β : Type} {R R' : α → β → Prop} {l : List α} {l' : List β}
theorem Beside.set (h : Beside R l l') {n a b} (r : R a b) : Beside R (l.set n a) (l'.set n b) := by
  refine ⟨by simp [h.1], fun m a' e => ?_⟩
  by_cases k : n = m
  · subst k
    have lt : n < l.length := by simpa using (List.getElem?_eq_some_iff.1 e).1
    rw [List.getElem?_set_self lt] at e
    exact ⟨b, List.getElem?_set_self (h.1 ▸ lt), Option.some.inj e ▸ r⟩
  · rw [List.getElem?_set_ne k] at e ⊢; exact h.2 m a' e
theorem Beside.snoc (h : Beside R l l') {a b} (r : R a b) : Beside R (l ++ [a]) (l' ++ [b]) := by
  refine ⟨by simp [h.1], fun m a' e => ?_⟩
  by_cases k : m < l.length
  · rw [List.getElem?_append_left k] at e; rw [List.getElem?_append_left (h.1 ▸ k)]; exact h.2 m a' e
  · have := (List.getElem?_eq_some_iff.1 e).1
    obtain rfl : m = l.length := by simp at this; omega
    exact ⟨b, by rw [← h.1]; simp, (by simpa using e : a = a') ▸ r⟩
theorem Beside.imp (h : Beside R l l') (i : ∀ a b, R a b → R' a b) : Beside R' l l' :=
  ⟨h.1, fun n a e => (h.2 n a e).imp fun b k => ⟨k.1, i _ _ k.2⟩⟩
theorem Beside.find (h : Beside R l l') {P : α → Bool} {P' : β → Bool} (e : ∀ a b, R a b → P a = P' b) :
    (∀ a ∈ l.find? P, ∃ b ∈ l'.find? P', R a b) ∧ (l.find? P = none → l'.find? P' = none) := by
  induction l generalizing l' with
  | nil => obtain rfl := List.length_eq_zero_iff.1 h.1; simp
  | cons a l ih =>
    obtain _ | ⟨b, l'⟩ := l'
    · cases h.1
    obtain ⟨b', e₁, r⟩ := h.2 0 a rfl
    obtain rfl : b = b' := Option.some.inj e₁
    have := ih (l' := l') ⟨by simpa using h.1, fun n a e => h.2 (n + 1) a e⟩
    simp only [List.find?_cons, ← e a b r]
    cases P a
    · exact this
    · exact ⟨fun a' k => ⟨b, rfl, Option.some.inj k ▸ r⟩, fun k => by cases k⟩
theorem find_map_eq' {γ : Type} {f : α → γ} {g : β → γ} (e : l.map f = l'.map g) (P : γ → Bool) :
    (l.find? fun a => P (f a)).map f = (l'.find? fun b => P (g b)).map g := by
  have a := List.find?_map (f := f) (l := l) (p := P)
  have b := List.find?_map (f := g) (l := l') (p := P)
  rw [e, b] at a; exact a.symm
theorem keyProc_set {I I' : Engine.State p L} {n w w'} (hw : I.keys[n]? = some w) (hI : I'.keys = I.keys.set n w')
    (e : w'.party = w.party ∧ w'.run = w.run) {x r} (h : I'.keyProc x r = none) : I.keyProc x r = none := by
  simp only [Engine.State.keyProc, List.find?_eq_none, hI] at h ⊢
  intro y hy
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
  by_cases k : n = m
  · subst k
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hw
    simpa only [e.1, e.2] using h w' (List.mem_set hm _)
  · exact h _ (List.mem_of_getElem? ((List.getElem?_set_ne k).trans (List.getElem?_eq_getElem hm)))
end Lists
variable {u : Both p L κ} {I I' : Engine.State p L} {O : Fix p L}
theorem KeyLike.core {B w x} (h : KeyLike X B w x) : x.core.party = w.party ∧ x.core.run = w.run ∧ x.core.view = w.view ∧
    x.core.halted = false ∧ (x.core.dealNamed = [] ↔ w.dealNamed = []) := by
  obtain ⟨dn, tn, e, h1, -⟩ := h.alike.core
  rw [e]; exact ⟨rfl, rfl, rfl, rfl, by rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, ← h1]⟩
theorem Lift.keyProc (h : Lift X u I) {a r w} (hw : I.keyProc a r = some w) : ∃ x ∈ u.1.keyProc a r, KeyLike X u.2 w x :=
  (h.keys.find fun _ _ k => by rw [k.core.1, k.core.2.1]).1 w hw
theorem Lift.helperKey (h : Lift X u I) (hI : Reached X.H X.E X.sl X.ω I) {j r o} (ho : helperKey X.E X.sl X.ω I j r = some o) :
    (∃ kid, u.1.helperKey X.E X.sl j r = some (kid, o)) ∧ Up u.2 r (.inl j) := by
  obtain ⟨w, hw, ho⟩ := Option.bind_eq_some_iff.1 ho
  obtain ⟨x, hx, k⟩ := h.keyProc hw
  obtain ⟨V, hV, e⟩ := Luck.firstPass_some ho
  obtain ⟨kid, hk⟩ := Option.isSome_iff_exists.1 (k.kid V hV o e)
  have c := ((Reached.core hI).keyProc hw).counted
  obtain ⟨-, h1, h2⟩ := keyProc_mem hw
  refine ⟨⟨kid, ?_⟩, h1 ▸ h2 ▸ k.up⟩
  rw [State.helperKey, hx, Option.bind_some, hk, Option.bind_some, k.core.2.2.1, show firstPass (x.keyAt X.E X.sl) w.view = some o from
    (findSome_congr fun W hW => by
      rw [(key_plan X.good X.E X.sl X.ok k.alike k.rid k.own c (takesIn_mono ((List.mem_inits _ _).1 hW))).1]).trans ho]
  rfl

theorem proc_lift (hO : ∀ z, O (.coin z) = offNode) (h : Lift X u I) (hI : Reached X.H X.E X.sl X.ω I) (sm : Small X I) (ex : Extends I I')
    {mv n y} (c : Can O (Engine.procStep X.E X.sl (fun _ _ _ _ v => v) X.ω mv n I) (y, I')) : ∃ u', Goes X u u' ∧ Lift X u' I' := by
  have C := Reached.core hI
  obtain ⟨s, B⟩ := u
  have stay (e : (y, I') = (y, I) ∨ I' = I) : ∃ u', Goes X (s, B) u' ∧ Lift X u' I' := by
    obtain rfl : I' = I := e.elim (congrArg Prod.snd) id
    exact ⟨_, .refl _, h⟩
  unfold Engine.procStep at c
  split at c
  · split at c
    · rename_i n _ w hw
      split at c
      · rename_i j ns hj hn
        obtain ⟨a, c', e⟩ := can_bind_inv c
        cases e
        obtain ⟨x, hx, k⟩ := h.batches.2 _ _ hw
        have m := sm.batches w (List.mem_of_getElem? hw)
        obtain ⟨z, g, k'⟩ := batch_lift hx k hj hn m.1 (m.2 _ hn) (C.batch _ _ hw).counted rfl
          (did_of_can hO (fun _ _ => rfl) (by simp [X.good.1]) c')
        exact ⟨_, g, { h with batches := h.batches.set k' }⟩
      · cases c; exact stay (.inr rfl)
    · cases c; exact stay (.inr rfl)
  split at c
  swap; · cases c; exact stay (.inr rfl)
  rename_i n _ w hw
  obtain ⟨x, hx, k⟩ := h.keys.2 _ _ hw
  have K := C.key w (List.mem_of_getElem? hw)
  have lt := (List.getElem?_eq_some_iff.1 hw).1
  split at c
  · rename_i j hj
    obtain ⟨a, c, e⟩ := can_bind_inv c
    have did := did_of_can hO (fun _ _ => rfl) (by simp [X.good.1]) c
    by_cases sd : (∃ m v f, mv = .send m ∧ w.keyAt X.E X.sl X.ω w.view = .sealed v f) ∧ w.halted = false
    · obtain ⟨⟨m, v, f, rfl, hc⟩, hh⟩ := sd
      have pl := (key_plan X.good X.E X.sl X.ok k.alike k.rid k.own K.counted le_rfl).1
      rw [hc, ← k.core.2.2.1] at pl
      simp only [hc, stepPlan, hh, Bool.false_eq_true, if_false, false_or] at c e
      cases c
      have g := send_goes (d := .inr ()) ⟨k.core.1 ▸ k.core.2.1 ▸ k.up, .inl (by simp [k.core.1, hj]), .inl ⟨k.rid, rfl⟩⟩ k.rid hx
        (k.core.1.trans hj) k.core.2.2.2.1 pl
      have k' : KeyLike X B w { x with made := x.core.view.length :: x.made } :=
        ⟨⟨k.alike.core, ⟨k.alike.streams.out, k.alike.streams.inn⟩⟩, k.up, k.rid, k.own, k.kid⟩
      have hb : s.born = I.born := h.born
      rw [k.core.2.1, hb] at g
      refine ⟨_, g, ?_⟩
      by_cases b : w.run ∈ I.born <;> simp only [b, if_true, if_false] at e ⊢ <;> cases e <;>
        exact { h with keys := h.keys.set k', born := rfl, idle := fun a ha e => h.idle a ha (keyProc_set hw rfl ⟨rfl, rfl⟩ e) }
    · obtain ⟨l, rfl, hl⟩ : ∃ l, I' = { I with keys := I.keys.set n a.2.1, said := l } ∧ True := by
        refine ⟨a.2.2, ?_, trivial⟩
        replace e := congrArg Prod.snd e
        dsimp only at e
        subst e
        clear did c ex stay
        split
        · next hc => rw [if_pos (.inl (by by_contra b; exact sd ⟨⟨_, _, _, rfl, hc⟩, by simpa using b⟩))]
        · split <;> rfl
        · rfl
      obtain ⟨w', e', g⟩ := ex.keys n w hw
      obtain rfl : a.2.1 = w' := Option.some.inj ((List.getElem?_set_self lt).symm.trans e')
      refine (key_lift hx k hj K.counted g (fun f v e₁ e₂ => ?_) did).elim fun z ⟨go, k'⟩ => ⟨_, go, { h with
        keys := h.keys.set k', idle := fun a ha e => h.idle a ha (keyProc_set hw rfl ⟨g.same.1, g.same.2.1⟩ e) }⟩
      cases e₁
      refine h.born ▸ (reached_born hI).said j _ w.view v ?_
      split at e₂
      · split at e₂ <;> exact e₂
      · split at e₂
        · exact e₂
        · simpa using e₂
      · exact e₂
  · rename_i i hi
    split at c
    · split at c
      · rename_i nm hd
        cases c
        have rd : Ready B X.r X.d (.inr ()) x := ⟨k.core.1 ▸ k.core.2.1 ▸ k.up,
          .inr (by by_contra A; simpa [hi] using K.settingA (by simpa using A)), .inl ⟨k.rid, rfl⟩⟩
        have hd' := k.core.2.2.2.2.2 hd.1
        refine ⟨({ s with keys := s.keys.set n (Proc.read X.ω (.inr ()) x true) }, B), .one (.step (.inr n) .deal) ?_,
          { h with keys := h.keys.set ?_, idle := fun a ha e => h.idle a ha (keyProc_set (w' := { w with dealNamed := [nm] }) hw rfl ⟨rfl, rfl⟩ e) }⟩
        · simp only [step, Links.answerWith, Links.procStep, hx, k.core.1, hi]
          rw [if_pos ⟨hd', k.core.2.2.2.1⟩]
          simp only [exec_bind, op_prepare rd]; rfl
        · obtain ⟨dn, tn, e, h1, h2⟩ := k.alike.core
          refine ⟨⟨⟨_, tn, by simp only [Proc.read, if_true, e]; rfl, by simp [h1, hd.1], h2⟩, read_true k.alike.streams true⟩, k.up, k.rid,
            fun _ => ?_, fun V _ o e => ?_⟩
          · simp only [Proc.read, if_true, k.rid, hd', and_self]
            exact ⟨fun i hi => by rw [show holderOf x.core.party = some i from hi]; rfl, fun a ha => by rw [show x.core.party = .inl a from ha]; rfl⟩
          · simp only [Engine.Proc.keyAt, Engine.Proc.keyPlan, hi, run_stop] at e; cases e
      · cases c; exact stay (.inr rfl)
    · cases c; exact stay (.inr rfl)

theorem put_at (N : Net) {B : N.Ends κ} {r a e} (r' a') : B.put r a e r' a' = if r' = r ∧ a' = a then e else B r' a' := by
  unfold Net.Ends.put
  by_cases h : r' = r
  · subst h; by_cases h' : a' = a <;> simp [h']
  · simp [h]
theorem up_put {B : Wires p L κ} {r a r' a' l k m} (h : Up B r a) : Up (B.1.put r' a' (.linked l k), m) r a := by
  obtain ⟨l', k', e⟩ := h
  have := put_at (net p L) (B := B.1) (r := r') (a := a') (e := .linked l k) r (party a)
  split at this
  · exact ⟨l, k, this⟩
  · exact ⟨l', k', this.trans e⟩
/-- One move of the ideal game. -/
theorem move_lift (hO : ∀ z, O (.coin z) = offNode) (h : Lift X u I) (hI : Reached X.H X.E X.sl X.ω I) (sm : Small X I) (sm' : Small X I')
    {mv y} (c : Can O (answer X.H X.E X.sl X.ω mv I) (y, I')) : ∃ u', Goes X u u' ∧ Lift X u' I' := by
  have ex : Extends I I' := Later.extends X.H X.E X.sl X.ω (.single ⟨mv, y, c.not_leaves⟩)
  have C := Reached.core hI
  have stay (e : I' = I) : ∃ u', Goes X u u' ∧ Lift X u' I' := ⟨_, .refl _, e ▸ h⟩
  have took (a j) : I.took a j = none := by simp [Engine.State.took, sm.takes]
  obtain ⟨s, B⟩ := u
  cases mv <;> first | exact proc_lift hO h hI sm ex c | simp only [answer, Engine.answerWith, took] at c
  case coin => cases c; exact stay rfl
  case oracle => cases c; exact stay rfl
  case round1 => cases c; exact stay rfl
  case round2 => cases c; exact stay rfl
  case round3 => cases c; exact stay rfl
  case accept => simp only [sm.nonces, List.getElem?_nil] at c; cases c; exact stay rfl
  case nonce =>
    split at c <;> cases c
    · simpa using sm'.nonces
    · exact stay rfl
  case handoff =>
    repeat' split at c
    all_goals first | (cases c; exact stay rfl) | skip
    next hr =>
      obtain ⟨_, -, c⟩ := can_bind_inv c
      cases c
      exact absurd (by simpa using (List.append_eq_nil_iff.1 sm'.spent).2) hr.1.1
  case keygen x r =>
    split at c <;> cases c
    swap; · exact stay rfl
    rename_i hx
    obtain rfl : r = X.r := sm'.keys _ (List.mem_append_right _ List.mem_cons_self)
    have lt : s.keys.length < X.cap := by have := sm'.caps.1; have := h.keys.1; simp at *; omega
    obtain ⟨l, k, e⟩ := follow_linkUp (z := X.z) (ω := X.ω) (r₀ := X.r) (d₀ := X.d) (H := X.H) (E := X.E) (sl := X.sl) X.runs
      ((party_honest X.ok x).2 hx.1) (h.idle x hx.2.1 (by simpa using hx.2.2.1)) h.started hx.2.1 lt
    refine ⟨_, ⟨_, e⟩, { h with
      keys := (h.keys.imp fun _ _ k => { k with up := up_put k.up }).snoc ⟨⟨⟨[], [], rfl, rfl, rfl⟩, ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩,
        ⟨l, k, put_self⟩, rfl, fun h => (h rfl).elim, fun V hV o e => ?_⟩
      batches := h.batches.imp fun _ _ k => { k with up := up_put k.up }
      idle := fun a ha e => ?_, started := .inr rfl, held := fun e he => up_put (h.held e he) }⟩
    · obtain rfl := List.prefix_nil.1 hV
      unfold Engine.Proc.keyAt Engine.Proc.keyPlan at e
      split at e <;> cases e
    · simp only [Engine.State.keyProc, List.find?_append, Option.or_eq_none_iff] at e
      have ne : party a ≠ party x := fun q => by
        have r (y : Role p) (hy : p.settingA = true → y.isLeft) := role_party (a := y) (by by_cases A : p.settingA = true; exacts [.inl (hy A), .inr (by simpa using A)])
        have : a = x := by rw [← r a ha, q, r x hx.2.1]
        simp [Engine.Proc.start, this] at e
      exact (put_at (net p L) ..).trans ((if_neg fun q => ne q.2).trans (h.idle a ha e.1))
  case start j r t =>
    split at c
    swap; · cases c; exact stay rfl
    split at c <;> cases c
    swap; · exact stay rfl
    rename_i o ho _
    obtain ⟨⟨kid, hk⟩, up⟩ := h.helperKey hI ho
    have lt : s.batches.length < X.cap := by have := sm'.caps.2; have := h.batches.1; simp at *; omega
    refine ⟨({ s with batches := s.batches ++ [⟨.start (.inl j) r t (o.rho, o.t), 0, 0, 0, none, some kid, 0, []⟩] }, B),
      .one (.start j r t) ?_, { h with batches := h.batches.snoc ⟨⟨⟨[], [], rfl, rfl, rfl⟩, ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩,
        up, rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩ }⟩
    simp only [step, Links.answerWith, show s.helperKey X.E X.sl j r = _ from hk, lt, if_true]
    erw [exec_bind, op_nonce]; rfl
  case join n ns =>
    cases c
    split
    swap; · exact ⟨_, .refl _, h⟩
    split
    swap; · exact ⟨_, .refl _, h⟩
    rename_i w hw hn
    obtain ⟨x, hx, k⟩ := h.batches.2 _ _ hw
    obtain ⟨dn, tn, e, h1, h2⟩ := k.alike.core
    obtain ⟨j, hj, -⟩ := hn.2
    refine ⟨({ s with batches := s.batches.set n { x with rid := some 0, dg := 0 } }, B), .one (.join n 0) ?_,
      { h with batches := h.batches.set ⟨⟨⟨dn, tn, e, h1, h2⟩, ⟨fun i hi b hb q => k.alike.streams.out i hi b hb (.inl (by simpa using q)),
        fun i hi b hb q => k.alike.streams.inn i hi b hb (.inl (by simpa using q))⟩⟩, k.up, k.nonce, by simp⟩ }⟩
    simp only [step, Links.answerWith, show s.batches[n]? = _ from hx]
    rw [if_pos ⟨k.rid.2 hn.1, j, by rw [e]; exact hj, k.nonce.symm⟩]
    rfl
  case receive i r rc =>
    split at c <;> cases c
    swap; · exact stay rfl
    rename_i hc
    obtain ⟨w, hw, hd⟩ := Option.map_eq_some_iff.1 hc.2.2.1
    obtain ⟨x, hx, k⟩ := h.keyProc hw
    obtain ⟨-, p1, p2⟩ := keyProc_mem hw
    have up : Up B r (.inr i) := p1 ▸ p2 ▸ k.up
    have no : (s.accepted.find? fun y => y.1 = i ∧ y.2.1 = r).isNone := by
      have := find_map_eq' h.accepted (fun y => y.1 = i ∧ y.2 = r)
      rw [Option.isNone_iff_eq_none.1 hc.2.2.2.1] at this
      simpa using this
    refine ⟨_, .one (.receive i r 0 0 (fun _ => []) (fun _ => []) 0) rfl, ?_⟩
    simp only [step, Links.answerWith]
    rw [if_pos ⟨hc.2.1, by rw [show s.keyProc (.inr i) r = _ from hx]; simpa [k.core.2.2.2.2] using hd, no⟩]
    simp only [exec_bind, op_tested up, if_true, op_streams (d := .inr ()) up (.inr hc.2.1) (.inl ⟨rfl, rfl⟩)]
    exact { h with
      accepted := by simpa using h.accepted
      held := fun e he => (List.mem_append.1 he).elim (h.held e) fun he => by obtain rfl := List.mem_singleton.1 he; exact up }
theorem Small.back (ex : Extends I I') (h : Small X I') : Small X I := by
  have len {k} {l l' : List (Engine.Proc p k)} (e : ∀ (n : ℕ) x, l[n]? = some x → ∃ x', l'[n]? = some x' ∧ x.Grows x') : l.length ≤ l'.length := by
    by_contra q
    obtain ⟨_, e, -⟩ := e l'.length _ (List.getElem?_eq_getElem (by omega))
    simp at e
  refine ⟨List.prefix_nil.1 (h.spent ▸ ex.spent), List.length_eq_zero_iff.1 (by have := ex.nonces.1; simpa [h.nonces] using this),
    List.prefix_nil.1 (h.takes ▸ ex.takes), ⟨(len ex.keys).trans h.caps.1, (len ex.batches).trans h.caps.2⟩, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨n, hn⟩ := List.getElem?_of_mem hw
    obtain ⟨w', e, g⟩ := ex.keys n w hn
    exact g.same.2.1 ▸ h.keys w' (List.mem_of_getElem? e)
  · obtain ⟨n, hn⟩ := List.getElem?_of_mem hw
    obtain ⟨w', e, g⟩ := ex.batches n w hn
    have := h.batches w' (List.mem_of_getElem? e)
    exact ⟨g.same.2.1 ▸ this.1, fun ns q => g.same.2.2.1 ▸ this.2 ns (g.nonces ns q)⟩
theorem lift_plays (hO : ∀ z, O (.coin z) = offNode) {l} (c : Plays O X.H X.E X.sl X.ω I l I') (h : Lift X u I)
    (hI : Reached X.H X.E X.sl X.ω I) (sm : Small X I') : ∃ u', Goes X u u' ∧ Lift X u' I' := by
  induction c generalizing u with
  | nil => exact ⟨_, .refl _, h⟩
  | cons a b ih =>
    have s₁ := sm.back (Later.extends X.H X.E X.sl X.ω b.later)
    obtain ⟨u₁, g, k⟩ := move_lift hO h hI (s₁.back (Later.extends X.H X.E X.sl X.ω (.single ⟨_, _, a.not_leaves⟩))) s₁ a
    obtain ⟨u₂, g', k'⟩ := ih k (.tail hI ⟨_, _, a.not_leaves⟩) sm
    exact ⟨u₂, g.trans g', k'⟩
/-- **A path of the ideal game is a path on real links.** -/
theorem lift_leads (hO : ∀ z, O (.coin z) = offNode) (c : Leads O X.H X.E X.sl X.ω .empty I) (sm : Small X I) :
    ∃ u, Goes X (.empty, .start) u ∧ Lift X u I :=
  let ⟨_, c⟩ := c
  lift_plays hO c ⟨⟨rfl, fun _ _ e => (by cases e)⟩, ⟨rfl, fun _ _ e => (by cases e)⟩, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, .inl rfl,
    fun _ e => (by cases e)⟩
    .refl sm
end GyreHelped.Links.Witness
