import GyreHelped.Links.Witness.PlayLike
/-! # The steps of processes, lifted from the ideal game to real links -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open GyreHelped.Engine.Witness (offNode Can Fix)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ}

/-- All that the lifted path fixes: the seeds, the ideal table, the run and the dealing of the batches, and the game's
parameters. -/
structure Stage (p : Setup) (L : Layer.LockField) (κ : Capsule Key) (S : ℕ) where
  (z : Seeds p L κ S) (ω : Table p L) (r : Run p) (d : Dealing p) (cap : ℕ) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)
  (ok : p.Ok) (good : p.Ch = ∅ ∧ p.Cs = ∅) (runs : 0 < S)
variable (X : Stage p L κ S)
/-- Some moves lead from the first state to the second. -/
def Goes (u u' : Both p L κ) : Prop := ∃ l, follow (flat X.z X.ω X.r X.d) X.cap X.H X.E X.sl l u = u'
variable {X} {u u' u'' : Both p L κ}
theorem Goes.refl (u) : Goes X u u := ⟨[], rfl⟩
theorem Goes.trans (h : Goes X u u') (h' : Goes X u' u'') : Goes X u u'' := by
  obtain ⟨l, rfl⟩ := h; obtain ⟨l', rfl⟩ := h'; exact ⟨l ++ l', List.foldl_append⟩
theorem Goes.one (mv) (h : (step (flat X.z X.ω X.r X.d) X.cap X.H X.E X.sl mv u).2 = u') : Goes X u u' := ⟨[mv], h⟩
variable {s : State p L} {B : Wires p L κ} {n : ℕ} {j : Fin p.M}

theorem batch_goes {x y : Proc p L p.κ} {v} (st) (hx : s.batches[n]? = some x) (hj : x.core.party = .inl j) (hr : x.rid = some v)
    {c} (hc : x.signAt X.E x.core.view = c) (h : ∀ echo sent, Gives X.z X.ω X.r X.d B (stepProc (fun _ => True) (.inl n) j .next echo sent [] c st x) y) :
    Goes X (s, B) ({ s with batches := s.batches.set n y }, B) := by
  refine .one (.step (.inl n) st) ?_
  simp only [step, answerWith, procStep, hx, hj, hr, exec_map, hc]
  obtain ⟨o, e⟩ := h _ _
  rw [e]
theorem key_goes {x y : Proc p L 1} (st) (hx : s.keys[n]? = some x) (hj : x.core.party = .inl j)
    {c} (hc : x.keyAt X.E X.sl x.core.view = c) (hs : st ≠ .send) (hl : st = .echo → ∃ f, c = .echo f ∧ ∀ o, f ≠ .pass o)
    (h : ∀ echo sent, Gives X.z X.ω X.r X.d B (stepProc (fun _ => True) (.inr n) j .keyNext echo sent [] c st x) y) :
    Goes X (s, B) ({ s with keys := s.keys.set n y }, B) := by
  refine .one (.step (.inr n) st) ?_
  simp only [step, answerWith, procStep, hx, hj, hc]
  cases st
  case send => exact (hs rfl).elim
  case echo =>
    obtain ⟨f, rfl, hf⟩ := hl rfl
    cases f <;> first | exact (hf _ rfl).elim | (obtain ⟨o, e⟩ := h _ _; dsimp only; rw [exec_map, e])
  all_goals obtain ⟨o, e⟩ := h _ _; dsimp only; rw [exec_map, e]
theorem send_goes {x : Proc p L 1} {d v f} (h : Ready B X.r X.d d x) (hr : x.rid = none) (hx : s.keys[n]? = some x)
    (hj : x.core.party = .inl j) (hh : x.core.halted = false) (hc : x.keyAt X.E X.sl x.core.view = .sealed v f) :
    Goes X (s, B) ({ s with
      keys := s.keys.set n { x with made := x.core.view.length :: x.made }
      born := if x.core.run ∈ s.born then s.born else s.born ++ [x.core.run] }, B) := by
  refine .one (.step (.inr n) .send) ?_
  simp only [step, answerWith, procStep, hx, hj, hc]
  obtain ⟨o, e⟩ := gives_send (z := X.z) (ω := X.ω) (n := .inr n) (node := .keyNext) (v := v) (f := f) h hj hh hr
  rw [exec_map, e]
  by_cases b : x.core.run ∈ s.born <;> simp [b, hh]
theorem last_goes {x : Proc p L 1} {d o} (h : Ready B X.r X.d d x) (hx : s.keys[n]? = some x) (hj : x.core.party = .inl j)
    (hh : x.core.halted = false) (hc : x.keyAt X.E X.sl x.core.view = .echo (.pass o)) :
    Goes X (s, B) ({ s with keys := s.keys.set n { x with kid := some 0, made := x.core.view.length :: x.made } }, B) := by
  refine .one (.step (.inr n) .echo) ?_
  simp only [step, answerWith, procStep, hx, hj, hc]
  rw [if_neg (by simp [hh])]
  obtain ⟨o', e⟩ := gives_echo (z := X.z) (ω := X.ω) (x := { x with kid := some 0 }) (n := .inr n) (node := .keyNext)
    (echo := .kid x.core.run 0) (f := (.pass o : Plan 1 Fq (KeyOut p L X.sl))) ⟨h.up, h.role, h.deal⟩ hj hh
  simp only [exec_bind, op_hash]
  erw [op_signal, e, exec_eachOf (v := fun b => match b with | .inl _ => o'.2 b | .inr _ => 0) fun b => ?_]
  · rfl
  · cases b with
    | inl _ => rfl
    | inr _ => dsimp only; split; exacts [rfl, op_tag ..]

variable (X)
/-- A batch process beside its ideal process. -/
structure BatchLike (B : Wires p L κ) (w : Engine.Proc p p.κ) (x : Proc p L p.κ) : Prop where
  alike : Alike X.ω X.d w x
  up : Up B w.run w.party
  nonce : x.nonce = 0
  rid : x.rid = none ↔ w.nonces = none
/-- A process of key generation beside its ideal process. -/
structure KeyLike (B : Wires p L κ) (w : Engine.Proc p 1) (x : Proc p L 1) : Prop where
  alike : Alike X.ω (.inr ()) w x
  up : Up B w.run w.party
  rid : x.rid = none
  own : x.core.dealNamed ≠ [] → (∀ i ∈ holderOf x.core.party, x.key = X.ω.key x.core.run i) ∧
    ∀ a, x.core.party = .inl a → x.blind = X.ω.blind x.core.run a
  kid : ∀ V, V <+: w.view → ∀ o, w.keyAt X.E X.sl X.ω V = .pass o → x.kid.isSome
variable {X}
theorem more_true {k} {x : Proc p L k} {d} (h : TrueStreams X.ω x d) (i) : TrueStreams X.ω (Proc.more x i) d := ⟨h.out, h.inn⟩

/-- A step of a batch process. -/
theorem batch_lift {w w' : Engine.Proc p p.κ} {x mk said ns} (hx : s.batches[n]? = some x) (h : BatchLike X B w x)
    (hj : w.party = .inl j) (hn : w.nonces = some ns) (hr : w.run = X.r) (hd : X.d = .inl (w.task, ns)) (c : Engine.Counted w)
    (hm : mk.sealOf = none) (did : Did mk j said w (w.signAt X.E X.ω w.view) w') :
    ∃ y, Goes X (s, B) ({ s with batches := s.batches.set n y }, B) ∧ BatchLike X B w' y := by
  obtain ⟨⟨⟨dn, tn, e, h1, h2⟩, ht⟩, up, hν, hrid⟩ := h
  obtain ⟨_, key, blind, ν, rid, kid, dg, made⟩ := x
  dsimp only at e hν hrid; subst e
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 (mt hrid.1 (by simp [hn]))
  have pl (made) := sign_plan X.good X.E (key := key) (blind := blind) (ν := ν) (rid := some v) (kid := kid) (dg := dg) (made := made)
    ⟨(hd ▸ ht).out, (hd ▸ ht).inn⟩ h1 h2 hn (by simp [hj]) c
  have rd (made) : Ready B X.r X.d X.d (⟨swap w dn tn, key, blind, ν, some v, kid, dg, made⟩ : Proc p L p.κ) :=
    ⟨up, .inl (by simp [hj]), .inr ⟨by simp, hr, rfl⟩⟩
  have ne : (some v = none ↔ w.nonces = none) := by simp [hn]
  generalize w.signAt X.E X.ω w.view = c at did pl
  cases did with
  | same _ b =>
    refine ⟨_, ?_, ⟨⟨dn, tn, rfl, h1, h2⟩, ht⟩, up, hν, ne⟩
    rw [show s.batches.set n _ = s.batches by obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 hx; rw [← e]; simp]
    exact .refl _
  | deal a b f nm hh =>
    exact ⟨_, batch_goes .deal hx hj rfl (pl _) fun _ _ => gives_deal (rd _) hj rfl,
      ⟨⟨_, _, rfl, by simp [Proc.read, h1], h2⟩, ⟨(read_true ht true).out, (read_true ht true).inn⟩⟩, up, hν, ne⟩
  | take f nm got hh =>
    exact ⟨_, batch_goes (.take got) hx hj rfl (pl _) fun _ _ => gives_take (rd _) hj rfl got,
      ⟨⟨_, _, rfl, h1, by simp [Proc.read, h2]⟩, ⟨(read_true ht false).out, (read_true ht false).inn⟩⟩, up, hν, ne⟩
  | shown u f o hh e =>
    exact ⟨_, batch_goes (.shown o) hx hj rfl (pl _) fun _ _ => gives_shown (rd _) hj rfl e,
      ⟨⟨_, _, rfl, h1, h2⟩, more_true ht _⟩, up, hν, ne⟩
  | pass f hh =>
    have a := batch_goes .echo hx hj rfl (pl _) fun _ _ => gives_echo (rd _) hj rfl
    have b := batch_goes (s := { s with batches := s.batches.set n _ }) (.pass 0)
      (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1) hj rfl (pl (w.view.length :: made))
      fun _ _ => gives_pass (rd _) hj rfl List.mem_cons_self
    rw [List.set_set] at b
    exact ⟨_, a.trans b, ⟨⟨_, _, rfl, h1, h2⟩, ⟨ht.out, ht.inn⟩⟩, up, hν, ne⟩
  | lists u f Ls hh e =>
    exact ⟨_, batch_goes (.lists Ls) hx hj rfl (pl _) fun _ _ => gives_lists (rd _) hj rfl e,
      ⟨⟨_, _, rfl, h1, h2⟩, more_true ht _⟩, up, hν, ne⟩
  | toss t f hh =>
    exact ⟨_, batch_goes .toss hx hj rfl (pl _) fun _ _ => gives_toss (rd _) hj rfl, ⟨⟨_, _, rfl, h1, h2⟩, more_true ht _⟩, up, hν, ne⟩
  | sealed u f Ls g hh e e' => cases hm.symm.trans e'

theorem pass_echoed {w : Engine.Proc p 1} {V i o} (h : w.keyAt X.E X.sl X.ω (V ++ [i]) = .pass o) : i = .echoed := by
  have hn := Luck.near_key X.E X.sl X.ω w (V ++ [i])
  rw [h] at hn
  obtain ⟨W, e⟩ := Luck.nearOf_one hn
  simpa using (List.append_inj' e rfl).2
theorem kid_more {w w' : Engine.Proc p 1} {K : Prop} (c : Engine.Counted w) (g : Engine.Proc.Grows w w') {i}
    (hv : w'.view = w.view ++ [i]) (old : ∀ V, V <+: w.view → ∀ o, w.keyAt X.E X.sl X.ω V = .pass o → K)
    (new : i = .echoed → ∀ o, w.keyAt X.E X.sl X.ω w.view = .echo (.pass o) → K) (hc : ∃ f, i = .echoed → w.keyAt X.E X.sl X.ω w.view = .echo f) :
    ∀ V, V <+: w'.view → ∀ o, w'.keyAt X.E X.sl X.ω V = .pass o → K := fun V hV o e => by
  rw [hv] at hV
  rcases List.prefix_concat_iff.1 hV with rfl | hV
  · obtain rfl := pass_echoed e
    obtain ⟨f, hf⟩ := hc
    rw [keyAt_snoc, keyAt_stable X.E X.sl X.ω g c le_rfl, hf rfl] at e
    exact new rfl o (by rw [hf rfl]; exact congrArg _ e)
  · exact old V hV o (keyAt_stable X.E X.sl X.ω g c (takesIn_mono hV) ▸ e)
/-- A step of a helper's process of key generation. -/
theorem key_lift {w w' : Engine.Proc p 1} {x mk said} (hx : s.keys[n]? = some x) (h : KeyLike X B w x) (hj : w.party = .inl j)
    (c : Engine.Counted w) (g : Engine.Proc.Grows w w') (hb : ∀ f v, mk.sealOf = some f → (j, f w.view v) ∈ said → w.run ∈ s.born)
    (did : Did mk j said w (w.keyAt X.E X.sl X.ω w.view) w') :
    ∃ y, Goes X (s, B) ({ s with keys := s.keys.set n y }, B) ∧ KeyLike X B w' y := by
  have pl := (key_plan X.good X.E X.sl X.ok h.alike h.rid h.own c le_rfl).1
  obtain ⟨⟨⟨dn, tn, e, h1, h2⟩, ht⟩, up, hr, own, hk⟩ := h
  obtain ⟨_, key, blind, ν, rid, kid, dg, made⟩ := x
  dsimp only at e hr; subst e hr
  have rd (kid made) : Ready B X.r X.d (.inr ()) (⟨swap w dn tn, key, blind, ν, none, kid, dg, made⟩ : Proc p L 1) :=
    ⟨up, .inl (by simp [hj]), .inl ⟨rfl, rfl⟩⟩
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have km {K : Prop} {i} (hv : w'.view = w.view ++ [i]) (hi : i ≠ .echoed) (old : ∀ V, V <+: w.view → ∀ o, w.keyAt X.E X.sl X.ω V = .pass o → K) :=
    kid_more c g hv old (fun e => (hi e).elim) ⟨.stop, fun e => (hi e).elim⟩
  generalize hc : w.keyAt X.E X.sl X.ω w.view = c₀ at did pl
  cases did with
  | same _ b =>
    refine ⟨_, ?_, ⟨⟨dn, tn, rfl, h1, h2⟩, ht⟩, up, rfl, own, fun V hV o e => hk V hV o (keyAt_stable X.E X.sl X.ω g c (takesIn_mono hV) ▸ e)⟩
    rw [show s.keys.set n _ = s.keys by obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 hx; rw [← e]; simp]
    exact .refl _
  | deal a b f nm hh =>
    refine ⟨_, key_goes .deal hx hj pl (by simp) (by simp) fun _ _ => gives_deal (rd _ _) hj rfl,
      ⟨⟨_, _, rfl, by simp [Proc.read, h1], h2⟩, ⟨(read_true ht true).out, (read_true ht true).inn⟩⟩, up, rfl, fun _ => ?_,
      km rfl (by simp) hk⟩
    by_cases e : dn = []
    · simp only [Proc.more, Proc.read, e, if_true, and_self]
      exact ⟨fun i hi => by rw [show holderOf w.party = some i from hi]; rfl, fun a ha => by rw [show w.party = .inl a from ha]; rfl⟩
    · simpa only [Proc.more, Proc.read, e, if_true, and_false, if_false] using own e
  | take f nm got hh =>
    exact ⟨_, key_goes (.take got) hx hj pl (by simp) (by simp) fun _ _ => gives_take (rd _ _) hj rfl got,
      ⟨⟨_, _, rfl, h1, by simp [Proc.read, h2]⟩, ⟨(read_true ht false).out, (read_true ht false).inn⟩⟩, up, rfl, own, km rfl (by simp) hk⟩
  | shown u f o hh e =>
    exact ⟨_, key_goes (.shown o) hx hj pl (by simp) (by simp) fun _ _ => gives_shown (rd _ _) hj rfl e,
      ⟨⟨_, _, rfl, h1, h2⟩, more_true ht _⟩, up, rfl, own, km rfl (by simp) hk⟩
  | pass f hh =>
    obtain ⟨kid', a, k1, k2⟩ : ∃ kid', Goes X (s, B) ({ s with keys := (s.keys.set n
        ⟨swap w dn tn, key, blind, ν, none, kid', dg, w.view.length :: made⟩) }, B) ∧ (kid.isSome → kid'.isSome) ∧
        ∀ o, f = .pass o → kid'.isSome := by
      by_cases l : ∃ o, f = .pass o
      · obtain ⟨o, rfl⟩ := l
        exact ⟨some 0, last_goes (rd _ _) hx hj rfl pl, fun _ => rfl, fun _ _ => rfl⟩
      · exact ⟨kid, key_goes .echo hx hj pl (by simp) (fun _ => ⟨f, rfl, fun o e => l ⟨o, e⟩⟩) fun _ _ => gives_echo (rd _ _) hj rfl,
          id, fun o e => (l ⟨o, e⟩).elim⟩
    have b := key_goes (s := { s with keys := s.keys.set n _ }) (.pass 0) (List.getElem?_set_self lt) hj
      (x := ⟨swap w dn tn, key, blind, ν, none, kid', dg, w.view.length :: made⟩) pl (by simp) (by simp)
      fun _ _ => gives_pass (rd _ _) hj rfl List.mem_cons_self
    rw [List.set_set] at b
    exact ⟨_, a.trans b, ⟨⟨_, _, rfl, h1, h2⟩, ⟨ht.out, ht.inn⟩⟩, up, rfl, own, kid_more c g rfl (fun V hV o e => k1 (hk V hV o e))
      (fun _ o e => k2 o (Plan.echo.inj (hc.symm.trans e))) ⟨f, fun _ => hc⟩⟩
  | lists u f Ls hh e =>
    exact ⟨_, key_goes (.lists Ls) hx hj pl (by simp) (by simp) fun _ _ => gives_lists (rd _ _) hj rfl e,
      ⟨⟨_, _, rfl, h1, h2⟩, more_true ht _⟩, up, rfl, own, km rfl (by simp) hk⟩
  | toss t f hh =>
    exact ⟨_, key_goes .toss hx hj pl (by simp) (by simp) fun _ _ => gives_toss (rd _ _) hj rfl,
      ⟨⟨_, _, rfl, h1, h2⟩, more_true ht _⟩, up, rfl, own, km rfl (by simp) hk⟩
  | sealed u f Ls g' hh e e₁ e₂ =>
    have a := send_goes (rd kid made) rfl hx hj rfl pl
    rw [if_pos (hb _ _ e₁ e₂)] at a
    have b := key_goes (s := { s with keys := s.keys.set n _ }) (.sealed Ls 0) (List.getElem?_set_self lt) hj
      (x := ⟨swap w dn tn, key, blind, ν, none, kid, dg, w.view.length :: made⟩) pl (by simp) (by simp)
      fun _ _ => gives_sealed (rd _ _) hj rfl rfl List.mem_cons_self e
    rw [List.set_set] at b
    exact ⟨_, a.trans b, ⟨⟨_, _, rfl, h1, h2⟩, ⟨ht.out, ht.inn⟩⟩, up, rfl, own, km rfl (by simp) hk⟩
end GyreHelped.Links.Witness
