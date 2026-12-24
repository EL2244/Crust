import MoulinHelped.Witness.OnBytes.RunIdealHash
import MoulinHelped.Witness.OnBytes.RunIdealStep
import MoulinHelped.Witness.Runs.KeyTop
noncomputable section
namespace MoulinHelped.ByteMove.Run.Ideal
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Approvals MoulinHelped.Byte
open MoulinHelped.Linking (passAt)
variable {o : Oracles} {h : Bytes → Dig}

variable (o h) in
def low : Low (GameState Tri) o h where
  act := Acts o h
  core := id
  room _ := 6
  named _ _ := True
  picks := True
  ora _ _ := ⟨rfl, rfl⟩
  count _ := ⟨rfl, rfl⟩
  look s := ⟨(s.2.runs.map fun _ => .other, _), ⟨by simp, rfl, rfl⟩, by simp, rfl⟩
  start _ _ _ _ z u := ⟨z, u, rfl, rfl, le_rfl⟩
  wave _ _ _ _ _ z u := ⟨z, u, rfl, rfl, le_rfl⟩
  audit _ _ s := ⟨[], s, rfl, rfl, rfl, le_rfl⟩
  owed _ s := ⟨0, s, rfl, rfl, rfl, le_rfl⟩
  sec x _ s _ := by
    suffices ∃ y, Answers h x y ∧ Nice h (fun _ => True) x y from let ⟨y, a, b⟩ := this; ⟨y, s, ⟨a, rfl⟩, rfl, Nat.le_add_right .., le_rfl, b⟩
    cases x with
    | ask f => cases f; exacts [⟨_, rfl, trivial⟩, ⟨0, trivial, fun _ => rfl⟩, ⟨0, trivial, trivial⟩]
    | hash => exact ⟨_, rfl, rfl⟩
    | nonce => exact ⟨zeros 64, trivial, by simp [Nice, zeros]⟩
    | enc => exact ⟨some (zeros 1568, 0), trivial, _, rfl, List.length_replicate⟩
    | tag => exact ⟨zeros 32, List.length_replicate, rfl⟩
    | check => exact ⟨true, trivial, fun _ => rfl⟩
    | _ => exact ⟨default, trivial, trivial⟩
  fresh _ s old u := by
    obtain ⟨x, m⟩ : ∃ x : Fin 256, x ∉ (old.map (·.headD 0)).toFinset := by
      by_contra v; push Not at v
      have := (card_le_card (show univ ⊆ _ from fun x _ => v x)).trans (List.toFinset_card_le _)
      simp at this; omega
    exact ⟨.replicate 64 x, s, ⟨trivial, rfl⟩, rfl, rfl, le_rfl, by simp, fun v => m (List.mem_toFinset.2 (List.mem_map.2 ⟨_, v, rfl⟩))⟩
def lapOf (S : Script o) (ν : Sit → Bytes) (ct : Sit → Sit → Bytes) (parts : List Bytes) (c : Sit → ℕ) : Lap :=
  ⟨S.t, S.B, ν, ct, parts, S.f, c, passAt S.t + S.N, S.t.attempts ≠ 0, S.key, fun n => S.t.attempts = 0 ∧ n + 1 = passAt S.t + S.N, S.Pos⟩
theorem after_lap {S : Script o} {ν ct parts c n D j A z y z'} (b : S.After n D j A z y z') : (lapOf S ν ct parts c).After n D j A z y z' := by
  unfold Script.After at b; unfold Lap.After lapOf; convert b
theorem lap_fit (S : Script o) {ν ct parts c} (r : ∀ n, S.r n = (lapOf S ν ct parts c).got h n)
    (task : S.t = .keygen 0 ∨ ∃ key, key.committee = 0 ∧ S.t = .batch univ key 4) (long : passAt S.t + S.N < S.t.rounds.length + S.t.attempts)
    (nonce : ∀ i, (ν i).length = 64) (apart : Injective c) (ends : S.t.attempts ≠ 0 → passAt S.t + S.N = 19) :
    (lapOf S ν ct parts c).Fit (low o h) :=
  ⟨task, long, nonce, apart, fun n u D j hj A l ⟨w, s⟩ P wt e _ => by
    have sh : l.fast = false := wt.2.2.2.2.2.2.2.2
    rw [← r]; show ∃ y s', l.runBelow.elim _ _ ∧ _
    rw [e]; rcases e' : A j with c | c
    · obtain ⟨y, z, a, b⟩ := step_early P hj e'; exact ⟨y, z, ⟨_, a⟩, ⟨le_rfl, le_rfl⟩, after_lap b⟩
    · obtain ⟨y, z, a, b⟩ := step_late P hj u e'
      exact ⟨y, z, by simp only [Sum.elim_inr, sh, Bool.false_eq_true, if_false]; exact a, ⟨le_rfl, le_rfl⟩, after_lap b⟩, fun _ _ _ _ P => P.next, fun t => ⟨ends t, t⟩⟩

variable (rid : Dig) (R : Lap) (mk : Bool) (r₀ : Report) (inp : Fin 256 → Bytes) (pk : Sit → Bytes) (len : ℕ)
def Known (x : Bytes) : Prop := x = inp (code rid x)
structure Gate (n : ℕ) (D : Finset Sit) (d : Hosts Tri) (w : Wires Tri) : Prop where
  seen : ∀ x ∈ d.seen, Known rid inp x
  traces : ∀ j, ∃ τ ∈ d.traces[R.c j]?, τ.live ∧ τ.party = j ∧ τ.parts = R.parts ∧ τ.n = lvl n D j ∧
    (τ.n ≠ 0 → τ.digest = dgOf R.t R.ν R.B (table rid) R.parts τ.n) ∧ τ.makes = mk ∧ τ.joins = mk ∧ τ.new = r₀.committee ∧ τ.r.name = if mk then [] else r₀.name
  quiet : d.approved = [] ∧ d.opened = [] ∧ d.committees = [(0, r₀.committee)]
  disk : ∀ e ∈ d.disk, e.2 = r₀ ∧ (mk → lvl n D e.1 = 31)
  full : ∀ j, (mk → lvl n D j = 31) → (j, r₀) ∈ d.disk ∧ ∃ x ∈ w.stored, x.1 = j
  recs : ∀ x ∈ w.stored, x.2.1 = r₀.name ∧ x.2.2.1 = R.key
  wire : w.pk = pk ∧ w.committees = [(0, rosterOf pk, r₀.committee)] ∧ w.links.length = len ∧ d.traces.length = len
def Here (n : ℕ) (D : Finset Sit) : Prop := ∃ d w z, Reach kit o (table rid) (d, w, z) ∧ R.Mid (low o (table rid)) n D w z ∧ Gate rid R mk r₀ inp pk len n D d w
variable {rid R mk r₀ inp pk len}
theorem first_common (F : R.Fit (low o h)) : pieces (.replicate ((R.common 0).length / 64) 64) (R.common 0) = (univ.sort (· ≤ ·)).map R.ν := by
  have e : R.common 0 = ((univ.sort (· ≤ ·)).map R.ν).flatten := by
    have o : R.t.partyList ++ R.t.receiverList = univ.sort (· ≤ ·) := by
      rcases F.task with t | ⟨key, -, t⟩ <;> simp [t, Task.partyList, Task.receiverList, Task.parties, Task.receivers, Witness.trio_on_zero]
    rcases F.task with t | ⟨key, -, t⟩ <;> simp only [Lap.common, commonOf, at', ← o, t] <;> simp [Task.rounds, List.flatMap_def]
  have l : (univ.sort (· ≤ ·) : List Sit).length = 3 := by simp [Witness.trio]
  have : (R.common 0).length / 64 = 3 := by
    rw [e, List.length_flatten, List.map_map, show List.length ∘ R.ν = fun _ => 64 from funext F.nonce]; simp [l]
  rw [this, e]
  exact pieces_flatten _ _ (by rw [List.forall₂_map_right_iff, ← l, ← List.map_const', List.forall₂_map_left_iff]; simp [F.nonce])
theorem here_step (ok : kit.Ok) (W : Replies) (F : R.Fit (low o (table rid))) (st : ∀ n, R.st n ↔ mk ∧ n = 30) (hN : mk → R.N = 31) (k0 : r₀.rho = R.key.rho ∧ r₀.t = R.key.t ∧ r₀.origin = [])
    (nm : mk → r₀.name = dgOf R.t R.ν R.B (table rid) R.parts 31) (i1 : Known rid inp (encode (label "rid" :: (R.parts ++ (univ.sort (· ≤ ·)).map R.ν))))
    (i2 : ∀ n < R.N, Known rid inp (encode [label "view", dgOf R.t R.ν R.B (table rid) R.parts n, R.common n]))
    (i3 : Known rid inp (keyIn o (table rid) r₀) ∧ Known rid inp (imageIn o r₀)) {n D j} (u : n < R.N) (hj : j ∉ D)
    (H : Here (o := o) rid R mk r₀ inp pk len n D) : Here (o := o) rid R mk r₀ inp pk len n (insert j D) := by
  obtain ⟨d, w, z, r, m, g⟩ := H
  obtain ⟨y, w', z', l, l', mv, m', -, e1, e2, hl, e3, -, -, e4, e5⟩ := m.step' W F u hj
  obtain ⟨τ, hτ, lv, t1, t2, t3, t4, t5, t6, t7, t8⟩ := g.traces j
  rw [lvl_out hj] at t3
  have sto : τ.stores ↔ mk ∧ n = 30 := by cases mk <;> simp [Trace.stores, t5, t6, t3]
  have free : τ.stores → d.read kit (kit.host τ.party) τ.new = none := fun s => List.find?_eq_none.2 fun e me v => by
    have := (g.disk e me).2 (sto.1 s).1
    rw [show e.1 = j from (of_decide_eq_true v).1.trans t1, lvl_out hj] at this; have := (sto.1 s).2; omega
  obtain ⟨_, d', _, t, rfl, ed, rfl⟩ := Wit.Pass.can (p := Approvals.act kit (R.move n j)) (d := d) (z := (w, z)) (Φ := fun a d' z₁ => a = some y ∧
    d' = Wit.Pass.Held.replied o (table rid) d (R.c j) τ _ _ (τ.stores ∧ ∃ b ∈ some y, 1 < b.length) ∧ z₁ = (w', z'))
    fun v => (Wit.Pass.respond_iff hτ lv free).1 v _ _ mv ⟨rfl, rfl, rfl⟩
  have lt := (List.getElem?_eq_some_iff.1 hτ).1
  have dg : (τ.next (table rid) (R.common n) (privateOf R.t (at' R.t n) (R.B n) R.ct j)).digest = dgOf R.t R.ν R.B (table rid) R.parts (n + 1) := by
    by_cases n0 : n = 0
    · subst n0; simp only [Trace.next, t3, if_true, first_common F, t2]; rfl
    · simp only [Trace.next, t3, if_neg n0, t4 (t3 ▸ n0)]; rfl
  have ins : ∀ x ∈ τ.inputs (table rid) (R.common n) ++ d.seen, Known rid inp x := fun x m => (List.mem_append.1 m).elim (fun m => by
    have := i2 n u
    by_cases n0 : n = 0
    · subst n0; simp only [Trace.inputs, t3, if_true, first_common F, t2, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl; exacts [this, i1]
    · simp only [Trace.inputs, t3, if_neg n0, t4 (t3 ▸ n0), List.mem_singleton] at m; exact m ▸ this) (g.seen x)
  have tr (i) : ∃ τ' ∈ (d.traces.set (R.c j) (τ.next (table rid) (R.common n) (privateOf R.t (at' R.t n) (R.B n) R.ct j)))[R.c i]?, τ'.live ∧ τ'.party = i ∧
      τ'.parts = R.parts ∧ τ'.n = lvl n (insert j D) i ∧ (τ'.n ≠ 0 → τ'.digest = dgOf R.t R.ν R.B (table rid) R.parts τ'.n) ∧ τ'.makes = mk ∧
      τ'.joins = mk ∧ τ'.new = r₀.committee ∧ τ'.r.name = if mk then [] else r₀.name := by
    by_cases e : i = j
    · subst e
      refine ⟨_, List.getElem?_set_self lt, lv, t1, t2, by rw [lvl_self, ← t3]; rfl, fun _ => dg.trans (by rw [← t3]; rfl), t5, t6, t7, ?_⟩
      rw [← t8]; simp only [Trace.next]; split_ifs <;> rfl
    · rw [List.getElem?_set_ne (F.apart.ne (Ne.symm e)), lvl_other e]; exact g.traces i
  have wire : w'.pk = pk ∧ w'.committees = [(0, rosterOf pk, r₀.committee)] ∧ w'.links.length = len :=
    ⟨e1.trans g.wire.1, e2.trans g.wire.2.1, by rw [e3, List.length_set, g.wire.2.2.1]⟩
  have old {i} (e : mk → lvl n D i = 31) : mk → lvl n (insert j D) i = 31 := fun a => by
    have := e a; by_cases e' : i = j
    · subst e'; rw [lvl_out hj] at this; have := hN a; omega
    · rwa [lvl_other e']
  refine ⟨d', w', z', r.step (x := .inr (R.move n j)) (z' := (d', w', z')) t, m', ?_⟩
  by_cases s : mk ∧ n = 30
  · have rc := (st n).2 s
    rw [if_pos rc] at e4
    obtain ⟨ny, key, pb, k1, k2⟩ := stored_key ok r (clean g.seen) hτ (t5.trans s.1) (sto.2 s) mv (e5 rc).1
    obtain rfl : key = R.key := by have := pb.symm.trans (e5 rc).2; simp at this; exact this.2
    rw [Wit.Pass.Held.replied, if_pos (by simp [sto, s, ny])] at ed
    generalize hτ' : τ.next (table rid) (R.common n) (privateOf R.t (at' R.t n) (R.B n) R.ct j) = τ' at *
    have nn : τ'.r.name = τ.r.name := by rw [← hτ']; simp only [Trace.next]; split_ifs <;> rfl
    have er : (⟨τ.new, τ'.digest, τ'.r.rho, τ'.r.t, τ'.r.name⟩ : Report) = r₀ := by
      rw [k1, k2, dg, t7, s.2, ← nm s.1, ← k0.1, ← k0.2.1, nn, t8, if_pos s.1, ← k0.2.2]
    rw [er, t1] at ed; subst ed
    have lj : lvl n (insert j D) j = 31 := by rw [lvl_self, s.2]
    refine ⟨fun x m => ?_, tr, g.quiet, fun e m => ?_, fun i a => ?_, fun x m => ?_, wire.1, wire.2.1, wire.2.2, by simp [Hosts.saw, g.wire.2.2.2]⟩
    · simp only [Hosts.saw, List.cons_append, List.nil_append, List.mem_cons] at m
      rcases m with rfl | rfl | m
      · simpa only [keyIn, k1, k2, k0.1, k0.2.1] using i3.1
      · simpa only [imageIn, k1, k2, k0.1, k0.2.1] using i3.2
      · exact ins x m
    · rcases List.mem_cons.1 m with rfl | m
      exacts [⟨rfl, fun _ => lj⟩, ⟨(g.disk e m).1, old (g.disk e m).2⟩]
    · by_cases e' : i = j
      · subst e'; exact ⟨List.mem_cons_self, (i, _, _, _), by rw [e4]; exact List.mem_cons_self, rfl⟩
      · obtain ⟨b, x, c, c'⟩ := g.full i fun b => lvl_other e' ▸ a b
        exact ⟨List.mem_cons_of_mem _ b, x, e4 ▸ List.mem_cons_of_mem _ c, c'⟩
    · rw [e4] at m; rcases List.mem_cons.1 m with rfl | m
      exacts [⟨by rw [nm s.1, s.2], rfl⟩, g.recs x m]
  · rw [if_neg (mt (st n).1 s), List.nil_append] at e4
    rw [Wit.Pass.Held.replied, if_neg (by simp [sto, s])] at ed; subst ed
    refine ⟨ins, tr, g.quiet, fun e m => ⟨(g.disk e m).1, old (g.disk e m).2⟩, fun i a => e4 ▸ g.full i fun b => ?_, e4 ▸ g.recs,
      wire.1, wire.2.1, wire.2.2, by simp [g.wire.2.2.2]⟩
    have := a b; by_cases e' : i = j
    · subst e'; rw [lvl_self] at this; exact (s ⟨b, by omega⟩).elim
    · rwa [lvl_other e'] at this
end MoulinHelped.ByteMove.Run.Ideal
