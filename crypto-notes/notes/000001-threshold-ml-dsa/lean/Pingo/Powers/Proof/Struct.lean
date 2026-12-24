import Pingo.Powers.Proof.Defs
import Pingo.Powers.Proof.Basic
/-! The structure of the middle games off collisions (Lemma C2 (a)). -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}
variable {T T' : Tb G} {x x' : G.Name} {L L' : G.Lay} {v v' : G.View} {s : Mid G} {i i' : G.Party} {ν ν' : G.Nonce}
  {h h' : Entry G} {r : ℕ} {j : Fin G.T}

theorem opens_spec (e : opens i ν x = some (L, j)) : ∃ list, G.parse x = some (L, list) ∧ L.S j = i ∧ list j = ν := by
  unfold Setting.opens at e
  obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
  split_ifs at e with h
  obtain ⟨rfl, rfl⟩ : y.1 = L ∧ h.choose = j := by simpa using e
  exact ⟨y.2, hy, h.choose_spec⟩

theorem opens_same (e : opens i ν x = some (L, j)) (e' : opens i' ν' x = some (L', j)) : i = i' ∧ ν = ν' := by
  obtain ⟨l, h1, rfl, rfl⟩ := opens_spec e
  obtain ⟨l', h2, rfl, rfl⟩ := opens_spec e'
  rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩

theorem cut_pid (v : G.View) (r : ℕ) : (cut v r).pid = v.pid := rfl
theorem cut_len (hr : r ≤ v.len) : (cut v r).len = r := by simp only [cut, View.len, List.length_take] at *; omega
theorem cut_self (v : G.View) : cut v v.len = v := by simp [cut, View.len]
theorem cut_seen (v : G.View) (r : ℕ) : (cut v r).seen = v.seen.take r := by simp [cut, View.seen, List.map_take]
theorem cut_cut {r' : ℕ} (hr : r' ≤ r) : cut (cut v r) r' = cut v r' := by simp [cut, List.take_take, min_eq_left hr]
theorem digest_cut {r' : ℕ} (hr : r' ≤ r) : (cut v r).digest r' = v.digest r' := by
  cases r' with
  | zero => rfl
  | succ k => simp only [View.digest, cut]; rw [List.getElem?_take_of_lt (by omega)]
theorem cut_now (hr : r ≤ v.len) : (cut v r).now = v.digest r := by rw [View.now, cut_len hr, digest_cut le_rfl]
theorem cut_ge (hr : v.len ≤ r) : cut v r = v := by simp [cut, List.take_of_length_le hr]
theorem snoc_len (v : G.View) (m c g) : (v.snoc m c g).len = v.len + 1 := by simp [View.snoc, View.len]
theorem snoc_now (v : G.View) (m c g) : (v.snoc m c g).now = g := by
  rw [View.now, snoc_len]; simp [View.digest, View.snoc, View.len]
theorem snoc_seen (v : G.View) (m c g) : (v.snoc m c g).seen = v.seen ++ [(m, c)] := by simp [View.snoc, View.seen]
theorem cut_snoc (hr : r ≤ v.len) (m c g) : cut (v.snoc m c g) r = cut v r := by
  simp only [cut, View.snoc]; rw [List.take_append_of_le_length hr]
theorem cut_zero (v : G.View) : cut v 0 = ⟨v.pid, []⟩ := rfl
theorem eq_of_len_zero (e : v.len = 0) : v = ⟨v.pid, []⟩ := by rw [← cut_zero, ← e, cut_self]
theorem reply_snoc (w : G.Seen) (m : G.Msg) (c : G.Coins) : reply (w ++ [(m, c)]) (w.length + 1) = m := by simp [reply]
theorem seen_length (v : G.View) : v.seen.length = v.len := by simp [View.seen, View.len]

theorem Chain.parse (c : Chain T x L v) : ∃ list, G.parse x = some (L, list) := by
  induction c with
  | base h _ => exact ⟨_, h⟩
  | step _ _ _ _ ih => exact ih
theorem Chain.name (c : Chain T x L v) : T (.name x) = some v.pid := by
  induction c with
  | base _ h => exact h
  | step _ _ _ _ ih => exact ih
theorem Chain.len_le (c : Chain T x L v) : v.len ≤ 31 := by
  cases c with
  | base => exact Nat.zero_le _
  | step _ h => rw [snoc_len]; exact h
theorem Chain.kept (c : Chain T x L v) : Kept L v.seen := by
  induction c with
  | base => intro r h1 h2; simp [View.seen] at h2; omega
  | step _ _ _ _ ih =>
    intro r h1 h2
    rw [snoc_seen] at h2 ⊢
    rw [List.length_append, List.length_singleton] at h2
    rcases h2.eq_or_lt with rfl | h2
    · rw [reply_snoc, seen_length, keep_keep]
    · rw [reply_append _ _ h1 (by omega)]; exact ih r h1 (by omega)
theorem Chain.cut (c : Chain T x L v) (r : ℕ) : Chain T x L (cut v r) := by
  induction c with
  | base h h' => rw [cut_ge (Nat.zero_le _)]; exact .base h h'
  | @step v e m g c hc h1 h2 h3 ih =>
    by_cases hr : r ≤ v.len
    · rwa [cut_snoc hr]
    · rw [cut_ge (by rw [snoc_len]; omega)]; exact .step hc h1 h2 h3
theorem Chain.mono (c : Chain T x L v) (e : ∀ z a, T z = some a → T' z = some a) : Chain T' x L v := by
  induction c with
  | base h h' => exact .base h (e _ _ h')
  | step _ h1 h2 h3 ih => exact .step ih h1 h2 (e _ _ h3)
/-- A digest fixes a view. -/
theorem Chain.unique (hc : Clean T) (c : Chain T x L v) (c' : Chain T x' L' v') (e : v.now = v'.now) :
    x = x' ∧ L = L' ∧ v = v' := by
  induction c generalizing v' with
  | base h1 h2 =>
    cases c' with
    | base h3 h4 =>
      obtain rfl : x = x' := Hash.name.inj (hc _ _ _ _ h2 h4 e)
      rw [h1] at h3; rw [h2] at h4
      cases h3; cases h4; exact ⟨rfl, rfl, rfl⟩
    | step _ _ _ h4 => rw [snoc_now] at e; cases hc _ _ _ _ h2 h4 e
  | step _ _ h2 h3 ih =>
    cases c' with
    | base _ h4 => rw [snoc_now] at e; cases hc _ _ _ _ h3 h4 e
    | step c' _ h5 h6 =>
      rw [snoc_now, snoc_now] at e
      obtain ⟨-, e2, rfl⟩ := Hash.chain.inj (hc _ _ _ _ h3 h6 e)
      obtain ⟨rfl, rfl, rfl⟩ := ih c' e2
      rw [h2] at h5; rw [h3] at h6
      cases h5; cases h6; exact ⟨rfl, rfl, rfl⟩
theorem Chain.same_pid (hc : Clean T) (c : Chain T x L v) (c' : Chain T x' L' v') (e : v.pid = v'.pid) : x = x' ∧ L = L' := 
  have := (c.cut 0).unique hc (c'.cut 0) e
  ⟨this.1, this.2.1⟩

theorem advance_eq (L : G.Lay) (v : G.View) (e : G.Str) (T : Tb G) :
    lawWith (ro (Hash.law G)) (advance call L v e) T = match G.read L (v.len + 1) e with
      | none => .pure (none, T)
      | some m => (ro (Hash.law G) (.chain (v.len + 1) v.now e) T).map fun a =>
        (some (v.snoc (keep L (v.len + 1) m) a.1.2 a.1.1), a.2) := by
  unfold advance
  cases G.read L (v.len + 1) e with
  | none => rfl
  | some m => rfl
theorem mem_advance {e : G.Str} {o : Option G.View × Tb G}
    (ho : o ∈ (lawWith (ro (Hash.law G)) (advance call L v e) T).support) :
    (G.read L (v.len + 1) e = none ∧ o = (none, T)) ∨ ∃ (m : G.Msg) (a : G.Dg × G.Coins), G.read L (v.len + 1) e = some m ∧
      (a, o.2) ∈ (ro (Hash.law G) (.chain (v.len + 1) v.now e) T).support ∧
      o.1 = some (v.snoc (keep L (v.len + 1) m) a.2 a.1) := by
  rw [advance_eq] at ho
  cases hm : G.read L (v.len + 1) e with
  | none => rw [hm] at ho; exact .inl ⟨rfl, by simpa using ho⟩
  | some m =>
    rw [hm] at ho
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact .inr ⟨m, a.1, rfl, ha, rfl⟩
theorem ro_extends {z : G.Hash} {o : Hash.Ans G z × Tb G} (ho : o ∈ (ro (Hash.law G) z T).support) :
    ∀ z' a, T z' = some a → o.2 z' = some a := fun z' a h => by
  obtain ⟨e, e'⟩ := mem_ro _ ho
  rw [e]
  by_cases k : z' = z
  · subst k; rw [update_self, e' a h]
  · rwa [update_of_ne k]
theorem ro_holds {z : G.Hash} {o : Hash.Ans G z × Tb G} (ho : o ∈ (ro (Hash.law G) z T).support) : o.2 z = some o.1 := by
  rw [(mem_ro _ ho).1, update_self]
theorem mem_send {ρ : Rules G} {k : G.Table} {l : G.Log} {o : G.Out × G.Log} (ho : o ∈ (ρ.send k l L j v).support) :
    (v.len < 31 ∧ Others L j (l.sent (v.len + 1) v.now) ∧ ∃ τ ∈ (ρ.sum k l L v).support, o = l.round k L j v τ 0) ∨
    (v.len < 31 ∧ ¬ Others L j (l.sent (v.len + 1) v.now) ∧ ∃ u, o = l.round k L j v 0 u) ∨
    (¬ v.len < 31 ∧ ∃ u, o = l.verdict k L j v u) := by
  unfold Rules.send at ho
  split_ifs at ho with h1 h2 <;> obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  · exact .inl ⟨h1, h2, a, ha, rfl⟩
  · exact .inr (.inl ⟨h1, h2, a, rfl⟩)
  · exact .inr (.inr ⟨h1, a, rfl⟩)
/-- The three shapes of the log after a send. -/
theorem send_log {ρ : Rules G} {k : G.Table} {l : G.Log} {o : G.Out × G.Log} (ho : o ∈ (ρ.send k l L j v).support) :
    (v.len < 31 ∧ Others L j (l.sent (v.len + 1) v.now) ∧ ∃ m, ∃ τ ∈ (ρ.sum k l L v).support, o.2 = (l.note v j m).fix v τ) ∨
    (v.len < 31 ∧ ¬ Others L j (l.sent (v.len + 1) v.now) ∧ ∃ m, o.2 = l.note v j m) ∨
    (¬ v.len < 31 ∧ ∃ m, o.2 = l.tell v j m) := by
  rcases mem_send ho with ⟨h1, h2, τ, hτ, rfl⟩ | ⟨h1, h2, u, rfl⟩ | ⟨h1, u, rfl⟩
  · exact .inl ⟨h1, h2, _, τ, hτ, by rw [Log.round, if_pos h2]⟩
  · exact .inr (.inl ⟨h1, h2, _, by rw [Log.round, if_neg h2]⟩)
  · exact .inr (.inr ⟨h1, _, rfl⟩)

theorem advance_extends {e : G.Str} {o : Option G.View × Tb G}
    (ho : o ∈ (lawWith (ro (Hash.law G)) (advance call L v e) T).support) : ∀ z a, T z = some a → o.2 z = some a := by
  rcases mem_advance ho with ⟨-, rfl⟩ | ⟨m, a, -, ha, -⟩
  · exact fun _ _ h => h
  · exact ro_extends ha

theorem Inv.first : Inv (Mid.first G) := by
  refine ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ _ h => (nomatch h),
    fun _ _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ _ _ h => (nomatch h), fun _ => ?_⟩ <;>
  simp [Mid.first, Runs.Passed]
theorem Inv.at (hs : Inv s) (e : ∀ z a, s.tab z = some a → T z = some a) (hc : Clean T) : Inv (s.at T) := 
  ⟨hc, fun i ν h hh => let ⟨a, b, c, d, f⟩ := hs.entry i ν h hh; ⟨a, b, c, d.mono e, f⟩, hs.live, hs.drawn, hs.sent, hs.told,
    hs.sums, hs.passed, hs.shown⟩

theorem ready_start (hs : Inv s) (hd : s.runs i ν = .drawn) (e : opens i ν x = some (L, j)) {o : G.Dg × Tb G}
    (ho : o ∈ (ro (Hash.law G) (.name x) s.tab).support) : Ready (s.at o.2) i ν ⟨x, L, j, ⟨o.1, []⟩⟩ := by
  obtain ⟨list, hp, -⟩ := opens_spec e
  have c : Chain o.2 x L ⟨o.1, []⟩ := .base hp (ro_holds ho)
  refine ⟨(hs.drawn _ _ hd).1, (hs.drawn _ _ hd).2, e, c, c.kept, .inl ⟨hd, ?_, rfl⟩⟩
  cases hh : s.hist i ν with
  | none => exact hh
  | some h => exact absurd hd (hs.entry _ _ _ hh).2.2.2.2.2.2
theorem ready_reply (hs : Inv s) (hl : s.runs i ν = .live L j v) (hh : s.hist i ν = some h) (lt : v.len < 31) {e : G.Str}
    {o : Option G.View × Tb G} (ho : o ∈ (lawWith (ro (Hash.law G)) (advance call L v e) s.tab).support)
    (e' : o.1 = some v') : Ready (s.at o.2) i ν ⟨h.x, L, j, v'⟩ := by
  obtain ⟨x, hx⟩ := hs.live _ _ _ _ _ hl
  obtain rfl : h = ⟨x, L, j, v⟩ := Option.some.inj (hh.symm.trans hx)
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hs.entry _ _ _ hx
  rcases mem_advance ho with ⟨-, rfl⟩ | ⟨m, a, hm, ha, e1⟩
  · cases e'
  rw [e'] at e1
  obtain rfl := Option.some.inj e1
  have c := Chain.step (h4.mono (ro_extends ha)) lt hm (ro_holds ha)
  refine ⟨h1, h2, h3, c, c.kept, .inr ⟨v.len, snoc_len .., ?_, ?_⟩⟩
  · simp only [cut_snoc le_rfl, cut_self]; exact hl
  · simp only [cut_snoc le_rfl, cut_self]; exact hx

/-- A label in the history of a run that a view of a chain ends in is that view. -/
theorem Inv.same_label (hs : Inv s) (hh : s.hist i ν = some h) (c : Chain s.tab x L v) (hr : r ≤ h.v.len)
    (e : h.v.digest r = v.now) : h.x = x ∧ h.L = L ∧ cut h.v r = v := 
  ((hs.entry _ _ _ hh).2.2.2.1.cut r).unique hs.clean c ((cut_now hr).trans e)
/-- A signer has one run on a name. -/
theorem Inv.same_place (hs : Inv s) (hh : s.hist i ν = some h) (hh' : s.hist i' ν' = some h') (e : h.x = h'.x)
    (e' : h.j = h'.j) : i = i' ∧ ν = ν' := by
  have h1 := (hs.entry _ _ _ hh).2.2.1
  have h2 := (hs.entry _ _ _ hh').2.2.1
  rw [← e, ← e'] at h2
  exact opens_same h1 h2
theorem Inv.honest (hs : Inv s) (hh : s.hist i ν = some h) : Honest h.L h.j := by
  obtain ⟨-, -, e, -⟩ := opens_spec (hs.entry _ _ _ hh).2.2.1
  rw [Honest, e]; exact (hs.entry _ _ _ hh).1
theorem Ready.honest' (hr : Ready s i ν h) : Honest h.L h.j := by
  obtain ⟨-, -, e, -⟩ := opens_spec hr.opens
  rw [Honest, e]; exact hr.honest

/-- An earlier entry on the name and place of a run that is about to send is the view before. -/
theorem Ready.before (hs : Inv s) (hr : Ready s i ν h) (hh : s.hist i' ν' = some h') (e : h'.x = h.x) (e' : h'.j = h.j) :
    ∃ r, h.v.len = r + 1 ∧ h' = ⟨h.x, h.L, h.j, cut h.v r⟩ := by
  have h1 := (hs.entry _ _ _ hh).2.2.1
  rw [e, e'] at h1
  obtain ⟨rfl, rfl⟩ := opens_same h1 hr.opens
  rcases hr.next with ⟨-, k, -⟩ | ⟨r, k1, -, k⟩
  · rw [k] at hh; cases hh
  · exact ⟨r, k1, Option.some.inj (hh.symm.trans k)⟩
theorem Entry.Sent.label (k : h.Sent (r + 1) v.now) : r ≤ h.v.len ∧ h.v.digest r = v.now :=
  ⟨Nat.le_of_succ_le_succ k.2.1, k.2.2.2.symm⟩

/-- The run has sent nothing under the label of the view on which it is about to send. -/
theorem Ready.fresh (hs : Inv s) (hr : Ready s i ν h) : s.log.sent (h.v.len + 1) h.v.now h.j = none ∧
    s.log.told h.v.now h.j = none ∧ s.log.drawn (h.v.len + 1) h.v.now = none := by
  have one : s.log.sent (h.v.len + 1) h.v.now h.j = none := by
    rw [← Option.not_isSome_iff_eq_none, hs.sent]
    rintro ⟨i', ν', h', hh, e, k⟩
    obtain ⟨r, k1, rfl⟩ := hr.before hs hh (hs.same_label hh hr.chain k.label.1 k.label.2).1 e
    have := k.label.1
    simp only [cut_len (show r ≤ h.v.len by omega)] at this
    omega
  refine ⟨one, ?_, ?_⟩
  · rw [← Option.not_isSome_iff_eq_none, hs.told]
    rintro ⟨i', ν', h', hh, e, k, k'⟩
    have := hs.same_label hh hr.chain le_rfl k'.symm
    obtain ⟨r, k1, rfl⟩ := hr.before hs hh this.1 e
    have := hr.chain.len_le
    simp only [cut_len (show r ≤ h.v.len by omega)] at k
    omega
  · rw [← Option.not_isSome_iff_eq_none, hs.sums]
    rintro ⟨i', ν', h', hh, k, a⟩
    have := a h.j ((hs.same_label hh hr.chain k.label.1 k.label.2).2.1 ▸ hr.honest')
    rw [one] at this; cases this

/-- All other honest signers have sent on the view of `h`. -/
def Mid.Rest (s : Mid G) (h : Entry G) : Prop :=
  if h.v.len < 31 then Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now) else Others h.L h.j (s.log.told h.v.now)

/-- Each other honest signer has an entry that holds the view. -/
theorem Ready.rest (hs : Inv s) (hr : Ready s i ν h) (ho : s.Rest h) {l : Fin G.T} (hl : Honest h.L l) (ne : l ≠ h.j) :
    ∃ i' ν' h', s.hist i' ν' = some h' ∧ h'.j = l ∧ h'.x = h.x ∧ h'.L = h.L ∧ h.v.len ≤ h'.v.len ∧ cut h'.v h.v.len = h.v := by
  unfold Mid.Rest at ho
  split_ifs at ho with lt
  · obtain ⟨i', ν', h', hh, e, k⟩ := (hs.sent _ _ _).1 (ho l hl ne)
    obtain ⟨a, b, c⟩ := hs.same_label hh hr.chain k.label.1 k.label.2
    exact ⟨i', ν', h', hh, e, a, b, k.label.1, c⟩
  · obtain ⟨i', ν', h', hh, e, k, k'⟩ := (hs.told _ _).1 (ho l hl ne)
    obtain ⟨a, b, c⟩ := hs.same_label hh hr.chain le_rfl k'.symm
    rw [cut_self] at c
    exact ⟨i', ν', h', hh, e, a, b, by rw [c], by rw [c, cut_self]⟩
/-- A round completes after all earlier rounds. -/
theorem Ready.earlier (hs : Inv s) (hr : Ready s i ν h) (ho : s.Rest h) :
    ∀ r < h.v.len, (s.log.drawn (r + 1) (h.v.digest r)).isSome := fun r lt => by
  have le := hr.chain.len_le
  obtain ⟨r0, k1, k2⟩ : ∃ r0, h.v.len = r0 + 1 ∧ s.hist i ν = some ⟨h.x, h.L, h.j, cut h.v r0⟩ := by
    rcases hr.next with ⟨-, -, k⟩ | ⟨r, k1, -, k⟩
    · omega
    · exact ⟨r, k1, k⟩
  have own : Entry.Sent ⟨h.x, h.L, h.j, cut h.v r0⟩ (r + 1) (h.v.digest r) :=
    ⟨by omega, by simp only [cut_len (show r0 ≤ h.v.len by omega)]; omega, by omega,
      (digest_cut (show r ≤ r0 by omega)).symm⟩
  refine (hs.sums _ _).2 ⟨i, ν, _, k2, own, fun l hl => (hs.sent _ _ _).2 ?_⟩
  by_cases ne : l = h.j
  · exact ⟨i, ν, _, k2, ne.symm, own⟩
  · obtain ⟨i', ν', h', hh, e, -, b, c, d⟩ := hr.rest hs ho hl ne
    refine ⟨i', ν', h', hh, e, by omega, by omega, by omega, ?_⟩
    rw [← d, digest_cut lt.le]; rfl
/-- Each complete round on the name lies on the view. -/
theorem Ready.only (hs : Inv s) (hr : Ready s i ν h) (hh : s.hist i' ν' = some h') (e : h'.v.pid = h.v.pid)
    (le : r ≤ h'.v.len) (_ : r < 31) (hd : (s.log.drawn (r + 1) (h'.v.digest r)).isSome) :
    r < h.v.len ∧ h'.L = h.L ∧ cut h'.v r = cut h.v r := by
  have c' := (hs.entry _ _ _ hh).2.2.2.1
  obtain ⟨ex, eL⟩ := c'.same_pid hs.clean hr.chain e
  obtain ⟨i1, ν1, h1, hh1, k, a⟩ := (hs.sums _ _).1 hd
  rw [← cut_now le] at k a
  obtain ⟨-, b, -⟩ := hs.same_label hh1 (c'.cut r) k.label.1 k.label.2
  obtain ⟨i2, ν2, h2, hh2, e2, k2⟩ := (hs.sent _ _ _).1 (a h.j (by rw [b, eL]; exact hr.honest'))
  obtain ⟨a2, -, c2⟩ := hs.same_label hh2 (c'.cut r) k2.label.1 k2.label.2
  obtain ⟨r0, k1, rfl⟩ := hr.before hs hh2 (a2.trans ex) e2
  have := k2.label.1
  simp only [cut_len (show r0 ≤ h.v.len by omega)] at this
  exact ⟨by omega, eL, by rw [← c2, cut_cut this]⟩
theorem Ready.not_passed (hs : Inv s) (hr : Ready s i ν h) : ¬ s.runs.Passed h.v.pid := by
  rintro ⟨i', ν', out, hp⟩
  obtain ⟨h', hh, e, k, a, -⟩ := hs.passed _ _ _ _ hp
  have c' := (hs.entry _ _ _ hh).2.2.2.1
  obtain ⟨ex, eL⟩ := c'.same_pid hs.clean hr.chain e.symm
  obtain ⟨i2, ν2, h2, hh2, e2, k2, k3⟩ := (hs.told _ _).1 (a h.j (by rw [eL]; exact hr.honest'))
  obtain ⟨a2, -, -⟩ := hs.same_label hh2 c' le_rfl k3.symm
  obtain ⟨r0, k1, rfl⟩ := hr.before hs hh2 (a2.trans ex) e2
  have := hr.chain.len_le
  simp only [cut_len (show r0 ≤ h.v.len by omega)] at k2
  omega
theorem Ready.started (hs : Inv s) (hr : Ready s i ν h) (ho : s.Rest h) (l : G.Log) : Started (s.after i ν h l) h.x h.L := fun l' hl => by
  by_cases ne : l' = h.j
  · obtain ⟨-, -, e, -⟩ := opens_spec hr.opens
    exact ⟨ν, h, by simp [Mid.after, ne, e], rfl⟩
  · obtain ⟨i', ν', h', hh, e, a, b, -⟩ := hr.rest hs ho hl ne
    obtain ⟨-, -, e1, -⟩ := opens_spec (hs.entry _ _ _ hh).2.2.1
    obtain ⟨-, -, e2, -⟩ := opens_spec hr.opens
    refine ⟨ν', h', ?_, a⟩
    rw [b, e] at e1
    have : h.L.S l' ≠ i := fun k => ne (h.L.S.injective (k.trans e2.symm))
    simp only [Mid.after]
    rw [if_neg fun k => this k.1, e1, hh]

/-- At a complete Verdict all rounds are complete on the view, and on no other view of the name. -/
theorem Inv.complete (hs : Inv s) (hh : s.hist i ν = some h) (e : h.v.len = 31)
    (ho : Others h.L h.j (s.log.told h.v.now)) :
    All h.L (s.log.told h.v.now) ∧ Started s h.x h.L ∧ (∀ r < h.v.len, (s.log.drawn (r + 1) (h.v.digest r)).isSome) ∧
      ∀ i' ν' h', s.hist i' ν' = some h' → h'.v.pid = h.v.pid → h'.x = h.x ∧ h'.L = h.L ∧ h'.v = h.v := by
  have c := (hs.entry _ _ _ hh).2.2.2.1
  have all : All h.L (s.log.told h.v.now) := fun l hl => by
    by_cases ne : l = h.j
    · exact (hs.told _ _).2 ⟨i, ν, h, hh, ne.symm, e, rfl⟩
    · exact ho l hl ne
  have each : ∀ l, Honest h.L l → ∃ i' ν' h', s.hist i' ν' = some h' ∧ h'.j = l ∧ h'.x = h.x ∧ h'.L = h.L ∧ h'.v = h.v :=
    fun l hl => by
      obtain ⟨i', ν', h', hh', e', k, k'⟩ := (hs.told _ _).1 (all l hl)
      obtain ⟨a, b, d⟩ := hs.same_label hh' c le_rfl k'.symm
      exact ⟨i', ν', h', hh', e', a, b, by rwa [cut_self] at d⟩
  refine ⟨all, fun l hl => ?_, fun r lt => ?_, fun i' ν' h' hh' e' => ?_⟩
  · obtain ⟨i', ν', h', hh', e', a, b, -⟩ := each l hl
    obtain ⟨-, -, e1, -⟩ := opens_spec (hs.entry _ _ _ hh').2.2.1
    exact ⟨ν', h', by rwa [← e', ← b, e1], a⟩
  · refine (hs.sums _ _).2 ⟨i, ν, h, hh, ⟨by omega, by omega, by omega, rfl⟩, fun l hl => (hs.sent _ _ _).2 ?_⟩
    obtain ⟨i', ν', h', hh', e', -, b, d⟩ := each l hl
    exact ⟨i', ν', h', hh', e', by omega, by rw [d]; omega, by omega, by rw [d]; rfl⟩
  · obtain ⟨ex, eL⟩ := (hs.entry _ _ _ hh').2.2.2.1.same_pid hs.clean c e'
    obtain ⟨i2, ν2, h2, hh2, e2, a, -, d⟩ := each h'.j (eL ▸ hs.honest hh')
    obtain ⟨rfl, rfl⟩ := hs.same_place hh2 hh' (a.trans ex.symm) e2
    obtain rfl := Option.some.inj (hh2.symm.trans hh')
    exact ⟨ex, eL, d⟩

theorem set_self (s : G.Runs) (i : G.Party) (ν : G.Nonce) (r : G.Run) : s.set i ν r i ν = r := by simp [Runs.set]
theorem set_ne (s : G.Runs) (r : G.Run) (ne : ¬ (i' = i ∧ ν' = ν)) : s.set i ν r i' ν' = s i' ν' := if_neg ne
theorem passed_set {s : G.Runs} {r : G.Run} (h : ∀ p o, s i ν ≠ .passed p o) (h' : ∀ p o, r ≠ .passed p o) (pid : G.Dg) :
    (s.set i ν r).Passed pid ↔ s.Passed pid := by
  constructor <;> rintro ⟨i', ν', o, e⟩ <;> by_cases k : i' = i ∧ ν' = ν
  · obtain ⟨rfl, rfl⟩ := k; rw [set_self] at e; exact absurd e (h' _ _)
  · exact ⟨i', ν', o, by rwa [set_ne _ _ k] at e⟩
  · obtain ⟨rfl, rfl⟩ := k; exact absurd e (h _ _)
  · exact ⟨i', ν', o, by rwa [set_ne _ _ k]⟩
theorem hist_self (s : Mid G) (l : G.Log) : (s.after i ν h l).hist i ν = some h := by simp [Mid.after]
theorem hist_ne (s : Mid G) (l : G.Log) (ne : ¬ (i' = i ∧ ν' = ν)) : (s.after i ν h l).hist i' ν' = s.hist i' ν' := if_neg ne
theorem Ready.not_done (hr : Ready s i ν h) : ∀ p o, s.runs i ν ≠ .passed p o := fun p o e => by
  rcases hr.next with ⟨k, -⟩ | ⟨r, -, k, -⟩ <;> rw [k] at e <;> cases e
/-- The labels on which runs have sent, after a send. -/
theorem Ready.sent_after (hr : Ready s i ν h) (l : G.Log) (Q : G.Lay → Fin G.T → Prop) (r : ℕ) (g : G.Dg) :
    (∃ i' ν' h', (s.after i ν h l).hist i' ν' = some h' ∧ Q h'.L h'.j ∧ h'.Sent r g) ↔
      (∃ i' ν' h', s.hist i' ν' = some h' ∧ Q h'.L h'.j ∧ h'.Sent r g) ∨
        (Q h.L h.j ∧ r = h.v.len + 1 ∧ g = h.v.now ∧ h.v.len < 31) := by
  constructor
  · rintro ⟨i', ν', h', hh, q, k⟩
    by_cases e : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := e
      obtain rfl := Option.some.inj ((hist_self s l).symm.trans hh)
      obtain ⟨k1, k2, k3, k4⟩ := k
      rcases k2.eq_or_lt with rfl | k2
      · exact .inr ⟨q, rfl, k4, k3⟩
      · rcases hr.next with ⟨-, -, z⟩ | ⟨r0, z1, -, z⟩
        · omega
        · refine .inl ⟨_, _, _, z, q, k1, ?_, k3, k4.trans (digest_cut (by omega)).symm⟩
          simp only [cut_len (show r0 ≤ h.v.len by omega)]; omega
    · exact .inl ⟨i', ν', h', by rwa [hist_ne _ _ e] at hh, q, k⟩
  · rintro (⟨i', ν', h', hh, q, k⟩ | ⟨q, rfl, rfl, lt⟩)
    · by_cases e : i' = i ∧ ν' = ν
      · obtain ⟨rfl, rfl⟩ := e
        rcases hr.next with ⟨-, z, -⟩ | ⟨r0, z1, -, z⟩
        · rw [z] at hh; cases hh
        · obtain rfl := Option.some.inj (z.symm.trans hh)
          obtain ⟨k1, k2, k3, k4⟩ := k
          simp only [cut_len (show r0 ≤ h.v.len by omega)] at k2
          exact ⟨_, _, h, hist_self s l, q, k1, by omega, k3, k4.trans (digest_cut (by omega))⟩
      · exact ⟨i', ν', h', by rwa [hist_ne _ _ e], q, k⟩
    · exact ⟨_, _, h, hist_self s l, q, by omega, le_rfl, lt, rfl⟩
theorem Ready.told_after (hr : Ready s i ν h) (l : G.Log) (j : Fin G.T) (g : G.Dg) :
    (∃ i' ν' h', (s.after i ν h l).hist i' ν' = some h' ∧ h'.j = j ∧ h'.v.len = 31 ∧ g = h'.v.now) ↔
      (∃ i' ν' h', s.hist i' ν' = some h' ∧ h'.j = j ∧ h'.v.len = 31 ∧ g = h'.v.now) ∨
        (h.j = j ∧ h.v.len = 31 ∧ g = h.v.now) := by
  constructor
  · rintro ⟨i', ν', h', hh, k⟩
    by_cases e : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := e
      obtain rfl := Option.some.inj ((hist_self s l).symm.trans hh)
      exact .inr k
    · exact .inl ⟨i', ν', h', by rwa [hist_ne _ _ e] at hh, k⟩
  · rintro (⟨i', ν', h', hh, k⟩ | k)
    · by_cases e : i' = i ∧ ν' = ν
      · obtain ⟨rfl, rfl⟩ := e
        rcases hr.next with ⟨-, z, -⟩ | ⟨r0, z1, -, z⟩
        · rw [z] at hh; cases hh
        · obtain rfl := Option.some.inj (z.symm.trans hh)
          have := hr.chain.len_le
          have k2 := k.2.1
          simp only [cut_len (show r0 ≤ h.v.len by omega)] at k2
          omega
      · exact ⟨i', ν', h', by rwa [hist_ne _ _ e], k⟩
    · exact ⟨_, _, h, hist_self s l, k⟩
theorem agrees_mono {l l' : G.Log} (e : ∀ r g τ, l.drawn r g = some τ → l'.drawn r g = some τ) (a : l.Agrees v) :
    l'.Agrees v := fun r h1 h2 => e _ _ _ (a r h1 h2)

theorem Inv.after (hs : Inv s) (hr : Ready s i ν h) {ρ : Rules G} {o : G.Out × G.Log}
    (ho : o ∈ (ρ.send s.table s.log h.L h.j h.v).support) : Inv (s.after i ν h o.2) := by
  obtain ⟨f1, f2, f3⟩ := hr.fresh hs
  have le := hr.chain.len_le
  have sent : ∀ r g j, (o.2.sent r g j).isSome ↔
      (s.log.sent r g j).isSome ∨ (h.j = j ∧ r = h.v.len + 1 ∧ g = h.v.now ∧ h.v.len < 31) := fun r g j => by
    rcases send_log ho with ⟨a, -, m, τ, -, e⟩ | ⟨a, -, m, e⟩ | ⟨a, m, e⟩ <;> rw [e]
    · simp only [Log.fix, Log.note]; split_ifs with k <;> simp [k, a] <;> tauto
    · simp only [Log.note]; split_ifs with k <;> simp [k, a] <;> tauto
    · simp [Log.tell, a]
  have told : ∀ g j, (o.2.told g j).isSome ↔
      (s.log.told g j).isSome ∨ (h.j = j ∧ h.v.len = 31 ∧ g = h.v.now) := fun g j => by
    rcases send_log ho with ⟨a, -, m, τ, -, e⟩ | ⟨a, -, m, e⟩ | ⟨a, m, e⟩ <;> rw [e]
    · simp [Log.fix, Log.note, a.ne]
    · simp [Log.note, a.ne]
    · have : h.v.len = 31 := by omega
      simp only [Log.tell]; split_ifs with k <;> simp [k, this] <;> tauto
  have drawn : ∀ r g, (o.2.drawn r g).isSome ↔ (s.log.drawn r g).isSome ∨
      (r = h.v.len + 1 ∧ g = h.v.now ∧ h.v.len < 31 ∧ Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now)) := fun r g => by
    rcases send_log ho with ⟨a, b, m, τ, -, e⟩ | ⟨a, b, m, e⟩ | ⟨a, m, e⟩ <;> rw [e]
    · simp only [Log.fix, Log.note]; split_ifs with k <;> simp [k, a, b] <;> tauto
    · simp [Log.note, b]
    · simp [Log.tell, a]
  have keeps : ∀ r g τ, s.log.drawn r g = some τ → o.2.drawn r g = some τ := fun r g τ k => by
    rcases send_log ho with ⟨a, b, m, τ, -, e⟩ | ⟨a, b, m, e⟩ | ⟨a, m, e⟩ <;> rw [e]
    · simp only [Log.fix, Log.note]
      rw [if_neg, k]
      rintro ⟨rfl, rfl⟩; rw [f3] at k; cases k
    · exact k
    · exact k
  refine ⟨hs.clean, fun i' ν' h' hh => ?_, fun i' ν' L j v e => ?_, fun i' ν' e => ?_, fun r g j => ?_, fun g j => ?_,
    fun r g => ?_, fun i' ν' pid out e => ?_, fun pid => ?_⟩
  · by_cases k : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := k
      obtain rfl := Option.some.inj ((hist_self s _).symm.trans hh)
      refine ⟨hr.honest, hr.fixed, hr.opens, hr.chain, hr.clear, ?_, ?_⟩ <;> simp [Mid.after, set_self]
    · rw [hist_ne _ _ k] at hh
      simpa only [Mid.after, set_ne _ _ k] using hs.entry _ _ _ hh
  · by_cases k : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := k
      simp only [Mid.after, set_self] at e
      cases e
      exact ⟨h.x, hist_self s _⟩
    · rw [hist_ne _ _ k]
      exact hs.live _ _ _ _ _ (by simpa only [Mid.after, set_ne _ _ k] using e)
  · by_cases k : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := k
      exact ⟨hr.honest, hr.fixed⟩
    · exact hs.drawn _ _ (by simpa only [Mid.after, set_ne _ _ k] using e)
  · exact ((sent r g j).trans (or_congr_left (hs.sent r g j))).trans (hr.sent_after o.2 (fun _ j' => j' = j) r g).symm
  · exact ((told g j).trans (or_congr_left (hs.told g j))).trans (hr.told_after o.2 j g).symm
  · refine (drawn r g).trans (Iff.trans ?_ ((hr.sent_after o.2 (fun L _ => All L (o.2.sent r g)) r g).symm.trans
      (exists₃_congr fun _ _ _ => and_congr_right fun _ => and_comm)))
    constructor
    · rintro (k | ⟨rfl, rfl, lt, k⟩)
      · obtain ⟨i', ν', h', hh, k1, k2⟩ := (hs.sums _ _).1 k
        exact .inl ⟨i', ν', h', hh, fun l hl => (sent _ _ _).2 (.inl (k2 l hl)), k1⟩
      · refine .inr ⟨fun l hl => (sent _ _ _).2 ?_, rfl, rfl, lt⟩
        by_cases ne : l = h.j
        · exact .inr ⟨ne.symm, rfl, rfl, lt⟩
        · exact .inl (k l hl ne)
    · have key : All h.L (o.2.sent (h.v.len + 1) h.v.now) → Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now) :=
        fun a l hl ne => ((sent _ _ _).1 (a l hl)).resolve_right fun k => ne k.1.symm
      rintro (⟨i', ν', h', hh, a, k⟩ | ⟨a, rfl, rfl, lt⟩)
      · by_cases e : r = h.v.len + 1 ∧ g = h.v.now
        · obtain ⟨rfl, rfl⟩ := e
          have eL := (hs.same_label hh hr.chain k.label.1 k.label.2).2.1
          exact .inr ⟨rfl, rfl, k.2.2.1, key (eL ▸ a)⟩
        · exact .inl ((hs.sums _ _).2 ⟨i', ν', h', hh, k, fun l hl =>
            ((sent _ _ _).1 (a l hl)).resolve_right fun k => e ⟨k.2.1, k.2.2.1⟩⟩)
      · exact .inr ⟨rfl, rfl, lt, key a⟩
  · have k : ¬ (i' = i ∧ ν' = ν) := by
      rintro ⟨rfl, rfl⟩
      simp only [Mid.after, set_self] at e
      cases e
    obtain ⟨h', a, b, c, d, f, g⟩ := hs.passed _ _ _ _ (by simpa only [Mid.after, set_ne _ _ k] using e)
    exact ⟨h', by rwa [hist_ne _ _ k], b, c, fun l hl => (told _ _).2 (.inl (d l hl)), agrees_mono keeps f, g⟩
  · exact (hs.shown pid).trans (passed_set hr.not_done (fun _ _ k => by cases k) pid).symm

theorem Inv.runs (hs : Inv s) {r : G.Run} (h1 : ∀ p o, s.runs i ν ≠ .passed p o)
    (h2 : r = .stopped ∨ (r = .drawn ∧ s.runs i ν = .unused ∧ i ∉ G.corrupt ∧ s.known.isSome)) :
    Inv { s with runs := s.runs.set i ν r } := by
  refine ⟨hs.clean, fun i' ν' h' hh => ?_, fun i' ν' L j v e => ?_, fun i' ν' e => ?_, hs.sent, hs.told, hs.sums,
    fun i' ν' pid out e => ?_, fun pid => (hs.shown pid).trans (passed_set h1 ?_ pid).symm⟩
  · obtain ⟨a, b, c, d, e, f, g⟩ := hs.entry _ _ _ hh
    refine ⟨a, b, c, d, e, ?_⟩
    by_cases k : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := k
      rcases h2 with rfl | ⟨-, z, -⟩
      · simp [set_self]
      · exact absurd z f
    · simpa only [set_ne _ _ k] using And.intro f g
  all_goals try by_cases k : i' = i ∧ ν' = ν
  · obtain ⟨rfl, rfl⟩ := k
    simp only [set_self] at e
    rcases h2 with rfl | ⟨rfl, -⟩ <;> cases e
  · exact hs.live _ _ _ _ _ (by simpa only [set_ne _ _ k] using e)
  · obtain ⟨rfl, rfl⟩ := k
    simp only [set_self] at e
    rcases h2 with rfl | ⟨-, -, z⟩
    · cases e
    · exact z
  · exact hs.drawn _ _ (by simpa only [set_ne _ _ k] using e)
  · obtain ⟨rfl, rfl⟩ := k
    simp only [set_self] at e
    rcases h2 with rfl | ⟨rfl, -⟩ <;> cases e
  · exact hs.passed _ _ _ _ (by simpa only [set_ne _ _ k] using e)
  · rcases h2 with rfl | ⟨rfl, -⟩ <;> exact fun _ _ k => nomatch k
theorem Inv.stop (hs : Inv s) (h1 : ∀ p o, s.runs i ν ≠ .passed p o) : Inv (s.stop i ν) := hs.runs h1 (.inl rfl)
/-- What is fixed at a pass holds the layout and the view of the run. -/
theorem Inv.first_pass (hs : Inv s) (hx : s.hist i ν = some ⟨x, L, j, v⟩) (e : v.len = 31)
    (ho : Others L j (s.log.told v.now)) (b : Fin G.T → G.Output) :
    ∃ b', (s.shown v.pid).getD ⟨L, v, b⟩ = ⟨L, v, b'⟩ := by
  cases k : s.shown v.pid with
  | none => exact ⟨b, rfl⟩
  | some z =>
    obtain ⟨i', ν', out, p⟩ := (hs.shown v.pid).1 (by simp [k])
    obtain ⟨h', a1, a2, -, -, -, b', a6, -⟩ := hs.passed _ _ _ _ p
    obtain ⟨-, c1, c2⟩ := (hs.complete hx e ho).2.2.2 _ _ _ a1 a2.symm
    rw [k, c1, c2] at a6
    exact ⟨b', Option.some.inj a6⟩
theorem Inv.pass (hs : Inv s) (hl : s.runs i ν = .live L j v) (lt : ¬ v.len < 31) {y : G.F}
    (hp : s.log.Passes s.table L j v y) (b : Fin G.T → G.Output) : Inv (s.pass i ν L j v b) := by
  obtain ⟨x, hx⟩ := hs.live _ _ _ _ _ hl
  have e : v.len = 31 := le_antisymm (hs.entry _ _ _ hx).2.2.2.1.len_le (not_lt.1 lt)
  refine ⟨hs.clean, fun i' ν' h' hh => ?_, fun i' ν' L j v e => ?_, fun i' ν' e => ?_, hs.sent, hs.told, hs.sums,
    fun i' ν' pid out e' => ?_, fun pid => ?_⟩
  · obtain ⟨a, b, c, d, e, f, g⟩ := hs.entry _ _ _ hh
    refine ⟨a, b, c, d, e, ?_⟩
    by_cases k : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := k
      simp [Mid.pass, set_self]
    · simpa only [Mid.pass, set_ne _ _ k] using And.intro f g
  all_goals try by_cases k : i' = i ∧ ν' = ν
  · obtain ⟨rfl, rfl⟩ := k
    simp only [Mid.pass, set_self] at e
    cases e
  · exact hs.live _ _ _ _ _ (by simpa only [Mid.pass, set_ne _ _ k] using e)
  · obtain ⟨rfl, rfl⟩ := k
    simp only [Mid.pass, set_self] at e
    cases e
  · exact hs.drawn _ _ (by simpa only [Mid.pass, set_ne _ _ k] using e)
  · obtain ⟨rfl, rfl⟩ := k
    simp only [Mid.pass, set_self] at e'
    cases e'
    obtain ⟨b', eb⟩ := hs.first_pass hx e hp.1 b
    exact ⟨_, hx, rfl, e, (hs.complete hx e hp.1).1, hp.2.1, b', by simp only [Mid.pass, update_self, eb], by rw [eb]⟩
  · obtain ⟨h', a1, a2, a3, a4, a5, b', a6, a7⟩ := hs.passed _ _ _ _ (by simpa only [Mid.pass, set_ne _ _ k] using e')
    refine ⟨h', a1, a2, a3, a4, a5, b', ?_, a7⟩
    by_cases p : pid = v.pid
    · subst p; simp only [Mid.pass, update_self, a6, Option.getD_some]
    · simp only [Mid.pass, update_of_ne p, a6]
  · by_cases k : pid = v.pid
    · subst k
      simp only [Mid.pass, update_self, Option.isSome_some, true_iff]
      exact ⟨i, ν, _, set_self ..⟩
    · simp only [Mid.pass, update_of_ne k, hs.shown]
      constructor <;> rintro ⟨i', ν', o, e⟩ <;> by_cases k' : i' = i ∧ ν' = ν
      · obtain ⟨rfl, rfl⟩ := k'; rw [hl] at e; cases e
      · exact ⟨i', ν', o, by rwa [set_ne _ _ k']⟩
      · obtain ⟨rfl, rfl⟩ := k'; rw [set_self] at e; cases e; exact absurd rfl k
      · exact ⟨i', ν', o, by rwa [set_ne _ _ k'] at e⟩

/-- The shapes of a step of the middle games. -/
inductive Shape (ρ : Rules G) (s : Mid G) : Mid G → Prop
  | table (T : Tb G) : (∀ z a, s.tab z = some a → T z = some a) → Shape ρ s (s.at T)
  | fix (k : G.Table) : s.known = none → Shape ρ s { s with known := some k, early := fun x => s.tab (.name x) ≠ none }
  | draw (i : G.Party) (ν : G.Nonce) : s.runs i ν = .unused → i ∉ G.corrupt → s.known.isSome → Shape ρ s { s with runs := s.runs.set i ν .drawn }
  | stop (T : Tb G) (i : G.Party) (ν : G.Nonce) : (∀ z a, s.tab z = some a → T z = some a) → (∀ p o, s.runs i ν ≠ .passed p o) →
      Shape ρ s ((s.at T).stop i ν)
  | send (T : Tb G) (i : G.Party) (ν : G.Nonce) (h : Entry G) (o : G.Out × G.Log) : (∀ z a, s.tab z = some a → T z = some a) → Ready (s.at T) i ν h →
      o ∈ (ρ.send s.table s.log h.L h.j h.v).support → Shape ρ s ((s.at T).after i ν h o.2)
  | pass (i : G.Party) (ν : G.Nonce) (L : G.Lay) (j : Fin G.T) (v : G.View) (y : G.F) : s.runs i ν = .live L j v → ¬ v.len < 31 → s.log.Passes s.table L j v y →
      Shape ρ s (s.pass i ν L j v (ρ.pts s.table L v))

theorem Inv.shape (hs : Inv s) {ρ : Rules G} {c : G.Call} {o : Call.Ans G c × Mid G} (ho : o ∈ (gen ρ c s).support) :
    Shape ρ s o.2 := by
  have same : Shape ρ s s := .table s.tab fun _ _ h => h
  have pure : ∀ {a : Call.Ans G c × Mid G}, o ∈ (PMF.pure a).support → o = a := fun h => by simpa using h
  cases c with
  | hash z => obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact .table _ (ro_extends ha)
  | fix k =>
    obtain rfl := pure ho
    split_ifs with h
    · exact same
    · exact .fix k (by simpa using h)
  | draw i =>
    simp only [gen] at ho
    split_ifs at ho with h
    · obtain ⟨ν, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      split_ifs with k
      · exact .draw i ν k h.1 h.2
      · exact same
    · obtain rfl := pure ho; exact same
  | start i ν x =>
    simp only [gen] at ho
    split_ifs at ho with h
    · split at ho
      · obtain rfl := pure ho
        exact .stop s.tab i ν (fun _ _ h => h) fun _ _ k => by rw [h] at k; cases k
      · next L j e =>
        obtain ⟨r, hr, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
        obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
        obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
        exact .send _ i ν _ b (ro_extends hr) (ready_start hs h e hr) hb
    · obtain rfl := pure ho; exact same
  | reply i ν e =>
    simp only [gen] at ho
    split at ho
    · next L j v h hl hh =>
      split_ifs at ho with lt
      · obtain ⟨r, hr, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
        split at ho
        · obtain rfl := pure ho
          exact .stop _ i ν (advance_extends hr) fun _ _ k => by rw [hl] at k; cases k
        · next v' e' =>
          obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
          exact .send _ i ν _ b (advance_extends hr) (ready_reply hs hl hh lt hr e') hb
      · obtain rfl := pure ho; exact same
    · obtain rfl := pure ho; exact same
  | verdict i ν y =>
    simp only [gen] at ho
    split at ho
    · next L j v hl =>
      split_ifs at ho with lt hp <;> obtain rfl := pure ho
      · exact same
      · exact .pass i ν L j v y hl lt hp
      · exact .stop s.tab i ν (fun _ _ h => h) fun _ _ k => by rw [hl] at k; cases k
    · obtain rfl := pure ho; exact same
  | result i ν => obtain rfl := pure ho; exact same
  | pieces A pid => obtain rfl := pure ho; exact same
  | plain A x => obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact .table _ (ro_extends ha)

theorem Inv.step (hs : Inv s) {ρ : Rules G} {c : G.Call} {o : Call.Ans G c × Mid G} (ho : o ∈ (gen ρ c s).support)
    (hc : Clean o.2.tab) : Inv o.2 := by
  have := hs.shape ho
  generalize o.2 = s' at this hc
  cases this with
  | table T e => exact hs.at e hc
  | fix k e =>
    have none : ∀ i ν h, s.hist i ν ≠ some h := fun i ν h hh => by have := (hs.entry _ _ _ hh).2.1; simp [e] at this
    exact ⟨hs.clean, fun _ _ _ hh => absurd hh (none _ _ _), hs.live, fun i ν h => ⟨(hs.drawn i ν h).1, rfl⟩, hs.sent, hs.told,
      hs.sums, hs.passed, hs.shown⟩
  | draw i ν a b c => exact hs.runs (fun _ _ k => by rw [a] at k; cases k) (.inr ⟨rfl, a, b, c⟩)
  | stop T i ν e a => exact (hs.at e hc).stop a
  | send T i ν h o e a b => exact (hs.at e hc).after a b
  | pass i ν L j v y a b c => exact hs.pass a b c _


end Pingo.Powers.Proof
