import Gyre.Erasure.Proof.Tree
/-! # Erasure: each erasure points to a later node, and the last such node is whole -/
noncomputable section
namespace Gyre.Erasure
open Common Classical Polynomial Gyre.Party
variable {O : Oracles} {honest : Bytes → Prop} {root : Root} {h : History} {Q : Bytes → Bytes → ℕ → Fq[X]} (F : Fine O honest root h Q)

theorem exists_last {α : Type} (r : α → α → Prop) (tr : ∀ a b c, r a b → r b c → r a c) (ir : ∀ a, ¬ r a a) (p : α → Prop) :
    ∀ l : List α, (∃ a ∈ l, p a) → ∃ m ∈ l, p m ∧ ∀ a ∈ l, p a → ¬ r m a
  | [], ⟨_, m, _⟩ => nomatch m
  | x :: l, ⟨a, ha, pa⟩ => by
    by_cases more : ∃ a ∈ l, p a
    · obtain ⟨m, hm, pm, top⟩ := exists_last r tr ir p l more
      by_cases up : p x ∧ r m x
      · exact ⟨x, List.mem_cons_self, up.1, List.forall_mem_cons.2 ⟨fun _ => ir x, fun b hb pb q => top b hb pb (tr _ _ _ up.2 q)⟩⟩
      · exact ⟨m, List.mem_cons_of_mem _ hm, pm, List.forall_mem_cons.2 ⟨fun px q => up ⟨px, q⟩, top⟩⟩
    · obtain rfl : a = x := (List.mem_cons.1 ha).resolve_right fun q => more ⟨a, q, pa⟩
      exact ⟨a, List.mem_cons_self, pa, List.forall_mem_cons.2 ⟨fun _ => ir a, fun b hb pb => absurd ⟨b, hb, pb⟩ more⟩⟩
/-- The lengths of the earlier histories that have a store under the record digest `r`, and the least of them. -/
def times (h : History) (r : Bytes) : Set ℕ := {n | ∃ pre, pre <:+ h ∧ pre.length = n ∧ ∃ vk s, Stored pre vk s ∧ s.committee = r}
def first (h : History) (r : Bytes) : ℕ := sInf (times h r)
def Below (h : History) (c d : Committee) : Prop :=
  first h c.parent < first h d.parent ∨ first h c.parent = first h d.parent ∧ c.label < d.label
theorem Below.trans {a b c} (x : Below h a b) (y : Below h b c) : Below h a c := by
  rcases x with x | ⟨x, x'⟩ <;> rcases y with y | ⟨y, y'⟩
  exacts [.inl (x.trans y), .inl (x.trans_eq y), .inl (x.trans_lt y), .inr ⟨x.trans y, List.lt_trans x' y'⟩]
theorem Below.irrefl (a) : ¬ Below h a a := fun x => x.elim (lt_irrefl _) fun y => List.lt_irrefl _ y.2
include F
/-- A record on the tree is first stored under after its parent. -/
theorem Fine.later {vk s c} (st : Stored h vk s) (t : Tree O root h s.sharing.name s.committee) (k : Known O (calls O root h) c)
    (e : c.name O = s.committee) : first h c.parent < first h (c.name O) := by
  obtain ⟨pre, suf, len, vk', s', ⟨ev, he, st'⟩, hc⟩ := Nat.sInf_mem (s := times h (c.name O)) ⟨_, h, List.suffix_refl _, rfl, vk, s, st, e.symm⟩
  obtain ⟨pre', suf', al⟩ := (F.run.suffix suf).mem he
  have short := suf'.length_le
  rw [List.length_cons, len] at short
  by_cases z : c.parent = zeros 64
  · have : times h c.parent = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨p, sp, _, _, _, a, b⟩ => by
      obtain ⟨d, kd, e⟩ := F.record (a.mono sp.subset); exact kd.pos F.binding (e ▸ b.trans z)
    rw [first, this, Nat.sInf_empty]; unfold first; omega
  have suf'' := suf'.trans suf
  cases ev with
  | made _ _ d =>
    cases st'.2
    exact absurd ((k.alike F.binding ⟨al.2.1, al.2.2.1, asked (suf.subset he)⟩ (hc.symm.trans al.2.2.2.2)).parent.trans al.2.2.2.1) z
  | took =>
    cases st'.2
    obtain ⟨o, d, l, g, tk, m⟩ := F.took suf.subset he al
    have same : d.name O = c.name O := by rw [← hc, tk.share]
    have t' := F.moveSource (by rw [same, e]; exact t) m
    obtain ⟨c₀, P, N⟩ := F.node t'
    obtain ⟨-, -, v, s₀, a, b⟩ := F.stores suf'' al tk m t' N
    have : first h c.parent ≤ pre'.length := Nat.sInf_le ⟨pre', (List.suffix_cons ..).trans suf'', rfl, v, s₀, a,
      b.trans (m.parent.symm.trans (m.to.alike F.binding k same).parent)⟩
    unfold first at *; omega
  | _ => cases st'
/-- An erasure on the tree shows a later node of the tree under which all honest parties of its record have stored. -/
theorem Fine.erased {vk s oc x b} (he : .erased vk s oc x b ∈ h) (t : Tree O root h s.sharing.name s.committee) :
    ∃ c name, x.target = some c ∧ Known O (calls O root h) c ∧ Tree O root h name (c.name O) ∧
      (∀ j ∈ c.all, honest (key c j) → ∃ s', Stored h (key c j) s' ∧ s'.sharing.name = name ∧ s'.committee = c.name O) ∧
      ∀ d, Known O (calls O root h) d → d.name O = s.committee → Below h d c := by
  obtain ⟨pre, suf, -, held, sized, sz, rule, gb, tb⟩ := F.run.mem he
  have suf' := (List.suffix_cons ..).trans suf
  have st := held.stored.mono suf'.subset
  have moved : Moved O x b := by cases oc <;> exact rule.1
  obtain ⟨c, hc, o, ho, l, hl, valid, len, long, acks, gave⟩ := moved
  have m : Move O (calls O root h) x o c := ⟨valid, sized, fun _ q => asked he (List.mem_append_left _ (List.mem_append_right _ q)), ho, hc⟩
  have ask {a} (q : a ∈ bodyCalls O x b (proofSize x)) (n : a.1 ≠ 23) : a ∈ calls O root h :=
    asked he (List.mem_append_right _ (List.mem_filter.2 ⟨q, by simpa using n⟩))
  have ⟨src, order⟩ : Tree O root h o.name (x.who.name O) ∧ ∀ d, Known O (calls O root h) d → d.name O = s.committee → Below h d c := by
    cases oc with
    | none =>
      refine ⟨by rw [← rule.2.1, ← rule.2.2 o ho]; exact t, fun d k e => .inl ?_⟩
      rw [m.parent, ← rule.2.1, ← e]; exact F.later st t k e
    | some d =>
      obtain ⟨-, v, com, org, par⟩ := rule
      obtain ⟨par, lab⟩ := par c hc
      have k : Known O (calls O root h) d := ⟨v, sz d rfl, fun _ q => asked he (List.mem_append_left _ (List.mem_append_left _ q))⟩
      have := F.source t k com.symm (by rw [par, m.parent]; exact m.who.pos F.binding)
      refine ⟨by rwa [org o ho, par, m.parent] at this, fun d' k' e => ?_⟩
      have a := k'.alike F.binding k (e.trans com)
      exact .inr ⟨by rw [a.parent, par], a.label ▸ lab⟩
  obtain ⟨c₀, P, k₀, e₀, sh, -⟩ := F.node src
  obtain ⟨nd, sub⟩ := parties_some hl
  have many := few m.who.valid ((k₀.alike F.binding m.who e₀).fit sh.2.1) nd sub
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := l.filter fun j => honest (key x.who j)) (by omega)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_filter.1 hi).1
  have cnt : count x = c.keys.length := by rw [count, hc, Option.elim_some]
  obtain ⟨_, _, _, _, -, -, -, -, fit, -⟩ := F.giver suf' m src hl hk (by omega) (ask (body_asked hl hk).1 (by simp)) gb
    (by rw [List.getD_eq_getElem _ _ hk]; exact of_decide_eq_true (List.mem_filter.1 hi).2) (by rw [place, proofSize, cnt]; exact gave k hk)
  have all (j) (hj : j ∈ c.all) (hon : honest (key c j)) : ∃ s', Stored h (key c j) s' ∧
      s'.sharing.name = (made O (b.take 64) (cut b 64 64) o.rho o.t).name ∧ s'.committee = c.name O ∧ Tree O root h s'.sharing.name s'.committee := by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hj
    obtain ⟨me, y, j', link, b', s', ht, own, text⟩ := tb c hc o ho _ hj _ hon (by simpa only [List.getD_eq_getElem _ _ hn, receipt] using acks n hn)
    obtain ⟨pre', -, al⟩ := F.run.mem (suf'.subset ht)
    obtain ⟨o', c', l', g, tk, m'⟩ := F.took suf'.subset ht al
    have nm : s'.sharing.name = (made O (b'.take 64) (cut b' 64 64) o'.rho o'.t).name := by rw [tk.share]
    have := F.binding.inj (asked (suf'.subset ht) (List.mem_append_right _ (name_asked m'.old m'.next).2)) (ask (name_asked ho hc).2 (by simp))
      (nm ▸ text c' m'.next)
    obtain ⟨e1, e2⟩ := List.append_inj this (by simp only [made, F.pre.long])
    obtain ⟨e3, e4⟩ := m'.source F.binding m e2
    exact ⟨s', ⟨_, suf'.subset ht, own, rfl⟩, nm.trans e1, by rw [tk.share]; exact e2, .moved (suf'.subset ht) m'.old (by rwa [e3, e4])⟩
  have some := few m.to.valid fit (l := c.all) List.nodup_range' fun _ q => q
  obtain ⟨a1, a2, a3, -⟩ := m.to.valid
  rw [show c.all.length = c.keys.length from List.length_range' ..] at some
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (l := c.all.filter fun j => honest (key c j)) (by omega)
  obtain ⟨s', -, n', c', t'⟩ := all j (List.mem_filter.1 hj).1 (of_decide_eq_true (List.mem_filter.1 hj).2)
  exact ⟨c, _, hc, m.to, n' ▸ c' ▸ t', fun j hj hon => let ⟨s, a, b, c, _⟩ := all j hj hon; ⟨s, a, b, c⟩, order⟩
theorem Fine.safe : Safe O honest root h := by
  intro vk s st t
  by_cases held : Holds h vk s
  · exact .inl held
  let p (e : Event) : Prop := ∃ vk s, e.Erases vk s ∧ Tree O root h s.sharing.name s.committee
  let next : Event → Committee | .erased _ _ _ x _ => x.target.getD root.record | _ => root.record
  obtain ⟨e, he, ⟨vk₁, s₁, er, t₁⟩, top⟩ := exists_last (fun a b => Below h (next a) (next b)) (fun _ _ _ => Below.trans) (fun _ => Below.irrefl _) p h
    (by by_contra n; exact held (st.holds fun e he er => n ⟨e, he, vk, s, er, t⟩))
  cases e with
  | erased _ _ oc x b =>
    obtain ⟨rfl, rfl⟩ := er
    obtain ⟨c, name, hc, k, tc, all, -⟩ := F.erased he t₁
    obtain ⟨d, P, kd, ed, sh, good⟩ := F.node tc
    have a := kd.alike F.binding k ed
    refine .inr ⟨name, d, ed ▸ tc, ⟨kd.sized, kd.asked⟩, P, sh, fun j hj hon => ?_⟩
    obtain ⟨s', st', n', c'⟩ := all j (a.all ▸ hj) (a.key j ▸ hon)
    rw [← a.key] at st'
    have g := good _ _ st' n' c'
    refine ⟨s', st'.holds fun e' he' er' => ?_, n', key_inj kd.valid g.2.2.2.2.1 hj g.2.2.2.2.2.1, g⟩
    have t' : Tree O root h s'.sharing.name s'.committee := by rwa [n', c']
    cases e' with
    | erased _ _ oc' x' b' =>
      obtain ⟨rfl, rfl⟩ := er'
      obtain ⟨c₂, _, hc₂, -, -, -, order⟩ := F.erased he' t'
      exact top _ he' ⟨_, _, ⟨rfl, rfl⟩, t'⟩ (by simpa only [next, hc, hc₂, Option.getD_some] using order c k c'.symm)
    | _ => cases er'
  | _ => cases er
end Gyre.Erasure
