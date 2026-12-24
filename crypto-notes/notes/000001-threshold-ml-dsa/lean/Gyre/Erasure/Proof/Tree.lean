import Gyre.Erasure.Proof.Gift
/-! # Erasure: all shares on the tree are true -/
noncomputable section
namespace Gyre.Erasure
open Common Classical Polynomial Gyre.Party
variable {O : Oracles} {honest : Bytes → Prop} {root : Root} {h : History}

/-- The premises, with the polynomials `Q` of the givers' tapes. -/
structure Fine (O : Oracles) (honest : Bytes → Prop) (root : Root) (h : History) (Q : Bytes → Bytes → ℕ → Fq[X]) : Prop where
  (run : Run O honest (MayEraseAbandoned O) h) (pre : Premises O honest root (fun _ => Eq) h)
  (shared : ∀ vk s x sid V τ, .gave vk s x sid V τ ∈ h → Tree O root h s.sharing.name s.committee →
    ∀ m < x.values, (Q sid V m).natDegree ≤ x.who.f ∧ τ m = (Q sid V m).eval (s.party : Fq))
variable {Q : Bytes → Bytes → ℕ → Fq[X]} (F : Fine O honest root h Q)
theorem Run.suffix {ab} {g : History} (r : Run O honest ab h) (s : g <:+ h) : Run O honest ab g := by
  obtain ⟨t, rfl⟩ := s
  induction t with
  | nil => exact r
  | cons _ _ ih => exact ih r.1
theorem asked {e} (he : e ∈ h) : e.calls O ⊆ calls O root h := fun _ ha => List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, ha⟩)
theorem few {c : Committee} (v : c.Valid O) (fit : Fit honest c) {l : List ℕ} (nd : l.Nodup) (sub : ∀ a ∈ l, a ∈ c.all) :
    l.length ≤ (l.filter fun j => honest (key c j)).length + c.f := by
  have : ((l.filter fun j => !decide (honest (key c j))).map (key c)).Subperm (c.keys.filter fun k => ¬ honest k) :=
    List.Nodup.subperm ((nd.filter _).map_on fun a ha b hb => key_inj v (sub a (List.mem_filter.1 ha).1) (sub b (List.mem_filter.1 hb).1))
      fun k hk => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
        exact List.mem_filter.2 ⟨key_mem (sub a (List.mem_filter.1 ha).1), by simpa using (List.mem_filter.1 ha).2⟩
  have := this.length_le.trans fit
  rw [List.length_map] at this
  rw [List.length_eq_length_filter_add fun j => decide (honest (key c j))]; omega
theorem body_asked {x : Task} {b size l k} (hl : parties b 128 x.who.all = some l) (hk : k < l.length) :
    (22, given O x (b.take 128) (cut b (place l.length k size) (64 * count x))) ∈ bodyCalls O x b size ∧
    (23, cut b (place l.length k size + proofSize x) (size - proofSize x)) ∈ bodyCalls O x b size := by
  simp only [bodyCalls, hl, Option.elim_some, List.mem_append, List.mem_flatMap, List.mem_range]
  exact ⟨.inr ⟨k, hk, List.mem_cons_self⟩, .inr ⟨k, hk, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
theorem name_asked {x : Task} {b size o c} (ho : x.sharing = some o) (hc : x.target = some c) :
    (5, b.take 64 ++ cut b 64 64 ++ keyName O o.rho o.t) ∈ bodyCalls O x b size ∧
    (25, receipt O (made O (b.take 64) (cut b 64 64) o.rho o.t).name c) ∈ bodyCalls O x b size := by
  simp only [bodyCalls, ho, hc, Option.elim_some, List.mem_append, List.mem_cons, true_or, or_true, and_self]
/-- The record, the polynomials and the shares of a node. -/
def Node (O : Oracles) (honest : Bytes → Prop) (root : Root) (h : History) (name r : Bytes) (c : Committee) (P : Fin (5 * 256) → Fq[X]) : Prop :=
  Known O (calls O root h) c ∧ c.name O = r ∧ Shares O honest root c P ∧
    ∀ vk s, Stored h vk s → s.sharing.name = name → s.committee = r → Good O root c P vk s
include F
theorem Fine.binding : Binding O (calls O root h) :=
  ⟨F.pre.long, fun a a' => (F.pre.binds _ _ a).2 _ a', fun a => (F.pre.binds _ _ a).1 rfl⟩
theorem Fine.rootKnown : Known O (calls O root h) root.record :=
  ⟨F.pre.generated.1.1, F.pre.generated.2.1, List.subset_append_left ..⟩
theorem Fine.took {me x j link b s} {g pre : History} (sub : g ⊆ h) (he : .took me x j link b s ∈ g)
    (al : Allowed O honest (MayEraseAbandoned O) pre (.took me x j link b s)) :
    ∃ o c l d, Took O me x j link b s o c l d ∧ Move O (calls O root h) x o c := by
  obtain ⟨-, sized, ⟨_, r⟩, -⟩ := al
  obtain ⟨o, c, l, d, t⟩ := took_of r
  exact ⟨o, c, l, d, t, t.valid, sized, fun _ q => asked (sub he) (List.mem_append_left _ q), t.old, t.next⟩
/-- Each stored share names a record of the history. -/
theorem Fine.record {vk s} (a : Stored h vk s) : ∃ c, Known O (calls O root h) c ∧ s.committee = c.name O := by
  obtain ⟨e, he, st⟩ := a
  obtain ⟨pre, -, al⟩ := F.run.mem he
  cases e with
  | made _ _ c => cases st.2; exact ⟨c, ⟨al.2.1, al.2.2.1, asked he⟩, al.2.2.2.2⟩
  | took => cases st.2; obtain ⟨o, c, l, d, t, m⟩ := F.took (List.Subset.refl _) he al; exact ⟨c, m.to, by rw [t.share]⟩
  | _ => cases st
/-- A record on the tree with a parent comes from the node that it names. -/
theorem Fine.source {name r c} (t : Tree O root h name r) (k : Known O (calls O root h) c) (e : c.name O = r) (ne : c.parent ≠ zeros 64) :
    Tree O root h c.origin c.parent := by
  cases t with
  | root => exact absurd ((k.alike F.binding F.rootKnown e).parent.trans F.pre.generated.2.2.1) ne
  | moved he ho t =>
    obtain ⟨pre, -, al⟩ := F.run.mem he
    obtain ⟨o, c', l, d, tk, m⟩ := F.took (List.Subset.refl _) he al
    cases m.old.symm.trans ho
    have a := k.alike F.binding m.to (by rw [e, tk.share])
    rwa [a.origin, a.parent, m.origin, m.parent]
theorem Fine.moveSource {name x o c} (t : Tree O root h name (c.name O)) (m : Move O (calls O root h) x o c) :
    Tree O root h o.name (x.who.name O) :=
  m.origin ▸ m.parent ▸ F.source t m.to rfl (m.parent ▸ m.who.pos F.binding)
/-- An honest giver whose signature verifies held its share of the task's sharing, and gave for this task. -/
theorem Fine.giver {x o c b size l k} {pre : History} (suf : pre <:+ h) (m : Move O (calls O root h) x o c)
    (t : Tree O root h o.name (x.who.name O)) (hl : parties b 128 x.who.all = some l) (hk : k < l.length) (long : 128 ≤ b.length)
    (ask : (22, given O x (b.take 128) (cut b (place l.length k size) (64 * count x))) ∈ calls O root h)
    (gb : GaveBefore O honest pre x b size) (hon : honest (key x.who (l.getD k 0)))
    (sig : Gave O x (l.getD k 0) b (place l.length k size) (count x)) :
    ∃ s y τ d, .gave (key x.who (l.getD k 0)) s y (b.take 64) (cut b 64 64) τ ∈ h ∧ Stored pre (key x.who (l.getD k 0)) s ∧
      y.target = some d ∧ Alike d c ∧ Fit honest c ∧ s.sharing = o ∧ s.committee = x.who.name O ∧ s.wide = x.wide ∧ s.party = l.getD k 0 ∧
      digests O s y (b.take 64) (cut b 64 64) τ = cut b (place l.length k size) (64 * count x) ∧
      ∀ n < c.f * 1280, (Q (b.take 64) (cut b 64 64) n).natDegree ≤ x.who.f ∧ τ n = (Q (b.take 64) (cut b 64 64) n).eval (s.party : Fq) := by
  obtain ⟨s, y, sid, V, τ, he, e⟩ := gb l hl k hk hon sig
  obtain ⟨pre', suf', -, held, valid, sized, kind, ls, lv, party, own, old, com, wide⟩ := (F.run.suffix suf).mem he
  have he' := suf.subset he
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (valid.2.1.2 kind)
  have n : Move O (calls O root h) y s.sharing d := ⟨valid, sized, fun _ q => asked he' (List.mem_append_left _ q), old, hd⟩
  obtain ⟨nm, rfl, rfl, dd⟩ := signed_same F.binding long ls lv (asked he' (List.mem_append_right _ List.mem_cons_self)) ask e
  obtain ⟨who, rfl, w, next⟩ := n.same F.binding m nm
  have a := n.to.alike F.binding m.to next
  have a' := n.who.alike F.binding m.who who
  have t' : Tree O root h s.sharing.name s.committee := by rwa [com, who]
  have mem : l.getD k 0 ∈ x.who.all := (parties_some hl).2 _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _)
  refine ⟨s, y, τ, d, he', held.mono (before suf'), hd, a, a.fit (F.pre.careful _ _ _ _ _ _ he' t' d hd), rfl, com.trans who, wide.trans w,
    key_inj m.who.valid (a'.all ▸ party) mem (by rw [← a'.key, own]), dd, fun i hi => ?_⟩
  exact a'.f ▸ F.shared _ _ _ _ _ _ he' t' i (by simpa only [Task.values, kind, hd, Option.elim_some, a.f] using hi)
omit F in
/-- The polynomials of the next sharing. -/
def nextPoly (root : Root) (q : ℕ → Fq[X]) (f : ℕ) (i : Fin (5 * 256)) : Fq[X] :=
  C ((root.poly i).eval 0) + ∑ k ∈ Finset.range f, C ((q (1280 * k + i)).eval 0) * X ^ (k + 1)
/-- A newcomer on a task from a node of the tree stores a true share, after an honest giver held one. -/
theorem Fine.stores {me x j link b s o c l d c₀ P} {pre : History} (suf : .took me x j link b s :: pre <:+ h)
    (al : Allowed O honest (MayEraseAbandoned O) pre (.took me x j link b s)) (tk : Took O me x j link b s o c l d)
    (m : Move O (calls O root h) x o c) (t : Tree O root h o.name (x.who.name O)) (N : Node O honest root h o.name (x.who.name O) c₀ P) :
    Fit honest c ∧ Good O root c (nextPoly root (Q (b.take 64) (cut b 64 64)) c.f) me.vk s ∧
      ∃ vk s', Stored pre vk s' ∧ s'.committee = x.who.name O := by
  have he : Event.took me x j link b s ∈ h := suf.subset List.mem_cons_self
  have suf' := (List.suffix_cons ..).trans suf
  obtain ⟨k₀, e₀, sh, good⟩ := N
  have a₀ := k₀.alike F.binding m.who e₀
  obtain ⟨nd, sub⟩ := parties_some tk.givers
  have nd' := nd.sublist tk.sub
  have inside : ∀ a ∈ d.map (·.1), a ∈ x.who.all := fun a ha => sub a (tk.sub.subset ha)
  have many := few m.who.valid (a₀.fit sh.2.1) nd' inside
  rw [List.filter_map, List.length_map, List.length_map] at many
  have := tk.many
  set p : ℕ × List Fq → Bool := (fun j => decide (honest (key x.who j))) ∘ (·.1)
  have each (a) (ha : a ∈ d) (hp : p a) : ∃ s' τ, Stored pre (key x.who a.1) s' ∧ Fit honest c ∧ s'.sharing = o ∧ s'.committee = x.who.name O ∧
      s'.wide = x.wide ∧ s'.party = a.1 ∧ (∀ i < 1280, a.2.getD i 0 = (gift c.f s'.s1 τ j).getD i 0) ∧
      ∀ n < c.f * 1280, (Q (b.take 64) (cut b 64 64) n).natDegree ≤ x.who.f ∧ τ n = (Q (b.take 64) (cut b 64 64) n).eval (s'.party : Fq) := by
    obtain ⟨k, hk, e, un⟩ := tk.opened a ha
    have ask := body_asked (O := O) (size := giftSize x) tk.givers hk
    obtain ⟨s', y, τ, c', hg, st, hy, al', fit, so, sc, sw, sp, dd, tape⟩ := F.giver suf' m t tk.givers hk tk.long
      (asked he (List.mem_append_right _ ask.1)) al.2.2.2 (by rw [e]; exact of_decide_eq_true hp) (e ▸ (unwrap_some un).2.1)
    rw [e] at st sp
    exact ⟨s', τ, st, fit, so, sc, sw, sp, fun i hi => opens_true F.binding m.next hy al' tk.party tk.link_eq dd
      (fun q hq => asked hg (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))))
      (asked he (List.mem_append_right _ ask.2)) (F.pre.opens _ _ _ _ _ _ _ _ _ _ _ _ hg he c' hy ((al'.link j (al'.all ▸ tk.party)).trans tk.link_eq.symm)) (sp ▸ un) hi, tape⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (l := d.filter p) (by omega)
  obtain ⟨s₁, τ₁, st₁, fit, so₁, sc₁, sw₁, -, -, tape₁⟩ := each a (List.mem_filter.1 ha).1 (List.mem_filter.1 ha).2
  have g₁ := good _ _ (st₁.mono suf'.subset) (by rw [so₁]) sc₁
  refine ⟨fit, ?_, _, _, st₁, sc₁⟩
  rw [tk.share]
  refine ⟨so₁ ▸ g₁.1, so₁ ▸ g₁.2.1, sw₁ ▸ g₁.2.2.1, rfl, tk.party, tk.own, tk.link_eq, fun i => ?_⟩
  have idx {k} (hk : k ∈ Finset.range c.f) : 1280 * k + i < c.f * 1280 := by have := Finset.mem_range.1 hk; have := i.2; omega
  have := decoded nd' (fun a ha => by have := (mem_all.1 (inside _ (List.mem_map_of_mem ha))).2; have := m.who.valid.2.2.2.1; omega) tk.on p
    (by omega) i.2 (F := P i + ∑ k ∈ Finset.range c.f, C ((j : Fq) ^ (k + 1)) * Q (b.take 64) (cut b 64 64) (1280 * k + i))
    ((natDegree_add_le ..).trans (max_le (a₀.f ▸ (sh.2.2 i).1) (natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_le ..).trans (tape₁ _ (idx hk)).1))) fun a ha hp => by
      obtain ⟨s', τ, st, -, so, sc, -, sp, val, tape⟩ := each a ha hp
      have g := good _ _ (st.mono suf'.subset) (by rw [so]) sc
      rw [val i i.2, gift, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn, eval_add, eval_finsetSum, ← sp,
        ← g.2.2.2.2.2.2.2 i]
      refine congrArg (s'.s1 i + ·) (Finset.sum_congr rfl fun k hk => ?_)
      rw [eval_mul, eval_C, ← (tape _ (idx hk)).2]
  dsimp only
  rw [this]
  simp only [nextPoly, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, (sh.2.2 i).2, mul_comm]
theorem Fine.node {name r} (t : Tree O root h name r) : ∃ c P, Node O honest root h name r c P := by
  induction t with
  | root =>
    refine ⟨_, _, F.rootKnown, rfl, F.pre.generated.1, fun vk s ⟨e, he, st⟩ hn hc => ?_⟩
    obtain ⟨pre, -, al⟩ := F.run.mem he
    cases e with
    | made => obtain ⟨rfl, rfl⟩ := st; exact F.pre.generated.2.2.2 _ _ _ he hn hc
    | took =>
      cases st.2
      obtain ⟨o, c, l, d, tk, m⟩ := F.took (List.Subset.refl _) he al
      have a := m.to.alike F.binding F.rootKnown (by rw [← hc, tk.share])
      exact absurd (m.parent.symm.trans (a.parent.trans F.pre.generated.2.2.1)) (m.who.pos F.binding)
    | _ => cases st
  | @moved me x j link b s old he ho t ih =>
    obtain ⟨c₀, P, N⟩ := ih
    obtain ⟨pre, suf, al⟩ := F.run.mem he
    obtain ⟨o, c, l, d, tk, m⟩ := F.took (List.Subset.refl _) he al
    cases m.old.symm.trans ho
    have sc : s.committee = c.name O := by rw [tk.share]
    refine ⟨c, nextPoly root (Q (b.take 64) (cut b 64 64)) c.f, m.to, sc.symm, ⟨m.to.valid, (F.stores suf al tk m t N).1, fun i => ⟨?_, ?_⟩⟩,
      fun vk s' ⟨e, he', st⟩ hn hc => ?_⟩
    · exact (natDegree_add_le ..).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun k hk =>
        (natDegree_C_mul_X_pow_le ..).trans (Finset.mem_range.1 hk)))
    · simp [nextPoly, eval_finsetSum]
    obtain ⟨pre', suf', al'⟩ := F.run.mem he'
    cases e with
    | made _ _ c' =>
      cases st.2
      have a := m.to.alike F.binding ⟨al'.2.1, al'.2.2.1, asked he'⟩ (by rw [← sc, ← hc, al'.2.2.2.2])
      exact absurd (m.parent.symm.trans (a.parent.trans al'.2.2.2.1)) (m.who.pos F.binding)
    | took me' x' j' link' b' =>
      obtain ⟨rfl, rfl⟩ := st
      obtain ⟨o', c', l', d', tk', m'⟩ := F.took (List.Subset.refl _) he' al'
      have same : c'.name O = c.name O := by rw [← sc, ← hc, tk'.share]
      obtain ⟨e1, e2⟩ := m'.source F.binding m same
      have g := (F.stores suf' al' tk' m' (by rwa [e1, e2]) (c₀ := c₀) (P := P) (by rwa [e1, e2])).2.1
      have a := m'.to.alike F.binding m.to same
      have heads := F.binding.inj (asked he' (List.mem_append_right _ (name_asked m'.old m'.next).1))
        (asked he (List.mem_append_right _ (name_asked m.old m.next).1)) (by rw [tk'.share, tk.share] at hn; exact hn)
      have := tk.long; have := tk'.long
      obtain ⟨heads, -⟩ := List.append_inj heads (by simp [cut]; omega)
      obtain ⟨h1, h2⟩ := List.append_inj heads (by simp; omega)
      rw [h1, h2, a.f] at g
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := g
      exact ⟨g1, g2, g3, g4.trans same, a.all ▸ g5, a.key _ ▸ g6, g7.trans (a.link _ g5), g8⟩
    | _ => cases st
end Gyre.Erasure
