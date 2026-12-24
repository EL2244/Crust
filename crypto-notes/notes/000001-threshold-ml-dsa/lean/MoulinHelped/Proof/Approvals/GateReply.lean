import MoulinHelped.Proof.Approvals.GateStart
open Moulin.Proof
noncomputable section
namespace MoulinHelped.Approvals
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {d d' : Hosts G} {z z' : St G} {τ : Trace G} {l : Link G}

theorem fitted_eq {ρ x common private'} (t : l.task = .keygen ρ) (s : τ.party = l.party) (hm : G.committee l.party = ρ) (n : τ.n = l.n) (tr : l.attempts = 0)
    (u : l.cut common private' = some x) : τ.fitted common private' = coeffs l.task (l.common x { pk := fun _ => [] } 0 common).list := by
  obtain ⟨seat, t', parts, at', first, keys, nonce, rid, dg, nu, seeds, sent, runs, apart, n', start, tries, live, taken, last, aud, op⟩ := l
  simp only at t s hm n tr
  subst t hm tr
  have e : Link.cut ({ party := τ.party, task := .keygen (G.committee τ.party), parts := [], runBelow := .inl 0, first := 0, keys := 0, n := τ.n } : Link G)
      common private' = some x := by rw [s, n]; exact u
  unfold Trace.fitted
  simp only [e, Option.bind_some]
  rw [s]; rfl
theorem keyed_make {t : Task G} {ρ rho l key} (e : t = .keygen ρ) (u : Keyed t rho l key) :
    key.rho = rho ∧ key.t = Moulin.Proof.reduced fun c => (coeffs t l (c % (t.f + 1)) (c / (t.f + 1))).1 := by subst e; exact u
def Trace.stores (τ : Trace G) : Prop := τ.joins ∧ τ.n = if τ.makes then 30 else 7
theorem Tied.makes (T : Tied h d z τ l) : τ.makes ↔ ∃ ρ, l.task = .keygen ρ := by
  have := T.spent; revert this; cases l.task <;> simp +contextual [Spent]
theorem Tied.joins (T : Tied h d z τ l) (u : τ.makes) : τ.joins := by
  have := T.spent; revert this; cases l.task <;> simp +contextual [Spent, u]
theorem Tied.stores (T : Tied h d z τ l) (r : Reads o h z l) (op : l.isOpen) : τ.stores ↔ Stores l.task l.party l.n := by
  have sp := T.spent; have c := T.count; obtain ⟨ok, hj, -⟩ := r
  rw [Trace.stores, ← T.seat] at *
  generalize l.task = t at *
  cases t with
  | keygen ρ => simp [Stores, sp.1, sp.2.1, c rfl op]
  | batch => simp [Stores, sp.2]
  | reshare S key ρ =>
    have : τ.party ∈ G.members ρ ↔ τ.party ∉ S := ⟨fun a b => ok.2.2.2.1 ((mem_on.1 a).symm.trans (mem_on.1 (ok.1 b))),
      fun a => by simpa [Task.parties, Task.receivers, a] using (Finset.mem_sdiff.1 hj).1⟩
    simp [Stores, Task.receivers, sp.1, sp.2.1, c rfl op, this]
theorem Tied.toward (T : Tied h d z τ l) (r : Reads o h z l) (u : τ.joins) : (G.committee τ.party, τ.new) ∈ d.committees ∧ Toward τ.parts τ.new := by
  have sp := T.spent; obtain ⟨ok, hj, sh, v, K, ro, se, nm, r⟩ := r
  rw [← T.seat, ← T.parts] at *
  generalize l.task = t at *
  cases t with
  | keygen ρ =>
    have : G.committee τ.party = ρ := by simpa [Task.parties, Task.receivers, mem_on] using (Finset.mem_sdiff.1 hj).1
    exact ⟨this ▸ sp.2.2.1, sh, .inl ⟨v, K, se, by rw [sp.2.2.2.1, r.1]; rfl⟩⟩
  | batch => exact (sp.2 u).elim
  | reshare S key ρ =>
    have : G.committee τ.party = ρ := by simpa [Task.parties, Task.receivers, mem_on, sp.2.1.1 u] using (Finset.mem_sdiff.1 hj).1
    obtain ⟨new, r, -⟩ := r
    exact ⟨this ▸ sp.2.2.1, sh, .inr ⟨v, K, ro, se, nm, _, by rw [sp.2.2.2.1, r]; rfl⟩⟩
variable (h) in
def Trace.next (τ : Trace G) (common private' : Bytes) : Trace G :=
  let D := if τ.n = 0 then hashOf h "rid" (τ.parts ++ pieces (.replicate (common.length / 64) 64) common) else τ.digest
  let x := τ.fitted common private'; let w := G.f (G.committee τ.party) + 1
  { τ with
    r := if τ.makes ∧ τ.n = 24 then { τ.r with rho := rhoOf fun l => (x 0 l).1 }
      else if τ.makes ∧ τ.n = 26 then { τ.r with t := Moulin.Proof.reduced fun c => (x (c % w) (c / w)).1 } else τ.r
    n := τ.n + 1, digest := hashOf h "view" [D, common] }
variable (h) in
def Trace.inputs (τ : Trace G) (common : Bytes) : List Bytes := let p := τ.parts ++ pieces (.replicate (common.length / 64) 64) common
  if τ.n = 0 then [encode [label "view", hashOf h "rid" p, common], encode (label "rid" :: p)] else [encode [label "view", τ.digest, common]]
variable {common private' : Bytes}
theorem next_r (u : ¬ τ.makes) : (τ.next h common private').r = τ.r := by simp [Trace.next, u]
theorem Tied.next_rooted (T : Tied h d z τ l) (s : Grows d d') (m : τ.inputs h common ⊆ d'.seen) :
    Rooted h d'.seen τ.parts (τ.next h common private').digest := by
  by_cases n : τ.n = 0 <;> simp only [Trace.next, Trace.inputs, n, if_true, if_false] at m ⊢
  · exact .view _ _ (.rid _ (m (by simp))) (m (by simp))
  · exact .view _ _ ((T.rooted n).mono s.seen) (m (by simp))
theorem spent_after {t : Task G} (k : t.slots ≠ 0) (u : Spent d τ t) : Spent d τ t.afterCommit := by
  obtain ⟨S, key, K, k', w, T, rfl⟩ := Task.packed k; exact u
theorem Tied.next (T : Tied h d z τ l) (s : Grows d d') (m : τ.inputs h common ⊆ d'.seen) {l' : Link G} (e1 : l'.party = l.party)
    (e2 : l'.parts = l.parts) (e3 : l'.task = l.task ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit) (c : l.task.attempts = 0 → l'.isOpen → τ.n + 1 = l'.n)
    (r : l.task.attempts = 0 → l'.n ≠ 0 → ∃ nb, encode (label "rid" :: (l.parts ++ nb)) ∈ d'.seen ∧ l'.sid = hashOf h "rid" (l.parts ++ nb))
    (ρ : τ.makes → l'.isOpen → 25 ≤ l'.n → (τ.next h common private').r.rho = rhoSeen z'.2 l')
    (lt : τ.makes → l'.isOpen → 27 ≤ l'.n → (τ.next h common private').r.t =
      Moulin.Proof.reduced fun c => (coeffs l'.task (listSeen z'.2 l') (c % (l'.task.f + 1)) (c / (l'.task.f + 1))).1) :
    Tied h d' z' (τ.next h common private') l' :=
  have tt : l'.task.attempts = l.task.attempts := e3.elim (congrArg _ ·) fun u => u.2 ▸ Task.after_tries _
  have sp : Spent d' (τ.next h common private') l.task := T.spent.mono s rfl rfl rfl rfl rfl next_r
  ⟨T.seat.trans e1.symm, T.parts.trans e2.symm, e3.elim (· ▸ sp) fun u => u.2 ▸ spent_after u.1 sp,
    fun u => next_r (h := h) (mt T.joins u) ▸ s.disk (T.own u), fun u => c (tt ▸ u), fun u n => by rw [e2]; exact r (tt ▸ u) n, ρ,
    lt, fun _ => T.next_rooted s m⟩

variable {I : St G → Prop} (hI : ∀ z, I z → WireFacts o h z) (hs : ∀ x z y z', I z → Makes k o h x z y z' → I z' ∧ Wrote o h x z y z')
  (i : I z)
include hI hs i
theorem reply_tail {c : ℕ} (e : d.traces[c]? = some τ) (free : τ.stores → d.read k (k.host τ.party) τ.new = none) :
    let τ' := τ.next h common private'; let d₁ : Hosts G := { d.saw (τ.inputs h common) with traces := d.traces.set c τ' }
    ∀ y z', Makes k o h (.reply c common private') z y z' → I z' ∧ if τ.stores ∧ ∃ b ∈ y, 1 < b.length then Keeps k o h d z
      { d₁.saw [keyIn o h τ'.r, imageIn o τ'.r] with disk := (τ.party, ⟨τ.new, τ'.digest, τ'.r.rho, τ'.r.t, τ'.r.name⟩) :: d.disk } z'
    else Keeps k o h d z d₁ z' := fun y z' mk => by
  obtain ⟨i', r, bg, rs, u⟩ := hs _ _ _ _ i mk
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have tied {d'} (g : Good k o h d z) (s : Grows d d') (t : d'.traces = d.traces.set c (τ.next h common private')) {l'}
      (t' : z'.1.links = z.1.links.set c l') (T : Tied h d' z' (τ.next h common private') l') : TiedAll h d' z' :=
    g.tied_at s c (by simp [t, t', g.traces.1]) (fun c' n => by simp [t, t', List.getElem?_set_ne n.symm]) rs fun _ _ a b => by
      rw [t, List.getElem?_set_self lt] at a; rw [t', List.getElem?_set_self (g.traces.1 ▸ lt)] at b; cases a; cases b; exact T
  have s₁ : Grows d { d.saw (τ.inputs h common) with traces := d.traces.set c (τ.next h common private') } :=
    ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, List.subset_append_right ..⟩
  refine ⟨i', ?_⟩
  rcases u with ⟨rfl, u, v, cl⟩ | ⟨l, l', x, b, hl, op, ct, rfl, hl', e1, e2, te, -, tr, er, -, eρ, eT, st⟩
  · rw [if_neg (by simp)]
    refine ⟨s₁.seen, fun n g => ?_⟩
    obtain ⟨l, hl, T⟩ := g.link e
    have : z'.1.links = z.1.links.set c { l with isOpen := false } := by
      rcases v with v | ⟨l₁, a, v⟩
      · have := cl l (v ▸ hl); rw [v, ← this]
        obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 hl
        exact (List.set_getElem_self a).symm
      · rw [hl] at a; cases a; exact v
    exact g.moves s₁ (g.same_rosters s₁ rfl r) rfl (by rw [u]) (fun _ => id) rfl (fun j m u => g.began j m (bg j m u)) (fun _ m _ => .inl m)
      (tied g s₁ rfl this (T.next s₁ (List.subset_append_left ..) rfl rfl (.inl rfl) (fun _ a => by simp at a)
        (fun a b => (T.rid a b).imp fun _ v => ⟨s₁.seen v.1, v.2⟩) (fun _ a => by simp at a) fun _ a => by simp at a))
  have rd := (hI z i).links l (List.mem_of_getElem? hl)
  have en : l.task.attempts = 0 → l'.n = l.n + 1 := fun a => te.elim And.right fun u => absurd (Task.plain_of_tries rd.1 a) u.1
  have fit (T : Tied h d z τ l) (mk : τ.makes) : τ.n = l.n ∧ l.task.f = G.f (G.committee τ.party) ∧ (l.task matches .keygen _) ∧
      τ.fitted common private' = coeffs l.task (l.common x { pk := fun _ => [] } 0 common).list := by
    obtain ⟨ρ, t⟩ := T.makes.1 mk
    have hm : G.committee l.party = ρ := by simpa [t, honest, Task.parties, Task.receivers, mem_on] using (Finset.mem_sdiff.1 rd.2.1).1
    have n := T.count (t ▸ rfl) op
    exact ⟨n, by rw [t, T.seat, hm]; rfl, by rw [t], fitted_eq t T.seat hm n (tr (t ▸ rfl)) ct⟩
  have nx {d'} (T : Tied h d z τ l) (s : Grows d d') (m : τ.inputs h common ⊆ d'.seen) : Tied h d' z' (τ.next h common private') l' := by
    refine T.next s m e1 e2 (te.imp And.left fun u => ⟨u.1, u.2.1⟩) (fun a _ => by rw [en a, T.count a op]) (fun a _ => ?_)
      (fun mk op' n => ?_) fun mk op' n => ?_
    · by_cases n : l.n = 0
      · exact ⟨_, m (by simp only [Trace.inputs, T.count a op, n, T.parts, if_true]; exact .tail _ (.head _)), by rw [er, if_pos n]⟩
      · rw [er, if_neg n]; exact (T.rid a n).imp fun _ v => ⟨s.seen v.1, v.2⟩
    · obtain ⟨a1, -, a3, a4⟩ := fit T mk
      have e' := en (by obtain ⟨ρ, t⟩ := T.makes.1 mk; rw [t]; rfl)
      rw [eρ a3 op' (by omega)]
      by_cases n' : l.n = 24
      · simp only [Trace.next, mk, a1, n', true_and, if_true, a4]; rfl
      · rw [if_neg n', ← T.rho mk op (by omega)]
        simp only [Trace.next, a1, n', and_false, if_false]; split <;> rfl
    · obtain ⟨a1, a2, a3, a4⟩ := fit T mk
      have mt : l.task.attempts = 0 := by obtain ⟨ρ, t⟩ := T.makes.1 mk; rw [t]; rfl
      have e' := en mt
      have tt' : l'.task = l.task := te.elim And.left fun u => absurd (Task.plain_of_tries rd.1 mt) u.1
      rw [eT a3 op' (by omega), tt']
      have n24 : ¬ (τ.makes ∧ τ.n = 24) := fun u => by have := u.2; omega
      by_cases n' : l.n = 26
      · have n26 : τ.makes ∧ τ.n = 26 := ⟨mk, by omega⟩
        simp only [Trace.next, if_neg n24, if_pos n26, a4, ← a2, if_pos n']
      · have n26 : ¬ (τ.makes ∧ τ.n = 26) := fun u => by have := u.2; omega
        rw [if_neg n', ← T.lst mk op (by omega)]
        simp only [Trace.next, if_neg n24, if_neg n26]
  split_ifs with sto
  · obtain ⟨sto, b', hb, nb⟩ := sto; cases hb
    set d₂ : Hosts G := { Hosts.saw _ _ with disk := _ }
    have s : Grows d d₂ := ⟨fun _ => id, List.subset_cons_self .., fun _ => id, fun _ => id, fun _ m => by simp [d₂, Hosts.saw, m]⟩
    refine ⟨s.seen, fun n g => ?_⟩
    have T := g.traces.2 c τ l e hl
    have ins : τ.inputs h common ⊆ d₂.seen := fun _ m => by simp [d₂, Hosts.saw, m]
    rw [if_pos ⟨(T.stores rd op).1 sto, nb⟩] at st
    obtain ⟨key, pb, ky⟩ := st
    obtain ⟨tw, tw'⟩ := T.toward rd sto.1
    refine ⟨g.same_rosters s rfl r, tied g s rfl hl' (nx T s ins), pb ▸ .cons ⟨T.seat, ?_⟩ g.disk, fun x m => ?_,
      .cons (fun x m u => read_none (free sto) x m ⟨u.1.symm, u.2.symm⟩) g.apart, fun x m a => (g.grants x m a).imp fun _ v => ⟨v.1, s.disk v.2⟩,
      g.old s, fun j m u => g.began j m (bg j m u), fun x m a => (g.opened x m a).imp fun _ v => v.mono s⟩
    · by_cases mk : τ.makes
      · obtain ⟨a1, a2, -, a4⟩ := fit T mk
        have n30 : τ.n = 30 := by simpa [mk] using sto.2
        obtain ⟨ρ, t⟩ := T.makes.1 mk
        have ρe := T.rho mk op (by omega)
        have Te := T.lst mk op (by omega)
        have ky := keyed_make t ky
        have n24 : ¬ (τ.makes ∧ τ.n = 24) := fun u => by have := u.2; omega
        have n26 : ¬ (τ.makes ∧ τ.n = 26) := fun u => by have := u.2; omega
        simp only [Trace.next, if_neg n24, if_neg n26]
        exact ⟨ρe.trans ky.1.symm, Te.trans ky.2.symm⟩
      · have sp := T.spent; have := sto.1
        rw [next_r mk]; revert sp ky; cases l.task <;> simp +contextual [Spent, Keyed, mk, this]
    · rcases List.mem_cons.1 m with rfl | m
      exacts [⟨tw, List.mem_cons_self, _, tw', T.next_rooted (private' := private') s ins⟩, (g.filed x m).mono s]
  · refine ⟨s₁.seen, fun n g => ?_⟩
    have T := g.traces.2 c τ l e hl
    rw [if_neg fun u => sto ⟨(T.stores rd op).2 u.1, b, rfl, u.2⟩] at st
    exact g.moves s₁ (g.same_rosters s₁ rfl r) rfl st (fun _ => id) rfl (fun j m u => g.began j m (bg j m u)) (fun _ m _ => .inl m)
      (tied g s₁ rfl hl' (nx T s₁ (List.subset_append_left ..)))
theorem reply_keeps (c common private') : Wp k o h (act k (.reply c common private')) d z fun _ d' z' => I z' ∧ Keeps k o h d z d' z' := by
  simp only [act, respond, wp_bind, wp_get]
  split
  swap; · exact wp_failure.2 ⟨i, keeps_refl⟩
  rename_i τ e
  simp only [wp_bind, wp_need]
  refine ⟨fun _ => ?_, fun _ => ⟨i, keeps_refl⟩⟩
  rw [wp_ite]
  refine ⟨fun _ => ?_, fun fr => ?_⟩
  · simp only [wp_bind, wp_set, wp_failure]
    have s : Grows d { d with traces := d.traces.set c { τ with live := false } } := ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩
    refine ⟨i, s.seen, fun _ g => g.moves s g.rosters rfl rfl (fun _ => id) rfl g.began (fun _ m _ => .inl m) (g.tied_at s c (by simp [g.traces.1])
      (fun c' n => ⟨List.getElem?_set_ne n.symm, rfl⟩) (fun _ _ _ _ => ⟨rfl, rfl⟩) fun _ l a b => ?_)⟩
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1] at a; cases a
    exact (g.traces.2 c τ l e b).mono s _ _ id rfl rfl
  have tail := reply_tail (common := common) (private' := private') hI hs i e fun u => by_contra fun v => fr ⟨u, v⟩
  have fin : Wp k o h (do
      let y ← pass (.reply c common private') id
      if τ.stores ∧ 1 < y.length then
        let τ' := τ.next h common private'
        let _ ← τ'.r.keyHash
        modify fun s => { s with disk := (τ.party, ⟨τ.new, τ'.digest, τ'.r.rho, τ'.r.t, τ'.r.name⟩) :: s.disk }
      pure y) { d.saw (τ.inputs h common) with traces := d.traces.set c (τ.next h common private') } z
      fun _ d' z' => I z' ∧ Keeps k o h d z d' z' := by
    simp only [wp_bind, wp_pass, id]
    intro y z' mk
    obtain ⟨i', u⟩ := tail y z' mk
    cases y with
    | none => exact ⟨i', by simpa using u⟩
    | some y =>
      simp only [wp_ite, wp_bind, wp_keyHash, wp_modify, wp_pure]
      exact ⟨fun a => ⟨i', by rwa [if_pos ⟨a.1, y, rfl, a.2⟩] at u⟩, fun a => ⟨i', by rwa [if_neg fun ⟨b, _, c, e⟩ => a ⟨b, by cases c; exact e⟩] at u⟩⟩
  by_cases n : τ.n = 0
  · rw [if_pos n]; simp only [wp_bind, wp_hashed, wp_modify]
    simp only [wp_bind, wp_ite, Trace.next, Trace.inputs, if_pos n] at fin ⊢; exact fin
  · rw [if_neg n]; simp only [wp_bind, wp_hashed, wp_modify, wp_pure]
    simp only [wp_bind, wp_ite, Trace.next, Trace.inputs, if_neg n] at fin ⊢; exact fin
end MoulinHelped.Approvals
