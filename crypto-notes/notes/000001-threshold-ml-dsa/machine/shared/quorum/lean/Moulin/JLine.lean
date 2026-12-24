import Moulin.JFace
/-! Processes with one public past stay on one line. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {U : Setup} {o : Ops} {P Q : SP} {π : Pub} {e : Entry} {inp msg : Bytes} {x : Nxt}

theorem pub_iff : pubOf P = pubOf Q ↔ pub P = pub Q := by
  simp only [pubOf, pub, Prod.mk.injEq, Pub.mk.injEq]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14.1, h15, h, h14.2⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h, h16⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ⟨h14, h16⟩, h15, h⟩⟩

/-- The log along the public successors. -/
noncomputable def plog (o : Ops) (U : Setup) (π : Pub) : List Call → List REv
  | [] => []
  | c :: l => match next o U π c.e c.inp c.msg with
    | none => plog o U π l
    | some x => logP o π c.e c.inp c.msg x ++ if c.e = .close ∨ x.2.1 = .report then [] else plog o U x.1 l
theorem logged_stuck (hI : SInv U P) (h : Stuck P) (l : List Call) : logged U o P l = [] := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [logged, stuck_call hI h]; exact ih
theorem logged_sub (hI : SInv U P) (l : List Call) (hl : Loud U o P l) : logged U o P l ⊆ plog o U (pub P) l := by
  induction l generalizing P with
  | nil => exact List.Subset.refl _
  | cons c l ih =>
    by_cases hS : Stuck P
    · rw [logged_stuck hI hS]; exact List.nil_subset _
    have hQ := sinv_call (o := o) hI c.e c.inp c.msg
    rw [logged, plog]
    rcases three (o := o) hI hS c.e c.inp c.msg with ⟨a, z⟩ | ⟨x, a, n, d | g⟩
    · have k := ih hQ hl.2
      rw [a.resolve_right fun y => z.idle y hl.1, logOf_same z]
      obtain ⟨_, z, -⟩ := z
      rw [z] at k ⊢; exact k
    · rw [logOf_dies d, logged_stuck hQ d.stuck]; exact List.nil_subset _
    · rw [a]
      dsimp only
      rw [logOf_goes g]
      split
      · next t => rw [logged_stuck hQ (.inl (g.dead.trans (decide_eq_true t)))]; exact List.Subset.refl _
      · exact List.append_subset.2 ⟨List.subset_append_left .., List.subset_append_of_subset_right _ (g.pub ▸ ih hQ hl.2)⟩
theorem plog_mono (l t : List Call) : plog o U π l ⊆ plog o U π (l ++ t) := by
  induction l generalizing π with
  | nil => exact List.nil_subset _
  | cons c l ih =>
    rw [List.cons_append, plog, plog]
    split
    · exact ih
    · split
      · exact List.Subset.refl _
      · exact List.append_subset.2 ⟨List.subset_append_left .., List.subset_append_of_subset_right _ ih⟩
/-- An entry stands at the first call, or later. -/
theorem mem_plog (hI : PInv U π) {c : Call} {l : List Call} :
    plog o U π (c :: l) = plog o U π l ∨ ∃ x, Nx U π c.inp c.msg c.e x ∧ ∀ v, v ∈ plog o U π (c :: l) →
      v ∈ logP o π c.e c.inp c.msg x ∨ c.e ≠ .close ∧ v ∈ plog o U x.1 l := by
  rw [plog]
  split
  · exact .inl rfl
  · next x h =>
    refine .inr ⟨x, next_cases hI h, fun v m => (List.mem_append.1 m).imp id fun m => ?_⟩
    split at m
    · cases m
    · next t => exact ⟨fun z => t (.inl z), m⟩
theorem in_tagged {hd rid i r th} (m : .tagged hd rid i r th ∈ logP o π e inp msg x) :
    x.2.1 = .sealed ∧ (e ≠ .close ∧ e ≠ .begin ∧ e ≠ .assist) ∧ r = x.1.round ∧ th = x.1.th ∧ hd = π.hd := by
  unfold logP at m
  dsimp only at m
  split at m
  · next k =>
    split at m
    · simp at m
    next a =>
    split at m
    · simp at m
    next a' =>
    simp at m
    exact ⟨k, ⟨a, not_or.1 a'⟩, m.2.2.2.1, m.2.2.2.2, m.1⟩
  · cases m
theorem in_failed {hd rid i} (m : .failed hd rid i ∈ logP o π e inp msg x) : e = .close := by
  unfold logP at m
  dsimp only at m
  split at m
  · split at m; assumption; split at m <;> simp at m
  · cases m
theorem in_started {rid i a th} (m : .started rid i a th ∈ logP o π e inp msg x) :
    (e = .begin ∨ e = .assist) ∧ a ∈ codesOf (inp.drop 32) ∧ th = pubH o (.sign π.th (codesOf (inp.drop 32)) (inp.take 32 ++ msg)) := by
  unfold logP at m
  dsimp only at m
  split at m
  · split at m
    · simp at m
    split at m
    · simp only [List.mem_cons, List.mem_map, reduceCtorEq, false_or, REv.started.injEq] at m
      obtain ⟨b, m, -, -, rfl, rfl⟩ := m
      exact ⟨‹_›, m, rfl⟩
    · simp at m
  · cases m
/-- The items of all phases so far. -/
def Used (π : Pub) (a : Nat) : Prop := ∃ φ ∈ π.ph, a ∈ φ.I
theorem used_set {t : Nat} {φ ψ : RPhase} (h : π.ph[t]? = some φ) (e : ψ.I = φ.I) {a : Nat} (u : Used π a) : ∃ χ ∈ π.ph.set t ψ, a ∈ χ.I := by
  obtain ⟨χ, m, z⟩ := u
  obtain ⟨n, hn⟩ := List.getElem?_of_mem m
  by_cases c : t = n
  · subst c; rw [h] at hn; cases hn
    exact ⟨ψ, List.mem_set (List.getElem?_eq_some_iff.1 h).1 _, by rw [e]; exact z⟩
  · exact ⟨χ, List.mem_of_getElem? ((List.getElem?_set_ne c).trans hn), z⟩
theorem Nx.used (h : Nx U π inp msg e x) (a : Nat) (u : Used π a) : Used x.1 a := by
  cases h with
  | go _ _ hφ | ends _ _ hφ | free _ _ _ hφ => exact used_set (openAt_get hφ).1 (by rfl) u
  | begin | assist => obtain ⟨χ, m, z⟩ := u; exact ⟨χ, List.mem_append_left _ m, z⟩
  | _ => exact u
/-- An item that is logged is new. -/
theorem Nx.logs (hI : PInv U π) (h : Nx U π inp msg e x) {rid i a th} (m₀ : .started rid i a th ∈ logP o π e inp msg x) :
    ¬ Used π a ∧ Used x.1 a := by
  have m₁ := in_started m₀
  clear m₀
  obtain ⟨rfl | rfl, m, -⟩ := m₁
  · cases h with
    | begin φ _ h _ hu hφ hs =>
      exact ⟨fun ⟨χ, c, z⟩ => (hI.spent χ c).2 a z (hu a m), φ, List.mem_append_right _ List.mem_cons_self, hφ.1 ▸ m⟩
  · cases h with
    | assist φ _ h _ hu hφ hs =>
      exact ⟨fun ⟨χ, c, z⟩ => (hI.spent χ c).2 a z (hu a m), φ, List.mem_append_right _ List.mem_cons_self, hφ.1 ▸ m⟩
theorem started_one {rid i a th rid' i' a' th'} (m : .started rid i a th ∈ logP o π e inp msg x)
    (m' : .started rid' i' a' th' ∈ logP o π e inp msg x) : th = th' := (in_started m).2.2.trans (in_started m').2.2.symm
theorem tagged_later (hI : PInv U π) {l : List Call} {hd rid i r th} (m : .tagged hd rid i r th ∈ plog o U π l) : π.round < r ∧ hd = π.hd := by
  induction l generalizing π with
  | nil => cases m
  | cons c l ih =>
    rcases mem_plog (o := o) (c := c) (l := l) hI with z | ⟨x, n, z⟩
    · exact ih hI (z ▸ m)
    have k := n.keeps hI
    rcases z _ m with m | ⟨-, m⟩
    · obtain ⟨a, b, d, -, f⟩ := in_tagged m
      exact ⟨by have := k.2.2.2.2.2.2 a b.1 b.2; omega, f⟩
    · have := ih (n.pinv hI) m
      exact ⟨by have := k.2.2.2.2.2.1; omega, this.2.trans k.1.2.1⟩
theorem failed_early (hI : PInv U π) {l : List Call} {hd rid i} (m : .failed hd rid i ∈ plog o U π l) : π.round < (U.par π.hd).k + 8 := by
  induction l generalizing π with
  | nil => cases m
  | cons c l ih =>
    rcases mem_plog (o := o) (c := c) (l := l) hI with z | ⟨x, n, z⟩
    · exact ih hI (z ▸ m)
    have k := n.keeps hI
    rcases z _ m with m | ⟨-, m⟩
    · rw [in_failed m] at n
      cases n with
      | close hr hc h => have := (hI.run hr hc).1; omega
    · have := ih (n.pinv hI) m
      rw [k.1.2.1] at this
      have := k.2.2.2.2.2.1; omega
theorem started_unused (hI : PInv U π) {l : List Call} {rid i a th} (m : .started rid i a th ∈ plog o U π l) : ¬ Used π a := by
  induction l generalizing π with
  | nil => cases m
  | cons c l ih =>
    rcases mem_plog (o := o) (c := c) (l := l) hI with z | ⟨x, n, z⟩
    · exact ih hI (z ▸ m)
    rcases z _ m with m | ⟨-, m⟩
    · exact (n.logs hI m).1
    · exact fun u => ih (n.pinv hI) m (n.used a u)
theorem line_plog (hI : PInv U π) (l : List Call) : Line U (plog o U π l) := by
  induction l generalizing π with
  | nil => exact ⟨nofun, nofun, nofun⟩
  | cons c l ih =>
    rcases mem_plog (o := o) (c := c) (l := l) hI with z | ⟨x, n, z⟩
    · rw [z]; exact ih hI
    have p := n.pinv hI; have t := ih p
    refine ⟨fun hd hd' rid rid' i i' r th th' a b => ?_, fun hd hd' rid rid' i i' th a b => ?_, fun rid rid' i i' v th th' a b => ?_⟩
    · rcases z _ a with a | ⟨-, a⟩ <;> rcases z _ b with b | ⟨-, b⟩
      · rw [(in_tagged a).2.2.2.1, (in_tagged b).2.2.2.1]
      · have := (in_tagged a).2.2.1; have := (tagged_later p b).1; omega
      · have := (in_tagged b).2.2.1; have := (tagged_later p a).1; omega
      · exact t.1 _ _ _ _ _ _ _ _ _ a b
    · rcases z _ a with a | ⟨-, a⟩ <;> rcases z _ b with b | ⟨d, b⟩
      · exact (in_tagged b).2.1.1 (in_failed a)
      · exact d (in_failed a)
      · obtain ⟨-, -, d, -, f⟩ := in_tagged b
        have := failed_early p a
        rw [(n.keeps hI).1.2.1, ← f] at this
        omega
      · exact t.2.1 _ _ _ _ _ _ _ a b
    · have u := fun {rid i th rid' i' th'} (a : REv.started rid i v th ∈ logP o π c.e c.inp c.msg x)
          (b : REv.started rid' i' v th' ∈ plog o U x.1 l) =>
        started_unused p b (n.logs hI a).2
      rcases z _ a with a | ⟨-, a⟩ <;> rcases z _ b with b | ⟨-, b⟩
      · exact started_one a b
      · exact (u a b).elim
      · exact (u b a).elim
      · exact t.2.2 _ _ _ _ _ _ _ a b
theorem line (hP : SInv U P) (hQ : SInv U Q) (h : pubOf P = pubOf Q) (_ : P.rid = none) {l l' : List Call} (hl : l <+: l')
    (lp : Loud U o P l) (lq : Loud U o Q l') : Line U (logged U o P l ++ logged U o Q l') := by
  obtain ⟨t, rfl⟩ := hl
  have s : logged U o P l ++ logged U o Q (l ++ t) ⊆ plog o U (pub Q) (l ++ t) :=
    List.append_subset.2 ⟨fun v m => plog_mono l t (pub_iff.1 h ▸ logged_sub hP l lp m), logged_sub hQ _ lq⟩
  have a := line_plog (o := o) (pinv hQ) (l ++ t)
  exact ⟨fun _ _ _ _ _ _ _ _ _ x y => a.1 _ _ _ _ _ _ _ _ _ (s x) (s y), fun _ _ _ _ _ _ _ x y => a.2.1 _ _ _ _ _ _ _ (s x) (s y),
    fun _ _ _ _ _ _ _ x y => a.2.2 _ _ _ _ _ _ _ (s x) (s y)⟩
end Threshold.Moulin
