import LedgerRules.DocumentWordMatching
/-! Document level: a recipe on the left has its like on the right. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable (on : On) (C : List Role) (T : List LEv)
def pak (a : Acct) : Bool := (paks C T).contains a || (vis on C T).contains (.party a.1)
def opened (n : Note) : Bool := (vis on C T).contains (.clW n.cls) && (vis on C T).contains (.rcm n.grp) &&
  n.key.all fun a => (vis on C T).contains (.key a.1 a.2) || pak on C T a
def okK : Nm → Option D := known.ok on (vis on C T) (notes T) (fees T) (pak on C T) (opened on C T)
def l1 : List D := (vis on C T).filterMap fun x => (okK on C T x).map fun d => .tup 36 [.w (2, x), d]
def e37 (l : Nat) (a : Acct) : D := .tup 37 [.w (2, kn l a), .w (2, .party a.1), .n a.2]
variable {on C T}
theorem mem_kno {e} : e ∈ kno on C T ↔ e ∈ l1 on C T ∨ ∃ l a, l ≤ 1 ∧ e = e37 l a ∧ .party a.1 ∈ vis on C T ∧
    (kn l a ∈ vis on C T ∨ ∃ d ∈ l1 on C T, ∃ z, (z, kn l a) ∈ d.words) := by
  show e ∈ l1 on C T ++ (vis on C T ++ (l1 on C T).flatMap fun d => d.words.map (·.2)).eraseDups.filterMap _ ↔ _
  rw [List.mem_append]; refine or_congr_right ?_
  simp only [List.mem_filterMap, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map, Prod.exists, exists_eq_right]
  constructor
  · rintro ⟨x, m, h⟩
    split at h <;> simp at h
    · exact ⟨0, _, _, by omega, h.2.symm, h.1, m⟩
    · exact ⟨1, _, _, by omega, h.2.symm, h.1, m⟩
  · rintro ⟨l, a, a', b, rfl, p, m⟩
    refine ⟨_, m, ?_⟩
    have : l = 0 ∨ l = 1 := by omega
    rcases this with rfl | rfl <;> simp [kn, e37, p]
theorem mem_l1 {e} : e ∈ l1 on C T ↔ ∃ x ∈ vis on C T, ∃ d, okK on C T x = some d ∧ e = .tup 36 [.w (2, x), d] := by
  simp only [l1, List.mem_filterMap, Option.map_eq_some_iff]
  exact ⟨fun ⟨x, m, d, p, q⟩ => ⟨x, m, d, p, q.symm⟩, fun ⟨x, m, d, p, q⟩ => ⟨x, m, d, p, q.symm⟩⟩
theorem ok_cases (S : Std on) {x d} (h : okK on C T x = some d) :
    (∃ n ∈ notes T, opened on C T n = true ∧ x = .cm n.id ∧ d = .tup 30 [opening n]) ∨ (∃ q ∈ fees T, x = .feW q.1 ∧ d = .tup 32 [opening q.2]) ∨
    (∃ (n : Note) (j e : Nat), x = .nf n.key (2 * n.cls) j e ∧ d = .tup 33 [.n j, .n e, keyD n.key, .w (2, .clW n.cls)]) ∨
    ∃ g l, d = .tup g l ∧ (g = 31 ∨ g = 34 ∨ g = 35) := by
  unfold okK at h
  cases x <;> simp only [known.ok, Option.map_eq_some_iff, reduceCtorEq] at h
  case feW r => obtain ⟨q, f, rfl⟩ := h; have := List.find?_some f; simp at this
                exact .inr (.inl ⟨q, List.mem_of_find?_eq_some f, by rw [this.1.1], rfl⟩)
  case cm i => obtain ⟨q, f, rfl⟩ := h; have := List.find?_some f; simp at this
               exact .inl ⟨q, List.mem_of_find?_eq_some f, this.1.2, by rw [this.1.1], rfl⟩
  case pad i => obtain ⟨q, f, rfl⟩ := h; exact .inr (.inr (.inr ⟨_, _, rfl, by simp⟩))
  case nf k c j e => obtain ⟨q, f, rfl⟩ := h; have := List.find?_some f; simp [nfc_std S] at this
                     exact .inr (.inr (.inl ⟨q, j, e, by rw [this.1.1.1.1, this.1.1.1.2], rfl⟩))
  case rdW => split at h
              · injection h with h; exact .inr (.inr (.inr ⟨_, _, h.symm, by simp⟩))
              · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact .inr (.inr (.inr ⟨_, _, rfl, by simp⟩))
variable {T' : List LEv} {R π} (S : Std on) (d : DL on C T T' R π)
include S d
theorem knoVis {x e} (m : x ∈ vis on C T) (h : okK on C T x = some e) : ∃ x' e', okK on C T' x' = some e' ∧ R (2, x) (2, x') ∧ DM R e e' := by
  obtain ⟨y, n, k⟩ := d.k.1 _ (mem_kno.2 (.inl (mem_l1.2 ⟨x, m, e, h, rfl⟩)))
  rcases mem_kno.1 n with n | ⟨l, a, _, rfl, _⟩
  · obtain ⟨x', _, e', p, rfl⟩ := mem_l1.1 n
    simp [Doc.tup, Doc.list] at k; exact ⟨x', e', p, k⟩
  · simp [Doc.tup, Doc.list, e37] at k
theorem k_cm {m : Note} (n : m ∈ notes T) (v : .cm m.id ∈ vis on C T) (o : opened on C T m = true) :
    ∃ a ∈ notes T, ∃ b ∈ notes T', a.id = m.id ∧ R (2, .cm m.id) (2, .cm b.id) ∧ DM R (opening a) (opening b) ∧ opened on C T' b = true := by
  obtain ⟨a, f⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
    (p := fun n : Note => decide (n.id = m.id) && opened on C T n && on .kO)).2 ⟨m, n, by simp [o, S.t .kO (by decide)]⟩)
  obtain ⟨x', e', p, r, k⟩ := knoVis S d v (e := .tup 30 [opening a]) (by simp only [okK, known.ok, f, Option.map_some])
  have := List.find?_some f; simp at this
  rcases ok_cases S p with ⟨b, s, ob, rfl, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨g, _, rfl, q⟩ <;> simp [Doc.tup, Doc.list] at k
  · exact ⟨a, List.mem_of_find?_eq_some f, b, s, this.1.1, r, k, ob⟩
  · omega
theorem k_feW (F : on .kOfee = true) {q : Nat × Note} (n : q ∈ fees T) (v : .feW q.1 ∈ vis on C T) (o : opened on C T q.2 = true) :
    ∃ a ∈ fees T, ∃ b ∈ fees T', a.1 = q.1 ∧ R (2, .feW q.1) (2, .feW b.1) ∧ DM R (opening a.2) (opening b.2) := by
  obtain ⟨a, f⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
    (p := fun n : Nat × Note => decide (n.1 = q.1) && opened on C T n.2 && on .kOfee)).2 ⟨q, n, by simp [o, F]⟩)
  obtain ⟨x', e', p, r, k⟩ := knoVis S d v (e := .tup 32 [opening a.2]) (by simp only [okK, known.ok, f, Option.map_some])
  have := List.find?_some f; simp at this
  rcases ok_cases S p with ⟨_, _, _, _, rfl⟩ | ⟨b, s, rfl, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨g, _, rfl, q⟩ <;> simp [Doc.tup, Doc.list] at k
  · exact ⟨a, List.mem_of_find?_eq_some f, b, s, this.1.1, r, k⟩
  · omega
theorem k_nf {m : Note} {e} (n : m ∈ notes T) (v : nfn m e ∈ vis on C T) (o : .clW m.cls ∈ vis on C T) (p : m.key.all (pak on C T) = true) :
    ∃ b : Note, R (2, nfn m e) (2, nfn b e) ∧ DM R (keyD m.key) (keyD b.key) ∧ R (2, .clW m.cls) (2, .clW b.cls) := by
  obtain ⟨a, f⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
    (p := fun n : Note => decide (n.key = m.key) && decide (nfc on n = 2 * m.cls) && on .kN && (vis on C T).contains (.clW n.cls) &&
      n.key.all (pak on C T))).2 ⟨m, n, by simp [o, p, S.t .kN (by decide), nfc_std S]⟩)
  obtain ⟨x', e', p, r, k⟩ := knoVis S d v (e := .tup 33 [.n (0 : Nat), .n e, keyD a.key, .w (2, .clW a.cls)]) (by simp only [okK, nfn, known.ok, f, Option.map_some])
  have := List.find?_some f; simp [nfc_std S] at this
  rw [this.1.1.1.1, show a.cls = m.cls by omega] at k
  rcases ok_cases S p with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨b, j, e', rfl, rfl⟩ | ⟨g, _, rfl, q⟩ <;> simp [Doc.tup, Doc.list] at k
  · obtain rfl : j = 0 := by omega
    obtain rfl : e = e' := by omega
    exact ⟨b, r, k.2.2⟩
  · omega
theorem k_37 {l p j p' a'} (s : π (.party p) (.party p')) (v : .party p ∈ vis on C T) (k : π (kn l (p, j)) (kn l a')) : a' = (p', j) := by
  have k : π (kn (min l 1) (p, j)) (kn (min l 1) a') := by
    have : ∀ a, kn (min l 1) a = kn l a := fun a => by unfold kn; split <;> split <;> first | rfl | omega
    rw [this, this]; exact k
  generalize e : min l 1 = l at k; have b : l ≤ 1 := by omega
  have m : e37 l (p, j) ∈ kno on C T := by
    obtain ⟨z, m⟩ := (d.mem _ _ k).1
    simp only [all, Doc.words, Doc.bag, List.mem_append, mem_words_list] at m
    rcases m with m | ⟨x, m, w⟩
    · exact mem_kno.2 (.inr ⟨l, _, b, rfl, v, .inl (by simp only [vis, List.mem_eraseDups, List.mem_map]; exact ⟨_, m, rfl⟩)⟩)
    · rcases mem_kno.1 m with n | ⟨l', a, b', rfl, _, n⟩
      · exact mem_kno.2 (.inr ⟨l, _, b, rfl, v, .inr ⟨x, n, z, w⟩⟩)
      · refine mem_kno.2 (.inr ⟨l, _, b, rfl, v, ?_⟩)
        simp [e37, Doc.tup, Doc.list, Doc.words] at w
        rcases w with w | w
        · rw [w.2]; exact n
        · unfold kn at w; split at w <;> simp at w
  obtain ⟨y, n, q⟩ := d.k.1 _ m
  rcases mem_kno.1 n with n | ⟨l', a, _, rfl, _⟩
  · obtain ⟨_, _, _, _, rfl⟩ := mem_l1.1 n; simp [Doc.tup, Doc.list, e37] at q
  · simp [Doc.tup, Doc.list, e37, Int.natCast_inj] at q
    have u := (d.B _ _ _ _ k (d.pi _ _ q.1 (by simp) (by simp))).1 rfl
    have w := (d.B _ _ _ _ s (d.pi _ _ q.2.1 (by simp) (by simp))).1 rfl
    unfold kn at u; split at u <;> split at u <;> simp at u w <;> exact Prod.ext (u.1.trans w.symm) (u.2.trans q.2.2.symm)
end LedgerRules.Priv.TallyMatch
