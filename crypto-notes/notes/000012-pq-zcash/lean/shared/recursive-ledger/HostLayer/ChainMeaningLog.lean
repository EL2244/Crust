import HostLayer.LoadAndUserActs
/-! What void, due, gate and build mean on the chain; the log of acts and tries; healing with real tests. -/
namespace LedgerRules.HostCore
open List
variable {S : Sys} {T : S.I → Option (Ch S)} {s t : St S} {U : List S.I}
theorem mem_stamp {g : S.B → List α} {a} : ∀ {ch}, (∃ l, (a, l) ∈ stamp g ch) ↔ ∃ b ∈ ch, a ∈ g b
  | [] => by simp [stamp]
  | b :: ch => by simp only [stamp, mem_append, exists_or, mem_stamp (ch := ch), mem_cons, exists_eq_or_imp]; simp; exact or_congr_left ⟨fun ⟨_, _, m, e, _⟩ => e ▸ m, fun m => ⟨_, _, m, rfl, rfl⟩⟩
theorem void_spec (k : S.K) (L : Ch S) (q) : (viewOf k L).void q = true ↔
    (∃ e ∈ (viewOf k L).box, S.nid e.x ∈ S.ins q ∧ ∃ y ∈ L, S.hit k y.2 e.x = true) ∨ (∃ y ∈ L, ∃ i ∈ S.txids y.2, S.txid q = some i) ∨
    (∃ y ∈ L, S.coin q ∈ S.coins y.2) ∨ (S.till q ≠ 0 ∧ S.till q < L.length) ∨ S.lives q L.length = false := by
  have i := (box_spec (k := k) (L.map (·.2))).1
  simp only [viewOf_eq, View.void, Bool.or_eq_true, or_assoc, any_eq_true, length_map, Bool.and_eq_true, decide_eq_true_eq, contains_iff_mem, Bool.not_eq_true']
  refine or_congr (exists_congr fun e => and_congr_right fun m => ?_) (or_congr ⟨?_, ?_⟩ (or_congr ⟨?_, ?_⟩ Iff.rfl))
  · rw [(i e m).1.1, Ne, first_zero, and_comm]; simp; exact fun _ => ⟨fun ⟨_, ⟨_, a⟩, b⟩ => ⟨_, _, a, b⟩, fun ⟨_, _, a, b⟩ => ⟨_, ⟨_, a⟩, b⟩⟩
  · rintro ⟨⟨a, l⟩, m, e⟩; obtain ⟨b, u, v⟩ := mem_stamp.1 ⟨l, m⟩; obtain ⟨y, u', rfl⟩ := mem_map.1 u; exact ⟨y, u', a, v, e.symm⟩
  · rintro ⟨y, u, a, v, e⟩; obtain ⟨l, m⟩ := mem_stamp.2 ⟨_, mem_map_of_mem u, v⟩; exact ⟨_, m, e.symm⟩
  · rintro ⟨⟨a, l⟩, m, rfl⟩; obtain ⟨b, u, v⟩ := mem_stamp.1 ⟨l, m⟩; obtain ⟨y, u', rfl⟩ := mem_map.1 u; exact ⟨y, u', v⟩
  · rintro ⟨y, u, v⟩; obtain ⟨l, m⟩ := mem_stamp.2 ⟨_, mem_map_of_mem u, v⟩; exact ⟨_, m, rfl⟩
/-- scanned on L and never hit -/
def Unspent (k : S.K) (L : Ch S) (i : S.I) : Prop := ∃ x, S.nid x = i ∧ (∃ y ∈ L, x ∈ S.scan k y.2) ∧ ∀ y ∈ L, S.hit k y.2 x = false
theorem has_spec {k : S.K} {L i} (h : (viewOf k L).has i = true) : Unspent k L i := by
  obtain ⟨e, m, g⟩ := any_eq_true.1 h; exact ⟨e.x, of_decide_eq_true g, (held_spec k L).1 e m⟩
/-- an open gate, on the true chain -/
theorem gate_spec (h : Truth T) (r : Reach T s U) {L now q an} (o : T s.v.tip = some L) (g : s.gate now q an = true) :
    (∀ i ∈ S.ins q, Unspent s.k L i) ∧ (∀ y ∈ L, (∀ i ∈ S.txids y.2, S.txid q ≠ some i) ∧ S.coin q ∉ S.coins y.2) ∧
    (S.till q = 0 ∨ L.length ≤ S.till q) ∧ S.lives q L.length = true ∧ S.may q L.length an = true := by
  have e := (cache h r o).1; have l : s.v.chain.length = L.length := by rw [e, viewOf_eq]; simp
  simp only [St.gate, View.due, Bool.and_eq_true, all_eq_true, Bool.not_eq_true', l] at g; obtain ⟨⟨-, a, v⟩, m⟩ := g
  rw [e] at a v; have v := mt (void_spec s.k L q).2 (by simp [v]); simp only [not_or] at v
  exact ⟨fun i u => has_spec (a i u), fun y u => ⟨fun i w x => v.2.1 ⟨y, u, i, w, x⟩, fun x => v.2.2.1 ⟨y, u, x⟩⟩, by omega, by simpa using v.2.2.2.2, m⟩
theorem build_spec (h : Truth T) (r : Reach T s U) {L now a q co p} (o : T s.v.tip = some L) (b : s.build now a q co = some p) :
    s.fresh now = true ∧ ∀ i ∈ S.rins q, Unspent s.k L i := by
  simp only [St.build, Option.ite_none_right_eq_some, Bool.and_eq_true, all_eq_true] at b
  exact ⟨b.1.1, fun i u => has_spec ((cache h r o).1 ▸ b.1.2 i u)⟩
/-- one life: plan, chain length, and whether it was the user's word, given or passed on (else a form left); n words given -/
inductive Life : St S → List (S.I × Nat × Bool) → Nat → Prop
  | boot (k d) : Life (boot k d) [] 0
  | adopt {s t V n f xs g} : Life s V n → s.adopt f xs g = some t → Life t V n
  | act {s V n} (r) : Life s V n → Life (s.act r) ((r, s.v.chain.length, true) :: V) (n + 1)
  | pass {s t V n now r r'} : Life s V n → s.pass now r r' = some t → Life t ((r', s.v.chain.length, true) :: V) n
  | sleep {s V n} : Life s V n → Life s.sleep [] 0
  | out {s t V n now a q an co w} : Life s V n → s.out now a q an co = some (w, t) → Life t ((S.rid q, s.v.chain.length, false) :: V) n
/-- each form stands within 40 blocks of an earlier entry for its plan, so the chain of tries starts at an act -/
def Paced : List (S.I × Nat × Bool) → Prop
  | [] => True | x :: V => Paced V ∧ (x.2.2 = false → (∃ y ∈ V, y.1 = x.1 ∧ x.2.1 ≤ y.2.1 + 40) ∧ ∃ y ∈ V, y.1 = x.1 ∧ y.2.2 = true)
theorem Paced.root : ∀ {V}, Paced (S := S) V → ∀ x ∈ V, ∃ y ∈ V, y.1 = x.1 ∧ y.2.2 = true
  | z :: V, p, x, m => by
    rcases mem_cons.1 m with rfl | m
    · cases e : x.2.2
      · obtain ⟨y, u, v⟩ := (p.2 e).2; exact ⟨y, mem_cons_of_mem _ u, v⟩
      · exact ⟨x, mem_cons_self, rfl, e⟩
    · obtain ⟨y, u, v⟩ := p.1.root x m; exact ⟨y, mem_cons_of_mem _ u, v⟩
theorem paced {V n} (r : Life s V n) : s.armed ⊆ V.map (fun x => (x.1, x.2.1)) ∧ Paced V := by
  induction r with
  | boot | sleep => exact ⟨nofun, trivial⟩
  | adopt _ e i => exact ⟨(adopt_eq e).2.2.2 ▸ i.1, i.2⟩
  | act r _ i => exact ⟨cons_subset_cons _ i.1, i.2, nofun⟩
  | pass _ e i => exact ⟨(pass_eq e).2.2.2.2.2 ▸ cons_subset_cons _ (filter_sublist.subset.trans i.1), i.2, nofun⟩
  | out _ e i =>
    obtain ⟨g, -, -, -, rfl⟩ := out_eq e; simp only [St.gate, Bool.and_eq_true] at g; obtain ⟨-, l, m, u⟩ := attended_inv g.1.1
    obtain ⟨y, m', e0⟩ := mem_map.1 (i.1 m); obtain ⟨e', rfl⟩ := Prod.mk.inj e0
    exact ⟨cons_subset_cons _ i.1, i.2, fun _ => ⟨⟨y, m', e', u⟩, let ⟨z, a, b, c⟩ := i.2.root y m'; ⟨z, a, b.trans e', c⟩⟩⟩
/-- One word, one plan: the plans with a form in a life lie in a list as long as the words given -/
theorem one_word {V n} (r : Life s V n) : ∃ U : List S.I, U.length = n ∧ (∀ x ∈ s.armed, x.1 ∈ U) ∧ ∀ x ∈ V, x.2.2 = false → 2 ≤ s.armed.countP (·.1 = x.1) ∧ x.1 ∈ U := by
  suffices h : ∃ U : List S.I, U.length = n ∧ (∀ x ∈ s.armed, x.1 ∈ U) ∧ ∀ x ∈ V, x.2.2 = false → 2 ≤ s.armed.countP (·.1 = x.1) by
    obtain ⟨U, a, b, c⟩ := h; refine ⟨U, a, b, fun x m z => ⟨c x m z, ?_⟩⟩
    obtain ⟨y, u, v⟩ := countP_pos_iff.1 (Nat.lt_of_lt_of_le (by omega) (c x m z)); exact of_decide_eq_true v ▸ b y u
  have up {α} (p : α → Bool) (a l) : countP p l ≤ countP p (a :: l) := by rw [countP_cons]; omega
  induction r with
  | boot | sleep => exact ⟨[], rfl, nofun, nofun⟩
  | adopt _ e i => exact (adopt_eq e).2.2.2 ▸ i
  | act r _ i =>
    obtain ⟨U, a, b, c⟩ := i; refine ⟨r :: U, congrArg _ a, fun x m => (mem_cons.1 m).elim (· ▸ mem_cons_self) fun m => mem_cons_of_mem _ (b x m), fun x m z => ?_⟩
    rcases mem_cons.1 m with rfl | m; cases z; exact Nat.le_trans (c x m z) (up ..)
  | @pass s t V n now r r' _ e i =>
    obtain ⟨U, a, b, c⟩ := i; obtain ⟨-, -, -, g, o, m⟩ := pass_eq e; obtain ⟨-, l, g, -⟩ := attended_inv g; have g := b _ g; rw [m]
    refine ⟨r' :: U.erase r, by have := length_pos_of_mem g; rw [length_cons, length_erase_of_mem g]; omega, fun x u => (mem_cons.1 u).elim (· ▸ mem_cons_self) fun u => mem_cons_of_mem _ ?_, fun x u z => ?_⟩
    · have u := mem_filter.1 u; exact (mem_erase_of_ne (of_decide_eq_true u.2)).2 (b x u.1)
    · rcases mem_cons.1 u with rfl | u; cases z
      have := c x u z; have ne : x.1 ≠ r := fun e => by rw [e] at this; omega
      refine Nat.le_trans this (Nat.le_trans ?_ (up ..)); rw [countP_filter]; exact countP_mono_left fun y _ h => by simp_all
  | out _ e i =>
    obtain ⟨U, a, b, c⟩ := i; obtain ⟨g, -, -, -, rfl⟩ := out_eq e; simp only [St.gate, Bool.and_eq_true] at g; obtain ⟨-, l, m, -⟩ := attended_inv g.1.1
    refine ⟨U, a, fun x n => (mem_cons.1 n).elim (fun e => by rw [e]; exact b (_, l) m) (b x), fun x u z => ?_⟩
    rcases mem_cons.1 u with rfl | u
    · rw [(act_eq ..).2.2.2, countP_cons_of_pos (by simp)]; exact Nat.succ_le_succ (countP_pos_iff.2 ⟨_, m, by simp⟩)
    · exact Nat.le_trans (c x u z) (up ..)
theorem Reach.life (h : Truth T) (r : Reach T s U) : ∃ V, Life s V U.length := by
  induction r with
  | empty k => exact ⟨_, .boot ..⟩ | load k => exact ⟨_, .boot ..⟩
  | adopt _ _ e i => obtain ⟨V, l⟩ := i; exact ⟨V, .adopt l e⟩
  | act r _ i => obtain ⟨V, l⟩ := i; exact ⟨_, .act r l⟩
  | sleep _ i => obtain ⟨V, l⟩ := i; exact ⟨_, .sleep l⟩
  | pass r e i =>
    obtain ⟨V, l⟩ := i; obtain ⟨-, _, g, -⟩ := attended_inv (pass_eq e).2.2.2.1; have g := (inv h r).2 _ g; have := length_pos_of_mem g
    rw [length_cons, length_erase_of_mem g, Nat.sub_add_cancel this]; exact ⟨_, .pass l e⟩
  | out _ e i => obtain ⟨V, l⟩ := i; exact ⟨_, .out l e⟩
/-- offers (newest first) whose tests pass the true blocks -/
def Pass (L : Ch S) : Ch S → List (Offer S) → Prop
  | [], [] => True | y :: N, x :: xs => x.1 = y.1 ∧ x.2 ((N ++ L).map (·.2)) = some y.2 ∧ Pass L N xs | _, _ => False
theorem takes_pass {k} (h : Truth T) {L} : ∀ {N xs}, On T (N ++ L) → Pass L N xs → xs.reverse.foldlM (View.take k) (viewOf k L) = some (viewOf k (N ++ L))
  | [], [], _, _ => rfl
  | y :: N, x :: xs, o, p => by
    have a := takes_true (k := k) h [y] (L := N ++ L) o; have c : (viewOf k (N ++ L)).chain = (N ++ L).map (·.2) := by rw [viewOf_eq]
    rw [reverse_cons, foldlM_append, takes_pass h (o.drop h 1) p.2.2]
    simpa [offers, View.take, c, p.1, p.2.1, -map_append] using a
theorem heals' (h : Truth T) (r : Reach T s U) {A N L xs got} (a : T s.v.tip = some (A ++ L)) (o : On T (N ++ L)) (p : Pass L N xs) :
    ∃ t, s.adopt L.length xs.reverse got = some t ∧ t.v = viewOf s.k (N ++ L) := by
  have e : xs.reverse.foldlM (View.take s.k) (s.v.cut L.length) = some (viewOf s.k (N ++ L)) := by
    rw [(cache h r a).1, cut_view]; simpa using takes_pass h o p
  cases g : s.adopt L.length xs.reverse got with
  | none => simp only [St.adopt, e] at g; cases g | some t => exact ⟨t, rfl, Option.some.inj ((adopt_eq g).2.1.symm.trans e)⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.gate_spec
#print axioms LedgerRules.HostCore.paced
#print axioms LedgerRules.HostCore.heals'
#print axioms LedgerRules.HostCore.one_word
