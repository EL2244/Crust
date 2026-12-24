-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPureRead`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPureBytes
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Pure
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Moulin.Engine (nth)
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ : Mach G} (F : Firm k g s σ) (ne : ¬ Excused σ)
include F ne

theorem home_fun {y ρ ρ'} (h : Home s y ρ) (h' : Home s y ρ') : ρ = ρ' := by
  obtain ⟨d, m⟩ := h; obtain ⟨d', m'⟩ := h'
  exact (F.rosters _ m).2.2.2 _ m' (enc_one (hashed_inj ne (F.rosters _ m).1 (F.rosters _ m').1).2)
omit F in
theorem keyHashed_inj {key key' : KeyInfo} {y} (h : KeyHashed σ key y) (h' : KeyHashed σ key' y) : key.rho = key'.rho ∧ key.t = key'.t := by
  obtain ⟨i, l, h⟩ := h; obtain ⟨i', l', h'⟩ := h'
  have e := enc_inj (fun p m => ?_) (.inr (by simp)) (hashed_inj ne h h').2
  · simp only [List.cons.injEq, and_true] at e
    have c (T : Vec 6 Fq) : cut (Form.span [(true, 1536)]) (ofQ (nth T)) = ofQ (nth T) := by
      funext n
      simp only [cut, Form.span, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, span, ofQ]
      by_cases hn : n < 1536 <;> simp [hn, nth]
    refine ⟨List.ofFn_injective e.1, funext fun n => ?_⟩
    simpa [ofQ, nth] using congrArg (fun v => (v n.val).2) (pack_inj _ _ _ (c _) (c _) e.2.1)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m | m <;> rw [m]
    exacts [small_of (n := 32) (by rw [List.length_ofFn]), small_of (pack_len ..) (by norm_num [Form.size, width]), small_of l]
theorem rec_eq {key key' : KeyInfo} {name ρ y} (h : Keep.Holds s key name ρ) (h' : Keep.Holds s key' name ρ) (u : KeyHashed σ key y) (u' : KeyHashed σ key' y) :
    key = key' := by
  obtain ⟨e, x, m, n, rfl⟩ := h; obtain ⟨e', x', m', n', rfl⟩ := h'
  have a := (F.recs x m).2 x' m' (n.trans n'.symm); have b := keyHashed_inj ne u u'
  generalize x.2.2.1 = p at *; generalize x'.2.2.1 = p' at *
  cases p; cases p'; simp_all
theorem reads_fun {p} {t t' : Task G} (h : Reads s σ p t) (h' : Reads s σ p t') : t = t' := by
  obtain ⟨-, v, kind, K, y, seats, name, more, ρ, e, hm, m⟩ := h
  obtain ⟨-, v', kind', K', y', seats', name', more', ρ', e', hm', m'⟩ := h'
  rw [e] at e'; simp only [List.cons.injEq, and_true] at e'
  obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e'
  obtain rfl := home_fun F ne hm hm'
  cases t <;> cases t' <;> simp only at m m'
  · rw [m.2.2, m'.2.2]
  · first | omega | (split_ifs at m m' <;> omega)
  · first | omega | (split_ifs at m m' <;> omega)
  · first | omega | (split_ifs at m m' <;> omega)
  · rename_i K₁ _ _ K₂; obtain ⟨K₁, k₁, w₁, T₁⟩ := K₁; obtain ⟨K₂, k₂, w₂, T₂⟩ := K₂
    obtain ⟨-, rfl, rfl, a, x, ⟨T, rfl, ⟨rfl, rfl, rfl⟩ | ⟨u, v, -, rfl, rfl, rfl⟩⟩, b⟩ := m <;>
      obtain ⟨-, rfl, rfl, a', x', ⟨T', rfl, ⟨rfl, rfl, e⟩ | ⟨u', v', -, rfl, rfl, e⟩⟩, b'⟩ := m' <;> cases e <;> rw [rec_eq F ne a a' b b']
  · first | omega | (split_ifs at m m' <;> omega)
  · first | omega | (split_ifs at m m' <;> omega)
  · first | omega | (split_ifs at m m' <;> omega)
  · obtain ⟨-, rfl, a, n, x, rfl, c, b⟩ := m; obtain ⟨-, rfl, a', n', x', e, c', b'⟩ := m'
    cases e; rw [rec_eq F ne a a' b b', home_fun F ne c c']
omit F ne in
theorem reads_small {p} {t : Task G} (h : Reads s σ p t) : ∀ x ∈ p, Small x := fun _ m => (length_lt_of_mem m).trans_lt h.1
omit F ne in
theorem reads_split {p p' nb nb'} {t t' : Task G} (h : Reads s σ p t) (h' : Reads s σ p' t') (e : p ++ nb = p' ++ nb') : p = p' ∧ nb = nb' := by
  refine List.append_inj e ?_
  obtain ⟨-, v, kind, K, y, seats, name, more, ρ, rfl, hm, m⟩ := h
  obtain ⟨-, v', kind', K', y', seats', name', more', ρ', rfl, hm', m'⟩ := h'
  simp only [List.cons_append, List.cons.injEq, and_true] at e
  obtain rfl := e.2.1
  cases t <;> cases t' <;> simp only at m m' <;> first | omega | (have := m.1; have := m'.1; split_ifs at * <;> omega) | skip
  · rw [m.2.1, m'.2.1]; rfl
  · obtain ⟨c, -, -, -, x, ⟨T, -, ⟨z, -, rfl⟩ | ⟨u, v, n, z, -, rfl⟩⟩, -⟩ := m <;>
      obtain ⟨c', -, -, -, x', ⟨T', -, ⟨z', -, rfl⟩ | ⟨u', v', n', z', -, rfl⟩⟩, -⟩ := m' <;> first | rfl | skip
    · rw [if_pos z] at c; rw [if_neg (by rw [z']; exact fun e => n' (Fin.ext e))] at c'; omega
    · rw [if_pos z'] at c'; rw [if_neg (by rw [z]; exact fun e => n (Fin.ext e))] at c; omega
  · obtain ⟨-, -, -, n, x, rfl, -⟩ := m; obtain ⟨-, -, -, n', x', rfl, -⟩ := m'; rfl

variable {o o' : Link G} {j j' : Party G} {y y' : Bytes}
omit F ne in
theorem home_of (m : Made k s σ o) : Home s (o.parts.getD 3 []) o.task.committee := by
  obtain ⟨-, v, kind, K, y, seats, name, more, ρ, e, hm, r⟩ := m.reads
  rw [e]
  cases ht : o.task <;> rw [ht] at r <;> simp only [Task.committee, List.getD_cons_succ, List.getD_cons_zero] at r ⊢
  exacts [r.2.2 ▸ hm, r.2.2.2.1.1 ▸ hm, r.2.2.1.1 ▸ hm]
omit F ne in
theorem home_new (m : Made k s σ o) (h : o.task.receivers ≠ ∅) : ∃ ρ, Home s (o.parts.getD 6 []) ρ := by
  obtain ⟨-, v, kind, K, y, seats, name, more, ρ, e, hm, r⟩ := m.reads
  rw [e]
  cases ht : o.task <;> rw [ht] at r h <;> simp only [Task.receivers, ne_eq, not_true] at h
  obtain ⟨-, -, -, n, x, rfl, c, -⟩ := r; exact ⟨_, c⟩
omit ne in
theorem home_hashed {ρ} (h : Home s y ρ) : (∃ d, Small d ∧ Hashed σ "cohort" [d] y) ∧ y ∉ s.barred :=
  let ⟨d, m⟩ := h; ⟨⟨d, (F.rosters _ m).2.1, (F.rosters _ m).1⟩, (F.rosters _ m).2.2.1⟩
omit ne in
theorem ctx_length (m : Made k s σ o) (c : Ctx σ o y) : y.length = 64 := by
  unfold Ctx at c; split_ifs at c
  · obtain ⟨⟨d, -, h⟩, -⟩ := home_hashed F (home_of m); exact c ▸ hashed_length F h
  · exact hashed_length F c
omit ne in
theorem ctx_fun (e : o.parts = o'.parts) (e' : o.task = o'.task) (c : Ctx σ o y) (c' : Ctx σ o' y') : y = y' := by
  unfold Ctx at c c'; rw [← e, ← e'] at c'; split_ifs at c c'
  exacts [c.trans c'.symm, hashed_fun F c c']
theorem ctx_inj (m : Made k s σ o) (m' : Made k s σ o') (h : j ∈ targets o) (h' : j' ∈ targets o') (c : Ctx σ o y) (c' : Ctx σ o' y) :
    o.task = o'.task := by
  have b := (target_mem m.ok h).2.2.2; have b' := (target_mem m'.ok h').2.2.2
  have a := home_of m; have a' := home_of m'
  have mk {o : Link G} (ok : o.task.Ok) (n : o.task.receivers = ∅) (b : ¬ o.task matches .batch ..) : o.task = .keygen o.task.committee := by
    cases ht : o.task <;> rw [ht] at ok n b
    · rfl
    · simp at b
    · exact absurd n ok.2.2.2.2.2.ne_empty
  unfold Ctx at c c'; split_ifs at c c' with n n' n'
  · rw [← c] at a; rw [← c'] at a'; rw [mk m.ok n b, mk m'.ok n' b', home_fun F ne a a']
  · obtain ⟨⟨d, -, u⟩, -⟩ := home_hashed F a; exact absurd (hashed_inj ne (c ▸ u) c').1 (by decide)
  · obtain ⟨⟨d, -, u⟩, -⟩ := home_hashed F a'; exact absurd (hashed_inj ne (c' ▸ u) c).1 (by decide)
  · exact reads_fun F ne m.reads (enc_inj (reads_small m.reads) (.inl (m.reads.1.trans (by norm_num))) (hashed_inj ne c c').2 ▸ m'.reads)
theorem not_foreign (m : Made k s σ o) (c : Ctx σ o y) : ¬ Foreign s σ y := by
  obtain ⟨⟨d, -, u⟩, nb⟩ := home_hashed F (home_of m)
  unfold Ctx at c; split_ifs at c with n
  · rintro (⟨_, -, b⟩ | ⟨p, h, -⟩)
    exacts [nb (c ▸ b), absurd (hashed_inj ne (c ▸ u) h).1 (by decide)]
  · rintro (⟨_, h, -⟩ | ⟨p, h, b⟩)
    · exact absurd (hashed_inj ne c h).1 (by decide)
    · obtain rfl := enc_inj (reads_small m.reads) (.inl (m.reads.1.trans (by norm_num))) (hashed_inj ne c h).2
      obtain ⟨ρ, hn⟩ := home_new m n
      exact b.elim nb (home_hashed F hn).2
end MoulinHelped.Adaptive.OnBytes.Linking.Pure
