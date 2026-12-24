import Sylvanite.Proof.Impl.Tokens.DirKeys
import Sylvanite.Proof.Impl.Tokens.Json
import Sylvanite.Spec.Tokens.Lists
/-! The claims of Spec/Tokens/Lists.lean. -/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Keys

theorem picks_eq {d d' k n n'} (h : Dir.current ⟨dirV d, 0⟩ (UScalar.val k) (UScalar.val n) =
    Dir.current ⟨dirV d', 0⟩ k.val (UScalar.val n')) : picks d k n = picks d' k n' := by
  obtain ⟨x, p, v⟩ := WP.spec_imp_exists (current_spec ⟨d⟩ k n)
  obtain ⟨x', p', v'⟩ := WP.spec_imp_exists (current_spec ⟨d'⟩ k n')
  rw [picks, picks, p, p', Option.map_injective entryV_inj (v.trans (h.trans v'.symm))]

theorem val_some {α} {x : Result α} {a} (h : val x = some a) : x = ok a := by
  induction x using Result.cases <;> simp_all [val]

/-! ### One list -/

theorem common_one {d w c k} (h : directory.shipped d w = ok (.Ok c)) :
    Common w.val 0 k (fun x _ => some d = some x) fun e => ∃ x ∈ some d, e ∈ x.keys.val := by
  obtain ⟨-, -, s, o⟩ := Dir.shipped_some (gives_of (shipped_spec ..) h)
  have R := Dir.rules_of_spaced s
  refine ⟨rules R (by rintro _ ⟨_, ⟨⟩, e⟩; exact List.mem_map_of_mem e), by rintro _ _ ⟨⟩ e i; exact ⟨_, rfl, i⟩,
    by rintro _ _ _ _ ⟨⟩ ⟨⟩; rfl, ?_, ?_, ?_, by omega⟩
  · rintro _ _ n n' ⟨⟩ ⟨⟩ l
    have l : n.val ≤ n'.val := l
    by_cases q : ∃ x ∈ (dirV d).keys, x.kind = k.val ∧ (n.val < x.nb ∧ x.nb ≤ n'.val ∨ n.val < x.na ∧ x.na ≤ n'.val)
    · obtain ⟨_, i, t, q⟩ := q
      obtain ⟨x, j, rfl⟩ := List.mem_map.1 i
      exact .inr ⟨x, ⟨_, rfl, j⟩, UScalar.eq_of_val_eq t, q⟩
    · refine .inl (picks_eq ?_)
      have q : ∀ x ∈ (dirV d).keys, x.kind = k.val → (x.nb ≤ n.val ↔ x.nb ≤ n'.val) ∧ (n.val < x.na ↔ n'.val < x.na) :=
        fun x i t => by
          have := mt (fun z => Exists.intro x ⟨i, t, z⟩) q
          omega
      have a : Dir.valid ⟨dirV d, 0⟩ k.val n.val = Dir.valid ⟨dirV d, 0⟩ k.val n'.val :=
        List.filter_congr fun x i => by
          by_cases t : x.kind = k.val
          · exact congrArg _ (decide_eq_decide.2 (and_congr (q x i t).1 (q x i t).2))
          · simp [t]
      unfold Dir.current
      rw [← a]
      rcases z : (Dir.valid ⟨dirV d, 0⟩ k.val n.val).head? with _ | e
      · rfl
      have t := (Dir.mem_valid.1 (List.mem_of_mem_head? z)).2.1
      have : Dir.newer (dirV d).keys e n.val = Dir.newer (dirV d).keys e n'.val := by
        rw [Bool.eq_iff_iff]
        simp only [Dir.newer, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact exists_congr fun x => and_congr_right fun i => and_congr_right fun _ => and_congr_right fun u =>
          (q x i (u.trans t)).1
      simp only [Option.filter_some, this]
  · rintro _ n e ⟨⟩ x
    obtain ⟨t, i, -⟩ := Dir.current_newest (of_ok (current_spec ..) x).symm
    obtain ⟨b, b₁, b₂, b₃, f⟩ := R.span i
    refine ⟨b, b₁, b₂, b₃, ?_⟩
    rintro _ n' ⟨⟩ p
    refine ⟨fun r => .inl (current_of (t ▸ f ⟨dirV d, 0⟩ o (fun _ => id) i _ p r)), fun e' x' => ?_⟩
    obtain ⟨t', y⟩ := Dir.current_newest (of_ok (current_spec ..) x').symm
    by_cases ne : entryV e = entryV e'
    exacts [entryV_inj ne ▸ le_rfl, (y.2.2 _ i (t.trans t'.symm) p ne).le]
  · rintro _ _ _ _ a a' e ⟨⟩ ⟨⟩ - - x
    refine ⟨fun z _ => z ▸ x, fun e' p x' => ?_⟩
    obtain ⟨t, i, u, -⟩ := Dir.current_newest (of_ok (current_spec ..) x).symm
    obtain ⟨t', y⟩ := Dir.current_newest (of_ok (current_spec ..) x').symm
    by_cases ne : entryV e = entryV e'
    exacts [entryV_inj ne ▸ le_rfl, (y.2.2 _ i (t.trans t'.symm) (u.1.trans p) ne).le]

theorem common_none {w o k} {R : directory.Directory → ℕ → Prop} {S} (r : ∀ d n, ¬ R d n) (s : ∀ e, ¬ S e)
    (l : o < max w 1) :
    Common w o k R S :=
  ⟨⟨fun _ _ a => (s _ a).elim, fun _ _ a => (s _ a).elim, fun _ a => (s _ a).elim,
    fun _ _ _ _ a => (s _ a).elim, fun _ _ a => (s _ a).elim⟩, fun _ _ a => (r _ _ a).elim,
    fun _ _ _ _ a => (r _ _ a).elim, fun _ _ _ _ a => (r _ _ a).elim, fun _ _ _ a => (r _ _ a).elim,
    fun _ _ _ _ _ _ _ a => (r _ _ a).elim, l⟩

theorem fixed_shipped {w h} (H : (fixed w).Reached h) : ∀ d, h = some d → ∃ c, directory.shipped d w = ok (.Ok c) := by
  induction H with
  | init => exact nofun
  | @next h x t _ ih =>
    rcases h with _ | h
    · intro d e
      change (match val (directory.shipped x w) with | some (.Ok _) => some x | _ => none) = some d at e
      split at e
      · cases e; exact ⟨_, val_some ‹_›⟩
      · cases e
    · exact ih

theorem fixed_sound (w k) : (fixed w).Sound w.val 0 k := fun h H => by
  have := fixed_shipped H
  rcases h with _ | d
  · exact ⟨common_none nofun nofun (by omega), fun _ _ => ⟨nofun, nofun⟩⟩
  · exact ⟨common_one (this d rfl).choose_spec, fun _ _ => ⟨fun _ _ => id, fun _ => id⟩⟩

/-- Lists read in one period of at least `o` seconds give the same key for its start, if it lasts two periods. -/
theorem _root_.Sylvanite.Tok.Keys.Common.period {w o k R S} (H : Common w o k R S) {d n d' n' p e} {a : U64} (r : R d n)
    (r' : R d' n') (i : a.val ≤ n) (i' : a.val ≤ n') (j : n' < a.val + p) (l : o ≤ p) (x : picks d k a = ok (some e))
    (z : a.val + 2 * p ≤ e.not_after.val) : picks d' k a = ok (some e) :=
  (H.back d n d' n' a a e r r' i i' x).1 rfl (by omega)

/-! ### Versions -/

theorem publish_cases (w k d now h) : publish w k d now h = h ∨ ∃ m, publish w k d now h = m :: h ∧ m.at = now ∧
    (h = [] ∧ mirror.first d now w = ok (.Ok m) ∧ (∃ x ∈ m.served.keys.val, x.kind = k) ∨
      ∃ y q, h = y :: q ∧ mirror.next y d now w = ok (.Ok m)) := by
  unfold publish
  split
  · rename_i m e
    replace e := val_some e
    split
    · exact .inl rfl
    rename_i c
    rcases h with _ | ⟨y, q⟩
    · have g := gives_of (first_spec ..) e
      simp only [Dir.first] at g
      split_ifs at g
      have g := Option.some.inj g
      have s : d = m.served := dirV_inj (congrArg Dir.Mirror.served g)
      exact .inr ⟨m, rfl, UScalar.eq_of_val_eq (congrArg Dir.Mirror.time g).symm, .inl ⟨rfl, e, by
        by_contra z; exact c ⟨rfl, fun x i t => z ⟨x, s ▸ i, t⟩⟩⟩⟩
    · exact .inr ⟨m, rfl, (mirror_rules _ _ _ _ _ e).2.2.1, .inr ⟨y, q, rfl, e⟩⟩
  · exact .inl rfl

theorem updated_step (w k s o g x t h) : h.1 ≤ ((updated w k s o g).next x t h).1 ∧
    (((updated w k s o g).next x t h).2 = h.2 ∨ ∃ d now, h.1 ≤ now.val ∧
      ((updated w k s o g).next x t h).2 = publish w k d now h.2) := by
  refine ⟨le_max_left .., ?_⟩
  rcases x with _ | d
  · exact .inl rfl
  simp only [updated]
  split
  · exact .inr ⟨d, _, by simp, rfl⟩
  · exact .inl rfl

theorem updated_hist {w k s o g h} (H : (updated w k s o g).Reached h) :
    h.2 = [] ∨ History w h.2 ∧ Dir.Launched (h.2.map mirrorV) k.val := by
  induction H with
  | init => exact .inl rfl
  | @next h x t _ ih =>
    rcases (updated_step w k s o g x t h).2 with e | ⟨d, now, -, e⟩ <;> rw [e]
    · exact ih
    rcases publish_cases w k d now h.2 with e | ⟨m, e, -, ⟨z, f, y, i, t⟩ | ⟨y, q, z, f⟩⟩ <;> rw [e]
    · exact ih
    · rw [z]
      exact .inr ⟨.first f, by rintro _ ⟨⟩; exact ⟨_, List.mem_map_of_mem i, congrArg UScalar.val t⟩⟩
    · rw [z] at ih ⊢
      exact .inr ⟨.next (ih.resolve_left nofun).1 f, (ih.resolve_left nofun).2⟩

theorem held {w k s o g h d n} (hs : s + g < UScalar.val w + 86400) (r : (updated w k s o g).Read h d n) :
    ∃ a, Dir.Held (h.2.map mirrorV) ⟨dirV d, a⟩ (n + o) ∧ n < a + w.val := by
  obtain ⟨t, p, m, q, -, a, b, E, rfl, c, f⟩ := r
  refine ⟨n + 1 - w.val, ⟨p.map mirrorV, mirrorV m, q.map mirrorV, by simp [E], rfl, fun y hy => ?_, c.trans b⟩, by omega⟩
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
  have := f y' hy'
  simp only [mirrorV, Dir.maxAge]; omega

theorem updated_sound : UpdatedSound := fun w k s o g hs ho h H => by
  refine ⟨?_, fun x t => ?_⟩
  · rcases updated_hist H with e | ⟨G, l⟩
    · exact common_none (fun _ _ ⟨_, _, _, _, _, _, _, E, _⟩ => by simp [e] at E) (fun _ ⟨_, i, _⟩ => by simp [e] at i) ho
    have mem : ∀ d n, (updated w k s o g).Read h d n → ∃ m ∈ h.2, m.served = d :=
      fun _ _ ⟨_, _, m, _, _, _, _, E, z, _⟩ => ⟨m, by simp [E], z⟩
    refine ⟨few_keys _ _ G, fun d n r e i => let ⟨m, j, z⟩ := mem d n r; ⟨m, j, z ▸ i⟩, fun d n d' n' r r' => ?_,
      fun d d' n n' r r' le => ?_, fun d n e r x => ?_, fun d n d' n' b b' e r r' i i' x => ?_, ho⟩
    · obtain ⟨m, j, rfl⟩ := mem _ _ r
      obtain ⟨m', j', rfl⟩ := mem _ _ r'
      exact same_uri G j j'
    · obtain ⟨a, p, q⟩ := held hs r
      obtain ⟨a', p', q'⟩ := held hs r'
      refine (Dir.alike (hist G) l p p' q q' le).imp picks_eq ?_
      rintro ⟨_, ⟨_, i, j⟩, t, u⟩
      obtain ⟨m, i', rfl⟩ := List.mem_map.1 i
      obtain ⟨x, j', rfl⟩ := List.mem_map.1 j
      exact ⟨x, ⟨m, i', j'⟩, UScalar.eq_of_val_eq t, u⟩
    · obtain ⟨a, p, q⟩ := held hs r
      obtain ⟨b, b₁, b₂, b₃, f⟩ := Dir.span (o := o) (hist G) l p q (of_ok (current_spec ..) x).symm
      refine ⟨b, b₁, b₂, b₃, fun d' n' r' u => ?_⟩
      obtain ⟨a', p', q'⟩ := held hs r'
      obtain ⟨f₁, f₂⟩ := f _ _ p' q' u
      exact ⟨fun z => (f₁ z).imp_left current_of, fun e' x' => f₂ _ (of_ok (current_spec ..) x').symm⟩
    · obtain ⟨a, p, q⟩ := held hs r
      obtain ⟨a', p', q'⟩ := held hs r'
      obtain ⟨f₁, f₂⟩ := Dir.back (hist G) l p p' (i.trans_lt q) (i'.trans_lt q') (of_ok (current_spec ..) x).symm
      exact ⟨fun z y => current_of (f₁ (congrArg _ z) y), fun e' z x' => f₂ _ z (of_ok (current_spec ..) x').symm⟩
  · obtain ⟨le, c⟩ := updated_step w k s o g x t h
    have c : ((updated w k s o g).next x t h).2 = h.2 ∨ ∃ m, ((updated w k s o g).next x t h).2 = m :: h.2 ∧ h.1 ≤ m.at.val :=
      c.elim .inl fun ⟨d, now, z, e⟩ => e ▸ (publish_cases w k d now h.2).imp_right fun ⟨m, a, b, _⟩ => ⟨m, a, b ▸ z⟩
    rcases c with e | ⟨y, e, z⟩
    · exact ⟨fun _ _ ⟨u, p, m, q, a, b⟩ => ⟨u, p, m, q, a.trans le, e ▸ b⟩, fun _ ⟨m, i, j⟩ => ⟨m, e ▸ i, j⟩⟩
    · refine ⟨fun _ _ ⟨u, p, m, q, a, b, c, E, f, i, j⟩ => ⟨u, y :: p, m, q, a.trans le, b, c, by rw [e, E]; rfl, f, i, ?_⟩,
        fun _ ⟨m, i, j⟩ => ⟨m, e ▸ .tail _ i, j⟩⟩
      exact List.forall_mem_cons.2 ⟨by omega, j⟩

end Sylvanite.Impl.Tok
