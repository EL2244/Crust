import Model.AR.BxLb
set_option linter.unusedSimpArgs false
/-! The calls below the labels, on their supports. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {α β : Type} {x y w : SB K}
attribute [local irreducible] unifT

def Ek (x y : SB K) : Prop := Grow x y ∧ (Sound0 x → Sound0 y)
theorem Ek.trans (g : Ek x y) (g' : Ek y w) : Ek x w := ⟨g.1.trans g'.1, fun h => g'.2 (g.2 h)⟩
theorem ek_push (x : SB K) {n : KN K} (hn : isLow n = true) : Ek x (x.1.push n, x.2) := ⟨grow_push x n, fun s =>
  { s with
    sent := SentOk.push (a := x.1) (l := [n]) s.sent rfl rfl (fun _ _ h => h) fun k i j th w m => by
      rw [← List.mem_singleton.1 m] at hn; cases hn
    made := fun e he => let ⟨a, h1, h2⟩ := s.made e he; ⟨a, by simp [ISt.push]; omega, h2⟩
    opened := fun m v h => (s.opened m v h).imp_right fun ⟨a, b, c, d, e, f, g, i⟩ => ⟨a, b, c, d, e, f, (grow_push x n).mem g, i⟩
    due := due_nil.2 fun m d => by
      by_cases c : m ∈ x.1.names
      · exact due_nil.1 s.due m ⟨c, d.2⟩
      · have : m = n := by have := d.1; simp [ISt.push] at this; exact this.resolve_left c
        obtain ⟨_, _, _, _, _, _, e, _⟩ := d
        rw [← this, e] at hn; cases hn }⟩
def KUp (k k' : RO.KSt K.toKem) : Prop := (∀ q u, k.keys q = some u → k'.keys q = some u) ∧ k'.made = k.made
theorem supp_wk {nk : Nat} {s : RO.KSt K.toKem} {p : Party} {f : RO.KSt K.toKem → K.EK × K.DK → Dist α} {r : α}
    (h : (withKey K.toKem nk s p f).Supp r) : ∃ s' k, s'.keys p = some k ∧ KUp s s' ∧ (f s' k).Supp r := by
  unfold withKey at h; split at h
  · rename_i k e; exact ⟨s, k, e, ⟨fun _ _ h => h, rfl⟩, h⟩
  · rename_i e; split at h
    · obtain ⟨_, h, _⟩ := h; cases h
    · obtain ⟨k, _, h⟩ := supp_bind h
      refine ⟨{ s with keys := upd s.keys p (some k), nk := s.nk + 1 }, k, by simp [upd], ⟨fun q u hq => ?_, rfl⟩, h⟩
      have : q ≠ p := fun c => by rw [c, e] at hq; cases hq
      simp [upd, this, hq]
theorem ek_keys (x : SB K) {k : RO.KSt K.toKem} (h : KUp x.2.toKSt k) (l) : Ek x (x.1, { x.2 with toKSt := k, log := l }) :=
  ⟨{ Grow.refl x with
      keys := h.1
      dec := fun p ct n d => ⟨d.1, by
        have := d.2; unfold decN at this ⊢; dsimp only at this ⊢; split at this
        · exact this
        · cases e : x.2.keys p with
          | none => rw [e] at this; cases this
          | some u => rw [h.1 p u e]; rwa [e] at this⟩ },
   fun s => { s with kem := fun e he => s.kem e (h.2 ▸ he) }⟩
theorem ek_decd (x : SB K) (ct : K.CT) : Ek x ({ x.1 with decd := ct :: x.1.decd }, x.2) :=
  ⟨{ Grow.refl x with dec := fun _ _ _ d => ⟨List.mem_cons_of_mem _ d.1, d.2⟩, decd := fun _ h => List.mem_cons_of_mem _ h },
   fun s => { s with }⟩
theorem ek_encTo {k i j e} (h : look x.1.encs (k, i, j, .inr e) = none) (ct : K.CT) (v : Bytes) :
    Ek x ({ x.1 with encs := ((k, i, j, .inr e), (ct, .val v)) :: x.1.encs }, x.2) := by
  have e : ∀ n i' j' p, look (((k, i, j, Sum.inr e), (ct, KN.val v)) :: x.1.encs) (n, i', j', .inl p) =
      look x.1.encs (n, i', j', .inl p) := fun _ _ _ _ => bx_ne fun q => by cases q
  exact ⟨{ Grow.refl x with
      encs := fun _ _ h' => bx_keep h h'
      old_ct := fun k u q _ l => (bx_new q).elim id fun ⟨a, _⟩ => by rw [a] at l; cases l },
   fun s => { s with
    enc := fun n i j p u q => ⟨(s.enc n i j p u (e _ _ _ _ ▸ q)).1,
      fun n' i' j' p' u' q' => (s.enc n i j p u (e _ _ _ _ ▸ q)).2 n' i' j' p' u' (e _ _ _ _ ▸ q')⟩
    encTo := fun n i j a u q => (bx_new q).elim (s.encTo n i j a u) fun q => by rw [q.2]; rfl }⟩
theorem ek_enc {b : ISt K} {k : KL K} {k' : RO.KSt K.toKem} {l} {n : KN K × Tk} {i j : Id} {p : Party} {ct : K.CT} {u}
    (h : look b.encs (n, i, j, .inl p) = none) (hc : ¬ (ct ∈ b.made.map (·.2.1) ∨ ct ∈ b.decd)) (hk : k'.keys = k.keys)
    (hm : k'.made = (p, ct, u) :: k.made) : Ek (b, k) (ISt.push { b with
      encs := ((n, i, j, .inl p), (ct, .base b.names.length)) :: b.encs, made := (p, ct, .base b.names.length) :: b.made }
      (.base b.names.length), { k with toKSt := k', log := l }) := by
  have h1 : ∀ e ∈ b.made, e.2.1 ≠ ct := fun e he q => hc (.inl (List.mem_map.2 ⟨e, he, q⟩))
  refine ⟨{ grow_push (b, k) (.base b.names.length) with
      encs := fun _ _ h' => bx_keep h h', made := fun _ h => List.mem_cons_of_mem _ h, dec := fun q c m d => ⟨d.1, ?_⟩
      keys := fun q v h => hk ▸ h
      old_ct := fun t v q a _ => (bx_new q).elim id fun ⟨_, e⟩ => absurd (.inr (by rw [e] at a; exact a)) hc }, fun s =>
    { s with
      made := fun e he => ?_, made_inj := fun e he e' he' o => ?_, kem := fun e he => ?_, enc := fun n₁ i₁ j₁ p₁ v q => ?_
      encTo := fun n₁ i₁ j₁ a v q => s.encTo n₁ i₁ j₁ a v ((bx_ne fun e => by cases e).symm.trans q)
      opened := fun m v q => (s.opened m v q).imp_right fun ⟨a, b, c, d, e, f, g, i⟩ => ⟨a, b, c, d, e, f, List.mem_append_left _ g, i⟩
      sent := SentOk.push (a := b) (l := [.base b.names.length]) s.sent rfl rfl (fun _ _ h => h) fun _ _ _ _ _ m => by simp at m
      due := due_nil.2 fun m d => ?_ }⟩
  · have ne : ct ≠ c := fun e => hc (.inr (e ▸ d.1))
    have := d.2; unfold decN at this ⊢
    simp only [ISt.push, List.find?_cons, ne, and_false, decide_false, hk]; exact this
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨_, by simp [ISt.push], rfl⟩
    · obtain ⟨a, h1, h2⟩ := s.made e he; exact ⟨a, by simp only [ISt.push, List.length_append]; exact Nat.lt_add_right _ h1, h2⟩
  · rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
    · rfl
    · obtain ⟨a, h2, h3⟩ := s.made e' he'
      rcases o with o | o
      · exact absurd o.symm (h1 e' he')
      · rw [h3] at o; cases o; exact absurd h2 (Nat.lt_irrefl _)
    · obtain ⟨a, h2, h3⟩ := s.made e he
      rcases o with o | o
      · exact absurd o (h1 e he)
      · rw [h3] at o; cases o; exact absurd h2 (Nat.lt_irrefl _)
    · exact s.made_inj e he e' he' o
  · rcases List.mem_cons.1 (hm ▸ he :) with rfl | he
    · exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨m, q⟩ := s.kem e he; exact ⟨m, List.mem_cons_of_mem _ q⟩
  · rcases bx_new q with q | ⟨e1, e2⟩
    · refine ⟨List.mem_cons_of_mem _ (s.enc _ _ _ _ _ q).1, fun n' i' j' p' v' q' o => ?_⟩
      rcases bx_new q' with q' | ⟨_, e2⟩
      · exact (s.enc _ _ _ _ _ q).2 _ _ _ _ _ q' o
      · exact absurd (by rw [o, e2]) (h1 _ (s.enc _ _ _ _ _ q).1)
    · cases e1; cases e2
      refine ⟨List.mem_cons_self, fun n' i' j' p' v' q' o => ?_⟩
      rcases bx_new q' with q' | ⟨e1, _⟩
      · exact absurd o.symm (h1 _ (s.enc _ _ _ _ _ q').1)
      · cases e1; rfl
  · obtain ⟨d1, th, i', w, ids, l, e, d2⟩ := d
    refine due_nil.1 s.due m ⟨?_, th, i', w, ids, l, e, d2⟩
    have : m ∈ b.names ∨ m = .base b.names.length := by simpa [ISt.push] using d1
    exact this.resolve_right fun q => by rw [q] at e; cases e
theorem ek_ro {d : Call K} (v : Big) (h : look x.1.ro d = none) (ha : apart d = false) (ho : ownC x.1 d = none) :
    Ek x ({ x.1 with ro := (d, v) :: x.1.ro }, x.2) := ⟨(ro_key v h ha ho).grow, fun s => by
  have g := ro_key v h ha ho
  obtain ⟨i1, i2⟩ := g.2.2.2.1 ⟨s.inj, s.seen⟩
  exact { s with
    inj := i1, seen := i2
    own := fun e he => ⟨(s.own e he).1, fun o => ⟨fun c u k m => (g.2.2.2.2 _ _ m).elim (((s.own e he).2 o).1 c u k)
      fun q => owner_none q e he rfl o k.symm, ((s.own e he).2 o).2⟩⟩ }⟩
theorem supp_half {τ : Type} {st : Step τ (KemQ K.toKem) (KemA K.toKem)} {t : τ} (x : SB K) (n : KN K) {i j cx lo hi}
    {f : ISt K → KN K → KP K α} {r} (h : ((x.1.half n (.pair i j cx lo hi) f).run st t).Supp r) : ∃ o u, Ek x ({ x.1 with ro := o }, x.2) ∧
      HidEq x.1 { x.1 with ro := o } ∧ HalfN ({ x.1 with ro := o }, x.2) n (.pair i j cx lo hi) u ∧ ((f { x.1 with ro := o } u).run st t).Supp r := by
  cases n with
  | val v =>
    have o : ownC x.1 (.key v (.pair i j cx lo hi)) = none := owner_no rfl v
    simp only [ISt.half] at h
    cases q : look x.1.ro (.key v (.pair i j cx lo hi)) with
    | some b => rw [call_some o q] at h; exact ⟨_, _, ⟨.refl x, id⟩, .refl _, ⟨b, q, rfl⟩, h⟩
    | none =>
      rw [call_key o q rfl] at h
      obtain ⟨b, _, h⟩ := supp_bind h
      exact ⟨_, _, ek_ro b q rfl o, hid_ro rfl b _, ⟨b, bx_self, rfl⟩, h⟩
  | _ => exact ⟨_, _, ⟨.refl x, id⟩, .refl _, rfl, h⟩

end E2E.AR
