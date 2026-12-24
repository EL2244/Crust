import Model.TR.BxB
set_option linter.unusedSimpArgs false
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {x y : SB K}
attribute [local irreducible] unifT

def Easy : BQ K → Prop | .eval _ (.vtag ..) => False | .vkey .. => False | .seal .. => False | _ => True
def Keep (x y : SB K) : Prop := y.1.τ = x.1.τ ∧ y.1.pend = x.1.pend ∧ y.1.opened = x.1.opened ∧ y.1.link = x.1.link
def Gives (x y : SB K) (n : KN K) : Prop := Keep x y ∧ y.1.names = x.1.names ++ [n]
def NewO (x y : SB K) (n : KN K) (c : KCall K) : Prop :=
  NewP x y (fun u => u = gkey x.1 n c ∧ (isVal n = true → Sound x → Owned x.1 u)) ∧ (isVal n = true → noOwn c = true → y.1.priv = x.1.priv)
def Out (x : SB K) (q : BQ K) (a : BA K) (y : SB K) : Prop := Ev x y ∧
  match q with
  | .hash b => ∃ v, a = .y v ∧ (lazy (univ Y) x.1.τ b).Supp (v, y.1.τ) ∧ y = ({ x.1 with τ := y.1.τ }, x.2)
  | .ro c => Keep x y ∧ y.1.names = x.1.names ∧ ∃ z, a = .big z ∧ match c with
      | .pub _ => look y.1.ro c = some z ∧ y.1.priv = x.1.priv
      | .key v u => (apart (.key v u) = true → ans y.1 (.val v) u = some z) ∧ NewO x y (.val v) u
  | .ek p => y.1 = x.1 ∧ ∃ k, y.2.keys p = some k ∧ a = .ek k.1
  | .mention v => Keep x y ∧ y.1.names = x.1.names ∧ v ∈ y.1.seen ∧ y.1.priv = x.1.priv
  | .hedge p => Gives x y (.hedge p) ∧ a = .h x.1.names.length ∧ y.1.priv = x.1.priv
  | .derive h c => ∃ n, Gives x y n ∧ a = .h x.1.names.length ∧ (isVal n = true ∨ n = .der (x.1.name h) c) ∧ NewO x y (x.1.name h) c ∧
      (noOwn c = true → y.1.priv = x.1.priv ∧ ((∀ i j th w, c ≠ .vtag i j th w) → DerN y (x.1.name h) c n))
  | .enc sv tk i j p => ∃ ct n, Gives x y n ∧ a = .ct ct x.1.names.length ∧
      look y.1.encs ((x.1.name sv, tk), i, j, .inl p) = some (ct, n) ∧ y.1.priv = x.1.priv
  | .encTo sv tk i j e => ∃ ct n, Gives x y n ∧ a = .ct ct x.1.names.length ∧
      look y.1.encs ((x.1.name sv, tk), i, j, .inr e) = some (ct, n) ∧ y.1.priv = x.1.priv
  | .dec p ct => ∃ n, Gives x y n ∧ a = .h x.1.names.length ∧ (Sound x → DecAt y p ct n) ∧ y.1.priv = x.1.priv
  | .pair u v i j cx l r => ∃ n, Gives x y n ∧ a = .h x.1.names.length ∧ PairN y (x.1.name u) (x.1.name v) i j cx l r n ∧
      y.1.priv = x.1.priv
  | .eval h c => Keep x y ∧ y.1.names = x.1.names ∧ ∃ z, a = .big z ∧ ans y.1 (x.1.name h) c = some z ∧ NewO x y (x.1.name h) c
  | .check h c n tag => Keep x y ∧ y.1.names = x.1.names ∧ NewO x y (x.1.name h) c ∧ (isVal (x.1.name h) = false → y.1.priv = x.1.priv) ∧
      ∃ t, a = .bit t ∧ (t = true → ∃ z, tag = z.take n ∧ ans y.1 (x.1.name h) c = some z)
  | .sum sk b => y = x ∧ ∃ t, a = .bit t ∧ (t = true ↔ x.1.bytes (x.1.name sk) = some b)
  | .tell h => y = x ∧ ∀ v, x.1.name h = .val v → a = .bytes v
  | _ => True

theorem Cl.keep {b : ISt K} (g : Cl x b) : Keep x (b, x.2) ∧ b.names = x.1.names := by rw [g.eq]; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
theorem Cl.gives {b : ISt K} (g : Cl x b) {n : KN K} (hn : isLow n = true) : Ev x (b.push n, x.2) ∧ Gives x (b.push n, x.2) n :=
  ⟨g.ev.trans (ev_push' (b, x.2) hn), g.keep.1, by simp only [ISt.push, g.keep.2]⟩
theorem Ro.keep {b : ISt K} (g : Ro x b) : Keep x (b, x.2) ∧ b.names = x.1.names := g.cl.keep
theorem Ro.priv {b : ISt K} (g : Ro x b) : b.priv = x.1.priv := by rw [g.1]
theorem Ro.name {b : ISt K} (g : Ro x b) (h : Nat) : b.name h = x.1.name h := by simp only [ISt.name, g.keep.2]
theorem AllK.ret {st} {α : Type} {p : α → KS K → Prop} {a : α} {k : KS K} (h : p a k) : AllK st p (.ret a : KP K α) k := h
theorem all_half {st} {α : Type} {p : α → KS K → Prop} (s : ISt K) (k : KS K) (n : KN K) (c : KCall K) (hc : noOwn c = true)
    {f : ISt K → KN K → KP K α} (h : ∀ s' u, Ro (s, k) s' → HalfN (s', k) n c u → AllK st p (f s' u) k) : AllK st p (s.halfG n c f) k := by
  cases n with
  | val v => exact all_call s k (.key v c) (owner_no hc v) fun s' z r e _ => h s' _ r ⟨z, e, rfl⟩
  | _ => exact h s _ (.refl (s, k)) rfl
noncomputable abbrev kstep (K : Kem1) (nk cm : Nat) : Step (KS K) (KemQ K.toKem) (KemA K.toKem) := (kemSys K.toKem nk cm false).step
theorem supp_withKey {α : Type} {nk : Nat} {s : KS K} {p : Party} {f : KS K → K.EK × K.DK → Dist α} {r : α}
    (h : (withKey K.toKem nk s p f).Supp r) : ∃ s' k, s'.keys p = some k ∧ (∀ q u, s.keys q = some u → s'.keys q = some u) ∧
      s'.made = s.made ∧ (f s' k).Supp r := by
  unfold withKey at h; split at h
  · rename_i k e; exact ⟨s, k, e, fun _ _ h => h, rfl, h⟩
  · rename_i e; split at h
    · obtain ⟨_, h, _⟩ := h; cases h
    · obtain ⟨k, _, h⟩ := supp_bind h
      refine ⟨{ s with keys := upd s.keys p (some k), nk := s.nk + 1 }, k, by simp [upd], fun q u hq => ?_, rfl, h⟩
      have : q ≠ p := fun c => by rw [c, e] at hq; cases hq
      simp [upd, this, hq]
theorem ev_keys {b : ISt K} {k k' : KS K} (h : ∀ q u, k.keys q = some u → k'.keys q = some u) (hm : k'.made = k.made) : Ev (b, k) (b, k') :=
  ⟨{ Grow.refl (b, k) with
      keys := h
      dec := fun p ct n d => ⟨d.1, by
        have := d.2; unfold decN at this ⊢; dsimp only at this ⊢; split at this
        · exact this
        · cases e : k.keys p with
          | none => rw [e] at this; cases this
          | some u => rw [h p u e]; rwa [e] at this⟩ },
   fun s => { s with kem := by rw [hm]; exact s.kem }⟩
theorem ev_decd (x : SB K) (ct : K.CT) : Ev x ({ x.1 with decd := ct :: x.1.decd }, x.2) :=
  ⟨{ Grow.refl x with dec := fun _ _ _ d => ⟨List.mem_cons_of_mem _ d.1, d.2⟩, decd := fun _ h => List.mem_cons_of_mem _ h },
   fun s => { s with }⟩
theorem ev_encTo {t : (KN K × Tk) × Id × Id × K.EK} (h : look x.1.encs (t.1, t.2.1, t.2.2.1, .inr t.2.2.2) = none) (ct : K.CT) (v : Bytes) :
    Ev x ({ x.1 with encs := ((t.1, t.2.1, t.2.2.1, .inr t.2.2.2), (ct, .val v)) :: x.1.encs }, x.2) := by
  have e : ∀ n i j p, look (((t.1, t.2.1, t.2.2.1, Sum.inr t.2.2.2), (ct, KN.val v)) :: x.1.encs) (n, i, j, .inl p) =
      look x.1.encs (n, i, j, .inl p) := fun _ _ _ _ => bx_ne fun q => by cases q
  exact ⟨{ Grow.refl x with
      encs := fun _ _ h' => bx_keep h h'
      old_ct := fun k u q _ l => (bx_new q).elim id fun ⟨a, _⟩ => by rw [a] at l; cases l },
   fun s => { s with
    enc := fun n i j p u q => ⟨(s.enc n i j p u (e _ _ _ _ ▸ q)).1,
      fun n' i' j' p' u' q' => (s.enc n i j p u (e _ _ _ _ ▸ q)).2 n' i' j' p' u' (e _ _ _ _ ▸ q')⟩
    encTo := fun n i j a u q => (bx_new q).elim (s.encTo n i j a u) fun q => by rw [q.2]; rfl }⟩
theorem ev_enc {b : ISt K} {k k' : KS K} {n : KN K × Tk} {i j : Id} {p : Party} {ct : K.CT} {u}
    (h : look b.encs (n, i, j, .inl p) = none) (hc : ¬ (ct ∈ b.made.map (·.2.1) ∨ ct ∈ b.decd)) (hk : k'.keys = k.keys)
    (hm : k'.made = (p, ct, u) :: k.made) : Ev (b, k) (ISt.push { b with
      encs := ((n, i, j, .inl p), (ct, .base b.names.length)) :: b.encs, made := (p, ct, .base b.names.length) :: b.made }
      (.base b.names.length), k') := by
  have h1 : ∀ e ∈ b.made, e.2.1 ≠ ct := fun e he q => hc (.inl (List.mem_map.2 ⟨e, he, q⟩))
  refine ⟨{ grow_push (b, k) (.base b.names.length) with
      encs := fun _ _ h' => bx_keep h h', made := fun _ h => List.mem_cons_of_mem _ h, dec := fun q c m d => ⟨d.1, ?_⟩
      keys := fun q v h => by rw [hk]; exact h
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
  · rw [hm] at he; rcases List.mem_cons.1 he with rfl | he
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

end E2E.TR
