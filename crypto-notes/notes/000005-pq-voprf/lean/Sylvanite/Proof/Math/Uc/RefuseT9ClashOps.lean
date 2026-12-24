import Sylvanite.Proof.Math.Uc.RefuseT9ClashInv
/-! Hash queries and outputs keep the invariant on names. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {lim : ℕ∞} {n m : ℕ} {α β : Type} {H : Q → A}
namespace T9c

/-- The ghost kept its servers and sessions. -/
def Sm (k k' : GLow C F) : Prop := k'.1.servers = k.1.servers ∧ k'.1.sessions = k.1.sessions

theorem mem_at {l : List (Triple × F)} {p v} : v ∈ at' l p ↔ (p, v) ∈ l := by
  simp only [at', List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨a, ⟨m, e⟩, e'⟩ => by rw [← e, ← e']; exact m, fun m => ⟨_, ⟨m, rfl⟩, rfl⟩⟩

variable (hl : Laws U bytes H) (ha : Apart U) {k k' : GLow C F} {b b' : Books F}
include hl ha

theorem test {p r v o res} (sy : Sy P H k.1.servers.keys p r o) (ow : Own k.1.servers.keys r p.1)
    (h : May H (glow U bytes (op (.test p r v)) k) (res, k')) :
    Sm k k' ∧ NG k.2 k'.2 ∧ res = decide (o = some v) := by
  obtain ⟨c, s, e1, e2, g⟩ := may_test ha h
  obtain ⟨o', s', rfl⟩ := sy_of hl ow s
  obtain ⟨-, rfl⟩ := sy.unique s'
  refine ⟨⟨congrArg (·.servers) e2, congrArg (·.sessions) e2⟩, .of g, e1.trans ?_⟩
  cases o <;> simp

theorem search' {p r o g l res} (sy : Sy P H k.1.servers.keys p r o) (ow : Own k.1.servers.keys r p.1)
    (h : May H (glow U bytes (search p r g l) k) (res, k')) :
    Sm k k' ∧ NG k.2 k'.2 ∧ (∀ a, res = some a → a ∈ l ∧ o = some (g a)) ∧
      (res = none → ∀ a ∈ l, o ≠ some (g a)) := by
  induction l generalizing k with
  | nil => cases of_pure (H := H) h; exact ⟨⟨rfl, rfl⟩, fun _ _ => id, by simp, by simp⟩
  | cons a l ih =>
    rw [search, glow_bind] at h
    obtain ⟨⟨t, k₁⟩, h₁, h₂⟩ := may_bind.1 h
    obtain ⟨s, g₁, rfl⟩ := test hl ha sy ow h₁
    dsimp only at h₂
    split_ifs at h₂ with e
    · cases of_pure (H := H) h₂
      exact ⟨s, g₁, by rintro _ ⟨⟩; exact ⟨.head _, by simpa using e⟩, by simp⟩
    · obtain ⟨s', g₂, x, y⟩ := ih (s.1 ▸ sy) (s.1 ▸ ow) h₂
      refine ⟨⟨s'.1.trans s.1, s'.2.trans s.2⟩, g₁.trans g₂, fun a e => (x a e).imp_left (.tail _),
        fun n a m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      exacts [by simpa using e, y n a m]

omit ha in
theorem sy_ex {ks : Ks S} {r} {p : Triple} (ow : Own ks r p.1) : ∃ o, Sy P H ks p r o := by
  obtain ⟨k, e, rfl⟩ := ow.get
  obtain ⟨o, g, -⟩ := hl.symbol (P.key k.1) (S.ref k.1) p.2.1 p.2.2
  exact ⟨o, k, e, rfl, g⟩

/-- What a step that adds no key does. -/
def Step (P : Shape S C O F) (H : Q → A) (n w : ℕ) (b : Books F) (k : GLow C F) (b' : Books F)
    (k' : GLow C F) : Prop :=
  Sm k k' ∧ b'.f.keys = b.f.keys ∧ b'.dead = b.dead ∧ Up b b' ∧ b'.asked.length ≤ b.asked.length + w ∧
    (b'.asked.length ≤ n → ¬ Vd P H b' k.1.servers.keys → J P H b k.1.servers.keys k.2 →
      J P H b' k.1.servers.keys k'.2)

theorem hash_step {q a} (hk : b.f.keys = refs k.1.servers.keys)
    (h : May H (glow U bytes (bookHash P q b) k) ((a, b'), k')) : Step P H n 1 b k b' k' := by
  have pl : May H (glow U bytes ((·, b) <$> pub (Comp.ask q)) k) ((a, b'), k') → Step P H n 1 b k b' k' := by
    intro h
    rw [glow_map] at h
    obtain ⟨o, h, e⟩ := may_map.1 h
    cases may_pub_ask h; cases e
    exact ⟨⟨rfl, rfl⟩, rfl, rfl, .of ⟨rfl, rfl, rfl, rfl⟩, by simp, fun _ _ j =>
      j.frame ⟨rfl, rfl, rfl, rfl⟩ (List.prefix_refl _) (by simp [NG])⟩
  unfold bookHash at h
  split at h
  swap
  · exact pl h
  rename_i r t x v rd
  split at h
  swap
  · exact pl h
  rename_i i ow
  replace ow : Own k.1.servers.keys r i := by rw [Own, ← hk]; exact ow
  obtain ⟨o, sy⟩ := sy_ex hl (p := (i, t, x)) ow
  simp only [glow_bind] at h
  obtain ⟨⟨res, k₁⟩, h₁, h₂⟩ := may_bind.1 h
  obtain ⟨s, g₁, rfl⟩ := test hl ha sy ow h₁
  dsimp only at h₂
  clear h h₁ pl
  by_cases e : decide (o = some v) = true
  swap
  · rw [if_neg e, glow_bind] at h₂
    obtain ⟨⟨δ, k₂⟩, h₃, h₄⟩ := may_bind.1 h₂
    obtain ⟨s', g₂, y, z⟩ := search' hl ha (s.1 ▸ sy) (s.1 ▸ ow) h₃
    rw [glow_map] at h₄
    obtain ⟨_, h₅, e'⟩ := may_map.1 h₄
    cases may_last h₅; cases e'
    replace e : o ≠ some v := by simpa using e
    refine ⟨⟨s'.1.trans s.1, s'.2.trans s.2⟩, rfl, rfl, ⟨by simp, .refl _, .refl _⟩, by simp,
      fun _ _ j => j.add (g₁.trans g₂) (List.subset_cons_self ..) (fun _ => id) (fun _ _ => id)
        (fun _ _ _ _ _ f _ _ _ => f) j.known j.devs ⟨r, i, t, x, v, o, rd, ow, sy, ?_⟩⟩
    rcases δ with _ | δ
    · refine .inl ⟨rfl, .inr ⟨e, .head _⟩, ?_⟩
      rintro δ c (⟨rfl, -⟩ | f) rfl rfl
      · simp at e
      · exact z rfl δ (mem_at.2 f) (by rw [mul_div_cancel_left₀ _ (j.devs _ f).1])
    · obtain ⟨f, rfl⟩ := y δ rfl
      exact .inr ⟨δ, _, rfl, rfl, (mul_div_cancel₀ _ (j.devs _ (mem_at.1 f)).1).symm, .inr (mem_at.1 f)⟩
  · rw [if_pos e] at h₂
    obtain rfl : o = some v := by simpa using e
    have fin : ∀ (s₁ : Books F), s₁.f.keys = b.f.keys → s₁.dead = b.dead → s₁.asked = b.asked →
        s₁.ones = b.ones → s₁.devs = b.devs → (s₁.known = b.known ∧ (b.known.lookup (i, t, x)).isSome ∨
          s₁.known = ((i, t, x), v) :: b.known) →
        May H (glow U bytes ((·, s₁) <$> op (.last q
          (if (i, t, x) ∈ s₁.ones then .inr ((i, t, x), 1) else .inl q))) k₁) ((a, b'), k') → Step P H n 1 b k b' k' := by
      intro s₁ a1 a2 a3 a4 a5 a6 h
      rw [glow_map] at h
      obtain ⟨_, h₅, e'⟩ := may_map.1 h
      cases may_last h₅; cases e'
      have fi : ∀ p δ, Filed b' p δ ↔ Filed b p δ := by simp [Filed, a4, a5]
      refine ⟨s, a1, a2, ⟨a3 ▸ le_rfl, a4 ▸ .refl _, a5 ▸ .refl _⟩, by simp [a3],
        fun _ _ j => j.add g₁ (a3 ▸ .refl _) (fun p => ?_) (fun _ _ => (fi _ _).2)
          (fun _ _ _ _ _ f _ _ _ => (fi _ _).1 f) (fun p w => ?_) (a5 ▸ j.devs)
          ⟨r, i, t, x, v, _, rd, ow, sy, ?_⟩⟩
      · rcases a6 with ⟨a, -⟩ | a <;> rw [a]
        · exact id
        · rw [List.lookup_cons]; split <;> simp
      · rcases a6 with ⟨a, -⟩ | a <;> rw [a]
        · exact j.known p w
        · rw [List.lookup_cons]; split
          · rename_i e; rintro ⟨⟩; rw [eq_of_beq e]; exact ⟨r, sy⟩
          · exact j.known p w
      · rw [a4]; split_ifs with c
        · exact .inr ⟨1, v, rfl, rfl, (one_mul _).symm, (fi _ _).2 (.inl ⟨rfl, c⟩)⟩
        · refine .inl ⟨rfl, .inl ⟨rfl, ?_⟩, ?_⟩
          · rcases a6 with ⟨a, a'⟩ | a <;> rw [a]
            exacts [a', by simp]
          · rintro δ c' f ⟨⟩ e
            rcases (fi _ _).1 f with f | f
            · exact c f.2
            · exact (j.devs _ f).2 (mul_right_cancel₀ (sy.ne hl).1 (e.symm.trans (one_mul _).symm))
    refine fin _ ?_ ?_ ?_ ?_ ?_ ?_ h₂ <;> split_ifs with c <;> (try split) <;>
      first | rfl | exact .inl ⟨rfl, c⟩ | exact .inr rfl | (rename_i e'; rw [spend_eq e'])

theorem out_step {p ref δ y n'} (ow : Own k.1.servers.keys ref p.1) (z : δ ≠ 0) (hn : δ = 1 ∨ n' = n)
    (h : May H (glow U bytes (bookOut P bytes n' p ref δ b) k) ((y, b'), k')) :
    Step P H n 0 b k b' k' ∧ b'.short = b.short := by
  obtain ⟨o, sy⟩ := sy_ex hl ow
  have one : ∀ {k₁ nm} {s₁ : Books F}, Sm k k₁ → NG k.2 k₁.2 →
      May H (glow U bytes ((fun y => (bytes y, s₁)) <$> op (.out p δ nm)) k₁) ((y, b'), k') →
      b' = s₁ ∧ Sm k k' ∧ ∀ c, o = some c → ∃ u, NG k.2 u ∧
        k'.2 = .named (P.last (ref, p.2.1, p.2.2, δ * c)) nm :: u := by
    intro k₁ nm s₁ s g h
    rw [glow_map] at h
    obtain ⟨w, h', e⟩ := may_map.1 h
    cases e
    obtain ⟨c, u, s', e1, g', -, e2⟩ := may_out (p := p) (δ := δ) (nm := nm) (k := k₁) (o := w) ha h'
    rw [s.1] at s'
    obtain ⟨o', s'', rfl⟩ := sy_of hl ow s'
    obtain ⟨-, rfl⟩ := sy.unique s''
    refine ⟨rfl, ⟨(congrArg (·.servers) e1).trans s.1, (congrArg (·.sessions) e1).trans s.2⟩, ?_⟩
    rintro c rfl
    exact ⟨u, g.trans (.of g'), e2⟩
  -- filed under the deviation
  have inr : ∀ {k₁} (s₁ : Books F), Sm k k₁ → NG k.2 k₁.2 → s₁.f = b.f → s₁.dead = b.dead →
      s₁.short = b.short → s₁.asked = b.asked → s₁.known = b.known → b.ones ⊆ s₁.ones → b.devs ⊆ s₁.devs →
      Filed s₁ p δ → (∀ a ∈ s₁.devs, a ∈ b.devs ∨ (a = (p, δ) ∧ δ ≠ 1)) →
      (b.asked.length ≤ n → ∀ p' δ' r c v, Filed s₁ p' δ' → Sy P H k.1.servers.keys p' r (some c) →
        Wit b p' (some c) v → v = δ' * c → Filed b p' δ') →
      May H (glow U bytes ((fun y => (bytes y, s₁)) <$> op (.out p δ (.inr (p, δ)))) k₁) ((y, b'), k') →
      Step P H n 0 b k b' k' ∧ b'.short = b.short := by
    intro k₁ s₁ s g a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 h
    obtain ⟨rfl, s', t⟩ := one s g h
    refine ⟨⟨s', a1 ▸ rfl, a2, ⟨a4 ▸ le_rfl, a6, a7⟩, a4 ▸ le_rfl, fun l vd j => ?_⟩, a3⟩
    rcases o with _ | c
    · exact (vd ⟨p, List.mem_append.2 (a8.imp And.right (List.mem_map_of_mem (f := Prod.fst))), ref, sy⟩).elim
    obtain ⟨u, g, e⟩ := t c rfl
    rw [e]
    exact j.add g (a4 ▸ .refl _) (a5 ▸ fun _ => id)
      (fun _ _ => .imp (And.imp_right (a6 ·)) (a7 ·)) (a10 (a4 ▸ l)) (a5 ▸ j.known)
      (fun a x => (a9 a x).elim (j.devs a) fun e => e.1 ▸ ⟨z, e.2⟩)
      ⟨ref, p.1, p.2.1, p.2.2, _, _, (sy.ne hl).2 _, ow, sy, .inr ⟨δ, c, rfl, rfl, rfl, a8⟩⟩
  -- filed under the query
  have inl : ∀ {k₁ v}, Sm k k₁ → NG k.2 k₁.2 →
      (J P H b k.1.servers.keys k.2 → ¬ Filed b p δ ∧ ∃ c, o = some c ∧ v = δ * c ∧ Wit b p o v) →
      May H (glow U bytes ((fun y => (bytes y, b)) <$>
        op (.out p δ (.inl (P.last (ref, p.2.1, p.2.2, v))))) k₁) ((y, b'), k') →
      Step P H n 0 b k b' k' ∧ b'.short = b.short := by
    intro k₁ v s g w h
    obtain ⟨rfl, s', t⟩ := one s g h
    refine ⟨⟨s', rfl, rfl, .of ⟨rfl, rfl, rfl, rfl⟩, le_rfl, fun l vd j => ?_⟩, rfl⟩
    obtain ⟨nf, c, rfl, rfl, w⟩ := w j
    obtain ⟨u, g, e⟩ := t c rfl
    rw [e]
    refine j.add g (.refl _) (fun _ => id) (fun _ _ => id) (fun _ _ _ _ _ f _ _ _ => f) j.known j.devs
      ⟨ref, p.1, p.2.1, p.2.2, _, _, (sy.ne hl).2 _, ow, sy, .inl ⟨rfl, w, ?_⟩⟩
    rintro δ' _ f ⟨⟩ e
    exact nf (mul_right_cancel₀ (sy.ne hl).1 e ▸ f)
  have r : Sm k k := ⟨rfl, rfl⟩
  have old : Filed b p δ → May H (glow U bytes ((fun y => (bytes y, b)) <$>
      op (.out p δ (.inr (p, δ)))) k) ((y, b'), k') → Step P H n 0 b k b' k' ∧ b'.short = b.short :=
    fun f => inr b r (fun _ _ => id) rfl rfl rfl rfl rfl (.refl _) (.refl _) f (fun _ => .inl)
      fun _ _ _ _ _ _ f _ _ _ => f
  unfold bookOut at h
  dsimp only at h
  split_ifs at h with c1 c2 c3
  · exact old (.inl ⟨c1, c2⟩) h
  · subst c1
    rcases hk : b.known.lookup p with _ | v <;> rw [hk] at h
    · refine inr { b with ones := p :: b.ones } r (fun _ _ => id) rfl rfl rfl rfl rfl (List.subset_cons_self ..) (.refl _)
        (.inl ⟨rfl, .head _⟩) (fun _ => .inl) ?_ h
      rintro - p' δ' r c v (⟨rfl, f⟩ | f) sy' w rfl
      swap
      · exact .inr f
      rcases List.mem_cons.1 f with rfl | f
      · rcases w with ⟨-, w⟩ | ⟨w, -⟩ <;> simp [hk] at w
      · exact .inl ⟨rfl, f⟩
    · refine inl r (fun _ _ => id) (fun j => ⟨(·.elim (c2 ·.2) fun f => (j.devs _ f).2 rfl), ?_⟩) h
      obtain ⟨r', sy'⟩ := j.known p v hk
      obtain ⟨-, rfl⟩ := sy.unique sy'
      exact ⟨v, rfl, (one_mul _).symm, .inl ⟨rfl, by simp [hk]⟩⟩
  · exact old (.inr c3) h
  · rw [glow_bind] at h
    obtain ⟨⟨w, k₁⟩, h₁, h₂⟩ := may_bind.1 h
    obtain ⟨s, g, x, x'⟩ := search' hl ha sy ow h₁
    obtain rfl : n' = n := hn.resolve_left c1
    rcases w with _ | v
    · refine inr { b with devs := (p, δ) :: b.devs } s g rfl rfl rfl rfl rfl (.refl _) (List.subset_cons_self ..) (.inr (.head _))
        (fun a m => (List.mem_cons.1 m).symm.imp_right (⟨·, c1⟩)) ?_ h₂
      rintro l p' δ' r c v (f | f) sy' w rfl
      · exact .inl f
      rcases List.mem_cons.1 f with f | f
      swap
      · exact .inr f
      cases f
      obtain ⟨-, rfl⟩ := sy.unique sy'
      rcases w with ⟨e, -⟩ | ⟨-, w⟩
      · exact (c1 (mul_right_cancel₀ (sy.ne hl).1 ((Option.some.inj e).symm.trans (one_mul _).symm))).elim
      · refine (x' rfl (δ * c) ?_ (by rw [mul_div_cancel_left₀ _ z])).elim
        rw [List.take_of_length_le (le_trans (by simp [at', List.length_filter_le]) l)]
        exact mem_at.2 w
    · obtain ⟨m, rfl⟩ := x v rfl
      refine inl s g (fun _ => ⟨(·.elim (c1 ·.1) c3), _, rfl, (mul_div_cancel₀ _ z).symm,
        .inr ⟨fun e => c1 ?_, mem_at.1 (List.mem_of_mem_take m)⟩⟩) h₂
      have e := Option.some.inj e
      have nz := (sy.ne hl).1
      rw [e] at nz
      exact mul_right_cancel₀ nz (by rw [one_mul]; nth_rewrite 1 [← e]; exact mul_div_cancel₀ _ z)

omit hl ha in
theorem Step.trans {k'' : GLow C F} {b''} (h : Step P H n 0 b k b' k') (h' : Step P H n 0 b' k' b'' k'') :
    Step P H n 0 b k b'' k'' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h'
  rw [a1.1] at c6
  exact ⟨⟨c1.1.trans a1.1, c1.2.trans a1.2⟩, c2.trans a2, c3.trans a3, a4.trans c4, c5.trans a5,
    fun l v j => c6 l v (a6 (c4.1.trans l) (fun x => v (x.mono c4 (List.prefix_refl _))) j)⟩

omit hl ha in
theorem Step.quiet (s : Sm k k') (g : NG k.2 k'.2) (e1 : b'.f.keys = b.f.keys) (e2 : b'.dead = b.dead)
    (e : Eq4 b b') : Step P H n 0 b k b' k' :=
  ⟨s, e1, e2, .of e, e.1 ▸ le_rfl, fun _ _ j => j.frame e (List.prefix_refl _) g⟩

theorem outs_step {i ref t l ys n'} (ow : Own k.1.servers.keys ref i)
    (z : ∀ a ∈ l, a.2 ≠ 0 ∧ (a.2 = 1 ∨ n' = n))
    (h : May H (glow U bytes (bookOuts P bytes n' i ref t l b) k) ((ys, b'), k')) :
    Step P H n 0 b k b' k' ∧ b'.short = b.short := by
  induction l generalizing b k ys with
  | nil =>
    cases of_pure (H := H) h
    exact ⟨.quiet ⟨rfl, rfl⟩ (fun _ _ => id) rfl rfl ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  | cons a l ih =>
    rw [bookOuts, glow_bind] at h
    obtain ⟨⟨⟨y, b₁⟩, k₁⟩, h₁, h₂⟩ := may_bind.1 h
    obtain ⟨s, e⟩ := out_step (n := n) hl ha (p := (i, t, a.1)) ow (z a (.head _)).1 (z a (.head _)).2 h₁
    simp only [glow_map] at h₂
    obtain ⟨⟨⟨ys', b₂⟩, k₂⟩, h₃, e'⟩ := may_map.1 h₂
    cases e'
    obtain ⟨s', e'⟩ := ih (by rw [s.1.1]; exact ow) (fun a m => z a (.tail _ m)) h₃
    exact ⟨s.trans s', e'.trans e⟩

omit hl ha in
theorem pub_step {c : Comp Q (fun _ => A) β} {a} (h : May H (glow U bytes (pub c) k) (a, k')) :
    Step P H n 0 b k b k' := by
  obtain ⟨-, e, g⟩ := may_pub (Avoids.false _) h
  exact .quiet ⟨congrArg (·.servers) e, congrArg (·.sessions) e⟩ (.of g) rfl rfl ⟨rfl, rfl, rfl, rfl⟩

theorem value_step {i ref t x y} (ow : Own k.1.servers.keys ref i)
    (h : May H (glow U bytes (bookValue P bytes i ref t x b) k) ((y, b'), k')) :
    Step P H n 0 b k b' k' := by
  rw [bookValue, glow_bind] at h
  obtain ⟨⟨⟨l, ok⟩, k₁⟩, h₁, h₂⟩ := may_bind.1 h
  have s := pub_step (n := n) (b := b) h₁
  dsimp only at h₂
  split_ifs at h₂
  · rw [glow_map] at h₂
    obtain ⟨⟨⟨y, b₂⟩, k₂⟩, h₃, e'⟩ := may_map.1 h₂
    cases e'
    exact s.trans (out_step hl ha (p := (i, t, x)) (by rw [s.1.1]; exact ow) one_ne_zero (.inl rfl) h₃).1
  · cases of_pure (H := H) h₂; exact s

end T9c
end Sylvanite.Final.Uc
