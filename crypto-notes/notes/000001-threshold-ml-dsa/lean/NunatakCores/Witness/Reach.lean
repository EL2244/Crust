import NunatakCores.Witness.Run
/-! # The honest run reaches a release and a valid signature -/
noncomputable section
namespace NunatakCores.Witness
open Classical Finset Function Common Common.KeyOnly Local
variable {Q : ℕ} {g : Bytes → Out} {key : Key} {α β : Type} {B : Book row five} {s : Seen row} {V : Vault row}
  {Φ : α × Book row five → Seen row → Vault row → Prop} {M : Set (Item row)}

variable (Q g key) in
/-- Some run of the network beside the functionality with no rule ends in `Φ`. -/
def Can (Φ : α × Book row five → Seen row → Vault row → Prop) (A : Network row five α) (B : Book row five) (s : Seen row) (V : Vault row) : Prop :=
  ∃ r ∈ (fixed (V := fun _ => Out) g ((A.serve (signers Q) B).serve (keeper key) (s, V))).support, Φ r.1 r.2.1 r.2.2
theorem Can.of_net {A : Network row five α} (h : Net Q g key Φ A B s V) : Can Q g key Φ A B s V :=
  let ⟨r, hr⟩ := PMF.support_nonempty _; ⟨r, hr, h r hr⟩
theorem Can.and {Ψ} {A : Network row five α} (h : Can Q g key Φ A B s V) (h' : Net Q g key Ψ A B s V) :
    Can Q g key (fun o s V => Φ o s V ∧ Ψ o s V) A B s V := let ⟨r, hr, e⟩ := h; ⟨r, hr, e, h' r hr⟩
theorem Can.seq {Ψ : β × Book row five → Seen row → Vault row → Prop} {A : Network row five α} {k : α → Network row five β}
    (h : Can Q g key (fun o s V => Can Q g key Ψ (k o.1) o.2 s V) A B s V) : Can Q g key Ψ (A >>= k) B s V := by
  obtain ⟨b, hb, r, hr, e⟩ := h
  exact ⟨r, by rw [serve_seq, serve_seq, fixed_seq]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩, e⟩
/-- A call that the book answers alone. -/
theorem Can.quiet {x : Call row five} {k : x.Reply → Network row five α} {o B'} (e : Book.step Q x B = pure (o, B'))
    (h : Can Q g key Φ (k o) B' s V) : Can Q g key Φ (ask x >>= k) B s V :=
  Can.seq ⟨((o, B'), s, V), by rw [ask, serve_call, signers, e]; exact (PMF.mem_support_pure_iff _ _).2 rfl, h⟩
/-- A call that the functionality answers by `z`. -/
theorem Can.asks {x : Call row five} {k : x.Reply → Network row five α} {y : Ask row} {f : y.Reply → x.Reply × Book row five}
    (e : Book.step Q x B = f <$> vault y) (hy : ∀ a, y ≠ .release a) {z} (hz : z ∈ (truly g key y s V).support)
    (h : Can Q g key Φ (k (f (some z.1)).1) (f (some z.1)).2 (s.note y z.1) z.2) : Can Q g key Φ (ask x >>= k) B s V := by
  refine Can.seq ⟨(f (some z.1), s.note y z.1, z.2), ?_, h⟩
  have e' : fixed (V := fun _ => Out) g (keeper key (.inr y) (s, V)) = (truly g key y s V).map fun r => (some r.1, s.note y r.1, r.2) := by
    cases y with
    | release a => exact absurd rfl (hy a)
    | _ => exact fixed_fmap g _ _
  rw [ask, serve_call, signers, e, serve_map, fixed_fmap, vault, serve_call, e', PMF.map_comp]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩
theorem step_act (hk : B.key = some key.pub) (hr : B.requests[0]? = some one) (x : Act row five) :
    Book.step Q (.act 0 x) B = B.act Q key.pub.pk 0 one x := by simp only [Book.step, hk, hr]
theorem can_block (b : row.Slot) (c : Core row) {k : Option Unit → Network row five α} (h : Early key B M) (new : Item.block (first, b) ∉ M)
    (go : ∀ B', Early key B' (insert (.block (first, b)) M) →
      Can Q g key Φ (k (some ())) B' (s.note (.block (first, b) ()) ()) { V with cores := update V.cores (first, b) c }) :
    Can Q g key Φ (act (.block 0 b ()) >>= k) B s V := by
  refine Can.asks ((step_act h.key h.req _).trans (if_pos ⟨h.on, one_new.2 (.inr ⟨b, rfl⟩), h.made ▸ new⟩)) (by simp)
    ((PMF.mem_support_map_iff _ _ _).2 ⟨c, ?_, rfl⟩) (go _ { h with made := congrArg (insert (Item.block (first, b))) h.made })
  simp only [newCore, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨c.xi, PMF.mem_support_uniformOfFintype _, c.coins, PMF.mem_support_uniformOfFintype _, rfl⟩

theorem can_enter (hQ : 0 < Q) (R) {x : Draw row} (hm : x.masks ∈ Stock.key.support) {k : Option (Option (Vec 6 ℕ)) → Network row five α}
    (h : Early key B M) (all : ∀ y, items.Names y → y ∈ M) (c : V.copies first = none) (it : V.items items = x.items)
    (go : ∀ own B' s' V', V'.draw s' first = x → Can Q g key Φ (k (some own)) B' s' V') : Can Q g key Φ (act (.enter 0 R) >>= k) B s V := by
  refine Can.asks ((step_act h.key h.req _).trans (if_pos ⟨h.on, h.spoiled, Nat.one_pos, h.entered, h.tries ▸ hQ,
    fun y hy => h.made ▸ all y (one_names.1 hy).2⟩)) (by simp) (z := (row.cells (x.term key.1.2 R), V.keep first x)) ?_ (go _ _ _ _ ?_)
  · rw [truly, direct_enter, one_plan]
    refine (PMF.mem_support_map_iff _ _ _).2 ⟨x, ?_, by simp only [Seen.setting]⟩
    simp only [onItems, it, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨x.masks, hm, x.dither, PMF.mem_support_uniformOfFintype _, rfl⟩
  · simp only [Vault.draw, Vault.keep, c, Seen.note, update_self, Option.getD_none, one_plan]
    exact congrArg (Draw.mk · x.masks x.dither) it

/-- Each draw with masks in range is that of some run of the batch. -/
theorem batch_reaches (hQ : 0 < Q) (rest R ρ) (x : Draw row) (hm : x.masks ∈ Stock.key.support) :
    Can Q g key (fun _ s V => V.draw s first = x) (batch rest R ρ) {} {} {} := by
  refine Can.asks (y := .key) rfl (by simp) ((PMF.mem_support_pure_iff _ _).2 rfl) (Can.quiet rfl ?_)
  refine Can.quiet ((step_act rfl rfl _).trans (if_pos ⟨by decide, rfl, fun i i' y a b => (one_names.1 a).1.trans (one_names.1 b).1.symm,
    fun y c => absurd c (one_carries y)⟩)) ?_
  refine Can.quiet ((step_act rfl rfl _).trans (if_pos ⟨by decide, rfl, fun i i' y a b => (one_names.1 a).1.trans (one_names.1 b).1.symm,
    fun y c => absurd c (one_carries y)⟩)) ?_
  generalize hB : Book.setStatus .. = B
  have h : Early key B ∅ := by subst hB; exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, nofun, id, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  refine Can.asks ((step_act h.key h.req _).trans (if_pos ⟨h.on, one_new.2 (.inl rfl), by simp [h.made]⟩)) (by simp)
    ((PMF.mem_support_map_iff _ _ _).2 ⟨x.items.1, ?_, rfl⟩) ?_
  · simp only [newNonce, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨x.items.1.xi, PMF.mem_support_uniformOfFintype _, x.items.1.coins, PMF.mem_support_uniformOfFintype _, x.items.1.u,
      PMF.mem_support_uniformOfFintype _, rfl⟩
  refine can_block (M := insert (.nonce first) ∅) 0 (x.items.2 0) { h with made := congrArg (insert (Item.nonce first)) h.made } (by simp)
    fun B h => can_block 1 (x.items.2 1) h (by simp) fun B h => can_block 2 (x.items.2 2) h (by simp) fun B h => ?_
  refine can_enter hQ _ hm h ?_ rfl (Prod.ext (by simp only [Vault.items, items, update_self]) (funext fun b => ?_))
    fun own B s V draw => Can.of_net ?_
  · rintro y (rfl | ⟨b, rfl⟩)
    · simp [items]
    · fin_cases b <;> simp [items, Plan.block]
  · fin_cases b <;> simp [Vault.items, items, Plan.block]
  have quiet (a : Act row five) (ha : ∀ B, ∃ o B', Book.step Q (.act 0 a) B = pure (o, B')) {B s V} {k : Network row five _}
      (go : ∀ B', Net Q g key (fun (o : (Vec 5 (ZMod 8) × Option (Vec 6 ℕ)) × _) s V => V.draw s first = x) k B' s V) :
      Net Q g key (fun o s V => V.draw s first = x) (act a >>= fun _ => k) B s V := by
    obtain ⟨o, B', e⟩ := ha B
    exact Net.step (e ▸ Ends.pure (go B'))
  have plain (a : Act row five) (ha : ∀ (B : Book row five) pk r, ∃ o B', B.act Q pk 0 r a = pure (o, B')) (B : Book row five) :
      ∃ o B', Book.step Q (.act 0 a) B = pure (o, B') := by
    simp only [Book.step]; split
    exacts [ha .., ⟨_, _, rfl⟩]
  have ite {P : Prop} {_ : Decidable P} {γ : Type} (a b : γ × Book row five) :
      ∃ o B', (if P then pure a else pure b : Adversary row _) = pure (o, B') := by split_ifs <;> exact ⟨_, _, rfl⟩
  cases own with
  | none => exact Net.pure draw
  | some own =>
    exact quiet _ (plain _ fun _ _ _ => ite _ _) fun _ => quiet _ (plain _ fun _ _ _ => ite _ _) fun _ =>
      quiet _ (plain _ fun _ _ _ => ite _ _) fun _ => Net.pure draw

/-- Two signers whose values are all zero. -/
def zeros : Others 2 := ⟨0, 0, 0, 0⟩
/-- **The run reaches a signature.** Under each hash, short key and message, some run of the batch and of steps 1 to 4 shows the release,
signs the message, and gives a triple that the stock verifier accepts. -/
theorem plays (hQ : 0 < Q) (hs : Short key.2) (msg : Bytes) :
    Can Q g key (fun r _ _ => r.2.signed = [msg] ∧ ∃ rel, r.1.2.2.2 = some rel ∧ accepted g key.pub.pk
      (msg, formed key.pub.pk (take 48 (g (muOf g key.pub.pk msg ++ w1Encode r.1.2.1))) (chalOf g key.pub.pk msg r.1.2.1) r.1.2.1 r.1.2.2.1 r.1.1 rel) = 1)
      (do let r ← batch (∑ j, zeros.bits j) (zeros.R key.1.2) (honestRound zeros 0); pure (r.1, ← message msg)) {} {} {} := by
  obtain ⟨x, hx, t, valid⟩ := signs_somewhere g key.1 key.2 hs msg 0
  have R (γ) : zeros.R key.1.2 γ = key.1.2.app ((8⁻¹ : Fq) • up γ - fun _ => (G : Fq)) := by
    simp [Others.R, zeros, up_zero, modq_zero, app_zero]
  obtain ⟨d, hd, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
  have fresh := (behind row ⟨⟨(), 0, 0⟩, fun _ => (), key.1.2.app ((8⁻¹ : Fq) • up (0 : Vec 5 (ZMod 8)) - fun _ => (G : Fq))⟩ key.1.2 row_ok).1 ▸
    (PMF.mem_support_bind_iff _ _ (d, x)).2 ⟨d, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩⟩
  obtain ⟨x', hx', e⟩ := (PMF.mem_support_map_iff _ _ _).1 fresh
  obtain ⟨term, rfl⟩ := Prod.mk.inj e
  simp only [Setting.fresh, onItems, Birth.again, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx'
  obtain ⟨_, ⟨_, ⟨ξ, -, ω, -, rfl⟩, cores, -, rfl⟩, m, hm, u', -, hx'⟩ := hx'
  have arc : x'.items.1.arc () 0 = 0 := by rw [hx']; funext i; simp [Nonce.arc]
  have cells : row.cells d = some 0 := by
    obtain ⟨ε, he, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
    refine cells_some.2 fun i => ?_
    have := boxInt_range he i
    rw [row_cell] at this ⊢
    have v : ((row.moved 0 + modq ε) i).val = ε i := val_of_int (by rw [moved_zero, zero_add]; rfl) (by omega) (by omega)
    exact ⟨fun z => by rw [z, show (-1 : Fq).val = 8380416 by decide] at v; omega, by simp only [Pi.zero_apply]; omega⟩
  have rest : ∑ j, zeros.bits j = 0 := by simp [zeros]
  have round : honestRound zeros 0 0 = centre := by simp [honestRound, centre, zeros]
  rw [rest]
  refine Can.seq ?_
  obtain ⟨r, hr, draw, en, ready⟩ := (batch_reaches (g := g) (key := key) hQ 0 (zeros.R key.1.2) (honestRound zeros 0) x' (hx' ▸ hm)).and
    (batch_ends hQ _ _ _ (honestRound_grid zeros 0))
  have γ : r.1.1.1 = 0 := by have := en.arc; rw [draw, arc] at this; exact this.symm
  have own : r.1.1.2 = some 0 := by have := en.cells; rw [draw, γ, R, term, cells] at this; exact this.symm
  have σ := en.setting
  rw [γ, R] at σ
  refine ⟨r, hr, Can.of_net (Net.seq ((message_ends (round ▸ ready 0 own) draw rfl rfl (σ ▸ t)).mono fun m _ _ ⟨a, b⟩ =>
    Net.pure ⟨b, x'.release, by rw [a], ?_⟩))⟩
  simp only [a, γ, σ]
  exact (congrArg (· True) valid).trans (PMF.pure_apply_self _)
end NunatakCores.Witness
