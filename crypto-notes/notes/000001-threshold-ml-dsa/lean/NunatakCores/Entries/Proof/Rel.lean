import NunatakCores.Entries.Proof.Old
/-! # The relation between the functionality with all entries and the reduction -/
noncomputable section
namespace NunatakCores.Entries
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {Q : ℕ} {g : Bytes → Out} {key : Key} {α : Type}

variable (Q g key) in
/-- Code beside the functionality under the rules. -/
def run (c : Adversary p α) (s : Seen p) (V : Vault p) : PMF (α × Seen p × Vault p) :=
  fixed (V := fun _ => Out) g (c.serve (host Q key fun _ => trueEntry key.1.2) (s, V))
section
variable {β : Type} {s : Seen p} {V : Vault p}
theorem run_pure (a : α) : run Q g key (pure a) s V = .pure (a, s, V) := rfl
theorem run_seq (c : Adversary p α) (f : α → Adversary p β) :
    run Q g key (c >>= f) s V = (run Q g key c s V).bind fun r => run Q g key (f r.1) r.2.1 r.2.2 := by
  rw [run, serve_seq, fixed_seq]; rfl
theorem run_map (f : α → β) (c : Adversary p α) : run Q g key (f <$> c) s V = (run Q g key c s V).map fun r => (f r.1, r.2) := by
  rw [run, serve_map, fixed_fmap]; rfl
theorem run_sample (l : PMF α) : run Q g key (sample l) s V = l.map (·, s, V) := rfl
theorem run_vault {y : Ask p} (h : s.Allows Q y) :
    run Q g key (vault y) s V = (truly g key y s V).map fun r => (some r.1, s.note y r.1, r.2) := by
  rw [run, vault, serve_call, host, if_pos h]; exact fixed_fmap g _ _
end
theorem pure_inj {β : Type} {a b : β} (h : PMF.pure a = PMF.pure b) : a = b :=
  (PMF.mem_support_pure_iff _ _).1 (h ▸ (PMF.mem_support_pure_iff a a).2 rfl)

/-- The values that both functionalities read after the entries. -/
structure Agree (X : Full p Γ) (s : Seen p) (V : Vault p) : Prop where
  xi : ∀ m, (X.nonces m).xi = (V.nonces m).xi ∧ (X.nonces m).coins = (V.nonces m).coins
  cores : X.cores = V.cores
  named : X.named = s.named
  grids : ∀ a, (s.tries a).chal ≠ none → X.grids a = (s.tries a).round.J
  plans : ∀ a, (s.tries a).number ≠ none → X.plans a = (s.tries a).plan
/-- What the acts that stay (`Stays`) leave as it is. -/
structure Frame (X X' : Full p Γ) (s : Seen p) (V V' : Vault p) : Prop where
  nonces : X'.nonces = X.nonces
  bits : X'.bits = X.bits
  masks : X'.masks = X.masks
  sums : X'.sums = X.sums
  plans : X'.plans = X.plans
  crews : X'.crews = X.crews
  cores : ∀ b, s.hold (.block b) ≠ .unborn → X'.cores b = X.cores b
  nonces' : V'.nonces = V.nonces
  masks' : V'.masks = V.masks
  dithers' : V'.dithers = V.dithers

variable (Q g key) in
structure Rel (N : Notes p Γ) (X : Full p Γ) (c : Name → PMF High) (B : Book p Γ) (W : Side p Γ) (s : Seen p) (V : Vault p) : Prop where
  inv : Inv Q g key B s V
  agree : Agree X s V
  bits : ∀ m r, .nonce m ∈ B.made → B.At m.1 r → X.bits m = update (W.bits m) (Γ.hidden r.crew) (V.nonces m).u ∧
    (X.nonces m).u = ∑ j ∈ Γ.signers r.crew, X.bits m j
  started : ∀ a, N.seen a ≠ none → ∃ r, B.At a.1 r ∧ a.2 < r.size ∧ B.On a.1 r ∧ X.plans a = r.plan a.1 a.2 ∧ X.crews a = Γ.honest r.crew
  fresh : ∀ a, N.seen a ≠ none → B.entered a = none → a ∉ W.known → c a = unif High
  entered : ∀ a r, B.entered a ≠ none → B.At a.1 r → c a = .pure (V.dithers a) ∧ X.masks a (Γ.hidden r.crew) = V.masks a ∧
    Γ.hidden r.crew ∈ N.ins a ∧ ((∀ l, B.status l a.1 ≠ .passed) → a ∉ W.known → ∀ y, r.Names a.1 a.2 y → y ∉ B.shown)
  known : ∀ a ∈ W.known, c a = .pure (W.dithers a) ∧ a.1 ∈ B.spoiled ∧ N.seen a ≠ none ∧
    ∀ r y, B.entered a ≠ none → B.At a.1 r → r.Names a.1 a.2 y → y ∈ B.shown
  void : ∀ a, B.entered a = some true → a ∈ N.voids
  ins : ∀ a j, j ∈ N.ins a → N.seen a ≠ none ∧ ∀ r, B.At a.1 r → (∀ y, r.Names a.1 a.2 y → y ∈ B.made) ∧
    (j = Γ.hidden r.crew → B.entered a ≠ none ∨ a ∈ W.known)
  masks : ∀ a j, X.masks a j = W.masks a j ∨ ∃ r, B.At a.1 r ∧ j = Γ.hidden r.crew
  before : ∀ a, (∀ r, B.At a.1 r → Γ.hidden r.crew ∉ N.ins a) → W.sums a = X.sums a
  after : ∀ a r u, B.At a.1 r → Γ.hidden r.crew ∈ N.ins a → N.ins a ≠ Γ.honest r.crew → c a = .pure u →
    W.sums a = X.sums a + hiddenSum key.1.2 (X.draw a u)
  nonces : ∀ m, .nonce m ∈ B.shown → W.nonces m = V.nonces m
  cores : ∀ b, .block b ∈ B.shown → W.cores b = V.cores b
  shown : B.shown ⊆ B.made ∧ N.shown ⊆ B.shown ∧ N.bared ⊆ W.known
  cap : ∃ E : Finset Name, #E = B.tries ∧ E ⊆ N.begun ∧ ∀ a ∈ E, B.entered a ≠ none

variable {N : Notes p Γ} {X X' : Full p Γ} {c : Name → PMF High} {B B' : Book p Γ} {W : Side p Γ} {s s' : Seen p} {V V' : Vault p}
theorem Rel.at (h : Rel Q g key N X c B W s V) (w : Grows B B') {a r} (e : N.seen a ≠ none) (x : B'.At a.1 r) : B.At a.1 r := by
  obtain ⟨r', z, -⟩ := h.started a e
  rwa [x.unique (w.requests _ _ z)]
/-- The items of an attempt with an entry stay as they are. -/
theorem Rel.draw (h : Rel Q g key N X c B W s V) (f : Frame X X' s V V') {a j r} (hj : j ∈ N.ins a) (hr : B.At a.1 r) (u) :
    X'.draw a u = X.draw a u := by
  obtain ⟨r', x, z, -, pl, -⟩ := h.started a (h.ins a j hj).1
  cases hr.unique x
  simp only [Full.draw, f.nonces, f.plans]
  congr 2; funext b
  exact f.cores _ ((h.inv.linked.made _).1 (((h.ins a j hj).2 r hr).1 _ ⟨z, pl ▸ .inr ⟨b, rfl⟩⟩))
theorem Rel.old (h : Rel Q g key N X c B W s V) (w : Grows B B') (i : Inv Q g key B' s' V') (ag : Agree X' s' V') (f : Frame X X' s V V') :
    Rel Q g key N X' c B' W s' V' := by
  have ent {a r} (e : B.entered a ≠ none) (x : B'.At a.1 r) : B.At a.1 r := by
    obtain ⟨r', z, -⟩ := h.inv.sound.entered a e
    rwa [x.unique (w.requests _ _ z)]
  refine ⟨i, ag, fun m r e x => ?_, fun a e => ?_, w.entered ▸ h.fresh, fun a r e x => ?_, fun a e => ?_, w.entered ▸ h.void,
    fun a j e => ⟨(h.ins a j e).1, fun r x => ?_⟩, fun a j => ?_, fun a e => ?_, fun a r u x e e' z => ?_, fun m => ?_, fun b e => ?_,
    w.shown ▸ ⟨h.shown.1.trans w.made, h.shown.2⟩, w.entered ▸ w.tries ▸ h.cap⟩
  · obtain ⟨r', z, -⟩ := h.inv.sound.made _ (w.nonce m e)
    cases x.unique (w.requests _ _ z)
    rw [f.bits, f.nonces, f.nonces']; exact h.bits m r (w.nonce m e) z
  · obtain ⟨r, a1, a2, a3, a4⟩ := h.started a e
    exact ⟨r, w.requests _ _ a1, a2, fun l hl => w.status _ _ (a3 l hl), f.plans ▸ f.crews ▸ a4⟩
  · rw [w.entered] at e
    rw [f.masks, f.masks', f.dithers', w.shown]
    obtain ⟨a1, a2, a3, a4⟩ := h.entered a r e (ent e x)
    exact ⟨a1, a2, a3, fun z => a4 fun l y => z l (w.passed _ _ y)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.known a e
    exact ⟨a1, w.spoiled a2, a3, fun r y e x => w.shown ▸ a4 r y (w.entered ▸ e) (h.at w a3 x)⟩
  · obtain ⟨a1, a2⟩ := (h.ins a j e).2 r (h.at w (h.ins a j e).1 x)
    exact ⟨fun y hy => w.made (a1 y hy), w.entered ▸ a2⟩
  · rw [f.masks]; exact (h.masks a j).imp_right fun ⟨r, x, z⟩ => ⟨r, w.requests _ _ x, z⟩
  · rw [f.sums]; exact h.before a fun r x => e r (w.requests _ _ x)
  · have x := h.at w (h.ins a _ e).1 x
    rw [f.sums, h.draw f e x]; exact h.after a r u x e e' z
  · rw [w.shown, f.nonces']; exact h.nonces m
  · rw [w.shown] at e
    rw [h.cores b e, ← ag.cores, f.cores b ((h.inv.linked.made _).1 (h.shown.1 e)), h.agree.cores]

theorem Frame.refl (X : Full p Γ) (s : Seen p) (V : Vault p) : Frame X X s V V := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
/-- Code that makes the calls of the acts that stay (`Stays`) sees the same replies from both functionalities. -/
theorem agree_run {a₀ : Option Name} {u : High} {Φ : α → Seen p → Vault p → Prop} {P : α → Prop} {c : Adversary p α}
    (only : Only (Fit a₀) c) (lv : Leaves P c) (runs : Runs Q g key Φ c s V) (wf : s.Wf Q) (cp : ∀ a, V.copies a = none)
    (ag : Agree X s V) (du : ∀ a, some a = a₀ → V.dithers a = u) :
    Coupled (fun r r' => r.1 = r'.1 ∧ P r'.1 ∧ Φ r'.1 r'.2.1 r'.2.2 ∧ Agree r.2.1 r'.2.1 r'.2.2 ∧ Frame X r.2.1 s V r'.2.2) 1 0
      (fixed (V := fun _ => Out) g (c.serve (deep key) (X, fun _ => u))) (run Q g key c s V) := by
  induction c generalizing X s V with
  | ret a => exact .pure ⟨rfl, lv, runs, ag, .refl ..⟩
  | draw l k ih =>
    intro F F' h1 h
    show mean (l.bind _) F ≤ 1 * mean (l.bind _) F' + 0
    rw [mean_bind, mean_bind, one_mul, add_zero]
    exact mean_mono _ fun b hb => by simpa only [one_mul, add_zero, run] using ih b (only b hb) (lv b) (runs b) wf cp ag du F F' h1 h
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ (only.2 _) (lv _) runs wf cp ag du
    have al := runs.1.1
    have step (l : PMF (x.Shows × Full p Γ × Vault p))
        (e1 : fixed (V := fun _ => Out) g (deep key (.inr x) (X, fun _ => u)) = l.map fun r => (some r.1, r.2.1, fun _ => u))
        (e2 : truly g key x s V = l.map fun r => (r.1, r.2.2))
        (e3 : ∀ r ∈ l.support, Agree r.2.1 (s.note x r.1) r.2.2 ∧ Frame X r.2.1 s V r.2.2)
        (e4 : ∀ r b, s.hold (.block b) ≠ .unborn → (s.note x r).hold (.block b) ≠ .unborn) :
        Coupled (fun r r' => r.1 = r'.1 ∧ P r'.1 ∧ Φ r'.1 r'.2.1 r'.2.2 ∧ Agree r.2.1 r'.2.1 r'.2.2 ∧ Frame X r.2.1 s V r'.2.2) 1 0
          (fixed (V := fun _ => Out) g ((Prog.ask (.inr x) k).serve (deep key) (X, fun _ => u))) (run Q g key (.ask (.inr x) k) s V) := by
      intro F F' h1 h
      have r1 := (fixed_seq g (deep key (.inr x) (X, fun _ => u)) fun r => (k r.1).serve (deep key) r.2)
      have r2 := run_seq (Q := Q) (g := g) (key := key) (s := s) (V := V) (vault x) k
      rw [run_vault al, e2] at r2
      rw [e1] at r1
      erw [r1, r2]
      simp only [mean_bind, mean_map, one_mul, add_zero]
      refine mean_mono _ fun r hr => ?_
      have m : (r.1, r.2.2) ∈ (truly g key x s V).support := e2 ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩
      obtain ⟨a1, a2⟩ := e3 r hr
      have := ih _ (only.2 _) (lv _) (runs.2 _ m) (wf.note al _) (fun a => (draw_stays wf al m).1 ▸ cp a) a1
        (fun a e => a2.dithers' ▸ du a e) F F' h1 fun a b ⟨z1, z2, z3, z4, z5⟩ => h a b ⟨z1, z2, z3, z4,
          z5.nonces.trans a2.nonces, z5.bits.trans a2.bits, z5.masks.trans a2.masks, z5.sums.trans a2.sums, z5.plans.trans a2.plans,
          z5.crews.trans a2.crews, fun b e => (z5.cores b (e4 _ b e)).trans (a2.cores b e), z5.nonces'.trans a2.nonces',
          z5.masks'.trans a2.masks', z5.dithers'.trans a2.dithers'⟩
      simpa only [one_mul, add_zero] using this
    have mark {P : Item p → Prop} {k : Hold} (hk : k ≠ .unborn) (b) (e : s.hold (.block b) ≠ .unborn) :
        (s.mark P k).hold (.block b) ≠ .unborn := by simp only [Seen.mark]; split_ifs <;> assumption
    have items {a} (e : (s.tries a).number ≠ none) : (X.draw a 0).items.1.xi = (V.draw s a).items.1.xi ∧
        (X.draw a 0).items.2 = (V.draw s a).items.2 := by
      simp only [Full.draw, Vault.draw, cp a, Option.getD_none, Vault.items, ag.plans a e, ag.cores, (ag.xi _).1, and_self]
    cases x with
    | nonce | enter | showNonce | showBlock | spoil | release => exact only.1.elim
    | key =>
      exact step (.pure (key.pub, X, V)) (by rw [PMF.pure_map]; rfl) (by rw [PMF.pure_map]; rfl)
        (by intro _ hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨ag, .refl ..⟩) fun _ _ => id
    | block b v =>
      refine step ((newCore v).map fun c => ((), { X with cores := update X.cores b c, named := update X.named b v },
        { V with cores := update V.cores b c })) (by rw [PMF.map_comp]; rfl) (by rw [PMF.map_comp]; rfl) (fun r hr => ?_)
        fun _ => mark (P := (· = .block b)) (k := .free) nofun
      obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨{ ag with cores := congrArg (update · b z) ag.cores, named := congrArg (update · b v) ag.named },
        { Frame.refl X s V with cores := fun b' e => update_of_ne (by rintro rfl; exact e al) .. }⟩
    | low a b c =>
      have it := items (wf.numbered al.1)
      refine step (.pure (onSlot b ((X.draw a 0).low key.2 (X.grids a) c), X, V)) (by rw [PMF.pure_map]; rfl) ?_
        (by intro _ hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨{ ag with }, .refl ..⟩) fun _ => mark nofun
      rw [truly, direct_low, opened_true cp, PMF.pure_map, PMF.pure_map]
      simp only [Draw.low, Draw.point, ag.grids a al.1, show (X.draw a 0).xi' = (V.draw s a).xi' from funext fun i => by
        simp only [Draw.xi', it.2]]
    | resp a c =>
      refine step (.pure ((X.draw a 0).resp key.2 c, X, V)) (by rw [PMF.pure_map]; rfl) ?_
        (by intro _ hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨{ ag with }, .refl ..⟩) fun _ => mark nofun
      rw [truly, direct_resp, opened_true cp, PMF.pure_map, PMF.pure_map]
      simp only [Draw.resp, (items (wf.numbered al.1)).1]
    | settle a msg ρ =>
      have n0 := (wf.held _ _ (al.2.2.1 _ (.inl rfl))).1
      have top : (X.draw a u).top ⟨⟨default, 0, 0⟩, fun b => X.named ((X.plans a).block b), 0⟩ ρ = (V.draw s a).top (s.tries a).setting ρ := by
        funext i
        rw [wf.setting a n0]
        simp only [Draw.top, show (X.draw a u).items.2 = _ from (items n0).2, Seen.setting, ag.named, ag.plans a n0]
        simp only [Full.draw, Vault.draw, du a only.1]
      refine step (.pure (((V.draw s a).top (s.tries a).setting ρ, chalOf g key.pub.pk msg ((V.draw s a).top (s.tries a).setting ρ)),
        { X with grids := update X.grids a ρ.J }, V)) ?_ (by rw [PMF.pure_map, truly, direct_settle]) ?_ fun _ _ => id
      · simp only [deep, digest, challengeOf, fixed_seq, fixed_ask, fixed_ret, PMF.pure_bind, PMF.pure_map, top, chalOf, muOf]
      · intro _ hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
        refine ⟨{ ag with grids := fun a' => ?_, plans := fun a' => ?_ }, { Frame.refl X s V with }⟩ <;> by_cases z : a' = a
        · subst z; simp [Seen.note]
        · simpa [Seen.note, z] using ag.grids a'
        · subst z; simpa [Seen.note] using ag.plans a'
        · simpa [Seen.note, z] using ag.plans a'
end NunatakCores.Entries
