import Ogive.Proof.Pairs.MatchBlockDone
/-! # Open at a party of B -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Front (Inner)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α β : Type} {A : Mat} {s : Pair} {c : Cells slots Γ}
  {t t' : Shade slots Γ} {ℓ ℓ' : Trace slots Γ} {T : Written slots Γ} {κ : Named.Deep slots Γ}
namespace Block
theorem guard_run {Q σ : Type} {R : Q → Type} (p : σ → Prop) (x : StateT σ (Prog Q R) α) (u : σ) :
    (do let y ← get; test (p y); OptionT.lift x : OptionT (StateT σ (Prog Q R)) α).run u = if p u then (x >>= fun a => Pure.pure (some a)) u else Pure.pure (none, u) := by
  show (test (p u) >>= fun _ => OptionT.lift x : OptionT (StateT σ (Prog Q R)) α).run u = _
  unfold test; split_ifs <;> rfl
/-- The end of an Open, after the completion. -/
theorem open_end (h : Low s c t ℓ T t' κ) {i l : Γ.Party} {k k₀ : Keeper slots Γ} (tidy : Tidy i k) (no : (∀ pid, k₀.pools pid = none) → ∀ pid, k.pools pid = none)
    (pid a K ct) (p : Fin 4) {x : Salt} {y : Fin 4 → Salt} (hx : x = held A s c (.gate l i ct)) (hy : y = fun q => if q = p then held A s c (.gate i l ct) else 0) :
    Le A s c ((do
        Sym.mark (.opens i l pid a K ct)
        let own ← Sym.op (.get (.gate i l ct))
        Pure.pure ((← Sym.op (.look (.salted pid a K i l ct)), fun q => if q = p then own else 0), k) : Code slots Γ ((Salt × (Fin 4 → Salt)) × Keeper slots Γ)) t) (ℓ, T)
      ((do Pure.pure (((← Named.run (sdOf i pid a K)) + x, y), k.map (After.read (held A s c))) : Named.Code slots Γ _) t') κ
      fun r l r' κ' => r.1.2.pools = k.pools ∧ Kept A s c i k₀ κ.1.key r l r' κ' := by
  refine Block.mark fun _ => op trivial fun _ => op trivial fun _ => ?_
  obtain ⟨t₂, u, e, h₁⟩ := (((h.cons (x := .mark (.opens i l pid a K ct))).cons (x := .get (.gate i l ct))).cons (x := .look (.salted pid a K i l ct))).right A
    (wide_noCommit.sdOf (pid := pid) (i := i) (fun _ => trivial) a K)
  refine finish ((Firm.run (noDraw_sdOf _ _ _ _)).bind fun _ => .pure _) (r := ((_, k.map (After.read (held A s c))), t₂)) (κ₂ := (κ.1, u)) ?_
    fun _ => ⟨rfl, rfl, rfl, tidy, no, rfl, h₁⟩
  have ag := h.tabs.agrees A (s := s)
  rw [evR_codeBind, e, ag.salted, ag.keeps.salted, ← ag.keeps.gate, hx, hy]; rfl
theorem open_le {i : Γ.Party} (b : InB i) {k : Keeper slots Γ} (tidy : Tidy i k) (h : Low s c t ℓ T t' κ) {pid} (key : (k.pools pid).isSome → κ.1.key.isSome)
    (a K cm sum) : Le A s c (openB A i pid k a K cm sum t) (ℓ, T) (Named.open₀ A i pid (k.map (After.read (held A s c))) a K cm sum t') κ
      fun r l r' κ' => r.1.2.pools = k.pools ∧ Kept A s c i k κ.1.key r l r' κ' := by
  have pools (x y) : (k.setBlock x y).pools = k.pools := by simp only [Keeper.setBlock]
  have stop : (k.setBlock (pid, a) none).pools = k.pools ∧ Kept A s c i k κ.1.key (((none : Option (Salt × (Fin 4 → Salt))), k.setBlock (pid, a) none), t) (ℓ, T)
      ((none, (k.map (After.read (held A s c))).setBlock (pid, a) none), t') κ :=
    ⟨pools _ _, rfl, (Keeper.map_setBlock ..).symm, tidy.setBlock _ _, fun m => by rwa [pools], rfl, h⟩
  unfold openB Named.open₀ orElse
  refine Block.map ?_
  rw [Keeper.map_pools]
  rcases p : k.pools pid with _ | P
  · exact Le.pure fun _ => stop
  rw [need_some, need_some]
  rw [guard_run (fun y : Shade slots Γ => k.blocks (pid, a) = some (.committed K) ∧ sum = below K sum ∧ some (cm P.p) = (y.sent (i, pid, a)).map (·.1)),
    guard_run (fun y : Shade slots Γ => (k.map (After.read (held A s c))).blocks (pid, a) = some (.committed K) ∧ sum = below K sum ∧
      some (cm P.p) = (y.sent (i, pid, a)).map (·.1)), h.sent, Keeper.map_blocks]
  split_ifs with e
  swap
  · exact Le.pure fun _ => stop
  refine Block.bind (Le.mono (P := fun r l r' κ' => r.1.2.pools = k.pools ∧ Kept A s c i k κ.1.key r l r' κ') ?_ fun r l r' κ' _ m =>
    Le.pure fun _ => ⟨m.1, congrArg some m.2.1, m.2.2⟩)
  simp only [seated, LawfulMonad.bind_assoc]
  refine check fun ⟨seat, g⟩ _ => Block.mark fun _ => run (noDraw_H _) fun n => ?_
  replace g := g.1 b
  have ag := (h.tabs.agrees A (s := s)).keeps
  obtain ⟨t₁, u₁, e₁, h₁⟩ := ((h.cons (x := .check (P.S P.p = i ∧ (InB i ↔ groupOf P.p = hidden Γ)))).cons (x := .mark (.seat pid P.S))).both A
    (p := H (.content pid P.S a K cm sum)) rfl
  refine right (.run (noDraw_H _)) e₁ ?_
  have seat' : Op.mark (.seat pid P.S) ∈ (asked (shown c T) (H (.content pid P.S a K cm sum))).map Op.pub ++
    .mark (.seat pid P.S) :: .check (P.S P.p = i ∧ (InB i ↔ groupOf P.p = hidden Γ)) :: ℓ := by simp
  generalize eval (shown c T) (H (.content pid P.S a K cm sum)) = ct
  generalize grown _ _ _ = t₀, List.map _ _ ++ _ = ℓ₁ at h₁ n seat' ⊢
  obtain ⟨t₂, u₂, e₂, h₂⟩ := h₁.right A (p := Common.each (Form.pairs slots).places fun l => if (Form.pairs slots).Partners P.p l then F (.gate (P.S l) i ct) else Pure.pure 0)
    (.each fun _ => .ite (fun _ => .call trivial) fun _ => trivial)
  obtain ⟨t₃, u₃, e₃, h₃⟩ := h₂.right A (p := Common.each (Form.pairs slots).places fun l => if (Form.pairs slots).Partners P.p l then F (.gate i (P.S l) ct) else Pure.pure 0)
    (.each fun _ => .ite (fun _ => .call trivial) fun _ => trivial)
  refine right (.run (noDraw_each fun _ => noDraw_ite (noDraw_F _) trivial)) e₂ (right (.run (noDraw_each fun _ => noDraw_ite (noDraw_F _) trivial)) e₃ ?_)
  have h₄ := opens h₃ ((i, ct) :: t₀.opens)
  refine Block.bind (Le.pure fun _ => Block.bind (Le.pure fun _ => ?_))
  dsimp only
  rw [h₃.opens]
  have hx : ∑ l, eval (shown c T) (Common.each (Form.pairs slots).places fun l => if (Form.pairs slots).Partners P.p l then F (.gate (P.S l) i ct) else Pure.pure 0) l =
      held A s c (.gate (P.S (partner P.p)) i ct) := by
    simp only [Hop.eval_each, eval_ite, partners_iff, eval_F, eval_pure]
    rw [ag.gate]; exact (Finset.sum_ite_eq' _ _ _).trans (if_pos (Finset.mem_univ _))
  have hy : eval (shown c T) (Common.each (Form.pairs slots).places fun l => if (Form.pairs slots).Partners P.p l then F (.gate i (P.S l) ct) else Pure.pure 0) =
      fun q => if q = partner P.p then held A s c (.gate i (P.S (partner P.p)) ct) else 0 := by
    simp only [Hop.eval_each, eval_ite, partners_iff, eval_F, eval_pure]
    funext q; split_ifs with m
    · rw [ag.gate, m]
    · rfl
  have no : (∀ pid, k.pools pid = none) → ∀ pid', (k.setBlock (pid, a) (some (.opened K cm sum ct))).pools pid' = none := fun m => by rwa [pools]
  rw [← Keeper.map_setBlock]
  split_ifs
  · refine Block.bind ((complete_le h₄ n seat' (key (by rw [p]; rfl)) a K cm sum).mono fun r ⟨_, _⟩ r' κ' _ m => ?_)
    exact (open_end m.2 (tidy.setBlock _ _) no pid a K ct _ hx hy).mono fun _ _ _ _ _ y => ⟨y.1.trans (pools _ _), m.1 ▸ y.2⟩
  · exact (open_end h₄ (tidy.setBlock _ _) no pid a K ct _ hx hy).mono fun _ _ _ _ _ y => ⟨y.1.trans (pools _ _), y.2⟩
theorem linked_le {i : Γ.Party} (b : InB i) {k : Keeper slots Γ} (tidy : Tidy i k) (h : Low s c t ℓ T t' κ) {pid} (key : (k.pools pid).isSome → κ.1.key.isSome)
    (a K cm sum x) : Le A s c (linked pid k a x (openB A i pid k a K cm sum) t) (ℓ, T)
      (Named.open A i pid (k.map (After.read (held A s c))) a K cm sum x t') κ (Kept A s c i k κ.1.key) := by
  have stop : Kept A s c i k κ.1.key (((none : Option (Salt × (Fin 4 → Salt))), k.setBlock (pid, a) none), t) (ℓ, T)
      ((none, (k.map (After.read (held A s c))).setBlock (pid, a) none), t') κ :=
    ⟨rfl, (Keeper.map_setBlock ..).symm, tidy.setBlock _ _, fun m => by simpa only [Keeper.setBlock] using m, rfl, h⟩
  unfold linked Named.open
  rw [Keeper.map_pools]
  rcases p : k.pools pid with _ | P
  · exact Le.pure fun _ => stop
  simp only [Option.filter_some]
  split_ifs
  swap
  · exact Le.pure fun _ => stop
  refine Block.map ((open_le b tidy h key a K cm sum).mono fun r l r' κ' _ ⟨m, e₁, e₂, e₃, e₄, e₅, e₆⟩ => ?_)
  refine ⟨e₁, ?_, ?_, fun y => (by rw [y] at p; cases p), e₅, e₆⟩ <;> dsimp only
  · rw [← e₁, e₂]; split_ifs; exacts [(Keeper.map_setPool ..).symm, rfl]
  · split_ifs; exacts [e₃.setPool (P := P) (m ▸ p) rfl, e₃]
end Block
theorem holdsOpen : HoldsOpen := by
  rintro slots Γ a s c (_ | m) ⟨σ, t⟩ ⟨ℓ, T⟩ ⟨φ, t'⟩ κ b ⟨u, h⟩
  · exact b.elim
  cases m with
  | «open» i pid e K cm sum x =>
    refine Le.map (p := answer true a s (.open i pid e K cm sum x) σ t) (q := Named.answer a (.open i pid e K cm sum x) φ t') ?_
    simp only [answer, Named.answer, if_pos (show InB i from b), show φ.attempts = σ.attempts from u.attempts]
    split_ifs
    swap
    · exact Le.pure fun _ => ⟨rfl, .inr ⟨u, h⟩⟩
    have key (m : ((σ.keepers i).pools pid).isSome) : κ.1.key.isSome := by
      rw [u.core]; by_contra n
      rw [(u.idle (Option.not_isSome_iff_eq_none.1 n)).2.2 i pid] at m; cases m
    refine Block.map ((Block.stepAt u i (Block.linked_le b (u.tidy i) h key e K cm sum x)).mono fun r _ r' _ _ ⟨e₁, _, _, v, w⟩ => ⟨e₁, .inr ⟨?_, w⟩⟩)
    dsimp only; rw [← e₁]; split_ifs
    exacts [{ v with attempts := rfl }, v]
  | _ => exact b.elim
end Ogive.Pairs.Sym.Fit
