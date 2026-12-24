import Ogive.Proof.Pairs.MatchBlockBase
/-! # Commit at a party of B -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α β : Type} {A : Mat} {s : Pair} {c : Cells slots Γ}
  {t t' : Shade slots Γ} {ℓ : Trace slots Γ} {T : Written slots Γ} {κ : Named.Deep slots Γ}
namespace Block
theorem finish {l} {a : α} {y : Named.Code slots Γ β} {P} (n : Firm y) {r κ₂} (e : evR A s c (y t') κ = (r, κ₂)) (h : Sound l.1 → P (a, t) l r κ₂) :
    Le A s c ((Pure.pure a : Code slots Γ α) t) l (y t') κ P := by
  rw [← bind_pure (y t')]; exact Le.right (n t') (by rw [e]; exact Le.pure h)
theorem done {i : Γ.Party} {k k₂ : Keeper slots Γ} {key} {a : α} {y : Named.Code slots Γ (α × Named.Keeper slots Γ)} (n : Firm y) {t₂ κ₂}
    (low : Low s c t ℓ T t₂ κ₂) (tidy : Tidy i k₂) (no : (∀ pid, k.pools pid = none) → ∀ pid, k₂.pools pid = none) (ck : κ₂.1.key = key)
    (e : evR A s c (y t') κ = (((a, k₂.map (After.read (held A s c))), t₂), κ₂)) :
    Le A s c ((Pure.pure (a, k₂) : Code slots Γ _) t) (ℓ, T) (y t') κ (Kept A s c i k key) := finish n e fun _ => ⟨rfl, rfl, tidy, no, ck, low⟩
theorem read (h : Low s c t ℓ T t' κ) {z} (n : z ∉ κ.2) (m : Spent ℓ t' z) : Low s c t ℓ T t' (κ.1, z :: κ.2) :=
  { h with nodup := List.nodup_cons.2 ⟨n, h.nodup⟩, spent := fun x a => (List.mem_cons.1 a).elim (· ▸ m) (h.spent x) }
theorem setFails (h : Low s c t ℓ T t' κ) (X) (a : ∀ z, t'.fails z ≠ none → X z ≠ none)
    (b : ∀ pid j g b, X (pid, j, g) = some b → ∃ S, .mark (.seat pid S) ∈ ℓ ∧ b = c (.fail pid S j)) : Low s c t ℓ T { t' with fails := X } κ :=
  { h with fails := b, tabs := ⟨h.tabs.some, h.tabs.none, h.tabs.kind⟩, spent := fun x m => (h.spent x m).mono (fun _ => id) (fun _ => id) a }
theorem fails_one (h : Low s c t ℓ T t' κ) (n : Sound ℓ) {pid S} (seat : .mark (.seat pid S) ∈ ℓ) (j : ℕ) : ∃ t₂ κ₂,
    evR A s c (Named.fails S (pid, j, hidden Γ) t') κ = ((c (.fail pid S j), t₂), κ₂) ∧ Low s c t ℓ T t₂ κ₂ ∧ κ₂.1 = κ.1 := by
  rcases e : t'.fails (pid, j, hidden Γ) with _ | b
  · refine ⟨{ t' with fails := update t'.fails (pid, j, hidden Γ) (some (c (.fail pid S j))) }, (κ.1, .fail pid S j :: κ.2), ?_, ?_, rfl⟩
    · simp only [Named.fails, evR_codeBind, evR_get, e, Option.elim_none, evR_cell, evR_modify, evR_pure]
    · have k z (m : t'.fails z ≠ none) : update t'.fails (pid, j, hidden Γ) (some (c (.fail pid S j))) z ≠ none := by
        simp only [update_apply]; split_ifs; exacts [nofun, m]
      refine read (setFails h _ k fun pid' j' g b m => ?_) (fun m => h.spent _ m e) (by simp only [Spent, update_self]; nofun)
      simp only [update_apply] at m; split_ifs at m with y
      · cases y; cases m; exact ⟨S, seat, rfl⟩
      · exact h.fails _ _ _ _ m
  · obtain ⟨S', m, rfl⟩ := h.fails _ _ _ _ e
    cases n.seat_unique seat m
    exact ⟨t', κ, by simp only [Named.fails, evR_codeBind, evR_get, e, Option.elim_some, evR_pure], h, rfl⟩
theorem fails_loop (h : Low s c t ℓ T t' κ) (n : Sound ℓ) {pid S p} (seat : .mark (.seat pid S) ∈ ℓ) (g : groupOf p = hidden Γ) (toss a K) : ∃ t₂ κ₂,
    evR A s c (Common.each 64 (fun t => Common.each (Form.pairs slots).groups fun g => if t.val < K ∧ (Form.pairs slots).Holds p g then
        (if Hid S g then Named.fails S (pid, a + t, g) else Option.isNone <$> Named.run (drawn A pid S toss (a + t) g).run) else Pure.pure false) t') κ =
      ((fun (t : Fin 64) g => if t.val < K ∧ g = hidden Γ then c (.fail pid S (a + t)) else false, t₂), κ₂) ∧ Low s c t ℓ T t₂ κ₂ ∧ κ₂.1 = κ.1 := by
  refine evR_each _ (fun t₂ κ₂ => Low s c t ℓ T t₂ κ₂ ∧ κ₂.1 = κ.1) (fun j t₁ κ₁ h₁ => ?_) ⟨h, rfl⟩
  refine evR_each _ (fun t₂ κ₂ => Low s c t ℓ T t₂ κ₂ ∧ κ₂.1 = κ.1) (fun e t₂ κ₂ h₂ => ?_) h₁
  have i : (Form.pairs slots).Holds p e ↔ e = hidden Γ := holds_iff.trans (by rw [g]; exact eq_comm)
  by_cases m : j.val < K ∧ e = hidden Γ
  · rw [if_pos ⟨m.1, i.2 m.2⟩, if_pos (show Hid S e from m.2), if_pos m, m.2]
    obtain ⟨t₃, κ₃, a, b, d⟩ := fails_one (A := A) h₂.1 n seat (a + j)
    exact ⟨t₃, κ₃, a, b, d.trans h₂.2⟩
  · rw [if_neg fun y => m ⟨y.1, i.1 y.2⟩, if_neg m]; exact ⟨t₂, κ₂, rfl, h₂⟩
theorem firm_commit₀ (i : Γ.Party) (pid k a K) : Firm (Named.commit₀ (slots := slots) A i pid k a K) :=
  .elim (.pure _) fun _ => (Firm.low _).bind fun _ => .elim (.pure _) fun _ =>
    (Firm.each fun _ => .each fun _ => .ite (.ite (Firm.get.bind fun _ => .elim ((Firm.low _).bind fun _ => (Firm.modify _).bind fun _ => .pure _) fun _ => .pure _)
      (.map _ (.run (noDraw_drawn _ _ _ _ _ _)))) (.pure _)).bind fun _ => .ite (.pure _) ((Firm.modify _).bind fun _ => .pure _)
theorem firm_commit (i : Γ.Party) (pid k a K) : Firm (Named.commit (slots := slots) A i pid k a K) := by
  refine (firm_commit₀ i pid k a K).bind fun ⟨r, k'⟩ => ?_
  dsimp only; split
  exacts [.run (noDraw_bind (noDraw_stream _ _ _ _) fun _ => noDraw_bind (noDraw_F _) fun _ => trivial), .pure _]
theorem sent (h : Low s c t ℓ T t' κ) (X) : Low s c { t with sent := X } ℓ T { t' with sent := X } κ :=
  { h with sent := rfl, tabs := ⟨h.tabs.some, h.tabs.none, h.tabs.kind⟩, spent := fun x a => (h.spent x a).mono (fun _ => id) (fun _ => id) fun _ => id }
theorem commit_le {i : Γ.Party} (b : InB i) {k : Keeper slots Γ} (tidy : Tidy i k) (h : Low s c t ℓ T t' κ) (pid a K) :
    Le A s c (commitB i pid k a K t) (ℓ, T) (Named.commit A i pid (k.map (After.read (held A s c))) a K t') κ (Kept A s c i k κ.1.key) := by
  have F₀ := firm_commit (A := A) i pid (k.map (After.read (held A s c))) a K
  unfold commitB
  rcases p : k.pools pid with _ | P
  · refine done F₀ h tidy id rfl ?_
    simp only [Named.commit, Named.commit₀, Keeper.map_pools, p, Option.filter_none, Option.elim_none, evR_codeBind, evR_pure]
  by_cases e : 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ a ∧ a + K ≤ P.J
  swap
  · simp only [Option.filter_some, decide_eq_true_eq, if_neg e]
    refine done F₀ h tidy id rfl ?_
    simp only [Named.commit, Named.commit₀, Keeper.map_pools, p, Option.filter_some, decide_eq_true_eq, if_neg e, Option.elim_none, evR_codeBind, evR_pure]
  have no {Q : Prop} (m : ∀ pid, k.pools pid = none) : Q := by rw [m] at p; cases p
  have tidy₁ := tidy.setPool p (P' := { P with next := a + K }) rfl
  simp only [Option.filter_some, decide_eq_true_eq, if_pos e, Option.elim_some, seated, LawfulMonad.bind_assoc]
  refine check fun ⟨seat, g⟩ _ => mark fun _ => run (noDraw_H _) fun _ => mark fun _ => op trivial fun n₁ => op trivial fun n₂ => ?_
  replace g := g.1 b
  have h₁ := (((((h.cons (x := .check (P.S P.p = i ∧ (InB i ↔ groupOf P.p = hidden Γ)))).cons (x := .mark (.seat pid P.S))).left
    (l := asked (shown c T) (H (.token pid a K i))) fun z m => by cases List.mem_singleton.1 m; trivial).trace
    (new := (asked (shown c T) (H (.token pid a K i))).map .pub) fun x m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; trivial).cons
    (x := .mark (.token i (eval (shown c T) (H (.token pid a K i))) pid a K)))
  have h₂ := read ((h₁.cons (x := .make (.com pid P.S P.p a K))).cons (x := .look (.sent pid P.S P.p a K))) (z := .first pid P.S P.p a K)
    (fun m => n₁.1 trivial (h₁.spent _ m)) (List.mem_cons_of_mem _ List.mem_cons_self)
  have x : said A s c T (.look (.sent pid P.S P.p a K)) = ((c (.first pid P.S P.p a K)).1, padsOf K (c (.first pid P.S P.p a K)).2) := rfl
  rw [x]
  rcases e₁ : padsOf K (c (.first pid P.S P.p a K)).2 with _ | parts
  · refine done F₀ h₂ tidy₁ no rfl ?_
    simp only [Named.commit, Named.commit₀, Keeper.map_pools, p, Option.filter_some, decide_eq_true_eq, if_pos e, Option.elim_some, evR_codeBind, evR_cell, e₁, Option.elim_none, evR_pure,
      Keeper.map_setPool]
  simp only [Option.elim_some]
  have l := eval_each (ans := said A s c T) (f := fun j : Fin 64 => if j.val < K then Sym.op (.look (.fails pid P.S (a + j))) else Pure.pure false)
    (fun j => if j.val < K then c (.fail pid P.S (a + j)) else false) Idle fun j t => by split_ifs; exacts [⟨rfl, by simp [Idle]⟩, ⟨rfl, nofun⟩]
  refine left (Hush.each fun _ => .ite (.op _) (.pure _)) fun n₃ => ?_
  rw [(l _).1]
  have h₃ := h₂.trace (l (grown (shown c T) t (asked (shown c T) (H (.token pid a K i))))).2
  obtain ⟨t₂, κ₂, e₂, h₄, e₃⟩ := fails_loop (A := A) h₃ n₃ (pid := pid) (S := P.S) (p := P.p) (by simp) g P.toss a K
  have key : κ₂.1.key = κ.1.key := by rw [e₃]
  have bad : (∃ j : Fin 64, (if j.val < K then c (.fail pid P.S (a + j)) else false) = true) ↔
      ∃ (j : Fin 64) (g : Fin 2), (if j.val < K ∧ g = hidden Γ then c (.fail pid P.S (a + j)) else false) = true :=
    exists_congr fun j => ⟨fun m => ⟨hidden Γ, by simpa using m⟩, fun ⟨g, m⟩ => by split_ifs at m ⊢ <;> simp_all⟩
  dsimp only
  by_cases f : ∃ j : Fin 64, (if j.val < K then c (.fail pid P.S (a + j)) else false) = true
  · rw [if_pos f]
    refine done F₀ h₄ (tidy₁.drop pid) no key ?_
    simp only [Named.commit, Named.commit₀, Keeper.map_pools, p, Option.filter_some, decide_eq_true_eq, if_pos e, Option.elim_some, evR_codeBind, evR_cell, e₁, e₂,
      if_pos (bad.1 f), evR_pure, Keeper.map_drop, Keeper.map_setPool]
  rw [if_neg f]
  have h₅ := sent h₄ (update t.sent (i, pid, a) (some ((c (.first pid P.S P.p a K)).1, parts)))
  have pool : (((k.map (After.read (held A s c))).setPool pid { P with next := a + K }).setBlock (pid, a) (some (.committed K))).pools pid =
      some { P with next := a + K } := by simp only [Keeper.setBlock, Keeper.setPool, update_self]
  refine op (t := { grown (shown c T) t (asked (shown c T) (H (.token pid a K i))) with sent := _ }) trivial fun _ => ?_
  obtain ⟨t₃, u, e₄, h₆⟩ := (h₅.cons (x := .look (.string pid P.S P.p))).right A (p := do
      Pure.pure (some ((c (.first pid P.S P.p a K)).1, parts, (← link pid P.S (mateOf P.p)) + (← F (.link i (P.S (mateOf P.p)) pid))),
        ((k.map (After.read (held A s c))).setPool pid { P with next := a + K }).setBlock (pid, a) (some (.committed K))))
    (.bind (wide_noCommit.stream trivial _) fun _ => .bind (.call trivial) fun _ => trivial)
  refine done F₀ h₆ (tidy₁.setBlock _ _) no key ?_
  have ag := h.tabs.agrees A (s := s)
  simp only [Named.commit, Named.commit₀, Keeper.map_pools, p, Option.filter_some, decide_eq_true_eq, if_pos e, Option.elim_some, evR_codeBind, evR_cell, e₁, e₂,
    if_neg (mt bad.2 f), evR_pure, evR_modify, pool, h₄.sent, grown_sent, Keeper.map_setPool, Keeper.map_setBlock, e₄, ag.string, ag.keeps.string pid P.S g,
    eval_bind, eval_pure, eval_F]
  subst seat; rfl
end Block
theorem holdsCommit : HoldsCommit := by
  rintro slots Γ a s c (_ | m) ⟨σ, t⟩ ⟨ℓ, T⟩ ⟨φ, t'⟩ κ b ⟨u, h⟩
  · exact b.elim
  cases m with
  | commit i pid e K =>
    refine Le.map (p := answer true a s (.commit i pid e K) σ t) (q := Named.answer a (.commit i pid e K) φ t') ?_
    simp only [answer, Named.answer, if_pos (show InB i from b)]
    exact (Block.stepAt u i (Block.commit_le b (u.tidy i) h pid e K)).mono fun _ _ _ _ _ r => ⟨r.1, .inr r.2.2.2⟩
  | _ => exact b.elim
end Ogive.Pairs.Sym.Fit
