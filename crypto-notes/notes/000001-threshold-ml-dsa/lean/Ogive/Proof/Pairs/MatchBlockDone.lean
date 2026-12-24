import Ogive.Proof.Pairs.MatchBlockLow
/-! # The completion of a block -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit.Block
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Front (Inner)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α β : Type} {A : Mat} {s : Pair} {c : Cells slots Γ}
  {t t' : Shade slots Γ} {ℓ ℓ' : Trace slots Γ} {T : Written slots Γ} {κ : Named.Deep slots Γ}
theorem firm_toss (x) : Firm (Named.toss (slots := slots) (Γ := Γ) x) :=
  (Firm.low _).bind fun _ => .ite ((Firm.modify _).bind fun _ => .pure _) (.pure _)
theorem eval_nonceOf {pid} {S : Seats slots Γ} {j} (f : c (.fail pid S j) = false) : eval c (nonceOf pid S j) = some (c (.nonce pid S j)) := by
  rw [nonceOf, eval_bind]
  show eval c (if c (.fail pid S j) = true then _ else _) = _
  rw [f, if_neg Bool.false_ne_true, eval_map]; rfl
/-- One attempt of the block. -/
theorem attempt (h : Low s c t ℓ T t' κ) {pid S} (seat : .mark (.seat pid S) ∈ ℓ) (key : κ.1.key.isSome) (cap : t.tosses < Γ.Qa) (toss j off) :
    Le A s c ((do
        Sym.check ((← Sym.op (.look (.fails pid S j))) = false)
        modify fun s => { s with tosses := s.tosses + 1, number := update s.number (pid, j) (some s.tosses) }
        let v ← Sym.op (.look (.value pid S j))
        Sym.mark (.summed pid j ((model slots Γ).sum A () () off (update 0 0 v))) : Code slots Γ Unit) t) (ℓ, T)
      ((do
        let _ ← Named.toss (pid, j)
        let v ← Named.low (.complete pid S j (((← get).number (pid, j)).getD 0) off)
        Common.each (Form.pairs slots).groups fun g => if Hid S g then Pure.pure (v.getD 0 0) else
          (·.getD 0) <$> Named.run (drawn A pid S toss j g).run : Named.Code slots Γ _) t') κ
      fun r l r' κ' => r'.1 (hidden Γ) = Γ.ρ.value (image A (c (.nonce pid S j))) ∧ c (.fail pid S j) = false ∧ l.2 = T ∧ ℓ ⊆ l.1 ∧
        r.2.tosses = t.tosses + 1 ∧ κ'.1.key = κ.1.key ∧ Low s c r.2 l.1 T r'.2 κ' := by
  refine op trivial fun _ => check fun f _ => ?_
  replace f : c (.fail pid S j) = false := f
  refine op (t := { t with tosses := t.tosses + 1, number := update t.number (pid, j) (some t.tosses) }) trivial fun _ => ?_
  have v : said A s c T (.look (.value pid S j)) = Γ.ρ.value (image A (c (.nonce pid S j))) := by
    simp only [said, viewOf, eval_map, eval_nonceOf f, Option.getD_some]
  rw [v, ← _root_.bind_pure (Sym.mark _)]
  refine mark fun n => ?_
  have h₁ := Block.toss (((h.cons (x := .look (.fails pid S j))).cons (x := .check (said A s c T (.look (.fails pid S j)) = false))).cons
    (x := .look (.value pid S j))) n (S := S) (by simp [seat]) f
  obtain ⟨t₂, κ₂, e, h₂⟩ := evR_each (A := A) (s := s) (c := c) (j := fun g : Fin (Form.pairs slots).groups =>
      if Hid S g then Pure.pure (Γ.ρ.value (image A (c (.nonce pid S j)))) else (·.getD 0) <$> Named.run (drawn A pid S toss j g).run)
    (fun g => if Hid S g then Γ.ρ.value (image A (c (.nonce pid S j))) else (eval (shown c T) (drawn A pid S toss j g).run).getD 0)
    (fun t₂ κ₂ => Low s c _ _ T t₂ κ₂ ∧ κ₂.1.key = κ.1.key) (fun g t₂ κ₂ h₂ => by
      split_ifs
      · exact ⟨t₂, κ₂, rfl, h₂⟩
      · obtain ⟨t₃, u, e, h₃⟩ := h₂.1.right A (wide_noCommit.drawn (pid := pid) (S := S) (c := g) trivial A toss j)
        exact ⟨t₃, _, by rw [evR_map, e], h₃, h₂.2⟩) ⟨h₁, rfl⟩
  refine finish ((firm_toss _).bind fun _ => Firm.get.bind fun _ => (Firm.low _).bind fun _ => .each fun _ =>
    .ite (.pure _) (.map _ (.run (noDraw_drawn _ _ _ _ _ _)))) (r := (_, t₂)) (κ₂ := κ₂) (Eq.trans ?_ e) fun _ =>
    ⟨if_pos rfl, f, rfl, fun _ m => by simp [m], rfl, h₂.2, h₂.1⟩
  rcases κ with ⟨σ, u⟩
  have len : σ.attempts.length = t.tosses := h.length
  have tossed : (List.append σ.attempts [((), (), .tossed)])[t.tosses]? = some ((), (), .tossed) := by simp [← len]; rfl
  simp only [Named.toss, evR_codeBind, evR_low, Named.host, if_pos (And.intro key (len ▸ cap)), eval_pure, Option.isSome_some, if_true, evR_modify,
    evR_pure, evR_get, h.tosses, h.number, update_self, Option.getD_some, tossed, eval_map, cell, eval_call]
/-- The value of a commitment of B. -/
theorem late_com {pid} {S : Seats slots Γ} {l : Fin 4} {a K cm} {x : Fin 64 → Γ.ρ.Half} {v : Fin 64 → Fin 2 → Γ.ρ.Value} (g : groupOf l = hidden Γ)
    (e : said A s c T (.look (.sent pid S l a K)) = (cm, some x))
    (f : ∀ j : Fin 64, j.val < K → v j (hidden Γ) = Γ.ρ.value (image A (c (.nonce pid S (a + j)))) ∧ c (.fail pid S (a + j)) = false) :
    late A s c (.com pid S l a K) = (cm, fun j => if j.val < K then some (x j - Γ.ρ.part (.pairs slots) (v j) l) else (c (.rest pid S l a K)).2 j) := by
  have e : ((c (.first pid S l a K)).1, padsOf K (c (.first pid S l a K)).2) = (cm, some x) := e
  rw [late_eq]
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  simp only [mine, Option.map_some, Option.getD_some, comOf, eval_bind, eval_pure, Hop.eval_each, cell, eval_call, e₁]
  refine congrArg (Prod.mk cm) (funext fun j => ?_)
  split_ifs with m
  · rw [pads_some e₂ m, Option.map_some, partFrom, part_congr (v := v j) (l := l) (v' := update 0 (hidden Γ) _), eval_nonceOf (f j m).2]
    rw [g, update_self, (f j m).1]; rfl
  · rfl
theorem wrote_cons (pid) (S : Seats slots Γ) (l a K L) : wrote A s c T (.com pid S l a K :: L) =
    update (wrote A s c T L) (onH (.commit pid a K (S l) (late A s c (.tag pid a K (S l))))) (some (late A s c (.com pid S l a K))) := by
  have : wrote A s c T (.com pid S l a K :: L) = @update _ _ (fun a b => propDecidable (a = b)) (wrote A s c T L)
    (onH (.commit pid a K (S l) (late A s c (.tag pid a K (S l))))) (some (late A s c (.com pid S l a K))) := rfl
  rw [this]; congr; exact Subsingleton.elim _ _
theorem wrote_com (pid) (S : Seats slots Γ) (l a K) : wrote A s c T [.com pid S l a K] =
    update T (onH (.commit pid a K (S l) (late A s c (.tag pid a K (S l))))) (some (late A s c (.com pid S l a K))) := wrote_cons ..
/-- The front writes the commitment of the place l of B. -/
theorem written (h : Low s c t ℓ T t' κ) {pid} {S : Seats slots Γ} {l : Fin 4} {a K} (b : InB (S l)) (n : ∀ L, .unlock L ∈ ℓ → .com pid S l a K ∉ L)
    (y : Hash × Pads Γ → Hash × Pads Γ) (e : late A s c (.com pid S l a K) = y (c (.rest pid S l a K))) : ∃ t₂ u,
    evR A s c ((do
      let rest ← Named.low (.cell (.rest pid S l a K))
      Named.write (.commit pid a K (S l) (← Named.run (sdOf (S l) pid a K))) (y rest) : Named.Code slots Γ Unit) t') κ = (((), t₂), κ.1, u) ∧
    Low s c t (.unlock [.com pid S l a K] :: ℓ) (wrote A s c T [.com pid S l a K]) t₂ (κ.1, u) := by
  have h₁ := read (h.cons (x := .unlock [.com pid S l a K])) (z := .rest pid S l a K) (fun m => let ⟨L, m, k⟩ := h.spent _ m; n L m k)
    ⟨_, List.mem_cons_self, List.mem_singleton_self _⟩
  obtain ⟨t₂, u, e₁, h₂⟩ := h₁.right A (wide_noCommit.sdOf (pid := pid) (i := S l) (fun _ => trivial) a K)
  have := write h₂ (pid := pid) (a := a) (K := K) (sd := eval (shown c T) (sdOf (S l) pid a K)) b (y (c (.rest pid S l a K)))
  refine ⟨_, u, ?_, (?_ : update T _ _ = wrote A s c T [.com pid S l a K]) ▸ this⟩
  · simp only [evR_codeBind, evR_cell, evR_write]
    generalize evR A s c (Named.run (sdOf (S l) pid a K) t') (κ.1, .rest pid S l a K :: κ.2) = r at e₁ ⊢
    subst e₁; rfl
  · rw [← e, ← (h.tabs.keeps A s c).tag, ← late_held A s c rfl, wrote_com]
theorem firm_complete (pid) (P : Pool slots Γ) (a K cm sum) : Firm (Named.complete A pid P a K cm sum) :=
  Firm.get.bind fun _ => (Firm.each fun _ => .ite ((firm_toss _).discard.bind fun _ => Firm.get.bind fun _ => (Firm.low _).bind fun _ => .each fun _ =>
    .ite (.pure _) (.map _ (.run (noDraw_drawn _ _ _ _ _ _)))) (.pure _)).bind fun _ =>
    (Firm.each fun _ => .ite ((Firm.low _).bind fun _ => (Firm.run (noDraw_sdOf _ _ _ _)).bind fun _ => .write _ _) (.pure _)).discard.bind fun _ =>
    .ite (.modify _) (.pure _)
theorem complete_le (h : Low s c t ℓ T t' κ) (n : Sound ℓ) {pid} {P : Pool slots Γ} (seat : .mark (.seat pid P.S) ∈ ℓ) (key : κ.1.key.isSome) (a K cm sum) :
    Le A s c (complete A pid P.S a K cm sum t) (ℓ, T) (Named.complete A pid P a K cm sum t') κ
      fun r l r' κ' => κ'.1.key = κ.1.key ∧ Low s c r.2 l.1 l.2 r'.2 κ' := by
  have seated := n.seated seat
  have found : (∀ l, ¬ groupOf l = hidden Γ → ∃ pad, Found (P.S l) pid t' a K (cm l) pad) ↔
      ∀ l, ¬ groupOf l = hidden Γ → ∃ pad, Found (P.S l) pid t a K (cm l) pad :=
    forall₂_congr fun l m => by rw [found_eq h fun b => m ((seated_inB seated).1 b)]
  refine bind (Le.pure fun _ => ?_)
  dsimp only
  rw [strings_eq h seated]
  simp only [discard_bind, inner_iff]
  simp only [found]
  generalize strings pid P.S t a K cm = x
  refine check fun cap _ => ?_
  have l₁ := eval_each (ans := said A s c T) (f := fun b : Fin 2 => do
      Sym.check ((← Sym.op (.look (.sent pid P.S (inB Γ b) a K))) = (cm (inB Γ b), some (x (inB Γ b))))) (fun _ => ()) Idle
    fun j t => ⟨rfl, by simp [Idle]⟩
  refine left (Hush.each fun _ => (Hush.op _).bind fun _ => .check _) fun n₁ => ?_
  have sent (b : Fin 2) : said A s c T (.look (.sent pid P.S (inB Γ b) a K)) = (cm (inB Γ b), some (x (inB Γ b))) :=
    n₁.check (List.mem_append_left _ (mem_each (fun _ _ => rfl) t b (by simp)))
  rw [(l₁ _).1]
  have h₁ := (h.cons (x := .check (t.tosses + K ≤ Γ.Qa))).trace (l₁ t).2
  replace seat := List.mem_append_right (asked (said A s c T) (Common.each 2 (fun b : Fin 2 => (do
      Sym.check ((← Sym.op (.look (.sent pid P.S (inB Γ b) a K))) = (cm (inB Γ b), some (x (inB Γ b)))) : Code slots Γ Unit)) t))
    (List.mem_cons_of_mem (.check (t.tosses + K ≤ Γ.Qa)) seat)
  generalize asked (said A s c T) _ ++ _ = ℓ₁ at h₁ n₁ seat ⊢
  refine bind ((each (fun m t₁ l t₁' κ₁ => l.2 = T ∧ ℓ₁ ⊆ l.1 ∧ t₁.tosses = t.tosses + min m K ∧ κ₁.1.key = κ.1.key ∧ Low s c t₁ l.1 T t₁' κ₁)
    (fun j v => j.val < K → v (hidden Γ) = Γ.ρ.value (image A (c (.nonce pid P.S (a + j)))) ∧ c (.fail pid P.S (a + j)) = false)
    (fun j t₁ ⟨ℓ₂, T₂⟩ t₁' κ₁ ⟨e₁, e₂, e₃, e₄, h₂⟩ => ?step) ⟨rfl, fun _ => id, by simp, rfl, h₁⟩).mono
    fun ⟨_, t₁⟩ ⟨ℓ₂, T₂⟩ ⟨v, t₁'⟩ κ₁ _ ⟨f, e₁, _, _, e₄, h₂⟩ => ?rest)
  case step =>
    cases e₁
    by_cases m : j.val < K
    · rw [if_pos m, if_pos m]
      exact (attempt h₂ (e₂ seat) (e₄ ▸ key) (by omega) P.toss _ _).mono fun _ _ _ _ _ ⟨a, b, d, e, f, g, k⟩ =>
        ⟨fun _ => ⟨a, b⟩, d, List.Subset.trans e₂ e, by omega, g.trans e₄, k⟩
    · rw [if_neg m, if_neg m]
      exact pure fun _ => ⟨fun y => (m y).elim, rfl, e₂, by dsimp only; omega, e₄, h₂⟩
  obtain rfl : T = T₂ := e₁.symm
  dsimp only at f h₂ ⊢
  refine unlock fun n₂ => ?_
  have ne : inB Γ 0 ≠ inB Γ 1 := seat_ne _
  have shut b : ∀ L, .unlock L ∈ ℓ₂ → .com pid P.S (inB Γ b) a K ∉ L := (n₂.1.2 _ (by fin_cases b <;> simp)).2.2
  obtain ⟨t₂, u₂, e₅, h₃⟩ := written (A := A) h₂ (seated_inB_B seated 0) (shut 0)
    (fun r => (cm (inB Γ 0), fun j => if j.val < K then some (x (inB Γ 0) j - Γ.ρ.part (.pairs slots) (v j) (inB Γ 0)) else r.2 j))
    (late_com (group_inB 0) (sent 0) f)
  obtain ⟨t₃, u₃, e₆, h₄⟩ := written (A := A) h₃ (seated_inB_B seated 1) (fun L m => (List.mem_cons.1 m).elim (fun e => by cases e; simpa using ne.symm) (shut 1 L))
    (fun r => (cm (inB Γ 1), fun j => if j.val < K then some (x (inB Γ 1) j - Γ.ρ.part (.pairs slots) (v j) (inB Γ 1)) else r.2 j))
    (late_com (group_inB 1) (sent 1) f)
  have w : wrote A s c (wrote A s c T [.com pid P.S (inB Γ 0) a K]) [.com pid P.S (inB Γ 1) a K] =
      wrote A s c T [.com pid P.S (inB Γ 0) a K, .com pid P.S (inB Γ 1) a K] := by
    rw [wrote_cons pid P.S (inB Γ 0) a K [_], wrote_com, wrote_com, wrote_com]
    exact update_comm (fun e => ne (seated_injective seated (by injection e with e; injection e with e; injection e))) ..
  rw [w] at h₄
  have h₅ := retrace h₄ (ℓ' := .unlock [.com pid P.S (inB Γ 0) a K, .com pid P.S (inB Γ 1) a K] :: ℓ₂) (by simp) fun z m => by
    rcases z with (_ | z) | (_ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ <;>
      simp only [Spent, List.mem_cons, reduceCtorEq, false_or] at m ⊢ <;> try exact m
    obtain ⟨L, m | m | m, k⟩ := m
    · cases m; exact ⟨_, .inl rfl, List.mem_cons_of_mem _ k⟩
    · cases m; exact ⟨_, .inl rfl, List.mem_cons.2 (.inl (List.mem_singleton.1 k))⟩
    · exact ⟨L, .inr m, k⟩
  have firm (l : Fin 4) (y : Hash × Pads Γ → Hash × Pads Γ) : Firm (do
      let rest ← Named.low (.cell (.rest pid P.S l a K))
      Named.write (.commit pid a K (P.S l) (← Named.run (sdOf (P.S l) pid a K))) (y rest) : Named.Code slots Γ Unit) :=
    (Firm.low _).bind fun _ => (Firm.run (noDraw_sdOf _ _ _ _)).bind fun _ => .write _ _
  refine (each_group (M := Named.Code slots Γ) (hidden Γ) _ _).symm ▸ right (firm _ _) e₅ (right (firm _ _) e₆ ?_)
  generalize wrote A s c T _ = T₂ at h₅ ⊢
  have l₂ := eval_each (ans := said A s c T₂) (f := fun b : Fin 2 => do
      Sym.op (.note (cm (inA Γ b)))
      if ¬ InB (P.S (inA Γ b)) ∧ ∀ sd x, t.table (.inl (.commit pid a K (P.S (inA Γ b)) sd)) ≠ some (cm (inA Γ b), x) then
        Sym.mark (.void pid a K (P.S (inA Γ b)) (cm (inA Γ b)))) (fun _ => ()) Idle
    fun j t => by simp only [eval_codeBind, asked_codeBind, eval_op, asked_op]; split_ifs <;> exact ⟨rfl, by simp [Idle]⟩
  refine left (Hush.each fun _ => (Hush.op _).bind fun _ => .ite (.mark _) (.pure _)) fun _ => ?_
  rw [(l₂ _).1]
  have h₆ := h₅.trace (l₂ t₁).2
  split_ifs
  · refine Le.pure fun _ => ⟨e₄, ?_⟩
    dsimp only; rw [h₆.ready]; exact ready h₆ _
  · exact Le.pure fun _ => ⟨e₄, h₆⟩
end Ogive.Pairs.Sym.Fit.Block
