import MoulinMajority.Proof.LinkFindErase
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteBlame.Finding
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.ByteBlame.Road
open Common.Hop (val)
open Common.Hop (val_ret val_draw val_ask avg_le_avg)
open Common.Hop.Key (avg_const avg_mono avg_map)
open scoped ENNReal
variable {G : Setup} {α β Q : Type} {R : Q → Type} {k : Kit G} {g : Fix'} {N : ℕ}

variable (k g N) in
def Al (P : β → Flagged G × Ledger G → Prop) : Marked G β → Flagged G × Ledger G → Prop
  | .ret a, τ => P a τ
  | .draw q f, τ => ∀ b ∈ q.support, Al P (f b) τ
  | .ask x f, τ => ∀ r ∈ (onMach k g N x τ).support, Al P (f r.1) r.2
theorem Al.mono {P P' : β → Flagged G × Ledger G → Prop} {p τ} (h : Al k g N P p τ) (u : ∀ a τ, P a τ → P' a τ) : Al k g N P' p τ := by
  induction p generalizing τ with
  | ret a => exact u _ _ h
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih => exact fun r m => ih _ (h r m)
theorem Al.bind {P : β → Flagged G × Ledger G → Prop} {p : Marked G α} {f : α → Marked G β} {τ}
    (h : Al k g N (fun a τ' => Al k g N P (f a) τ') p τ) : Al k g N P (p >>= f) τ := by
  show Al k g N P (p.bind f) τ
  induction p generalizing τ with
  | ret a => exact h
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih => exact fun r m => ih _ (h r m)
theorem Al.zero {P : β → Flagged G × Ledger G → Prop} {p τ} (h : Al k g N (fun a τ => ¬ P a τ) p τ) :
    Hop.val (onMach k g N) (fun a τ => flag (P a τ)) p τ = 0 := by
  induction p generalizing τ with
  | ret a => rw [val_ret]; exact if_neg h
  | draw q f ih => rw [val_draw]; exact le_antisymm ((avg_le_avg fun b m => (ih b (h b m)).le).trans (Key.avg_const ..).le) zero_le
  | ask x f ih => rw [val_ask]; exact le_antisymm ((avg_le_avg fun r m => (ih _ (h r m)).le).trans (Key.avg_const ..).le) zero_le
theorem al_up {P : β × Flagged G → Prop} {q : Prog (Vault G) Vault.Reply β} {τ ω} (h : At g P (q.serve (hostW k) τ)) :
    Al k g N (fun b τ' => P (b, τ'.1) ∧ τ'.2 = ω) (q.via fun z => .ask (.inl z) .ret) (τ, ω) := by
  induction q generalizing τ with
  | ret a => exact ⟨h _ (by simp [Prog.serve, fixed]), rfl⟩
  | draw p f ih => exact fun b m => ih b fun r u => h r (by rw [Prog.serve, fixed, PMF.mem_support_bind_iff]; exact ⟨b, m, u⟩)
  | ask x f ih =>
    intro r m
    obtain ⟨r, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ih r.1 fun r' u => h r' (by rw [serve_ask, fixed_bind, PMF.mem_support_bind_iff]; exact ⟨r, m', u⟩)
theorem al_lost (ok : k.Ok) (p : Marked G β) : ∀ τ, Lost τ.1 → Al k g N (fun _ τ => Lost τ.1) p τ := by
  induction p with
  | ret a => exact fun _ e => e
  | draw q f ih => exact fun τ e b _ => ih b τ e
  | ask x f ih =>
    intro τ e r m
    rcases x with x | x <;> obtain ⟨r, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exacts [ih _ _ ((at_hostW k g ok x τ.1 r m').1 e), ih _ _ e]

def Left (c : Q → Bool) (P : β → ℕ → Prop) : Prog Q R β → ℕ → Prop
  | .ret a, n => P a n
  | .draw q f, n => ∀ b ∈ q.support, Left c P (f b) n
  | .ask x f, n => (c x).toNat ≤ n ∧ ∀ y, Left c P (f y) (n - (c x).toNat)
theorem Left.mono {c : Q → Bool} {P P' : β → ℕ → Prop} {p : Prog Q R β} {n} (h : Left c P p n) (u : ∀ a n, P a n → P' a n) : Left c P' p n := by
  induction p generalizing n with
  | ret a => exact u _ _ h
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Left.bind {c : Q → Bool} {P : β → ℕ → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {n}
    (h : Left c (fun a m => Left c P (f a) m) p n) : Left c P (p >>= f) n := by
  show Left c P (p.bind f) n
  induction p generalizing n with
  | ret a => exact h
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Left.calls {c : Q → Bool} {P : β → ℕ → Prop} {p : Prog Q R β} {n} (h : Left c P p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
def Any (P : β → Prop) : Prog Q R β → Prop | .ret a => P a | .draw _ f => ∀ b, Any P (f b) | .ask _ f => ∀ y, Any P (f y)
theorem left_up {Q' : Type} {R' : Q' → Type} {c : Q ⊕ Q' → Bool} (hc : ∀ z, c (.inl z) = false) {P : β → Prop} {p : Prog Q R β}
    (h : Any P p) (n) : Left c (fun a m => P a ∧ m = n) (p.via (R' := Two R R') fun z => .ask (.inl z) .ret) n := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q f ih => exact fun b _ => ih b (h b)
  | ask x f ih => exact ⟨by simp [hc], fun y => by rw [hc]; exact ih y (h y)⟩
theorem any_then {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Any P (f a)) : Any P (p >>= f) := by
  show Any P (p.bind f)
  induction p with
  | ret a => exact h a
  | draw q f ih => exact ih
  | ask x f ih => exact ih
theorem any_true (p : Prog Q R β) : Any (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact ih
  | ask x f ih => exact ih
variable {μ : Mark G → Bool}
def Spent (μ : Mark G → Bool) (p : HubM G β) (n : ℕ) (P : β → ℕ → Prop) : Prop :=
  ∀ m, Left (Sum.elim (fun _ => false) μ) (fun a => P a.1) (p m) n
theorem spent_bind {p : HubM G α} {f : α → HubM G β} {n P} (h : Spent μ p n fun a m => Spent μ (f a) m P) : Spent μ (p >>= f) n P :=
  fun m => Left.bind ((h m).mono fun r _ u => u r.2)
theorem spent_up {p : Coordinator G α} {f : α → HubM G β} {n P} {W : α → Prop} (w : ∀ m, Any (fun r => W r.1) (p m)) (h : ∀ a, W a → Spent μ (f a) n P) :
    Spent μ (up p >>= f) n P := spent_bind fun m => (left_up (fun _ => rfl) (w m) n).mono fun r _ u => u.2 ▸ h r.1 u.1
theorem spent_up' {p : Coordinator G α} {f : α → HubM G β} {n P} (h : ∀ a, Spent μ (f a) n P) : Spent μ (up p >>= f) n P :=
  spent_up (W := fun _ => True) (fun _ => any_true _) fun a _ => h a
theorem spent_pure {b : β} {n} {P : β → ℕ → Prop} (h : P b n) : Spent μ (pure b : HubM G β) n P := fun _ => h
theorem spent_last {p : Coordinator G β} {n} {P : β → ℕ → Prop} (h : ∀ a, P a n) : Spent μ (up p) n P :=
  fun m => (left_up (fun _ => rfl) (any_true (p m)) n).mono fun r _ u => u.2 ▸ h r.1
theorem spent_mark {x : Mark G} {f : x.Reply → HubM G β} {n P} (le : (μ x).toNat ≤ n) (h : ∀ y, Spent μ (f y) (n - (μ x).toNat) P) :
    Spent μ (mark x >>= f) n P := fun m => ⟨le, fun y => h y m⟩
theorem taking_n (l : Link G) (v m) : Any (fun r => r.1.1.n = l.n + 1) (taking l v m) := by
  have b {γ δ : Type} {P : δ × CoordRuns G → Prop} (p : Coordinator G γ) {f : γ → Coordinator G δ} (h : ∀ a m, Any P (f a m)) (m) : Any P ((p >>= f) m) :=
    any_then (p m) fun r => h r.1 r.2
  unfold taking; dsimp only
  split_ifs <;> refine b _ (fun _ => b _ fun _ => b _ fun _ _ => ?_) m <;> exact rfl
theorem spent_ite {c : Prop} [Decidable c] {p q : HubM G β} {n P} (a : c → Spent μ p n P) (b : ¬ c → Spent μ q n P) :
    Spent μ (if c then p else q) n P := by split_ifs with e; exacts [a e, b e]
theorem spent_early {e r : ℕ} (dr : μ .dr = false) (nu : ∀ l h, (μ (.nu l h)).toNat ≤ e) (key task) : ∀ (p : PreCommit G (PrepResult G)) l h v x c n,
    r + (if l.n ≤ 1 then e else 0) ≤ n → Spent μ (earlyM key task p l h v x c) n fun _ m => r ≤ m := by
  intro p
  induction p with
  | done κ => intro l h v x c n u; exact spent_pure (by omega)
  | fail => intro l h v x c n u; exact spent_up' fun _ => spent_pure (by omega)
  | ask x => exact x.elim
  | send m f ih =>
    intro l h v x c n u
    simp only [earlyM]
    refine spent_up' fun y => spent_ite (fun _ => spent_pure (by omega)) fun _ => ?_
    have next (n' : ℕ) (w : r + (if l.n + 1 ≤ 1 then e else 0) ≤ n') {y : Link G × Broadcast G × Cut G} (ey : y.1.n = l.n + 1) (h' v' c') :=
      ih y.2.1 y.2.1.list y.1 h' v' y.2.1 c' n' (ey ▸ w)
    refine spent_ite (fun n1 => spent_mark ((nu _ _).trans (by rw [if_pos n1.le] at u; omega)) fun _ => ?_) fun n1 =>
      spent_ite (fun _ => spent_mark (by simp [dr]) fun _ => ?_) fun _ => spent_ite (fun _ => spent_up' fun _ => ?_) fun _ => ?_
    all_goals
      first | refine spent_up (W := fun y => y.1.n = l.n + 1) (taking_n _ _) fun y ey => ?_ | refine spent_bind (spent_pure (spent_up (W := fun y => y.1.n = l.n + 1) (taking_n _ _) fun y ey => ?_))
      have r' : ∀ l' h', r + (if l.n + 1 ≤ 1 then e else 0) ≤ n - (μ (.nu l' h')).toNat ∨ l.n ≠ 1 := fun l' h' => by
        have := nu l' h'; split_ifs at u ⊢ <;> omega
      have r₀ : r + (if l.n + 1 ≤ 1 then e else 0) ≤ n := by split_ifs at u ⊢ <;> omega
      refine spent_ite (fun n2 => spent_up' fun _ => spent_pure (by first | omega | (simp only [dr]; simp; omega))) fun _ => ?_
      refine spent_ite (fun n3 => ?_) fun _ => next _ (by first | exact (r' _ _).resolve_right (not_not.2 n1) | simpa [dr] using r₀) ey _ _ _
      first
      | omega
      | exact spent_up' fun _ => spent_ite (fun _ => spent_pure (by omega)) fun _ => spent_up' fun _ =>
          spent_ite (fun _ => spent_up' fun _ => spent_pure (by omega)) fun _ => next _ r₀ ey _ _ _
theorem spent_batch {r n : ℕ} (dr : μ .dr = false) (one : ∀ l h, (μ .begin).toNat + (μ (.nu l h)).toNat ≤ 1) (a S i K n') (u : r + 1 ≤ n) :
    Spent μ (batchM a S i K n') n fun _ m => r ≤ m := by
  simp only [batchM]
  have b := Bool.toNat_le (μ .begin)
  refine spent_up' fun _ => spent_up' fun _ => spent_mark (by omega) fun _ => spent_bind fun m =>
    (spent_early (e := 1 - (μ .begin).toNat) (r := r) dr (fun l h => by have := one l h; omega) _ _ _ _ _ _ _ _ _ (by split_ifs <;> omega) m).mono ?_
  rintro ⟨e | ⟨κ, l, h, c⟩, _⟩ n w
  · exact spent_pure w
  · exact spent_last fun _ => w
theorem spent_life (dr : μ .dr = false) (one : ∀ l h, (μ .begin).toNat + (μ (.nu l h)).toNat ≤ 1) (a K) : ∀ n p m, n ≤ m →
    Spent μ (lifeM a K n p) m fun _ _ => True := by
  intro n; induction n with
  | zero => exact fun _ _ _ => spent_pure trivial
  | succ n ih =>
    intro p m u; simp only [lifeM]
    refine spent_up' fun x => ?_
    rcases p.pick a.key.committee x.search with ⟨p, _ | _ | ⟨i, S⟩⟩
    exacts [spent_pure trivial, spent_pure trivial, spent_bind fun s => (spent_batch dr one _ _ _ _ _ u s).mono fun _ _ w =>
      spent_bind fun s => (ih _ _ w s).mono fun _ _ _ => spent_pure trivial]
end MoulinMajority.ByteBlame.Finding
