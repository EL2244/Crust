import Common.OracleGames.Statement.Relay
import Common.OracleGames.Proof.NestLaw
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The run of a relay as a recursion, and its counts -/
noncomputable section
namespace Common
open Classical Function
variable {Q G Z I α β γ σ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type}

abbrev Side (V : Z → Type) := (z : Z) → Option (V z)
/-- A program with its side oracles answered from the table T. -/
def down (ν : (z : Z) → PMF (V z)) : Prog (G ⊕ Z) (Two RG V) β → Side V → Prog G RG (β × Side V)
  | .ret a, T => .ret (a, T)
  | .draw p k, T => .draw p fun b => down ν (k b) T
  | .ask (.inl g) k, T => .ask g fun r => down ν (k r) T
  | .ask (.inr z) k, T => match T z with
    | some v => down ν (k v) T
    | none => .draw (ν z) fun v => down ν (k v) (update T z (some v))
variable (ν : (z : Z) → PMF (V z))
theorem down_some {z : Z} {v : V z} (k : Two RG V (.inr z) → Prog (G ⊕ Z) (Two RG V) β) {T : Side V} (h : T z = some v) :
    down ν (.ask (.inr z) k) T = down ν (k v) T := by rw [down]; simp only [h]
theorem down_none {z : Z} (k : Two RG V (.inr z) → Prog (G ⊕ Z) (Two RG V) β) {T : Side V} (h : T z = none) :
    down ν (.ask (.inr z) k) T = .draw (ν z) fun v => down ν (k v) (update T z (some v)) := by rw [down]; simp only [h]
theorem serve_keeps (t : Prog (G ⊕ Z) (Two RG V) β) (T : Side V) : t.serve (keeps ν) T = down ν t T := by
  induction t generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b T)
  | ask x k ih =>
    rcases x with g | z
    · exact congrArg _ (funext fun r => ih r T)
    · have e : keeps (V := RG) ν (.inr z) T = match T z with
          | some v => pure (v, T)
          | none => (fun v => (v, update T z (some v))) <$> sample (ν z) := rfl
      rw [Prog.serve, e]
      cases h : T z with
      | some v => rw [down_some ν k h]; exact ih v T
      | none => rw [down_none ν k h]; exact congrArg _ (funext fun v => ih v _)
theorem down_bind (t : Prog (G ⊕ Z) (Two RG V) β) (f : β → Prog (G ⊕ Z) (Two RG V) γ) (T : Side V) :
    down ν (t.bind f) T = (down ν t T).bind fun r => down ν (f r.1) r.2 := by
  simp only [← serve_keeps]; exact Law.serve_bind t f T
/-- The run of the relay from a state and a table. -/
def Relay.go (W : Relay R RG) : Prog Q R α → W.σ → Side W.V → Prog G RG α
  | .ret a, _, _ => .ret a
  | .draw p k, s, T => .draw p fun b => W.go (k b) s T
  | .ask x k, s, T => (down W.ν (W.answer x s) T).bind fun r => W.go (k r.1.1) r.1.2 r.2
theorem Relay.run_eq (W : Relay R RG) (p : Prog Q R α) : W.run p = W.go p W.start fun _ => none := by
  have all : ∀ s T, Prod.fst <$> down W.ν (Prod.fst <$> p.serve W.answer s) T = W.go p s T := by
    induction p with
    | ret a => exact fun _ _ => rfl
    | draw p k ih => exact fun s T => congrArg _ (funext fun b => ih b s T)
    | ask x k ih =>
      intro s T
      rw [Prog.serve, Law.map_eq _ (Prog.bind _ _), Law.bind_assoc, down_bind, Law.map_eq, Law.bind_assoc]
      exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
  rw [Relay.run, aside, serve_keeps, all]
/-- Each call with the bit b. -/
def tag (b : Bool) : Prog G RG β → Prog (G × Bool) (fun g => RG g.1) β
  | .ret a => .ret a
  | .draw p k => .draw p fun c => tag b (k c)
  | .ask g k => .ask (g, b) fun r => tag b (k r)
theorem spends_tag {c : G → Bool} {b : Bool} {t : Prog G RG β} {n : ℕ} {P : β → ℕ → Prop} :
    Law.Spends (fun g : G × Bool => c g.1 && g.2) (tag b t) n P ↔ Law.Spends (fun g => c g && b) t n P := by
  induction t generalizing n with
  | ret a => rfl
  | draw p k ih => exact forall₂_congr fun c _ => ih c
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem down_marked (W : Relay R RG) (o : Q → Bool) (x : Q) (s : W.σ) (T : Side W.V) :
    down W.ν ((W.marked o).answer x s) T = tag (!o x) (down W.ν (W.answer x s) T) := by
  unfold Relay.marked
  dsimp only
  generalize W.answer x s = t
  induction t generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b T)
  | ask y k ih =>
    rcases y with g | z
    · exact congrArg _ (funext fun r => ih r T)
    · cases h : T z with
      | some v => rw [down_some _ k h]; exact (down_some _ _ h).trans (ih v T)
      | none => rw [down_none _ k h]; exact (down_none _ _ h).trans (congrArg _ (funext fun v => ih v _))
/-- The count of the relay's own calls, from a state and a table. -/
def Relay.Mine (W : Relay R RG) (o : Q → Bool) (c : G → Bool) : Prog Q R α → W.σ → Side W.V → ℕ → Prop
  | .ret _, _, _, _ => True
  | .draw p k, s, T, n => ∀ b ∈ p.support, W.Mine o c (k b) s T n
  | .ask x k, s, T, n => Law.Spends (fun g => c g && !o x) (down W.ν (W.answer x s) T) n fun r m =>
      W.Mine o c (k r.1.1) r.1.2 r.2 m
theorem Relay.mine_iff (W : Relay R RG) {o : Q → Bool} {c : G → Bool} {p : Prog Q R α} {n : ℕ} :
    Law.Calls (fun g => c g.1 && g.2) ((W.marked o).run p) n ↔ W.Mine o c p W.start (fun _ => none) n := by
  have all : ∀ (s : W.σ) (T : Side W.V) n, Law.Calls (fun g => c g.1 && g.2) ((W.marked o).go p s T) n ↔ W.Mine o c p s T n := by
    induction p with
    | ret a => exact fun _ _ _ => Iff.rfl
    | draw p k ih => exact fun s T n => forall₂_congr fun b _ => ih b s T n
    | ask x k ih =>
      intro s T n
      refine Law.calls_bind.trans ?_
      refine (Eq.to_iff (congrArg (fun t => Law.Spends _ t n _) (down_marked W o x s T))).trans (spends_tag.trans ?_)
      exact ⟨fun h => h.imp fun r m e => (ih _ _ _ m).1 e, fun h => Law.Spends.imp h fun r m e => (ih _ _ _ m).2 e⟩
  rw [Relay.run_eq]; exact all _ _ n
theorem calls_none (t : Prog G RG β) : Law.Calls (fun _ => false) t 0 := by
  induction t with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
/-- Two counts bound the calls that either one marks. -/
theorem spends_two {f f₂ f' : G → Bool} {t : Prog G RG β} {n k d N : ℕ} {P : β → ℕ → Prop} (h : Law.Spends f t n P)
    (h₂ : Law.Calls f₂ t k) (sub : ∀ g, f' g → f g ∨ f₂ g) (l : n + k + d ≤ N) :
    Law.Spends f' t N fun a m => ∃ j, P a j ∧ j + d ≤ m := by
  induction t generalizing n k N with
  | ret a => exact ⟨n, h, by omega⟩
  | draw p c ih => exact fun b hb => ih b (h b hb) (h₂ b hb) l
  | ask x c ih =>
    have e : (f' x).toNat ≤ (f x).toNat + (f₂ x).toNat := by
      have := sub x; revert this; cases f' x <;> cases f x <;> cases f₂ x <;> simp
    have a := h.1; have b := h₂.1
    exact ⟨by omega, fun r => ih r (h.2 r) (h₂.2 r) (by omega)⟩
theorem spends_down {c : G → Bool} {t : Prog (G ⊕ Z) (Two RG V) β} {n : ℕ} {P : β → ℕ → Prop}
    (h : Law.Spends (Sum.elim c fun _ => false) t n P) (T : Side V) : Law.Spends c (down ν t T) n fun r m => P r.1 m := by
  induction t generalizing n T with
  | ret _ => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb) T
  | ask x k ih =>
    rcases x with g | z
    · exact ⟨h.1, fun r => ih r (h.2 r) T⟩
    · cases e : T z with
      | some v => rw [down_some _ k e]; exact ih v (h.2 v) T
      | none => rw [down_none _ k e]; exact fun v _ => ih v (h.2 v) _
theorem Law.Plain.calls_any {a : G → Bool} (c : G → Bool) {p : Prog G RG α} {k : ℕ} (h : Law.Plain a p k) :
    Law.Calls c p k := by
  induction p generalizing k with
  | ret _ => trivial
  | draw p f ih => exact h.elim
  | ask x f ih =>
    obtain ⟨-, b, d⟩ := h
    have := Bool.toNat_le (c x)
    exact ⟨by omega, fun r => Law.calls_mono (ih r (d r)) (by omega)⟩
/-- The answer to a call of an oracle makes at most k calls of the game. -/
theorem Relay.calls_answer (W : Relay R RG) {o : Q → Bool} {a : G → Bool} (c : G → Bool) {k : ℕ}
    (h : Law.Pointwise o (Sum.elim a fun _ => true) k W.answer) {x : Q} (hx : o x) (s : W.σ) (T : Side W.V) :
    Law.Calls c (down W.ν (W.answer x s) T) k := by
  obtain ⟨f, pl, e⟩ := h x s hx
  rw [e]
  exact Law.calls_iff.2 (spends_down W.ν (Law.calls_iff.1 (Law.calls_map.2 (pl.calls_any _))) T)
theorem Relay.calls_go (W : Relay R RG) {o : Q → Bool} {a c : G → Bool} {k : ℕ}
    (h : Law.Pointwise o (Sum.elim a fun _ => true) k W.answer) {p : Prog Q R α} {s : W.σ} {T : Side W.V} {n q N : ℕ}
    (m : W.Mine o c p s T n) (d : Law.Calls o p q) (l : k * q + n ≤ N) : Law.Calls c (W.go p s T) N := by
  induction p generalizing s T n q N with
  | ret _ => trivial
  | draw p f ih => exact fun b hb => ih b (m b hb) (d b hb) l
  | ask x f ih =>
    refine Law.calls_bind.2 ?_
    obtain ⟨c1, c2⟩ := d
    cases hx : o x <;> rw [hx] at c1 c2
    · exact (spends_two (d := k * q) m (calls_none _) (fun g hg => .inl (by simp [hg, hx])) (by omega)).imp
        fun r j ⟨i, e, l'⟩ => ih _ e (c2 _) (by simpa [Nat.add_comm] using l')
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' c1
      exact (spends_two (d := k * q) m (W.calls_answer c h hx s T) (fun g hg => .inr hg)
        (by simp [Nat.mul_add] at l; omega)).imp fun r j ⟨i, e, l'⟩ => ih _ e (c2 _) (by simpa [Nat.add_comm] using l')
theorem calls_frame {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) :
    Law.Calls (Frame.mark o) ((p.serve (Q' := Frame Q α) (R' := Frame.Reply R I)
      (fun x _ => .ask (.call x) fun r => .ret (r, ())) ()).bind fun a => .ask (.finish a.1) .ret) n := by
  induction p generalizing n with
  | ret _ => exact ⟨Nat.zero_le _, fun _ => trivial⟩
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem relayed : Relayed :=
  ⟨fun _ _ _ _ _ W _ _ _ _ _ _ _ f h => by rw [W.run_eq]; exact W.calls_go f.1 (W.mine_iff.1 f.2) h le_rfl,
    fun _ _ _ _ _ _ _ h => ⟨Nat.zero_le _, fun i => calls_frame (h i)⟩⟩
/-- A count of own calls on all answers gives the count on the paths of the run. -/
theorem fits_of_own (W : Relay R RG) {o : Q → Bool} {a c : G → Bool} {p : Prog Q R α} {k n : ℕ}
    (h : Law.Pointwise o (Sum.elim a fun _ => true) k W.answer)
    (own : Law.Own o (Sum.elim c fun _ => false) W.answer p W.start n) : W.Fits o a c p k n := by
  have all : ∀ s T n, Law.Own o (Sum.elim c fun _ => false) W.answer p s n → W.Mine o c p s T n := by
    clear own
    induction p with
    | ret _ => exact fun _ _ _ _ => trivial
    | draw p f ih => exact fun s T n u b hb => ih b s T n (u b hb)
    | ask x f ih =>
      intro s T n u
      unfold Law.Own at u; unfold Relay.Mine
      cases hx : o x <;> simp only [hx, Bool.false_eq_true, if_true, if_false] at u
      · simpa using (spends_down W.ν u T).imp fun r m e => ih _ _ r.2 m e
      · obtain ⟨g, -, e⟩ := h x s hx
        have z : Law.Spends (Sum.elim (fun g => c g && !true) fun _ => false) (W.answer x s) n
            fun r m => Law.Own o (Sum.elim c fun _ => false) W.answer (f r.1) r.2 m := by
          rw [e, Law.spends_map]
          exact (spends_two (d := n) (Law.calls_iff.1 (calls_none g)) (calls_none g) (by rintro (_ | _) <;> simp)
            (by simp)).imp fun y m ⟨_, _, l⟩ => (u y).mono (by omega)
        exact (spends_down W.ν z T).imp fun r m e => ih _ _ r.2 m e
  exact ⟨h, W.mine_iff.2 (all _ _ n own)⟩
end Common
