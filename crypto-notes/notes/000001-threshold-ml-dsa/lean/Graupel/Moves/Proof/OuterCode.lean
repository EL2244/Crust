import Graupel.Moves.Proof.OuterFlat
import Graupel.Moves.Proof.OuterShape
/-! # Across resharing under adaptive corruption: one step over the stores -/
noncomputable section
namespace Graupel.Reshare.Moves.Outside
open Classical Finset Function Common Common.Threshold Common.Hop
open Common (avg avg_pure)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Q Z α β σ τ : Type} {R : Q → Type} {V : Z → Type} (F : Prims E L kem.CT)

/-! ## Simulations with lost and won states -/
/-- Each bound along Rel holds for the means. -/
def Below (p : PMF α) (p' : PMF β) (Rel : α → β → Prop) : Prop :=
  ∀ Φ Φ', (∀ a b, Rel a b → Φ a ≤ Φ' b) → avg p Φ ≤ avg p' Φ'
theorem below_eval (g : (z : Z) → V z) {p : Prog Z V α} {p' : Prog Z V β} {Rel} (n : NoDraw p) (n' : NoDraw p')
    (h : Rel (Hop.eval g p) (Hop.eval g p')) : Below (fixed g p) (fixed g p') Rel := fun Φ Φ' le => by
  rw [fixed_eval g n, fixed_eval g n', avg_pure, avg_pure]; exact le _ _ h
theorem below_bind {γ : Type} (q : PMF γ) {f : γ → PMF α} {f' : γ → PMF β} {Rel} (h : ∀ c, Below (f c) (f' c) Rel) :
    Below (q.bind f) (q.bind f') Rel := fun Φ Φ' le => by
  rw [avg_bind, avg_bind]; exact avg_le_avg (p := q) fun c _ => h c Φ Φ' le
theorem below_same {γ : Type} {p : PMF α} {p' : PMF β} (f : α → γ) (f' : β → γ) (e : p.map f = p'.map f') :
    Below p p' fun a b => f a = f' b := fun Φ Φ' le => by
  refine (avg_le_avg (F' := (fun c => ⨅ b, ⨅ _ : c = f' b, Φ' b) ∘ f) fun a _ => le_iInf₂ (le a)).trans ?_
  rw [← avg_map, e, avg_map]
  exact avg_le_avg fun b _ => iInf₂_le (f := fun c (_ : f' b = f' c) => Φ' c) b rfl
theorem val_dead {H : (x : Q) → σ → PMF (R x × σ)} {H' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (Rel : σ → τ → Prop) (Lost : σ → Prop) (Won : τ → Prop) (one : ∀ a s, fin a s ≤ 1) (lost : ∀ a s, Lost s → fin a s = 0)
    (won : ∀ a t, Won t → 1 ≤ fin' a t) (stay : ∀ x s, Lost s → ∀ r ∈ (H x s).support, Lost r.2)
    (stay' : ∀ x t, Won t → ∀ r ∈ (H' x t).support, Won r.2) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t, Rel s t → Below (H x s) (H' x t) fun a b => (a.1 = b.1 ∧ Rel a.2 b.2) ∨ Lost a.2 ∨ Won b.2)
    (p : Prog Q R α) : ∀ s t, Rel s t → val H fin p s ≤ val H' fin' p t := by
  have low (p : Prog Q R α) (s) : val H fin p s ≤ if Lost s then 0 else 1 := by
    refine val_le_falls (fun s => if Lost s then 0 else 1) (fun a s => ?_) (fun x s => ?_) p s <;> split_ifs with h
    exacts [(lost a s h).le, one a s, (avg_le_avg fun r m => (if_pos (stay x s h r m)).le).trans (avg_const ..).le,
      (avg_le_avg fun r _ => by split_ifs; exacts [zero_le, le_rfl]).trans (avg_const ..).le]
  have high (p : Prog Q R α) : ∀ t, Won t → 1 ≤ val H' fin' p t := by
    induction p with
    | ret a => exact fun t h => (won a t h).trans_eq (val_ret ..).symm
    | draw q k ih => intro t h; rw [val_draw]; exact (avg_const ..).ge.trans (avg_le_avg fun b _ => ih b t h)
    | ask x k ih => intro t h; rw [val_ask]; exact (avg_const ..).ge.trans (avg_le_avg fun r m => ih r.1 r.2 (stay' x t h r m))
  induction p with
  | ret a => intro s t e; rw [val_ret, val_ret]; exact last a s t e
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
  | ask x k ih =>
    intro s t e; rw [val_ask, val_ask]
    refine step x s t e _ _ ?_
    rintro ⟨r, s'⟩ ⟨r', t'⟩ (⟨rfl, h⟩ | h | h)
    exacts [ih _ _ _ h, (low ..).trans ((if_pos h).trans_le zero_le),
      (low ..).trans (le_trans (by split_ifs; exacts [zero_le, le_rfl]) (high _ _ h))]
theorem leaves_eval (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : P (Hop.eval g p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _)
  | ask z k ih => exact ih _ (h _)

/-! ## The trace -/
/-- Two inputs have one hash, or a string repeats. -/
def Bad (l : Trace E L) : Prop := ¬ ((∀ x ∈ l.hashed, ∀ y ∈ l.hashed, F.hash x = F.hash y → x = y) ∧ l.strings.Nodup)
/-- No new handle is the picked one. -/
def Clean (h : Option Digest) (l : Trace E L) : Prop :=
  ∀ d ∈ h, ∀ view lists, .inr (.handle view lists) ∈ l.hashed → F.hash (.inr (.handle view lists)) ≠ d
variable {F} in
theorem alive_of {h l} (c : Clean F h l) (b : ¬ Bad F l) : l.Alive F h := let b := not_not.1 b; ⟨b.1, b.2, c⟩
variable {F} in
theorem Bad.mono {l l' : Trace E L} (h : Bad F l) (u : l.hashed <:+ l'.hashed ∧ l.strings <:+ l'.strings) : Bad F l' :=
  fun v => h ⟨fun x a y b => v.1 x (u.1.subset a) y (u.1.subset b), v.2.sublist u.2.sublist⟩

/-! ## No draws -/
theorem noDraw_direct (y v) : NoDraw (direct F y v) := by
  have ask (v : Vault L kem) (k x) : NoDraw (v.ask plain k x) := by unfold Vault.ask; cases v.shown k x <;> exact fun _ => trivial
  rcases y with y | z
  swap; · exact fun _ => trivial
  refine noDraw_via (noDraw_via ?_ fun | .inl e => e.elim | .inr _ => noDraw_call _) fun _ => noDraw_call _
  cases y
  case key =>
    refine noDraw_map _ (noDraw_serve (noDraw_store ..) (fun x v => ?_) _)
    cases x
    case prf =>
      simp only [supply, Vault.read]
      split
      · split_ifs; exacts [fun _ => trivial, fun _ => trivial, noDraw_map _ (ask ..)]
      · exact noDraw_map _ (ask ..)
    all_goals trivial
  case ask => exact ask ..
  all_goals trivial
variable (h : Option Digest) (s : Seat L) (ek : Seat L → kem.EK) (mark : Bool)
theorem noDraw_serving (x l) : NoDraw (serving F h s ek mark x l) := by
  cases x
  case key =>
    refine noDraw_map _ ?_
    split_ifs; exacts [noDraw_bind (by split; exacts [noDraw_call _, trivial]) fun _ => noDraw_call _, trivial]
  exacts [fun _ => trivial, trivial]

/-! ## The code of a step -/
variable (G : (z : Query kem.CT) → z.Ans)
/-- The code gives the same result over the stores as in the game, unless the trace goes bad. -/
theorem eval_code (p : Reshare.Steps E L kem.CT α) : Law.Calls (picks F h) p 0 → ∀ l (v : Vault L kem), Clean F h l →
    (∀ d ∉ v.fallen, ek d = v.keys d) → let a := Hop.eval G (p.serve (answers F ek s.2) (v.ring s))
    let b := Hop.eval G ((p.serve (serving F h s ek mark) l).serve (direct F) v)
    Bad F b.1.2 ∨ (a.1 = b.1.1 ∧ Clean F h b.1.2 ∧ Kept v b.2 ∧ b.2.ring = update v.ring s a.2) := by
  induction p with
  | ret a => exact fun _ l v c _ => .inr ⟨rfl, c, ⟨rfl, rfl, rfl⟩, (update_eq_self ..).symm⟩
  | draw q k ih => exact fun u => ih _ (u _ q.support_nonempty.some_mem)
  | ask x k ih =>
    intro u l v c keys
    have next (y) := ih y ((Nat.zero_sub _) ▸ u.2 y)
    have left := eval_bind G (answers F ek s.2 x (v.ring s)) fun r => (k r.1).serve (answers F ek s.2) r.2
    have right := (congrArg (Hop.eval G) (Law.serve_bind (h := direct F) (serving F h s ek mark x l)
      (fun r => (k r.1).serve (serving F h s ek mark) r.2) v)).trans (eval_bind ..)
    refine left.symm ▸ right.symm ▸ ?_
    suffices let a := Hop.eval G (answers F ek s.2 x (v.ring s)); let b := Hop.eval G ((serving F h s ek mark x l).serve (direct F) v)
        Bad F b.1.2 ∨ (a.1 = b.1.1 ∧ Clean F h b.1.2 ∧ Kept v b.2 ∧ b.2.ring = update v.ring s a.2) by
      rcases this with bad | ⟨e, c', kept, ring⟩
      · exact .inl (bad.mono (leaves_eval G (Proof.Text.leaves_serve (serving_grows ..) _ _)))
      · have := next (Hop.eval G ((serving F h s ek mark x l).serve (direct F) v)).1.1 _ _ c' (by rw [kept.fallen, kept.keys]; exact keys)
        rw [ring, update_self] at this
        rw [e]
        exact this.imp_right fun ⟨a, b, d, f⟩ => ⟨a, b, kept.trans d, f.trans (update_idem ..)⟩
    rcases x with z | y | y
    · exact .inr ⟨rfl, c, ⟨rfl, rfl, rfl⟩, (update_eq_self ..).symm⟩
    · have c' : Clean F h { l with hashed := y :: l.hashed } := fun d m view lists n => by
        rcases List.mem_cons.1 n with rfl | n
        · rintro rfl; have := u.1; simp [picks, show h = _ from m] at this
        · exact c d m view lists n
      exact .inr ⟨rfl, c', ⟨rfl, rfl, rfl⟩, (update_eq_self ..).symm⟩
    · obtain ⟨l', p, same, named, e⟩ : ∃ (l' : Trace E L) (p : Over L kem Unit), l'.hashed = l.hashed ∧
          (∃ v', p.serve (direct F) v = pure ((), v') ∧ Kept v v' ∧ v'.ring = v.ring) ∧ serving F h s ek mark (.key y) l =
          (·, l') <$> if l'.Alive F h then p >>= fun _ => door (.key s ek y) else pure (Classical.arbitrary _) :=
        ⟨_, _, by split <;> rfl, by split <;> exact ⟨_, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨v', named, kept, ring⟩ := named
      have c' : Clean F h l' := fun d m view lists n => c d m view lists (same ▸ n)
      rw [e]
      by_cases bad : Bad F l'
      · exact .inl (by rw [serve_map, eval_map]; exact bad)
      · rw [if_pos (alive_of c' bad), serve_map, eval_map]
        have := eval_key F G (s := s) y v' (by rw [kept.fallen, kept.keys]; exact keys)
        have e : (door (.key s ek y)).serve (direct F) v' = direct F (.inl (.key s ek y)) v' := Proof.Text.bind_done _
        rw [Proof.Text.serve_then, named, pure_bind, e, ← ring]
        exact .inr ⟨this.1.symm, c', kept.trans this.2.1, this.2.2⟩
end Graupel.Reshare.Moves.Outside
