import Moulin.Proof.Signer.U.EndVia
open Common Common.Hop Shared.Gauss Moulin.Proof.Firm.End
noncomputable section
namespace Moulin.Proof.Firm
namespace End
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
variable {α β : Type}
abbrev D := Prog (Bytes ⊕ Side) fun _ => Out
def left (y : Bytes) : D Out := call (Sum.inl y)
def right (a : Side) : D Out := call (Sum.inr a)
def drop : Bytes ⊕ Side → Common.P Out | .inl y => call y | .inr _ => sample (unif Out)
def Rising : D α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, Φ => Φ a n
  | .draw _ k, n, Φ => ∀ b, Rising (k b) n Φ
  | .ask (.inl _) k, n, Φ => ∀ v, Rising (k v) n Φ
  | .ask (.inr a) k, n, Φ => n ≤ a.1.val ∧ ∀ v, Rising (k v) (a.1.val + 1) Φ
theorem put_off {X Y : Type} {i : DecidableEq X} {T : X → Y} {a b : X} {v : Y} (h : a ≠ b) : @update _ _ i T b v a = T a :=
  update_of_ne h ..
theorem put_at {X Y : Type} {i : DecidableEq X} {T : X → Y} {a : X} {v : Y} : @update _ _ i T a v a = v := update_self ..
theorem lazy_drop {p : D α} {n Φ} (h : Rising p n Φ) (T : Bytes ⊕ Side → Option Out) (hT : ∀ a : Side, n ≤ a.1.val → T (.inr a) = none) :
    lazy (fun _ => unif Out) (p.via drop) (fun y => T (.inl y)) = lazy (fun _ => unif Out) p T := by
  induction p generalizing n T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (h b) T hT)
  | ask z k ih =>
    rcases z with y | a
    · show lazy _ (.ask y fun v => (k v).via drop) _ = _
      cases e : T (.inl y) with
      | some v => exact (lazy_ask_some (T := fun y => T (.inl y)) _ e).trans ((ih v (h v) T hT).trans (lazy_ask_some k e).symm)
      | none =>
        rw [lazy_ask_none (T := T) k e]
        refine (lazy_ask_none (T := fun y => T (.inl y)) _ e).trans (congrArg _ (funext fun v =>
          Eq.trans (congrArg _ (funext fun y' => ?_)) (ih v (h v) _ fun a l => (put_off Sum.inr_ne_inl).trans (hT a l))))
        by_cases u : y' = y
        · subst u; exact put_at.trans put_at.symm
        · exact (put_off u).trans (put_off fun w => u (Sum.inl.inj w)).symm
    · rw [lazy_ask_none (T := T) k (hT a h.1)]
      refine congrArg (unif Out).bind (funext fun v => Eq.trans (congrArg _ (funext fun y => (put_off Sum.inl_ne_inr).symm))
        (ih v (h.2 v) _ fun a' l => (put_off ?_).trans (hT a' (h.1.trans (by omega)))))
      rintro ⟨⟩; omega
theorem Rising.mono {p : D α} {n n' Φ Ψ} (h : Rising p n Φ) (l : n' ≤ n) (i : ∀ a m m', Φ a m → m' ≤ m → Ψ a m') :
    Rising p n' Ψ := by
  induction p generalizing n n' with
  | ret a => exact i a n n' h l
  | draw q k ih => exact fun b => ih b (h b) l
  | ask z k ih =>
    rcases z with y | a
    exacts [fun v => ih v (h v) l, ⟨l.trans h.1, fun v => ih v (h.2 v) le_rfl⟩]
theorem Rising.bind {p : D α} {f : α → D β} {n Φ Ψ} (h : Rising p n Φ) (i : ∀ a m, Φ a m → Rising (f a) m Ψ) :
    Rising (p >>= f) n Ψ := by
  induction p generalizing n with
  | ret a => exact i a n h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih =>
    rcases z with y | a
    exacts [fun v => ih v (h v), ⟨h.1, fun v => ih v (h.2 v)⟩]
def Upto (p : D α) (n : ℕ) (b : α → ℕ) : Prop := Rising p n fun a m => m ≤ b a
theorem Upto.bind {p : D α} {f : α → D β} {n b b'} (h : Upto p n b) (i : ∀ a, Upto (f a) (b a) b') : Upto (p >>= f) n b' :=
  Rising.bind h fun a _ l => (i a).mono l fun _ _ _ u v => v.trans u
abbrev Quiet (p : D α) : Prop := ∀ n, Upto p n fun _ => n
theorem Quiet.bind {p : D α} {f : α → D β} {n b} (h : Quiet p) (i : ∀ a, Upto (f a) n b) : Upto (p >>= f) n b := (h n).bind i
theorem quiet_pure (a : α) : Quiet (pure a : D α) := fun _ => le_rfl
theorem quiet_sample (p : PMF α) : Quiet (sample p : D α) := fun _ _ => le_rfl
theorem quiet_map {p : D α} (f : α → β) (h : Quiet p) : Quiet (f <$> p) := fun n => h.bind fun _ => quiet_pure _ n
theorem quiet_look (set y) : Quiet (look left set y) := by
  unfold look; cases set y; exacts [fun _ _ => le_rfl, quiet_pure _]
theorem upto_each {m : ℕ} {f : Fin m → D α} (c : ℕ → ℕ) (h : ∀ j : Fin m, Upto (f j) (c j) fun _ => c (j + 1)) :
    Upto (each m f) (c 0) fun _ => c m := by
  induction m generalizing c with
  | zero => exact le_rfl
  | succ m ih => exact (h 0).bind fun _ => (ih (fun j => c (j + 1)) fun j => h j.succ).bind fun _ => le_rfl
theorem upto_via {p : Common.P α} {n b} (h : Leaves (n ≤ b ·) p) : Upto (p.via left) n b := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun v => ih v (h v)
  | ask y k ih => exact fun v => ih v (h v)
theorem upto_round {k : ℕ} (hk : 16 * k + 16 ≤ 2 ^ 256) (r A T τ aw sh set acc) :
    Upto (round left right r A T τ aw sh set acc k) (16 * k) fun _ => 16 * (k + 1) := by
  refine (quiet_sample _).bind fun J => (quiet_sample _).bind fun v => (quiet_map _ (quiet_look _ _)).bind fun b =>
    (quiet_sample _).bind fun Z => Quiet.bind (by cases J; exacts [quiet_sample _, quiet_pure _]) fun w =>
    (upto_each (fun j => 16 * k + j) fun j => ?_).bind fun o =>
    Quiet.bind (fun n => upto_each (fun _ => n) fun _ => quiet_map _ (quiet_look _ _) n) fun c => le_rfl
  have e : (16 * k + j) % 2 ^ 256 = 16 * k + j := Nat.mod_eq_of_lt (by omega)
  exact ⟨e.ge, fun _ => Nat.succ_le_succ e.le⟩
theorem upto_again {f : ℕ → D (Option α)} (n k : ℕ) (h : ∀ j < k + n, Upto (f j) (16 * j) fun _ => 16 * (j + 1)) :
    Upto (again f n k) (16 * k) fun _ => 16 * (k + n) := by
  induction n generalizing k with
  | zero => exact le_rfl
  | succ n ih =>
    refine (h k (by omega)).bind fun
      | some _ => (by omega : 16 * (k + 1) ≤ 16 * (k + (n + 1)))
      | none => by rw [show k + (n + 1) = k + 1 + n by omega]; exact ih _ fun j l => h j (by omega)
theorem quiet_digest (set k m) : Quiet (digest (look left set) k m) := fun n =>
  (quiet_look _ _).bind fun _ => (quiet_look _ _).bind fun _ => quiet_pure _ n
theorem upto_looping {C : Caps} (cap : C.opens ≤ 2 ^ 200) (x s) : Upto (looping C left right x s)
    (16384 * s.1.tries.mus.length) fun y => 16384 * y.2.1.tries.mus.length := by
  by_cases h : Other x
  · rw [looping_other _ _ C h]
    exact (upto_via (b := fun y => 16384 * y.2.tries.mus.length)
      (Core.leaves_mono (other_keeps C h s.1) fun y e => by rw [e.2])).bind fun _ => le_rfl
  rcases x with _ | _ | _ | ⟨no, i, m, aw, sh⟩ | _ | _ <;> try exact (h trivial).elim
  obtain ⟨s, marks⟩ := s
  simp only [looping]
  split
  · split_ifs with l
    · refine (quiet_digest _ _ _).bind fun mu => (quiet_sample _).bind fun gv => (quiet_sample _).bind fun acc => ?_
      rw [show 16384 * s.tries.mus.length = 16 * (1024 * s.tries.mus.length) by omega]
      refine Upto.bind (upto_again 1024 (1024 * s.tries.mus.length) fun j lt => ?_) fun z => ?_
      · exact upto_round (by omega) _ _ _ _ _ _ _ _
      cases z <;> exact (by omega : 16 * (1024 * s.tries.mus.length + 1024) ≤ 16384 * (s.tries.mus.length + 1))
    · exact le_rfl
  · exact le_rfl
theorem upto_serve {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → D (R x × σ)} {c : σ → ℕ}
    (u : ∀ x s, Upto (h x s) (c s) fun y => c y.2) (p : Prog Q R α) (s : σ) : Upto (p.serve h s) (c s) fun y => c y.2 := by
  induction p generalizing s with
  | ret a => exact le_rfl
  | draw q k ih => exact fun b => ih b s
  | ask x k ih => exact (u x s).bind fun r => ih r.1 r.2
theorem quiet_via (p : Common.P α) : Quiet (p.via left) := fun _ => upto_via (Core.leaves_mono (leaves_true _) fun _ _ => le_rfl)
theorem quiet_sampled (o s) : Quiet (sampled left o s) := by
  rw [show left = fun y => (call y : Common.P Out).via left from rfl, ← via_sampled]; exact quiet_via _
end End
open Classical Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Firm.End in
theorem fresh : Fresh := fun C B cap => by
  rw [drawn, tabled, rounds, rounds, chance_on, chance_on]
  refine le_of_eq (congrArg (fun p : PMF Bool => (p true).toReal) (Eq.trans (congrArg (lazy _ · _) ?_)
    (lazy_drop (n := 0) (Φ := fun _ _ => True) ?_ (fun _ => none) fun _ _ => rfl)))
  · rw [via_play]
    exact congr (congr (congr (congrArg _ rfl) (funext₂ fun x s => (via_looping drop left Firm.End.right C x s).symm))
      (funext₂ fun o s => (via_sampled drop left o s).symm)) rfl
  · intro A T
    show Rising ((B A).serve (looping C left Firm.End.right) (State.start A T, fun _ => none) >>= fun r => sampled left r.1 r.2) 0 _
    exact Rising.bind (upto_serve (upto_looping cap) (B A) (State.start A T, fun _ => none)) fun r m _ =>
      (quiet_sampled r.1 r.2 m).mono le_rfl fun _ _ _ _ _ => trivial
end Moulin.Proof.Firm
