import Sylvanite.Proof.Math.Ind.HolderLaws
import Sylvanite.Proof.Math.Ind.Tie
import Sylvanite.Proof.Math.Tokens.Bis
/-! The holder keeps its limit on failed sessions, and cannot be split further than `classes`. -/
namespace Sylvanite.Ind.Holder
open Final Final.Model Final.Scheme Function Tok
variable {Q : Type} {R : Q → Type} {Leak D α β κ : Type} {M : Model Q R} (lim : ℕ) (shows : Bool)

/-! ### The limit -/

/-- The jobs that count and are not under way, without `c`, and in all. -/
def lostX (s : Held α κ) (c : ℕ) : ℕ := ((s.counted.erase c).filter fun k => !(s.phase k).isSent).card
def lost (s : Held α κ) : ℕ := (s.counted.filter fun k => !(s.phase k).isSent).card

theorem card_erase_ite (t : Finset ℕ) (c) : t.card = (t.erase c).card + if c ∈ t then 1 else 0 := by
  split_ifs with h
  · exact (Finset.card_erase_add_one h).symm
  · rw [Finset.erase_eq_of_notMem h]; rfl

theorem lost_eq (s : Held α κ) (c) :
    lost s = lostX s c + if c ∈ s.counted ∧ (s.phase c).isSent = false then 1 else 0 := by
  rw [lost, card_erase_ite _ c, lostX, Finset.filter_erase]; simp

theorem erase_job (s : Held α κ) (c p b) : (s.job c p b).counted.erase c = s.counted.erase c := by
  ext k; by_cases h : k = c <;> simp [h]

theorem lostX_job (s : Held α κ) (c p b) : lostX (s.job c p b) c = lostX s c := by
  rw [lostX, erase_job]
  exact congrArg _ (Finset.filter_congr fun k hk => by simp [(Finset.mem_erase.1 hk).1])

theorem lostX_le (s : Held α κ) (c) : lostX s c ≤ (s.counted.erase c).card := Finset.card_filter_le ..

structure Inv (s : Held α κ) : Prop where
  sent : ∀ c, (s.phase c).isSent → c ∈ s.counted
  fresh : ∀ c, s.phase c = .fresh → c ∉ s.counted
  card : s.counted.card ≤ lim

variable {lim}

theorem Inv.lost_le {s : Held α κ} (h : Inv lim s) : lost s ≤ lim := (Finset.card_filter_le ..).trans h.card

theorem Inv.job {s : Held α κ} (h : Inv lim s) {c p b} (a : p.isSent → b = true) (f : p ≠ .fresh)
    (r : b = true → (s.counted.erase c).card < lim) : Inv lim (s.job c p b) := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · have := h.sent k; by_cases e : k = c <;> simp_all
  · have := h.fresh k; by_cases e : k = c <;> simp_all
  · have := h.card; have := Finset.card_erase_le (s := s.counted) (a := c)
    rw [card_erase_ite _ c, erase_job]; cases b <;> simp_all <;> omega

theorem Inv.room {s : Held α κ} (h : Inv lim s) {c} (m : c ∈ s.counted) : (s.counted.erase c).card < lim := by
  have := h.card; rw [card_erase_ite _ c, if_pos m] at this; omega

theorem lost_job (s : Held α κ) (c p b) :
    lost (s.job c p b) = lostX s c + if b = true ∧ p.isSent = false then 1 else 0 := by
  rw [lost_eq _ c, lostX_job]; simp

/-- From `r` errors allowed, `c` ends with results and allowances in `Φ`. -/
def Pays (c : Env M Leak α) (r : ℕ) (Φ : α → ℕ → Prop) : Prop :=
  ∀ (β : Type) (f : α → Env M Leak β), (∀ a r', Φ a r' → Stops (f a) r') → Stops (c >>= f) r

theorem Pays.pure {a : α} {r Φ} (h : Φ a r) : Pays (pure a : Env M Leak α) r Φ := fun _ _ k => k a r h
theorem Pays.map {c : Env M Leak α} {g : α → β} {r} {Φ : β → ℕ → Prop} (h : Pays c r fun a => Φ (g a)) :
    Pays (g <$> c) r Φ := fun γ f k => by
  rw [bind_map_left]; exact h γ _ fun a r' p => k _ r' p
theorem Pays.mono {c : Env M Leak α} {r Φ Ψ} (h : Pays c r Φ) (e : ∀ a r', Φ a r' → Ψ a r') : Pays c r Ψ :=
  fun γ f k => h γ f fun a r' p => k a r' (e a r' p)
theorem Pays.load {l r Φ} (h : ∀ a, Φ a r) :
    Pays (call (RG := Cli.Ans Leak) (.load l) : Env M Leak _) r Φ := fun _ _ k a => k a r (h a)
theorem Pays.start {i t x r Φ} (h : ∀ a, Φ a r) :
    Pays (call (RG := Cli.Ans Leak) (.start i t x) : Env M Leak _) r Φ := fun _ _ k a => k a r (h a)
theorem Pays.finish {j x r Φ} (p : 0 < r) (h : ∀ a : List Leak × Option (List Bytes),
    Φ a (if a.1.isEmpty ∨ a.2.isSome then r else r - 1)) :
    Pays (call (RG := Cli.Ans Leak) (.finish j x) : Env M Leak _) r Φ := fun _ _ k => ⟨p, fun a => k a _ (h a)⟩

def In.renews : In → ℕ | .renew => 1 | _ => 0

theorem pays_step (i x) (s : Held (List Bytes) ℕ) (h) {r B} (v : Inv lim s) (b : B ≤ r + lost s) (l : lim ≤ B) :
    Pays (step (M := M) (Leak := Leak) lim shows i (x, s) h) r
      fun o r' => Inv lim o.2.1.2 ∧ B ≤ r' + lost o.2.1.2 + lim * i.renews := by
  have same : Inv lim s ∧ B ≤ r + lost s + lim * i.renews := ⟨v, le_add_right b⟩
  have key : ∀ r' p k, Inv lim (s.key r' p k) ∧ B ≤ r + lost (s.key r' p k) + lim * i.renews :=
    fun _ _ _ => ⟨⟨v.1, v.2, v.3⟩, same.2⟩
  obtain ⟨k, j⟩ := h
  cases i with
  | validate pk ref fault => exact .map (.load fun a => by dsimp only; split_ifs; exacts [key .., same])
  | load sh ref =>
    simp only [step]; split_ifs
    · exact .pure same
    · exact .map (.load fun a => by dsimp only; split_ifs; exacts [key .., same])
  | pin ref => exact .pure (key ..)
  | blind c ref t fault =>
    simp only [step]; split
    · rename_i i e _
      split_ifs with g
      · exact .pure same
      have g : (s.counted.erase c).card < lim := by simpa [Held.room] using g
      have e' : lost s = lostX s c := by rw [lost_eq _ c]; simp [v.fresh c e]
      split
      · exact .pure ⟨v.job (by simp [Phase.isSent]) (by simp) fun _ => g, by rw [lost_job]; omega⟩
      · exact .map (.start fun a => ⟨v.job (by simp) (by split_ifs <;> simp) fun _ => g, by rw [lost_job]; omega⟩)
    · exact .pure same
  | finalize c resp fault =>
    simp only [step]; split
    · rename_i e
      have g := v.room (v.sent c (by simp [e, Phase.isSent]))
      have e' : lost s = lostX s c := by rw [lost_eq _ c]; simp [e, Phase.isSent]
      have := lostX_le s c
      refine .map (.finish (by omega) ?_)
      rintro ⟨a, _ | y⟩
      · refine ⟨v.job (by simp) (by simp) fun _ => g, ?_⟩
        simp only [Option.elim, lost_job, Phase.isSent]; split_ifs <;> simp_all <;> omega
      · refine ⟨v.job (by simp [Phase.isSent]) (by simp) fun _ => g, ?_⟩
        simp only [Option.elim, lost_job, Option.isSome, or_true, if_true]; omega
    · exact .pure same
  | drop c fault =>
    refine .pure ?_
    split
    · rename_i e
      have g := v.room (v.sent c (by simp [e, Phase.isSent]))
      have e' : lost s = lostX s c := by rw [lost_eq _ c]; simp [e, Phase.isSent]
      exact ⟨v.job (by simp [Phase.isSent]) (by simp) fun _ => g, by rw [lost_job]; omega⟩
    · exact same
  | restart =>
    have p : ∀ c, (s.phase c).lost.isSent = false ∧ ((s.phase c).lost = .fresh → s.phase c = .fresh) := fun c => by
      cases s.phase c <;> simp [Phase.lost, Phase.isSent]
    refine .pure ⟨⟨fun c e => ?_, fun c e => v.fresh c ((p c).2 e), v.3⟩, ?_⟩
    · simp [Held.restart, (p c).1] at e
    · have : lost s ≤ lost s.restart := Finset.card_le_card fun c => by
        simp +contextual [Held.restart, (p c).1]
      dsimp only; omega
  | renew =>
    refine .pure ⟨⟨fun c e => Finset.mem_filter.2 ⟨v.sent c e, e⟩, fun c e m => v.fresh c e (Finset.mem_filter.1 m).1,
      (Finset.card_filter_le ..).trans v.3⟩, ?_⟩
    have := v.lost_le
    simp only [In.renews]; omega
  | collect c =>
    refine .pure ?_
    split
    · rename_i e
      refine ⟨v.job (by simp [Phase.isSent]) (by simp) fun m => v.room (by simpa using m), ?_⟩
      rw [lost_eq _ c] at b
      rw [lost_job]; simp only [e, Phase.isSent, decide_eq_true_eq] at b ⊢; omega
    · exact same

theorem cost_inv {G : Type} {RG : G → Type} {w : G → ℕ} {c : Comp G RG α} {n} (h : c.Cost w n) : match c with
    | .pure _ => True
    | .query q k => w q ≤ n ∧ ∀ r, (k r).Cost w (n - w q)
    | .sample _ k => ∀ b, (k b).Cost w n := by
  cases h with
  | pure => trivial
  | query q k n h => exact ⟨Nat.le_add_right .., by simpa using h⟩
  | sample p k n h => exact h

theorem tell_snd (u) (s : (ℕ → List Bytes) × Held α κ) : (tell u s).2 = s.2 := by
  unfold tell; split <;> rfl

abbrev St := (ℕ → List Bytes) × Held (List Bytes) ℕ

/-- `r` errors cover what the clients below `N` can still make in `P` more periods. -/
def Good (lim N P r : ℕ) (s : ℕ → St) : Prop :=
  (∀ n, Inv lim (s n).2) ∧ lim * (N + P) ≤ r + ∑ n ∈ Finset.range N, lost (s n).2

theorem inv_update {s : ℕ → St} (v : ∀ n, Inv lim (s n).2) (n) {y : St} (p : Inv lim y.2) (k) :
    Inv lim (update s n y k).2 := by by_cases e : k = n <;> simp [e, p, v]

theorem Good.tell {N P r s} (g : Good lim N P r s) (n u) : Good lim N P r (update s n (tell u (s n))) := by
  refine ⟨inv_update g.1 n (by rw [tell_snd]; exact g.1 n), g.2.trans_eq ?_⟩
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  by_cases e : k = n <;> simp [e, tell_snd]

theorem Good.step {N P r s n} (i h) (g : Good lim N (In.renews i + P) r s) (hn : n < N) :
    Pays (step (M := M) (Leak := Leak) lim shows i (s n) h) r fun o r' => Good lim N P r' (update s n o.2.1) := by
  obtain ⟨v, b⟩ := g
  replace hn := Finset.mem_range.2 hn
  have sum : ∀ y : St, ∑ k ∈ Finset.range N, lost (update s n y k).2 =
      lost y.2 + ∑ k ∈ (Finset.range N).erase n, lost (s k).2 := fun y => by
    rw [← Finset.add_sum_erase _ _ hn, update_self]
    congr 1; exact Finset.sum_congr rfl fun k m => by rw [update_of_ne (Finset.mem_erase.1 m).1]
  have o1 : ∑ k ∈ (Finset.range N).erase n, lost (s k).2 + lim ≤ lim * N := by
    have := Finset.sum_le_card_nsmul ((Finset.range N).erase n) (fun n => lost (s n).2) lim fun n _ => (v n).lost_le
    have c := Finset.card_erase_add_one hn
    rw [Finset.card_range] at c
    calc _ ≤ lim * ((Finset.range N).erase n).card + lim := by rw [mul_comm]; exact Nat.add_le_add_right this _
      _ = _ := by rw [← Nat.mul_succ]; exact congrArg _ c
  rw [← Finset.add_sum_erase _ _ hn] at b
  generalize ∑ k ∈ (Finset.range N).erase n, lost (s k).2 = O at *
  simp only [mul_add] at b
  refine (pays_step shows i (s n).1 (s n).2 h (B := lim * N + (lim * i.renews + lim * P) - O) (v n)
    (by omega) (by omega)).mono fun o r' p => ⟨inv_update v n p.1, ?_⟩
  have := p.2
  rw [sum, mul_add]; omega

theorem stops_real {N : ℕ} (A : M.Adv (Obs (leakage Leak)) (Obs.Ans _) α) {P r} {s : ℕ → St} {h : ℕ × ℕ}
    (hN : Calls A (beyond N) 0) (hP : Calls A renewals P) (g : Good lim N P r s) :
    Stops (Prod.fst <$> wrap ((machine lim shows).real (Λ := leakage Leak) (leak lim shows)) A (s, h)) r := by
  rw [wrap_eq]
  induction A generalizing P r s h with
  | pure a => trivial
  | sample p k ih => exact fun x => ih x (cost_inv hN x) (cost_inv hP x) g
  | query q k ih =>
    obtain ⟨n1, n2⟩ := cost_inv hN
    obtain ⟨p1, p2⟩ := cost_inv hP
    rcases q with q | q
    · exact fun x => ih x (n2 x) (p2 x) g
    rw [Comp.sim_query]
    simp only [Sum.elim_inr, Nat.zero_sub] at n1 n2 p1 p2
    show Stops (Prod.fst <$> (_ >>= _)) r
    rw [map_bind]
    rcases q with ⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩
    · have hn : n < N := by by_contra c; simp_all [beyond]
      have w : renewals (Leak := Leak) (.step n m i) = i.renews := by cases i <;> rfl
      rw [w] at p1 p2
      obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le p1
      simp only [Nat.add_sub_cancel_left] at p2
      simp only [wrapH, Machine.real]
      split_ifs
      · exact Pays.map (Φ := fun o r' => Good lim N P r' o.2.1) (g.step shows i h hn) _ _
          fun o r' p => ih _ (n2 _) (p2 _) p
      · exact ih _ (n2 _) (p2 _) ⟨g.1, le_trans (by gcongr; omega) g.2⟩
    · exact ih _ (n2 _) (p2 _) (g.tell n u)
    · exact ih _ (n2 _) (p2 _) g
    · exact ih _ (n2 _) (p2 _) g

section
variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem classical_step (i s h) :
    classical M (step (Leak := Leak) lim shows i s h) = step lim shows i s h := by
  obtain ⟨x, s⟩ := s; obtain ⟨k, j⟩ := h
  cases i <;> simp only [step] <;> (repeat' split) <;> simp only [classical_map, classical_call, classical_pure']

theorem on_play (A : M.Adv (Obs (leakage Leak)) (Obs.Ans _) α) :
    ((machine lim shows).on M).play (Λ := leakage Leak) (leak lim shows) A =
      (machine lim shows).play (Λ := leakage Leak) (leak lim shows) A := by
  unfold Machine.play
  congr 2; funext q ⟨s, h⟩
  cases q <;> simp only [Machine.real]
  · exact congrArg (fun c => @ite _ _ (Classical.propDecidable _) (_ <$> c) _) (classical_step shows _ _ _)
  all_goals rfl

/-- With `N` clients and `P` renewals, Finalize fails at most `lim * (N + P)` times. -/
theorem stops {N P : ℕ} {A : M.Adv (Obs (leakage Leak)) (Obs.Ans _) α} (hN : Calls A (beyond N) 0)
    (hP : Calls A renewals P) :
    Stops (((machine lim shows).on M).play (Λ := leakage Leak) (leak lim shows) A) (lim * (N + P)) := by
  rw [on_play]
  exact stops_real shows A hN hP ⟨fun _ => ⟨by simp [machine, Phase.isSent], by simp [machine], by simp [machine]⟩, le_self_add⟩
end

/-! ### Splitting -/

/-- Every result of the program satisfies `P`. -/
def All {G : Type} {RG : G → Type} (P : α → Prop) (c : Comp G RG α) : Prop := Bis (fun a b => a = b ∧ P a) c c

section
variable {G : Type} {RG : G → Type}
theorem All.map {P : β → Prop} (c : Comp G RG α) {f : α → β} (h : ∀ a, P (f a)) : All P (f <$> c) :=
  (Bis.refl c).map fun _ _ e => e ▸ ⟨rfl, h _⟩
theorem All.map' {P : α → Prop} {P' : β → Prop} {c : Comp G RG α} (p : All P c) {f : α → β}
    (h : ∀ a, P a → P' (f a)) : All P' (f <$> c) := Bis.map p fun _ _ e => e.1 ▸ ⟨rfl, h _ e.2⟩
theorem All.pure {P : α → Prop} {a} (h : P a) : All P (pure a : Comp G RG α) := Bis.pure ⟨rfl, h⟩
end

section
variable {G : Type} {RG : G → Type} {F : Face} {Λ : Leakage F} {B : Abstract Λ} (Y : Simulator M G RG B)

theorem wrap_leaks (m a s) (ns : List ℕ) :
    wrap Y.ideal (ns.mapM fun n => call (RG := Obs.Ans Λ) (.leak n m)) (a, s) =
      pure (ns.map fun n => B.get m (a n), a, s) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.mapM_cons, wrap_bind, wrap_call, Simulator.ideal, pure_bind, ih]; rfl

open Classical in
/-- An invariant of what a client was given and its abstract state bounds the classes. -/
theorem never_split (I : Given F → B.A → Prop) (init : I [] B.blank)
    (step : ∀ m i g a s, I g a → All (fun o => I (.inr i :: g) (B.put m o.2.1 a)) (Y.step m i (B.get m a) s))
    (skip : ∀ i g a, I g a → I (.inr i :: g) a) (tell : ∀ u g a, I g a → I (.inl u :: g) (B.tell u a))
    {kin ready} {k : Λ.Mode → ℕ∞} (few : ∀ m (g : ℕ → Given F) (a : ℕ → B.A) (ns : List ℕ), (∀ n, I (g n) (a n)) →
      (ns.map g).Pairwise (kin m) → (∀ l ∈ ns.map fun n => B.get m (a n), ready m l) →
      (ns.map fun n => B.get m (a n)).toFinset.card ≤ k m) (A) :
    Y.play (split kin ready k A) = (fun _ => false) <$> Y.play (split kin ready k A) := by
  have up : ∀ {g : ℕ → Given F} {a : ℕ → B.A}, (∀ n, I (g n) (a n)) → ∀ n {x y}, I x y →
      ∀ k, I (update g n x k) (update a n y k) := fun h n _ _ p k => by
    by_cases e : k = n <;> simp [e, p, h]
  simp only [Simulator.play, split, wrap_bind, map_bind, wrap_wrap, bind_map_left]
  refine ((Bis.wrap (fun x y : (ℕ → Given F) × (ℕ → B.A) × Y.σ =>
    x = y ∧ ∀ n, I (x.1 n) (x.2.1 n)) ?_ A ⟨rfl, fun _ => init⟩).bind ?_).eq
  · rintro (⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩) ⟨g, a, j⟩ _ ⟨rfl, h⟩ <;>
      simp only [noted, wrap_map, wrap_call, Simulator.ideal, Functor.map_map]
    · split_ifs
      · simp only [Functor.map_map]
        refine Bis.map (step m i _ _ j (h n)) ?_
        rintro o _ ⟨rfl, p⟩
        exact ⟨rfl, rfl, up h n p⟩
      · exact .pure ⟨rfl, rfl, by simpa using up h n (skip i _ _ (h n))⟩
    · exact .pure ⟨trivial, rfl, up h n (tell u _ _ (h n))⟩
    · exact (Bis.refl _).map fun _ _ e => e ▸ ⟨rfl, rfl, h⟩
    · exact .pure ⟨rfl, rfl, h⟩
  · rintro ⟨⟨m, ns⟩, g, a, j⟩ ⟨_, _⟩ ⟨rfl, rfl, h⟩
    simp only [wrap_leaks, pure_bind]
    exact .pure (decide_eq_false fun p => absurd (few m g a ns h p.1 p.2.1) (not_le.2 p.2.2))
end

/-- No job becomes fresh, and no fresh job starts to count. -/
def Keeps (s s' : Held Unit Unit) : Prop :=
  ∀ c, s'.phase c = .fresh → s.phase c = .fresh ∧ (c ∈ s'.counted → c ∈ s.counted)

theorem Keeps.refl {s} : Keeps s s := fun _ e => ⟨e, id⟩

theorem all_job (i) (l : Job) (j) : All (fun o => o.2.1.1 = .fresh → o.2.1 = (l.phase, l.counts))
    (simJob (M := M) (D := D) (Leak := Leak) i l j) := by
  unfold simJob
  repeat' split
  all_goals first
    | exact .pure (by simp)
    | exact .map _ fun a => by split_ifs <;> simp

theorem keeps_job (s : Held Unit Unit) (c) {u : Phase Unit × Bool}
    (p : u.1 = .fresh → u = (s.phase c, decide (c ∈ s.counted))) : Keeps s (s.job c u.1 u.2) := fun k => by
  by_cases x : k = c
  · subst x; simp only [job_phase, job_counted, if_true]
    intro e; have := p e; rw [this] at e ⊢; simpa using e
  · simp [x]

theorem all_sim (one : D) (m i) (a : A) (j) : All (fun o => Keeps a.2 (put m o.2.1 a).2)
    (sim (M := M) (Leak := Leak) lim shows one m i (get lim shows m a) j) := by
  obtain ⟨x, s⟩ := a
  cases m with
  | key r => simpa using All.map (P := fun o => Keeps s (put (.key r) o.2.1 (x, s)).2) (f := id) _ fun _ => .refl
  | job c r =>
    have := (all_job (M := M) (D := D) (Leak := Leak) i (get lim shows (.job c r) (x, s)) j).map' (f := id)
      (P' := fun o => Keeps s (s.job c o.2.1.1 o.2.1.2)) fun o p => keeps_job s c p
    rwa [id_map] at this
  | own c =>
    have u : ∀ p : Phase Unit, (p = .fresh → s.phase c = .fresh) → Keeps s (put (.own c) p (x, s)).2 :=
      fun p e k => by by_cases y : k = c <;> simp_all [put]
    simp only [get]
    cases e : s.phase c <;> simp only [sim]
    all_goals first
      | exact .pure (u _ (by simp [e]))
      | exact .map _ fun _ => u _ (by simp)
  | wire =>
    cases i <;> simp only [sim, get, put]
    all_goals first
      | exact .map _ fun _ => .refl
      | exact (all_job _ _ j).map' fun o p => keeps_job s _ p
      | exact .pure .refl
      | skip
    · refine .pure fun c e => ⟨?_, id⟩
      revert e; simp only [Held.restart]; cases s.phase c <;> simp [Phase.lost]
    · exact .pure fun c e => ⟨e, fun m => (Finset.mem_filter.1 m).1⟩

/-- A job that has not started does not count, and has the inputs given last. -/
def Clean (g : Given (face Leak)) (a : A) : Prop :=
  ∀ c, a.2.phase c = .fresh → c ∉ a.2.counted ∧ told c g = (a.1 c).map List.length

theorem Clean.put {g : Given (face Leak)} {a} (h : Clean g a) (i m u) (k : Keeps a.2 (put m u a).2) :
    Clean (.inr i :: g) (put m u a) := fun c e => by
  have : (Holder.put m u a).1 = a.1 := by cases m <;> rfl
  exact ⟨fun x => (h c (k c e).1).1 ((k c e).2 x), this ▸ (h c (k c e).1).2⟩

theorem Clean.tell {g : Given (face Leak)} {a} (h : Clean g a) (u) : Clean (.inl u :: g) (tell u a) := fun c e => by
  rw [tell_snd] at e ⊢
  refine ⟨(h c e).1, ?_⟩
  by_cases x : u.1 = c
  · subst x; simp [told, Holder.tell, e]
  · rw [told, if_neg x, (h c e).2, Holder.tell]; split <;> simp [Ne.symm x]

open Classical in
theorem few (m) {g : ℕ → Given (face Leak)} {a : ℕ → A} (h : ∀ n, Clean (g n) (a n)) (ns : List ℕ)
    (p : (ns.map g).Pairwise (kin m)) (r : ∀ l ∈ ns.map fun n => get lim shows m (a n), ready m l) :
    (ns.map fun n => get lim shows m (a n)).toFinset.card ≤ classes m := by
  cases m with
  | key r => exact Nat.cast_le.2 (Finset.card_le_univ _)
  | job c k =>
    have : Std.Symm (kin (Leak := Leak) (.job c k)) := ⟨fun _ _ e => Eq.symm e⟩
    have q := p.forall_of_forall (R := kin (.job c k)) fun _ _ => Eq.refl _
    refine Nat.cast_le.2 ((Finset.card_le_card_of_injOn (t := Finset.univ) Job.ready (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_).trans
      (by simp : _ ≤ 2))
    intro l hl l' hl' e
    simp only [List.coe_toFinset, Set.mem_setOf_eq] at hl hl'
    have k2 := r l hl; have k3 := r l' hl'
    obtain ⟨n, m, rfl⟩ := List.mem_map.1 hl
    obtain ⟨n', m', rfl⟩ := List.mem_map.1 hl'
    have k1 := q (List.mem_map_of_mem m) (List.mem_map_of_mem m')
    have := h n c k2; have := h n' c k3
    simp_all [get, kin, ready]
  | wire | own c => exact le_top

section
variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem All.classical {G : Type} {RG : G → Type} {P : α → Prop} {c : (rom Q R).Adv G RG α} (h : All P c) :
    All P (classical M c) := by
  suffices ∀ {c c' : (rom Q R).Adv G RG α}, Bis (fun a b => a = b ∧ P a) c c' →
      Bis (fun a b => a = b ∧ P a) (Ind.classical M c) (Ind.classical M c') from this h
  intro c c' h
  induction h with
  | pure h => exact .pure h
  | query q _ ih =>
    rcases q with (e | q) | q
    exacts [e.elim, .query _ ih, .query _ ih]
  | sample p _ ih => exact .sample p ih

/-- Against the simulator, the game of splitting is never won. -/
theorem split_false (one : D) (A : M.Adv (Obs (leakage Leak)) (Obs.Ans _) (Mode × List ℕ)) :
    ((simulator lim shows one).on M).play (split (Λ := leakage Leak) kin ready classes A) =
      (fun _ => false) <$> ((simulator lim shows one).on M).play (split (Λ := leakage Leak) kin ready classes A) :=
  never_split ((simulator lim shows one).on M) Clean (fun _ _ => ⟨Finset.notMem_empty _, rfl⟩)
    (fun m i _ a j h => All.classical ((all_sim shows one m i a j).map' fun _ p => h.put i m _ p))
    (fun _ _ _ h => h) (fun u _ _ h => h.tell u) (fun m _ _ ns h => few shows m h ns) A

end

end Sylvanite.Ind.Holder
