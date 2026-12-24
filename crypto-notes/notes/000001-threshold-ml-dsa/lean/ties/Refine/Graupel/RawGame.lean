import Refine.Graupel.Statement.RawGame
import Refine.Graupel.Raw
import Refine.Graupel.Main
/-! # The crate graupel: the bound against an adversary that reads the bytes of the hashes -/
set_option exponentiation.threshold 500
noncomputable section
namespace Refine.Graupel.Raw
open Classical Finset Common Common.Threshold _root_.Graupel MeasureTheory
open Graupel.Proof.Whole (Costs costs_call costs_map costs_le costs_ite costs_elim costs_via costs_serve costs_of_calls costs_drawn)

section
variable {Q Q' Y σ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Y → Type}
def up (p : Prog Q R α) : Prog (Q ⊕ Y) (Two R V) α := p.via fun x => call (R := Two R V) (.inl x)
/-- A host that passes the calls of a second family on. -/
def lift (h : (x : Q) → σ → Prog Q' R' (R x × σ)) : (c : Q ⊕ Y) → σ → Prog (Q' ⊕ Y) (Two R' V) (Two R V c × σ)
  | .inl x, s => up (h x s)
  | .inr y, s => (·, s) <$> call (R := Two R' V) (.inr y)
theorem moved {Q₂ Q₂' : Type} {R₂ : Q₂ → Type} {R₂' : Q₂' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h₂ : (x : Q₂) → σ → Prog Q₂' R₂' (R₂ x × σ)} {a : (c : Q) → Prog Q₂ R₂ (R c)} {a' : (c : Q') → Prog Q₂' R₂' (R' c)}
    (e : ∀ c s, (a c).serve h₂ s = (h c s).via a') (p : Prog Q R α) (s : σ) : (p.via a).serve h₂ s = (p.serve h s).via a' := by
  rw [serve_via, via_serve]; simp only [e]
theorem up_via {W : Type} {U : W → Type} {a : (c : Q ⊕ Y) → Prog W U (Two R V c)} {b : (x : Q) → Prog W U (R x)}
    (e : ∀ x, a (.inl x) = b x) (p : Prog Q R α) : (up p).via a = p.via b := by
  rw [up, via_via]; simp only [via_call, e]
theorem up_answered (g : (y : Y) → V y) (p : Prog Q R α) : (up p).via (answered g) = p :=
  (up_via (b := call) (fun _ => rfl) p).trans (via_self p)
theorem serve_answered (g : (y : Y) → V y) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog (Q ⊕ Y) (Two R V) α) (s : σ) :
    (p.via (answered g)).serve h s = (p.serve (lift h) s).via (answered g) := moved (by
  rintro (x | y) s
  · rw [answered, serve_call, lift, up_answered]
  · rfl) p s
variable (ν : (y : Y) → PMF (V y))
theorem up_keeps (p : Prog Q R α) (T) : (up p).serve (keeps ν) T = (·, T) <$> p := by
  rw [up, serve_via]
  exact (serve_still call p T).trans (by rw [via_self])
theorem keeps_lift (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog (Q ⊕ Y) (Two R V) α) : ∀ T s,
    (Prod.fst <$> p.serve (keeps ν) T).serve h s = Prod.fst <$> (p.serve (lift h) s).serve (keeps ν) T := by
  induction p using Prog.induction_do with
  | hp a => exact fun _ _ => rfl
  | hs β l k ih => exact fun T s => congrArg (Prog.draw l) (funext fun b => ih b T s)
  | hc c k ih =>
    intro T s
    rcases c with x | y
    · simp only [serve_seq, serve_call, _root_.map_bind, keeps, lift, up_keeps, bind_map_left, ih]
    · rw [serve_seq, serve_seq, serve_call, serve_call, lift, bind_map_left, serve_seq, serve_call, keeps, keeps]
      split
      · simp only [pure_bind, ih]
      · simp only [bind_map_left, _root_.map_bind, serve_seq, serve_sample, ih]
theorem aside_lift (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog (Q ⊕ Y) (Two R V) α) (s : σ) :
    (aside ν p).serve h s = aside ν (p.serve (lift h) s) := keeps_lift ν h p _ s
theorem aside_first (p : Prog Q R α) (f : α → Prog (Q ⊕ Y) (Two R V) β) : aside ν (up p >>= f) = p >>= fun a => aside ν (f a) := by
  simp only [aside, serve_seq, up_keeps, bind_map_left, _root_.map_bind]
theorem aside_last (p : Prog (Q ⊕ Y) (Two R V) α) (f : α → Prog Q R β) : aside ν (p >>= fun a => up (f a)) = aside ν p >>= f := by
  simp only [aside, serve_seq, up_keeps, bind_map_left, _root_.map_bind, Functor.map_map, id_map']
theorem aside_map (p : Prog (Q ⊕ Y) (Two R V) α) (f : α → β) : aside ν (f <$> p) = f <$> aside ν p := by simp [aside]
theorem costs_up {w : Q ⊕ Y → ℕ} {p : Prog Q R α} {n} (h : Costs (fun x => w (.inl x)) p n) : Costs w (up (V := V) p) n :=
  costs_via (fun _ => costs_call _ le_rfl) h
theorem costs_aside {w : Q → ℕ} {p : Prog (Q ⊕ Y) (Two R V) α} {n} (h : Costs (Sum.elim w fun _ => 0) p n) : Costs w (aside ν p) n := by
  refine costs_map (costs_serve (fun c T => ?_) h _)
  rcases c with x | y
  · exact costs_map (costs_call _ le_rfl)
  · simp only [keeps]; split; exacts [trivial, fun _ _ => trivial]
theorem fixed_via (g : (x : Q') → R' x) (f : (x : Q) → Prog Q' R' (R x)) (a : (x : Q) → R x)
    (hf : ∀ x, Common.fixed g (f x) = .pure (a x)) (p : Prog Q R α) : Common.fixed g (p.via f) = Common.fixed a p := by
  induction p with
  | ret _ => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact (Witness.fixed_bind g _ _).trans (by rw [hf, PMF.pure_bind]; exact ih _)
theorem fixed_each (g : (x : Q) → R x) : ∀ (n : ℕ) (f : Fin n → Prog Q R α) (v : Fin n → α),
    (∀ i, Common.fixed g (f i) = .pure (v i)) → Common.fixed g (each n f) = .pure v
  | 0, _, v, _ => congrArg PMF.pure (Subsingleton.elim ..)
  | n + 1, f, v, h => by
    rw [each_succ, Witness.fixed_bind, h, PMF.pure_bind, Witness.fixed_bind, fixed_each g n _ (fun i => v i.succ) fun i => h i.succ,
      PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem decided (p : PMF Prop) : (p.map fun a => decide a) true = p True := by
  rw [PMF.map_apply, tsum_eq_single True, if_pos (by simp)]
  exact fun a h => if_neg fun e => h (eq_true (of_decide_eq_true e.symm))
end

/-- The states that the adversary is given. -/
abbrev shown {ι β : Type} (C : Finset ι) (f : ι → β) (i : ι) : Option β := if i ∈ C then some (f i) else none
variable {L : ℕ} (D : Deployment) (moment : Moment) (C : Finset Party) (A : Attacker D L)
instance (c : Calls) : Fintype (Replies L c) := by cases c <;> infer_instance
instance (c : Calls) : MeasurableSingletonClass (Replies L c) := ⟨fun _ => trivial⟩
/-- The relay, and the model's game, with the calls for bytes passed on. -/
def relayed (v : Table × (Party → Option (State D.E))) :
    Prog (Move (scheme D.F D.T D.N) ⊕ Point) (Two Move.Reply fun _ => Block L) (Forgery types) := Prod.fst <$>
  (A (v.1, fun i => (v.2 i).map fun s => D.machine s.secrets)).serve (lift D.host)
    ⟨fun i => (v.2 i).isSome, [], fun _ _ => .idle, fun _ _ => none, D.file v.1⟩
def whole : Prog Calls (Replies L) Prop := up (scheme D.F D.T D.N).setup >>= fun d =>
  (relayed D A (d.1, shown C d.2.1)).serve (lift (model D.F D.T D.N).answer)
    ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩ >>= fun r => up (goal D.F D.T D.N moment r.1 r.2)
theorem on_bytes (g : Point → Block L) : (model D.F D.T D.N).game C (goal D.F D.T D.N moment)
    (D.relay fun v => (A v).via (answered g)) = (whole D moment C A).via (answered g) := by
  simp only [whole, via_bind, up_answered, Model.game, Model.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun d => congrArg (· >>= _) ?_)
  rw [← serve_answered]
  unfold relayed Deployment.relay
  rw [via_map, serve_answered]
  rfl
/-- The calls of plain as moves of the model's game. -/
def plainMoves : (c : Move (scheme D.F D.T D.N) ⊕ Point) →
    Prog (Move (scheme D.F D.T D.N) ⊕ Kept) (Two Move.Reply (Held L)) (Two Move.Reply (fun _ => Block L) c)
  | .inl m => call (R := Two Move.Reply (Held L)) (.inl m)
  | .inr x => (plain L (.inr x)).via fun
    | .inl z => call (R := Two Move.Reply (Held L)) (.inl (.oracle z))
    | .inr k => call (R := Two Move.Reply (Held L)) (.inr k)
theorem relay_behind (v) : D.relay (behind D A) v = aside (held D.σ L) ((relayed D A v).via (plainMoves D)) := by
  unfold relayed Deployment.relay behind
  rw [via_map, aside_map, aside_lift, moved (h := lift D.host) (a' := plainMoves D) ?_]
  · rfl
  rintro (x | y) s
  · rw [plainOn, serve_call, lift, lift]; exact (up_via (a := plainMoves D) (fun _ => rfl) (D.host x s)).symm
  · rw [plainOn, serve_via, lift, via_map, via_call, plainMoves, ← serve_still]
    exact congrArg (fun h => Prog.serve h _ s) (funext fun c => funext fun s => by cases c <;> rfl)
theorem on_table : (model D.F D.T D.N).game C (goal D.F D.T D.N moment) (D.relay (behind D A)) =
    aside (held D.σ L) ((whole D moment C A).via (plain L)) := by
  have e {α : Type} (p : Prog Oracle Oracle.Ans α) : (up p).via (plain L) = up p := up_via (fun _ => rfl) p
  simp only [whole, via_bind, e, aside_first, aside_last, Model.game, Model.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun d => congrArg (· >>= _) ?_)
  rw [relay_behind, aside_lift]
  rw [moved (h := lift (model D.F D.T D.N).answer) (a' := plain L) ?_]
  · rfl
  rintro (x | y) s
  · rw [plainMoves, serve_call, lift, lift, e]
  · rw [plainMoves, serve_via, lift, via_map, via_call, ← via_self (plain L (.inr y)), ← serve_still, via_self]
    exact congrArg (fun h => Prog.serve h _ s) (funext fun c => funext fun s => by cases c <;> rfl)
variable {D A} {qH M : ℕ}
theorem costs_relayed (a b : ℕ) (h : ∀ v, Law.Calls (hashes D) (A v) qH ∧ Law.Calls (!hashes D ·) (A v) M) (v) :
    Costs (Sum.elim (fun m => if m.isOracle then a else b) fun _ => a) (relayed D A v) (a * qH + b * M) := by
  refine costs_map (costs_serve (w := fun c => a * (hashes D c).toNat + b * (!hashes D c).toNat) (fun c s => ?_)
    ((costs_of_calls (h _).1 fun _ => le_rfl).plus (costs_of_calls (h _).2 fun _ => le_rfl)) _)
  rcases c with x | y
  · refine costs_up (((costs_of_calls (w := fun m => a * (Move.isOracle m).toNat) (D.host_oracle_calls x s).law fun _ => le_rfl).plus
      (costs_of_calls (w := fun m => b * (!Move.isOracle m).toNat) (D.host_other_calls x s).law fun _ => le_rfl)).weaken (fun m => ?_) ?_)
    · cases e : m.isOracle <;> simp [e]
    · simp [hashes]
  · exact costs_map (costs_call _ (by simp [hashes]))
theorem costs_answer (x g) : Costs (fun _ => 1) ((model D.F D.T D.N).answer x g) (if x.isOracle then 1 else 8960) := by
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact costs_map (costs_call _ le_rfl)
  · refine costs_ite (fun _ => costs_drawn fun _ => costs_le (m := 0) (n := 8960)
      (costs_serve (w := fun _ => 1) ?_ (costs_via (w := fun _ => 1) (fun _ => costs_call _ le_rfl) (costs_elim (by trivial) fun y =>
        costs_map (costs_via ?_ (rated_step (d := 1) (e := 0) ..)))) _) (fun _ => trivial) le_rfl) trivial
    · rintro (z | z) u; exacts [costs_map (costs_call _ le_rfl), z.elim]
    · rintro (z | z | z); exacts [costs_call _ le_rfl, trivial, trivial]
  · trivial
  · exact x.elim
theorem asks_whole (h : ∀ v, Law.Calls (hashes D) (A v) qH ∧ Law.Calls (!hashes D ·) (A v) M) :
    Asks (whole D moment C A) (qH + 2 ^ 14 * (M + 1)) := by
  refine Costs.calls (w := fun _ => 1) (costs_le (n := 3) (m := 1 * qH + 8960 * M + 4) (costs_up ?_) (fun d => costs_le
    (costs_serve (fun c s => ?_) (costs_relayed 1 8960 h _) _) (fun r => costs_up ?_) le_rfl) (by omega)) fun _ => le_rfl
  · exact fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
  · rcases c with x | y; exacts [costs_up (costs_answer x s), costs_map (costs_call _ le_rfl)]
  · exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
theorem bounded (h : ∀ v, Law.Calls (hashes D) (A v) qH ∧ Law.Calls (!hashes D ·) (A v) M) :
    Bounded D.F D.T D.N (D.relay (behind D A)) qH M := fun v => by
  have side (a b : ℕ) : Costs (fun m => if m.isOracle then a else b) (D.relay (behind D A) v) (a * qH + b * M) := by
    rw [relay_behind]
    refine costs_aside _ (costs_via (fun c => ?_) (costs_relayed a b h v))
    rcases c with x | y
    · exact costs_call _ le_rfl
    · refine costs_via (w := Sum.elim (fun _ => a) fun _ => 0) (by rintro (z | z) <;> exact costs_call _ le_rfl) ?_
      rw [plain]
      split
      exacts [⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩, ⟨Nat.zero_le _, fun _ => trivial⟩]
  exact ⟨((side 1 0).mono (by omega)).calls fun m => by cases m.isOracle <;> simp,
    ((side 0 1).mono (by omega)).calls fun m => by cases m.isOracle <;> simp⟩
theorem unforgeable : Unforgeable := fun D L moment C ε A qH M hL hC hε hE hA => by
  let G := (whole D moment C A).via (reading D.σ L)
  have : IsProbabilityMeasure (drawn L) := by unfold drawn; infer_instance
  refine ⟨fun r => (Env.fixed r).Pr G, Integrable.of_bound (Tables.measurable_pr G).aestronglyMeasurable 1 (.of_forall fun r => ?_),
    fun r => ((Main.carried D moment C _).1 _).trans_eq ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (by norm_num) (Env.pr_nonneg _ _), Env.pr_le_one _ _⟩
  · let a : Bytes' L | .inl z => table D.σ r z | .inr x => r (.inr x)
    simp only [Model.adv, Env.Pr, Env.law_fixed, on_bytes, G]
    rw [fixed_via (table D.σ r) _ a (by rintro (z | x) <;> rfl), fixed_via r _ a ?_]
    rintro (z | x)
    · rw [reading, Witness.fixed_bind]
      refine (PMF.pure_bind ..).trans ?_
      rw [Witness.fixed_bind, fixed_each r _ _ (fun k => r (.inr (spot z k))) fun _ => rfl, PMF.pure_bind]
      rfl
    · rfl
  · have s := (step D.σ L ((fun a => decide a) <$> whole D moment C A) _ hL (Law.calls_map.2 (asks_whole moment C hA))).1
    rw [via_map, via_map, aside_map, lazy_map, lazy_map, decided, decided, ← on_table] at s
    have b : forge D.F D.T D.N moment C (D.relay (behind D A)) ≤ boundAt D.F D.T D.N C ε qH M (D.relay (behind D A)) moment := by
      cases moment
      · exact _root_.Graupel.unforgeable D.E D.F D.T D.N C ε _ qH M D.sizes.2.1 D.sizes.2.2 hC hε hE (bounded hA)
      · exact _root_.Graupel.unforgeable_at_last_message D.E D.F D.T D.N C ε _ qH M D.sizes.2.1 D.sizes.2.2 hC hε hE (bounded hA)
    rw [drawn, Tables.integral_pr]
    simp only [forge, Model.adv, Env.Pr, Env.law_random] at b ⊢
    linarith [(abs_le.1 s).2]
end Refine.Graupel.Raw
