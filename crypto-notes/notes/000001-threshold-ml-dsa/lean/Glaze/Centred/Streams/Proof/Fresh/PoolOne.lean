import Glaze.Centred.Streams.Proof.Fresh.Layers
import Glaze.Centred.Streams.Proof.Fresh.Hides
import Glaze.Centred.Streams.Proof.Fresh.Stays
/-! # The first step of a pool -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Only only_members)
open Fixed.Factor (Grows)
open Prog (Same)
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {g : Fix Γ} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ}
  {os : Party Γ.ρ → Option Opening} {u : Supply N} {pair : Party Γ.ρ → B32} {sent : Party Γ.ρ → Option Four} {k : Public} {run : ℕ}
  {id : B32} {S : Finset (Party Γ.ρ)} {B : Order Γ}

theorem serve_each_still {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {s : σ} {n : ℕ}
    {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' α} (e : ∀ j, (f j).serve H s = (·, s) <$> f' j) :
    (each n f).serve H s = (·, s) <$> each n f' := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, e, ih fun j => e j.succ, bind_map_left, serve_pure, _root_.map_bind, map_pure]

/-! ## The commitment to the values of a pool -/
variable (N g bad i os id) in
def sealedWith {B : ℕ} (y : Fin B → Sealed) (c : ℕ → B24) (e : ℕ → Option Leaf) (l : Low Γ) : Open N (Dig × Low Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (feed c (feed (fun b => if h : b < B then (y ⟨b, h⟩).keyed ((e 0).elim 0 (·.1.κ)) else (⟨0, 0, 0, 0⟩ : Sealed))
    (Game.argue i os (.inr (.commit id e)) l.1) 0) 0).serve (link₁ N g bad i) l.2
theorem arg_commit {e} {l : Low Γ} {B : Shape} (hB : l.1.1.1 id = B) : arg₀ g bad i os u (.inr (.commit id e)) l =
    each B.blocks (fun b => call (R := Ans N) (.block (u.seeds b) (id, i, b))) >>= fun y => sealedWith N g bad i os id y u.salts e l := by
  subst hB
  have : (each (l.1.1.1 id).blocks fun b => ora₅ N (.block (u.seeds b) (id, i, b))).serve (link₀ N g bad i) l.2 =
      (·, l.2) <$> each _ fun b : Fin (l.1.1.1 id).blocks => call (R := Ans N) (.block (u.seeds b) (id, i, b)) :=
    serve_each_still fun _ => serve_call ..
  simp only [arg₀, argue, serve_seq, this, bind_map_left, raised_link, _root_.map_bind, sealedWith]
theorem sealed_same {α : Type} {e} {l : Low Γ} {B : Shape} (hB : l.1.1.1 id = B) (f : Dig × Low Γ → Open N α) :
    (sample (each B.blocks fun _ => sealing 0) >>= fun y => sample (Common.unif (Fin B.size → B24)) >>= fun c =>
      sealedWith N g bad i os id y (along c) e l >>= f).Same (arg₁ N g bad i os (.inr (.commit id e)) l >>= f) := by
  have := (((commit_same (i := i) (os := os) (e := e) hB).serve (link₁ N g bad i) l.2).map fun r => (r.1.1, r.1.2, r.2)).left f
  simp only [serve_seq, serve_sample, _root_.map_bind, LawfulMonad.bind_assoc] at this
  exact this

/-! ## Entering them -/
variable (g i id) in
def entered (p : Round Γ) (r : Rounds Γ) (a b : B32) (x : Dig × Low Γ) : Unit × Rounds Γ × Low Γ :=
  ((), update r id (some { p with
    step := 1, secret := a, checkSecret := b
    own := (x.1, below g (.inr (.inr (.tossCommit id i a))), below g (.inr (.inr (.checkCommit id i b)))) }), x.2)
def leaves (p : Round Γ) (e : ℕ → Option Entry) (n : ℕ) : Option Leaf := (e n).map (·, (p.coins n).1, (p.coins n).2.1)
theorem enter_direct {e p} {m : Rounds Γ × Low Γ} (h : m.1 id = some p) : mid₁ N g bad i os pair sent (.inr (.enter id e)) m =
    arg₁ N g bad i os (.inr (.commit id (leaves p e))) m.2 >>= fun x => sample (Common.unif B32) >>= fun a =>
      sample (Common.unif B32) >>= fun b => pure (entered g i id p m.1 a b x) := by
  simp only [mid₁, adapt, Ask.pool, h, ask₂, ora₂, serve_seq, serve_call, serve_sample, arg_hash, bind_map_left, pure_bind, serve_pure,
    _root_.map_bind, map_pure]
  rfl
theorem enter_fed {e p} {m : Rounds Γ × Low Γ} (h : m.1 id = some p) : mid₀ g bad i os u pair sent (.inr (.enter id e)) m =
    arg₀ g bad i os u (.inr (.commit id (leaves p e))) m.2 >>= fun x => pure (entered g i id p m.1 (u.secrets 0) (u.secrets 1) x) := by
  have hash (y l) : arg₀ g bad i os u (.inl y) l = pure (below g y, l) := (arg_eq (y := .inl y) trivial l).trans (arg_hash y l)
  simp only [mid₀, adapt, Ask.pool, h, ask₂, ora₂, feed_call_bind, feed_sample_bind, feed_pure, serve_seq, serve_call, hash, pure_bind,
    serve_pure, _root_.map_bind, map_pure]
  rfl

/-! ## The operation -/
variable (id B) in
/-- What follows the draw `d` of the entries, where `enter` enters them. -/
def tail (v : Vault Γ) (t : P.draws.Store) (m : Rounds Γ × Low Γ) (enter : (ℕ → Option Entry) → Open N (Unit × Rounds Γ × Low Γ))
    (d : Fin B.size → Entry × P.draws.Fixed) : Open N (Bool × (Vault Γ × P.draws.Store) × Rounds Γ × Low Γ) :=
  let d (n : ℕ) := if h : n < B.size then some (d ⟨n, h⟩) else none
  if ∀ n, ∀ e ∈ d n, e.1.Fits then
    enter (fun n => (d n).map (·.1)) >>= fun r => pure (true, (v, { t with listed := fun x => if x.1 = id then d x.2 else t.listed x }), r.2)
  else pure (false, (v, t), m)
variable (P) in
def entry (r : ℕ) (κ : Fin 128 → ℤ) (w : Fixing) : Entry × P.draws.Fixed :=
  (⟨κ, fun t => round (2 ^ 12 * P.direction r (P.fix r w.1) t), w.2.1, w.2.2⟩, P.fix r w.1)
theorem join_direct (v t m) : top₁ N g bad i os pair sent k (.join id S B) ((v, t), m) =
    mid₁ N g bad i os pair sent (.inr (.join id S B)) m >>= fun r => if r.1 then
      sample (each _ fun _ => P.draws.listed B.row (Γ.Δ.shape B.row (Γ.Δ.rest v.key S i))) >>=
        tail id B v t r.2 fun e => mid₁ N g bad i os pair sent (.inr (.enter id e)) r.2
    else pure (false, (v, t), r.2) := by
  simp only [top₁, Draws.operate, ask, serve_seq, serve_call, _root_.map_bind]
  refine bind_congr fun r => ?_
  split
  · simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind]
    refine bind_congr fun d => ?_
    rw [tail]
    split
    · simp only [serve_seq, serve_call, serve_pure, _root_.map_bind, map_pure]
    · rfl
  · rfl
theorem join_fed (v t m) : (fun r => (r.1, r.2.1.1, r.2.2)) <$> top₀ g bad i os u pair sent k (.join id S B) (((v, t), 0), m) =
    mid₁ N g bad i os pair sent (.inr (.join id S B)) m >>= fun r => if r.1 then
      tail id B v t r.2 (fun e => mid₀ g bad i os u pair sent (.inr (.enter id e)) r.2)
        fun n => entry P B.row (Γ.Δ.shape B.row (Γ.Δ.rest v.key S i)) (u.fixing n)
    else pure (false, (v, t), r.2) := by
  simp only [top₀, operate, Draws.operate, ask, feed_call_bind, serve_map, serve_seq, serve_call, _root_.map_bind, Functor.map_map,
    mid_eq (x := .inr (.join id S B)) trivial]
  refine bind_congr fun r => ?_
  split
  · rw [feed_sample_bind, tail]
    split
    · rename_i h
      refine .trans ?_ (if_pos h).symm
      simp only [feed_call_bind, feed_pure, serve_seq, serve_call, serve_pure, _root_.map_bind, map_pure]
      rfl
    · rename_i h
      exact .trans rfl (if_neg h).symm
  · rfl
theorem join_ends (m : Rounds Γ × Low Γ) : Ends (fun r => r.1 = true → ¬ Taken m.2.2 id i ∧ Taken r.2.2.2 id i ∧ r.2.2.1.1.1 id = B.shape ∧
    ∃ p, r.2.1 id = some p) (mid₁ N g bad i os pair sent (.inr (.join id S B)) m) := by
  have size : Ends (fun r => r.1 ≠ none → r.2.1.1.1 id = B.shape) (arg₁ N g bad i os (.inr (.take id S B)) m.2) := by
    simp only [arg₁, Game.argue, serve_map, Functor.map_map]
    exact .step _ fun r n => (congrFun (if_neg n) id).trans (update_self ..)
  simp only [mid₁, adapt, ask₂, serve_seq, serve_call, _root_.map_bind]
  refine ((arg_take m.2).and size).bind ?_
  rintro ⟨_ | w, l⟩ ⟨⟨-, t⟩, hB⟩
  · exact nofun
  have t := t nofun
  simp only [serve_seq, serve_pure, _root_.map_bind, map_pure]
  have off : (each B.size fun n => forMembers (S.erase i) 0 fun l => ora₂ (.pads (pair l) id (min i l) (max i l) n)).Calls Sum.isRight 0 :=
    .mono (.each (a := 0) fun _ => .mono (.each (a := 0) fun _ => .ite (.call_zero rfl _) (.pure ..)) (by simp)) (by simp)
  refine (Ends.serve_off (I := (· = l)) off (fun x l' h e => ?_) rfl).bind fun x e => ?_
  · cases x
    · rw [arg_hash]; exact e
    · cases h
  · rw [e]; exact fun _ => ⟨fun ⟨_, q⟩ => t.new _ q, ⟨B, t.took⟩, hB nofun, _, update_self ..⟩

/-! ## After the coins are taken -/
variable (N g bad i os id B) in
def onValues (v : Vault Γ) (t : P.draws.Store) (m : Rounds Γ × Low Γ) (p : Round Γ) (κ : Fin 128 → ℤ)
    (w : (Fin B.size → Fixing) × (Fin B.size → B24) × (Fin 2 → B32) × (Fin B.blocks → Sealed)) :=
  tail id B v t m (fun e => sealedWith N g bad i os id w.2.2.2 (along w.2.1) (leaves p e) m.2 >>= fun x =>
    pure (entered g i id p m.1 (along w.2.2.1 0) (along w.2.2.1 1) x)) fun n => entry P B.row κ (along w.1 n)
variable {v : Vault Γ} {t : P.draws.Store} {m : Rounds Γ × Low Γ} {p : Round Γ} {κ : Fin 128 → ℤ}
theorem calm_values (w) : Calm (onValues N g bad i os id B v t m p κ w) := by
  rw [onValues, tail]
  split
  · exact .bind (.bind (.map (calm_link ..)) fun _ => .pure _) fun _ => .pure _
  · exact .pure _
theorem values_real {K} (h : m.1 id = some p) (hB : m.2.1.1.1 id = B.shape) : Eqv (law N) (supplied N i K (.inr (.pool1 id S B)) >>= fun u =>
    tail id B v t m (fun e => mid₀ g bad i os u pair sent (.inr (.enter id e)) m) fun n => entry P B.row κ (u.fixing n))
    ((sample (Common.unif B32) >>= fun seed => call (R := Ans N) (.pool seed id i B.blocks B.K) >>= fun x =>
      each B.blocks (fun b => call (R := Ans N) (.block (along x.2.1 b) (id, i, b))) >>= fun y => pure (x.1, x.2.2.1, x.2.2.2, y)) >>=
      onValues N g bad i os id B v t m p κ) := by
  simp only [supplied, LawfulMonad.bind_assoc, bind_map_left, pure_bind]
  refine .right _ fun seed => .right _ fun x => ?_
  simp only [onValues, tail, enter_fed h, arg_commit hB]
  split
  · exact .of_eq (by simp only [LawfulMonad.bind_assoc])
  · exact (Eqv.drop _ _).symm
theorem listed_eq (r κ) : (do pure (← each 257 fun _ => normalWord, ← Common.unif _) : PMF Fixing).map (entry P r κ) = P.draws.listed r κ :=
  ext_mean fun φ : Entry × P.Fixed → _ => by
    refine (mean_map ..).trans (.trans ?_ (mean_bind' ..).symm)
    simp only [mean_bind', mean_pure', mean_unif_prod]
    exact congrArg _ (funext fun a => ((mean_bind' ..).trans (congrArg _ (funext fun j => (mean_bind' ..).trans
      (congrArg _ (funext fun j' => mean_pure' ..))))).symm)
theorem values_direct (h : m.1 id = some p) (hB : m.2.1.1.1 id = B.shape) : (sample (poolLaw B.blocks B.K) >>= onValues N g bad i os id B v t m p κ).Same
    (sample (each _ fun _ => P.draws.listed B.row κ) >>= tail id B v t m fun e => mid₁ N g bad i os pair sent (.inr (.enter id e)) m) := by
  rw [← listed_eq, ← each_mapped]
  refine (Same.sample_bind _ _ _).trans (.trans (.right _ fun a => ?_) (Same.sample_map _ _ _).symm)
  refine (Same.sample_bind _ _ _).trans ((Same.right _ fun c => (Same.sample_bind _ _ _).trans (.right _ fun d =>
    (Same.sample_bind _ _ _).trans (.right _ fun y => .sample_pure _ _))).trans ?_)
  have e : (fun n : Fin B.size => entry P B.row κ (along a n)) = fun n => entry P B.row κ (a n) := funext fun n => congrArg _ (dif_pos n.2)
  simp only [onValues, e]
  simp only [tail, enter_direct h]
  split
  swap
  · exact (Same.sample_const _ _).trans ((Same.sample_const _ _).trans (.sample_const _ _))
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine (Same.right _ fun c => (Same.sample_swap _ _ _).trans (.right _ fun y => .sample_comm _ _ _)).trans ((Same.sample_swap _ _ _).trans ?_)
  refine (sealed_same hB _).trans (.right _ fun x => ?_)
  rw [unif_each]
  exact (Same.sample_bind _ _ _).trans (.right _ fun a => (Same.sample_bind _ _ _).trans ((Same.sample_bind _ _ _).trans (.right _ fun b =>
    (Same.sample_bind _ _ _).trans ((Same.sample_pure _ _).trans ((Same.sample_pure _ _).trans (.sample_pure _ _))))))
theorem tail_ends (h : Taken m.2.2 id i) (d) : Ends (fun r => Taken r.2.2.2.2 id i)
    (tail id B v t m (fun e => mid₁ N g bad i os pair sent (.inr (.enter id e)) m) d) := by
  rw [tail]
  split
  · exact (Ends.map (E := fun r => Grows m.2.2 r.2.2.2) ((Ends.all (P := fun _ => True) _ fun _ => trivial).serve arg_grows (.refl _))
      fun _ q => q.2).bind fun _ q => h.grows q
  · exact h
theorem sims_join {K} {U : Set (Key Γ)} (hU : .pool id i ∈ U → Taken m.2.2 id i) : Sims N U (supplied N i K (.inr (.pool1 id S B)) >>= fun u =>
    (fun r => (r.1, r.2.1.1, r.2.2)) <$> top₀ g bad i os u pair sent k (.join id S B) (((v, t), 0), m))
    (top₁ N g bad i os pair sent k (.join id S B) ((v, t), m))
    fun r U' => U' = U ∨ Taken r.2.2.2.2 id i ∧ U' = insert (.pool id i) U := by
  refine .eqv (.trans (.of_eq (congrArg _ (funext fun u => join_fed v t m))) (.of_same ((calm_mid ..).comm _ _))) (.of_eq (join_direct v t m))
    (.step (calm_mid ..) (join_ends m) ?_)
  rintro ⟨_ | _, m'⟩ h
  · exact .eqv (.drop _ _) (.refl _) (.pure (.inl rfl))
  obtain ⟨new, took, hB, p, e⟩ := h rfl
  exact .eqv (values_real e hB) (.refl _) ((used (hides_pool N id i B.blocks B.K) (fun q => new (hU q)) calm_values (values_direct e hB)
    (.step _ (tail_ends took))).mono fun _ _ => .inr)

theorem matches_pool1 (id S B) : Matches N g bad i os run (.inr (.pool1 id S B)) := fun s a U hU => by
  obtain ⟨e₁, e₀⟩ := body_inner (N := N) (g := g) (bad := bad) (os := os) (run := run) (x := .inr (.pool1 id S B)) (s := s) rfl a
  by_cases c : s.1.2.1.pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S B.row
  swap
  · refine unused fun u => ?_
    rw [e₁, e₀, inner_easy]
    simp only [control, if_neg c]
    trivial
  let fin (r : Bool × (Vault Γ × P.draws.Store) × Rounds Γ × Low Γ) : (Said₂ Γ × State₂ Γ) × P.draws.Store × Low Γ :=
    ((if r.1 then .line ((r.2.2.1 id).elim 0 (·.own)) else .inner .refused, (s.1.1,
      if r.1 then { s.1.2.1 with pools := update s.1.2.1.pools id (some { set := S, order := B }) } else s.1.2.1, r.2.1.1), r.2.2.1),
      r.2.1.2, r.2.2.2)
  have d₁ : body₁ N g bad i os run (.inr (.pool1 id S B)) s a =
      fin <$> top₁ N g bad i os s.1.2.2.pair (fun _ => none) s.1.1 (.join id S B) ((s.1.2.2, a.1), s.2, a.2) := by
    simp only [e₁, inner₁, control, if_pos c, op, serve_seq, serve_call, _root_.map_bind]
    refine bind_congr ?_
    rintro ⟨_ | _, r⟩ <;> simp only [fin, Bool.false_eq_true, if_false, if_true, serve_pure, map_pure, reduceCtorEq] <;> rfl
  have d₀ (u : Supply N) : body₀ g bad i os u run (.inr (.pool1 id S B)) s a = fin <$> (fun r => (r.1, r.2.1.1, r.2.2)) <$>
      top₀ g bad i os u s.1.2.2.pair (fun _ => none) s.1.1 (.join id S B) (((s.1.2.2, a.1), 0), s.2, a.2) := by
    simp only [e₀, inner₀, control, if_pos c, op, serve_seq, serve_call, _root_.map_bind, Functor.map_map]
    refine bind_congr ?_
    rintro ⟨_ | _, r⟩ <;> simp only [fin, Bool.false_eq_true, if_false, if_true, serve_pure, map_pure, reduceCtorEq] <;> rfl
  simp only [d₀, d₁, ← _root_.map_bind]
  refine .map ((sims_join (K := sizes s) (m := (s.2, a.2)) (hU (.pool id i) · rfl)).mono ?_)
  rintro r U' (rfl | q)
  · exact fun _ => .inl
  · exact After.of (κ := .pool id i) rfl q

end Glaze.Game.Streams
