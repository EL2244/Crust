import Refine.Stateless.Witness.Others
import Refine.Stateless.Proof.Forger.Top
import Refine.Stateless.Proof.Evaluates
/-! # Controls for the reduction to the MAC: a MAC of zeros is forged, and a MAC of ones is not forged by zeros -/
noncomputable section
namespace Refine.Stateless.Witness
open Code Common _root_.Stateless _root_.Stateless.Sessions Aeneas Aeneas.Std Rust Classical Function
open Refine.Nunatak.Code (Holder LinkAsk holder macWins macGame prfAdvantage teller pr_zero leaves_mono)
open Refine.Stateless.Code.Forger

def zs : Bytes := List.replicate 32 0
def loneAt (F : Sessions.Pieces) (m : Move) : Adversary Unit :=
  ⟨Unit, fun _ => .pure (⟨0, F, 0⟩, 0, ()), fun _ _ => .ask m fun _ => .ret ()⟩
/-- A move that offers a cookie of zeros on a rounding that nobody reported. -/
def loneMove (g : Vec 5 (ZMod 8)) : Move := attemptOn [0, 0] ((Told.rounding 0 g).bytes ++ 0 :: zs) ((Told.rounding 0 g).bytes ++ 0 :: zs)
/-- A move that offers party 3 two directed MACs of zeros on such a rounding. -/
def pairMove (g : Vec 5 (ZMod 8)) : Move :=
  let rq := slice (thirdBytes [0, 0] ((Told.rounding 0 g).bytes ++ 1 :: (zs ++ zs))); .attempts rq rq 0
/-- The adversary with the first move alone. -/
def lone (F : Sessions.Pieces) (g : Vec 5 (ZMod 8)) : Adversary Unit := loneAt F (loneMove g)
/-- Under the MAC of zeros, the forger of the adversary of Skips wins if ExpandA ends, and so does its test of the MAC as a PRF,
apart from one guess. -/
def LoudMac : Prop := Words64 → ∀ (F) (M : Names) (J : Party), M.Ok → M.mac = (fun _ _ _ _ => 0) → J ≠ 1 → J ≠ 2 →
  world.Pr (Expands <$> sample (unif Rho)) ≤ macWins M.mac (macForger J M (skipping F)) ∧
  world.Pr (Expands <$> sample (unif Rho)) - 1 / 2 ^ 256 ≤ prfAdvantage M.mac (teller 1 (macForger J M (skipping F)))
/-- Under the MAC of zeros, the forger on a cookie of zeros wins surely, and so does its test of the MAC as a PRF, apart from
one guess. -/
def LoneMac : Prop := ∀ (M : Names) (J : Party) (F g), M.mac = (fun _ _ _ _ => 0) →
  macWins M.mac (macForger J M (lone F g)) = 1 ∧ 1 - 1 / 2 ^ 256 ≤ prfAdvantage M.mac (teller 1 (macForger J M (lone F g)))
/-- Under the MAC of ones, the same forger guesses zeros under a key that it opened, never wins, and no forgery is noted. -/
def QuietMac : Prop := ∀ (M : Names) (J : Party) (F g), M.mac = (fun _ _ _ _ => 1) →
  (∀ a t, ∃ p : Point, p.1 ∈ heldNames J ∧ guess J M a t ⟨[], 0, [], false⟩ (loneMove g) = some (p, zs)) ∧
  macWins M.mac (macForger J M (lone F g)) = 0 ∧ forgery J M (lone F g) ≤ 0
/-- On two directed MACs of zeros, with party 0 corrupt, the forger guesses the first. It wins surely under the MAC of zeros,
where a forgery is noted if ExpandA ends, and never under the MAC of ones. -/
def LoudPair : Prop := ∀ (M : Names) (F g),
  (∀ a t, guess 0 M a t ⟨[], 0, [], false⟩ (pairMove g) = some (macAt M 1 3 (muAt a t (third [0, 0])) (.rounding 0 g), zs)) ∧
  (M.mac = (fun _ _ _ _ => 0) → macWins M.mac (macForger 0 M (loneAt F (pairMove g))) = 1 ∧
    world.Pr (Expands <$> sample (unif Rho)) ≤ forgery 0 M (loneAt F (pairMove g))) ∧
  (M.mac = (fun _ _ _ _ => 1) → macWins M.mac (macForger 0 M (loneAt F (pairMove g))) = 0)

theorem skip_calls (F) (x U) : ((skipping F).rest x U).Calls Move.isStep 1 ∧ ((skipping F).rest x U).Calls Move.isAttempts 1 := by
  constructor <;> simp [skipping, skipper, Prog.Calls, Move.isStep, Move.isAttempts, skipTo]
theorem loudMac (s : SecurePrf) : LoudMac := fun W F M J hM z a b => by
  obtain ⟨C⟩ := outside.1
  have h := (s W C M J (skipping F) 0 1 1 6 hM (fun x U => (skip_calls F x U).1) (fun x U => (skip_calls F x U).2) le_rfl).1
  have l := loud F M J z a b
  simp only [Nat.cast_one] at h
  exact ⟨l.trans (forged M J _ _).1, by linarith⟩
def bad : LinkAsk → Bool | .test _ _ _ y => decide (y ≠ zs) | _ => false
theorem quiet {α : Type} (P : Asking α) (h : P.Calls bad 0) (S : Holder) (w : S.won = false) :
    Leaves (·.2.won = false) (P.serve (holder fun _ _ _ _ => 1) S) := by
  induction P generalizing S with
  | ret x => exact w
  | draw l f ih => exact fun b => ih b (h b) S w
  | ask x f ih =>
    cases x with
    | fresh id => exact fun b => ih _ (h.2 _) _ (by split <;> exact w)
    | tag id label data => exact ih _ (h.2 _) _ w
    | test id label data y =>
      have e : y = zs := by have := h.1; simpa [bad] using this
      subst e
      have n : ¬ S.mac (fun _ _ _ _ => 1) id label data = some zs := by
        unfold Holder.mac
        cases S.keys.lookup id with
        | none => simp
        | some k => simp only [Option.map_some, Option.some.injEq]; decide
      have h2 := h.2
      simp only [bad, ne_eq, not_true, decide_false, Bool.toNat_false, Nat.sub_zero] at h2
      exact ih _ (h2 _) _ (by simp [w, n])
set_option synthInstance.maxSize 2048 in
theorem gen_calls (M : Names) (J : Party) {β : Type} (A : Adversary β) (o : LinkAsk → Bool) (hf : ∀ x, o (.fresh x) = false)
    (hA : ∀ x U a t n pair h, ((A.rest x U).serve (asking J M a t n pair h) (⟨[], 0, [], false⟩, ⟨∅, ∅, ∅⟩)).Calls o 0) :
    (macForger J M A).Calls o 0 := by
  refine .sample_bind fun rho => .sample_bind fun s => .sample_bind fun ⟨n, pair, x⟩ => ?_
  refine Prog.Calls.bind_le (a := 0) (b := 0) ((fresh_calls o (c := 0) (fun x => by rw [hf]; exact le_rfl) (heldNames J)).mono (by omega))
      (fun _ => .sample_bind fun own => .sample_bind fun κ => ?_) le_rfl
  exact (hA _ _ _ _ _ _ _).bind (b := 0) fun _ => .pure _ _
theorem guess_z (M : Names) (J : Party) (a t g) : ∀ y ∈ guess J M a t ⟨[], 0, [], false⟩
    (attemptOn [0, 0] ((Told.rounding 0 g).bytes ++ 0 :: zs) ((Told.rounding 0 g).bytes ++ 0 :: zs)), y.2 = zs := by
  intro y hy
  have l : zs.length = 32 := by simp [zs]
  simp only [guess, attemptOn, started_one (msg := [0, 0]) (by simp) g l, Option.bind_some, List.findSome?_cons, List.findSome?_nil, tried,
    List.not_mem_nil, if_false] at hy
  split at hy <;> split at hy <;> simp at hy <;> (subst hy; rfl)
theorem one_move {σ : Type} {h : (x : Move) → σ → Asking (x.Reply × σ)} {m u} (hc : (h m u).Calls bad 0) :
    ((Prog.ask m fun _ => .ret () : Prog Move Move.Reply Unit).serve h u).Calls bad 0 :=
  Prog.Calls.bind (a := 0) (b := 0) hc fun _ => trivial
theorem bad_z (x y z w : Bytes) (e : w = zs) : (bad (.test x y z w)).toNat ≤ 0 := by subst e; simp [bad]
theorem loneAt_calls (M : Names) (J : Party) (F) (m : Move) (hm : ∀ a t, ∀ y ∈ guess J M a t ⟨[], 0, [], false⟩ m, y.2 = zs) :
    (macForger J M (loneAt F m)).Calls bad 0 :=
  gen_calls M J (loneAt F m) bad (fun _ => rfl) fun _ _ a t n pair h => one_move (h := asking J M a t n pair h) (m := m)
    (asking_calls (o := bad) (fun _ _ _ => rfl) t h m _ (c := 0) fun y hy => bad_z _ _ _ _ (hm a t y hy))
theorem lone_calls (M : Names) (J : Party) (F g) : (macForger J M (lone F g)).Calls bad 0 := by
  rw [lone]; exact loneAt_calls M J F _ fun a t => guess_z M J a t g
theorem never_wins (M : Names) (J : Party) (A : Adversary Unit) (h : M.mac = fun _ _ _ _ => 1) (c : (macForger J M A).Calls bad 0) :
    macWins M.mac (macForger J M A) = 0 := by
  rw [macWins, macGame, Functor.map_map, h]
  exact pr_zero (leaves_mono (quiet _ c _ rfl) fun r x => by simp [x])
theorem tried_any (M : Names) (mu msg) (f : Told) (c c' : Bytes) :
    tried 0 M [] mu (third msg) 3 ⟨f, .inr (c, c')⟩ = some (macAt M 1 3 mu f, c) := by simp [tried, third, Listing.others]
theorem fresh_leaves {α : Type} (mac) (l : List Bytes) (P : Asking α) (E : α × Holder → Prop) (S : Holder)
    (h : ∀ S' : Holder, S'.tagged = S.tagged → (∀ id, id ∈ l ∨ (S.keys.lookup id).isSome → (S'.keys.lookup id).isSome) →
      Leaves E (P.serve (holder mac) S')) :
    Leaves E (((l.forM fun id => call (R := LinkAsk.Reply) (.fresh id)) >>= fun _ => P).serve (holder mac) S) := by
  induction l generalizing S with
  | nil => exact h S rfl (by simp)
  | cons i l ih =>
    intro b
    refine ih (if (S.keys.lookup i).isSome then S else { S with keys := (i, b) :: S.keys }) fun S' t k => h S' (t.trans (by split <;> rfl)) fun id hid => k id ?_
    by_cases e : id = i
    · subst e; right; split
      · assumption
      · simp
    · rcases hid with c | c
      · exact .inl ((List.mem_cons.1 c).resolve_left e)
      · right; split
        · exact c
        · simpa [List.lookup_cons, beq_false_of_ne e] using c
theorem first_test {α : Type} (M : Names) (z : M.mac = fun _ _ _ _ => 0) (p : Point) (k : Bool → Asking α) (S : Holder)
    (hk : (S.keys.lookup p.1).isSome) (ht : S.tagged = []) :
    Leaves (·.2.won = true) ((Prog.ask (.test p.1 p.2.1 p.2.2 zs) k : Asking α).serve (holder M.mac) S) := by
  refine won_stays (M := M) (k _) ?_
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hk
  simp [Holder.mac, hy, ht, z, zs, List.ofFn_const]
theorem guess_some (M : Names) (J : Party) (a t g) : ∃ p : Point, p.1 ∈ heldNames J ∧ guess J M a t ⟨[], 0, [], false⟩
    (attemptOn [0, 0] ((Told.rounding 0 g).bytes ++ 0 :: zs) ((Told.rounding 0 g).bytes ++ 0 :: zs)) = some (p, zs) := by
  have l : zs.length = 32 := by simp [zs]
  simp only [guess, attemptOn, started_one (msg := [0, 0]) (by simp) g l, Option.bind_some, List.findSome?_cons, List.findSome?_nil, tried,
    List.not_mem_nil, if_false]
  have e1 : (once true [0, 0]).model.E₁ = 1 := rfl
  have e2 : (once true [0, 0]).model.E₂ = 2 := rfl
  rw [e1, e2]
  by_cases c : (1 : Party) = J
  · subst c; exact ⟨_, (by decide : cookieName 2 ∈ heldNames 1), rfl⟩
  · rw [if_neg c]; exact ⟨_, (by revert J; decide : cookieName 1 ∈ heldNames J), rfl⟩
theorem asking_first (M : Names) (J : Party) (a t n pair h m u p y) (hg : guess J M a t u.1 m = some (p, y)) :
    ∃ k, asking J M a t n pair h m u = .ask (.test p.1 p.2.1 p.2.2 y) k := by
  unfold asking; dsimp only; rw [hg]; exact ⟨_, rfl⟩
def Opens {α : Type} (l : List Bytes) (X : Asking α) : Prop := ∃ p : Point, p.1 ∈ l ∧ ∃ k, X = .ask (.test p.1 p.2.1 p.2.2 zs) k
theorem first_bind {α β : Type} (M : Names) (z : M.mac = fun _ _ _ _ => 0) {l} {X : Asking α} {f : α → Asking β} (h : Opens l X) (S : Holder)
    (hk : ∀ id ∈ l, (S.keys.lookup id).isSome) (ht : S.tagged = []) : Leaves (·.2.won = true) ((X >>= f).serve (holder M.mac) S) := by
  obtain ⟨p, hp, k, rfl⟩ := h
  exact first_test M z p _ S (hk _ hp) ht
set_option synthInstance.maxSize 2048 in
theorem gen_leaves (M : Names) (z : M.mac = fun _ _ _ _ => 0) (J : Party) {β : Type} (A : Adversary β)
    (hA : ∀ x U a t n pair h, Opens (heldNames J) ((A.rest x U).serve (asking J M a t n pair h) (⟨[], 0, [], false⟩, ⟨∅, ∅, ∅⟩))) :
    Leaves (·.2.won = true) ((macForger J M A).serve (holder M.mac) ⟨[], [], 0, false⟩) := by
  intro rho s ⟨n, pair, x⟩
  refine fresh_leaves _ (heldNames J) _ _ _ fun S t k => ?_
  intro own κ
  exact first_bind M z (hA _ _ _ _ _ _ _) S (fun id h => k id (.inl h)) t
theorem one_opens {σ : Type} {l} {h : (x : Move) → σ → Asking (x.Reply × σ)} {m u} (hc : Opens l (h m u)) :
    Opens l ((Prog.ask m fun _ => .ret () : Prog Move Move.Reply Unit).serve h u) := by
  obtain ⟨p, hp, k, e⟩ := hc
  refine ⟨p, hp, ?_⟩
  rw [Prog.serve, e]
  exact ⟨_, rfl⟩
theorem loneAt_leaves (M : Names) (z : M.mac = fun _ _ _ _ => 0) (J : Party) (F) (m : Move)
    (hm : ∀ a t, ∃ p : Point, p.1 ∈ heldNames J ∧ guess J M a t ⟨[], 0, [], false⟩ m = some (p, zs)) :
    Leaves (·.2.won = true) ((macForger J M (loneAt F m)).serve (holder M.mac) ⟨[], [], 0, false⟩) :=
  gen_leaves M z J (loneAt F m) fun _ _ a t n pair h => one_opens (h := asking J M a t n pair h) (m := m)
    (let ⟨p, hp, e⟩ := hm a t; ⟨p, hp, asking_first M J a t n pair h m _ p zs e⟩)
theorem pair_guess (M : Names) (a t g) : guess 0 M a t ⟨[], 0, [], false⟩ (pairMove g) =
    some (macAt M 1 3 (muAt a t (third [0, 0])) (.rounding 0 g), zs) := by
  have l : zs.length = 32 := by simp [zs]
  have s := started_third (msg := [0, 0]) (by simp) (by rw [List.length_append, rounding_length, List.length_cons, List.length_append, l]; norm_num) (pair_run g l l)
  simp only [guess, pairMove, s, Option.bind_some, List.findSome?_cons, List.findSome?_nil]
  have e1 : (third [0, 0]).model.E₁ = 3 := rfl
  rw [e1, if_neg (by decide), show ((3 : Party) : ℕ) = 3 from rfl, tried_any]
  rfl
theorem loneAt_wins (M : Names) (z : M.mac = fun _ _ _ _ => 0) (J : Party) (F) (m : Move)
    (hm : ∀ a t, ∃ p : Point, p.1 ∈ heldNames J ∧ guess J M a t ⟨[], 0, [], false⟩ m = some (p, zs)) :
    macWins M.mac (macForger J M (loneAt F m)) = 1 := by
  rw [macWins, macGame, Functor.map_map]
  exact (congrArg ENNReal.toReal (Refine.Nunatak.Code.odds_of_leaves (loneAt_leaves M z J F m hm))).trans rfl
theorem quietMac : QuietMac := fun M J F g h =>
  have z := never_wins M J _ h (lone_calls M J F g)
  ⟨fun a t => guess_some M J a t g, z, z ▸ (forged M J _ _).1⟩
theorem loneMac : LoneMac := fun M J F g z => by
  have w : macWins M.mac (macForger J M (lone F g)) = 1 := loneAt_wins M z J F _ fun a t => guess_some M J a t g
  have e := (forged M J _ (lone F g)).2.2 1 fun x U => by simp [lone, loneMove, loneAt, Prog.Calls, Move.isAttempts, attemptOn]
  have h := Refine.Nunatak.Code.guessed M.mac (macForger J M (lone F g)) 1
  have y : Refine.Nunatak.Wire.world.Pr ((1 < ·.tests) <$> macGame M.mac (macForger J M (lone F g))) = 0 := by
    rw [macGame, Functor.map_map]
    exact pr_zero (leaves_mono (tests_le _ _ e _) fun r x => by simpa using x)
  rw [y, add_zero, w] at h
  simp only [Nat.cast_one] at h
  exact ⟨w, by linarith⟩
theorem pair_forges {a s n key F κ} (M : Names) (named d g) (z : M.mac = fun _ _ _ _ => 0) :
    ∃ r, joint a s 0 n (seals M 0 named d) key F κ True (pairMove g) (⟨[], 0, [], false⟩, ⟨∅, ∅, ∅⟩) = pure r ∧ r.2.1.forged = true := by
  have l : zs.length = 32 := by simp [zs]
  have st := started_third (msg := [0, 0]) (by simp)
    (by rw [List.length_append, rounding_length, List.length_cons, List.length_append, l]; norm_num) (pair_run g l l)
  have loud : Code.Forges 0 (seals M 0 named d) ⟨[], 0, [], false⟩ (muAt a (image a.2 s) (third [0, 0])) (third [0, 0]) 3
      [⟨.rounding 0 g, .inr (zs, zs)⟩] :=
    ⟨fun y hy => by
      rw [List.mem_singleton.1 hy]
      simp [Seals.Holds, third, Listing.others, Seals.directed, seals, z, List.ofFn_const, zs],
    _, .head _, 1, by simp [third, Listing.others], by decide, by simp⟩
  have x := takes_loud (key := key) (F := F) (κ := κ) (b := (⟨∅, ∅, ∅⟩ : Book)) loud
  obtain ⟨r, e, f⟩ : ∃ r, semB a s 0 key F κ (answer a (image a.2 s) 0 n (seals M 0 named d) (pairMove g)) ⟨[], 0, [], false⟩ ⟨∅, ∅, ∅⟩ =
      pure r ∧ r.1.2.forged = true := by
    rw [pairMove, relay_started st st (third_valid _) (by decide) (by decide), semB]
    generalize Seals.needed _ _ _ _ _ = v at x
    cases v with
    | error w => exact ⟨_, sem_bind_error _ _ _ x, rfl⟩
    | ok w =>
      erw [sem_bind_ok _ _ _ x]
      exact (Ret.out (.bind (ret_takes ..) fun _ => (Ret.need _ (.ask _)).bind fun _ =>
        (Ret.modify (by exact fun _ h => h)).bind fun _ => .pure _) _ _).imp fun _ y => ⟨y.1, y.2 rfl⟩
  exact ⟨_, joint_alive trivial _ (_, _) e, f⟩
set_option synthInstance.maxSize 2048 in
theorem pair_noted (M : Names) (F g) (z : M.mac = fun _ _ _ _ => 0) :
    world.Pr (Expands <$> sample (unif Rho)) ≤ forgery 0 M (loneAt F (pairMove g)) := by
  rw [forgery, chance_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [fullRun, matrix_eq, bind_map_left, _root_.map_bind, law_seq, ← bind_pure_comp, law_seq]
  refine mean_mono _ fun rho _ => ?_
  by_cases ex : Expands rho
  swap
  · rw [Env.law_pure, eq_false ex]; simp
  refine (PMF.coe_le_one _ _).trans (Always.one ?_)
  intro s _ y hy
  obtain ⟨_, h1, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h1
  obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  intro own _ k _
  show Always _ (_ <$> Prog.serve _ _ _)
  dsimp only [Code.through, loneAt]
  simp only [eq_true ex]
  rw [serve_serve_pair]
  obtain ⟨r, e, f⟩ := pair_forges (a := (rho, expand rho)) (s := s) (n := ⟨0, F, 0⟩)
    (key := update (0 : Party → KeyPiece) 0 ((modq s.1, modq s.2) - ∑ j ∈ Finset.univ.erase 0, (0 : Party → KeyPiece) j))
    (F := fun l ν => (update (F l ν).1 0 (own l ν).1, fun i => update ((F l ν).2 i) 0 ((own l ν).2 i)))
    (κ := update (0 : Party → Party → TagKey) 0 k) M 0 d g z
  erw [ask_step _ _ _ e]
  exact f
theorem loudPair : LoudPair := fun M F g => ⟨fun a t => pair_guess M a t g,
  fun z => ⟨loneAt_wins M z 0 F _ fun a t => ⟨_, (by decide : pairName 1 3 ∈ heldNames 0), pair_guess M a t g⟩, pair_noted M F g z⟩,
  fun o => never_wins M 0 _ o (loneAt_calls M 0 F _ fun a t y hy => by rw [pair_guess] at hy; cases hy; rfl)⟩

end Refine.Stateless.Witness
