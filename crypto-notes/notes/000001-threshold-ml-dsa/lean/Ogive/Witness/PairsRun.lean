import Ogive.Witness.ThreeRun
/-! # Two pairs sign on the second place, after a place at which both missed -/
noncomputable section
namespace Ogive.Witness.Run4
open Classical Common Common.Hop Function Pairs
open Rime.Live.Sign (ev ev_bind ev_each ev_map ev_pure ev_ite ev_mem mem_unif any)
open Finset hiding image
open AllLive.Witness (Runs path_true)
open Shared.Games.Roster.Core.Wit
attribute [local irreducible] picks pick₀ mu₀ w₀ digest Ogive.commit Ogive.open takeBlock signature listed Rime.accept
variable {α : Type}

abbrev Γ : Setting := toy 4
def S : Pairs.Seats false Γ := ![0, 1, 2, 3]
def salt : Salt := any (unif Salt)
theorem ev_salt : ev zeros (sample (unif Salt) : Pairs.Code false Γ _) = salt := rfl
attribute [local irreducible] salt
theorem seated : Seated (.pairs false) S := by unfold Seated; decide
theorem inj : Injective S := by decide
def pool (p : Fin 4) (next : ℕ) (x : Option Key) : Pairs.Pool false Γ := ⟨S, p, 0, 2, next, ⟨x⟩⟩
def r : Ask (.pairs false) Γ := request 0 S 0 2
def atts : List Attempt := [att 0 0 0, att 0 0 1]
def kept : ℕ → Option Kept := update (update (fun _ => none) 0 (some ⟨0, false, true, att 0 0 0, pick₀⟩)) 1 (some ⟨0, true, true, att 0 0 1, pick₀⟩)
def l (c : Option Chain) : Listed After := ⟨0, mu₀, atts, 0, c⟩
def out : Bodies := (fun e => if e.val = 1 then 1 else 0, 0, 0)
def K₀ (p : Fin 4) : Pairs.Keeper false Γ := Keeper.empty.keep 0 (pool p 0 none)
def K₁ (p : Fin 4) : Pairs.Keeper false Γ := ((K₀ p).setPool 0 (pool p 2 none)).setBlock (0, 0) (some (.committed 2))
def K₂ (p : Fin 4) : Pairs.Keeper false Γ := ((K₁ p).setBlock (0, 0) (some (.opened 2 0 0 0))).setPool 0 (pool p 2 (some 0))
def K₃ (p : Fin 4) : Pairs.Keeper false Γ := ((K₂ p).setBlock (0, 0) none).release atts
def K₄ (p : Fin 4) : Pairs.Keeper false Γ := { (K₃ p).setList 0 (some (l none)) with free := fun x => if x ∈ r.places then none else (K₃ p).free x }
def K₅ (p : Fin 4) : Pairs.Keeper false Γ := (K₄ p).setList 0 (some (l (some ⟨0, 0, 0, 2, kept⟩)))
def K₆ (p : Fin 4) : Pairs.Keeper false Γ := ((K₅ p).setList 0 none).release (atts.drop 2)
theorem ev_commit' (p) : ev zeros (Pairs.commit 0 0 (S p) (K₀ p) 0 2) = (some (0, 0, 0), K₁ p) := by
  simp only [Pairs.commit, ev_bind, ev_commit (S p) (K₀ p) 0 2 (P := pool p 0 none) (by simp [K₀, Keeper.keep, Keeper.empty]) (by simp [pool]),
    Keeper.setBlock, Keeper.setPool, update_self]
  simp [pool, link, stream, low, keyed, K₁, Keeper.setBlock, Keeper.setPool]
theorem ev_open' (p) : ev zeros (Pairs.open 0 (S p) (K₁ p) 0 2 0 0 0) = (some 0, K₂ p) := by
  have h : (K₁ p).pools 0 = some (pool p 2 none) := by simp [K₁, Keeper.setPool, Keeper.setBlock]
  simp only [Pairs.open, h, Option.filter, pool]
  rw [if_pos (by simp), Option.elim_some, ev_map, ev_open _ _ _ 2 h (by simp [K₁, Keeper.setPool, Keeper.setBlock])]; rfl
theorem ev_take' (p) : ev zeros (takeBlock (K₂ p) 0 0 2 0) = (some (), K₃ p) := by
  have : (List.finRange 64).filter (·.val < 2) = [0, 1] := by decide
  rw [ev_take _ _ 2 (P := pool p 2 (some 0)) (by simp [K₂, Keeper.setPool]) (by simp [K₂, Keeper.setPool, Keeper.setBlock]), tries, this]; rfl
theorem pools₃ (p) : (K₃ p).pools 0 = some (pool p 2 (some 0)) := by simp [K₃, K₂, Keeper.release, Keeper.setBlock, Keeper.setPool]
theorem ev_list (p pk) : ev zeros (Pairs.list (K₃ p) pk r).run = some (0, 0, K₄ p) := by
  have c : #(univ.image S) = 4 := by rw [card_image_of_injective _ inj]; rfl
  have fr : r.places.mapM (K₃ p).free = some atts := by simp [r, request, K₃, Keeper.release, atts, att, List.range_succ]
  have new : (K₃ p).lists 0 = none := by simp [K₃, K₂, K₁, K₀, Keeper.release, Keeper.setBlock, Keeper.setPool, Keeper.keep, Keeper.empty]
  have pl : r.places.Nodup ∧ ∀ x ∈ r.places, ∃ P' ∈ (K₃ p).pools x.1, P'.S = S := by simp [r, request, List.range_succ, pools₃, pool]
  simp only [Pairs.list, Ogive.list, ev_oBind, ev_need, show r.pid = 0 from rfl, pools₃, Option.bind_some, ev_test, fr, ev_up, ev_digest, ev_H, low,
    new, if_true, ev_oPure, pool]
  rw [if_pos ⟨by decide, by decide, rfl, subset_rfl, c, rfl, rfl⟩, Option.bind_some, if_pos pl]
  simp [halfOf, stream, taken, low, keyed, K₄, l, show r.w = 0 from rfl]
theorem ev_tested (g j) : ev zeros (tested S 0 0 g (att 0 0 j) pick₀.c) = (decide (j ≠ 0), 0) := by
  have s : Rime.scaled 0 = 0 := by simp [Rime.scaled]; rfl
  have a : row.accept 0 pick₀.c 0 (coins j) = decide (j ≠ 0) := by
    unfold Row.accept Rime.accept
    simp only [s, Rime.cross, Rime.energy, Rime.dot, Prod.fst_zero, Prod.snd_zero, scale_zero, Pi.zero_apply, mul_zero, sum_const_zero, add_zero,
      zero_pow two_ne_zero, zero_add]
    by_cases h : j = 0
    · subst h; decide +kernel
    · rw [show coins j = fun _ _ => 0 from funext fun _ => funext fun _ => if_neg h, decide_eq_true h]; decide +kernel
  rw [tested, ev_bind, show ev zeros (nonce 0 (att 0 0 j).pid S (att 0 0 j).toss (att 0 0 j).j g : Pairs.Code false Γ _) = some 0 from rfl, ev_bind, ev_pure]
  exact Prod.ext a (by simp [scale_zero])
theorem ev_bodies (p how y l m out c flag z) (h : ev zeros (how y) = (flag, z)) : ev zeros (bodies 0 S p 0 0 how (y :: l) m 0 out c) =
    ev zeros (bodies 0 S p 0 0 how l (m + 1) 0 (fun e => if e.val = m then (if flag then 1 else 0) else out.1 e, fun e => if e.val = m then 0 else out.2.1 e, out.2.2)
      { c with ch := 0, kept := update c.kept y.1 (some ⟨0, flag, true, y.2.1, y.2.2⟩) }) := by
  rw [bodies, ev_bind, h]
  cases flag <;> simp [low]
theorem ev_flags (p) : ev zeros (flags 0 0 0 (K₄ p) 0 0 2 (some 0)) = (some (some 0, out), K₅ p) := by
  have hl : (K₄ p).lists 0 = some (l none) := by simp [K₄, Keeper.setList]
  have hp : (K₄ p).pools 0 = some (pool p 2 (some 0)) := by simp [K₄, Keeper.setList, pools₃]
  have h0 (g) : ev zeros (coinOf 0 S 0 g) = 0 := by
    have z (q : Fin 4) : ev zeros (if (Form.pairs false).Holds q g then halfOf 0 S 0 g q else pure 0) = 0 := by split <;> rfl
    simp only [coinOf, halves, both, ev_bind, ev_map, ev_each, z, sum_const_zero, ev_pure, ev_H, low, add_zero]
  have he : ev zeros (enter 0 S p 0 0 none (some 0)).run = some (some 0, ⟨0, 0, 0, 0, fun _ => none⟩) := by
    simp only [enter, ev_oBind, ev_up, ev_test, Option.bind_some, h0, Pi.zero_apply, if_true]; rfl
  have pk : ev zeros (picks (f := .pairs false) (Γ := Γ) 0 0 0 (l none) 0 0 2) = [(0, att 0 0 0, pick₀), (1, att 0 0 1, pick₀)] :=
    ev_picks _ _ _ _ 2 _ (fun m hm => by interval_cases m <;> rfl) fun _ => rfl
  simp only [flags, ev_orElse, ev_oBind, ev_need, hl, Option.bind_some, show (l none).pid = 0 from rfl, hp, ev_test, show (l none).more.chain = none from rfl,
    show (l none).more.w = 0 from rfl, pool, Option.getD_some, he, ev_up]
  rw [if_pos (by simp [l, atts]), Option.bind_some]
  simp only [ev_bind, pk, filled, if_true, ev_pure, Option.elim_some]
  rw [ev_bodies _ _ _ _ _ _ _ _ _ (ev_tested _ 0), ev_bodies _ _ _ _ _ _ _ _ _ (ev_tested _ 1), bodies, ev_pure]
  refine Prod.ext (congrArg (fun x => some (some 0, x)) (Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_) (funext fun e => ?_)))) ?_ <;>
    simp [out, K₅, l, kept]
theorem ev_call' (p) : ev zeros (Pairs.call 0 0 (K₅ p) 0 1 0) = (some (some 0), K₆ p) := by
  have hl : (K₅ p).lists 0 = some (l (some ⟨0, 0, 0, 2, kept⟩)) := by simp [K₅, Keeper.setList]
  have hp : (K₅ p).pools 0 = some (pool p 2 (some 0)) := by simp [K₅, K₄, Keeper.setList, pools₃]
  have z : partOf p 0 = 0 := by funext e; simp [partOf, half]
  simp [Pairs.call, hl, hp, l, kept, pool, ev_tested, z, K₆]

attribute [local irreducible] Pairs.commit Pairs.open Pairs.list flags Pairs.call
abbrev Whole := (Rho × Mat) × Option Pair × State false Γ
def host : (x : Ora (.pairs false) Γ ⊕ Move false Γ) → Whole → Pairs.Code false Γ (Reply false Γ x × Whole)
  | .inl z, σ => (·, σ) <$> z.answer
  | .inr m, (a, x, σ) => (fun r => (r.1, a, x, r.2)) <$> answer a x m σ
/-- The runs of Toss, the attempts and the log. -/
abbrev Rest := List (Option (Tossed false Γ)) × Finset (Hash × ℕ) × List (Entry (.pairs false) Γ)
def stt (ks : Fin 5 → Pairs.Keeper false Γ) (x : Rest) : State false Γ := ⟨true, some 0, x.1, x.2.1, ks, x.2.2⟩
abbrev at' (ks : Fin 5 → Pairs.Keeper false Γ) (x : Rest) : Whole := (0, some 0, stt ks x)
def mix (k : ℕ) (A B : Fin 4 → Pairs.Keeper false Γ) (i : Fin 5) : Pairs.Keeper false Γ :=
  if h : i.val < 4 then if i.val < k then B ⟨i, h⟩ else A ⟨i, h⟩ else .empty
theorem runs_send {m : Move false Γ} {σ : State false Γ} {y t} (e : ev zeros (answer 0 (some 0) m σ) = (y, t)) :
    Runs zeros host (send m) (0, some 0, σ) (y, 0, some 0, t) := .call ((ev_map ..).trans (congrArg (fun r => (r.1, 0, some 0, r.2)) e))
theorem round {P : Fin 4 → Moves (.pairs false) Γ Move.Reply α} {a : Fin 4 → α} (A B C) (L : ℕ → Rest)
    (h : ∀ p ks, ks (S p) = A p → Runs zeros host (P p) (at' ks (L p)) (a p, at' (update ks (S p) (B p)) (L (p + 1)))) :
    Runs zeros host (each 4 P) (at' (mix 0 A B) (L 0)) (a, at' (mix 0 B C) (L 4)) := by
  rw [show mix 0 B C = mix 4 A B from funext fun i => by by_cases h : i.val < 4 <;> simp [mix, h]]
  refine .each (fun k => at' (mix k A B) (L k)) fun p => ?_
  have := h p (mix p A B) (by fin_cases p <;> rfl)
  rwa [show update (mix p A B) (S p) (B p) = mix (p + 1) A B from funext fun i => by fin_cases p <;> fin_cases i <;> rfl] at this
theorem at_step (m : Move false Γ) {ks x} {p : Fin 4} {y k A} (step : Pairs.Keeper false Γ → Pairs.Code false Γ (m.Reply × Pairs.Keeper false Γ))
    (e : answer 0 (some 0) m (stt ks x) = (stt ks x).at (S p) step) (e' : ks (S p) = A) (h : ev zeros (step A) = (y, k)) :
    Runs zeros host (send m) (at' ks x) (y, at' (update ks (S p) k) x) :=
  runs_send (by rw [e, State.at, ev_map, show (stt ks x).keepers = ks from rfl, e', h]; simp only [stt])
theorem vector_zero : vector 0 0 = 0 := by simp [vector, image_zero']
def tossed (k : ℕ) : List (Option (Tossed false Γ)) := ((List.finRange 4).take k).map fun p => some ⟨S, p, 2, salt⟩
def used (k : ℕ) : List (Option (Tossed false Γ)) := (List.finRange 4).map fun p => if p.val < k then none else some ⟨S, p, 2, salt⟩
def logOf (k : ℕ) : List (Entry (.pairs false) Γ) := (((List.finRange 4).take k).map fun p => ⟨S p, 0, r⟩).reverse
abbrev last : Rest := (used 4, block 0 0 2, logOf 4)
set_option maxHeartbeats 1000000 in
theorem run_all : Runs zeros host (pairs S 2 1 0) (0, some 0, .start) (([], sig₀), at' (mix 0 K₆ K₆) last) := by
  have c : row.Checked 0 := by
    have s : Rime.scaled 0 = 0 := by simp [Rime.scaled]; rfl
    unfold Row.Checked; rw [s]; exact Rime.Live.keyCheck_zero _ _ _ _ (by decide)
  have z : update (fun _ : Fin 2 => (0 : Pair)) (hidden Γ) 0 = 0 := update_eq_self ..
  let E : Fin 4 → Pairs.Keeper false Γ := fun _ => .empty
  have s1 : Runs zeros host (send (.deal 0)) (0, some 0, .start) (some 0, at' (mix 0 E E) (tossed 0, ∅, [])) := runs_send (by
    rw [show mix 0 E E = fun _ => .empty from funext fun i => by fin_cases i <;> rfl]
    simp [answer, State.start, Option.filter, z, c, image_zero', stt, tossed]; rfl)
  refine s1.bind ?_
  refine .bind (round (a := fun _ => salt) _ E K₀ (fun k => (tossed k, ∅, [])) fun p ks e => .map (·.getD 0) (a := some salt) (runs_send ?_)) ?_
  · have h : (stt ks (tossed p, ∅, [])).key.isSome ∧ S p ≠ Γ.u ∧ Seated _ S ∧ 1 ≤ 2 ∧ 2 ≤ 4096 ∧ ∃ q, S q = S p :=
      ⟨rfl, by fin_cases p <;> decide, seated, by decide, by decide, p, rfl⟩
    have e2 : h.2.2.2.2.2.choose = p := inj h.2.2.2.2.2.choose_spec
    rw [show E p = ks (S p) from e.symm, update_eq_self]
    rw [answer, toss, dif_pos h, e2, ev_map, ev_salt, show tossed (p + 1) = tossed p ++ [some ⟨S, p, 2, salt⟩] from by fin_cases p <;> rfl]; rfl
  refine .bind (round (a := fun _ => ()) _ K₀ K₁ (fun k => (used k, ∅, [])) fun p ks e => runs_send ?_) ?_
  · have g : (used p)[p.val]?.join = some ⟨S, p, 2, salt⟩ := by fin_cases p <;> rfl
    have s : (used p).set p none = used (p + 1) := by fin_cases p <;> rfl
    simp only [answer, keep, stt, g, s, Option.filter, decide_true, if_true, Option.elim_some, State.at, ev_map, ev_H, low, e, K₀, pool, E]
  refine .bind (runs_open (fun _ _ => rfl) _ _) ?_
  rw [show ev seen (H (f := .pairs false) (Γ := Γ) (.pool S 2 fun _ => salt)) = (0 : Hash) from rfl]
  simp only [Option.getD_some]
  refine .bind (round (a := fun _ => some (0, 0, 0)) _ K₁ K₂ (fun _ => (used 4, ∅, [])) fun p ks e =>
    at_step (.commit (S p) 0 0 2) (fun k => Pairs.commit 0 0 (S p) k 0 2) rfl e (ev_commit' p)) ?_
  simp only [Option.getD_some, Pi.zero_apply]
  erw [add_zero']
  refine .bind (round (a := fun _ => some 0) _ K₂ K₃ (fun k => (used 4, if k = 0 then ∅ else block 0 0 2, [])) fun p ks e =>
    runs_send (m := .open (S p) 0 0 2 0 0 0) ?_) ?_
  · have u : (if p.val = 0 then ∅ else block 0 0 2) ∪ block 0 0 2 = block (0 : Hash) 0 2 := by split <;> simp
    have n : #(block (0 : Hash) 0 2) ≤ Γ.Qa := card_image_le.trans (by decide)
    simp only [answer, stt, u, if_pos n, State.at, ev_map, e]
    erw [ev_open' p]; simp
  simp only [Option.getD_some, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, sum_const_zero, add_zero]
  refine .bind (round (a := fun _ => some ()) _ K₃ K₄ (fun _ => (used 4, block 0 0 2, [])) fun p ks e =>
    at_step (.take (S p) 0 0 2 0) (fun k => takeBlock k 0 0 2 0) rfl e (ev_take' p)) ?_
  refine .bind (runs_open (fun _ _ => rfl) _ _) ?_
  erw [ev_listed]
  dsimp only
  refine .bind (round (a := fun _ => some 0) _ K₄ K₅ (fun k => (used 4, block 0 0 2, logOf k)) fun p ks e => runs_send (m := .list (S p) r) ?_) ?_
  · simp only [answer, ev_orElse, ev_oBind, ev_need, stt, Option.bind_some, e]
    erw [ev_list]; fin_cases p <;> rfl
  simp only [Option.getD_some, Prod.fst_zero, Prod.snd_zero, ite_self, sum_const_zero]
  refine .bind (round (a := fun _ => some (some 0, out)) _ K₅ K₆ (fun _ => last) fun p ks e => by
    erw [show (fun g : Fin 2 => ∑ p : Fin 4, if groupOf p = g then (0 : Key) else 0) = 0 from funext fun _ => by simp]
    exact at_step (.flags (S p) 0 0 2 (some 0)) (fun k => flags 0 (vector 0 0) 0 k 0 0 2 (some 0)) rfl e (vector_zero ▸ ev_flags p)) ?_
  refine .bind (runs_open (fun _ _ => rfl) _ _) (.bind (runs_open (fun _ _ => rfl) _ _) ?_)
  erw [ev_picks _ _ _ _ 2 (att 0 0) (fun m hm => by interval_cases m <;> rfl) fun _ => rfl]
  refine .bind (.each (a := 0) (fun _ => _) fun g => runs_open (fun _ _ => rfl) _ _) ?_
  refine .bind (a := (0, true)) (.bind (.bind (.each (a := fun _ => (0, 0)) (fun _ => _) fun p => runs_open (fun _ _ => rfl) _ _)
    (.bind (.each (a := 0) (fun _ => _) fun g => runs_open (fun _ _ => rfl) _ _) (.pure' (by simp)))) .pure) ?_
  refine .bind (.each (a := fun _ => (1, 0)) (fun _ => _) fun p => runs_open (fun _ _ => rfl) _ _) ?_
  refine .bind (round (a := fun _ => some 0) _ K₆ K₆ (fun _ => last) fun p ks e => .bind (runs_open (fun _ _ => rfl) _ _) (.map _
    (at_step (.call (S p) 0 1 0) (fun k => Pairs.call 0 0 k 0 1 0) rfl e (ev_call' p)))) ?_
  rw [if_pos (by simp), show (Form.pairs false).add (fun _ : Fin 4 => (some (0 : Resp)).getD 0) = 0 from by simp [Form.add]]
  have := runs_open (h := host) (fun _ _ => rfl) (signature 0 0 [] 0 0 (1, att 0 0 1, pick₀) 0) (at' (mix 0 K₆ K₆) last)
  rw [ev_signature _ _ _ _ _ rfl] at this
  exact this
def opening : Pairs.Code false Γ ((Rho × Mat) × Whole) := do
  let a ← sample (unif (Rho × Mat)); let x ← sample Γ.D.piece; pure (a, a, x, (State.start : State false Γ))
def closing (o : Forgery) (s : Whole) : Pairs.Code false Γ Bool := s.2.2.key.elim (pure false) fun k => wins Signed (.of s.1 (vector s.1.2 k)) s.2.2.log o
theorem game_eq : game Signed = .on Ora.law opening host closing := by
  unfold game; congr 1; funext x s; rcases x with z | x <;> rfl
theorem played : 0 < (game Signed).chance (pairs S 2 1) := by
  rw [game_eq]
  refine chance_pos zeros_mem ⟨(0, 0, some 0, .start), _, ⟨_, mem_unif _, _, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩,
    path_iff.2 (run_all ▸ ev_mem zeros _), path_true ?_⟩
  simp only [closing, stt, Option.elim_some, Prod.snd_zero, vector_zero]
  exact signed₀ fun u => u ⟨⟨S 0, 0, r⟩, by simp [logOf, List.finRange_succ], rfl, fun l _ =>
    List.mem_reverse.2 (List.mem_map.2 ⟨l, by fin_cases l <;> decide, rfl⟩)⟩
end Ogive.Witness.Run4
theorem Ogive.Witness.played : Ogive.Witness.Played :=
  ⟨⟨_, _, Ogive.Witness.Run3.played⟩, _, _, Ogive.Witness.Run4.played⟩
