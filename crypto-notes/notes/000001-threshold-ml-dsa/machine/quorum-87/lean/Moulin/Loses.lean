import Moulin.QStmt
import Moulin.Clock
import Moulin.Fits
import Moulin.Hits
import Moulin.JStepLen
import Oracle.Valid
import Oracle.Octets
import Model.PF2.Top
/-! Control: a machine that runs the program, but whose key generation reports a key that all can sign under, loses the game on forgery with
chance 1 on each message that is not empty, with no fault. No theorem on security uses it. -/
namespace Threshold.Moulin.Control
open Skel Skel.Dist Lang Orc Classical
open E2E (Y bytesOf)
open Sig.Encode

/-- The key with t_1 = 0, and the end of a signature with z = 0 and no hint. -/
def zeroKey : Bytes := .replicate 2592 0
def zeroTail : Bytes := (List.replicate 896 [0, 0, 8, 0, 128]).flatten ++ .replicate 83 0
def zeroHead (M : Bytes) : Orc Bytes :=
  (hash .shake256 zeroKey 64).bind fun tr => (hash .shake256 (tr ++ M) 64).bind fun μ => hash .shake256 (μ ++ w1Encode fun _ _ => 0) 64

theorem poly_zero {f : Nat → Int} (h : ∀ j, j < 256 → f j = 0) (j : Nat) : (Fips.poly f)[j]! = 0 := by
  unfold Fips.poly
  by_cases c : j < 256
  · rw [getElem!_pos _ _ (by simpa using c), Array.getElem_ofFn, h j c]; rfl
  · rw [getElem!_neg _ _ (by simpa using c)]; rfl
theorem fold_zero {g : Array Int → Nat → Array Int} (h : ∀ w n, (∀ j : Nat, w[j]! = 0) → ∀ j : Nat, (g w n)[j]! = 0) :
    ∀ (l : List Nat) (w : Array Int), (∀ j : Nat, w[j]! = 0) → ∀ j : Nat, (l.foldl g w)[j]! = 0
  | [], _, z => z
  | n :: l, w, z => fold_zero h l _ (h w n z)
theorem ntt_zero {w : Array Int} (z : ∀ j : Nat, w[j]! = 0) (j : Nat) : (Fips.ntt w)[j]! = 0 :=
  fold_zero (fun w n z => poly_zero fun j _ => by simp only [z]; split <;> simp) _ w z j
theorem nttInv_zero {w : Array Int} (z : ∀ j : Nat, w[j]! = 0) (j : Nat) : (Fips.nttInv w)[j]! = 0 := by
  unfold Fips.nttInv
  refine poly_zero (fun j _ => ?_) j
  rw [fold_zero (fun w n z => poly_zero fun j _ => by simp only [z]; split <;> simp) _ w z j, Int.mul_zero]
theorem map_zero {f : Nat → Array Int} {n : Nat} (h : ∀ r, r < n → ∀ j : Nat, (f r)[j]! = 0) (r j : Nat) : (((List.range n).map f)[r]!)[j]! = 0 := by
  by_cases c : r < n
  · rw [getElem!_pos ((List.range n).map f) r (by simpa using c), List.getElem_map, List.getElem_range, h r c]
  · rw [getElem!_neg ((List.range n).map f) r (by simpa using c)]; rfl
theorem bits_zero : ∀ {l : List Nat}, (∀ x ∈ l, x = 0) → bitsToInt l = 0
  | [], _ => rfl
  | a :: l, h => by rw [bitsToInt, h a (by simp), bits_zero fun x m => h x (by simp [m])]
theorem unpack_zero {v : Bytes} (h : ∀ x ∈ v, x = 0) (c j : Nat) : simpleBitUnpack c v j = 0 := bits_zero fun x m => by
  obtain ⟨b, hb, k⟩ := List.mem_flatMap.1 (List.mem_of_mem_drop (List.mem_of_mem_take m))
  rw [h b hb] at k
  simpa [intToBits] using k
theorem hint_zero : Standards.Fips204.HintBitUnpack (OnLists.fit _ (.replicate 83 0)) = some (OnLists.rows _ fun _ _ => false) := by
  decide +kernel
theorem tail_z : ∀ s, s < 7 → ∀ j, j < 256 → bitUnpack 20 524288 ((zeroTail.drop (s * 640)).take 640) j = 0 := by
  have a : ∀ s, s < 7 → (zeroTail.drop (s * 640)).take 640 = (List.replicate 128 [0, 0, 8, 0, 128]).flatten := by decide +kernel
  have b : ∀ j, j < 256 → bitUnpack 20 524288 (List.replicate 128 [0, 0, 8, 0, 128]).flatten j = 0 := by decide +kernel
  exact fun s hs j hj => by rw [a s hs, b j hj]
attribute [local irreducible] Fips.expandA rowsOf in
/-- All can sign a message that is not empty under this key: the verifier accepts, or one of its streams runs out. -/
theorem verify_zero (O : Oracle) (M ct : Bytes) (hM : M ≠ []) (h : Gives O (zeroHead M) ct) :
    ∃ v, Gives O (Fips.verify zeroKey M (ct ++ zeroTail)) v ∧ v ≠ some false := by
  have e := h.unique ((hash_gives O ..).bind ((hash_gives O ..).bind (hash_gives O ..)))
  have l : ct.length = 64 := by rw [e, length_stream]
  have d : (ct ++ zeroTail).drop 64 = zeroTail := List.drop_left' l
  have c : sigC (ct ++ zeroTail) = ct := by
    rw [sigC_take (by rw [List.length_append]; omega) (by rw [List.take_left' l, e]; exact stream_lt _ _ _ _), List.take_left' l]
  have z : ∀ s, s < 7 → ∀ j, j < 256 → sigZ (ct ++ zeroTail) s j = 0 := fun s hs j hj => by rw [sigZ_eq _ hs hj, d, tail_z s hs j hj]
  have t : zeroTail.drop 4480 = List.replicate 83 0 := by decide +kernel
  have hh : sigH (ct ++ zeroTail) = some fun _ _ => false := by
    have s : sigH (ct ++ zeroTail) = (Standards.Fips204.HintBitUnpack (OnLists.fit _ ((ct ++ zeroTail).drop (64 + 4480)))).map
      (OnLists.cell false) := OnLists.sigH_eq _
    rw [s, ← List.drop_drop, d, t, hint_zero]
    exact congrArg some (funext fun i => funext fun j => by
      by_cases x : i < 8 ∧ j < 256
      · exact OnLists.cell_rows _ _ x.1 x.2
      · exact OnLists.cell_out _ _ x)
  have w : ∀ A c, wOf zeroKey (ct ++ zeroTail) (fun _ _ => false) A c = fun _ _ => 0 := fun A c => by
    have k : ∀ r j : Nat, (Fips.ntt (Fips.poly fun j => simpleBitUnpack 10 ((zeroKey.drop (32 + 320 * r)).take 320) j * 2 ^ 13))[j]! = 0 :=
      fun r => ntt_zero (poly_zero fun j _ => by
        rw [unpack_zero (v := (zeroKey.drop (32 + 320 * r)).take 320) fun x m =>
          List.eq_of_mem_replicate (List.mem_of_mem_drop (List.mem_of_mem_take m))]; rfl)
    funext r j
    unfold wOf
    dsimp only
    rw [map_zero fun r _ => nttInv_zero (poly_zero fun j _ => by
      rw [k, Sig.sumTo_eq_zero fun s _ => by rw [map_zero fun s hs => ntt_zero (poly_zero (z s hs)), Int.mul_zero]]
      simp)]
    decide +kernel
  have g1 : Gives O (Fips.sampleInBall (sigC (ct ++ zeroTail))) _ := (hash_gives O _ _ _).bind rfl
  rw [verify_eq, if_neg (by
    rw [List.length_append, l, show zeroTail.length = 4563 by decide +kernel, show zeroKey.length = 2592 from List.length_replicate]; simpa using hM), hh]
  dsimp only
  simp only [gives_then (gives_expandA O _), gives_then (hash_gives O ..), gives_then g1]
  split
  · exact ⟨none, rfl, nofun⟩
  · refine ⟨_, (hash_gives O ..).bind rfl, ?_⟩
    rw [w, c, ← e, decide_eq_true ⟨fun s hs j hj => by rw [z s hs j hj]; decide +kernel, rfl⟩]
    nofun

/-- A machine that runs the program, but for key generation, which is a fixed list of events that reports the key zeroKey. -/
noncomputable def fixedKey : Machine XQ Store := { codeMachine JCode.entry with
  exec e s x := if e = .keygen then .ret [.commit (5 :: zeroKey, []), .reply [] []] else (codeMachine JCode.entry).exec e s x }
def oct (b : Bytes) : Octets := b.map (Fin.ofNat 256)
theorem oct_nat {b : Bytes} (h : IsBytes b) : (oct b).nat = b := by
  rw [oct, Octets.nat, List.map_map]
  exact (List.map_congr_left fun x m => Nat.mod_eq_of_lt (h x m)).trans (List.map_id _)
/-- Make and Claim for the parties l of committee d. -/
def keysOf (d : Num) (k : Adv XQ) : List Nat → Adv XQ
  | [] => k
  | j :: l => .ask (.make (d, j)) fun _ => .ask (.claim (d, j) (.replicate 1568 0)) fun _ => keysOf d k l
/-- All parties of the committee of p get keys, p starts a key generation, and three hash queries give a signature on M. -/
def forger (W : Num → Com) (p : Id) (M : Octets) : Adv XQ :=
  keysOf p.1 (.ask (.start p .keygen 0 0 0 [] []) fun _ =>
    (asXof (zeroHead M.nat)).map fun ct => (oct zeroKey, M, oct (ct ++ zeroTail))) (List.range (W p.1).N)

variable {O : Oracle} {W : Num → Com}
theorem via_xof {σ α : Type} {m : Machine XQ σ} {w : World σ} {T : Orc α} {v : α} (h : Gives O T v) :
    Gives O ((asXof T).via (step m W) w) (v, w) := by
  induction T with
  | ret x => cases h; rfl
  | ask q k ih => simp only [asXof, Prog.via, step, Prog.bind, Gives]; exact ih _ h
  | coin d k ih => exact h.elim
theorem via_mapped {Q A Q' A' τ α β : Type} (s : τ → Q → Prog Q' A' (A × τ)) (f : α → β) (T : Prog Q A α) (t : τ) :
    (T.map f).via s t = (T.via s t).map fun r => (f r.1, r.2) := by
  induction T generalizing t with
  | ret x => rfl
  | ask q k ih => simp only [Prog.map, Prog.bind, Prog.via, bind_assoc'] at ih ⊢; congr; funext r; exact ih ..
  | coin d k ih => simp only [Prog.map, Prog.bind, Prog.via] at ih ⊢; congr; funext r; exact ih ..
theorem coins_ok {ys : List Y} (h : (iid (Dist.unif (MM.univ Y)) 2).Supp ys) : Octs 128 (ys.flatMap bytesOf) := by
  match ys, iid_length _ _ h with
  | [_, _], _ => exact ⟨by simp [bytesOf], fun x hx => by
    obtain ⟨y, -, m⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
    exact (y j).isLt⟩
/-- No flag, and no fault in an orderly call. -/
theorem unflagged {t : Events} (a : Ev.fault ∉ noLeak t) (b : orderly (noLeak t)) : (false || t.any (·.isFault) || ¬ orderly t) = false := by
  have : t.any (·.isFault) = false := List.any_eq_false.2 fun e m h => by
    cases e <;> first | exact fault_noLeak a m | cases h
  rw [this, decide_eq_false (not_not_intro (orderly_noLeak b))]; rfl
theorem make_clean {z : Bytes} (h : Octs 128 z) : let t := trace O (JCode.entry .make) [[], [], [], [], [], z]
    (false || t.any (·.isFault) || ¬ orderly t) = false := refines.elim fun _ r => by
  have e : noLeak _ = _ := r.1.make O z h
  exact unflagged (by rw [e]; simp) (by rw [e]; simp [orderly])
theorem upd_some (g : Id → Option Bytes) (p : Id) (b : Bytes) (x : Id) (h : x = p ∨ (g x).isSome) : (E2E.upd g p (some b) x).isSome := by
  unfold E2E.upd; split; rfl; exact h.resolve_left ‹_›
/-- Nothing has run but Make and Claim. -/
def Fresh (w : World Store) : Prop := w.flag = false ∧ w.procs = [] ∧ w.begun = []
theorem keys_on {d : Num} {k : Adv XQ} {fin : Forgery × World Store → Orc Bool} : ∀ (l : List Nat) (w : World Store), Fresh w →
    (∀ w', Fresh w' → (∀ j, j ∈ l ∨ (w.ek (d, j)).isSome → (w'.ek (d, j)).isSome) →
      (under O ((k.via (step fixedKey W) w').bind fin)).E ind = 1) →
    (under O (((keysOf d k l).via (step fixedKey W) w).bind fin)).E ind = 1
  | [], w, f, h => h w f fun _ m => m.elim nofun id
  | j :: l, w, f, h => by
    have claim : ∀ v : World Store, Fresh v → (∀ i, (w.ek (d, i)).isSome → (v.ek (d, i)).isSome) → (Honest W (d, j) → (v.ek (d, j)).isSome) →
        (under O (((Prog.ask (.claim (d, j) (.replicate 1568 0)) fun _ => keysOf d k l).via (step fixedKey W) v).bind fin)).E ind = 1 := by
      intro v fv a b
      simp only [Prog.via, step, Prog.bind]
      refine keys_on l _ (by split <;> exact fv) fun w' fw c => h w' fw fun i m => c i ?_
      rcases m with m | m
      · rcases List.mem_cons.1 m with rfl | m
        · refine .inr ?_
          split
          · exact upd_some _ _ _ _ (.inl rfl)
          · next n =>
            cases e : v.ek (d, i) with
            | some _ => rfl
            | none => exact e ▸ b (not_not.1 fun x => n ⟨x, e, List.length_replicate⟩)
        · exact .inl m
      · refine .inr ?_
        split
        · exact upd_some _ _ _ _ (.inr (a i m))
        · exact a i m
    rw [keysOf, Prog.via, bind_assoc', under_bind]
    simp only [step]
    split
    · rw [under_coin, E_congr_supp (g := fun _ => 1), E_const, iid_mass (mass_unif (E2E.PF.univ_ne (α := Y) (h := ⟨fun _ => 0⟩))), Rat.one_mul]
      intro ys hys
      have g : Gives O (fixedKey.exec .make (fixedKey.blank 0 0) ⟨[], [], [], ys.flatMap bytesOf⟩) _ := events_gives O (JCode.entry .make) _
      rw [gives_under (g.map _)]
      refine claim _ ⟨f.1 ▸ make_clean (coins_ok hys), f.2⟩ (fun i m => upd_some _ _ _ _ (.inr m)) fun _ => upd_some _ _ _ _ (.inl rfl)
    · next n =>
      rw [under_ret]
      refine claim w f (fun _ m => m) fun x => ?_
      cases e : w.ek (d, j) with
      | some _ => rfl
      | none => exact absurd ⟨x, e⟩ n
theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    obtain ⟨r, e'⟩ := mapM_some (l := l) fun x m => h x (by simp [m])
    exact ⟨b :: r, by simp [List.mapM_cons, e, e']⟩

/-- The test at the end passes: no flag, one process for each party and coins, no approval, a key that was reported, and the verifier. -/
theorem wins {σ : Type} {m : Machine XQ σ} {w : World σ} {o : Forgery} {v} (hW : ∀ d, (W d).Fit) (f : w.flag = false)
    (s : ∀ P ∈ w.procs, P.said <+: P.calls) (u : ∀ P ∈ w.procs, ∀ P' ∈ w.procs, P'.who = P.who → P.task.coins = P'.task.coins → P.calls = P'.calls)
    (b : ∀ x ∈ w.begun, x.1.2 ∉ x.2.1) (k : w.Born m o.1.nat) (g : Gives O (Fips.verify o.1.nat o.2.1.nat o.2.2.nat) v) (n : v ≠ some false) :
    Gives O (won m W w Fips.verify o) true := by
  have a : ¬ w.NoGood W := fun h => let ⟨P, p, P', p', _, e, c, d⟩ := (needs_honest W w hW).2 s h; d (u P p P' p' e c)
  have c : ¬ w.Signed W o.1.nat o.2.1.nat := fun h => by
    obtain ⟨d, A, H, -, -, t, z⟩ := (needs_honest W w hW).1 _ _ h
    rw [List.filter_eq_nil_iff.2 fun i m => by simpa using b _ (z i m).2] at t
    have := (hW d).2.1; simp at t; omega
  rw [won, if_neg (by simp [f]), if_pos ⟨a, k, c⟩]
  exact (show (v != some false) = true by simpa using n) ▸ g.map _
attribute [local irreducible] oct zeroTail Fips.verify in
theorem fixedKey_under (hW : ∀ d, (W d).Fit) {p : Id} (hp : Honest W p) (M : Octets) (hM : M.nat ≠ []) (O : Oracle) :
    (under O (((forger W p M).via (step fixedKey W) (start _)).bind fun r =>
      if r.2.flag then .ret false else won fixedKey W r.2 Fips.verify r.1)).E ind = 1 := by
  refine keys_on _ _ ⟨rfl, rfl, rfl⟩ fun w f k => ?_
  obtain ⟨ek, e1⟩ := Option.isSome_iff_exists.1 (k p.2 (.inl (List.mem_range.2 hp.1)))
  obtain ⟨r, e2⟩ := mapM_some (f := fun i => w.ek (p.1, i)) fun i m => k i (.inl m)
  obtain ⟨ct, g⟩ : ∃ ct, Gives O (zeroHead M.nat) ct := ⟨_, (hash_gives O ..).bind ((hash_gives O ..).bind (hash_gives O ..))⟩
  obtain ⟨v, gv, nv⟩ := verify_zero O _ _ hM g
  have bc : IsBytes (ct ++ zeroTail) := fun x m => (List.mem_append.1 m).elim
    (by rw [g.unique ((hash_gives O ..).bind ((hash_gives O ..).bind (hash_gives O ..)))]; exact stream_lt _ _ _ _ x)
    fun m => of_decide_eq_true (List.all_eq_true.1 (by decide +kernel : zeroTail.all (· < 256) = true) x m)
  have bk : IsBytes zeroKey := fun x m => by rw [List.eq_of_mem_replicate m]; decide
  have e1 : w.ek p = some ek := e1
  rw [Prog.via]
  simp only [step, World.input, World.comDescr, e1, e2, Option.map_some, if_pos hp, World.run, fixedKey, if_true]
  rw [Prog.map, Prog.bind, Prog.bind, via_mapped, Prog.map, bind_assoc', gives_under ((via_xof g).bind (y := true) ?_), ind_true]
  have o : orderly ([.commit (5 :: zeroKey, []), .reply [] []] : Events) := by simp [orderly]
  simp only [Prog.bind, f.1, f.2.1, f.2.2, o, not_true, decide_false, List.any, Ev.isFault, Bool.or_false, Bool.false_eq_true, if_false]
  refine wins hW rfl (by simp) (by simp) ?_ ⟨_, List.mem_singleton_self _, rfl, ?_⟩ (by dsimp only; rw [oct_nat bk, oct_nat bc]; exact gv) nv
  · rw [if_neg (by simp)]; nofun
  · rw [oct_nat bk]; exact List.take_of_length_le (l := 5 :: zeroKey) (by rw [List.length_cons, zeroKey, List.length_replicate])
/-- **A known key loses.** In each family, at each honest party and on each message that is not empty, the play wins with chance 1 and with the
flag down: the end below is won with a set flag counted as a loss. A verifier whose stream runs out counts as a win. -/
theorem fixedKey_loses (hW : ∀ d, (W d).Fit) {p : Id} (hp : Honest W p) (M : Octets) (hM : M.nat ≠ []) :
    ((((forger W p M).via (step fixedKey W) (start _)).bind fun r =>
      if r.2.flag then .ret false else won fixedKey W r.2 Fips.verify r.1).run (lazy (MM.univ Y)) []).Pr (·.1) = 1 :=
  (lazy_eq_of_under E2E.PF.univ_ne _ (.ret true) [] ind ind fun O _ => by rw [under_ret, ind_true, fixedKey_under hW hp M hM]).trans
    (by simp only [Prog.run, E_pure, ind_true])
/-- The same in the game as it stands. -/
theorem fixedKey_succ (hW : ∀ d, (W d).Fit) {p : Id} (hp : Honest W p) (M : Octets) (hM : M.nat ≠ []) : 1 ≤ succ fixedKey W Fips.verify (forger W p M) := by
  refine Rat.le_trans (by simp only [Prog.run, E_pure, ind_true]; exact Rat.le_refl)
    (@lazy_le_of_under _ _ _ _ (fun _ _ => propDecidable _) _ E2E.PF.univ_ne (.ret true) _ [] ind ind fun O _ => ?_)
  rw [under_ret, ind_true, ← fixedKey_under hW hp M hM O, under_bind, under_bind]
  refine E_mono _ fun r => ?_
  split
  · rw [under_ret]; exact E_nonneg _ fun _ => ind_nonneg _
  · exact Rat.le_refl

theorem budget_xof {α β : Type} {c : Cmd XQ → Nat} {T : Orc α} {f : α → β} {a n : Nat} (hc : ∀ p, c (.xof p) = a) (h : T.Budget (fun _ => a) n) :
    ((asXof T).map f).Budget c n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih =>
    simp only [asXof, Prog.map, Prog.bind, Prog.Budget, hc]
    exact ⟨h.1, fun y => by cases y with | y y => exact ih y (h.2 y) | seen _ => exact fun _ s => (nomatch s.choose_spec.1)⟩
  | coin d k ih => exact fun b s => ih b (h b s)
theorem budget_keys {c : Cmd XQ → Nat} {d k a b n} (h1 : ∀ p, c (.make p) = a) (h2 : ∀ p x, c (.claim p x) = b) :
    ∀ l : List Nat, (keysOf d k l).Budget c ((a + b) * l.length + n) ↔ k.Budget c n
  | [] => by simp [keysOf]
  | j :: l => by
    have e : (a + b) * (l.length + 1) + n - a - b = (a + b) * l.length + n := by rw [Nat.mul_succ]; omega
    simp only [keysOf, Prog.Budget, h1, h2, List.length_cons, e, budget_keys h1 h2 l]
    exact ⟨fun h => (h.2 (.seen [])).2 (.seen []), fun h => ⟨by rw [Nat.mul_succ]; omega, fun _ => ⟨by rw [Nat.mul_succ]; omega, fun _ => h⟩⟩⟩
theorem head_budget (M : Bytes) : (zeroHead M).Budget (fun _ => 1) 3 :=
  budget_bind (budget_one _ (by decide)) fun _ => budget_bind (budget_one _ (by decide)) fun _ => budget_one _ (by decide)
theorem free_budget {α : Type} : ∀ T : Orc α, T.Budget (fun _ => 0) 0
  | .ret _ => trivial
  | .ask _ k => ⟨Nat.le_refl _, fun a => free_budget (k a)⟩
  | .coin _ k => fun b _ => free_budget (k b)
theorem makes_le {d k} : ∀ (l : List Nat) (n : Nat), (keysOf d k l).Budget Cmd.isMake n → l.length ≤ n
  | [], _, _ => Nat.zero_le _
  | _ :: l, n, h => by
    have a : 1 ≤ n := h.1
    have b : l.length ≤ n - 1 - 0 := makes_le l _ ((h.2 (.seen [])).2 (.seen []))
    rw [List.length_cons]; omega
/-- **The budgets count these moves**: three queries, 2N + 1 other moves, N of them Make and one the start of a key generation; the four counts
of moves cannot be lower, and a query costs more than 0. -/
theorem forger_budget (p : Id) (M : Octets) : let A := forger W p M; let N := (W p.1).N
    (A.Budget Cmd.isXof 3 ∧ A.Budget Cmd.isCall (2 * N + 1) ∧ A.Budget Cmd.isMake N ∧ A.Budget Cmd.isKeyRun 1 ∧ A.Budget Cmd.isKeygen 1) ∧
    ¬ A.Budget Cmd.isCall (2 * N) ∧ (∀ n, n < N → ¬ A.Budget Cmd.isMake n) ∧ ¬ A.Budget Cmd.isKeyRun 0 ∧ ¬ A.Budget Cmd.isKeygen 0 ∧
    ∀ x k, ¬ (Prog.ask (.xof x) k : Adv XQ).Budget Cmd.isXof 0 := by
  intro A N
  have k := fun (c : Cmd XQ → Nat) a b n h1 h2 => budget_keys (c := c) (d := p.1) (a := a) (b := b) (n := n) (k := .ask (.start p .keygen 0 0 0 [] []) fun _ =>
    (asXof (zeroHead M.nat)).map fun ct => (oct zeroKey, M, oct (ct ++ zeroTail))) h1 h2 (List.range N)
  simp only [List.length_range] at k
  have z := fun (c : Cmd XQ → Nat) (h : ∀ p, c (.xof p) = 0) =>
    budget_xof (f := fun ct => (oct zeroKey, M, oct (ct ++ zeroTail))) h (free_budget (zeroHead M.nat))
  have k0 := fun (c : Cmd XQ → Nat) n h1 h2 => k c 0 0 n h1 h2
  simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_add] at k0
  have k1 := k Cmd.isMake 1 0 0 (fun _ => rfl) fun _ _ => rfl
  simp only [Nat.add_zero, Nat.one_mul] at k1
  refine ⟨⟨(k0 _ 3 (fun _ => rfl) fun _ _ => rfl).2 ⟨Nat.zero_le _, fun _ => budget_xof (fun _ => rfl) (head_budget _)⟩,
    (k _ 1 1 1 (fun _ => rfl) fun _ _ => rfl).2 ⟨Nat.le_refl _, fun _ => z _ fun _ => rfl⟩, k1.2 ⟨Nat.le_refl _, fun _ => z _ fun _ => rfl⟩,
    (k0 _ 1 (fun _ => rfl) fun _ _ => rfl).2 ⟨Nat.le_refl _, fun _ => z _ fun _ => rfl⟩,
    (k0 _ 1 (fun _ => rfl) fun _ _ => rfl).2 ⟨Nat.le_refl _, fun _ => z _ fun _ => rfl⟩⟩,
    fun h => absurd ((k _ 1 1 0 (fun _ => rfl) fun _ _ => rfl).1 h).1 (Nat.not_succ_le_zero 0),
    fun n z h => absurd (makes_le _ n h) (by rw [List.length_range]; exact Nat.not_le.2 z),
    fun h => absurd ((k0 _ 0 (fun _ => rfl) fun _ _ => rfl).1 h).1 (Nat.not_succ_le_zero 0),
    fun h => absurd ((k0 _ 0 (fun _ => rfl) fun _ _ => rfl).1 h).1 (Nat.not_succ_le_zero 0),
    fun _ _ h => absurd h.1 (Nat.not_succ_le_zero 0)⟩
/-- **The moves run.** A clone is a further process on the same store; each of the eight later entries, and Hear, runs the machine and shows its
events; and of these only the secret parts of stores and replies are dropped. -/
theorem moves_act {σ : Type} (m : Machine XQ σ) (w : World σ) {h : Nat} {P : Proc σ} (hp : w.procs[h]? = some P) {t : List (Ev σ)} :
    Gives O (step m W w (.copy h (P.task.e = .keygen))) (.seen [], { w with procs := w.procs ++ [P] }) ∧
    (∀ e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist], ∀ inp msg : Octets,
      Gives O (m.exec e P.store ⟨inp.nat, msg.nat, [], []⟩) t → ∃ w', Gives O (step m W w (.call h e inp msg)) (.seen (t.map (see m)), w')) ∧
    (∀ p x z (inp : Octets), w.files = [(p, x, z)] → x.take 64 = inp.nat.take 64 → Gives O (m.exec .hear (m.blank 0 0) ⟨inp.nat, x, z, []⟩) t →
      ∃ w', Gives O (step m W w (.hear p inp)) (.seen (t.map (see m)), w')) ∧
    ∀ l d n s a b, [Ev.leak l, .hash d l n, .reveal l, .commit s, .reply a b, .fault].map (see m) =
      [.leak l, .hash d l n, .reveal l, .commit (m.view s), .reply a [], .fault] := by
  refine ⟨by simp [step, hp, Gives], fun e he inp msg g => ?_, fun p x z inp f k g => ?_, fun _ _ _ _ _ _ => rfl⟩
  · simp only [step, hp, if_pos he]; exact ⟨_, g.map _⟩
  · simp only [step, World.input, f, List.filter_cons, k, decide_true, if_true, List.filter_nil, List.find?_cons, Option.map_some]
    exact ⟨_, g.map _⟩
/-- With a clock, a process within its lifetime takes its call, and a win of the game without a clock is a win. -/
theorem timed_act {σ : Type} (m : Machine XQ σ) (C : Clock) (w : World σ) (t : Time) :
    (∀ h P x e inp msg r, w.procs[h]? = some P → t.procs[h]? = some x → t.now < x.1 + C.life → Gives O (step m W w (.call h e inp msg)) r →
      ∃ t', Gives O (stepT m W C (w, t) (.base (.call h e inp msg))) (r.1, r.2, t')) ∧
    ∀ v o, Gives O (won m W w v o) true → Gives O (wonT m W C v o (w, t)) true := by
  refine ⟨fun h P x e inp msg r a b c g => ?_, fun v o g => ?_⟩
  · simp only [stepT, a, b, if_neg (Nat.not_le.2 c)]; exact ⟨_, g.map _⟩
  · unfold won at g; unfold wonT
    split
    · rfl
    · next f =>
      rw [if_neg f] at g
      split at g
      · next k => rw [if_pos ⟨.inr k.1, k.2⟩]; exact g
      · cases g
/-- At 17 of 25 with eight corrupt parties. -/
theorem fixedKey_large (M : Octets) (hM : M.nat ≠ []) : let W : Num → Com := fun _ => ⟨17, 8, 25, 17, List.range 8⟩
    1 ≤ succ fixedKey W Fips.verify (forger W (0, 8) M) :=
  fixedKey_succ (fun _ => by unfold Com.Fit; decide) (by unfold Honest; decide) M hM
end Threshold.Moulin.Control

/-- info: 'Threshold.Moulin.Control.fixedKey_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.fixedKey_loses
/-- info: 'Threshold.Moulin.Control.fixedKey_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.fixedKey_succ
/-- info: 'Threshold.Moulin.Control.forger_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.forger_budget
/-- info: 'Threshold.Moulin.Control.moves_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.moves_act
/-- info: 'Threshold.Moulin.Control.timed_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.timed_act
/-- info: 'Threshold.Moulin.Control.fixedKey_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.fixedKey_large
