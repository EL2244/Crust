import RobustTables.Witness.SwornRun
import RobustTables.Proof.Sworn.Blind
import RobustTables.Proof.Sworn.Keeps
import RobustTables.Proof.Sworn.Shapes
import RobustTables.Proof.Sworn.Truth
import RobustTables.Proof.Sworn.Rows
import RobustTables.Proof.Sworn.RowKey
import RobustTables.Proof.Sworn.RowWide

/-! # An honest account is given and answered: each statement, after each run -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open RobustTools (Checks Accounting)
open RobustTables.Sworn (Fns Keys low more keysIn)
open Adaptive.Records (Scheme)
open RobustTables.Sworn (Kept Told worldOf statementOf)
open RobustTables.Sworn.Blinding (routes fixed_routed)
open RobustTables.Pairs (All wiresOf latesOf)
namespace Giving
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C C' : Finset p.Party} {α β : Type} {Q : ℕ} {key : Key} {g : Fns Y C} {t : Y.Streams C} {ε : ℝ}

/-! ## The true wires -/
theorem fixed_foldl {ι σ : Type} {f : σ → ι → Y.Code C σ} {u : σ → ι → σ} (h : ∀ W y, fixed g (f W y) = .pure (u W y)) (L : List ι) (W : σ) :
    fixed g (L.foldlM f W) = .pure (L.foldl u W) := by
  induction L generalizing W with
  | nil => rfl
  | cons y L ih => rw [List.foldlM_cons, fixed_bind, h, PMF.pure_bind, ih, List.foldl_cons]
section
variable (a : All X) (o : Values X.R) (V : Vault p)
/-- The values of one more item. -/
def adding (W : X.World) : Item → X.World
  | .attempt n => { W with
      keys := update W.keys n (a (.inr (.inr n))), nonce := update W.nonce n (V.nonces n).x, vault := { W.vault with nonces := update W.vault.nonces n (V.nonces n) }
      values := { W.values with μ := update W.values.μ n (o.μ n), second := update W.values.second n (o.second n) } }
  | .kit n => { W with
      kit := update W.kit n (wiresOf a (.kitKeys n)), vault := { W.vault with kits := update W.vault.kits n (V.kits n) }
      values := { W.values with mask := update W.values.mask n (o.mask n), bit := update W.values.bit n (o.bit n) } }
  | .coin n => { W with
      coin := update W.coin n (wiresOf a (.coinKeys n)), vault := { W.vault with coins := update W.vault.coins n (V.coins n) }
      values := { W.values with toss := update W.values.toss n (o.toss n) } }
/-- The values of a list of items. -/
def added (L : List Item) (W : X.World) : X.World := { W with
  values := { W.values with
    μ n := if .attempt n ∈ L then o.μ n else W.values.μ n, toss n := if .coin n ∈ L then o.toss n else W.values.toss n
    second n := if .attempt n ∈ L then o.second n else W.values.second n, mask n := if .kit n ∈ L then o.mask n else W.values.mask n
    bit n := if .kit n ∈ L then o.bit n else W.values.bit n }
  nonce n := if .attempt n ∈ L then (V.nonces n).x else W.nonce n
  coin n := if .coin n ∈ L then wiresOf a (.coinKeys n) else W.coin n
  kit n := if .kit n ∈ L then wiresOf a (.kitKeys n) else W.kit n
  keys n := if .attempt n ∈ L then a (.inr (.inr n)) else W.keys n
  vault := { W.vault with
    nonces n := if .attempt n ∈ L then V.nonces n else W.vault.nonces n
    kits n := if .kit n ∈ L then V.kits n else W.vault.kits n, coins n := if .coin n ∈ L then V.coins n else W.vault.coins n } }
theorem pick_update {B : Type} {P : Name → Prop} [DecidablePred P] (u w : Name → B) (m : Name) [∀ n, Decidable (n = m ∨ P n)] :
    (fun n => if P n then u n else update w m (u m) n) = fun n => if n = m ∨ P n then u n else w n := funext fun n => by
  by_cases e : n = m <;> simp [e]
theorem foldl_adding (L : List Item) (W : X.World) : L.foldl (adding a o V) W = added a o V L W := by
  induction L generalizing W with
  | nil => simp [added]
  | cons y L ih =>
    rw [List.foldl_cons, ih]
    cases y <;> simp only [added, adding, List.mem_cons, Item.attempt.injEq, Item.kit.injEq, Item.coin.injEq, reduceCtorEq, false_or] <;>
      congr 1 <;> first | rfl | exact pick_update .. | (congr 1 <;> first | rfl | exact pick_update ..)
theorem foldl_masks (r : X.Dispute → Sym2 p.Party → X.Both) (L : List X.Dispute) (W : X.World) :
    L.foldl (fun (W : X.World) d => { W with masks := update W.masks d (r d) }) W = { W with masks d := if d ∈ L then r d else W.masks d } := by
  induction L generalizing W with
  | nil => simp
  | cons y L ih =>
    rw [List.foldl_cons, ih]
    congr 1
    funext d
    by_cases e : d = y <;> simp [e]
end
theorem fixed_world (s : X.State) (src side) : fixed g (trueWorld key s src side) = .pure (worldOf key (routes g) (keysIn g) s.1 s.2.2 src side) := by
  rw [trueWorld, fixed_bind, show fixed g (extra (.inr ())) = .pure (keysIn g) from rfl, PMF.pure_bind, fixed_bind,
    fixed_foldl (u := adding (routes g) (values key s.2.2) s.2.2) (fun W y => by cases y <;> rfl), PMF.pure_bind,
    fixed_foldl (u := fun (W : X.World) d => { W with masks := update W.masks d (latesOf (routes g) (.inr d)) }) fun _ _ => rfl, foldl_masks, foldl_adding]
  rfl
theorem fixed_claim (s : X.State) (j c) :
    fixed g (statement (truePorts key s).early (truePorts key s).late s.1 j c) = .pure (statementOf Y (routes g) s.1 j c) := by
  rcases c with (_ | _) | (_ | _) <;> rfl

/-! ## Runs -/
variable {s : X.State} {O : Y.Oath C} {b : Keys Y}
/-- A move of the game below. -/
theorem mem_move {x : X.Move} (hx : ¬ Gone x) {y} (hy : y ∈ (lawWith (bench g t) (host C' Q key (.inr (.move x)) (s, O)) (b, ())).support) :
    ∃ r ∈ (fixed (routes g) (move C C' Q key (trimmed x) s)).support, HEq y.1.1 (some r.1) ∧ y.1.2 = (r.2, O) ∧ y.2 = (b, ()) := by
  cases x
  all_goals
    rw [show Ledger.host C' Q key (.inr (.move _)) (s, O) = _ from if_neg hx] at hy
    obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
    rw [bench_port, fixed_routed, PMF.mem_support_map_iff] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    exact ⟨r, hr, .rfl, rfl, rfl⟩
theorem residues_trimmed {x : X.Move} {y m n} (e : trimmed x = .name y m n) : Residues m := by
  cases x <;> cases e
  exact ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
/-- Each run keeps the invariant of the game below. -/
theorem ends_kept (fine : X.Fine C C' ε) (A : Y.Player C α) {u} (h : Kept C C' key (routes g) u.1) :
    Ends C' Q key g t (fun _ u _ => Kept C C' key (routes g) u.1) A u b := fun y hy => by
  rw [run_eq] at hy
  refine lawWith_serve_inv (Inv := fun u _ => Kept C C' key (routes g) u.1) (fun x u k h r hr => ?_) A h y hy
  obtain ⟨s, O⟩ := u
  rcases x with z | x
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact h
  cases x with
  | move x =>
    by_cases hx : Gone x
    · rw [show Ledger.host C' Q key (.inr (.move x)) (s, O) = _ from if_pos hx] at hr; rw [mem_lawWith_pure.1 hr]; exact h
    · obtain ⟨v, hv, -, e, -⟩ := mem_move (b := k.1) hx hr
      rw [e]
      exact ((Sworn.keeps p X C C' Q ε key _ fine).2 _ s h (fun _ _ _ => residues_trimmed) v hv).1
  | _ => obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact h
end Giving
open Giving

variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {ε : ℝ}
/-- **Each account of an honest party is given and answered.** Let any adversary `A` run from the first state, under fixed oracles, streams and keys. If at its end the known streams
are named, and the honest party `j` has sent the values of the claim `c` and has given no account on it, then on request `j` sends a message with a signature, and each honest
holder `l` sends values on the summary. It needs coins that meet no node, and a signer whose signatures pass. -/
theorem account_given (fine : X.Fine C C' ε) (ok : Y.Ok C) (g : Fns Y C) (t : Y.Streams C) (b : Keys Y) {α : Type} (A : Y.Player C α) {j l : p.Party}
    (hj : j ∉ C) (hl : l ∉ C) (c : X.Fore ⊕ X.Aft) : ∀ y ∈ (run C' Q key g t A (({}, {}, {}), {}) b).support, let s := y.1.2.1; let O := y.1.2.2
      let S := statementOf Y (routes g) s.1 j c
      O.fixed ≠ none → O.proved j c = none → Told s j c → Far g S → Signs y.2.1 j →
        ∀ z ∈ (run C' Q key g t (account S j l c) (s, O) y.2.1).support, Served z.1.1 := fun y hy fix new told far signs => by
  have kept := ends_kept fine A (Sworn.keeps p X C C' Q ε key _ fine).1 y hy
  obtain ⟨k, fix⟩ := Option.ne_none_iff_exists'.1 fix
  obtain ⟨named, sound⟩ := (Sworn.truth_of (Sworn.rowsExact_of Sworn.rowKey Sworn.rowWide) p X Y C C' ε key _ (keysIn g) _ j fine ok kept).1 c told
  obtain ⟨valid, straight, -⟩ := Sworn.shapes p X Y C C' ε (routes g) y.1.2.1.1 j c fine ok
  refine account_ends hj hl fix new told ⟨named.1, named.2, le_trans ?_ ok.room.2.2.1⟩ (fixed_world ..) (fixed_claim ..) valid straight (sound k.1) far signs
  rcases c with (_ | _) | (_ | _) <;> simp [sourcesOf]

end RobustTables.Witness
