import MoulinMajority.Sealed.Adaptive.Moves.Witness.ShownStatement
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Turns
import MoulinMajority.Adaptive.Witness.Thief
import MoulinMajority.Proof.AlgFit
/-! # Made-up members, and the network that answers its own moves -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {i j : Party G} {h x : Party G → Dig} {pk : Party G → Bytes}

/-- Where all machines have fallen, the host answers as the network does alone. -/
theorem dry_runs {w : Board T K G} (all : ∀ i, w.log.Corrupt i) (sh : w.shared = pk) (p : Net T K G α) (e : Party G → Machine G) :
    runs o p ⟨fun i => some (e i), w⟩ = ((eval o (p.serve (dry T K pk) e)).1, ⟨fun i => some ((eval o (p.serve (dry T K pk) e)).2 i), w⟩) := by
  have step (x : Threshold.Move (onBytes T K G)) (k : x.Reply → Net T K G α) (z : Both T K G) : runs o (.ask x k) z =
      runs o (k (ran o (acting T K x z.d) z.w).1.1) ⟨(ran o (acting T K x z.d) z.w).1.2, (ran o (acting T K x z.d) z.w).2⟩ := by
    unfold runs; rw [show (Prog.ask x k).serve (acting T K) z.d = acting T K x z.d >>= fun y => (k y.1).serve (acting T K) y.2 from rfl, ran_bind]
  induction p generalizing e with
  | ret a => rfl
  | draw q k ih => exact ih _ e
  | ask x k ih =>
    have one : ran o (acting T K x fun i => some (e i)) w = (((eval o (dry T K pk x e)).1, fun i => some ((eval o (dry T K pk x e)).2 i)), w) := by
      cases x with
      | oracle y => rfl
      | ideal c y =>
        rw [show acting T K (.ideal c y) (fun i => some (e i)) = .ask _ fun y => .ret (y, fun i => some (e i)) from rfl, ran_ask, Model.answer, if_pos fun i _ => all i]
        subst sh; rfl
      | corrupt j => rw [acting, ran_map, fall, ran_ask, Model.answer, eval_pure, if_neg fun u => u.2 (all j)]; rfl
      | step j run y =>
        rw [acting, Option.elim_some, ran_map, ran_look, dry, eval_map]
        exact congrArg (fun d => ((_, d), w)) (funext fun i => (apply_update (fun _ => some) e j _ i).symm)
    rw [step, one, ih, show (Prog.ask x k).serve (dry T K pk) e = dry T K pk x e >>= fun y => (k y.1).serve (dry T K pk) y.2 from rfl, eval_bind]
variable (K x) in
/-- The store of zeros. -/
def blank : Store G := ((0, 0), { seed := 0, pk := keysOf K x })
theorem shown_secret (sh : Shows K) {t y} (un : Unfailing K t o h x y) (mi : i ∈ everyone t) (mj : j ∈ mates i t) (a) :
    decaps (gear K G) a (capsule K t o h x y i j).1 = (capsule K t o h x y i j).2 := (sh ..).trans (un i mi j mj)
/-- A made-up member stands where a member with the store of zeros and the true ciphertexts stands. -/
theorem mimic_at (hG : Ready G) (ev : T.Even K) (ap : Apart T K o x) (sh : Shows K) (un : Unfailing K (born G) o h x (partsOne T K o x)) {st : Party G → Store G} (i) :
    let y := partsOne T K o x
    eval o (mimic T K (keysOf K x) y (firstWords T K o h x (born G) y st []) i) = (firstWords T K o h x (born G) y (fun _ => blank K x) [] i,
      if i ∈ everyone (born G) then (started K o i h x (born G) y (blank K x), { procs := update (fun _ => none) 0 (some (seatZero T K o i h x (born G) y (blank K x) 0 ⟨fun _ => none, ∅⟩)) })
      else (blank K x, {})) := by
  intro y
  unfold mimic firstWords
  by_cases m : i ∈ everyone (born G)
  swap; · rw [if_neg (Pairs.all_born ▸ m), if_neg m, if_neg m]; rfl
  have e := step_open (h := 0) (s := (blank K x, {})) (p := 0) (v := 0) (κ := ⟨fun _ => none, ∅⟩) hG ev ap .one m rfl rfl rfl rfl nofun fun _ => ⟨rfl, rfl⟩
  rw [if_pos (Pairs.all_born ▸ m), if_pos m, if_pos m, if_pos m, eval_map]
  erw [show eval o (machine T K i (blank K x, {}) (.inr (.open 0 (encode y) 0 0 none))) = _ from (ite_self none ▸ e :)]
  refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) ?_)
  · dsimp only [started, blank]
    rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map, List.map_map, List.nil_append]
    exact congrArg _ (List.map_congr_left fun j mj => congrArg (_, ·) (shown_secret sh un m (mem_placed.1 mj) 0))
  · refine congrArg (Desk.mk _ _) (funext fun p => ?_)
    by_cases c : p = 0
    · subst c
      simp only [update_self, Option.map_some, seatZero]
      exact congrArg (fun s => some (Seat.mk _ _ _ s)) (funext fun j => (zip_look ..).trans (ite_congr (propext mem_placed) (fun _ => rfl) fun _ => rfl))
    · simp only [update_of_ne c, Option.map_none]
/-- Made-up members read the chosen streams, and each other's tags. -/
theorem hears_blank (hG : Ready G) (sh : Shows K) {g A} (ch : Chosen T K o h x g A) (un : Unfailing K (born G) o h x (partsOne T K o x)) :
    ∃ A' mac mark, Alike A A' ∧ ∀ i ∈ everyone (born G), Hears o i (born G) 0 A' mac mark (ringOne T K o i h x) (answers T K o i (started K o i h x (born G) (partsOne T K o x) (blank K x))) := by
  open Pairs in
  have at' {i j} (mi : i ∈ G.members 0) (mj : j ∈ (G.members 0).erase i) : Pairs.keyAt T K o i (started K o i h x (born G) (partsOne T K o x) (blank K x)) j
      (some (nameOf K (born G) o h x (partsOne T K o x) i j)) = trueKey K (born G) o h x (partsOne T K o x) i j := by
    have ne := ne_of_mem_erase mj
    rw [key_some ne, (name_from ne).1, (name_from ne).2, shown_secret sh un (all_born ▸ mem_of_mem_erase mj) (mem_erase.2 ⟨ne.symm, mi⟩)]
    erw [look_made (fun j => capsule K (born G) o h x (partsOne T K o x) i j) (in_placed.2 mj)]; rfl
  open Pairs in
  obtain ⟨A', mac, mark, e, hs⟩ := hears_of (T := T) (K := K) (o := o) hG.1 (t := born G) 0 (fun i => started K o i h x (born G) (partsOne T K o x) (blank K x)) (fun i => ringOne T K o i h x) (fun _ => rfl)
    (fun _ => rfl) (fun i mi j mj => by
      rw [all_born] at mi mj
      have ne := ne_of_mem_erase mj
      have mi' := mem_erase.2 ⟨ne.symm, mi⟩
      rw [ring_one mj, ring_one mi', at' mi mj, at' (mem_of_mem_erase mj) mi', name_swap ne, trueKey_swap ne]; exact ⟨rfl, rfl⟩) ch.2.2.1
  refine ⟨A', mac, mark, fun i mi j mj => ?_, hs⟩
  obtain ⟨l₁, l₂, l₃⟩ := Pairs.labels_born hG.1 (some (nameOf K (born G) o h x (partsOne T K o x) i j)) mi mj
  have a := (hG.1.1 i).2
  have b := (hG.1.1 j).2
  have c := ch.2.2.2 i mi j mj
  have e := e i (Pairs.all_born ▸ mi) j
  rw [Pairs.ring_one mj, at' mi mj, Pairs.flowAt, show (born G).receivers = ∅ from rfl, l₁, l₂, l₃, Pairs.point_run _ _ (by omega) (by omega)] at e
  have few : G.point i ≤ 256 ∧ G.point j ≤ 256 := by omega
  have half (u : Use) (ne : u ≠ .online) (m) := (congrFun ((congrFun e u).trans (update_of_ne ne ..)) m).trans (Pairs.point_streams ..)
  have p (u : Use) (ne : u ≠ .online) (w : (StreamId.input (u, false, .ofNat _ (G.point i), .ofNat _ (G.point j))).isSome) (m) : (A' i j u m).1 = (A i j u m).1 :=
    (congrArg Prod.fst (half u ne m)).trans (Pairs.draws_p ((c false).1 u) (by rw [streamIn, if_pos few, Option.isSome_map]; exact w) ..)
  have q (u : Use) (ne : u ≠ .online) (w : (StreamId.input (u, true, .ofNat _ (G.point i), .ofNat _ (G.point j))).isSome) (m) : (A' i j u m).2 = (A i j u m).2 :=
    (congrArg Prod.snd (half u ne m)).trans (Pairs.draws_q ((c true).1 u) (by rw [streamIn, if_pos few, Option.isSome_map]; exact w) ..)
  refine ⟨fun d => ⟨funext fun m => Prod.ext (p (.point d) nofun rfl m) (q (.point d) nofun rfl m), funext fun m => Prod.ext (p (.deal d) nofun rfl m) (q (.deal d) nofun rfl m)⟩,
    funext fun m => Prod.ext (p .rounding nofun rfl m) (q .rounding nofun rfl m), funext fun m => ?_, fun f m => p (.opening f) nofun rfl m⟩
  have w (k rid b) : (padIn (G := G) k rid (.inl (G.point i), .inl (G.point j)) b).isSome := by rw [padIn, inParts, if_pos (by omega)]; rfl
  exact (congrFun ((congrFun e .online).trans (update_self ..)) m).trans ((Pairs.point_pad ..).trans (Prod.ext (Pairs.draws_p (c false).2 (w ..) ..) (Pairs.draws_q (c true).2 (w ..) ..)))
theorem whole_back (hG : Ready G) {r : Row} {s : Pair} (rng : InRange s) {c : ℕ → Vals} (zero : c 0 = keyAndGram r s) {v : Party G → Vals} (e : ∀ j ∈ G.members 0, v j = curve (G.f 0) c (G.point j)) :
    (both fun k => (MoulinMajority.through G.point (G.members 0) v 0 k).1.valMinAbs) = s := by
  have many : G.f 0 + 1 ≤ #(G.members 0) := by have := (hG.1.2 0).2.2.resolve_left hG.2.1.ne_empty; unfold Setup.f; omega
  have e' : MoulinMajority.through G.point (G.members 0) v 0 = c 0 := by
    rw [show MoulinMajority.through G.point (G.members 0) v 0 = MoulinMajority.through G.point (G.members 0) (fun j => curve (G.f 0) c (G.point j)) 0 from sum_congr rfl fun j m => by rw [e j m],
      through_curve (x := G.point) (s := G.members 0) (hG.1.2 0).1.injOn (fun a _ => (hG.1.1 a).2) many]
    simp [curve, sum_range_succ']
  rw [e', zero]; exact Adaptive.Witness.key_back r rng
section
variable {y : List Bytes} {rid : Dig} {g : (z : Ora) → z.Ans} {A : Table G} {v u : Party G → Vals} {key : KeyInfo} {b : ℕ → Party G → Message G}
  {P : ℕ → Party G → Memory G → Prop} {mac : Party G → Party G → Dig → Tagged → Mac} {mark : Party G → Party G → Dig → Mark} {M : Task G → Dig → Prop} {name : Bytes}
  {st : Party G → Store G} {κ : Party G → Ring G} {N : Party G → List (Bytes × Record G)}
theorem later_run (C : Scene T K o h x (born G) y rid g A v u key b P mac mark name st κ N) (hM : M (born G) rid) {z₀ r₀ name₀}
    (s₀ : Stage o h x (born G) y 0 rid v u key b P mac mark M name st κ N name₀ 1 z₀ r₀) : ∀ n ≤ 28, ∃ r z name', runs o (later T K y r₀ n) z₀ = (r, z) ∧
      Stage o h x (born G) y 0 rid v u key b P mac mark M name st κ N name' (n + 1) z r ∧ ∀ i, z.w.log.Corrupt i ↔ z₀.w.log.Corrupt i
  | 0, _ => ⟨_, _, _, rfl, s₀, fun _ => .rfl⟩
  | 1, _ => let ⟨r, z, a, c, s⟩ := s₀.greet C hM; ⟨r, z, _, a, s, fun i => (c.2.2 i).1⟩
  | n + 2, hn => by
    obtain ⟨r, z, _, a, s, f⟩ := later_run C hM s₀ (n + 1) (by omega)
    obtain ⟨r', z', _, a', c, s', -⟩ := s.later C hM (by omega) (show n + 1 ≤ 27 by omega)
    exact ⟨r', z', _, (runs_then o a).trans a', s', fun i => (c.2.2 i).1.trans (f i)⟩
end
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
