import Graupel.Moves.Proof.JoinLost
import Graupel.Moves.Proof.MemoryTie
/-! # Across resharing, the join, from its requests -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After (rest staged_val sim_widen blank)
open Graupel.Proof.Up (beside)
open Graupel.Tamper (any above)
open scoped ENNReal
variable {E : Evaluator} {L : Line}

namespace Scene
/-! ## Before the change -/
/-- The states before the change: nothing but the corrupted parties, their shares and the record on coins. -/
def leftAt (b : L.Place → Book (Input E L)) (r : Toss.Record Wide.coins) : Left E L :=
  ⟨.start _, 0, fun _ => none, .start, fun _ => none, (b, fun _ => none, 0), r⟩
def storeAt (f : Seat L → RQ) : Store E L := ⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, f, fun _ => none, 0⟩
def lowAt (ρ : Deal.Record L × Deal.Stock L) : Low L := ({ Sums.Tries.start with deal := ρ.1 }, ρ.2, [])
/-- The game on sums before the change. -/
def earlySums (G : Scene E L) (x : Sums.Call L) (t : Low L) : PMF (x.Reply × Low L) :=
  if x.isEarly then G.sums x t else .pure (any x, t)
theorem padding_mark (G : Scene E L) (π : Ideal E L) (c i) :
    padding G.P (.run c (.mark i)) π = pure ((), update π.1 c ((π.1 c).mark i), π.2) := by
  rw [padding_run]
  simp only [Pad.idealHost, map_pure, merge_self, update_eq_self]
/-- The results of a request before the change. -/
def Soon (G : Scene E L) (T : Table) {α : Type} (a : α × Floor E L (Left E L)) (b : α × Table × Memory E L × Store E L)
    (w : Unit × Low L) : Prop := a.1 = b.1 ∧ ∃ ρ m r f, Early m ∧ Wide.Tied ρ.1 m ∧ a.2 = (G.keys, ρ, m, leftAt m.book r) ∧
  b.2 = (T, m, storeAt f) ∧ w.2 = lowAt ρ
attribute [local irreducible] each in
theorem early_step (G : Scene E L) (T : Table) (x : Both E L) (e : x.isEarly) {m r f} (h : Early m) (tie : Wide.Tied G.ρ.1 m) :
    (simJudge (beside (seen G.g G.junk) bottom.host) (beside (ownT G.g) (earlySums G))).J ((), lowAt G.ρ)
      (lefts G.F x (G.keys, G.ρ, m, leftAt m.book r)) (rights G.F x (T, m, storeAt f)) (G.Soon T) := by
  let j := simJudge (beside (seen G.g G.junk) bottom.host) (beside (ownT G.g) (earlySums G))
  let T₀ (w : Unit × Low L) : Prop := w.2 = lowAt G.ρ
  have less : ∀ (k k' : ℕ) w, k ≤ k' → T₀ w → T₀ w := fun _ _ _ _ => id
  have up (z) (h : Plain z) : j.Still (fun _ => T₀) 0 (table (.top z)) (Wide.top z) := by
    refine still_pure (G.top z) (fun _ => (lawWith_call ..).trans ?_) fun _ => lawWith_call ..
    rcases z with (_ | _ | _ | _) | _ <;> first | exact h.elim | rfl
  have ora {α : Type} {p : Above L (α × Memory E L × Left E L)} {p' : Below L (α × Memory E L × Store E L)}
      (u : j.J ((), lowAt G.ρ) p p' fun a b w => a.1 = b.1 ∧ (∃ r, a.2 = (m, leftAt m.book r)) ∧ b.2 = (m, storeAt f) ∧ T₀ w) :
      j.J ((), lowAt G.ρ) ((fun y => (y.1, G.keys, (G.ρ.1, G.ρ.2), y.2)) <$> p) ((fun y => (y.1, T, y.2)) <$> p') (G.Soon T) :=
    j.map u fun _ _ _ ⟨a, ⟨r, b⟩, c, d⟩ => ⟨a, G.ρ, m, r, f, h, tie, by rw [b], by rw [c], d⟩
  have still {α β : Type} {p : Above L α} {p'} (e : α → β) (u : j.Still (fun _ => T₀) 0 p p') :=
    ora (j.map (f := fun y => (e y, m, leftAt m.book r)) (f' := fun y => (e y, m, storeAt f)) (u 0 _ rfl)
      fun _ _ _ u => ⟨congrArg e u.1, ⟨r, rfl⟩, rfl, u.2⟩)
  have own (z) : j.Still (fun _ => T₀) 0 (table (.own z)) (cell (.seal z)) :=
    still_pure (G.g (.own z)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
  have sealing (st o) : j.Still (fun _ => T₀) 0 (G.codeL.commit st o (leftAt m.book r)) ((imitating ⟨G.F, T⟩).commit st o (storeAt f)) :=
    .read (S := Wide.seals caps engine) less (.start _) (cell' := Wide.sealed) (fun _ => .via less own _) st o
  rcases x with x | y; swap; · exact nomatch e
  cases x
  case ora z =>
    rcases z with _ | _ | _ | _ | _ | ⟨tid, l, p⟩ | _ | _ | _ | ⟨d, i, κ, a⟩ | _ | _
    iterate 4 exact still id (up _ trivial)
    · exact still (fun y : _ × _ × _ => (y.1, y.2.1)) (sealing _ _)
    · have c : j.Still (fun _ => T₀) 0 (table (.coin (tid, l, p))) (cell (.coin (tid, l, p))) :=
        still_pure (G.g (.coin (tid, l, p))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
      obtain ⟨C, u, -, -, rfl⟩ := h
      exact ora (j.map (j.map (j.mapL (c 0 _ rfl)
        (post := fun a b w => a.1 = b ∧ T₀ w) fun _ _ _ u => u) (post := fun (a : _ × Left E L) (b : _ × Store E L) w =>
          a.1 = b.1 ∧ (∃ r, a.2 = leftAt (Memory.early C u).book r) ∧ b.2 = storeAt f ∧ T₀ w)
        fun _ _ _ u => ⟨u.1, ⟨_, rfl⟩, rfl, u.2⟩)
        fun _ _ _ ⟨u, ⟨r, a⟩, b, c⟩ => ⟨u, ⟨r, congrArg _ a⟩, congrArg _ b, c⟩)
    iterate 2 exact still id (up _ trivial)
    · exact still (fun y : _ × _ × _ => (y.1, y.2.2)) (sealing _ _)
    · have c (z) : j.Still (fun _ => T₀) 0 (table (.gate z)) (cell (.gate z)) :=
        still_pure (G.g (.gate z)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
      exact still id fun k w u => j.mapL (j.mapL (Judge.Still.ask less c .start d i κ a k w u)
        (post := fun a b w => a.1 = b ∧ T₀ w) fun _ _ _ u => u) fun _ _ _ u => u
    iterate 2 exact still id (up _ trivial)
  case mark i =>
    have k := serve_early G.P G.codeL (x := .mark i) rfl h (leftAt m.book r)
    simp only [lefts, answering, rights, Code.serve] at k ⊢
    by_cases u : m.Free i.1 i.2 ∧ #(m.book i.1).marked + 1 < L.t i.1
    swap; · rw [if_neg u, if_neg u]; exact j.ret ⟨rfl, G.ρ, m, r, f, h, tie, rfl, rfl, rfl⟩
    rw [if_pos u] at k; rw [if_pos u, if_pos u]
    let m' : Memory E L := { m with book := m.booked i.1 (·.mark i.2), falling := some i }
    refine sim_of (.pure ()) (fun _ => ((some (G.κ.2 i), G.keys, (G.ρ.1.fall i, G.ρ.2), m', leftAt m'.book r), ()))
      (fun _ => ((some (G.κ.2 i), T, m', storeAt (update f i (G.κ.2 i))), lowAt (G.ρ.1.fall i, G.ρ.2))) ?_ ?_
      fun _ => ⟨rfl, _, m', r, _, k, tie.mark i, rfl, rfl, rfl⟩
    · simp only [leftCode, waiting]
      erw [padding_mark]
      exact Eq.symm (PMF.pure_map ..)
    · have e : lawWith (beside (ownT G.g) (earlySums G)) (below (.fall i)) (lowAt G.ρ) =
          .pure (some (G.κ.2 i), lowAt (G.ρ.1.fall i, G.ρ.2)) :=
        (lawWith_call ..).trans (law_fall (G := G) (t := lowAt G.ρ) rfl (tie.falls.2 ⟨u.1.2, u.2⟩))
      simp only [imitating, Functor.map_map]
      rw [lawWith_map, e]
      exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
  case finish =>
    have k : Early _ := serve_early G.P G.codeL (x := .finish) rfl h (leftAt m.book r)
    have t : Wide.Tied _ _ := tie.serve G.P G.codeL .finish (leftAt m.book r)
    refine j.ret ⟨rfl, G.ρ, _, r, f, k, t, ?_, rfl, rfl⟩
    dsimp only; split_ifs <;> rfl
  all_goals exact nomatch e
/-- The invariant holds after the change. -/
theorem inv_dealt (G : Scene E L) {m : Memory E L} {v : Deal.Record L} (h : Early m) (tie : Wide.Tied v m) (e : G.ρ.1 = v.dealt) (name r f) :
    G.Inv (m.dealt name) (leftAt m.book r) (storeAt f) (lowAt G.ρ) := by
  have g := h.dealt (P := G.P) name
  have t := e ▸ tie.dealt name
  obtain ⟨C, u, -, -, rfl⟩ := h
  exact ⟨g, ⟨⟨nofun, nofun⟩, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, fun _ _ => rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, nofun, nofun⟩, ⟨rfl, nofun, nofun, ⟨[], .nil, nofun, by simp [storeAt], rfl⟩, nofun⟩,
    ⟨nofun, nofun, nofun⟩, ⟨rfl, nofun, nofun, nofun, nofun, nofun, fun _ _ _ c => (nomatch c.1), nofun, nofun, nofun, t.fallen, rfl, rfl,
      fun i q => (t.held i).trans q⟩⟩

/-! ## The whole games on one table -/
variable (S : Source) (F : Primitives E) (rel : Bool)
attribute [local irreducible] Tamper.Change.passes each rest in
theorem worth_joined (h : Goals E L) (n : ∀ c : L.Place, 0 < L.t c) (g junk) (B) : (Game.fix (idealPads L S F rel) (seen g junk)).worth B ≤
    (((Sums.sums L E S rel).fix (lowT g)).under (imitate L S F) (ownT g)).worth B := by
  let G (κ ρ) : Scene E L := ⟨F, κ, ρ, g, junk⟩
  let M := (Sums.sums L E S rel).fix (lowT g)
  have early (b κ ρ x t) : M.host (.inl (.inl x)) (.inl (b, κ, t)) = (earlySums (G κ ρ) x t).map fun r => (r.1, .inl (b, κ, r.2)) := by
    refine (congrArg _ (raise_map ..)).trans ((fixed_map ..).trans ?_)
    unfold earlySums; dsimp only; split_ifs
    · exact (congrArg _ ((congrArg _ ((raise_map ..).trans (congrArg _ (real_via ..)))).trans (fixed_map ..))).trans (PMF.map_comp ..)
    · exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
  let Pre (b : Bool) (t : Floor E L (Left E L)) (t' : Table × Memory E L × Store E L) (w : Unit × M.σ) : Prop :=
    ∃ κ ρ m r f T, Early m ∧ Wide.Tied ρ.1 m ∧ t = (κ, ρ, m, leftAt m.book r) ∧ t' = (T, m, storeAt f) ∧
      w.2 = .inl (b, κ, lowAt ρ) ∧ (∀ y, fill y T = fill y (.above κ.table)) ∧ (b → T = .above κ.table)
  have run (p b t t' u) (q : Pre b t t' ((), u)) : val (bottom.under (idealPads L S F rel) (seen g junk)).host
      (bottom.under (idealPads L S F rel) (seen g junk)).fin p (.inl (b, t), ()) ≤
      val (M.under (imitate L S F) (ownT g)).host (M.under (imitate L S F) (ownT g)).fin p (.inl (b, t'), u) := by
    let j := simJudge (beside (seen g junk) bottom.host) (beside (ownT g) M.host)
    refine staged_val bottom (seen g junk) M (ownT g) Pre (fun _ => rfl) ?_ ?_ ?_ p b t t' () u q
    · rintro b x _ _ ⟨⟨⟩, _⟩ ⟨κ, ρ, m, r, f, T, a1, a2, rfl, rfl, ⟨⟩, e1, e2⟩
      beta_reduce
      by_cases c : x.isEarly
      swap
      · rw [if_neg c, if_neg c]; exact j.ret ⟨rfl, κ, ρ, m, r, f, T, a1, a2, rfl, rfl, rfl, e1, e2⟩
      rw [if_pos c, if_pos c]
      refine j.mono (sim_widen (μ := M.σ) (fun t => .inl (b, κ, t)) (early b κ ρ) (ownT g) (early_step (G κ ρ) T x c a1 a2)) ?_
      rintro a a' w ⟨_, e, u, ρ, m, r, f, a1, a2, a3, a4, rfl⟩
      exact ⟨u, κ, ρ, m, r, f, T, a1, a2, a3, a4, e, e1, e2⟩
    · rintro c _ _ ⟨⟨⟩, _⟩ ⟨κ, ρ, m, r, f, T, a1, a2, rfl, rfl, ⟨⟩, e1, -⟩
      refine sim_of (S.draw c (above κ)) (fun y => ((y.1, After.put κ y, ρ, m, leftAt m.book r), ()))
        (fun y => ((y.1, fill y.1 T, m, storeAt f), .inl (true, After.put κ y, lowAt ρ))) rfl ?_
        fun y => ⟨rfl, _, ρ, m, r, f, _, a1, a2, rfl, rfl, rfl, fun y' => e1 y', fun _ => e1 y.1⟩
      have e : M.host (.inr c) (.inl (false, κ, lowAt ρ)) =
        (S.draw c (above κ)).map fun y => (some y.1, .inl (true, After.put κ y, lowAt ρ)) := rfl
      exact (lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans e)).trans (PMF.map_comp ..))
    · rintro d _ _ ⟨⟨⟩, _⟩ ⟨κ, ρ, m, r, f, _, a1, a2, rfl, rfl, ⟨⟩, -, e2⟩
      obtain rfl := e2 rfl
      let G' := G (d.1.low κ) (ρ.1.dealt, ρ.2.changed d.1.shares)
      refine sim_of (.pure ()) (fun _ => ((d.1.passes κ, G'.keys, G'.ρ, m.dealt d.2, leftAt m.book r), ()))
        (fun _ => ((true, G'.P.T, m.dealt d.2, storeAt f), .inr (d.1.passes κ, G'.keys, lowAt G'.ρ))) (Eq.symm (PMF.pure_map ..)) ?_
        fun _ u => ⟨rfl, fun p => ?_⟩
      · exact (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))))
      have u : d.1.passes κ = true := u
      dsimp only; rw [u]
      exact h.late S rel G' p ⟨_, _, _, (m.dealt d.2).freed, _, rfl, rfl, inv_dealt G' a1 a2 rfl d.2 r f⟩
  let top (z : Top) := g (.top z)
  obtain ⟨κ₀, -⟩ := (fixed top (Two.Up.start engine)).support_nonempty
  let ρ (κ : Up.Keys engine) (a) : Deal.Record L × Deal.Stock L := (.start, .start (ringElement κ.x') a)
  have e : (Game.fix (idealPads L S F rel) (seen g junk)).first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
      .pure (blank κ.table.toPublic, .inl (false, κ, ρ κ a, .start, leftAt (fun _ => .start) (.start _))) :=
    (fixed_raise (G κ₀ (ρ κ₀ 0)) _).trans ((congrArg _ (_root_.map_bind ..)).trans ((fixed_bind ..).trans rfl))
  have e' : M.first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
      .pure (blank κ.table.toPublic, .inl (false, κ, lowAt (ρ κ a))) :=
    (congrArg _ ((raise_map ..).trans ((congrArg _ (Common.via_bind ..)).trans (_root_.map_bind ..)))).trans ((fixed_bind ..).trans rfl)
  refine le_of_le_of_eq ?_ (Up.first_under M (imitate L S F) (ownT g) _).symm
  rw [Up.Fix.worth, e, e']
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun k u => ?_) (avg_bind ..).symm)
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => ?_) (avg_bind ..).symm)
  refine (avg_pure ..).trans_le (le_of_le_of_eq ((val_bottom ..).trans_le ?_) (avg_pure ..).symm)
  have up {α : Type} (z t) (k : _ → Prog _ _ α) (φ) : val (beside (ownT g) M.host) φ (.ask (.inl (.inl (.inl (.ora z)))) k) (.inl (false, t)) =
      val (beside (ownT g) M.host) φ (k (top z)) (.inl (false, t)) := (val_ask ..).trans (avg_pure ..)
  refine le_of_le_of_eq (run _ false _ (.above ⟨blank k.table.toPublic, k.table.A, k.table.a, k.table.a'⟩, .start, storeAt 0) _
    ⟨_, _, .start, _, _, _, early_start n, tied_start, rfl, rfl, rfl, fun _ => rfl, nofun⟩) (Eq.symm ?_)
  rw [← Falls.Wide.start_table u]
  exact (up ..).trans ((up ..).trans ((up ..).trans (val_ret ..)))

/-! ## One table for both games -/
abbrev Joint (L : Line) := Table' L ⊕ Bytes
abbrev Joint.Ans : Joint L → Type := Two Table'.Ans fun _ => Digest
def Joint.law : (z : Joint L) → PMF z.Ans := laws Table'.law fun _ => unif Digest
instance jointCountable : ∀ z : Joint L, Countable z.Ans
  | .inl (.top z) => Up.Sums.top_countable z
  | .inl (.own (.inl _)) => inferInstanceAs (Countable Dig)
  | .inl (.own (.inr _)) => inferInstanceAs (Countable (Dig × Rounded))
  | .inl (.place ⟨_, _, _, u, _⟩) => by cases u <;> infer_instance
  | .inl (.deal (.inl _)) => inferInstanceAs (Countable Point)
  | .inl (.deal (.inr _)) => inferInstanceAs (Countable Deal.Blinds)
  | .inl (.seal _) | .inl (.coin _) | .inl (.gate _) | .inl (.pad ..) | .inl (.fresh _) | .inr _ => inferInstance
def leftSpot : Table' L → Joint L
  | .top (.inl (.inr (.tau x))) => .inr x
  | .fresh k => .inl (.top (.inl (.inr (.tau (point k)))))
  | z => .inl z
def leftTables : Up.Part (idealPads L S F rel) (Joint.law (L := L)) where
  e := leftSpot
  m | .top (.inl (.inl _)) | .top (.inl (.inr (.tau _))) | .top (.inl (.inr (.name ..))) | .top (.inl (.inr (.gen _))) | .top (.inr _)
    | .seal _ | .own _ | .coin _ | .gate _ | .pad .. | .place _ | .deal _ | .fresh _ => id
  inj := by
    rintro (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _) (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _) h <;>
      simp only [leftSpot, Sum.inl.injEq, Sum.inr.injEq, Table'.top.injEq, Sign.Label.tau.injEq, reduceCtorEq] at h <;>
      first | exact congrArg _ (point_inj h) | exact h | rw [h]
  law := by rintro (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _) <;> exact PMF.map_id _
def rightTables : Up.Part ((imitate L S F).comp (Sums.sums L E S rel)) (Joint.law (L := L)) where
  e | .inl (.seal z) => .inl (.own z) | .inl (.gate z) => .inl (.gate z) | .inl (.pad c z) => .inl (.pad c z) | .inl (.coin z) => .inl (.coin z)
    | .inr (.inl z) => .inl (.top z) | .inr (.inr (.inl z)) => .inl (.place z) | .inr (.inr (.inr z)) => .inl (.deal z)
  m | .inl (.seal _) | .inl (.gate _) | .inl (.pad ..) | .inl (.coin _) | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr _)) => id
  inj := by rintro ((_ | _ | _ | _) | _ | _ | _) ((_ | _ | _ | _) | _ | _ | _) h <;> cases h <;> rfl
  law := by rintro ((_ | _ | _ | _) | _ | _ | _) <;> exact PMF.map_id _
end Scene
open Scene in
theorem joins_of (goal : ∀ E L (G : Scene E L) x, (∀ i, x ≠ .mark i) → G.Goal x) (mark : ∀ E L (G : Scene E L) i, G.Marks i)
    (deal : ∀ E L (G : Scene E L) y, G.Deals y) : Joins := fun L S E F rel B n => by
  beta_reduce
  rw [← chance_comp]
  refine Up.compare' (leftTables S F rel) (rightTables S F rel) B B fun g => ?_
  convert worth_joined S F rel ⟨goal E L, mark E L, deal E L⟩ (fun c => (n c).1) (fun z => g (.inl z)) (fun x => g (.inr x)) B using 2
  · congr 1; funext z; rcases z with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  · refine (Up.fix_comp ..).trans (congrArg₂ (fun a b => ((Sums.sums L E S rel).fix a).under (imitate L S F) b) (funext fun z => ?_)
      (funext fun z => ?_))
    · rcases z with _ | _ | _ <;> rfl
    · cases z <;> rfl
end Graupel.Reshare.Moves.Wide
