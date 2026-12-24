import MoulinMajority.Sealed.Adaptive.Moves.Proof.Plan
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Labels
import MoulinMajority.Sealed.Proof.Names
/-! # Names: the calls on run keys and seeds, and the games between `lazily false` and `lazily true`

`ser` answers the calls below the game. `numbered` takes the names from a list that is drawn ahead and used in order. `veiled` is the
host of Hide, whose private values lie under the numbers. An identifier gets its number when it is listed. The tools that name no party come from
the proof for static corruption. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Naming
open Classical Finset Function Common Common.Hop
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
export MoulinMajority.Sealed.Naming (Op worth worth_ask worth_ret worth_draw enter num num_get num_at enter_at get_inj num_of_get enter_get enter_nodup mem_enter lookup_mem
  lookup_none cell_le Paired Once heq_none map_cast pass resists plus plus_assoc plus_comm plus_zero plus_self plus_cancel avg_name avg_shifts after
  after_ask cell_same ins sub_ins entered serve_at aside_only quiet_alone Only only_iff worth_le_one finite clash
  Op.now Op.one Op.map Op.run_map Op.val_map Op.avg_val Op.val_le Op.all_true Op.val_const Only.via Only.serve)
export MoulinMajority.Linking.Guess (put put_self put_ne)
variable {G : Setup} {M : ℕ} {α σ : Type}

/-! ## The calls below the game -/
abbrev Below₀ (G : Setup) : Cell G ⊕ Ora → Type := Two Cell.Ans Ora.Ans
def law₀ (G : Setup) : (z : Cell G ⊕ Ora) → PMF (Below₀ G z) := laws Cell.law Ora.law
abbrev Low₀ (G : Setup) := Prog (Cell G ⊕ Ora) (Below₀ G)
def up₀ (p : Cells G α) : Low₀ G α := p.via fun c => .ask (.inl c) .ret
inductive Ser (G : Setup)
  | aid (x : Aid G) | table (rid : Dig) (a b : Party G) | listed (rid : Dig) | known (x : Sown G) | ora (z : Ora) | side (z : Ora)
abbrev Ser.Ans : Ser G → Type | aid x => x.Ans | table .. => PairStreams | listed _ | known _ => Bool | ora z => z.Ans | side z => z.Ans
def Ser.marked : Ser G → Bool | ora _ | aid (.ask _) | aid (.cell _) | aid (.runKey ..) | aid (.seedsOf ..) => true | _ => false
/-- The streams from a to b in a session whose identifier is listed. -/
def tabled (late : Bool) (u : Shelf G) (rid : Dig) (a b : Party G) : Cells G PairStreams :=
  if late ∨ ¬ u.Listed rid (pairOf a b) then read (.streams rid a b) else do read (.base (.streams (← read (.key rid (pairOf a b))) (nums none ∅ a b)))
def ser (late : Bool) : (x : Ser G) → Shelf G → Low₀ G (x.Ans × Shelf G)
  | .aid x, u => up₀ (x.under late u)
  | .table rid a b, u => (·, u) <$> if (u.listed.lookup rid).isSome then up₀ (tabled late u rid a b) else pure 0
  | .listed rid, u => pure ((u.listed.lookup rid).isSome, u)
  | .known x, u => pure ((u.sown.lookup x).isSome, u)
  | .ora z, u | .side z, u => .ask (.inr z) fun y => .ret (y, u)
def serGame (G : Setup) (late : Bool) : Game Unit (Ser.Ans (G := G)) Bool := .on (law₀ G) (pure ((), {})) (ser late) fun b _ => pure b
/-- The cells that a caller does not read itself. -/
def Barred : Cell G → Prop
  | .key .. | .bindKey .. | .streams .. | .seeds .. | .bindSeed .. | .dither .. | .base (.bindSeed ..) | .base (.dither ..) | .base (.streams ..)
  | .base (.bindKey ..) => True
  | _ => False
def Ser.barred : Ser G → Bool | aid (.cell c) => decide (Barred c) | _ => false
def Ser.rid : Ser G → Option Dig | aid (.list rid _) => some rid | _ => none
def Ser.sown : Ser G → Option (Sown G) | aid (.bindSeed x _) => some x | _ => none
structure Plain (B : Caller (Ser.Ans (G := G))) (M : ℕ) : Prop where
  (cells : Law.Calls Ser.barred (B ()) 0) (rids : MoulinMajority.Sealed.Few Ser.rid (B ()) ∅ M) (sown : MoulinMajority.Sealed.Few Ser.sown (B ()) ∅ M)

/-! ## Names by number -/
/-- The run keys of the identifier with a number, and the seeds of the draw and hash with a number. -/
abbrev Handle (G : Setup) (M : ℕ) := (Fin M × Party G × Party G) ⊕ (Fin M × Party G × Fin 64)
abbrev Names (G : Setup) (M : ℕ) := Handle G M → Dig
abbrev Listing (G : Setup) := List (Dig × Finset (Party G))
/-- The list l after the order to list the parties s under rid, where those of F have fallen. -/
def listing (l : Listing G) (F : List (Party G)) (rid : Dig) (s : Finset (Party G)) : Listing G :=
  if (l.lookup rid).isSome then l else (rid, s \ F.toFinset) :: l
/-- The pair is listed under rid. -/
def Within (l : Listing G) (rid : Dig) (p : Party G × Party G) : Prop := ∃ s ∈ l.lookup rid, p.1 ∈ s ∧ p.2 ∈ s
/-- The number of the seeds of party i from the draw r on the hash th. -/
def sownAt (M : ℕ) (l : List (Sown G)) (i : Party G) (r : Source) (th : Dig) : Option (Fin M) :=
  (l.find? fun x => (x.i, x.s, x.th) = (i, r, th)).bind (num M l)
structure Held (G : Setup) (M : ℕ) where (f : Names G M) (u : Shelf G := {}) (rids : List Dig := []) (sown : List (Sown G) := [])
/-- The direction of the pair p that the labels name. -/
def way (p : Party G × Party G) (n : Labels G) : Party G × Party G := if n = nums none ∅ p.1 p.2 then p else p.swap
theorem way_pair (a b : Party G) : way (pairOf a b) (nums none ∅ a b) = (a, b) := by
  unfold way pairOf
  rcases le_total a b with l | l
  · rw [min_eq_left l, max_eq_right l, if_pos rfl]
  · rw [min_eq_right l, max_eq_left l]
    by_cases e : a = b
    · subst e; simp
    · rw [if_neg (nums_swap e)]; rfl
def at₁ (c : Cell G) (s : σ) : Op (Below₀ G) (c.Ans × σ) := .one (.inl c) (·, s)
def _root_.MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Shelf.meets (u : Shelf G) (s : σ) : (x : Spot G) → Op (Below₀ G) (x.Ans × σ)
  | .streams rk n => (u.keys.find? fun z => z.2.2 = rk ∧ z.2.1 = pairOf z.2.1.1 z.2.1.2 ∧ (n = nums none ∅ z.2.1.1 z.2.1.2 ∨ n = nums none ∅ z.2.1.2 z.2.1.1)).elim
      (at₁ (.base (.streams rk n)) s) fun z => at₁ (.streams z.1 (way z.2.1 n).1 (way z.2.1 n).2) s
  | .bindKey rk rid n => (u.keys.find? fun z => z.2.2 = rk ∧ n = nums none ∅ z.2.1.1 z.2.1.2).elim (at₁ (.base (.bindKey rk rid n)) s) fun z => at₁ (.bindKey z.1 rid z.2.1) s
  | .bindSeed y n i c => (u.seed y i c).elim (at₁ (.base (.bindSeed y n i c)) s) fun x => at₁ (.bindSeed { x with nonce := n } c) s
  | .dither y rid salt i c => (u.seed y i c).elim (at₁ (.base (.dither y rid salt i c)) s) fun x => at₁ (.dither { x with rid := rid } salt c) s
  | x => at₁ (.base x) s
def numbered (late : Bool) : (x : Ser G) → Held G M → Op (Below₀ G) (x.Ans × Held G M)
  | .ora z, s | .side z, s => .one (.inr z) (·, s)
  | .listed rid, s => .now ((s.u.listed.lookup rid).isSome, s)
  | .known x, s => .now ((s.u.sown.lookup x).isSome, s)
  | .table rid a b, s => if Within s.u.listed rid (pairOf a b) then (num M s.rids rid).elim (.now (0, s)) fun k =>
        if late then at₁ (.streams rid a b) s else at₁ (.base (.streams (s.f (.inl (k, pairOf a b))) (nums none ∅ a b))) s
    else if (s.u.listed.lookup rid).isSome then at₁ (.streams rid a b) s else .now (0, s)
  | .aid (.list rid S), s => .now ((), { s with rids := enter M s.rids rid, u.listed := listing s.u.listed s.u.fallen rid S })
  | .aid (.bindKey rid p), s => if Within s.u.listed rid p then (num M s.rids rid).elim (.now (0, s)) fun k =>
        if late then at₁ (.bindKey rid rid p) s else at₁ (.base (.bindKey (s.f (.inl (k, p))) rid (nums none ∅ p.1 p.2))) s
    else .now (0, s)
  | .aid (.showKey rid p), s => if Within s.u.listed rid p then
      (num M s.rids rid).elim (.now (0, s)) fun k => .now (s.f (.inl (k, p)), { s with u.keys := s.u.keys ++ [(rid, p, s.f (.inl (k, p)))] })
    else .now (0, s)
  | .aid (.runKey rid p), s => if Within s.u.listed rid p then .now ((s.u.keys.find? fun z => (z.1, z.2.1) = (rid, p)).elim 0 (·.2.2), s)
    else if Opened s.u.fallen p then at₁ (.key rid p) s else .now (0, s)
  | .aid (.bindSeed x c), s => if s.u.Free x ∧ x.i ∉ s.u.fallen then (num M (enter M s.sown x) x).elim (.now (0, s)) fun k =>
      let s := { s with sown := enter M s.sown x, u.sown := s.u.sown ++ [(x, fun c => s.f (.inr (k, x.i, c)))] }
      if late then at₁ (.bindSeed x c) s else at₁ (.base (.bindSeed (s.f (.inr (k, x.i, c))) x.nonce (G.point x.i) c)) s
    else .now (0, s)
  | .aid (.showSeed x c), s => .now ((s.u.sown.lookup x).elim (0, s) fun y => (y c, { s with u.released := (x.i, x.rid, c) :: s.u.released }))
  | .aid (.addSeeds x y c), s => .now (match s.u.sown.lookup x, s.u.sown.lookup y with
      | some a, some b => if (x.i, x.rid) = (y.i, y.rid) then fun k => a c k ^^^ b c k else 0 | _, _ => 0, s)
  | .aid (.seedsOf i r th), s => if i ∈ s.u.fallen then
      (sownAt M s.sown i r th).elim (at₁ (.seeds i r th) s) fun k => .now (fun c => s.f (.inr (k, i, c)), s)
    else .now (0, s)
  | .aid (.dither x salt c), s => (s.u.sown.lookup x).elim (.now (0, s)) fun y =>
      if late then at₁ (.dither x salt c) s else at₁ (.base (.dither (y c) x.rid salt (G.point x.i) c)) s
  | .aid (.cell c), s => at₁ c s
  | .aid (.ask x), s => if late then s.u.meets s x else at₁ (.base x) s
  | .aid (.setStreams ..), s | .aid (.setDither ..), s => .now ((), s)
  | .aid (.fall j), s => .now ((), { s with u.fallen := s.u.fallen ++ [j] })
/-- The chance with the names f. -/
def byNumber (late : Bool) (B : Caller (Ser.Ans (G := G))) (f : Names G M) : ℝ≥0∞ :=
  worth (law₀ G) (numbered late) (fun a _ => indB a) (B ()) { f := f } fun _ => none
/-- Names may be drawn ahead and used in order. -/
def Planted : Prop := ∀ (G : Setup) M (B : Caller (Ser.Ans (G := G))) late, Plain B M →
  (serGame G late).chance B = (avg (unif (Names G M)) (byNumber late B)).toReal

/-! ## The host of Hide -/
/-- What a call names beside the run key or the seed. -/
inductive Rest (G : Setup)
  | streams (n : Labels G) | bindKey (rid : Dig) (p : Labels G) | bindSeed (nonce : Dig) (i : ℕ) (c : Fin 64)
  | dither (rid salt : Dig) (i : ℕ) (c : Fin 64)
abbrev Rest.Ans : Rest G → Type | streams .. => PairStreams | bindKey .. | bindSeed .. => Bind | dither .. => Eight
def Rest.point (n : Dig) : Rest G → Spot G
  | streams a => .streams n a | bindKey rid p => .bindKey n rid p | bindSeed u i c => .bindSeed n u i c
  | dither rid salt i c => .dither n rid salt i c
theorem Rest.ans (n : Dig) (r : Rest G) : (r.point n).Ans = r.Ans := by cases r <;> rfl
def Rest.law (r : Rest G) : PMF r.Ans := (r.point 0).law.map (cast (r.ans 0))
def may : Handle G M → Rest G → Prop
  | .inl h, .streams n => h.2 = pairOf h.2.1 h.2.2 ∧ (n = nums none ∅ h.2.1 h.2.2 ∨ n = nums none ∅ h.2.2 h.2.1)
  | .inl h, .bindKey _ n => n = nums none ∅ h.2.1 h.2.2
  | .inr h, .bindSeed _ i c | .inr h, .dither _ _ i c => G.point h.2.1 = i ∧ h.2.2 = c
  | _, _ => False
theorem pair_turn (a b : Party G) : pairOf b a = pairOf a b := by unfold pairOf; rw [min_comm, max_comm]
theorem pair_pair (a b : Party G) : pairOf a b = pairOf (pairOf a b).1 (pairOf a b).2 := by
  unfold pairOf; rw [min_eq_left min_le_max, max_eq_right min_le_max]
theorem may_table {k : Fin M} {a b : Party G} : may (.inl (k, pairOf a b)) (.streams (nums none ∅ a b)) := by
  refine ⟨pair_pair a b, ?_⟩
  unfold pairOf
  rcases le_total a b with l | l
  · exact .inl (by rw [min_eq_left l, max_eq_right l])
  · exact .inr (by rw [min_eq_right l, max_eq_left l])
abbrev Wide (G : Setup) (M : ℕ) : (Cell G ⊕ Ora) ⊕ Handle G M × Rest G → Type := Two (Below₀ G) fun z => z.2.Ans
def wideLaw (G : Setup) (M : ℕ) : (z : (Cell G ⊕ Ora) ⊕ Handle G M × Rest G) → PMF (Wide G M z) := laws (law₀ G) fun z => z.2.law
/-- The numbered identifiers and draws, the released places, the keys that were shown, the listed parties and the fallen ones. -/
structure Pub (G : Setup) where
  (rids : List Dig := []) (sown : List (Sown G) := []) (released : List (Party G × Dig × Fin 64) := []) (shown : List (Dig × Party G × Party G) := [])
  (listed : Listing G := []) (fallen : List (Party G) := [])
def Pub.Out (u : Pub G) : Handle G M → Prop
  | .inl h => ∃ rid ∈ u.rids[h.1]?, (rid, h.2) ∈ u.shown
  | .inr h => ∃ x ∈ u.sown[h.1]?, x.i = h.2.1 ∧ ((x.i, x.rid, h.2.2) ∈ u.released ∨ x.i ∈ u.fallen)
abbrev Kept (G : Setup) (M : ℕ) := Names G M × Pub G
def reader (b : Bool) (s : Kept G M) (n : Dig) (r : Rest G) : Option (Handle G M) :=
  if u : ∃ h, s.2.Out h ∧ s.1 h = n ∧ may h r then some u.choose else if u : b ∧ ∃ h, s.1 h = n ∧ may h r then some u.2.choose else none
def at₂ (c : Cell G) (s : σ) : Op (Wide G M) (c.Ans × σ) := .one (.inl (.inl c)) (·, s)
def own' (h : Handle G M) (r : Rest G) (s : σ) : Op (Wide G M) (r.Ans × σ) := .one (.inr (h, r)) (·, s)
def rd (n : Dig) (r : Rest G) (s : σ) : Option (Handle G M) → Op (Wide G M) (r.Ans × σ)
  | some h => own' h r s
  | none => .one (.inl (.inl (.base (r.point n)))) fun y => (cast (r.ans n) y, s)
def Pub.Free (u : Pub G) (x : Sown G) : Prop := ∀ z ∈ u.sown, (z.i, z.s, z.th) = (x.i, x.s, x.th) → z = x
def veiled (b : Bool) : (x : Ser G) → Kept G M → Op (Wide G M) (x.Ans × Kept G M)
  | .ora z, s | .side z, s => .one (.inl (.inr z)) (·, s)
  | .listed rid, s => .now ((s.2.listed.lookup rid).isSome, s)
  | .known x, s => .now ((num M s.2.sown x).isSome, s)
  | .table rid a c, s => if Within s.2.listed rid (pairOf a c) then
      (num M s.2.rids rid).elim (.now (0, s)) fun k => own' (.inl (k, pairOf a c)) (.streams (nums none ∅ a c)) s
    else if (s.2.listed.lookup rid).isSome then at₂ (.streams rid a c) s else .now (0, s)
  | .aid (.list rid S), s => .now ((), s.1, { s.2 with rids := enter M s.2.rids rid, listed := listing s.2.listed s.2.fallen rid S })
  | .aid (.bindKey rid p), s => if Within s.2.listed rid p then
      (num M s.2.rids rid).elim (.now (0, s)) fun k => own' (.inl (k, p)) (.bindKey rid (nums none ∅ p.1 p.2)) s
    else .now (0, s)
  | .aid (.showKey rid p), s => if Within s.2.listed rid p then
      (num M s.2.rids rid).elim (.now (0, s)) fun k => .now (s.1 (.inl (k, p)), s.1, { s.2 with shown := (rid, p) :: s.2.shown })
    else .now (0, s)
  | .aid (.runKey rid p), s => if Within s.2.listed rid p then
      .now (if (rid, p) ∈ s.2.shown then (num M s.2.rids rid).elim 0 fun k => s.1 (.inl (k, p)) else 0, s)
    else if Opened s.2.fallen p then at₂ (.key rid p) s else .now (0, s)
  | .aid (.bindSeed x c), s => if s.2.Free x ∧ x.i ∉ s.2.fallen then (num M (enter M s.2.sown x) x).elim (.now (0, s)) fun k =>
      own' (.inr (k, x.i, c)) (.bindSeed x.nonce (G.point x.i) c) (s.1, { s.2 with sown := enter M s.2.sown x })
    else .now (0, s)
  | .aid (.showSeed x c), s => .now ((num M s.2.sown x).elim (0, s) fun k =>
      (s.1 (.inr (k, x.i, c)), s.1, { s.2 with released := (x.i, x.rid, c) :: s.2.released }))
  | .aid (.addSeeds x y c), s => .now (match num M s.2.sown x, num M s.2.sown y with
      | some k, some k' => if (x.i, x.rid) = (y.i, y.rid) then fun j => s.1 (.inr (k, x.i, c)) j ^^^ s.1 (.inr (k', y.i, c)) j else 0
      | _, _ => 0, s)
  | .aid (.seedsOf i r th), s => if i ∈ s.2.fallen then
      (sownAt M s.2.sown i r th).elim (at₂ (.seeds i r th) s) fun k => .now (fun c => s.1 (.inr (k, i, c)), s)
    else .now (0, s)
  | .aid (.dither x salt c), s => (num M s.2.sown x).elim (.now (0, s)) fun k => own' (.inr (k, x.i, c)) (.dither x.rid salt (G.point x.i) c) s
  | .aid (.cell c), s => at₂ c s
  | .aid (.ask (.streams n a)), s => rd n (.streams a) s (reader b s n (.streams a))
  | .aid (.ask (.bindKey n rid p)), s => rd n (.bindKey rid p) s (reader b s n (.bindKey rid p))
  | .aid (.ask (.bindSeed n u i c)), s => rd n (.bindSeed u i c) s (reader b s n (.bindSeed u i c))
  | .aid (.ask (.dither n rid salt i c)), s => rd n (.dither rid salt i c) s (reader b s n (.dither rid salt i c))
  | .aid (.ask x), s => at₂ (.base x) s
  | .aid (.setStreams ..), s | .aid (.setDither ..), s => .now ((), s)
  | .aid (.fall j), s => .now ((), s.1, { s.2 with fallen := s.2.fallen ++ [j] })
def hidden' (b : Bool) (B : Caller (Ser.Ans (G := G))) (f : Names G M) : ℝ≥0∞ :=
  worth (wideLaw G M) (veiled b) (fun a _ => indB a) (B ()) (f, {}) fun _ => none
/-- With unequal names, the early game is world true, and world false is the late game. -/
def EarlyIs : Prop := ∀ (G : Setup) M (B : Caller (Ser.Ans (G := G))) (f : Names G M), Injective f → Law.Calls Ser.barred (B ()) 0 →
  byNumber false B f ≤ hidden' true B f
def LateIs : Prop := ∀ (G : Setup) M (B : Caller (Ser.Ans (G := G))) (f : Names G M), Injective f → Law.Calls Ser.barred (B ()) 0 →
  hidden' false B f ≤ byNumber true B f

/-! ## Listings -/
variable {l : Listing G} {F : List (Party G)} {rid r : Dig} {S : Finset (Party G)} {p : Party G × Party G}
theorem Within.some (h : Within l r p) : (l.lookup r).isSome := by obtain ⟨s, e, -⟩ := h; rw [Option.mem_def.1 e]; rfl
/-- A listing stays as it was made. -/
theorem listing_old (h : (l.lookup r).isSome) : (listing l F rid S).lookup r = l.lookup r := by
  unfold listing; split
  · rfl
  · next u => rw [List.lookup_cons, beq_false_of_ne fun e : r = rid => u (e ▸ h)]
theorem Within.listing (h : Within l r p) : Within (listing l F rid S) r p := by unfold Within; rwa [listing_old h.some]
/-- A pair that is newly listed has no fallen end. -/
theorem within_listing (h : Within (listing l F rid S) r p) : Within l r p ∨ r = rid ∧ ¬ Opened F p := by
  unfold listing at h; split at h
  · exact .inl h
  by_cases e : r = rid
  · subst e
    obtain ⟨s, m, a, b⟩ := h
    rw [List.lookup_cons, beq_self_eq_true] at m; cases m
    exact .inr ⟨rfl, fun o => o.elim (fun o => (mem_sdiff.1 a).2 (List.mem_toFinset.2 o)) fun o => (mem_sdiff.1 b).2 (List.mem_toFinset.2 o)⟩
  · unfold Within at h; rw [List.lookup_cons, beq_false_of_ne e] at h; exact .inl h
theorem sownAt_some {l : List (Sown G)} {i s th} {k : Fin M} (e : sownAt M l i s th = some k) : ∃ x, l[k.1]? = some x ∧ (x.i, x.s, x.th) = (i, s, th) := by
  obtain ⟨x, a, b⟩ := Option.bind_eq_some_iff.1 e
  have v := List.find?_some a
  exact ⟨x, num_get b, of_decide_eq_true v⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Naming
