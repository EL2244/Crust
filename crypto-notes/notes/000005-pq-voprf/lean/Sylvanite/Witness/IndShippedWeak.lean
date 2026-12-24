import Sylvanite.Witness.IndShippedKit
import Sylvanite.Spec.Ind.ShippedExchange
/-!
Weakened clients do not realise the ideal client of Spec/Ind/Shipped.lean, or pass the limit. `base` is the ideal
client with its simulator over a toy core, in which a key is valid if it equals its reference, a request shows
reference and lengths, and `[1]` is the right response. Each variant changes it in one place.
-/
open Aeneas Aeneas.Std sylvanite_bridge Function
namespace Sylvanite.Ind.Shipped.Weak
open Final hiding Bytes
open Final.Model Tok Tok.Engine holder
variable {Q : Type} {R : Q → Type} {M : Model Q R} {X α β D Leak : Type}
set_option maxHeartbeats 2000000

def ans : ∀ q : Core Unit, q.Ans Unit
  | .load (.full pk r) => ([], r.filter (· = pk))
  | .load (.short x r) => ([], if x = r then some r else none)
  | .start r _ l => ([], r.map (· ++ l.map (BitVec.ofNat 8)))
  | .finish _ y => ([], if y = [1] then some [] else none)
  | .value r _ _ x => r ++ x

noncomputable abbrev M₀ : Model Empty Empty.elim := fixed fun q => q.elim

def det : Sim M₀ Unit Unit α → Option α
  | .pure a => some a
  | .query (.inr q) k => det (k (ans q))
  | .query (.inl (.inl e)) _ => e.elim
  | .query (.inl (.inr e)) _ => e.elim
  | .sample .. => none

theorem det_bind (c : Sim M₀ Unit Unit α) (f : α → Sim M₀ Unit Unit β) : det (c >>= f) = (det c).bind (det <| f ·) := by
  induction c with
  | pure a => rfl
  | query q k ih => rcases q with (e | e) | q; exacts [e.elim, e.elim, ih _]
  | sample => rfl
theorem det_map (c : Sim M₀ Unit Unit α) (f : α → β) : det (f <$> c) = (det c).map f := by
  rw [map_eq_pure_bind, det_bind]; cases det c <;> rfl
theorem det_pure (a : α) : det (pure a) = some a := rfl
theorem det_pure' (a : α) : det (.pure a) = some a := rfl
theorem det_call (q : Core Unit) : det (call (M := M₀) (RG := Core.Ans Unit) q : M₀.Adv _ _ (q.Ans Unit)) = some (ans q) := rfl

/-- One input per request and no tag. -/
def shape : sylvanite_core.scheme.Shape :=
  ⟨1#usize, false, true, 1#usize, 0#usize, 0#usize, 0#usize, 0#usize, .repeat _ 0#u64⟩

abbrev W (g : Config) := (ℕ → Ideal g) × (Option Bytes × ℕ) × Seats

noncomputable abbrev toy (g : Config) : Keeper M₀ Unit Unit := keeper g shape fun _ => pure (some [])

noncomputable def base (g : Config) : Move → W g → Shown × W g
  | .step n i, w => (det (Ideal.world true () (toy g) (.step n i) w)).getD (unmade, w)
  | .tell n c x, w => (unmade, ((det (Ideal.world true () (toy g) (.tell n c x) w)).map (·.2)).getD w)
  | .ask x, w => (unmade, ((det (Ideal.world true () (toy g) (.ask x) w)).map (·.2)).getD w)

theorem base_on {g : Config} {d : ℕ → Ideal g} {z s n v k} (c e) (h : ((d n).link v).join = some k) (x : ¬ Barred (d n).job v c) :
    base g (.step n (.on v c e)) (d, z, s) =
    ((det (serve g shape (fun _ => pure (some [])) c e ((d n).see k c) (s.seat k.no) s.starts)).map fun o =>
      (o.1, update d n ((d n).act v k e o.2.1.1 o.2.1.2 c), z,
        { s with seat := update s.seat k.no o.2.2.1, starts := o.2.2.2 })).getD (unmade, d, z, s) := by
  have : ((d n).see k c).no = k.no := by cases c <;> rfl
  simp only [base, Ideal.world, h, if_neg x]
  erw [det_map, det_map]
  rw [this]
  cases det _ <;> rfl

def nil : V := .new _
def one {α} (x : α) : alloc.vec.Vec α := .from [x] (by simp; scalar_tac)
def two {α} (x y : α) : alloc.vec.Vec α := .from [x, y] (by simp; scalar_tac)
private theorem nil_val : nil.val = [] := rfl
private theorem one_val {α} (x : α) : (one x).val = [x] := alloc.vec.Vec.from_val ..
private theorem two_val {α} (x y : α) : (two x y).val = [x, y] := alloc.vec.Vec.from_val ..
private theorem b_nil : b nil = [] := rfl
private theorem b_one (x : U8) : b (one x) = [x.bv] := by simp [b, Impl.bytesV, one_val]
private theorem b_two (x y : U8) : b (two x y) = [x.bv, y.bv] := by simp [b, Impl.bytesV, two_val]
private theorem nil_length : nil.length = 0 := rfl

abbrev r1 : V := one 1#u8
abbrev r2 : V := one 2#u8
abbrev refs : alloc.vec.Vec V := two r1 r2
/-- Periods of one second, and one failure for an object. -/
abbrev cfg (limit : U64) : Config := ⟨3#u8, limit, 1#u64, 1#u64, false⟩

abbrev fine : Host := ⟨true, true, ⟨true, true⟩, ⟨true, true⟩⟩
abbrev text (x : U8) : alloc.vec.Vec V := one (one x)
abbrev valid (v : ℕ) : In := .on v (.Validate r1) fine
abbrev load (v : ℕ) : In := .on v (.Load r1) fine
abbrev blind (v : ℕ) (c : U64) : In := .on v (.Blind c nil (.new _) 0#u64) fine
abbrev answer (v : ℕ) (c : U64) (y : U8) : In := .on v (.Finalize c (one y) 0#u64) fine
/-- An object whose job gets a wrong response. -/
abbrev failing (v : ℕ) (c : U64) : List In := [.open v, valid v, blind v c, answer v c 0#u8, .close v]

def ok (y : List Bytes) (w := 0) : Shown := (w, some (.ok y))
def no (e : Why) (w := 0) : Shown := (w, some (.error e))

/-! ### The steps of `base` when the host does not fail -/

section
variable (g : Config) (d : ℕ → Ideal g) (z : Option Bytes × ℕ) (s : Seats) (n v : ℕ)

attribute [local simp] serve Holder.simKey Holder.simJob det_bind det_map det_pure det_pure'
  Model.call Comp.ask det ans Ideal.see Barred Fits shape Write.wrote Holder.Phase.isSent nil_length ok no b_nil
  Comp.pure_def

theorem base_tell (c x) (h : (d n).inputs c.val = none) : base g (.tell n c x) (d, z, s) =
    (unmade, update d n { d n with inputs := update (d n).inputs c.val (some (x.val.map b)) }, z, s) := by
  simp only [base, Ideal.world, h]; rfl
theorem base_publish (l) (h : g.trusted = false) : base g (.ask (.publish l)) (d, z, s) =
    (unmade, d, (l.val.head?.map b, z.2), { s with shared := { s.shared with list := l } }) := by
  have : publish g l s.shared = (true, { s.shared with list := l }) := by simp [publish, h]
  simp only [base, Ideal.world]; erw [det_map]; simp [toy, keeper, this]
theorem base_open (r) (k) : base g (.step n (.open v)) (d, (some r, k), s) = if ((d n).link v).isSome then (unmade, d, (some r, k), s)
    else (done, update d n { d n with link := update (d n).link v (some (some ⟨k, r, (d n).period, 0⟩)) }, (some r, k + 1), s) := by
  cases h : (d n).link v <;> simp only [base, Ideal.world, h] <;> rfl
theorem base_close (h : ((d n).link v).join.isSome) : base g (.step n (.close v)) (d, z, s) =
    (done, update d n { d n with link := update (d n).link v (some none), job := fun c => ((d n).job c).close v }, z, s) := by
  simp only [base, Ideal.world, ← Option.not_isSome_iff_eq_none, Option.isNone_iff_eq_none, h]; rfl
theorem base_clock (t) : base g (.step n (.clock t)) (d, z, s) = (done, if t.val / g.period.val ≤ (d n).period then d else
    update d n { d n with period := t.val / g.period.val, count := 0 }, z, s) := rfl
theorem base_collect (c) : base g (.step n (.collect c)) (d, z, s) = match (d n).job c.val, (d n).inputs c.val with
    | .got r .., some [x] => (ok [r ++ x], update d n { d n with job := update (d n).job c.val .over }, z, s)
    | _, _ => base g (.step n (.collect c)) (d, z, s) := by
  split
  · rename_i p q; simp only [base, Ideal.world, p, q]; rfl
  · rfl

/-- The object behind a name. -/
def at' (x : Ideal g) (v : ℕ) : Link := ((x.link v).join).getD ⟨0, [], 0, 0⟩

variable (h : ((d n).link v).join.isSome)
include h
theorem base_valid (r) : base g (.step n (.on v (.Validate r) fine)) (d, z, s) =
    let k := at' g (d n) v
    if g.trusted then base g (.step n (.on v (.Validate r) fine)) (d, z, s)
    else if (s.seat k.no).loaded then (ok [], d, z, s) else if k.ref = b r then
      (ok [], d, z, { s with seat := update s.seat k.no { s.seat k.no with loaded := true } }) else (no .Key, d, z, s) := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 h
  simp only [at', e, Option.getD_some]
  split_ifs <;> first | rfl | (rw [base_on _ _ e id]; simp_all [Ideal.act])
theorem base_load (r) (t : g.trusted = false) : base g (.step n (.on v (.Load r) fine)) (d, z, s) = (no .Unknown, d, z, s) := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 h
  rw [base_on _ _ e id]; simp [t, Ideal.act]
theorem base_blind (c i t) (p : (d n).job c.val = .fresh) (x : (((d n).inputs c.val).getD []).map List.length = [1])
    (e : (at' g (d n) v).era = (d n).period) (l : (s.seat (at' g (d n) v).no).loaded = true)
    (f : ∀ c, ((s.seat (at' g (d n) v).no).phase c).isSent = false) :
    base g (.step n (.on v (.Blind c nil i t) fine)) (d, z, s) =
    let k := at' g (d n) v
    if g.limit.val ≤ (d n).count.val ∨ g.burst.val ≤ (s.seat k.no).spent then (no .Limit, d, z, s) else
    (ok [k.ref ++ [1]], update d n { d n with job := update (d n).job c.val (.sent v k.ref []) }, z,
      { s with starts := s.starts + 1, seat := update s.seat k.no { s.seat k.no with
        phase := update (s.seat k.no).phase c.val (.sent s.starts k.ref []) } }) := by
  obtain ⟨k, q⟩ := Option.isSome_iff_exists.1 h
  have u : update (d n).link v (some (some k)) = (d n).link := by
    rw [← Option.join_eq_some_iff.1 q, update_eq_self]
  simp only [at', q, Option.getD_some] at e l f ⊢
  rw [base_on _ _ q (by simp [p])]
  split_ifs with a
  · simp [-Holder.Phase.isSent, Ideal.act, p, x, e, l, f, u, a]
    rw [← p, update_eq_self]
  · push Not at a
    simp [-Holder.Phase.isSent, Ideal.act, p, x, e, l, f, u, a.1, a.2.not_ge]
theorem base_answer (c y t r j) (p : (d n).job c.val = .sent v r []) (e : (at' g (d n) v).era = (d n).period)
    (f : (s.seat (at' g (d n) v).no).phase c.val = .sent j r []) (u : (at' g (d n) v).due ≤ (s.seat (at' g (d n) v).no).spent) :
    base g (.step n (.on v (.Finalize c y t) fine)) (d, z, s) =
    let k := at' g (d n) v
    if a : g.limit.val ≤ (d n).count.val ∨ g.burst.val ≤ (s.seat k.no).spent then (no .Limit, d, z, s) else
    if b y = [1] then (ok [] 2, update d n { d n with job := update (d n).job c.val (.got r [] ()) }, z,
      { s with seat := update s.seat k.no { s.seat k.no with phase := update (s.seat k.no).phase c.val .over } })
    else (no .Verify 1, update d n { d n with
        link := update (d n).link v (some (some { k with due := k.due + 1 })), job := update (d n).job c.val .over
        count := ⟨(d n).count.val + 1, by omega⟩ }, z,
      { s with seat := update s.seat k.no { s.seat k.no with
        phase := update (s.seat k.no).phase c.val .over, spent := (s.seat k.no).spent + 1 } }) := by
  obtain ⟨k, q⟩ := Option.isSome_iff_exists.1 h
  have w : update (d n).link v (some (some k)) = (d n).link := by
    rw [← Option.join_eq_some_iff.1 q, update_eq_self]
  simp only [at', q, Option.getD_some] at e f u ⊢
  have ag : aged (d n) k fine = k := by simp [aged, e]
  rw [base_on _ _ q id]
  split_ifs with a b
  · simp [f, e, a]
    rw [act_stays (by simp), ag, w]
  · push Not at a
    simp [f, e, a.1, a.2.not_ge, b]
    rw [act_sent p a.1 (by rw [ag]; omega) rfl]; simp [ag, up, w]
  · push Not at a
    have b : Shipped.b y ≠ [1#8] := b
    simp [f, e, a.1, a.2.not_ge, b]
    rw [act_sent p a.1 (by rw [ag]; omega) rfl]; simp [ag, up, e]
theorem base_unknown (c y t) (e : (at' g (d n) v).era = (d n).period) (f : (s.seat (at' g (d n) v).no).phase c.val = .fresh) :
    base g (.step n (.on v (.Finalize c y t) fine)) (d, z, s) = (no .Unknown, d, z, s) := by
  obtain ⟨k, q⟩ := Option.isSome_iff_exists.1 h
  have w : update (d n).link v (some (some k)) = (d n).link := by
    rw [← Option.join_eq_some_iff.1 q, update_eq_self]
  simp only [at', q, Option.getD_some] at e f ⊢
  have ag : aged (d n) k fine = k := by simp [aged, e]
  rw [base_on _ _ q id]
  simp [f, e]
  rw [act_stays (by simp), ag, w]
end

/-! ### The variants -/

/-- `base` with something more for each client. -/
noncomputable def varied (g : Config) (x : X) (f : ℕ → In → W g → X → (Shown × W g) × X) : Plain (W g × (ℕ → X)) where
  init := ((fun _ => {}, (none, 0), {}), fun _ => x)
  move
    | .step n i, s => ((f n i s.1 (s.2 n)).1.1, (f n i s.1 (s.2 n)).1.2, update s.2 n (f n i s.1 (s.2 n)).2)
    | m, s => ((base g m s.1).1, (base g m s.1).2, s.2)

def more (y : Bytes) (o : Shown × α) : Shown × α := ((o.1.1, o.1.2.map (·.map (· ++ [y]))), o.2)
def recount {g : Config} (n : ℕ) (c : Fin (g.limit.val + 1)) (w : W g) : W g := (update w.1 n { w.1 n with count := c }, w.2)

variable (g : Config)

noncomputable def honest := varied g () fun n i w _ => (base g (.step n i) w, ())

/-- The request carries the count. -/
noncomputable def countShown := varied g () fun n i w _ => (match i with
  | .on _ (.Blind ..) _ => more [.ofNat 8 (w.1 n).count] (base g (.step n i) w)
  | _ => base g (.step n i) w, ())

/-- The client keeps the last response and shows it when an object opens: an id that the server writes. -/
noncomputable def echoing := varied g ([] : Bytes) fun n i w x => match i with
  | .on _ (.Finalize _ y _) _ => (base g (.step n i) w, b y)
  | .open _ => (more x (base g (.step n i) w), x)
  | _ => (base g (.step n i) w, x)

/-- A client loads the short form of a key that it has validated. -/
noncomputable def pinsKept := varied g false fun n i w x => match i with
  | .on _ (.Validate _) _ => (base g (.step n i) w, true)
  | .on v (.Load k) e => (base g (.step n (.on v (if x then .Validate k else .Load k) e)) w, x)
  | _ => (base g (.step n i) w, x)

/-- After a wrong response, new objects take the second key of the list. -/
noncomputable def fallingBack := varied g false fun n i w x => match i with
  | .on _ (.Finalize _ y _) _ => (base g (.step n i) w, x || b y ≠ [1])
  | .open _ => (base g (.step n i) (w.1, (if x then some (b r2) else w.2.1.1, w.2.1.2), w.2.2), x)
  | _ => (base g (.step n i) w, x)

/-- The error says which check failed, and that depends on the input. -/
noncomputable def namingCheck := varied g () fun n i w _ => (match i with
  | .on _ (.Finalize c y _) _ => if b y ≠ [1] ∧ (w.1 n).inputs c.val = some [[7]] then (no .Blind 1, (base g (.step n i) w).2)
      else base g (.step n i) w
  | _ => base g (.step n i) w, ())

/-- A short form is loaded though nobody has validated the key, and requests under it show the input. -/
noncomputable def shortUnproved := varied g false fun n i w x => match i with
  | .on v (.Load k) e => (base g (.step n (.on v (.Validate k) e)) w, true)
  | .on _ (.Blind c ..) _ => (if x then more (((w.1 n).inputs c.val).getD []).flatten (base g (.step n i) w)
      else base g (.step n i) w, x)
  | _ => (base g (.step n i) w, x)

/-- An object holds the lock until it is closed. -/
noncomputable def lockHeld := varied g false fun n i w x => match i with
  | .open _ => (if x then (unmade, w) else base g (.step n i) w, true)
  | .close _ => (base g (.step n i) w, false)
  | _ => (base g (.step n i) w, x)

/-- Every call of Blind counts against the limit, so open sessions count. -/
noncomputable def countingAtBlind := varied g 0 fun n i w x => match i with
  | .on _ (.Blind ..) _ => if g.limit.val ≤ x then ((no .Limit, w), x) else (base g (.step n i) w, x + 1)
  | _ => (base g (.step n i) w, x)

/-- No lock: an object works from the count that it read when it was opened, and writes blindly. -/
noncomputable def blindWrite := varied g (fun _ : ℕ => (0 : Fin (g.limit.val + 1))) fun n i w x => match i with
  | .open v => (base g (.step n i) w, update x v (w.1 n).count)
  | .on v .. => (base g (.step n i) (recount n (x v) w), x)
  | _ => (base g (.step n i) w, x)

/-- The count ends with the object. -/
noncomputable def countLost := varied g () fun n i w _ => (match i with
  | .close _ => base g (.step n i) (recount n 0 w)
  | _ => base g (.step n i) w, ())

/-- Any other period renews the count. -/
noncomputable def renewingBack := varied g () fun n i w _ => (match i with
  | .clock t => base g (.step n i) (if t.val / g.period.val < (w.1 n).period then (update w.1 n { w.1 n with period := 0 }, w.2) else w)
  | _ => base g (.step n i) w, ())

attribute [local simp] Attack.moves Plain.last Plain.run varied base_tell base_publish base_open base_close base_clock
  base_collect base_valid base_load base_blind base_answer base_unknown at' more recount ok no done unmade Stage.close
  Holder.Phase.isSent one_val two_val b_one b_two update_apply honest Except.map Aside Here jobNo weight

abbrev after (history probe : List In) (x : U8 := 7#u8) : Attack := ⟨refs, text 7#u8, text x, history, probe⟩
abbrev asks : List In := [.open 0, valid 0, blind 0 0#u64]
abbrev held : List In := [.open 9, valid 9, blind 9 9#u64]
/-- Two sessions whose responses are withheld. -/
abbrev heldTwice : List In := [.open 8, valid 8, blind 8 8#u64] ++ held

/-- The attacks below, each with its limit. -/
abbrev attacks : List (Attack × U64) := [(after (failing 9 9#u64) asks, 3#u64), (after (failing 9 9#u64) [.open 0], 3#u64),
  (after [.open 9, valid 9, .close 9] [.open 0, load 0], 3#u64), (after (failing 9 9#u64) [.open 0, valid 0], 3#u64),
  (after [] (asks ++ [answer 0 0#u64 0#u8]) 8#u8, 3#u64), (after [] [.open 0, load 0, blind 0 0#u64] 8#u8, 3#u64),
  (after held [.open 0], 3#u64), (after held asks, 1#u64), (after heldTwice asks, 2#u64)]

/-- The count in the request, an id that is echoed, pins kept, another key after an error, errors that depend on the
input, short forms without proof, a lock held across calls, and counting from the request on. -/
theorem unrealised : Unrealised M D Leak (countShown (cfg 3#u64)) (cfg 3#u64) ∧ Unrealised M D Leak (echoing (cfg 3#u64)) (cfg 3#u64) ∧
    Unrealised M D Leak (pinsKept (cfg 3#u64)) (cfg 3#u64) ∧ Unrealised M D Leak (fallingBack (cfg 3#u64)) (cfg 3#u64) ∧
    Unrealised M D Leak (namingCheck (cfg 3#u64)) (cfg 3#u64) ∧ Unrealised M D Leak (shortUnproved (cfg 3#u64)) (cfg 3#u64) ∧
    Unrealised M D Leak (lockHeld (cfg 3#u64)) (cfg 3#u64) ∧ Unrealised M D Leak (countingAtBlind (cfg 1#u64)) (cfg 1#u64) :=
  ⟨(after (failing 9 9#u64) asks).unrealised (by simp) (by simp) rfl (by simp) (by simp [countShown]),
    (after (failing 9 9#u64) [.open 0]).unrealised (by simp) (by simp) rfl (by simp) (by simp [echoing]),
    (after [.open 9, valid 9, .close 9] [.open 0, load 0]).unrealised (by simp) (by simp) rfl (by simp) (by simp [pinsKept]),
    (after (failing 9 9#u64) [.open 0, valid 0]).unrealised (by simp) (by simp) rfl (by simp) (by simp [fallingBack]),
    (after [] (asks ++ [answer 0 0#u64 0#u8]) 8#u8).unrealised (by simp) (by simp) (by simp) (by simp) (by simp [namingCheck]),
    (after [] [.open 0, load 0, blind 0 0#u64] 8#u8).unrealised (by simp) (by simp) (by simp) (by simp) (by simp [shortUnproved]),
    (after held [.open 0]).unrealised (by simp) (by simp) rfl (by simp) (by simp [lockHeld]),
    (after held asks).unrealised (by simp) (by simp) rfl (by simp) (by simp [countingAtBlind])⟩

/-- The moves of these eight attacks, and of the last with two open sessions, learn nothing from `honest`. -/
theorem controls : ∀ x ∈ attacks, (honest (cfg x.2)).last (x.1.moves 0) = (honest (cfg x.2)).last (x.1.moves 1) := by
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> simp
  rw [base_on (k := ⟨0, [1#8], 0, 0⟩) _ _ (by simp) (by simp [Barred, jobs]), base_on (k := ⟨0, [1#8], 0, 0⟩) _ _ (by simp) (by simp [Barred, jobs])]
  simp [serve, Holder.simKey, Holder.simJob, det_bind, det_map, det_pure, det_pure', Ideal.see, Fits, shape, nil_length, b_nil,
    Comp.pure_def, Ideal.act]

/-! ### The limit -/

/-- The answers of a run. -/
def Plain.answers (P : Plain X) : List Move → X → List Shown
  | [], _ => []
  | m :: ms, x => (P.move m x).1 :: P.answers ms (P.move m x).2

open Classical in
noncomputable def errors (P : Plain X) (ms : List Move) : ℕ := (P.answers ms P.init).countP (·.2 = some (.error .Verify))

/-- Client 0, with inputs for the jobs 1 to 4. -/
abbrev alone' (ms : List In) : List Move := [.ask (.publish refs), .tell 0 1#u64 (text 5#u8), .tell 0 2#u64 (text 6#u8),
  .tell 0 3#u64 (text 7#u8), .tell 0 4#u64 (text 8#u8)] ++ ms.map (.step 0)
/-- Two objects, step by step in turn. -/
abbrev twins (y : U8) : List In := [.open 1, .open 2, valid 1, valid 2, blind 1 1#u64, blind 2 2#u64, answer 2 2#u64 y, answer 1 1#u64 y]
/-- The clock swings between two periods, so at limit 1 the honest client allows two errors. -/
abbrev swinging : List In := .clock 1#u64 :: failing 1 1#u64 ++ .clock 2#u64 :: failing 2 2#u64 ++
  .clock 1#u64 :: failing 3 3#u64 ++ .clock 2#u64 :: failing 4 4#u64

attribute [local simp] errors Plain.answers List.countP_cons

theorem blind_write : errors (blindWrite (cfg 1#u64)) (alone' (twins 0#u8)) = 2 ∧ errors (honest (cfg 1#u64)) (alone' (twins 0#u8)) = 1 := by
  constructor <;> simp [blindWrite]

theorem count_lost : errors (countLost (cfg 1#u64)) (alone' (failing 1 1#u64 ++ failing 2 2#u64)) = 2 ∧
    errors (honest (cfg 1#u64)) (alone' (failing 1 1#u64 ++ failing 2 2#u64)) = 1 := by
  constructor <;> simp [countLost]

theorem renews_back : errors (renewingBack (cfg 1#u64)) (alone' swinging) = 4 ∧ errors (honest (cfg 1#u64)) (alone' swinging) = 2 := by
  constructor <;> simp [renewingBack]

/-! ### Runs -/

/-- Two objects in turn, at limit 1: both get their outputs. -/
theorem interleaved : ((honest (cfg 1#u64)).answers (alone' (twins 1#u8 ++ [.collect 1#u64, .collect 2#u64]))
    (honest (cfg 1#u64)).init).drop 9 = [ok [[1, 1]], ok [[1, 1]], ok [] 2, ok [] 2, ok [[1, 5]], ok [[1, 6]]] := by
  simp

/-- All three counts are reached at limit 2. -/
theorem counts_reached : ∀ x ∈ [([], 0), (failing 1 1#u64, 1), (failing 1 1#u64 ++ failing 2 2#u64, 2)],
    ((((honest (cfg 2#u64)).run (alone' x.1) (unmade, (honest (cfg 2#u64)).init)).2.1.1 0).count : ℕ) = x.2 := by
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, nofun⟩ <;> simp

/-- Client 1 has failed once, and the two have different inputs. -/
theorem apart : let d := ((honest (cfg 3#u64)).run ((after (failing 9 9#u64) [] 8#u8).moves 0)
      (unmade, (honest (cfg 3#u64)).init)).2.1.1
    (d 0).count.val = 0 ∧ (d 1).count.val = 1 ∧ (d 0).inputs 0 = some [[7]] ∧ (d 1).inputs 0 = some [[8]] := by simp

/-- A program against `base`. -/
noncomputable def against : M₀.Adv Wire Wire.Ans α → W g → Option (α × W g)
  | .pure a, w => some (a, w)
  | .query (.inr (.step n i)) k, w => against (k (base g (.step n i) w).1) (base g (.step n i) w).2
  | .query (.inr (.peek n)) k, w => against (k (w.1 n).peek) w
  | _, _ => none

theorem against_bind (c : M₀.Adv Wire Wire.Ans α) (f : α → M₀.Adv Wire Wire.Ans β) (w) :
    against g (c >>= f) w = (against g c w).bind fun o => against g (f o.1) o.2 := by
  induction c generalizing w with
  | pure a => rfl
  | query q k ih => rcases q with (e | e) | _ | _ | _ | _; exacts [e.elim, e.elim, ih .., rfl, rfl, ih ..]
  | sample => rfl
theorem against_map (c : M₀.Adv Wire Wire.Ans α) (f : α → β) (w) :
    against g (f <$> c) w = (against g c w).map (Prod.map f id) := by
  rw [map_eq_pure_bind, against_bind]; cases against g c w <;> rfl
theorem against_pure (a : α) (w) : against g (pure a) w = some (a, w) := rfl
theorem against_step (n i w) : against g (call (RG := Wire.Ans) (.step n i)) w = some (base g (.step n i) w) := rfl
theorem against_peek (n w) : against g (call (RG := Wire.Ans) (.peek n)) w = some ((w.1 n).peek, w) := rfl

def heard : ∀ q : Turned, q.Ans → List Shown
  | .hide .., ok => [if ok then done else unmade]
  | .both _, a => a.elim [] fun x => [x.1, x.2]
  | .wire (.step ..), a => a.toList
  | _, _ => []

noncomputable def turns : List Turned → M₀.Adv Turned Turned.Ans (List Shown)
  | [] => pure []
  | q :: qs => call (RG := Turned.Ans) q >>= fun a => (heard q a ++ ·) <$> turns qs

noncomputable def hears (bit : Bool) (qs : List Turned) (s : Option Window) (w : W g) : Option (List Shown) :=
  (against g (wrap (turned g bit) (turns qs) s) w).map (·.1.1)

theorem hears_nil (bit s w) : hears g bit [] s w = some [] := rfl
theorem hears_cons {bit q qs s w a s' w'} (h : against g (turned g bit q s) w = some ((a, s'), w')) :
    hears g bit (q :: qs) s w = (hears g bit qs s' w').map (heard q a ++ ·) := by
  simp only [hears, turns, wrap_bind, Model.wrap_call, against_bind, h, Option.bind_some, wrap_map, against_map, Option.map_map]
  rfl

abbrev window : Window := ⟨0, 1, 0, [0], 0, fun m => if m = 0 then 1 else 0⟩

theorem passes {bit n i m w} (h : turned g bit (.wire (.step n i)) (some window) =
    (some ·, some window) <$> call (RG := Wire.Ans) (M := M₀) (.step m i)) (qs) :
    hears g bit (.wire (.step n i) :: qs) (some window) w =
    (hears g bit qs (some window) (base g (.step m i) w).2).map ((base g (.step m i) w).1 :: ·) :=
  hears_cons g (q := .wire (.step n i)) (a := some (base g (.step m i) w).1) (by rw [h]; rfl)

theorem hears_step (bit : Bool) (n i qs w) (h : n = 0 ∨ n = 1) (o : Here i) :
    hears g bit (.wire (.step n i) :: qs) (some window) w =
    let m := if bit then 1 - n else n
    (hears g bit qs (some window) (base g (.step m i) w).2).map ((base g (.step m i) w).1 :: ·) := by
  refine passes g ?_ qs
  cases i <;> simp only [Here] at o
  · subst o; rcases h with rfl | rfl <;> cases bit <;> simp [turned, Window.has] <;> rfl
  · obtain ⟨rfl, o⟩ := o
    rename_i c e
    have : ∀ j ∈ jobs c, j = 0 := by cases c <;> simp_all [jobs]
    rcases h with rfl | rfl <;> cases bit <;> simp [turned, Window.has] <;>
      first | exact fun x m n => (n (this x m)).elim | (rw [if_pos this]; rfl)

theorem hears_named (bit : Bool) (qs w) : hears g bit (.wire (.step 1 (.open 5)) :: qs) (some window) w =
    (hears g bit qs (some window) (base g (.step 1 (.open 5)) w).2).map ((base g (.step 1 (.open 5)) w).1 :: ·) :=
  passes g (by simp [turned, Window.has]) qs

theorem hears_hide (bit : Bool) (qs) (w : W (cfg 3#u64)) (h : Level (cfg 3#u64) 0 [0] (w.1 0).peek (w.1 1).peek)
    (p : (w.1 0).period = 0) (c₀ : (w.1 0).count.val = 0) (c : (w.1 1).count.val = 1) :
    hears _ bit (.hide 0 1 0 [0] :: qs) none w = (hears _ bit qs (some window) w).map (done :: ·) := by
  refine hears_cons _ (q := .hide 0 1 0 [0]) (a := true) (s' := some window) (w' := w) ?_
  simp only [turned]
  erw [against_bind, against_peek, Option.bind_some, against_bind, against_peek, Option.bind_some, against_pure]
  rw [if_pos ⟨by simp, h⟩]; simp [Ideal.peek, p, c, c₀]; funext m; split <;> rfl

theorem hears_both (bit : Bool) (w : W g) {r t} (h : (w.1 0).job 0 = .got r t ()) (h' : (w.1 1).job 0 = .got r t ()) :
    hears g bit [.both 0#u64] (some window) w = some [(base g (.step 0 (.collect 0#u64)) w).1,
      (base g (.step 1 (.collect 0#u64)) (base g (.step 0 (.collect 0#u64)) w).2).1] := by
  refine hears_cons g (q := .both 0#u64) (a := some (_, _)) (s' := some window)
    (w' := (base g (.step 1 (.collect 0#u64)) (base g (.step 0 (.collect 0#u64)) w).2).2) ?_
  simp only [turned]
  erw [against_bind, against_peek, Option.bind_some, against_bind, against_peek, Option.bind_some,
    if_pos ⟨by simp, r, t, h, h'⟩]
  rfl

abbrev turn (n : ℕ) (i : In) : Turned := .wire (.step n i)

/-- The clients of `apart` are exchanged; meanwhile another object is opened by name; then each user gets the output
for their own input. Both worlds show the same. -/
theorem exchange_runs (bit : Bool) : hears (cfg 3#u64) bit
      [.hide 0 1 0 [0], turn 0 (.open 0), turn 0 (valid 0), turn 0 (blind 0 0#u64), turn 0 (answer 0 0#u64 1#u8), turn 1 (.open 5),
        turn 1 (.open 0), turn 1 (valid 0), turn 1 (blind 0 0#u64), turn 1 (answer 0 0#u64 1#u8), .both 0#u64] none
    ((honest (cfg 3#u64)).run ((after (failing 9 9#u64) [] 8#u8).moves 0) (unmade, (honest (cfg 3#u64)).init)).2.1 =
    some [done, done, ok [], ok [[1, 1]], ok [] 2, done, done, ok [], ok [[1, 1]], ok [] 2, ok [[1, 7]], ok [[1, 8]]] := by
  rw [hears_hide _ _ _ (by simp [Level, Ideal.peek]; intro c; by_cases e : c = 9 <;> simp [e])
    (by simp) (by simp) (by simp)]
  generalize e : ((honest (cfg 3#u64)).run _ _).2.1 = w
  iterate 4 rw [hears_step _ _ _ _ _ _ (.inl rfl) (by simp)]; dsimp only
  rw [hears_named]
  iterate 4 rw [hears_step _ _ _ _ _ _ (.inr rfl) (by simp)]; dsimp only
  rw [hears_both (r := [1]) (t := [])] <;> subst e <;> cases bit <;> simp

end Sylvanite.Ind.Shipped.Weak
