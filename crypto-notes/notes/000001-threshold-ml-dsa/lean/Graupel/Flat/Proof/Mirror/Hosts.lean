import Graupel.Flat.Proof.Mirror.Logic
import Graupel.Flat.Proof.Plan.Order
/-! # Flat Graupel: the hosts of a party's code in both games, at one family of tables -/
noncomputable section
namespace Graupel.Flat.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val avg_le_avg raise)
open Graupel.Proof
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure avg_map)
open Graupel.Proof.Up (val_call avg_under beside host_on)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α β δ X : Type}

abbrev Seen (E : Evaluator) := List (HashInput E)
abbrev Lots := Commit.Handle seals → Commit.Kept
abbrev Closed := List (Party × Finset Party × Mark)
abbrev Tables := (c : Cell) → c.Ans
/-- The game on commitments at the tables. -/
def bottom (g : Tables) := (Commit.real seals).fix fun z => g (.inl z)
variable (F T C) in
/-- The acts on shares over that game. -/
def low (g : Tables) := (bottom g).under (shares F T C) fun c => g (.inr c)
/-- The host of the acts on shares. -/
def base (g : Tables) : (y : Commit.Call seals ⊕ PrfCall) → Lots →
    PMF (Two (Commit.Call.Reply seals) PrfCall.Ans y × Lots) := beside (fun c => g (.inr c)) (bottom g).host
variable (F T C) in
/-- The host of a party's code above the layer. -/
def right (g : Tables) : (y : Op E ⊕ Empty) → (low F T C g).σ → PMF (Two Op.Reply Nothing y × (low F T C g).σ) :=
  beside (fun e => e.elim) (low F T C g).host
variable (F C) in
/-- The value of the key with party j in the ideal game. -/
def key (g : Tables) (p : Secrets) (j : Party) (x : PrfInput) : PMF x.Ans := fixed g (raise (keyed F C freshly p j x))
variable (F C) in
/-- The host of a party's code in the ideal game. -/
def left (g : Tables) (p : Secrets) : (x : Call E) → Seen E → PMF (x.Ans × Seen E)
  | .oracle z, l => .pure (g (.inl z), l)
  | .hash x, l => .pure (F.hash x, x :: l)
  | .prf j x, l => (key F C g p j x).map (·, l)

/-! ## Calls below the acts on shares -/
abbrev Below := Prog (Commit.Call seals ⊕ PrfCall) (Two (Commit.Call.Reply seals) PrfCall.Ans)
def lot (x : Commit.Call seals) : Below x.Reply := call (Sum.inl x)
def askTop (z : Top) : Below z.Ans := lot (.ora (.inl z))
def askCell (c : PrfCall) : Below c.Ans := call (Sum.inr c)
variable (C) in
def askPad (m : Masked) (c : Context) (S : Finset Party) (j : Party) : Below m.Pad :=
  (fun v => ∑ k, Up.signed j k (v k)) <$> each 128 fun k => if j ∈ S \ C ∧ k ∈ (S \ C).erase j then
    call (Sum.inr ((min j k, max j k), PrfInput.pad (min j k) (max j k) m c)) else pure 0
variable (C) in
/-- The pad of party j among the honest signers. -/
def among (g : Tables) (m : Masked) (c : Context) (S : Finset Party) (j : Party) : m.Pad := ∑ k, Up.signed j k
  (if j ∈ S \ C ∧ k ∈ (S \ C).erase j then g (.inr ((min j k, max j k), .pad (min j k) (max j k) m c)) else 0)
def setAt (u : Lots) (h : Commit.Handle seals) (x : Commit.Kept) : Lots := fun k => if k = h then x else u k
theorem update_eq {i : DecidableEq (Commit.Handle seals)} (u : Lots) (h x) : update u h x = setAt u h x := funext fun k => by
  by_cases e : k = h
  exacts [by rw [e, update_self, setAt, if_pos rfl], by rw [update_of_ne e, setAt, if_neg e]]
variable {g : Tables} {u : Lots}
theorem val_lot (x : Commit.Call seals) (Y) :
    val (base g) Y (lot x) u = avg (fixed (fun z => g (.inl z)) (Commit.realHost seals x u)) fun r => Y r.1 r.2 :=
  (val_call (base g) (Sum.inl x) ..).trans (congrArg (avg · _) (host_on ..))
theorem gives_ora (z : Oracle) : Gives (base g) u (lot (.ora z)) (g (.inl z)) :=
  gives_of fun _ => (val_lot ..).trans (avg_pure ..)
theorem gives_top (z : Top) : Gives (base g) u (askTop z) (g (.inl (.inl z))) := gives_ora (.inl z)
theorem gives_cell (c : PrfCall) : Gives (base g) u (askCell c) (g (.inr c)) :=
  gives_of fun _ => (val_call (base g) (Sum.inr c) ..).trans (avg_pure ..)
theorem gives_among (m c S j) : Gives (base g) u (askPad C m c S j) (among C g m c S j) := fun _ _ => .map _ (.each fun k => by
  by_cases a : j ∈ S \ C ∧ k ∈ (S \ C).erase j
  · rw [if_pos a, if_pos a]; exact gives_cell (_, .pad ..) _ _
  · rw [if_neg a, if_neg a]; exact .pure _)
theorem gives_test (st c o) : Gives (base g) u (lot (.test st c o)) (Commit.passes (S := seals) c (g (.inl (.inr (st, o))))) :=
  gives_of fun _ => (val_lot ..).trans (avg_pure ..)
theorem val_commit {h : Commit.Handle seals} (new : u h = .new) (st) (Y) : val (base g) Y (lot (.lot h st none)) u =
    avg (unif Opener) fun o => Y (some ((g (.inl (.inr (st, o)))).1, none)) (setAt u h (.sealed o)) := by
  rw [val_lot, Commit.realHost, new]
  simp only [if_true, update_eq]
  refine (avg_bind (unif Opener) _ _).trans (congrArg (avg (unif Opener)) (funext fun o => ?_))
  exact avg_pure (some ((g (.inl (.inr (st, o)))).1, none), setAt u h (.sealed o))
    fun r : (Commit.Call.lot h st none).Reply × Lots => Y r.1 r.2
theorem val_opens {h : Commit.Handle seals} {o} (e : u h = .sealed o) (Y) :
    val (base g) Y (lot (.opens h)) u = Y (some o) (setAt u h .opened) := by
  rw [val_lot, Commit.realHost, e]
  simp only [update_eq]
  exact avg_pure (some o, setAt u h .opened) fun r : (Commit.Call.opens h).Reply × Lots => Y r.1 r.2

/-! ## The values of the acts on shares -/
section
variable (C) (g) (d : Dealt) (j : Party) (x : Place E)
def noise (m : Masked) (c : Context) (v : RQ → Fin m.size → ZQ) : Fin m.size → ℤ :=
  noisy E (d.origin C x.block x.k x.signers j) m (v (d.share C j)) (g (.inr (noiseCell j x.string m c)))
def dither : Pair := halved (noise C g d j x .w x.first (nonceValues E d.table x.block x.k x.signers j))
def lockMatrices (m : Mark) : (Fin 4 → LockMatrix) × LastStream :=
  (fun n => g (.inl (.inl (.inner (.inr ⟨(x.name, m.pick.1), lockTag n.castSucc m.value⟩)))),
    g (.inl (.inl (.inner (.inl (.last x.id x.name.2.position m.report))))))
def lockNoise (m : Mark) : Fin 1408 → ℤ := noise C g d j x .lock m.lock fun s => lockValues E x.block x.k x.signers j s
  (lockMatrices g x m).1 (lockMatrices g x m).2 (E.products d.table x.block x.k j m.pick.2 m.report m.value)
def responseNoise (m : Mark) : Fin (5 * 256) → ℤ :=
  noise C g d j x .response m.response fun s => responseValues E d.table x.block x.k x.signers j s m.pick.2
variable {C g} {Q : Type} {R : Q → Type} {ev : Prog Q R δ → X}
theorem yields_matrices {up : (z : Inner) → Prog Q R z.Ans} (h : ∀ z, Yields ev (up z) (g (.inl (.inl (.inner z))))) (m : Mark) :
    Yields ev (matrices up x.name x.id m.pick.1 m.report m.value) (lockMatrices g x m) :=
  (Yields.each fun n : Fin 4 => h (.inr ⟨(x.name, m.pick.1), lockTag n.castSucc m.value⟩)).bind ((h _).bind (.pure _))
theorem gives_noised (m c v) : Gives (base g) u (noised C d askCell j x m c v) (noise C g d j x m c v) :=
  fun _ _ => (gives_cell _ _ _).map _
theorem gives_dithered : Gives (base g) u (dithered C d askCell j x) (dither C g d j x) :=
  fun _ _ => (gives_noised d j x _ _ _ _ _).map _
end

/-! ## Requests -/
variable (F T C g) in
/-- The state below the layer. -/
def under (d : Dealt) (l : Seen E) (cl : Closed) (u : Lots) : (low F T C g).σ := ((d, ⟨l, cl⟩, ()), u)
variable {d : Dealt} {l : Seen E} {cl : Closed}
theorem val_op (x : Op E) (Y) : val (right F T C g) Y (op x) (under F T C g d l cl u) =
    val (base g) (fun r t => Y r.1 ((d, r.2), t))
      (sending F C d (fun x u => (·, u) <$> lot x) askTop askCell (askPad C) x (⟨l, cl⟩, ())) u :=
  (val_call (right F T C g) (Sum.inl x) ..).trans ((avg_under ..).trans (val_map ..))
theorem gives_op {x : Op E} {y} (h : Gives (base g) u
    (sending F C d (fun x u => (·, u) <$> lot x) askTop askCell (askPad C) x (⟨l, cl⟩, ())) (y, ⟨l, cl⟩, ())) :
    Gives (right F T C g) (under F T C g d l cl u) (op x) y := gives_of fun _ => (val_op ..).trans (h.val _)
theorem op_ora (z : Oracle) : Gives (right F T C g) (under F T C g d l cl u) (op (.ora z)) (g (.inl z)) :=
  gives_op fun _ _ => ((gives_ora z _ _).map _).map _
theorem op_test (tid j c o) : Gives (right F T C g) (under F T C g d l cl u) (op (.test tid j c o))
    (Commit.passes (S := seals) c (g (.inl (.inr ((tid, j), o))))) := gives_op fun _ _ => ((gives_test _ _ _ _ _).map _).map _
theorem op_hash (x : HashInput E) (Y) : val (right F T C g) Y (op (.hash x)) (under F T C g d l cl u) =
    Y (F.hash x) (under F T C g d (x :: l) cl u) := (val_op ..).trans (val_pure ..)
theorem op_coin {n h} (e : handle n = some h) (new : u h = .new) (j t tid) (Y) :
    val (right F T C g) Y (op (.coin n j t tid)) (under F T C g d l cl u) = avg (unif Opener) fun o =>
      Y (some (g (.inl (.inr ((tid, j), o)))).1) (under F T C g d l cl (setAt u h (.sealed o))) := by
  rw [val_op, sending, e]
  exact (val_map ..).trans ((val_map ..).trans (val_commit new ..))
theorem op_reveal {n h o} (e : handle n = some h) (sealed : u h = .sealed o) (j t tid L) (Y) :
    val (right F T C g) Y (op (.reveal n j t tid L)) (under F T C g d l cl u) =
      Y (some o) (under F T C g d l cl (setAt u h .opened)) := by
  rw [val_op, sending, e]
  exact (val_map ..).trans ((val_map ..).trans (val_opens sealed ..))
theorem op_fix (n j t L) (x : Place E) : Gives (right F T C g) (under F T C g d l cl u) (op (.fix n j t L x))
    (Common.image d.table.A (dither C g d j x) + among C g .w x.first x.signers j) :=
  gives_op fun _ _ => ((gives_dithered d j x _ _).bind ((gives_among _ _ _ _ _ _).map _)).map _
theorem op_opens (j) (x : Place E) (c msg W) : Gives (right F T C g) (under F T C g d l cl u) (op (.opens j x c msg W))
    fun i => noise C g d j x .key c (keyValues E x.block x.k x.signers j) i + among C g .key c x.signers j i :=
  gives_op fun _ _ => ((gives_noised d j x _ _ _ _ _).bind ((gives_among _ _ _ _ _ _).map _)).map _
theorem op_tell (j) (x : Place E) (c r o) : Gives (right F T C g) (under F T C g d l cl u) (op (.tell j x c r o))
    (noise C g d j x .value c (fun s => valueValues x.signers j s (E.value j d.table.toTable x.block x.k o.2)) 0 +
      among C g .value c x.signers j) :=
  gives_op fun _ _ => ((gives_noised d j x _ _ _ _ _).bind ((gives_among _ _ _ _ _ _).map _)).map _
theorem op_close (j) (x : Place E) (m : Mark) (Y) : val (right F T C g) Y (op (.close j x m)) (under F T C g d l cl u) =
    Y (fun π => (if π.val < lockLength #x.signers then (lockNoise C g d j x m π : ZMod (2 ^ 11)) else 0) +
        among C g .lock m.lock x.signers j π,
      fun i => (2 ^ 8 * (modq (dither C g d j x).1 i).val : ℕ) + responseNoise C g d j x m i +
        among C g .response m.response x.signers j i) (under F T C g d l ((j, x.signers, m) :: cl) u) := by
  refine (val_op ..).trans ((val_map ..).trans (Gives.val (fun _ _ => ?_) _))
  exact (yields_matrices x (fun z => gives_top _ _ _) m).bind ((gives_noised d j x _ _ _ _ _).bind
    ((gives_noised d j x _ _ _ _ _).bind ((gives_dithered d j x _ _).bind ((gives_among _ _ _ _ _ _).bind
      ((gives_among _ _ _ _ _ _).bind (.pure _))))))

/-! ## Calls in the ideal game -/
variable {p : Secrets}
theorem own_ora (z : Oracle) : Gives (left F C g p) l (call (Call.oracle z)) (g (.inl z)) :=
  gives_of fun _ => (val_call (left F C g p) (.oracle z) ..).trans (avg_pure ..)
theorem own_hash (x : HashInput E) (Y) : val (left F C g p) Y (call (Call.hash x)) l = Y (F.hash x) (x :: l) :=
  (val_call (left F C g p) (.hash x) ..).trans (avg_pure ..)
theorem val_key (j x) (Y) : val (left F C g p) Y (call (Call.prf j x)) l = avg (key F C g p j x) fun v => Y v l :=
  (val_call (left F C g p) (.prf j x) ..).trans (avg_map ..)
theorem own_key {j x v} (h : key F C g p j x = .pure v) : Gives (left F C g p) l (call (Call.prf j x)) v :=
  gives_of fun _ => by rw [val_key, h, avg_pure]
theorem own_noise (hp : p.id ∉ C) (string m c) :
    Gives (left F C g p) l (coins p string (.noise m) c) (g (.inr (noiseCell p.id string m c))) := own_key <| by
  rw [key, keyed, if_neg hp, min_self, max_self]; rfl
theorem own_opener (hp : p.id ∉ C) (string c) (Y) :
    val (left F C g p) Y (coins p string .opener c) l = avg (unif Opener) fun o => Y o l := by
  refine (val_key p.id (.coins p.id string .opener c) Y).trans ?_
  rw [key, keyed, if_neg hp]
  exact congrArg (avg · _) (PMF.bind_pure _)
/-- A party's pad is its pad among the honest signers, plus its pads toward corrupt signers. -/
theorem own_pad {S : Finset Party} (hp : p.id ∉ C) (mem : p.id ∈ S) (m : Masked) (c : Context) :
    Gives (left F C g p) l (pad p S m c) (among C g m c S p.id + toward F C p S m c) := fun _ Y => by
  let v (j : Party) : m.Pad := if j ∈ S.erase p.id then (if j ∈ C then
    F.prf (p.keys j) (.pad (min p.id j) (max p.id j) m c) else g (.inr ((min p.id j, max p.id j), .pad (min p.id j) (max p.id j) m c))) else 0
  have := Yields.map (ev := (val (left F C g p) Y · l)) (fun v : Party → m.Pad => ∑ j, if p.id < j then v j else -v j)
    (.each (w := v) (f := fun j => if j ∈ S.erase p.id then call (Call.prf j (.pad (min p.id j) (max p.id j) m c)) else Pure.pure 0)
      fun j => by
        unfold v
        split_ifs with a b
        · exact own_key (by rw [key, keyed, if_pos b]; rfl) _ _
        · exact own_key (by rw [key, keyed, if_neg b]; rfl) _ _
        · exact .pure _)
  refine (?_ : (∑ j, if p.id < j then v j else -v j) = among C g m c S p.id + toward F C p S m c) ▸ this
  have e : toward F C p S m c = ∑ j, if j ∈ S.erase p.id ∩ C then (if p.id < j then v j else -v j) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun j a => ?_
    simp only [v, if_pos (mem_inter.1 a).1, if_pos (mem_inter.1 a).2]
  rw [e, among, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have iff : (p.id ∈ S \ C ∧ j ∈ (S \ C).erase p.id) ↔ j ∈ S.erase p.id ∧ j ∉ C := by
    simp only [mem_erase, mem_sdiff, mem, hp]; tauto
  by_cases a : j ∈ S.erase p.id <;> by_cases b : j ∈ C <;>
    simp only [iff, v, a, b, mem_inter, Up.signed, and_self, and_true, and_false, not_true, not_false_iff, if_true,
      if_false, neg_zero, ite_self, zero_add, add_zero]
end Graupel.Flat.Mirror
