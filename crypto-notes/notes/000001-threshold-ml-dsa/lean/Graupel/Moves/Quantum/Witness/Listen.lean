import Graupel.Moves.Quantum.Witness.ListenRounds
import Graupel.Moves.Quantum.Witness.ListenSpec
import Graupel.Moves.Quantum.Witness.Programs
/-! # The listener wins, proved -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Moves.Control
open Graupel.Control (Sure sure_each)
open Graupel.Adaptive.After.Control (passes Keyed read_short)
open Graupel.Reshare.Control (Said Rings In marked marked_pos capsulesIn pointsIn old_iff new_iff new_high party_old keyed_symm)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {g : (z : Query kem.CT) → z.Ans} {read : kem.CT → Key}

theorem sure_overheard {s : Scene (Moves.Control.under F g)} (ready : s.Ready) (shown : Readable read) {y y' : Number → Said kem.CT}
    (caps : ∀ b, In s.q b → (fun c => capsulesIn (y c) b) = marked (s.q.Keyed b) fun c => (s.sent c b).1) {i j : Party}
    (dealt : j ∈ s.q.signers → pointsIn (y' (oldNo j)) = fun i => if i ∈ low (L.t s.q.new) then none else
      (marked (·.val < L.n s.q.new) (s.stream j) i).map (s.dealt j (point i) + ·)) :
    Sure g (overheard read y y' s.tid s.rid (L.t s.q.new) i j) fun x => i.val < L.n s.q.new → j ∈ s.q.signers → x = (s.dealt j (point i)).1 := by
  intro hi hj
  have lt : oldNo j < newNo i := j.2.trans_le (new_high i)
  have new : In s.q (newNo i) := .inr (new_iff.2 hi)
  have old : In s.q (oldNo j) := .inl (old_iff.2 hj)
  have keyed : s.q.Keyed (oldNo j) (newNo i) := ⟨lt.ne', .inl (new_iff.2 hi)⟩
  have c₁ : capsulesIn (y (oldNo j)) (newNo i) = some (s.sent (oldNo j) (newNo i)).1 := (congrFun (caps _ new) _).trans (marked_pos (keyed_symm old keyed))
  have c₂ : capsulesIn (y (newNo i)) (oldNo j) = some (s.sent (newNo i) (oldNo j)).1 := (congrFun (caps _ old) _).trans (marked_pos keyed)
  have r₁ (a b) : read (s.sent a b).1 = (s.sent a b).2 := shown ..
  have r₂ : kem.decaps (s.ring (oldNo j)).dk (s.sent (newNo i) (oldNo j)).1 = (s.sent (newNo i) (oldNo j)).2 := ready.opens _ old _
  have stream (c c' : kem.CT) (e : c = (s.sent (oldNo j) (newNo i)).1) (e' : c' = (s.sent (newNo i) (oldNo j)).1) :
      prfOf g (xor (prfOf g (read c) (.pair (oldNo j) (newNo i) s.tid c c')) (prfOf g (read c') (.pair (newNo i) (oldNo j) s.tid c c')))
        (.point s.rid (oldNo j) (newNo i) (i ∉ low (L.t s.q.new))) = s.stream j i := by
    subst e e'
    unfold Scene.stream Scene.key Reshare.Control.pairKey
    dsimp only
    rw [if_pos lt, if_pos lt, r₂, min_eq_left lt.le, max_eq_right lt.le, r₁, r₁]
  refine (congrArg (fun v : Point => ((pointsIn (y' (oldNo j)) i).elim v (· - v)).1) (stream _ _
    (congrArg (Option.getD · (Classical.arbitrary _)) c₁) (congrArg (Option.getD · (Classical.arbitrary _)) c₂))).trans ?_
  rw [dealt hj]
  dsimp only
  split_ifs with v
  · have := curve_low (lagrange s.q.signers j • s.share j, fun l => (blind (s.blinds j l) : ZQ))
      (fun i => (marked (·.val < L.n s.q.new) (s.stream j) i).getD 0) v
    rw [marked_pos hi] at this
    exact congrArg Prod.fst this.symm
  · rw [marked_pos hi]; exact congrArg Prod.fst (add_sub_cancel_right (s.dealt j (point i)) (s.stream j i))
theorem plays_signs {d : Change} {k : Rings L kem} {κ msg} {w : Conf F} (key : Keyed κ) (short : Short (d.moved κ)) :
    Plays g (signWith F ((d.moved κ).table, k.1) msg (ringElement κ.ok)) w fun u => u.2 = w ∧ Verdict g κ.table.pk u.1 id := by
  rw [signWith, show Adaptive.Control.readKey ((d.moved κ).table, k.1).1 (ringElement κ.ok) = modq κ.s.1 from read_short (κ := d.moved κ) key.1 short]
  refine Plays.map (Sure.mono (plays_asks (Sure.via (g := fun z => g (.inl (.inl z))) (fun _ => rfl) (Reuse.sure_signZero _))) ?_)
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  have valid := Reuse.signedZero_accepted (g := fun z => g (.inl (.inl z))) (msg := msg) key.opens
  exact ⟨rfl, by unfold Verdict; exact valid⟩
attribute [local irreducible] rings Tamper.Short Verdict chance passes each signWith overheard asks in
theorem listener_wins {c} {d : Change} {b} {l : Leg L} {msg} (sized : Sized L) (opened : Reshare.Control.Opened kem) (shown : Readable read)
    (aligned : d.shares = AfterKeygen.Control.offsets L b) (miss : Misses F d) (path : Path ∅ 0 [l])
    (few : ∀ r, Visits [l] r → #{j | (r, j) ∈ fallen ∅ [l]} < L.t r) :
    Moves.Control.Always F S (around F S ∅ c d fun y => listening F read y (F.hash (AfterKeygen.title d.handle y.1)) l msg) (passes S c d) := by
  refine always_won (fun _ => Reshare.Control.sure_rings opened) miss fun g k κ a w m key short at' => ?_
  have h := at'.between (A := ∅) sized m aligned
  obtain ⟨ok, most, old, new, -⟩ := path
  have ready u := h.holder.ready (F := Moves.Control.under F g) (u := u) (run := runTo l.new) sized (opening_key E short) ok most old new
  unfold listening
  refine rounds_caps at'.stand (by omega) (ready 0).1 (ready 0).2 (fun _ _ => id) ?_
  intro r r' w' u s st _ nonces caps e
  have secret : s.secret = ringElement κ.ok := h.holder.opens ok.2.1 fun i v => ⟨ok.1 i v, old i v⟩
  rw [nonces]
  refine (plays_asks (sure_each fun i => sure_each fun j => sure_overheard (s := s) (ready u).1 shown caps (i := i) (j := j) fun v =>
    (congrArg pointsIn (e.old _ (old_iff.2 v)).1).trans (by rw [party_old]; rfl))).bind ?_
  rintro ⟨x, w₂⟩ ⟨hx, same : w₂ = w'⟩
  rw [same]
  have sum : ∑ i ∈ ({i | i.val < L.n l.new} : Finset Party), lagrange {i | i.val < L.n l.new} i • ∑ j ∈ l.signers, x i j = ringElement κ.ok := by
    refine (sum_congr rfl fun i v => ?_).trans ((((Scene.total_low (ready u).1).map (LinearMap.fst ZQ _ _)) _
      ((sized l.new).2.1.trans (card_first (sized l.new).2.2).ge) 0).trans ((congrArg (·.1) Scene.total_zero).trans secret))
    exact congrArg (lagrange _ i • ·) ((sum_congr rfl fun j t => hx i j (mem_filter.1 v).2 t).trans Prod.fst_sum.symm)
  dsimp only
  rw [sum]
  have told (i run x) (t : w'.log.Started i run x) : Told ((d.moved κ).table, k.1) (Visits [l]) l.new i run x :=
    (st.started _ _ _ t).elim False.elim fun ⟨_, a, b⟩ => ⟨_, b, a, le_rfl, .inr ⟨l, .head _, rfl⟩⟩
  have fit : Fit w'.log := fit_of st.corrupt (fun _ => visited (.inl rfl) fun i run _ _ _ t => ⟨i, run, told _ _ _ t⟩) fun r v =>
    (card_le_card fun j t => by
      simp only [fallen, mem_filter, mem_univ, true_and, mem_union, notMem_empty, false_or, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, sup_singleton, mem_sup] at t ⊢
      rcases t with (t | t) | t <;> exact ⟨_, t⟩).trans_lt (few r v)
  exact Sure.mono (plays_signs key short) fun _ ⟨e, v⟩ => ⟨e ▸ fit, e ▸ fresh_of fit fun _ _ _ _ _ _ t => ((told_late (told _ _ _ t)).2 _ rfl).elim, v⟩
attribute [local irreducible] Quantum.Attacker.shadow probing chance around passes in
theorem heard : Heard := fun _ _ _ _ _ _ _ _ _ _ _ _ sized opened shown aligned miss path few =>
  have w := listener_wins sized opened shown aligned miss path few
  ⟨w, (covers ..).1.symm ▸ w, fun moment => by have := w.1 moment; cases moment <;> exact (chance_probing ..).trans this,
    fun test => (chance_probing ..).trans (w.2 test)⟩
section
open Graupel.Reshare.Moves.Control.Paths
variable {o : Move (scheme F) → Bool} {b w w' : ℕ}
attribute [local irreducible] Moves.Control.round each in
theorem listening_paid {y : Moves.Control.Given L kem} {name P₀ r msg} (ora : ∀ z, (o (.oracle z)).toNat ≤ b)
    (first : ∀ i run, (o (.step i run (order y.1.pk ⟨0, name, P₀, r⟩))).toNat ≤ w) (later : ∀ i run m, (o (.step i run (.inr (.inr m)))).toNat ≤ w') :
    Walk (counting Move.Reply o) (listening F read y name ⟨P₀, r, fun _ => ∅⟩ msg) (49156 * b + 512 * w' + 256 * w) fun _ => True := by
  have go {k : ℕ} {x : Number → Input' L kem} {M : Number → Prop} [DecidablePred M] {n m} (h : ∀ i run j, (o (.step i run (x j))).toNat ≤ k) (i : n + 256 * k ≤ m) :=
    walk_plain (u := counting Move.Reply o) (ek := y.2) (q := ⟨0, name, P₀, r⟩) (run := runTo r) (x := x) (P := M) (I := (· ≤ ·))
      (G := fun _ => True) trivial (fun _ _ _ => le_trans) (fun j _ _ _ i => Walk.map ((paid (h _ _ j) i).mono fun _ i => ⟨i, trivial⟩)) i
  have one {z : Query kem.CT} {n m : ℕ} (i : n + 1 ≤ m) : Walk (counting Query.Ans fun _ => true) (call z) m fun y => n ≤ y.2 :=
    walk_call (by show 1 ≤ m; omega) fun _ _ e => by rw [show _ = m - 1 from e]; omega
  unfold listening
  simp only [toList_empty, takes, pure_bind]
  refine (go (fun _ _ _ => first _ _) le_rfl).bind ?_
  rintro ⟨⟨v, _⟩, m⟩ ⟨i, rfl, -⟩
  refine (go (n := 49156 * b + 256 * w') (fun _ _ _ => later _ _ _) (by omega)).bind ?_
  rintro ⟨⟨_, _⟩, m⟩ ⟨i, rfl, -⟩
  refine (go (n := 49156 * b) (fun _ _ _ => later _ _ _) (by omega)).bind ?_
  rintro ⟨⟨v', _⟩, m⟩ ⟨i, rfl, -⟩
  refine (Walk.via (u := counting Query.Ans fun _ => true) (s := 49152) (P := fun _ => True) (Sim := fun n m => 4 * b + n * b ≤ m) ?_
    ((walk_each (I := fun k s => 384 * k ≤ s) (G := fun _ _ => True) (m := 0) (fun _ k s u => (walk_each (I := fun k' s => 384 * k + 3 * k' ≤ s)
      (G := fun _ _ => True) (m := 0) (fun _ k' s u => (one (n := 384 * k + 3 * k' + 2) (by omega)).bind fun _ u => (one (n := 384 * k + 3 * k' + 1) u).bind
        fun _ u => (one u).bind fun _ u => by exact ⟨u, trivial⟩) (by omega)).mono fun _ u => ⟨u.1, trivial⟩) (by omega)).mono fun _ _ => trivial)
    (by omega)).bind fun _ ⟨_, _, i⟩ => ?_
  · intro x n m i pos
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from pos)
    exact (paid (n := 4 * b + n * b) (ora x) (by rw [add_one_mul] at i; omega)).mono fun _ u => ⟨n, rfl, u⟩
  · exact (paid (n := 3 * b) (ora _) (by omega)).bind fun _ i => (paid (n := 2 * b) (ora _) (by omega)).bind fun _ i =>
      (paid (n := b) (ora _) (by omega)).bind fun _ i => (paid (n := 0) (ora _) (by omega)).bind fun _ _ => trivial
attribute [local irreducible] around listening in
theorem brief : Brief := fun E L kem F S read c d P₀ r msg y => by
  have one {o : Call F S → Bool} {k b w w'} (h₁ h₂ h₄) (h₅ : ∀ (y : Moves.Control.Given L kem) i run, (o (.inl (.inl (.step i run
      (order y.1.pk ⟨0, F.hash (AfterKeygen.title d.handle y.1), P₀, r⟩))))).toNat ≤ w) (h₆) := around_paid (o := o) (c := c) (d := d) (k := k) h₁ h₂
    (fun y => listening_paid (read := read) (msg := msg) (b := b) (w' := w') h₄ (h₅ y) h₆) y
  refine ⟨one (k := 0) (b := 1) (w := 0) (w' := 0) le_rfl le_rfl (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl),
    one (k := 1) (b := 0) (w := 1) (w' := 1) le_rfl le_rfl (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl),
    fun x => Law.calls_mono (one (k := 0) (b := 0) (w := if x = 0 ∨ x = r then 1 else 0) (w' := 0)
      le_rfl le_rfl (fun _ => le_rfl) (fun _ _ _ => ?_) (fun _ _ _ => by simp [onBelow, told])) (by unfold Moves.Control.twice; split_ifs <;> omega)⟩
  show (decide (x ∈ told _)).toNat ≤ _
  rw [told_order]
  split_ifs with h
  exacts [Bool.toNat_le _, by simpa using not_or.1 h]
end
theorem shown_kem : Shown := by
  refine ⟨⟨Bool, Unit, Key, unif _, fun _ c => (c, c), fun _ c => c, fun _ => []⟩, { Sd := Bool × Unit, gen := id, law := (PMF.map_id _).symm },
    id, fun _ _ _ => rfl, fun _ _ => rfl, ?_, fun _ _ c => ?_⟩
  · refine (congrArg ENNReal.toReal (Adaptive.Control.fixed_false _ ?_)).le
    exact fun _ _ => decide_eq_false (· rfl)
  · refine (@Paths.odds_sample _ (unif Key) (· = c) fun _ => Classical.propDecidable _).trans_le ?_
    rw [mean_ind_eq, Paths.unif_key]; simp
theorem listens : Listens := ⟨heard, brief, shown_kem⟩
end Graupel.Reshare.Moves.Steady.Control
