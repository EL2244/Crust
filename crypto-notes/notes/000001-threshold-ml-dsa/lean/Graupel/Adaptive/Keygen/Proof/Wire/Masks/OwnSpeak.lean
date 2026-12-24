import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Moved
import Graupel.Keygen.Links.Proof.Sim.Gather
/-! # The layer hides the secrets of h: the messages of h under the two stores -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Stream Point View Draw Padded follows)
open Graupel.Keygen.Links (Tools Seat Steps Peer Message among used prim)
open Graupel.Keygen.Links.Trim (Near Calm leaves_seq leaves_all)
variable {Λ : Tools} {T N : ℕ} {h : Party} {e : Spare} {P P' : Stand} {C : Finset Party} {α β : Type}

/-! ## Reads that keep the store -/
def lower (O : Finset Party) : (z : Keygen.Links.Public ⊕ Secret Λ) → Base Λ (Two Keygen.Links.Public.Ans (Tools.Secret.Ans Λ) z)
  | .inl (.inl (.inl z)) => reading call (.inl (.inl (.inl z))) | .inl (.inl (.inr z)) => reading call (.inl (.inr z))
  | .inl (.inr z) => reading call (.inr (.inl z)) | .inr (.inl z) => reading call (.inr (.inr (.inl (turned O z))))
  | .inr (.inr z) => reading call (.inr (.inr (.inr z)))
theorem reads_lower {O} (p : Keygen.Links.Base Λ α) : Calm Reads (p.via (lower O)) :=
  calm_via (fun z => by rcases z with ((z | z) | z) | z | z <;> exact Near.call trivial) p
section
variable (N) (w : Vault Λ) (i j : Party) (d : Λ.Hist)
def padsOf (ι : ℕ) : Base Λ Padded := (w.store.1.zeroShare N ∅ i ι d).via (lower (w.store.2 i))
def streamOf (x : Keygen.Links.Input Λ.Name Λ.Hist) : Base Λ Point := (·.2.1) <$> (w.store.1.stream ∅ i j x).via (lower (w.store.2 i))
variable {N}
theorem real_pad (ι x) : (w.real N call C (.inr (.pad i ι d x)) : Base Λ _) = (fun u => (x + u, w)) <$> padsOf N w i d ι := by
  unfold Vault.real running
  rw [serve_call]
  exact (Functor.map_map ..).trans ((congrArg _ (via_map ..)).trans (Functor.map_map ..))
theorem real_point : (w.real N call C (.inr (.point i j true d)) : Base Λ _) = (·, w) <$> streamOf w i j (i, j, .point d.1 d) := by
  unfold Vault.real running streamOf
  rw [serve_call]
  refine (Functor.map_map ..).trans ((congrArg _ (via_map ..)).trans ((Functor.map_map ..).trans ?_))
  rw [Functor.map_map]; rfl
theorem real_encrypt (x) : (w.real N call C (.inr (.encrypt i j d x)) : Base Λ _) =
    (fun u => (x + u, w)) <$> streamOf w i j (i, j, .encrypt d.1 d) := by
  unfold Vault.real running streamOf
  rw [serve_call]
  refine (Functor.map_map ..).trans ((congrArg _ (via_map ..)).trans ((Functor.map_map ..).trans ?_))
  rw [Functor.map_map]; rfl
end
theorem serve_prim (x : Keygen.Links.Prim Λ) (w : Vault Λ) :
    ((prim x).serve (guarded N h call C e P) w : Base Λ _) = guarded N h call C e P (.inr x) w := serve_call ..

/-! ## A loop that records points -/
/-- The recorded points after a loop, where g names the point that each pass records. -/
def sets : {n : ℕ} → (Fin n → Party) → (Fin n → Option Point) → (Party → Point) → Party → Point
  | 0, _, _, y => y
  | _ + 1, ι, g, y => sets (fun k => ι k.succ) (fun k => g k.succ) ((g 0).elim y (update y (ι 0)))
theorem sets_off : ∀ {n : ℕ} (ι : Fin n → Party) (g y) {p}, (∀ k, ι k ≠ p) → sets ι g y p = y p
  | 0, _, _, _, _, _ => rfl
  | _ + 1, ι, g, y, p, e => (sets_off _ _ _ fun k => e k.succ).trans (by cases g 0; exacts [rfl, update_of_ne (e 0).symm ..])
theorem sets_on : ∀ {n : ℕ} (ι : Fin n → Party) (g y), Injective ι → ∀ k, sets ι g y (ι k) = (g k).getD (y (ι k))
  | 0, _, _, _, _, k => k.elim0
  | _ + 1, ι, g, y, inj, k => by
    refine Fin.cases ?_ (fun k => ?_) k
    · refine (sets_off _ _ _ fun k a => Fin.succ_ne_zero k (inj a)).trans ?_
      cases g 0; exacts [rfl, update_self ..]
    · refine (sets_on (fun k => ι k.succ) _ _ (inj.comp (Fin.succ_injective _)) k).trans (congrArg _ ?_)
      cases g 0; exacts [rfl, update_of_ne (fun a => Fin.succ_ne_zero k (inj a)) ..]
theorem serve_sets (w : Vault Λ) : ∀ {n : ℕ} (ι : Fin n → Party) (f : Fin n → Steps Λ β) (q : Fin n → Base Λ β) (g : Fin n → β → Option Point),
    (∀ k y, (f k).serve (guarded N h call C e P) (regive y w) = (fun v => (v, regive ((g k v).elim y (update y (ι k))) w)) <$> q k) → ∀ y,
    (each n f).serve (guarded N h call C e P) (regive y w) = (fun v => (v, regive (sets ι (fun k => g k (v k)) y) w)) <$> each n q
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, ι, f, q, g, hf, y => by
    rw [each_succ, each_succ, serve_seq, hf, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [serve_seq, serve_sets w (fun k => ι k.succ) _ (fun k => q k.succ) (fun k => g k.succ) (fun k => hf k.succ), bind_map_left,
      _root_.map_bind]
    rfl
theorem serve_loop (w : Vault Λ) (S : Party → Prop) [Zero β] (f : Party → Steps Λ β) (q : Party → Base Λ β) (g : Party → β → Point)
    (hf : ∀ j y, S j → (f j).serve (guarded N h call C e P) (regive y w) = (fun v => (v, regive (update y j (g j v)) w)) <$> q j) (y) :
    (among S f).serve (guarded N h call C e P) (regive y w) =
      (fun v => (v, regive (fun j => if S j then g j (v j) else y j) w)) <$> among S q := by
  refine (serve_sets w id _ (fun j => if S j then q j else pure 0) (fun j v => if S j then some (g j v) else none) (fun j y => ?_) y).trans
    (congrArg (· <$> _) (funext fun v => congrArg (fun u => (v, regive u w)) (funext fun j => ?_)))
  · by_cases s : S j
    · simp only [if_pos s]; exact hf j y s
    · simp only [if_neg s]; rfl
  · refine (sets_on id _ y injective_id j).trans ?_
    split_ifs <;> rfl

/-! ## The dealing -/
section
variable (T N h e C) (w : Vault Λ) (d : Λ.Hist)
/-- What the tables give in round 24: the streams toward fallen parties, and the pads of points that travel to them. -/
def dealing : Base Λ ((Party → Point) × (Party → Point)) := do
  let s ← among (· ∈ follows T N h) fun j => if j ∈ C then streamOf w h j (h, j, .point d.1 d) else pure 0
  (s, ·) <$> among (fun j => Peer N h j ∧ j ∉ follows T N h) fun j => if j ∈ C then streamOf w h j (h, j, .encrypt d.1 d) else pure 0
variable (P) (f : Draw) (s : Party → Point)
/-- The streams and the points of h, for the draws f and the streams s toward fallen parties. -/
def streams (j : Party) : Point := if j ∈ follows T N h then (if j ∈ C then s j else P.streams j) else 0
def dealtBy : Party → Point := Keygen.Whole.through T N h f.dealt (streams T N h P C s)
end
theorem reads_dealing (w : Vault Λ) (d) : Calm Reads (dealing T N h C w d) :=
  Near.seq (Near.each fun _ => calm_ite (calm_ite (calm_map _ (reads_lower _)) trivial) trivial) fun _ =>
    calm_map _ (Near.each fun _ => calm_ite (calm_ite (calm_map _ (reads_lower _)) trivial) trivial)
theorem among_map {Q : Type} {R : Q → Type} [Zero α] [Zero β] (S : Party → Prop) (q : Party → Prog Q R α) (g : Party → α → β) :
    among S (fun j => g j <$> q j) = (fun v j => if S j then g j (v j) else 0) <$> among S q := by
  refine Eq.trans (congrArg (each 128) (funext fun j => ?_)) (each_map _ fun j v => if S j then g j v else 0)
  by_cases s : S j
  · simp only [if_pos s]
  · simp only [if_neg s]; rfl
theorem loop_points (w : Vault Λ) (d : Λ.Hist) (y) :
    ((among (· ∈ follows T N h) fun j => prim (.point h j true d)).serve (guarded N h call C e P) (regive y w) : Base Λ _) =
      (fun s => (streams T N h P C s, regive (fun j => if j ∈ follows T N h then streams T N h P C s j else y j) w)) <$>
        among (· ∈ follows T N h) fun j => if j ∈ C then streamOf w h j (h, j, .point d.1 d) else pure 0 := by
  rw [serve_loop w _ _ (fun j => (fun v => if j ∈ C then v else P.streams j) <$>
      if j ∈ C then streamOf w h j (h, j, .point d.1 d) else pure 0) (fun _ v => v) fun j y s => ?_, among_map, Functor.map_map]
  · refine congrArg (· <$> _) (funext fun s => Prod.ext (funext fun j => ?_) (congrArg (regive · w) (funext fun j => ?_))) <;>
      by_cases q : j ∈ follows T N h <;> simp only [streams, q, if_true, if_false]
  · have ne : j ≠ h := (mem_filter.1 s).2.2.1
    rw [serve_prim, guarded, if_neg fun a => ne a.1]
    by_cases q : j ∈ C
    · simp only [q, not_true, and_false, if_false, if_true, true_and]; rw [real_point, Functor.map_map, Functor.map_map]; rfl
    · simp only [q, not_false_iff, and_true, if_false, if_true, true_and]; rfl
theorem loop_sealed (w : Vault Λ) (d : Λ.Hist) (x y : Party → Point) :
    ((among (fun j => Peer N h j ∧ j ∉ follows T N h) fun j => prim (.encrypt h j d (x j))).serve (guarded N h call C e P) (regive y w) : Base Λ _) =
      (fun u => (fun j => if Peer N h j ∧ j ∉ follows T N h then (if j ∈ C then (if P.keep then x j else 0) + u j else e.sealed j) else 0,
        regive (fun j => if Peer N h j ∧ j ∉ follows T N h then x j else y j) w)) <$>
        among (fun j => Peer N h j ∧ j ∉ follows T N h) fun j => if j ∈ C then streamOf w h j (h, j, .encrypt d.1 d) else pure 0 := by
  rw [serve_loop w _ _ (fun j => (fun v => if j ∈ C then (if P.keep then x j else 0) + v else e.sealed j) <$>
      if j ∈ C then streamOf w h j (h, j, .encrypt d.1 d) else pure 0) (fun j _ => x j) fun j y _ => ?_, among_map, Functor.map_map]
  · refine congrArg (· <$> _) (funext fun s => Prod.ext (funext fun j => ?_) (congrArg (regive · w) (funext fun j => ?_))) <;>
      by_cases q : Peer N h j ∧ j ∉ follows T N h <;> simp only [q, not_false_iff, and_self, if_true, if_false]
  · rw [serve_prim, guarded, if_neg (not_not.2 rfl)]
    by_cases q : j ∈ C
    · simp only [if_pos q]; rw [real_encrypt, Functor.map_map, Functor.map_map]; rfl
    · simp only [if_neg q]; rfl
theorem speak_deal {b : Seat Λ} (me : b.me = h) (low : h.val < T) (w : Vault Λ) (y) :
    ((b.speak T N 24).serve (guarded N h call C e P) (regive y w) : Base Λ _) = (fun r =>
      let f : Draw := { b.draw with e := Keygen.Links.errors P.errors }; let x := dealtBy T N h P C f r.1
      (({ rows := f.rows b.view.table, sealed := fun j => if Peer N h j ∧ j ∉ follows T N h then
            (if j ∈ C then (if P.keep then x j else 0) + r.2 j else e.sealed j) else 0 },
          { b with round := 24, draw := f, points := x h }),
        regive (fun j => if Peer N h j ∧ j ∉ follows T N h then x j else if j ∈ follows T N h then streams T N h P C r.1 j else y j) w)) <$>
      dealing T N h C w b.hist := by
  subst me
  have e₀ : b.speak T N 24 = (do
      let f : Draw := { b.draw with e := Keygen.Links.errors (← prim (.errors b.me b.hist)) }
      let deal := Keygen.Whole.through T N b.me f.dealt (← among (· ∈ follows T N b.me) fun j => prim (.point b.me j true b.hist))
      let c ← among (fun j => Peer N b.me j ∧ j ∉ follows T N b.me) fun j => prim (.encrypt b.me j b.hist (deal j))
      pure ({ rows := f.rows b.view.table, sealed := c }, { b with round := 24, draw := f, points := deal b.me })) := if_pos low
  rw [e₀, serve_seq, serve_prim, guarded, if_pos rfl, pure_bind, serve_seq, loop_points, bind_map_left, dealing, _root_.map_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [serve_seq, loop_sealed, bind_map_left, Functor.map_map, ← bind_pure_comp]
  rfl

/-! ## The other messages -/
theorem used_add (ι : ℕ) (x y : Padded) : used ι (x + y) = used ι y + used ι x := by
  unfold used
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun f => ?_) (add_zero _).symm))
  · dsimp only [Prod.fst_add]; split_ifs; exacts [add_comm .., (add_zero _).symm]
  · dsimp only [Prod.fst_add, Prod.snd_add]; split_ifs; exacts [add_comm .., (add_zero _).symm]
  · dsimp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    cases f <;> dsimp only <;> first | exact (add_zero _).symm | (split_ifs; exacts [add_comm .., (add_zero _).symm])
variable (T) in
/-- The message of h from the message m of the layer's own step. -/
def patched (b : Seat Λ) (ι : ℕ) (m : Message) : Message :=
  { m with padded := m.padded + (if 30 ≤ ι then 0 else used ι (b.share T ι)), shown := if ι = 26 then b.draw.projected b.view.bits else 0
           list := if ι = 29 then b.view.list b.points else 0 }
/-- The state of h with 0 for its shares, the draws f and the points u. -/
abbrev bare (b : Seat Λ) (f : Draw) (u : Point) : Seat Λ := { b with held := 0, draw := f, points := u }
theorem tags_back (b : Seat Λ) (x) (y) (w : Vault Λ) : ((b.tagsTo N x).serve (guarded N h call C e P) w : Base Λ _) =
    (fun r => (r.1, regive w.given r.2)) <$> (b.tagsTo N x).serve (guarded N h call C e P') (regive y w) :=
  serve_neutral (calm_tags b (fun _ _ _ _ => trivial) x) w.given (regive y w)
theorem speak_bare {b : Seat Λ} (me : b.me = h) (low : h.val < T) (keep : P.keep) (drop : P'.keep = false) {ι : ℕ} (r : 23 ≤ ι ∧ ι ≤ 31)
    (ne : ι ≠ 24) (f u y) (w : Vault Λ) : ((b.speak T N ι).serve (guarded N h call C e P) w : Base Λ _) = (fun r =>
      ((patched T b ι r.1.1, { r.1.2 with held := b.held, draw := b.draw, points := b.points }), regive w.given r.2)) <$>
      ((bare b f u).speak T N ι).serve (guarded N h call C e P') (regive y w) := by
  subst me
  have pad (x : Padded) : ((used ι <$> prim (.pad b.me ι b.hist x)).serve (guarded N b.me call C e P) w : Base Λ _) =
      (fun z => (used ι z + used ι x, w)) <$> padsOf N w b.me b.hist ι := by
    rw [serve_map, serve_prim, guarded, if_neg (by simp [keep]), real_pad, Functor.map_map]; simp only [used_add]
  have pad' (x : Padded) : ((used ι <$> prim (.pad b.me ι b.hist x)).serve (guarded N b.me call C e P') (regive y w) : Base Λ _) =
      (fun z => (used ι z, regive y w)) <$> padsOf N w b.me b.hist ι := by
    rw [serve_map, serve_prim, guarded, if_pos (by simp [drop]), real_pad, Functor.map_map]; simp only [zero_add]; rfl
  obtain rfl | rfl | rfl | rest : ι = 30 ∨ ι = 31 ∨ ι = 28 ∨ ι = 23 ∨ ι = 25 ∨ ι = 26 ∨ ι = 27 ∨ ι = 29 := by omega
  · have vow (P : Stand) (w : Vault Λ) (x) : ((prim (.vow b.me b.hist x)).serve (guarded N b.me call C e P) w : Base Λ _) =
        padsOf N w b.me b.hist 31 >>= fun z => (·, { w with pad := (0 + z).2.2.2 }) <$> sample (unif Keygen.Links.Vow) := by
      rw [serve_prim, guarded, if_neg (not_not.2 rfl), real_pad, bind_map_left]; rfl
    simp only [Seat.speak, serve_seq]
    rw [vow P w, vow P' (regive y w)]
    simp only [bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc, serve_pure, map_pure]
    refine congrArg _ (funext fun z => congrArg _ (funext fun v => ?_))
    erw [tags_back (P' := P') _ _ y, bind_map_left]
    exact congrArg _ (funext fun t => by simp only [patched, le_refl, if_true, add_zero]; rfl)
  · have reveal (P : Stand) (w : Vault Λ) : ((prim (.reveal b.me)).serve (guarded N b.me call C e P) w : Base Λ _) =
        (·, w) <$> sample (unif Digest) := by rw [serve_prim, guarded, if_pos rfl]
    simp only [Seat.speak, serve_seq]
    erw [reveal, reveal]
    simp only [bind_map_left, _root_.map_bind, serve_pure, map_pure]
    refine congrArg _ (funext fun v => ?_)
    erw [tags_back (P' := P') _ _ y, bind_map_left]
    exact congrArg _ (funext fun t => by simp only [patched, Nat.reduceLeDiff, if_true, add_zero]; rfl)
  · simp only [Seat.speak, serve_seq]
    erw [pad, pad']
    simp only [bind_map_left, _root_.map_bind, serve_pure, map_pure]
    refine congrArg _ (funext fun z => ?_)
    erw [tags_back (P' := P') _ _ y, bind_map_left]
    rfl
  obtain rfl | rfl | rfl | rfl | rfl := rest
  all_goals
    simp only [Seat.speak, serve_seq]
    erw [pad, pad']
    simp only [bind_map_left, _root_.map_bind, serve_pure, map_pure, low, if_true]
    rfl
/-- What the layer's own message and state are after a message other than that of round 24. -/
theorem bare_leaves {b : Seat Λ} (me : b.me = h) {ι : ℕ} (r : 23 ≤ ι ∧ ι ≤ 31) (ne : ι ≠ 24) (w : Vault Λ) : Leaves (fun r =>
      r.1.2 = { b with round := ι, vow := r.1.2.vow, opening := r.1.2.opening } ∧ (ι ≠ 30 → r.1.2.vow = b.vow) ∧
      (ι ≠ 31 → r.1.2.opening = b.opening) ∧ r.1.1.rows = 0 ∧ r.1.1.sealed = 0 ∧ r.1.1.list = (if ι = 29 then b.view.list b.points else 0) ∧
      Same w r.2 .names ∧ Same w r.2 .given ∧ (ι ≠ 30 → Same w r.2 .pad))
    ((b.speak T N ι).serve (guarded N h call C e P) w : Base Λ _) := by
  have calm (n) (l : n = .pad → ι ≠ 30) (l' : n ≠ .opened) : Calm (¬ Moves h n ·) (b.speak T N ι) := by
    have tags (s : Seat Λ) (x) : Calm (¬ Moves h n ·) (s.tagsTo N x) := calm_tags s (fun _ _ _ _ => by cases n <;> nofun) x
    have pad (i d x) : Calm (¬ Moves h n ·) (used ι <$> prim (Λ := Λ) (.pad i ι d x)) := calm_map _ (Near.call (by cases n <;> nofun))
    obtain rfl | rfl | rfl | rest : ι = 30 ∨ ι = 31 ∨ ι = 28 ∨ ι = 23 ∨ ι = 25 ∨ ι = 26 ∨ ι = 27 ∨ ι = 29 := by omega
    · exact Near.seq (Near.call (by cases n <;> first | exact absurd rfl (l rfl) | nofun)) fun _ => Near.seq (tags ..) fun _ => trivial
    · exact Near.seq (Near.call (by cases n <;> nofun)) fun _ => Near.seq (tags ..) fun _ => trivial
    · exact Near.seq (pad ..) fun _ => Near.seq (tags ..) fun _ => trivial
    obtain rfl | rfl | rfl | rfl | rfl := rest
    all_goals exact Near.seq (pad ..) fun _ => trivial
  have both {A B : (Message × Seat Λ) × Vault Λ → Prop} {p : Base Λ _} (a : Leaves A p) (b : Leaves B p) : Leaves (fun r => A r ∧ B r) p := by
    induction p with
    | ret => exact ⟨a, b⟩
    | draw l k ih => exact fun v => ih v (a v) (b v)
    | ask x k ih => exact fun v => ih v (a v) (b v)
  have shape : Leaves (fun r : Message × Seat Λ => r.2 = { b with round := ι, vow := r.2.vow, opening := r.2.opening } ∧ (ι ≠ 30 → r.2.vow = b.vow) ∧
      (ι ≠ 31 → r.2.opening = b.opening) ∧ r.1.rows = 0 ∧ r.1.sealed = 0 ∧ r.1.list = if ι = 29 then b.view.list b.points else 0)
      (b.speak T N ι) := by
    obtain rfl | rfl | rfl | rest : ι = 30 ∨ ι = 31 ∨ ι = 28 ∨ ι = 23 ∨ ι = 25 ∨ ι = 26 ∨ ι = 27 ∨ ι = 29 := by omega
    · exact leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ => ⟨rfl, (absurd rfl ·), fun _ => rfl, rfl, rfl, rfl⟩
    · exact leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ => ⟨rfl, fun _ => rfl, (absurd rfl ·), rfl, rfl, rfl⟩
    · exact leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
    obtain rfl | rfl | rfl | rfl | rfl := rest
    all_goals exact leaves_seq (leaves_all _) fun _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
  have pad : Leaves (fun r => ι ≠ 30 → Same w r.2 .pad) ((b.speak T N ι).serve (guarded N h call C e P) w : Base Λ _) := by
    by_cases q : ι = 30
    exacts [leaves_mono (leaves_all _) fun _ _ a => absurd q a, leaves_mono (serve_same .pad (calm _ (fun _ => q) nofun) w) fun _ a _ => a]
  exact leaves_mono (both (Keygen.Links.Trim.leaves_serve shape _ w) (both (serve_same .names (calm _ nofun nofun) w)
    (both (serve_same .given (calm _ nofun nofun) w) pad))) fun r ⟨⟨a1, a2, a3, a4, a5, a6⟩, a⟩ => ⟨a1, a2, a3, a4, a5, a6, a⟩
end Graupel.Adaptive.Keygen.Wire.Hide
