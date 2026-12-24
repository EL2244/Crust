import Nunatak.Whole.Proof.Calls
/-! # The reads of the batches under the honest pair's key

Each run of a batch has a well-formed plan, so an ask reads the seeds of each piece at 65 names at most. One of the three pieces
lies under the honest pair's key. The link reads one seed and one pad to take bytes, and one of each to send them. -/
noncomputable section
namespace Nunatak.Whole.Kmac
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {L : ℕ} {W : World} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool}

/-- The program makes at most `n` marked calls on each path, and each result has `P`. -/
def Spend (o : Q → Bool) (n : ℕ) (P : α → Prop) (p : Prog Q R α) : Prop := p.Calls o n ∧ Leaves P p
namespace Spend
variable {a b n : ℕ} {P : α → Prop} {P' : β → Prop} {p p' : Prog Q R α} {f : α → Prog Q R β}
theorem pure {x : α} (h : P x) : Spend (R := R) o n P (Pure.pure x) := ⟨trivial, h⟩
theorem bind (hp : Spend o a P p) (hf : ∀ x, P x → Spend o b P' (f x)) (l : a + b ≤ n) : Spend o n P' (p >>= f) :=
  ⟨(calls_bind_leaves hp.1 hp.2 fun x h => (hf x h).1).mono l, leaves_bind hp.2 fun x h => (hf x h).2⟩
theorem free (h : p.Calls o n) : Spend o n (fun _ => True) p := ⟨h, leaves_all (fun _ => trivial) p⟩
theorem first (hp : p.Calls o 0) (hf : ∀ x, Spend o n P' (f x)) : Spend o n P' (p >>= f) :=
  (free hp).bind (fun x _ => hf x) (by omega)
theorem last (hp : Spend o n P p) (hf : ∀ x, P x → Spend o 0 P' (f x)) : Spend o n P' (p >>= f) := hp.bind hf le_rfl
theorem ite {c : Prop} {d : Decidable c} (h : c → Spend o n P p) (h' : Spend o n P p') : Spend o n P (@_root_.ite _ c d p p') := by
  split
  exacts [h ‹_›, h']
theorem mono (h : Spend o a P p) (l : a ≤ n) : Spend o n P p := ⟨h.1.mono l, h.2⟩
theorem map {g : α → β} (h : Spend o n (fun x => P' (g x)) p) : Spend o n P' (g <$> p) := ⟨h.1.map, leaves_map g h.2⟩
theorem serve {o' : Q' → Bool} {Inv : σ → Prop} {h : (x : Q') → σ → Prog Q R (R' x × σ)} {k : ℕ}
    (hh : ∀ x s, Inv s → Spend o (k * (o' x).toNat) (fun r => Inv r.2) (h x s)) {p : Prog Q' R' α} {m : ℕ} (hp : p.Calls o' m)
    {s : σ} (hs : Inv s) : (p.serve h s).Calls o (k * m) := by
  induction p generalizing m s with
  | ret a => trivial
  | draw l g ih => exact fun b => ih b (hp b) hs
  | ask x g ih =>
    refine (calls_bind_leaves (hh x s hs).1 (hh x s hs).2 fun r hr => ih r.1 (hp.2 r.1) hr).mono ?_
    rw [← Nat.mul_add, Nat.add_sub_cancel' hp.1]
end Spend

/-! ## The engine -/
/-- Each run has a well-formed plan. -/
def Planned (z : RState F M) : Prop := ∀ r ∈ z.runs, r.plan.Ok
namespace Planned
variable {z z' : RState F M} (h : Planned z)
include h
theorem same (e : z'.runs = z.runs) : Planned z' := by unfold Planned; rwa [e]
theorem slip (k : SlipKind) (b : Prop) : Planned (z.slip k b) := h.same (Labels.slip_runs ..)
theorem named (rq : Request) (sd : Sid) : Planned (z.named rq sd) := by
  refine h.same ?_
  unfold RState.named
  dsimp only
  rw [Labels.slip_runs]
  split <;> rfl
theorem set (i : ℕ) {r : Run F M} (hr : r.plan.Ok) : Planned (z.setRun i r) :=
  fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h x) fun e => e ▸ hr
theorem add {r : Run F M} (hr : r.plan.Ok) : Planned { z with runs := z.runs ++ [r] } :=
  fun x hx => (List.mem_append.1 hx).elim (h x) fun e => List.mem_singleton.1 e ▸ hr
theorem fail (i : ℕ) {r : Run F M} (hr : r.plan.Ok) : Planned (z.failRun i r) := by
  unfold RState.failRun
  dsimp only
  split <;> exact h.set i hr
theorem get {i : ℕ} {r : Run F M} (e : z.runs[i]? = some r) : r.plan.Ok := h r (List.mem_of_getElem? e)
end Planned
/-- The hook makes `a` marked calls at most to read a seed of the key that party `c` lacks, and no other marked call. -/
structure Counted (h : Hook F M W Q R σ) (o : Q → Bool) (c : Party) (a : ℕ) : Prop where
  ora : ∀ y s, (h.ora y s).Calls o 0
  src : ∀ p rq sd s, (h.src p rq sd s).Calls o (if p = c then a else 0)
  sign : ∀ x s, (h.sign x s).Calls o 0
  settle : ∀ seed rq sd z s, (h.settle seed rq sd z s).Calls o 0
namespace Counted
variable {h : Hook F M W Q R σ} {c₀ : Party} {a : ℕ} (hc : Counted h o c₀ a)
include hc
theorem one (p rq sd s) : (h.src p rq sd s).Calls o a := (hc.src ..).mono (by split <;> omega)
theorem run (p : Engine.Ask F M α) (s : σ) : (h.run p s).Calls o 0 :=
  Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun y s => hc.ora (.inr y) s) (.none _ _) s
theorem fetch (p : Party) {rq : Request} (ok : rq.plan.Ok) (sd : Sid) (s : σ) :
    (h.fetch p rq sd s).Calls o (65 * if p = c₀ then a else 0) := by
  have src := hc.src p
  generalize (if p = c₀ then a else 0) = n at src ⊢
  have l : rq.plan.old.length * n ≤ 64 * n := Nat.mul_le_mul_right _ ok.2.1
  refine (src ..).bind_le (b := rq.plan.old.length * n + 0) (fun x => Prog.Calls.bind ?_ fun _ => trivial) (by omega)
  generalize (([], x.2) : List (Sid × Seed F M) × σ) = acc
  induction rq.plan.old generalizing acc with
  | nil => trivial
  | cons y l ih =>
    rw [List.foldlM_cons]
    exact Prog.Calls.bind_le (a := n + 0) ((src ..).bind fun _ => trivial) ih (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem seedsZ (c : Corruption) {rq : Request} (ok : rq.plan.Ok) (sd : Sid) {z : RState F M} (hz : Planned z) (s : σ) :
    Spend o (65 * a) (fun r => Planned r.2.1) (h.seedsZ c rq sd z s) := by
  refine Spend.last (.free ?_) fun _ _ => .pure (Planned.slip (z := z.known ..) hz _ _)
  refine (hc.fetch _ ok ..).bind_le (fun _ => (hc.fetch _ ok ..).bind fun _ => (hc.fetch _ ok ..).bind (b := 0) fun _ => trivial) ?_
  have inj : ∀ K K' : Piece, rq.plan.roles (lacking K) = c₀ → rq.plan.roles (lacking K') = c₀ → K = K' := fun K K' e e' =>
    Fin.rev_injective (rq.plan.roles.injective (e.trans e'.symm))
  split_ifs with h0 h1 h2 h2 h1 h2 h2 <;> first | omega | exact absurd (inj _ _ h0 h1) (by decide) | skip
  · exact absurd (inj _ _ h0 h2) (by decide)
  · exact absurd (inj _ _ h1 h2) (by decide)
variable (A : Mat) (c : Corruption) (piece : Party → ModPair) {z : RState F M} (hz : Planned z)
include hz
theorem takeBody (i : ℕ) {r : Run F M} (hr : r.plan.Ok) (b : Body F) (s : σ) :
    Spend o (65 * a) (fun x => Planned x.2.1) (z.takeBody h A c piece i r b s) := by
  unfold RState.takeBody
  split
  swap
  · exact .pure hz
  rename_i rq sd P e _ _
  refine .ite (fun _ => (hc.seedsZ c (Labels.Run.request_plan e ▸ hr) sd hz s).last fun ⟨seed, z₁, s₁⟩ h₁ => .first (hc.run ..) ?_) (.pure hz)
  rintro ⟨⟨out, st⟩, s₂⟩
  have ok : ∀ (k k' k'' : SlipKind) (p p' p'' : Prop) (d : Bool), Planned ((((z₁.slip k p).slip k' p').slip k'' p'').setRun i
      { r with st := st, done := d }) := fun _ _ _ _ _ _ _ => (((h₁.slip _ _).slip _ _).slip _ _).set i hr
  rcases out with _ | out
  · refine .pure ?_
    dsimp only
    split <;> exact ok _ _ _ _ _ _ _
  · exact .ite (fun _ => .ite (fun _ => .first (hc.settle ..) fun _ => .pure (ok _ _ _ _ _ _ _)) (.pure (ok _ _ _ _ _ _ _)))
      (.pure (ok _ _ _ _ _ _ _))
theorem step (x : FAsk F M W) (s : σ) :
    Spend o (65 * a * x.isRead.toNat) (fun r => Planned r.2.1) (engine h A c piece x (z, s)) := by
  rcases x with y | x
  · refine .first (hc.ora y s) fun r => .pure (Planned.slip ?_ _ _)
    rcases y with y | y
    · exact hz
    cases y <;> first | exact hz | exact hz.named _ _
  have one {x : RAsk F M} (e : FAsk.isRead (W := W) (.inr x) = true)
      (k : Spend o (65 * a) (fun r => Planned r.2.1) (engine h A c piece (.inr x) (z, s))) :
      Spend o (65 * a * (FAsk.isRead (W := W) (.inr x)).toNat) (fun r => Planned r.2.1) (engine h A c piece (.inr x) (z, s)) :=
    k.mono (by rw [e]; exact (Nat.mul_one _).ge)
  cases x with
  | start plan =>
    exact .ite (fun g => .first (.sample _ _) fun _ => .pure (Planned.add (z := RState.reads ..) (hz.slip _ _) g.2.1)) (.pure hz)
  | join plan n₁ =>
    exact one rfl (.ite (fun g => .first (.sample _ _) fun _ => .first (hc.ora ..) fun _ =>
      .last (hc.seedsZ c (rq := ⟨plan, _, _⟩) g.2.1 _ ((hz.slip _ _).named _ _) _) fun _ h₁ => .pure (h₁.add g.2.1)) (.pure hz))
  | adopt i n₂ =>
    refine one rfl ?_
    simp only [engine]
    split
    swap
    · exact .pure hz
    rename_i r e
    have hr := hz.get e
    exact .ite (fun _ => .first (hc.ora ..) fun _ => .last (hc.seedsZ c (rq := ⟨r.plan, _, _⟩) hr _ (hz.named _ _) _)
      fun _ h₁ => .pure (h₁.set i hr)) (.pure hz)
  | deal rq t₁ t₂ =>
    exact one rfl (.ite (fun g => .first (hc.ora ..) fun _ => .last (hc.seedsZ c g.2 _ (hz.named _ _) _) fun _ h₁ =>
      .ite (fun _ => .first (hc.run ..) fun _ => .pure h₁) (.pure h₁)) (.pure hz))
  | part i x mac =>
    refine one rfl ?_
    simp only [engine]
    split
    swap
    · exact .pure hz
    rename_i r e
    split
    swap
    · exact .pure hz
    rename_i rq sd e₁ _
    have hr := hz.get e
    exact .ite (fun _ => .last (hc.seedsZ c (Labels.Run.request_plan e₁ ▸ hr) _ hz _) fun _ h₁ => .first (hc.run ..) fun _ =>
      .ite (fun _ => .first (hc.run ..) fun _ => .ite (fun _ => .first (hc.run ..) fun _ => .pure ((h₁.slip _ _).set i hr))
        (.pure ((h₁.slip _ _).set i hr))) (.pure ((h₁.slip _ _).set i hr))) (.pure hz)
  | body i b =>
    refine one rfl ?_
    simp only [engine]
    split
    swap
    · exact .pure hz
    rename_i r e
    split
    · exact .ite (fun _ => hc.takeBody A c piece hz i (hz.get e) b s) (.pure hz)
    · exact .pure hz
  | relay i =>
    refine one rfl ?_
    simp only [engine]
    split
    swap
    · exact .pure hz
    rename_i r e
    split
    swap
    · exact .pure hz
    refine .ite (fun _ => .pure hz) ?_
    split
    swap
    · exact .pure hz
    split
    · exact .ite (fun _ => hc.takeBody A c piece hz i (hz.get e) _ s) (.pure (hz.fail i (hz.get e)))
    · exact .pure hz
  | sign x => cases x <;> simp only [engine] <;> first | exact .pure hz | exact .map ⟨hc.sign .., leaves_all (fun _ => hz) _⟩
  | spoil i =>
    simp only [engine]
    split
    · rename_i r e
      exact .ite (fun _ => .pure (hz.fail i (hz.get e))) (.pure hz)
    · exact .pure hz
  | view i => exact .pure hz
  | onlineKey i =>
    refine one rfl ?_
    simp only [engine]
    split
    swap
    · exact .pure hz
    rename_i r e
    split
    · rename_i rq sd e₁ _
      exact .last (hc.seedsZ c (Labels.Run.request_plan e₁ ▸ hz.get e) _ hz _) fun _ h₁ => .pure h₁
    · exact .pure hz

/-! ## The link as bytes -/
variable (C : Wire.Code F M L) {hash : (y : Wire.Hash) → Prog Q R y.Reply} (hh : ∀ y, (hash y).Calls o 0)
  {pad : Party → Sid → Signer → Fin 1025 → Prog Q R (Fin L → Fin 256)} {b : ℕ} (hp : ∀ p s i j, (pad p s i j).Calls o b)
include hh hp
theorem answer (i : ℕ) (y) (s : σ) : Spend o (a + b) (fun r => Planned r.2.1) (Wire.answer C h hash pad i y (z, s)) := by
  unfold Wire.answer
  split
  · refine (Spend.free (hc.one ..)).bind (fun _ _ => Spend.last (.free ?_) fun _ _ => .pure hz) le_rfl
    exact (hh _).bind_le (fun _ => (hh _).bind fun _ => (hp ..).bind (b := 0) fun _ => trivial) (by omega)
  · exact .pure hz
theorem host (x) (s : σ) (f : Prop) : Spend o ((67 * a + 2 * b) * (Wire.back FAsk.isRead x).toNat) (fun r => Planned r.2.1.1)
    (Wire.host C h hash pad A c piece x ((z, s), f)) := by
  have le (t : Bool) : 65 * a * t.toNat ≤ (67 * a + 2 * b) * t.toNat := Nat.mul_le_mul_right _ (by omega)
  rcases x with y | y | ⟨y, hy⟩ | ⟨i, x, mac⟩ | ⟨i, x⟩
  · exact .map ((hc.step A c piece hz (.inl y) s).mono (le _))
  · refine .first (hh y) fun _ => .pure ?_
    cases y
    exacts [hz, Planned.slip (by exact hz) _ _]
  · exact .map ((hc.step A c piece hz (.inr y) s).mono (le _))
  · exact (hc.step A c piece hz (.inr (.part i x mac)) s).bind (fun r hr => .map (hc.answer hr C hh hp i r.1 r.2.2))
      (show 65 * a * 1 + (a + b) ≤ (67 * a + 2 * b) * 1 by omega)
  rw [show Wire.back (W := W) FAsk.isRead (.inr (.bytes (F := F) (M := M) i x)) = true by simp [Wire.back, FAsk.isRead]]
  simp only [Wire.host]
  split
  swap
  · exact .pure hz
  rename_i r v e _
  refine .ite (fun _ => (Spend.free (hc.one ..)).bind (b := b + (65 * a + (a + b))) (fun _ _ => (Spend.free (n := b) ?_).bind
    (fun u _ => ?_) le_rfl) (show _ ≤ (67 * a + 2 * b) * 1 by omega)) (.pure hz)
  · exact .ite ((hh _).bind_le (fun _ => (hp ..).bind fun _ => (hh _).bind (b := 0) fun _ => trivial) (by omega)) trivial
  · rcases u with _ | u
    · exact .pure (hz.fail i (hz.get e))
    · exact (hc.takeBody A c piece hz i (hz.get e) u _).bind (fun r hr => .map (hc.answer hr C hh hp i r.1 r.2.2)) le_rfl
end Counted

/-! ## The batches and one run -/
section Batches
variable [EarlyRule] (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out)
  (expandA : Rho → Mat) (C : Wire.Code F M L) {O : Type} {RO : O → Type}
/-- In a class of reads in which a seed counts `a` at most and a pad `b`, an ask that reads seeds counts `67 a + 2 b` at most. -/
theorem batches_reads {r : Read → Bool} {a b : ℕ} (ha : ∀ x, (r (.inl x)).toNat ≤ a) (hb : ∀ x, (r (.inr x)).toNat ≤ b)
    (k s piece keys) {p : Prog (O ⊕ BatchCall F M (.plain H expandA)) (Two RO (BatchReply F M _)) α} {N : ℕ}
    (h : p.Calls (Sum.elim (fun _ => false) (Wire.back FAsk.isRead)) N) :
    (batches c Fw H expandA C k s piece keys p).Calls (Sum.elim (fun _ => false) r) ((67 * a + 2 * b) * N) := by
  rw [batches_eq]
  refine aside_calls _ (aside_calls _ (Prog.Calls.map (Spend.serve (Inv := fun u => Planned u.1.1) ?_ h nofun)))
  rintro (y | y) ⟨⟨z, st⟩, f⟩ hz
  · exact .map ⟨.call_zero rfl _, leaves_all (fun _ => hz) _⟩
  have lift (y) : (liftOn (RO := RO) (F := F) (M := M) (L := L) H expandA y).Calls
      (Sum.elim (Sum.elim (Sum.elim (fun _ => false) r) fun _ => false) fun _ => false) 0 := by
    rcases y with y | y
    exacts [Empty.elim y, .call_zero rfl _]
  have read (x : Read) {m : ℕ} (l : (r x).toNat ≤ m) : (Whole.readAt (RO := RO) (F := F) (M := M) (L := L) x).Calls
      (Sum.elim (Sum.elim (Sum.elim (fun _ => false) r) fun _ => false) fun _ => false) m := ⟨l, fun _ => trivial⟩
  simp only [bothOn, hostOn]
  refine Counted.host (c₀ := c) ⟨fun y _ => ?_, fun p rq sd st => ?_, fun x st => ?_, fun _ _ _ _ _ => ?_⟩ _ _ _ hz C
    (fun _ => ?_) (fun p x i j => ?_) y st f
  · exact (lift y).map
  · simp only [Wire.hook]
    split
    · rename_i g
      rw [if_pos (show p = c from g rfl)]
      exact (read (.inl sd) (ha sd)).map
    · trivial
  · exact (Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun y => lift (.inl y)) (.none _ 0)).map
  · trivial
  · exact .call_zero rfl _
  · exact .ite (read (.inr (x, i, j)) (hb _)) trivial
variable {X : Runs L} {o : X.O → Bool}
/-- The class of calls on runs holds the reads of bytes alone, and the forger's guarded calls make none of them. -/
structure Bytewise (X : Runs L) (o : X.O → Bool) : Prop where
  (guard : ∀ shut x, (X.guard shut x).Calls o 0) (share : ∀ k i, (X.share k i).Calls o 0)
  (bytes : ∀ k i p s, (X.bytes k i p s).Calls o 1) (link : ∀ k i, (X.link k i).Calls o 0)
theorem handed_reads (bytes : ∀ k i p s, (X.bytes k i p s).Calls o 1) (link : ∀ k i, (X.link k i).Calls o 0) (k u v)
    {p : BothProg X F M (.plain H expandA) α} {N : ℕ} (off : p.Calls (Sum.elim o fun _ => false) 0)
    (h : p.Calls (Sum.elim (fun _ => false) (Wire.back FAsk.isRead)) N) :
    (handed c e e' Fw H expandA C k u v p).Calls o (138 * N + 2) := by
  have first : (pairKeys (X := X) c k).Calls o 0 := bind0 (link ..) fun _ => bind0 (link ..) fun _ => trivial
  refine first.bind_le (b := 138 * N + 2) (fun keys =>
    (bytes ..).bind_le (b := 1 + 138 * N) (fun _ => (bytes ..).bind fun _ => ?_) (by omega)) (by omega)
  have a := batches_calls c Fw H expandA C u.key.1 (keyOf (piecesOf c u v)) (piecesOf c u v) keys off
  have b := batches_reads c Fw H expandA C (r := fun _ => true) (a := 1) (b := 1) (fun _ => le_rfl) (fun _ => le_rfl) u.key.1
    (keyOf (piecesOf c u v)) (piecesOf c u v) keys h
  refine (Prog.Calls.serve_sum (Finset.univ : Finset Bool)
    (fun t => if t then Sum.elim o fun _ => false else Sum.elim (fun _ => false) fun _ => true) (fun t => if t then 1 else 2)
    (fun y f => ?_) (m := fun t => if t then 0 else (67 * 1 + 2 * 1) * N) (fun t _ => by cases t; exacts [b, a]) _).mono
    (by simp; omega)
  rcases y with y | y | ⟨y, i, j⟩
  · exact ((Prog.Calls.call (o := o) y).mono (by simp)).map
  all_goals exact (bytes ..).bind_le (fun _ => (bytes ..).bind (b := 0) fun _ => trivial) (by simp)
theorem outer_reads (ho : Bytewise X o) (strong J) (B : Forger X F M (.plain H expandA)) {N : ℕ}
    (h : B.BatchCalls (Wire.back FAsk.isRead) N) : (outer c e e' Fw H expandA C strong J B).Calls o (138 * N + 2) := by
  have z : ∀ {α β : Type} {p : Prog X.O X.RO α} {f : α → Prog X.O X.RO β} {m}, p.Calls o 0 → (∀ a, (f a).Calls o m) →
      (p >>= f).Calls o m := fun hp hf => hp.bind_le hf (by omega)
  refine z (Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun x _ => (ho.guard ..).map) (.none _ _) _)
    fun ⟨⟨k, x⟩, _⟩ => .ite ?_ trivial
  have off (pk b) : (B.two k x pk b).Calls (Sum.elim o fun _ => false) 0 :=
    two_calls B k x pk b (o := fun _ => false) (ho.guard _) ((Prog.Calls.none _ 0).of_le (by rintro (_ | _) g <;> exact g))
  rw [after_eq]
  refine z (ho.share ..) fun u => z (ho.share ..) fun v => ?_
  rcases u with _ | u <;> rcases v with _ | v
  · trivial
  · exact ((alone_calls H expandA (off ..)).mono (Nat.zero_le _)).map
  · exact ((alone_calls H expandA (off ..)).mono (Nat.zero_le _)).map
  exact .ite (Prog.Calls.map (handed_reads c e e' Fw H expandA C ho.bytes ho.link k u v (off u.key true)
    (two_calls B k x u.key true (o₁ := fun _ => false) (fun _ => .none _ _) (h ..)))) trivial
theorem oneRun_reads {G : Keygen.FieldQ} {κ : Keygen.Kem} (prf : PairKey → Keygen.Name → Raw L × Keygen.KRec G) (strong j)
    (B : Forger (linked G κ L) F M (.plain H expandA)) {N : ℕ} (h : B.BatchCalls (Wire.back FAsk.isRead) N) :
    (oneRun c e e' Fw prf expandA H C strong j B).Calls (fun x => x matches .inr (.batch ..)) (138 * N + 2) := by
  have := outer_reads c e e' Fw H expandA C (X := linked G κ L) (o := (· matches .inl (.inr (.batch ..))))
    ⟨fun shut x => ?_, fun _ _ => .call_zero rfl _, fun _ _ _ _ => .call_one _, fun _ _ => Prog.Calls.map (.call_zero rfl _)⟩
    strong {j} B h
  · rw [← one_mul (138 * N + 2)]
    refine (this.serve (fun x s => others_calls c expandA prf j x s (own_zero (fun _ => rfl) _) ?_ ?_ ?_ ?_ ?_) _).map
    all_goals intros; subst_vars; first | exact Nat.zero_le _ | exact le_rfl
  · rcases x with (x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
    case inr => exact .ite trivial (.call_zero rfl _)
    all_goals first | trivial | exact .call_zero rfl _
end Batches
end Nunatak.Whole.Kmac
