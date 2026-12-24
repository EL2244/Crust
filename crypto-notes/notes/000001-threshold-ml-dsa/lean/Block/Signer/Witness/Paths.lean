import Block.Signer.Witness.Tools
/-! # Runs that a caller can reach, and runs that it cannot -/
noncomputable section
namespace BlockSigner.Witness
open Common Moulin Classical Function
open Moulin.Witness (key challenge)
open IdealSigner (Oracle Attempt Output Fresh ValidKey wide okAt muAt fixed_ok fixed_mu fixed_verify fixed_digest lazy_mul ok_iff)
open IdealSigner.Witness (lazy_mem key_mem)
open Common.Hop (chance_on play fixed_bind fixed_map fixed_pure)
open Shared.Gauss.Four (Ends ends_bind ends_then ends_pure)
open scoped ENNReal
attribute [local irreducible] ranked moved
variable (D : KeySet) (R : Rule) (C : Caps) {β γ : Type}

abbrev Whole := Pair × State × Book
def early (x : Call) (σ : Pair × State) : Prog Oracle Oracle.Answer (x.Reply × Pair × State) :=
  (fun y => (y.1, σ.1, y.2)) <$> answer D R C σ.1 x σ.2
def late (x : Call) (σ : Whole) : Prog Oracle Oracle.Answer (x.Reply × Whole) :=
  (fun y => (y.1, σ.1, y.2, σ.2.2.note y.2.log.head? x y.1)) <$> answer D R C σ.1 x σ.2.1
theorem proj (p : Prog Call Call.Reply β) (u : Whole) :
    p.serve (early D R C) (u.1, u.2.1) = (fun r => (r.1, r.2.1, r.2.2.1)) <$> p.serve (late D R C) u := by
  induction p generalizing u with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b u)
  | ask x k ih =>
    change early D R C x _ >>= (fun r => (k r.1).serve _ r.2) = _ <$> (late D R C x u >>= fun r => (k r.1).serve _ r.2)
    rw [early, late, bind_map_left, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun y => ih y.1 (u.1, y.2, _))
def closing : Form → Whole → State | .signing, u => u.2.1 | .late, u => { u.2.1 with log := u.2.2.released }
def run (F : Form) (new : Fresh) (A : Adversary) : Prog Oracle Oracle.Answer Bool := sample Stock.key >>= fun s =>
  (A ()).serve (late D R C) (s, .empty, .empty) >>= fun r => wins (call <| Oracle.hash ·) new r.1 (closing F r.2)
theorem chance_eq (F : Form) (new A) :
    (F.game D R C new).chance A = (lazy Oracle.law (run D R C F new A) (fun _ => none) true).toReal := by
  cases F <;> simp only [Form.game, game, lateGame, chance_on, play, bind_map_left, run]
  · refine congrArg (fun p => (lazy Oracle.law (sample Stock.key >>= p) (fun _ => none) true).toReal) (funext fun s => ?_)
    exact (congrArg (· >>= _) (proj D R C (A ()) (s, .empty, .empty))).trans (bind_map_left ..)
  · rfl
def WinsAt (H : Bytes → Out) (new : Fresh) (o : Output) (σ : State) : Prop := ∃ k ∈ σ.key,
  (∃ f ∈ o.forgery, (okAt H k.1 f.1 f.2 ∧ weight f.2.h ≤ 55) ∧ new.Holds σ.log f.1 (muAt H k.1 f.1)) ∨
    ∃ x ∈ o.guesses, ValidKey k.1.A k.2 x
theorem fixed_wins (g : (z : Oracle) → z.Answer) (new o) (σ : State) :
    fixed g (wins (call <| Oracle.hash ·) new o σ) = .pure (decide (WinsAt (fun x => g (.hash x)) new o σ)) := by
  have e (x) : fixed g (call (Oracle.hash x) : Prog Oracle Oracle.Answer Out) = .pure (g (.hash x)) := rfl
  unfold wins WinsAt
  rcases σ.key with _ | ⟨pk, t⟩
  · simp [fixed_pure]; rfl
  · rcases o.forgery with _ | ⟨m, s⟩ <;>
      simp [accepts, fixed_bind, fixed_pure, fixed_map, fixed_verify e, fixed_digest e, fixed_ok, fixed_mu, PMF.pure_map] <;> rfl
instance (z : Oracle) : Countable z.Answer := by cases z <;> infer_instance
theorem never (F : Form) (new A) (h : ∀ g s, Ends g ((A ()).serve (late D R C) (s, .empty, .empty)) fun r =>
    ¬ WinsAt (fun x => g (.hash x)) new r.1 (closing F r.2)) : (F.game D R C new).chance A = 0 := by
  rw [chance_eq, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_mul Oracle.law (p' := pure false) 0 fun g => ?_).trans (by simp)) zero_le)
  rw [zero_mul, nonpos_iff_eq_zero, PMF.apply_eq_zero_iff]
  refine fun c => Bool.noConfusion (ends_then (g := g) (P' := (· = false)) (fun s => ends_bind (h g s) fun r hr b hb => ?_) true c)
  rw [fixed_wins, decide_eq_false hr] at hb
  exact (PMF.mem_support_pure_iff ..).1 hb

/-! ## Paths on the fixed table -/
def Reach (p : Prog Call Call.Reply β) (u : Whole) (b : β) (u' : Whole) : Prop :=
  (b, u') ∈ (fixed table (p.serve (late D R C) u)).support
variable {D R C}
theorem here (a : β) : a ∈ (fixed table (pure a : Prog Oracle Oracle.Answer β)).support := (PMF.mem_support_pure_iff ..).2 rfl
theorem mem_bind {p : Prog Oracle Oracle.Answer β} {f : β → Prog Oracle Oracle.Answer γ} (a : β) {b}
    (h : a ∈ (fixed table p).support) (h' : b ∈ (fixed table (f a)).support) : b ∈ (fixed table (p >>= f)).support := by
  rw [fixed_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨a, h, h'⟩
theorem mem_draw {q : PMF β} {f : β → Prog Oracle Oracle.Answer γ} (a : β) {b}
    (h : a ∈ q.support) (h' : b ∈ (fixed table (f a)).support) : b ∈ (fixed table (sample q >>= f)).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨a, h, h'⟩
theorem Reach.bind {p : Prog Call Call.Reply β} {f : β → Prog Call Call.Reply γ} {u a u₁ b u₂} (h : Reach D R C p u a u₁)
    (h' : Reach D R C (f a) u₁ b u₂) : Reach D R C (p >>= f) u b u₂ := by
  rw [Reach, serve_seq]; exact mem_bind (a, u₁) h h'
theorem Reach.pure (a : β) (u) : Reach D R C (pure a) u a u := here _
theorem Reach.call (x : Call) {s σ B} (r : x.Reply) (σ' : State) (B' : Book) (e : B.note σ'.log.head? x r = B')
    (h : (r, σ') ∈ (fixed table (answer D R C s x σ)).support) : Reach D R C (call x) (s, σ, B) r (s, σ', B') := by
  rw [Reach, serve_call, late, fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨_, h, e ▸ rfl⟩
theorem asking_serve (p : Prog Oracle Oracle.Answer β) (u) : (asking p).serve (late D R C) u = (·, u) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem Reach.asking {p : Prog Oracle Oracle.Answer β} {b} (h : b ∈ (fixed table p).support) (u) : Reach D R C (asking p) u b u := by
  rw [Reach, asking_serve, fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨b, h, rfl⟩
abbrev image₀ : Vec 6 Fq := reduceQ (maskedImage mat key half)
abbrev pub : PK × Vec 6 Fq := (.of (LateSeed.rho 0, mat) image₀, image₀)
abbrev made : State := ⟨[(0, ⟨0, some 0, false⟩)], true, some pub, [], [], [], fun _ => []⟩
attribute [local irreducible] mat maskedImage testBits reduceQ in
theorem reaches (F : Form) (new) {k : Rho → Vec 6 Fq → Prog Call Call.Reply Output} {o u}
    (h : Reach D R C (k (LateSeed.rho 0) image₀) (key, made, .empty) o u) (w : WinsAt (fun _ => Moulin.Witness.answer) new o (closing F u)) :
    0 < (F.game D R C new).chance (keyed k) := by
  rw [chance_eq]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (lazy_mem _ table
    (fun z => by cases z <;> exact PMF.mem_support_uniformOfFintype _) _ _ (fun _ _ h => by cases h) ?_)) (PMF.apply_ne_top _ _)
  obtain ⟨m, hm⟩ := (wide (5 * 256)).support_nonempty
  refine mem_draw key key_mem (mem_bind (o, u) ?_ (by rw [fixed_wins]; exact (PMF.mem_support_pure_iff ..).2 (decide_eq_true w).symm))
  refine Reach.bind (.call (.mask 0 0) (some (key.1 - m)) ⟨[(0, ⟨0, none, false⟩)], false, none, [], [], [], fun _ => []⟩ .empty rfl
    (by rw [answer, if_pos ⟨rfl, Nat.zero_le _, .inl rfl⟩]; exact mem_draw m hm (here _))) ?_
  refine Reach.bind (.call (.seed 0) (some 0) ⟨[(0, ⟨0, some 0, false⟩)], false, none, [], [], [], fun _ => []⟩ .empty rfl
    (mem_draw 0 (PMF.mem_support_uniformOfFintype _) (here _))) ?_
  refine Reach.bind (.call .publish (some (testBits key, maskedImage mat key half)) made .empty rfl
    (mem_bind mat (here _) (mem_draw half (PMF.mem_support_uniformOfFintype _) ?_))) h
  dsimp only; rw [if_pos (kept mat)]; exact here _
theorem hands {new msg} {yes : Prop} (y : yes) {σ : State} (k : σ.key = some pub) (h : new.Holds σ.log msg (take 64 Moulin.Witness.answer)) :
    WinsAt (fun _ => Moulin.Witness.answer) new (hand msg yes) σ :=
  ⟨pub, k, .inl ⟨_, if_pos y, ⟨(ok_iff ..).2 ⟨by simp [size, centred], rfl⟩, by simp [weight]⟩, h⟩⟩

theorem lookup_none {α : Type} {l : List (Name × α)} {no : Name} : l.lookup no = none ↔ no ∉ l.map Prod.fst := by
  simp only [List.lookup_eq_none_iff, List.mem_map, not_exists, not_and, bne_iff_ne]
  exact forall₂_congr fun _ _ => ne_comm
theorem get_set {σ : State} {no j τ} (h : σ.attempt no j = some τ) (τ') : (σ.setAttempt no j τ').attempt no j = some τ' := by
  obtain ⟨r, p, k, l, g, d, f⟩ := σ
  simp only [State.attempt, State.setAttempt] at h ⊢
  induction l with
  | nil => cases h
  | cons b l ih =>
    by_cases e : b.1 = no
    · simp [List.lookup, e]
    · have : (no == b.1) = false := by simpa using Ne.symm e
      simp only [List.map_cons, if_neg e, List.lookup, this] at h ⊢; exact ih h
theorem names_set (σ : State) (no j τ) : (σ.setAttempt no j τ).blocks.map Prod.fst = σ.blocks.map Prod.fst := by
  simp only [State.setAttempt, List.map_map]
  exact List.map_congr_left fun b _ => by simp only [comp]; split_ifs with e; exacts [e.symm, rfl]
variable (D C) in
/-- The state allows a coin, a block and an opening at the set k. -/
def Ready (σ : State) (k : Params) : Prop := σ.key = some pub ∧ k ∈ D.sets ∧ (σ.coins.map Prod.fst).countP (·.2 = k) < C.coins k ∧ (0, k) ∉ σ.coins.map Prod.fst ∧
  (0, k) ∉ σ.blocks.map Prod.fst ∧ σ.blocks.length < C.blocks D ∧ σ.log.length < C.attempts
/-- One more coin, block and opening at the set k. -/
def After (σ σ' : State) (k : Params) : Prop := σ'.key = σ.key ∧ σ'.coins.map Prod.fst = σ.coins.map Prod.fst ++ [(0, k)] ∧
  σ'.blocks.map Prod.fst = σ.blocks.map Prod.fst ++ [(0, k)] ∧ σ'.log = ([], take 64 Moulin.Witness.answer) :: σ.log
attribute [local irreducible] pick challenge in
theorem opening_path {σ k} (h : Ready D C σ k) (B : Book) (file j) (b : Bool) : ∃ (τ : Attempt) (w : _) (p : _) (σ' : State),
    Reach D R C (opening k file j) (key, σ, B) (some w)
      (key, σ', { B with opened := update B.opened ((0, k), j) (some ([], take 64 Moulin.Witness.answer)) }) ∧
    p ∈ (fixed table (picking D R file (LateSeed.rho 0) image₀ w)).support ∧ σ'.attempt (0, k) j = some { τ with stage := .opened p } ∧
    (Accepts k.row ((linearForm challenge.1 (cross k.row τ.x key) (gram k.row key) : ℤ) + τ.E + τ.r) τ.r ↔ b) ∧ After σ σ' k := by
  obtain ⟨hk, mem, cap, c0, b0, room, room'⟩ := h
  obtain ⟨d, hd⟩ := (each 238 fun _ => dither k.row.d₁ k.row.d₂).support_nonempty
  obtain ⟨a, ha⟩ := (unif Signs).support_nonempty
  obtain ⟨⟨β, -⟩, -⟩ := (unif (MoulinTracked.Lines.p18.Secret × (Slot → Coin × Fp))).support_nonempty
  obtain ⟨u, hu⟩ := verdict k b (linearForm challenge.1 (cross k.row (MoulinTracked.Rejection.source18.nonce a β j) key) (gram k.row key) : ℤ)
  let τ (i : Slot) := k.attempt (MoulinTracked.Rejection.source18.nonce a β i) (noise u) 0 0 (d i)
  let σ₀ : State := { σ with coins := σ.coins ++ [((0, k), a)] }
  let σ₁ : State := σ₀.addBlock (0, k) file τ
  have l0 : σ₀.coins.lookup (0, k) = some a := by simp only [σ₀, List.lookup_append, lookup_none.2 c0]; simp
  have g0 : σ₁.attempt (0, k) j = some (τ j) := by
    simp only [σ₁, σ₀, State.attempt, State.addBlock, List.lookup_append, lookup_none.2 b0]; simp
  have f0 : σ₁.files (0, k) = file := update_self ..
  let w := mat.app (τ j).y.1 + (τ j).y.2
  obtain ⟨p, hp⟩ := (fixed table (pick D (moved D R file mat (rounded w 0 0)) (call <| Oracle.hash ·)
    (take 64 Moulin.Witness.answer))).support_nonempty
  refine ⟨τ j, w, p, { σ₁.setAttempt (0, k) j { τ j with stage := .opened p } with log := ([], take 64 Moulin.Witness.answer) :: σ.log },
    ?_, mem_bind mat (here _) (mem_bind (take 64 Moulin.Witness.answer) (here _) hp), get_set g0 _, ?_, rfl, List.map_append .., ?_, rfl⟩
  · refine Reach.bind (.call (.coin (0, k)) (some a) σ₀ B rfl (by
      rw [answer, if_pos ⟨by rw [hk]; rfl, lookup_none.2 c0, mem, (List.countP_map ..).symm.trans_lt cap⟩]; exact mem_draw a ha (here _))) ?_
    refine Reach.bind (.call (.block (0, k) file 0) (some fun i => (τ i).e) σ₁ B rfl (by
      rw [answer, l0]; dsimp only
      rw [if_pos ⟨by rw [show σ₀.key = _ from hk]; rfl, lookup_none.2 b0, room⟩]
      exact mem_draw (β, fun _ => (u, 0)) (PMF.mem_support_uniformOfFintype _) (mem_draw d hd (here _)))) ?_
    refine Reach.call (.commit (0, k) j [] 0 0) (some w) _ _ rfl ?_
    rw [answer, g0, show σ₁.key = _ from hk]
    simp only [τ, Params.attempt, if_pos (show σ₁.log.length < _ from room'), f0]
    exact mem_bind (take 64 Moulin.Witness.answer) (here _) (mem_bind p hp (here _))
  · show Accepts _ (_ + _ + 0) 0 ↔ _
    rw [add_zero]; exact hu
  · exact (names_set ..).trans (List.map_append ..)
attribute [local irreducible] pick mat in
theorem picking_eq (file rho t w) : fixed table (picking D R file rho t w) = fixed table
    (pick D (moved D R file mat (rounded w 0 0)) (call <| Oracle.hash ·) (take 64 Moulin.Witness.answer)) := rfl
attribute [local irreducible] opening asking challenge picking pick linearForm cross gram scale Accepts mat key take in
theorem attempt_path (spread : Spread D R) {σ k} (h : Ready D C σ k) (B : Book) (file j) (b : Bool) : ∃ σ' B',
    Reach D R C (attempt D R k file j (LateSeed.rho 0) image₀) (key, σ, B) (some b) (key, σ', B') ∧ After σ σ' k ∧
    (b = false → B'.released = B.released) := by
  obtain ⟨τ, w, p, σ₁, path, hp, g1, acc, after⟩ := opening_path (R := R) h B file j b
  have hp' := hp
  rw [picking_eq, pick_full (no_repeat spread file (rounded w 0 0)), PMF.mem_support_pure_iff] at hp'
  obtain ⟨x, rfl, hx⟩ : ∃ x : Pick, p = some x ∧ x.c = challenge.1 := ⟨_, hp', rfl⟩
  rw [← hx] at acc
  generalize hv : ((linearForm x.c (cross k.row τ.x key) (gram k.row key) : ℤ) : Fp) + τ.E + τ.r = v at acc
  have g2 := get_set g1 { τ with stage := .tested (some x) x.c v }
  generalize hB : ({ B with opened := update B.opened ((0, k), j) (some ([], take 64 Moulin.Witness.answer)) } : Book) = B₁ at path
  have rel : B₁.released = B.released := hB ▸ rfl
  have t1 : Reach D R C (call (Call.test (0, k) j x.c)) (key, σ₁, B₁) (some v)
      (key, σ₁.setAttempt (0, k) j { τ with stage := .tested (some x) x.c v }, B₁) :=
    .call (.test (0, k) j x.c) _ _ _ rfl (by rw [answer, g1]; exact hv ▸ here _)
  have names := (names_set σ₁ (0, k) j { τ with stage := .tested (some x) x.c v }).trans after.2.2.1
  have after' : After σ (σ₁.setAttempt (0, k) j { τ with stage := .tested (some x) x.c v }) k := ⟨after.1, after.2.1, names, after.2.2.2⟩
  generalize σ₁.setAttempt (0, k) j { τ with stage := .tested (some x) x.c v } = σ₂ at g2 t1 after'
  obtain ⟨z, hz, t2⟩ : ∃ z : Option (Vec 5 Fq), z.isSome = b ∧ (some z, σ₂.setAttempt (0, k) j { τ with stage := .spent }) ∈
      (fixed table (answer D R C key (.release (0, k) j) σ₂)).support := by
    rw [answer, g2]; dsimp only; rw [if_pos rfl]
    cases b
    · exact ⟨none, rfl, by rw [if_neg fun c => Bool.noConfusion (acc.1 c)]; exact here _⟩
    · exact ⟨some _, rfl, by rw [if_pos (acc.2 rfl)]; exact here _⟩
  subst hz
  refine ⟨σ₂.setAttempt (0, k) j { τ with stage := .spent }, B₁.note none (.release (0, k) j) (some z), path.bind (Reach.bind (.asking hp _) (t1.bind
    (Reach.bind (.call (.release (0, k) j) (some z) _ _ (by cases z <;> rfl) t2) (.pure (some z.isSome) _)))),
    ⟨after'.1, after'.2.1, (names_set ..).trans after'.2.2.1, after'.2.2.2⟩, ?_⟩
  cases z
  exacts [fun _ => rel, nofun]
end BlockSigner.Witness
