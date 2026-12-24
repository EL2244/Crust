import Block.Lists.Witness.Statement
import Block.Lists.Proof.Facts
import Block.Signer.Witness.Paths
/-! # Proofs of the witnesses and of the controls -/
noncomputable section
namespace BlockLists.Witness
open Common Moulin Classical Function BlockSigner
open BlockSigner.Witness (Spread hand asking picking table mat half kept image₀ pub made late verdict get_set pick_full no_repeat hands WinsAt here mem_bind mem_draw)
open Moulin.Witness (key challenge)
open IdealSigner (Oracle Attempt Output Fresh wide)
open IdealSigner.Witness (lazy_mem key_mem)
open Common.Hop (calls_add calls_via calls_call calls_each calls_one fixed_map fixed_bind chance_on)
open scoped ENNReal
attribute [local irreducible] BlockSigner.ranked BlockSigner.moved

theorem probes : Probes :=
  ⟨⟨by simp [Quantum.mass, probing, Pi.single_apply, apply_ite]; exact Finset.mem_univ _, fun _ =>
    ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem tied : Tied := fun _ _ _ _ _ _ _ _ _ => rfl
theorem shared : Shared := fun τ _ _ _ => update_self _ _ τ.count
theorem foreseen : Foreseen := fun τ sid L h =>
  ⟨⟨_, fun j x => (Toss.total_off (fun _ => h j) x).trans (if_pos fun i r => (h i r).elim)⟩, fun D C j => if_neg fun c => h j c.2.1⟩
theorem refused : Refused := fun D C τ sid j => by
  refine ⟨fun L h => if_neg fun c => h.elim (fun h => c.2.2.elim h.1 h.2.not_gt) fun h => h c.1.2, fun h file a => ?_⟩
  have : τ.ready sid j = none := by
    unfold Toss.ready; split_ifs with c
    · rfl
    · exact Option.bind_eq_none_iff.2 (h.resolve_right c)
  rw [toss, this]; rfl

/-! ## Counts -/
theorem calls_player (c : Call → Bool) (n m : ℕ) (h : ∀ z, (c (.sign (.oracle z))).toNat ≤ n) (h' : ∀ x : Call, ¬ x.isOracle → (c x).toNat ≤ m)
    (D R k fall file j i) : Law.Calls c (player D R k fall file j i) (n * 35 + 12 * m) := by
  have one (y) : Law.Calls (fun _ => true) (call (Oracle.hash y) : Prog Oracle Oracle.Answer Out) 1 := calls_one _
  have ask (x : Call) (hx : ¬ x.isOracle) : Law.Calls c (call x : Prog Call Call.Reply _) m := calls_call x (h' x hx)
  have ask' (x : BlockSigner.Call) (hx : ¬ x.isOracle) : Law.Calls (fun y => c (.sign y)) (call x : Prog _ BlockSigner.Call.Reply _) m :=
    calls_call x (h' (.sign x) hx)
  have p (rho t w) : Law.Calls (fun y => c (.sign y)) (asking (picking D R file rho t w)) (n * 35) := by
    refine calls_via (c := fun _ => true) (calls_add (n := 1) (m := 34) (calls_one _) fun _ => calls_add (n := 2) (m := 32)
      (Moulin.Proof.Chain.calls_digest one ..) fun _ => ?_) fun z => ⟨(h z).trans (by simp), fun _ => trivial⟩
    unfold BlockSigner.pick; split_ifs
    · trivial
    · exact calls_add (n := 16 * 1) (m := 16 * 1) (calls_each fun _ => Shared.Gauss.Core.calls_map _ (one _)) fun _ =>
        calls_add (m := 0) (calls_each fun _ => Shared.Gauss.Core.calls_map _ (one _)) fun _ => trivial
  have t : Law.Calls c (tossing k file fall) (m + (m + (m + (m + m)))) := by
    cases fall
    · exact Law.calls_map.2 (calls_add (ask _ nofun) fun _ => calls_add (ask _ nofun) fun _ => calls_add (ask _ nofun) fun _ =>
        calls_add (ask _ nofun) fun _ => trivial)
    · exact calls_add (ask _ nofun) fun _ => calls_add (ask _ nofun) fun _ => calls_add (ask _ nofun) fun _ => calls_add (ask _ nofun) fun _ =>
        calls_add (m := 0) (ask _ nofun) fun _ => trivial
  refine Law.calls_mono (calls_add (ask _ nofun) fun _ => calls_add (ask _ nofun) fun _ => calls_add (ask _ nofun) fun _ => calls_add t fun _ =>
    calls_add (ask _ nofun) fun _ => calls_via (k := 1) (c := fun y => c (.sign y)) (calls_add (ask' _ nofun) fun _ => calls_add (p ..) fun _ =>
      calls_add (ask' _ nofun) fun _ => calls_add (m := 0) (ask' _ nofun) fun _ => trivial) fun x => ⟨(one_mul _).ge, fun _ => trivial⟩) (by omega)

/-! ## A path on a fixed table -/
variable {D : KeySet} {R : Rule} {k : Params} {β γ : Type}
def whole : (z : Oracle ⊕ Cell) → Two Oracle.Answer (fun _ => Signs) z | .inl z => table z | .inr _ => fun _ _ => true
variable (D R) in
def Goes (p : Prog Call Call.Reply β) (z : Toss × Whole) (b : β) (z' : Toss × Whole) : Prop :=
  (b, z') ∈ (fixed whole (p.serve (stacked D caps (real D R caps)) z)).support
theorem Goes.bind {p : Prog Call Call.Reply β} {f : β → Prog Call Call.Reply γ} {u a u₁ b u₂} (h : Goes D R p u a u₁) (h' : Goes D R (f a) u₁ b u₂) :
    Goes D R (p >>= f) u b u₂ := by
  rw [Goes, serve_seq, fixed_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨_, h, h'⟩
theorem Goes.pure (a : β) (u) : Goes D R (pure a) u a u := (PMF.mem_support_pure_iff ..).2 rfl
theorem Goes.top {x : Call} {τ u r τ' u'} {m : Prop} (h : 0 < mean (top D caps (fun y s => fixed whole (real D R caps y s)) x ((τ, u), m))
    fun y => ind (y.1 = r ∧ y.2.1 = (τ', u'))) : Goes D R (call x) (τ, u) r (τ', u') := by
  by_contra c
  refine h.ne' ((mean_ind_eq_zero ..).2 fun y hy e => c ?_)
  rw [← fixed_marked, marked, fixed_map] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  rw [Goes, serve_call, ← e.1, ← e.2]; exact hz
theorem mean_pos {p : PMF β} {f : β → ℝ≥0∞} (a : β) (h : a ∈ p.support) (e : 0 < f a) : 0 < mean p f :=
  lt_of_lt_of_le (by exact ENNReal.mul_pos h e.ne') (ENNReal.le_tsum a)
theorem Goes.sign {x} (hx : Passed x) {τ s σ B} (r : x.Reply) (σ' : State) (h : (r, σ') ∈ (fixed table (answer D R caps s x σ)).support) :
    Goes D R (call (Call.sign x)) (τ, s, σ, B) r (noted τ x r, s, σ', B.note σ'.log.head? x r) := by
  refine Goes.top (m := False) ?_
  rw [top_sign _ _ _ _ hx, real, fixed_signer, sig, mean_map]
  exact mean_pos _ h (by rw [ind_pos ⟨rfl, rfl⟩]; exact one_pos)
theorem Goes.vow {τ u sid j} (h : τ.Vows sid j D k) (c) : Goes D R (call (Call.vow sid k j)) (τ, u) (some c) (τ.vow sid j k c, u) := by
  refine Goes.top (m := False) ?_
  rw [top_vow, if_pos h]; exact mean_pos c (PMF.mem_support_uniformOfFintype _) (by rw [ind_pos ⟨rfl, rfl⟩]; exact one_pos)
theorem shows_pos {τ : Toss} {u sid j} (x) : 0 < shows (fun y s => fixed whole (real D R caps y s)) u False τ sid j
    fun y => ind (y.1 = some x ∧ y.2.1 = (τ.reveal sid j x, u)) :=
  mean_pos x (PMF.mem_support_uniformOfFintype _) (mean_pos ((), u) ((PMF.mem_support_pure_iff ..).2 rfl) (one_pos.trans_eq (ind_pos ⟨rfl, rfl⟩).symm))
theorem Goes.hold {τ u sid j L} (h : τ.Holds sid j L caps) (x) : Goes D R (call (Call.hold sid j L)) (τ, u) (some x) ((τ.hold sid j L).reveal sid j x, u) :=
  Goes.top (m := False) (by rw [top_hold, if_pos h]; exact shows_pos x)
theorem Goes.fall {τ u sid j} (h : τ.Hides sid j) (x) : Goes D R (call (Call.fall sid j)) (τ, u) (some x) (τ.reveal sid j x, u) :=
  Goes.top (m := False) (by rw [top_fall, if_pos h]; exact shows_pos x)
theorem Goes.asking {p : Prog Oracle Oracle.Answer β} {b} (h : b ∈ (fixed table p).support) (u) : Goes D R (signing (asking p)) u b u := by
  have e : (signing (BlockSigner.Witness.asking p)).serve (stacked D caps (real D R caps)) u = (·, u) <$> lift p := by
    clear h
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z k ih => exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
  rw [Goes, e, fixed_map, fixed_lift]; exact (PMF.mem_support_map_iff ..).2 ⟨b, h, rfl⟩
/-- The toss after both vows, on the string 0. -/
def vowed (k : Params) : Toss := (({ Toss.empty with kept := False ∨ ∃ y ∈ some (testBits key, maskedImage mat key half), Kept y.1 y.2 } : Toss).vow 0 0 k 0).vow 0 1 k 0
theorem reads_both {τ : Toss} (h : τ.vowed = (vowed k).vowed) (i) : τ.Reads 0 i (bothVows (some 0) (some 0)) ↔ i = 0 ∨ i = 1 := by
  simp only [Toss.Reads, h, vowed, Toss.vow, update_self, update_apply, bothVows, only, Toss.empty]
  by_cases a : i = 1
  · simp [a]
  · by_cases b : i = 0 <;> simp [a, b]
theorem total_both {τ : Toss} (h : τ.vowed = (vowed k).vowed) (a : τ.shown 0 0 = some 0) (b : τ.shown 0 1 = some 0) :
    τ.total 0 (bothVows (some 0) (some 0)) = some (0 + 0) := by
  rw [Toss.total, if_pos fun i r => by rcases (reads_both h i).1 r with rfl | rfl <;> simp [a, b], add_zero]
  refine congrArg some (Finset.sum_eq_zero fun i _ => ?_)
  split_ifs with r
  · rcases (reads_both h i).1 r with rfl | rfl <;> simp [a, b]
  · have := not_or.1 (mt (reads_both h i).2 r); simp [bothVows, only, this.1, this.2]
theorem tossed (hk : k ∈ D.sets) (file fall u) : ∃ i τ, ∃ ok : Prop, ok ∧ τ.kind 0 = k ∧ τ.ready 0 i = some (0 + 0) ∧ Goes D R (tossing k file fall)
    ({ Toss.empty with kept := False ∨ ∃ y ∈ some (testBits key, maskedImage mat key half), Kept y.1 y.2 }, u) (i, 0 + 0, ok) (τ, u) := by
  have kp : False ∨ ∃ y ∈ some (testBits key, maskedImage mat key half), Kept y.1 y.2 := .inr ⟨_, rfl, kept mat⟩
  have v₀ := Goes.vow (R := R) (u := u) (τ := { Toss.empty with kept := _ }) (sid := 0) (j := 0) ⟨kp, hk, nofun, rfl⟩ 0
  have v₁ := Goes.vow (R := R) (u := u) (τ := ({ Toss.empty with kept := _ } : Toss).vow 0 0 k 0) (sid := 0) (j := 1)
    ⟨kp, hk, fun _ e => (Option.some.inj e).symm, rfl⟩ 0
  cases fall
  · refine ⟨1, ((((vowed k).hold 0 0 (only 0 (some 0))).reveal 0 0 0).hold 0 1 (bothVows (some 0) (some 0))).reveal 0 1 0, True, trivial, rfl,
      (if_neg id).trans (total_both (k := k) rfl rfl rfl), ?_⟩
    rw [tossing, map_eq_pure_bind]
    refine Goes.bind (v₀.bind (v₁.bind ((Goes.hold ⟨⟨rfl, rfl⟩, ⟨0, rfl, rfl⟩, .inr two_pos⟩ 0).bind
      ((Goes.hold ⟨⟨rfl, rfl⟩, ⟨0, rfl, rfl⟩, .inr ?_⟩ 0).bind (.pure _ _))))) (.pure _ _)
    refine (shared (vowed k) 0 0 (only 0 (some 0))).trans_lt ?_
    split_ifs; exacts [two_pos, one_lt_two]
  · refine ⟨0, (((vowed k).hold 0 0 (bothVows (some 0) (some 0))).reveal 0 0 0).reveal 0 1 0, _, rfl, rfl,
      (if_neg id).trans (total_both (k := k) rfl rfl rfl),
      v₀.bind (v₁.bind ((Goes.hold ⟨⟨rfl, rfl⟩, ⟨0, rfl, rfl⟩, .inr two_pos⟩ 0).bind (Goes.bind (a := none) ?_ ((Goes.fall ⟨rfl, rfl⟩ 0).bind (.pure _ _)))))⟩
    rw [Goes, serve_call, stacked, (refused D caps _ 0 0).2 (.inl fun L e => ?_)]
    · exact (PMF.mem_support_pure_iff ..).2 rfl
    · cases e; exact Toss.total_open (j := 1) ⟨0, rfl, rfl⟩ rfl
def finish (D : KeySet) (R : Rule) (file : Bytes) (j : Slot) (rho : Rho) (t : Vec 6 Fq) (no : Name) (ok : Prop) : Prog Call Call.Reply Output :=
  call (Call.sign (.commit no j [] 0 0)) >>= fun w => signing (asking (picking D R file rho t (w.getD 0))) >>= fun p =>
    call (Call.sign (.test no j (p.elim 0 Pick.c))) >>= fun _ => call (Call.sign (.release no j)) >>= fun z =>
    pure (hand [0] (ok ∧ z.map Option.isSome = some true))
theorem player_eq (fall file j) : player D R k fall file j () = call (Call.sign (.mask 0 0)) >>= fun _ => call (Call.sign (.seed 0)) >>= fun sd =>
    call (Call.sign .publish) >>= fun t => tossing k file fall >>= fun x => call (Call.block 0 x.1 file 0) >>= fun _ =>
    finish D R file j (sd.getD 0).rho (reduceQ (t.elim 0 Prod.snd)) (nameOf k (0, x.2.1)) x.2.2 := by
  simp only [player, finish, signing, Hop.via_bind, via_call]; rfl
theorem digested (pk m) : take 64 Moulin.Witness.answer ∈ (fixed table (digest (call <| Oracle.hash ·) pk m)).support := here _
theorem picked {file rho t w p} (h : p ∈ (fixed table (BlockSigner.pick D (moved D R file mat (rounded w 0 0)) (call <| Oracle.hash ·)
    (take 64 Moulin.Witness.answer))).support) : p ∈ (fixed table (picking D R file rho t w)).support := mem_bind mat (here _) (mem_bind _ (digested _ _) h)
attribute [local irreducible] asking signing picking digest BlockSigner.pick challenge linearForm cross gram scale Accepts mat maskedImage testBits reduceQ key take in
theorem finishes (spread : Spread D R) {τ σ no file j x E r a e y} (ok : Prop) (hk : State.key σ = some pub) (hl : σ.log = []) (hf : σ.files no = file)
    (g0 : σ.attempt no j = some ⟨x, E, r, a, e, y, .made⟩)
    (acc : Accepts no.2.row ((linearForm challenge.1 (cross no.2.row x key) (gram no.2.row key) : ℤ) + E + r) r) : ∃ σ' B,
    Goes D R (finish D R file j (LateSeed.rho 0) image₀ no ok) (τ, key, σ, .empty) (hand [0] (ok ∧ some true = some true)) (τ, key, σ', B) ∧
      σ'.key = some pub ∧ σ'.log = [([], take 64 Moulin.Witness.answer)] ∧ B.released = [([], take 64 Moulin.Witness.answer)] := by
  generalize hw : mat.app y.1 + y.2 = w
  set mu := take 64 Moulin.Witness.answer
  obtain ⟨p, hp⟩ := (fixed table (BlockSigner.pick D (moved D R file mat (rounded w 0 0)) (call <| Oracle.hash ·) mu)).support_nonempty
  have hp' := hp
  rw [pick_full (no_repeat spread file (rounded w 0 0)), PMF.mem_support_pure_iff] at hp'
  obtain ⟨c, rfl, hx⟩ : ∃ x : Pick, p = some x ∧ x.c = challenge.1 := ⟨_, hp', rfl⟩
  rw [← hx] at acc
  generalize hv : ((linearForm c.c (cross no.2.row x key) (gram no.2.row key) : ℤ) : Fp) + E + r = v at acc
  obtain ⟨σ₂, s₂, g1, k₂, l₂⟩ : ∃ σ₂ : State, (some w, σ₂) ∈ (fixed table (answer D R caps key (.commit no j [] 0 0) σ)).support ∧
      σ₂.attempt no j = some ⟨x, E, r, a, e, y, .opened (some c)⟩ ∧ σ₂.key = some pub ∧ σ₂.log = [([], mu)] := by
    refine ⟨{ σ.setAttempt no j ⟨x, E, r, a, e, y, .opened (some c)⟩ with log := ([], mu) :: σ.log }, ?_, get_set g0 _, hk, by rw [hl]⟩
    rw [answer, g0, hk]
    simp only [if_pos (show σ.log.length < caps.attempts by rw [hl]; exact one_pos), hf, show (PK.of (LateSeed.rho 0, mat) image₀).A = mat from rfl, hw]
    exact mem_bind mu (digested _ _) (mem_bind _ hp (here _))
  have g2 := get_set g1 ⟨x, E, r, a, e, y, .tested (some c) c.c v⟩
  have s₃ : (some v, σ₂.setAttempt no j ⟨x, E, r, a, e, y, .tested (some c) c.c v⟩) ∈ (fixed table (answer D R caps key (.test no j c.c) σ₂)).support := by
    rw [answer, g1]; exact hv ▸ here _
  have k₃ : (σ₂.setAttempt no j ⟨x, E, r, a, e, y, .tested (some c) c.c v⟩).key = some pub ∧
    (σ₂.setAttempt no j ⟨x, E, r, a, e, y, .tested (some c) c.c v⟩).log = [([], mu)] := ⟨k₂, l₂⟩
  generalize σ₂.setAttempt no j ⟨x, E, r, a, e, y, .tested (some c) c.c v⟩ = σ₃ at g2 s₃ k₃
  have s₄ : (some (some (y.1 + scale c.c (modq key.1))), σ₃.setAttempt no j ⟨x, E, r, a, e, y, .spent⟩) ∈
      (fixed table (answer D R caps key (.release no j) σ₃)).support := by
    rw [answer, g2]; dsimp only; rw [if_pos rfl, if_pos acc]; exact here _
  refine ⟨_, _, (Goes.sign (x := .commit no j [] 0 0) ⟨nofun, nofun⟩ _ _ s₂).bind ((Goes.asking (picked hp) _).bind
    ((Goes.sign (x := .test no j c.c) ⟨nofun, nofun⟩ _ _ s₃).bind ((Goes.sign (x := .release no j) ⟨nofun, nofun⟩ _ _ s₄).bind (.pure _ _)))), k₃.1, k₃.2, ?_⟩
  simp [Book.note, Book.empty, l₂]
attribute [local irreducible] finish tossing challenge linearForm cross gram Accepts mat maskedImage testBits reduceQ in
theorem plays : Plays := fun D R k fall file j => by
  refine ⟨calls_player _ 1 0 (fun _ => le_rfl) (fun x h => by simp [Bool.eq_false_iff.2 h]) D R k fall file j,
    calls_player _ 0 1 (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) D R k fall file j, fun spread hk F => ?_⟩
  rw [game, chance_on]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (lazy_mem _ whole
    (fun z => by rcases z with (_ | _ | _) | _ <;> exact PMF.mem_support_uniformOfFintype _) _ _ (fun _ _ h => by cases h) ?_)) (PMF.apply_ne_top _ _)
  obtain ⟨m, hm⟩ := (wide (5 * 256)).support_nonempty
  obtain ⟨i, τ, ok, yes, kind, ready, path⟩ := tossed (R := R) hk file fall (key, made, .empty)
  obtain ⟨d, hd⟩ := (each 238 fun _ => dither k.row.d₁ k.row.d₂).support_nonempty
  obtain ⟨⟨β, -⟩, -⟩ := (unif (MoulinTracked.Lines.p18.Secret × (Slot → Coin × Fp))).support_nonempty
  let a : Signs := fun _ _ => true
  obtain ⟨u, hu⟩ := verdict k true (linearForm challenge.1 (cross k.row (MoulinTracked.Rejection.source18.nonce a β j) key) (gram k.row key) : ℤ)
  let no := nameOf k (0, 0 + 0)
  let t (i : Slot) := k.attempt (MoulinTracked.Rejection.source18.nonce a β i) (noise u) 0 0 (d i)
  let σ₁ : State := State.addBlock { made with coins := [(no, a)] } no file t
  have g0 : σ₁.attempt no j = some (t j) := by simp [σ₁, State.attempt, State.addBlock]
  obtain ⟨σ', B, tail, k', l', rel⟩ := finishes (τ := { τ with used := insert 0 τ.used }) (σ := σ₁) spread ok rfl rfl (update_self ..) g0
    (by rw [add_zero]; exact hu.2 rfl)
  have made₁ : Goes D R (call (Call.block 0 i file 0)) (τ, key, made, .empty) (some fun i => (t i).e) ({ τ with used := insert 0 τ.used }, key, σ₁, .empty) := by
    refine Goes.top (m := False) ?_
    rw [top_block, ready, Option.elim, kind]
    refine mean_pos (some fun i => (t i).e, key, σ₁, .empty) ?_ (by rw [ind_pos ⟨rfl, rfl⟩]; exact one_pos)
    refine (congrArg PMF.support (fixed_signer D caps R whole (.block no file 0) (key, { made with coins := [(no, a)] }, .empty))).ge
      ((PMF.mem_support_map_iff ..).2 ⟨(some fun i => (t i).e, σ₁), ?_, rfl⟩)
    rw [answer, show List.lookup no [(no, a)] = some a by simp]; dsimp only
    rw [if_pos ⟨rfl, rfl, Finset.sum_pos (fun _ _ => two_pos) ⟨k, hk⟩⟩]
    exact mem_draw (β, fun _ => (u, 0)) (PMF.mem_support_uniformOfFintype _) (mem_draw d hd (here _))
  have all : Goes D R (player D R k fall file j ()) (.empty, key, .empty, .empty) (hand [0] (ok ∧ some true = some true))
      ({ τ with used := insert 0 τ.used }, key, σ', B) := by
    rw [player_eq]
    exact Goes.bind (Goes.sign (x := .mask 0 0) ⟨nofun, nofun⟩ (some (key.1 - m)) ⟨[(0, ⟨0, none, false⟩)], false, none, [], [], [], fun _ => []⟩
      (by rw [answer, if_pos ⟨rfl, Nat.zero_le _, .inl rfl⟩]; exact mem_draw m hm (here _)))
      (Goes.bind (Goes.sign (x := .seed 0) ⟨nofun, nofun⟩ (some 0) ⟨[(0, ⟨0, some 0, false⟩)], false, none, [], [], [], fun _ => []⟩
        (mem_draw 0 (PMF.mem_support_uniformOfFintype _) (here _)))
      (Goes.bind (Goes.sign (x := .publish) ⟨nofun, nofun⟩ (some (testBits key, maskedImage mat key half)) made
        (mem_bind mat (here _) (mem_draw half (PMF.mem_support_uniformOfFintype _) (by dsimp only; rw [if_pos (kept mat)]; exact here _))))
      (path.bind (made₁.bind tail))))
  refine (PMF.mem_support_bind_iff ..).2 ⟨key, key_mem, ?_⟩
  change true ∈ (fixed whole ((player D R k fall file j ()).serve (stacked D caps (real D R caps)) (.empty, key, .empty, .empty) >>= _)).support
  refine (congrArg PMF.support (fixed_bind ..)).ge ((PMF.mem_support_bind_iff ..).2 ⟨_, all, ?_⟩)
  refine (congrArg PMF.support ((fixed_lift whole _).trans (BlockSigner.Witness.fixed_wins ..))).ge
    ((PMF.mem_support_pure_iff ..).2 (decide_eq_true ?_).symm)
  cases F
  · exact hands ⟨yes, rfl⟩ k' (by simp [Fresh.Holds, l'])
  · exact hands ⟨yes, rfl⟩ k' (by simp [Fresh.Holds, rel])

/-! ## The choice among two lists -/
theorem half_bit (l i) : mean (unif Signs) (fun p => ind (p l i = true)) = 2⁻¹ := by
  let e : Signs ≃ Signs := Function.Involutive.toPerm (fun p => update p l (update (p l) i (!p l i))) fun p => by simp
  have a := mean_ind_add_not (unif Signs) fun p => p l i = true
  have b : mean (unif Signs) (fun p => ind (¬ p l i = true)) = mean (unif Signs) fun p => ind (p l i = true) :=
    (mean_congr _ fun p _ => ind_congr (by simp [e, Function.Involutive.toPerm])).trans (mean_unif_equiv e fun p => ind (p l i = true))
  rw [b, ← two_mul] at a
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
theorem total_only {τ : Toss} {j c x} (a : τ.vowed 0 j = some c) (b : τ.shown 0 j = some x) : τ.total 0 (only j (some c)) = some x := by
  have r (i) : τ.Reads 0 i (only j (some c)) ↔ i = j := by
    by_cases e : i = j <;> simp [Toss.Reads, only, e, a]
  rw [Toss.total, if_pos fun i h => by rw [(r i).1 h, b]; rfl, Finset.sum_eq_single j (fun i _ e => by rw [if_neg (mt (r i).1 e), only, if_neg e]; rfl)
    (by simp), if_pos ((r j).2 rfl), b]; rfl
theorem step_vow {τ : Toss} {u sid j} (h : τ.Vows sid j D k) : stacked D caps (real D R caps) (.vow sid k j) (τ, u) =
    .draw (unif Dig) fun c => .ret (some c, τ.vow sid j k c, u) := by rw [stacked, toss, if_pos h]; rfl
theorem step_hold {τ : Toss} {u sid j L} (h : τ.Holds sid j L caps) : stacked D caps (real D R caps) (.hold sid j L) (τ, u) =
    .draw (unif Piece) fun x => .ret (some x, (τ.hold sid j L).reveal sid j x, u) := by rw [stacked, toss, if_pos h]; rfl
theorem lazy_draw {Z : Type} {V : Z → Type} (ν) (p : PMF β) (f : β → Prog Z V Bool) (T) :
    lazy ν (.draw p f) T true = mean p fun b => lazy ν (f b) T true := Hop.bind_true ..
def bit (l : MoulinTracked.Lines.p18.Line) (i : Fin MoulinTracked.Lines.p18.length) (m : Piece) : Hashes Bool := .ask (.inr (0, m)) fun p : Signs => .ret (p l i)
theorem bit_hit {l i m T} {p : Signs} (h : T (.inr (0, m)) = some p) (e : p l i = true) : lazy both (bit l i m) T true = 1 := by
  simp [bit, lazy, h, e]
theorem bit_miss {l i m T} (h : T (.inr (0, m)) = none) : lazy both (bit l i m) T true = 2⁻¹ := by
  simp only [bit, lazy, h]
  refine (Hop.bind_true ..).trans ((mean_congr _ fun p _ => ?_).trans (half_bit l i))
  by_cases d : p l i = true <;> simp [d]
theorem two_reads (l i) {x x' : Piece} (h : x' ≠ x) : 2⁻¹ + 2⁻¹ * 2⁻¹ ≤
    lazy both (.ask (.inr (0, x)) fun p : Signs => if p l i then bit l i x else bit l i x' : Hashes Bool) (fun _ => none) true := by
  refine le_of_le_of_eq ?_ (Hop.bind_true ..).symm
  have a := mean_ind_add_not (unif Signs) fun p => p l i = true
  rw [half_bit] at a
  have b : mean (unif Signs) (fun p => ind (¬ p l i = true)) = 2⁻¹ :=
    (ENNReal.add_right_inj (by simp)).1 (a.trans ENNReal.inv_two_add_inv_two.symm)
  nth_rw 1 [← half_bit l i, ← b]
  rw [← mean_mul_const, ← mean_add]
  refine mean_mono _ fun p _ => ?_
  beta_reduce
  by_cases e : p l i = true
  · rw [ind_pos e, ind_neg (not_not.2 e), zero_mul, add_zero, if_pos e]; exact (bit_hit (by simp) e).ge
  · rw [ind_neg e, ind_pos e, zero_add, one_mul, if_neg e]; exact (bit_miss (by simp [h])).ge
theorem choice : Choice := fun l i => by
  refine ⟨by rw [← mean_ind_eq, mean_map, half_bit]; simp, fun D R k hk u => ?_⟩
  have low : .ofReal 0.99 * (2⁻¹ + 2⁻¹ * 2⁻¹) ≤ lazy both (do
      let r ← (chooser k (· l i)).serve (stacked D caps (real D R caps)) ({ Toss.empty with kept := True }, u)
      (r.2.1.ready 0 r.1).elim (pure false) fun m => (· l i) <$> call (Sum.inr (0, m)) : Hashes Bool) (fun _ => none) true := by
    simp only [chooser, twoLists, serve_seq, serve_call, LawfulMonad.bind_assoc]
    rw [step_vow ⟨trivial, hk, fun _ e => (by cases e), rfl⟩]
    refine le_of_le_of_eq (le_mean _ fun c _ => ?_) (lazy_draw ..).symm
    change _ ≤ lazy both (stacked D caps (real D R caps) (.vow 0 k 1) (_, u) >>= _) _ true
    rw [step_vow ⟨trivial, hk, fun _ e => (Option.some.inj e).symm, rfl⟩]
    refine le_of_le_of_eq (le_mean _ fun c' _ => ?_) (lazy_draw ..).symm
    let τ₂ := (({ Toss.empty with kept := True } : Toss).vow 0 0 k c).vow 0 1 k c'
    change _ ≤ lazy both (stacked D caps (real D R caps) (.hold 0 0 (only 0 (some c))) (τ₂, u) >>= _) _ true
    rw [step_hold ⟨⟨rfl, rfl⟩, ⟨c, rfl, rfl⟩, .inr two_pos⟩]
    refine le_of_le_of_eq (le_mean _ fun x _ => ?_) (lazy_draw ..).symm
    let τ₃ := (τ₂.hold 0 0 (only 0 (some c))).reveal 0 0 x
    change _ ≤ lazy both (stacked D caps (real D R caps) (.hold 0 1 (only 1 (some c'))) (τ₃, u) >>= _) _ true
    rw [step_hold ⟨⟨rfl, rfl⟩, ⟨c', rfl, rfl⟩, .inr ((shared τ₂ 0 0 (only 0 (some c))).trans_lt (by split_ifs; exacts [two_pos, one_lt_two]))⟩]
    refine le_of_le_of_eq ?_ (lazy_draw ..).symm
    have a := mean_ind_add_not (unif Piece) fun x' => x' = x
    rw [mean_ind_eq, unif_apply, card_piece] at a
    have b : .ofReal 0.99 ≤ mean (unif Piece) fun x' => ind (¬ x' = x) := by
      refine (ENNReal.add_le_add_iff_left (a := .ofReal 0.01) ENNReal.ofReal_ne_top).1 (le_trans (le_of_eq ?_) (a.ge.trans (add_le_add ?_ le_rfl)))
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      · rw [show (0.01 : ℝ) = 100⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.inv_le_inv, ENNReal.ofReal_ofNat]
        exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (show 7 ≤ 512 by norm_num))
    refine (mul_le_mul_left b _).trans ((mean_mul_const ..).symm.trans_le (mean_mono _ fun x' _ => ?_))
    by_cases e : x' = x
    · rw [ind_neg (not_not.2 e), zero_mul]; exact zero_le
    rw [ind_pos e, one_mul]
    refine (two_reads l i e).trans_eq (congrArg (lazy both · _ true) (congrArg (Prog.ask _) (funext fun p => ?_)))
    let τ₄ := (τ₃.hold 0 1 (only 1 (some c'))).reveal 0 1 x'
    change _ = (τ₄.ready 0 (if p l i then 0 else 1)).elim _ _
    have r₀ : τ₄.ready 0 0 = some x := (if_neg id).trans (total_only (τ := τ₄) rfl rfl)
    have r₁ : τ₄.ready 0 1 = some x' := (if_neg id).trans (total_only (τ := τ₄) rfl rfl)
    by_cases c : p l i = true
    exacts [by rw [if_pos c, if_pos c, r₀]; rfl, by rw [if_neg c, if_neg c, r₁]; rfl]
  refine lt_of_lt_of_le ?_ (ENNReal.toReal_mono (PMF.apply_ne_top _ _) low)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_add (by simp) (by finiteness), ENNReal.toReal_mul]
  norm_num
end BlockLists.Witness
