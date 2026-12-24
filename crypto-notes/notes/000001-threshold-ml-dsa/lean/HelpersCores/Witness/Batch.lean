import HelpersCores.Proof.Signing
import NunatakCores.Plain.Witness.Batch
/-! # An honest run with keyed locks: the tools, and a batch -/
noncomputable section
namespace HelpersCores.Witness
open Classical Finset Function Common Common.KeyOnly
open NunatakCores (Item Vault Core Draw Parties newNonce newCore)
open NunatakCores.Plain (Seen Scene Known Arc Ask Act keeper truly arcOf shift onItems direct_arc vault)
open NunatakCores.Plain.Witness (crew line nine one first items all_honest one_names one_new one_carries one_plan pass_ready keeper_eq)

/-- **Two casts of parties meet the premise:** 17 of 25 and 3 of 4 holders, where all signers but one are corrupt. -/
theorem casts_ok : Parties.Ok ⟨25, 16, 17, Unit, fun _ => univ.filter (·.val < 17), univ.filter fun j => 0 < j.val ∧ j.val < 17, fun _ => 0⟩ ∧
    Parties.Ok ⟨4, 2, 3, Unit, fun _ => {0, 1, 2}, {1, 2}, fun _ => 0⟩ := ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide⟩

variable {L : Locks} {α β : Type}
variable (L) in
abbrev Calling := Prog (Call line crew L) Call.Reply
def ask (x : Call line crew L) : Calling L x.Reply := call x
abbrev move (x : Move line crew) : Calling L (Option (x.Shows L)) := ask (.move 0 x)
/-- The batch. Both honest signers vouch, `D°` shows before `g`, a helper passes, and both signers take. -/
def batch (U : Vec 5 ℤ) (ν : Known line) : Calling L Unit := do
  let _ ← ask (.propose one); let _ ← move (.vouch 0); let _ ← move (.vouch 1)
  let _ ← move (.same (.early 0 ())); let _ ← move (.same (.block 0 0 ())); let _ ← move (.same (.block 0 1 ())); let _ ← move (.same (.block 0 2 ()))
  let _ ← move (.same (.enter 0)); let _ ← move (.same (.arc 0 () U)); let _ ← move (.same (.round 0 ν))
  let _ ← move .pass; let _ ← move (.take 0); let _ ← move (.take 1)
  pure ()

variable {Q : ℕ} {g : Bytes → Out} {key : Key} {K : Fin 25 → L.Key} {B : Book line crew} {c : Cells crew L} {s : Seen line} {V : Vault line}
  {Φ : α → Book line crew → Cells crew L → Seen line → Vault line → Prop} {M : Set (Item line)}
/-- The locks under the keys `K` of the holders. -/
abbrev keyed (K : Fin 25 → L.Key) := onCells fun i : Spot crew => Cell.real (K i.2)
variable (Q g key K) in
/-- Some run beside the functionality with no rule and the keyed locks ends in `Φ`. -/
def Can (Φ : α → Book line crew → Cells crew L → Seen line → Vault line → Prop) (A : Calling L α) (B : Book line crew) (c : Cells crew L) (s : Seen line)
    (V : Vault line) : Prop :=
  ∃ r ∈ (lawWith (keyed K) (A.serve (whole nine g Q key) (B, s, V)) c).support, Φ r.1.1 r.1.2.1 r.2 r.1.2.2.1 r.1.2.2.2
theorem Can.pure {a : α} (h : Φ a B c s V) : Can Q g key K Φ (pure a) B c s V := ⟨_, mem_lawWith_pure.2 rfl, h⟩
theorem Can.seq {Ψ : β → Book line crew → Cells crew L → Seen line → Vault line → Prop} {A : Calling L α} {k : α → Calling L β}
    (h : Can Q g key K (fun o B c s V => Can Q g key K Ψ (k o) B c s V) A B c s V) : Can Q g key K Ψ (A >>= k) B c s V := by
  obtain ⟨b, hb, r, hr, e⟩ := h
  exact ⟨r, by rw [serve_seq]; exact mem_lawWith_seq.2 ⟨b, hb, hr⟩, e⟩
theorem Can.mono {Ψ : α → Book line crew → Cells crew L → Seen line → Vault line → Prop} {A : Calling L α} (h : Can Q g key K Φ A B c s V)
    (i : ∀ a B c s V, Φ a B c s V → Ψ a B c s V) : Can Q g key K Ψ A B c s V := let ⟨r, hr, e⟩ := h; ⟨r, hr, i _ _ _ _ _ e⟩
/-- A call that the book answers alone. -/
theorem Can.quiet {x : Call line crew L} {k : x.Reply → Calling L α} {o B'} (e : Book.step nine g Q key.pub x B = Pure.pure (o, B'))
    (h : Can Q g key K Φ (k o) B' c s V) : Can Q g key K Φ (ask x >>= k) B c s V :=
  Can.seq ⟨((o, B', s, V), c), by rw [ask, serve_call, whole, e]; exact mem_lawWith_pure.2 rfl, h⟩
/-- A call in which the book calls `y` and gets `z`. -/
theorem Can.needs {x : Call line crew L} {k : x.Reply → Calling L α} {y : Need line crew L} {f : y.Reply → x.Reply × Book line crew}
    (e : Book.step nine g Q key.pub x B = f <$> need y) {z} (hz : z ∈ (lawWith (keyed K) (functionality nine g key y (s, V)) c).support)
    (h : Can Q g key K Φ (k (f z.1.1).1) (f z.1.1).2 z.2 z.1.2.1 z.1.2.2) : Can Q g key K Φ (ask x >>= k) B c s V := by
  refine Can.seq ⟨(((f z.1.1).1, (f z.1.1).2, z.1.2), z.2), ?_, h⟩
  rw [ask, serve_call, whole, e, serve_map, need, serve_call, lawWith_map, lawWith_map, PMF.map_comp]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩
theorem Can.asks {x : Call line crew L} {k : x.Reply → Calling L α} {y : Ask line} {f : y.Reply → x.Reply × Book line crew}
    (e : Book.step nine g Q key.pub x B = f <$> need (.old y)) (hy : ∀ a, y ≠ .release a) {z} (hz : z ∈ (truly nine g key y s V).support)
    (h : Can Q g key K Φ (k (f (some z.1)).1) (f (some z.1)).2 c (s.note y z.1) z.2) : Can Q g key K Φ (ask x >>= k) B c s V :=
  Can.needs e (z := ((some z.1, s.note y z.1, z.2), c)) (by
    rw [functionality, lawWith_sample, keeper_eq hy, PMF.map_comp]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩) h
theorem Can.locks {x : Call line crew L} {k : x.Reply → Calling L α} {y} {f : Named y → x.Reply × Book line crew}
    (e : Book.step nine g Q key.pub x B = f <$> need (.lock y)) {z} (hz : z ∈ (Cell.real (K y.1.2) y.2 (c y.1)).support)
    (h : Can Q g key K Φ (k (f z.1).1) (f z.1).2 (update c y.1 z.2) s V) : Can Q g key K Φ (ask x >>= k) B c s V :=
  Can.needs e (z := ((z.1, s, V), update c y.1 z.2)) (by
    rw [functionality, lawWith_map, lawWith_call]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩, Prod.ext rfl (by dsimp only; congr; exact Subsingleton.elim ..)⟩) h
theorem step_move (hr : B.requests[0]? = some one) (x : Move line crew) :
    Book.step (L := L) nine g Q key.pub (.move 0 x) B = B.move nine g Q key.pub 0 one x := by simp only [Book.step, hr, Option.elim_some]
theorem step_same (hr : B.requests[0]? = some one) {x : Act line crew} {P} (e : B.toBook.act nine g Q key.pub 0 one x = P) (hx : Stays x := by trivial) :
    Book.step (L := L) nine g Q key.pub (.move 0 (.same x)) B = B.lift P := (step_move hr _).trans (e ▸ if_pos hx)
theorem lift_ask {y : Ask line} (f : y.Reply → β × NunatakCores.Plain.Book line crew) :
    B.lift (L := L) (f <$> vault y) = (fun r => ((f r).1, { B with toBook := (f r).2 })) <$> need (.old y) := rfl

/-- No step after the batch has run. -/
structure Fresh (B : Book line crew) : Prop where
  (signed : B.signed = []) (tops : B.tops first = fun _ => none) (replies : B.replies first = fun _ => none) (third : B.third first = ∅)
  (answers : B.answers first = fun _ => none) (opened : B.opened first = ∅) (bared : first ∉ B.bared)
/-- The book while the batch runs, with the items `M` made. -/
structure Running (B : Book line crew) (M : Set (Item line)) : Prop extends Fresh B where
  (req : B.requests[0]? = some one) (status : B.status 1 0 = .joined) (status' : B.status 0 0 = .joined) (spoiled : 0 ∉ B.spoiled) (made : B.made = M)
  (shown : B.shown = ∅)
theorem Running.on (h : Running B M) : ∀ j ∈ crew.honest one.crew, B.status j 0 ≠ .idle := all_honest.2 ⟨by simp [h.status'], by simp [h.status]⟩
structure Early (B : Book line crew) (M : Set (Item line)) : Prop extends Running B M where
  (entered : B.entered first = none) (rounds : B.rounds first = none) (tries : B.tries = 0) (arcs : B.arcs first = none)
/-- The state after the batch: both signers hold the attempt as ready. -/
structure Ready (key : Key) (κ : Scene line) (x : Draw line) (B : Book line crew) (s : Seen line) (V : Vault line) : Prop extends Fresh B where
  (req : B.requests[0]? = some one) (rounds : B.rounds first = some κ)
  phase : ∀ j ∈ crew.honest (), B.phase j first = some (.ready, { msg := [] })
  kept : ∀ j ∈ crew.honest (), ∀ y, items.Names y → B.kept j y = some (.bound first)
  (copies : V.copies first = none) (scene : s.scene nine key.1.2 first κ.known = κ) (draw : s.draw V first = x) (whole : V.items items = x.items)
theorem can_takes {κ x} {k : Calling L α} (h : Running B M) (all : ∀ y, items.Names y → y ∈ M) (rd : B.rounds first = some κ)
    (cp : V.copies first = none) (sc : s.scene nine key.1.2 first κ.known = κ) (dr : s.draw V first = x) (wh : V.items items = x.items)
    (go : ∀ B', Ready key κ x B' s V → Can Q g key K Φ k B' c s V) :
    Can Q g key K Φ (move .pass >>= fun _ => move (.take 0) >>= fun _ => move (.take 1) >>= fun _ => k) B c s V := by
  refine Can.quiet ((step_move h.req _).trans (if_pos ⟨h.on, h.spoiled, fun y hy => h.made ▸ all y (one_new.1 hy),
    fun i hi => by obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; simp [rd]⟩)) ?_
  refine Can.quiet ((step_move (by exact h.req) _).trans ((if_pos (.inl rfl)).trans (if_pos h.status'))) ?_
  have st1 : (B.toBook.pass 0 one 0).status 1 0 = .joined := (B.toBook.setStatus_status 0 0 .passed 1 0).trans ((if_neg (by decide)).trans h.status)
  refine Can.quiet ((step_move (by exact h.req) _).trans ((if_pos (.inl rfl)).trans (if_pos st1))) (go _ ?_)
  have ne : (0 : Fin 25) ≠ 1 := by decide
  have other (B : NunatakCores.Plain.Book line crew) : (B.pass 0 one 1).phase 0 = B.phase 0 ∧ (B.pass 0 one 1).kept 0 = B.kept 0 := by
    simp only [NunatakCores.Plain.Book.pass, update_of_ne ne, and_self]
  exact { h.toFresh with
    req := h.req, rounds := rd, copies := cp, scene := sc, draw := dr, whole := wh
    phase := all_honest.2 ⟨(congrFun (other _).1 _).trans (pass_ready B.toBook 0).1, (pass_ready _ 1).1⟩
    kept := all_honest.2 ⟨fun y hy => (congrFun (other _).2 _).trans ((pass_ready B.toBook 0).2 y hy), (pass_ready _ 1).2⟩ }
theorem can_block (b : line.Slot) (y : Core line) {k : Option Unit → Calling L α} (h : Early B M) (new : Item.block (first, b) ∉ M)
    (go : ∀ B', Early B' (insert (.block (first, b)) M) →
      Can Q g key K Φ (k (some ())) B' c (s.note (.block (first, b) ()) ()) { V with cores := update V.cores (first, b) y }) :
    Can Q g key K Φ (move (.same (.block 0 b ())) >>= k) B c s V := by
  refine Can.asks ((step_same (x := .block 0 b ()) h.req (if_pos ⟨h.on, one_new.2 (.inr ⟨b, rfl⟩), h.made ▸ new⟩)).trans (lift_ask _)) (by simp)
    ((PMF.mem_support_map_iff _ _ _).2 ⟨y, ?_, rfl⟩) (go _ { h with made := congrArg (insert (Item.block (first, b))) h.made })
  simp only [newCore, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨y.xi, PMF.mem_support_uniformOfFintype _, y.coins, PMF.mem_support_uniformOfFintype _, rfl⟩

/-- Each draw with masks in range is that of some run of the batch. -/
theorem batch_reaches (hQ : 0 < Q) {U : Vec 5 ℤ} (hU : nine.Others 7 U) {ν : Known line} (hν : ν.Valid nine) (x : Draw line)
    (hm : x.masks ∈ nine.masks.support) : let a : Arc line := ⟨(), U, arcOf x.items.1 () U⟩
    Can Q g key K (fun _ B c' s V => c' = c ∧ Ready key ⟨(), a, fun _ => (), ν, x.term key.1.2 0 + shift nine key.1.2 a ν⟩ x B s V) (batch U ν) {} c {} {} := by
  intro a
  refine Can.quiet rfl ?_
  refine Can.quiet ((step_move rfl _).trans (if_pos ⟨by decide, rfl, fun i i' y a b => (one_names.1 a).1.trans (one_names.1 b).1.symm,
    fun y c => absurd c (one_carries y)⟩)) ?_
  refine Can.quiet ((step_move rfl _).trans (if_pos ⟨by decide, rfl, fun i i' y a b => (one_names.1 a).1.trans (one_names.1 b).1.symm,
    fun y c => absurd c (one_carries y)⟩)) ?_
  generalize hB : Book.vouch .. = B
  have h : Early B ∅ := by subst hB; exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩, rfl, rfl, rfl, id, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  refine Can.asks ((step_same (x := .early 0 ()) h.req (if_pos ⟨h.on, one_new.2 (.inl rfl), by simp [h.made]⟩)).trans (lift_ask _)) (by simp)
    ((PMF.mem_support_map_iff _ _ _).2 ⟨x.items.1, ?_, rfl⟩) ?_
  · simp only [newNonce, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨x.items.1.xi, PMF.mem_support_uniformOfFintype _, x.items.1.coins, PMF.mem_support_uniformOfFintype _, x.items.1.u,
      PMF.mem_support_uniformOfFintype _, rfl⟩
  refine can_block (M := insert (.nonce first) ∅) 0 (x.items.2 0)
    { h with made := congrArg (insert (Item.nonce first)) h.made, arcs := by simp } (by simp)
    fun B h => can_block 1 (x.items.2 1) h (by simp) fun B h => can_block 2 (x.items.2 2) h (by simp) fun B h => ?_
  have all (y) (hy : items.Names y) : y ∈ insert (Item.block (first, 2)) (insert (.block (first, 1)) (insert (.block (first, 0))
      (insert (.nonce first) (∅ : Set (Item line))))) := by
    rcases hy with rfl | ⟨b, rfl⟩
    · simp [items]
    · fin_cases b <;> simp [items, NunatakCores.Plan.block]
  generalize hs : Seen.note .. = s
  generalize hV : Vault.mk .. = V
  have cp : V.copies first = none := hV ▸ rfl
  have it : V.items items = x.items := by
    subst hV
    refine Prod.ext (by simp only [Vault.items, items, update_self]) (funext fun b => ?_)
    fin_cases b <;> simp [Vault.items, items, NunatakCores.Plan.block]
  refine Can.asks ((step_same (x := .enter 0) h.req (if_pos ⟨h.on, h.spoiled, Nat.one_pos, h.entered, h.tries ▸ hQ,
    fun y hy => h.made ▸ all y (one_names.1 hy).2⟩)).trans (lift_ask _)) (by simp) (z := (x.term key.1.2 0, V.keep first x)) ?_ ?_
  · refine (PMF.mem_support_map_iff _ _ _).2 ⟨x, ?_, rfl⟩
    simp only [onItems, one_plan, it, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨x.masks, hm, x.dither, PMF.mem_support_uniformOfFintype _, rfl⟩
  have draw : (s.note (.enter first items) (x.term key.1.2 0)).draw (V.keep first x) first = x := by
    simp only [Seen.draw, Vault.keep, cp, Seen.note, update_self, Option.getD_none]
    exact congrArg (Draw.mk · x.masks x.dither) it
  have hold : (s.note (.enter first items) (x.term key.1.2 0)).holder first = first := Seen.holder_eq (if_pos (.inl rfl))
  simp only [Option.elim_some, one_plan]
  refine Can.asks (y := .arc first () U) ((step_same (x := .arc 0 () U) (by exact h.req)
    (if_pos ⟨by simp, by simp [h.shown], h.arcs, hU⟩)).trans (lift_ask _)) (by simp) (z := (a.g, V.keep first x)) ?_ ?_
  · rw [truly, direct_arc, hold, if_pos (show (V.keep first x).copies first = none from cp), draw]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  simp only [Option.elim_some]
  generalize hB' : Book.mk .. = B'
  obtain ⟨r, e1, e2, e3⟩ : Running B' _ ∧ B'.entered first = some (x.term key.1.2 0) ∧ B'.arcs (one.plan 0 0).nonce = some a ∧
      B'.rounds first = none := by subst hB'; exact ⟨{ h.toRunning with }, by simp, by simp [a], h.rounds⟩
  refine Can.quiet (step_same (x := .round 0 ν) r.req (by simp only [NunatakCores.Plain.Book.act, e1, e2]; exact if_pos ⟨e3, hν⟩)) ?_
  refine can_takes { r with } all (by simp only [update_self]; rfl) cp ?_ draw it fun B' h' => Can.pure ⟨rfl, h'⟩
  simp only [Seen.scene, Seen.note, Seen.mark, items, update_self, Option.getD_some]
  rfl
end HelpersCores.Witness
