import HelpersCores.Wire.Witness.Batch
import HelpersCores.Wire.Witness.Layer
import HelpersCores.Wire.Proof.Points
/-! # A run on messages that reaches a signature -/
noncomputable section
namespace HelpersCores.Wire.Witness
open Classical Finset Function Common Common.KeyOnly Common.Channels
open Nunatak.Protocol (ModPair)
open NunatakCores (Item Vault Core Draw Short Told View newNonce newCore onSlot)
open NunatakCores.Plain (Seen Scene Known Arc Ask keeper truly arcOf shift onItems direct_arc direct_settle direct_low direct_resp chalOf muOf accepted)
open NunatakCores.Plain.Witness (crew line nine one first items all_honest one_names one_new one_carries one_plan pass_ready act_top middle valid mid_passes row_ok)
open HelpersCores.Witness (design Fresh Running Early Ready step_move step_same lift_ask Mid Behind Shown one_ne common_both spend_mem opened_none mid mid_mem)
open LowerBounds.Exact (law)

/-- The hidden helper. -/
def eight : all.Helper := (8 : Fin 25)
def hands : List all.Helper → Playing Unit
  | [] => pure ()
  | a :: l => do let _ ← does (.hand 0 a {}); hands l
/-- The batch up to the pass, the hand-off of each helper, and both Takes. -/
def batch (U : Vec 5 ℤ) (ν : Known line) : Playing Unit := do
  let _ ← does (.name {}); let _ ← does (.call (.propose one)); let _ ← move (.vouch 0); let _ ← move (.vouch 1)
  let _ ← move (.same (.early 0 ())); let _ ← move (.same (.block 0 0 ())); let _ ← move (.same (.block 0 1 ())); let _ ← move (.same (.block 0 2 ()))
  let _ ← move (.same (.enter 0)); let _ ← move (.same (.arc 0 () U)); let _ ← move (.same (.round 0 ν))
  let _ ← move .pass; hands (List.finRange all.M); let _ ← move (.take 0); let _ ← move (.take 1)
  pure ()
/-- Step 4 on the view `v`, calls at both covers and at the seed of helper 8, and the values of `G` there. -/
def closing (v : View) : Playing (List all.U) := do
  let _ ← move (.fourth 0 0 (v.2.2, v.2.1)); let _ ← move (.fourth 0 1 (v.2.2, v.2.1))
  let _ ← does (.ask (.cover first 0) 0); let _ ← does (.look (.cover first 0)); let _ ← does (.ask (.cover first 1) 0); let _ ← does (.look (.cover first 1))
  let _ ← does (.ask (.mask first eight) 0); let o ← does (.look (.mask first eight)); pure o
/-- Steps 1 to 4. -/
def signing (msg : Bytes) (v : View) : Playing (List all.U) := do
  let _ ← move (.same (.top 0 0 msg)); let _ ← move (.same (.top 0 1 msg)); let _ ← move (.reply 0 0 v.1); let _ ← move (.reply 0 1 v.1)
  let _ ← move (.third 0 0); let _ ← move (.third 0 1); closing v

variable {α : Type} {Q : ℕ} {g : Bytes → Out} {key : Key} {κ : Keys crew design 1}
  {Φ : α → Book line crew → Desk all → Below line crew design → Rows → Prop} {B : Book line crew} {D : Desk all} {u : Below line crew design} {R : Rows}
  {c : HelpersCores.Cells crew design} {s : Seen line} {V : Vault line} {M : Set (Item line)} {ϰ : Scene line} {x : Draw line}
/-- The row of helper 8 for masks shows the low part of `rel`, if it has handed off. -/
def Eight (D : Desk all) (R : Rows) (rel : Vec 5 ℤ) : Prop :=
  (R (0, .overMask first () eight)).map (·.2.1) = if (0, eight) ∈ D.handed then some (modq fun i => rel i % (8 * nine.W)) else none
theorem can_hands (l : List all.Helper) (req : B.requests[0]? = some one) (ps : 0 ∈ B.passed) (rd : B.rounds first = some ϰ) (named : D.key ≠ none)
    (h : Eight D R (u.2.1.draw u.2.2 first).release) : Can Q g key κ (fun _ B' D' u' R' => B' = B ∧ u' = u ∧ D'.found = D.found ∧
      Eight D' R' (u.2.1.draw u.2.2 first).release ∧ ∀ a ∉ all.bad, a ∈ l ∨ (0, a) ∈ D.handed → (0, a) ∈ D'.handed) (hands l) B D u R := by
  induction l generalizing D R with
  | nil => exact .pure ⟨rfl, rfl, rfl, h, fun _ _ y => y.resolve_left List.not_mem_nil⟩
  | cons a l ih =>
    refine .step ?_
    simp only [Wire.step, req, Option.elim_some]
    split_ifs with z
    · refine .map ((does_all _).mono ?_)
      rintro _ _ R' ⟨rfl, e, -⟩
      refine (ih (by exact named) ?_).mono fun _ _ _ _ _ w => ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, fun b hb y => w.2.2.2.2 b hb
        (y.elim (fun y => (List.mem_cons.1 y).elim (fun e => .inr (.inl (e ▸ rfl))) .inl) fun y => .inr (.inr y))⟩
      have mem : Wire.Act.row (.overMask first () eight) ∈ handOff (C := all) B 0 one a ↔ a = eight := by
        have : eight ∈ helpers all B first := by rw [helpers, show B.requests[first.1]? = _ from req]; decide
        simp only [handOff, show one.size = 1 from rfl, List.range_one, List.flatMap_cons, List.flatMap_nil, one_plan, items]
        by_cases w : a = eight
        · simp [w, this]
        · by_cases y : a ∈ helpers all B first <;> simp [w, Ne.symm w, y]
      rw [Eight, e]
      by_cases w : a = eight
      · subst w
        rw [Eight, if_neg z.2.2.1, Option.map_eq_none_iff] at h
        simp only [mem, if_true, h, Option.getD_none, Option.map_some, Set.mem_insert_iff, true_or, rowIn, front, req, rd, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.elim_some, Front.masks, one_plan, items, helpers]
        rw [if_pos (by decide)]; rfl
      · simpa only [Eight, mem, if_neg w, Set.mem_insert_iff, Prod.mk.injEq, true_and, Ne.symm w, false_or] using h
    · refine .pure ((ih named h).mono fun _ _ _ _ _ w => ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, fun b hb y => w.2.2.2.2 b hb ?_⟩)
      rcases y with y | y
      · rcases List.mem_cons.1 y with rfl | y
        exacts [.inr (by_contra fun n => z ⟨hb, ps, n, named⟩), .inl y]
      · exact .inr y
theorem can_takes {k : Playing α} (h : Running B M) (made : ∀ y, items.Names y → y ∈ M) (rd : B.rounds first = some ϰ) (named : D.key ≠ none) (new : Eight D R x.release)
    (cp : V.copies first = none) (sc : s.scene nine key.1.2 first ϰ.known = ϰ) (dr : s.draw V first = x) (wh : V.items items = x.items)
    (go : ∀ B' D' R', Ready key ϰ x B' s V → B'.spentFor = B.spentFor → D'.found = D.found → (0, eight) ∈ D'.handed → Eight D' R' x.release → Can Q g key κ Φ k B' D' (c, s, V) R') :
    Can Q g key κ Φ (move .pass >>= fun _ => hands (List.finRange all.M) >>= fun _ => move (.take 0) >>= fun _ => move (.take 1) >>= fun _ => k) B D (c, s, V) R := by
  refine Can.quiet ((step_move h.req _).trans (if_pos ⟨h.on, h.spoiled, fun y hy => h.made ▸ made y (one_new.1 hy),
    fun i hi => by obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; simp [rd]⟩)) ?_
  refine .seq ((can_hands (ϰ := ϰ) (u := (c, s, V)) _ (by exact h.req) (Set.mem_insert ..) (by exact rd) named (by rwa [show _ = x from dr])).mono ?_)
  rintro _ _ D' _ R' ⟨rfl, rfl, e, e', hd⟩
  have gate (a) (ha : a ∉ all.bad) : (0, a) ∈ D'.handed := hd a ha (.inl (List.mem_finRange a))
  refine Can.quiet ((step_move (by exact h.req) _).trans ((if_pos (.inl rfl)).trans (if_pos h.status'))) ?_ id fun _ _ => gate
  have st1 : (B.toBook.pass 0 one 0).status 1 0 = .joined := (B.toBook.setStatus_status 0 0 .passed 1 0).trans ((if_neg (by decide)).trans h.status)
  refine Can.quiet ((step_move (by exact h.req) _).trans ((if_pos (.inl rfl)).trans (if_pos st1))) (go _ _ _ ?_ rfl e (gate _ (by decide)) (by rwa [show _ = x from dr] at e')) id fun _ _ => gate
  have ne : (0 : Fin 25) ≠ 1 := by decide
  have other (B : NunatakCores.Plain.Book line crew) : (B.pass 0 one 1).phase 0 = B.phase 0 ∧ (B.pass 0 one 1).kept 0 = B.kept 0 := by
    simp only [NunatakCores.Plain.Book.pass, update_of_ne ne, and_self]
  exact { h.toFresh with
    req := h.req, rounds := rd, copies := cp, scene := sc, draw := dr, whole := wh
    phase := all_honest.2 ⟨(congrFun (other _).1 _).trans (pass_ready B.toBook 0).1, (pass_ready _ 1).1⟩
    kept := all_honest.2 ⟨fun y hy => (congrFun (other _).2 _).trans ((pass_ready B.toBook 0).2 y hy), (pass_ready _ 1).2⟩ }
theorem can_block (b : line.Slot) (y : Core line) {k : Option Unit → Playing α} (h : Early B M) (new : Item.block (first, b) ∉ M)
    (go : ∀ B', Early B' (insert (.block (first, b)) M) → B'.spentFor = B.spentFor →
      Can Q g key κ Φ (k (some ())) B' D (c, s.note (.block (first, b) ()) (), { V with cores := update V.cores (first, b) y }) R) :
    Can Q g key κ Φ (move (.same (.block 0 b ())) >>= k) B D (c, s, V) R := by
  refine Can.asks ((step_same (x := .block 0 b ()) h.req (if_pos ⟨h.on, one_new.2 (.inr ⟨b, rfl⟩), h.made ▸ new⟩)).trans (lift_ask _)) (by simp)
    ((PMF.mem_support_map_iff _ _ _).2 ⟨y, ?_, rfl⟩) (go _ { h with made := congrArg (insert (Item.block (first, b))) h.made } rfl)
  simp only [newCore, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨y.xi, PMF.mem_support_uniformOfFintype _, y.coins, PMF.mem_support_uniformOfFintype _, rfl⟩
theorem batch_reaches (hQ : 0 < Q) {U : Vec 5 ℤ} (hU : nine.Others 7 U) {ν : Known line} (hν : ν.Valid nine) (x : Draw line)
    (hm : x.masks ∈ nine.masks.support) : let a : Arc line := ⟨(), U, arcOf x.items.1 () U⟩
    Can Q g key κ (fun _ B D u R => Ready key ⟨(), a, fun _ => (), ν, x.term key.1.2 0 + shift nine key.1.2 a ν⟩ x B u.2.1 u.2.2 ∧ B.spentFor first 1 = ∅ ∧ D.found = ∅ ∧
      (0, eight) ∈ D.handed ∧ Eight D R x.release) (batch U ν) {} {} (c, {}, {}) fun _ => none := by
  intro a
  refine .step (.pure (.step ?_))
  simp only [Wire.step, if_neg (show ¬ Replaced (L := design) (.propose one) from id)]
  refine .map (.book (mem_lawWith_pure.2 rfl) ?_)
  show Can Q g key κ _ _ { requests := [one] } { key := some {} } (c, {}, {}) fun _ => none
  refine Can.quiet ((step_move rfl _).trans (if_pos ⟨by decide, rfl, fun i i' y a b => (one_names.1 a).1.trans (one_names.1 b).1.symm,
    fun y c => absurd c (one_carries y)⟩)) ?_
  refine Can.quiet ((step_move rfl _).trans (if_pos ⟨by decide, rfl, fun i i' y a b => (one_names.1 a).1.trans (one_names.1 b).1.symm,
    fun y c => absurd c (one_carries y)⟩)) ?_
  generalize hB : Book.vouch .. = B
  have sp : B.spentFor first 1 = ∅ := by subst hB; simp [Book.vouch, Book.base]
  have h : Early B ∅ := by subst hB; exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩, rfl, rfl, rfl, id, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  refine Can.asks ((step_same (x := .early 0 ()) h.req (if_pos ⟨h.on, one_new.2 (.inl rfl), by simp [h.made]⟩)).trans (lift_ask _)) (by simp)
    ((PMF.mem_support_map_iff _ _ _).2 ⟨x.items.1, ?_, rfl⟩) ?_
  · simp only [newNonce, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨x.items.1.xi, PMF.mem_support_uniformOfFintype _, x.items.1.coins, PMF.mem_support_uniformOfFintype _, x.items.1.u,
      PMF.mem_support_uniformOfFintype _, rfl⟩
  refine can_block (M := insert (.nonce first) ∅) 0 (x.items.2 0)
    { h with made := congrArg (insert (Item.nonce first)) h.made, arcs := by simp } (by simp)
    fun B h s₁ => can_block 1 (x.items.2 1) h (by simp) fun B h s₂ => can_block 2 (x.items.2 2) h (by simp) fun B h s₃ => ?_
  replace sp : B.spentFor first 1 = ∅ := s₃ ▸ s₂ ▸ s₁ ▸ sp
  have made (y) (hy : items.Names y) : y ∈ insert (Item.block (first, 2)) (insert (.block (first, 1)) (insert (.block (first, 0))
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
    fun y hy => h.made ▸ made y (one_names.1 hy).2⟩)).trans (lift_ask _)) (by simp) (z := (x.term key.1.2 0, V.keep first x)) ?_ ?_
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
  obtain ⟨r, e1, e2, e3, sp⟩ : Running B' _ ∧ B'.entered first = some (x.term key.1.2 0) ∧ B'.arcs (one.plan 0 0).nonce = some a ∧
      B'.rounds first = none ∧ B'.spentFor first 1 = ∅ := by subst hB'; exact ⟨{ h.toRunning with }, by simp, by simp [a], h.rounds, sp⟩
  refine Can.quiet (step_same (x := .round 0 ν) r.req (by simp only [NunatakCores.Plain.Book.act, e1, e2]; exact if_pos ⟨e3, hν⟩)) ?_
  refine can_takes { r with } made (by simp only [update_self]; rfl) nofun (if_neg id).symm cp ?_ draw it fun B' D' R' h' e₀ e₁ e₂ e₃ => Can.pure ⟨h', e₀ ▸ sp, e₁, e₂, e₃⟩
  simp only [Seen.scene, Seen.note, Seen.mark, items, update_self, Option.getD_some]
  rfl

variable (g key) in
/-- Some run of code beside the batch ends in `Ψ`. -/
def Gets (Ψ : α → Below line crew design → Prop) (x : Code line crew design α) (u : Below line crew design) : Prop :=
  ∃ r ∈ (lawWith (Wire.batch nine g key) x u).support, Ψ r.1 r.2
theorem Gets.seq {β : Type} {Ψ : β → _ → Prop} {x : Code line crew design α} {f : α → Code line crew design β} (h : Gets g key (fun a u => Gets g key Ψ (f a) u) x u) :
    Gets g key Ψ (x >>= f) u := let ⟨b, hb, r, hr, e⟩ := h; ⟨r, mem_lawWith_seq.2 ⟨b, hb, hr⟩, e⟩
theorem Gets.pure {Ψ : α → _ → Prop} {a} (h : Ψ a u) : Gets g key Ψ (Pure.pure a) u := ⟨_, mem_lawWith_pure.2 rfl, h⟩
variable {w : Told} {sg t op}
theorem gets_low (b : line.Slot) {Ψ : Book line crew → _ → Prop} (h : Mid ϰ (fun _ => w) sg t op B) (bh : Behind key ϰ x s V)
    (sp : ∀ l ∈ crew.honest (), Item.block (first, b) ∈ B.spentFor first l) (new : Item.block (first, b) ∉ op)
    (go : ∀ B' s', Mid ϰ (fun _ => w) sg (t.1, t.2.1 + onSlot b (ϰ.low x key.2 w.chal), t.2.2) (insert (.block (first, b)) op) B' → Behind key ϰ x s' V →
      B'.spentFor = B.spentFor → B'.third = B.third → Ψ B' (c, s', V)) :
    Gets g key Ψ ((·.2) <$> Book.step nine g Q key.pub (.move 0 (.low 0 b)) B) (c, s, V) := by
  obtain ⟨r0, r1⟩ := all_honest.1 h.replies
  have e := (step_move (L := design) (Q := Q) (g := g) (key := key) h.req (.low 0 b)).trans (by
    simp only [Book.move, show Book.common (crew.honest one.crew) (B.replies (0, 0)) = some w from common_both r0 r1, Option.elim_some]
    exact if_pos ⟨.inl sp, h.opened ▸ new⟩)
  have hz : (onSlot b (ϰ.low x key.2 w.chal), V) ∈ (truly nine g key (.low first b w.chal) s V).support := by
    rw [truly, direct_low, opened_none bh.copies, bh.draw, bh.round]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩
  rw [e]
  refine Gets.seq ⟨_, mem_old (y := .low first b w.chal) (by simp) hz, .pure ?_⟩
  simp only [Option.elim_some]
  refine go _ _ ?_ ⟨bh.copies, bh.round, ?_⟩ rfl rfl
  · exact { h with truth := by simp [h.truth], opened := by simp [h.opened, one_plan, items, NunatakCores.Plan.block] }
  · simp only [Seen.note, Seen.mark, Seen.draw, ← bh.draw]
theorem stored_none (req : B.requests[0]? = some one) (rd : B.rounds first = some ϰ) (rep : ∀ l ∈ crew.honest (), B.replies first l = some w) :
    Book.step (L := design) nine g Q key.pub (.move 0 (.stored 0)) B = Pure.pure (none, B) := (step_move req _).trans (by
  simp only [Book.move, rd, Option.elim_some]
  exact if_neg fun z => by simpa [show Book.common (crew.honest one.crew) (B.replies (0, 0)) = some w from common_both (all_honest.1 rep).1 (all_honest.1 rep).2] using z.2.1)
theorem can_peek {y : Target all} {k : Prop → Playing α} (req : B.requests[y.name.1]? = some one) (h : Can Q g key κ Φ (k True) B { D with found := insert y D.found } u R) :
    Can Q g key κ Φ (does (.ask y 0) >>= k) B D u R := by
  refine .step ?_
  simp only [Wire.step, req, Option.elim_some]
  refine .map (Does.layer (y := .peek _ 0) fun T z => ?_)
  obtain ⟨T', a, b⟩ := read_zero z (0, y.row ()) fun ω => ((shape all 1).test (0, y.row ()) ((shape all 1).total (0, y.row ()) ω) = 0, R)
  refine ⟨_, R, T', a, (PMF.mem_support_map_iff ..).2 ⟨_, b, rfl⟩, ?_⟩
  simpa [Shape.total] using h
theorem rows_same {l : List (Wire.Act all)} {R' : Rows} {f : Row all → Option all.U} (e : ∀ r, R' (0, r) = if .row r ∈ l then f r else R (0, r)) (h : ∀ r, .row r ∉ l) : R' = R :=
  funext fun ⟨i, r⟩ => by rw [Subsingleton.elim i 0, e, if_neg (h r)]
theorem can_cover (j) {k : Playing α} (req : B.requests[0]? = some one) (h : Can Q g key κ Φ k B { D with found := insert (.cover first j) D.found } u R) :
    Can Q g key κ Φ (does (.ask (.cover first j) 0) >>= fun _ => does (.look (.cover first j)) >>= fun _ => k) B D u R := by
  refine can_peek req (.step ?_)
  simp only [Wire.step, Set.mem_insert_iff, true_or, not_true, if_false, Target.name, req, Option.elim_some]
  refine .seq (.pure (.map ((does_all _).mono ?_)))
  rintro _ _ R' ⟨rfl, e, -⟩
  rwa [rows_same e (by simp)]
theorem closing_ends {v : View} (sh : Shown ϰ w sg v B) (top : v.1 = w.top) (test : ϰ.Test nine key.pub.2 w.chal (w.top, v.2.1, v.2.2))
    (ph : ∀ j ∈ crew.honest (), B.phase j first = some (.before 0, w) ∧ j ∈ B.third first) :
    Can Q g key κ (fun o B D' _ R' => o = [0] ∧ B.signed = sg ∧ TrueRelease B first ∧ R' = R ∧
      D'.found = insert (.mask first eight) (insert (.cover first 1) (insert (.cover first 0) D.found))) (closing v) B D u R := by
  obtain ⟨q0, q1⟩ := all_honest.1 ph
  refine Can.quiet ((step_move sh.req _).trans (by simp only [Book.move, q0.1, sh.rounds, q0.2, test, and_self, if_true]; rfl)) ?_
  have q2 : (B.toBook.close 0 first).phase 1 first = some (.before 0, w) := by
    rw [NunatakCores.Plain.Book.close, NunatakCores.Plain.Book.setPhase_phase, if_neg fun e => one_ne e.1]; exact q1.1
  refine Can.quiet ((step_move (by exact sh.req) _).trans (by
    simp only [Book.move, Book.base, q2, show (B.toBook.close 0 first).rounds first = _ from sh.rounds, q1.2, test, and_self, if_true]; rfl)) ?_
  generalize hB₇ : Book.mk .. = B₇
  obtain ⟨h₇, real⟩ : Shown ϰ w sg v B₇ ∧ TrueRelease B₇ first := by
    subst hB₇
    exact ⟨{ sh with }, one, w, (v.2.2, v.2.1), sh.req, all_honest.2 ⟨⟨sh.replies 0 (by decide), by simp⟩, sh.replies 1 (by decide), by simp⟩, fun y hy => sh.opened y (one_names.1 hy).2,
      (show (w.top, v.2.1, v.2.2) = v by rw [← top]).trans sh.truth.symm⟩
  refine can_cover 0 h₇.req (can_cover 1 h₇.req (can_peek h₇.req (.step ?_)))
  simp only [Wire.step, Set.mem_insert_iff, true_or, not_true, if_false, Target.name, h₇.req, Option.elim_some, if_pos real]
  obtain ⟨z, hz⟩ := (lawWith (Wire.batch nine g key) (need (L := design) (.old (.release first))) u).support_nonempty
  refine .seq (.map (.map (.book hz (.map ((does_all _).mono ?_)))))
  rintro _ _ R' ⟨rfl, e, o⟩
  exact .pure ⟨o _ _ _ rfl, h₇.signed, real, rows_same e (by simp), rfl⟩
theorem step_third (m : Mid ϰ (fun _ => w) sg t op B) (j) (hj : j ∈ crew.honest ()) : Book.step (L := design) nine g Q key.pub (.move 0 (.third 0 j)) B =
    Pure.pure (some (), { B.spend j first (one.Names 0 0) with third := update B.third first (insert j (B.third first)) }) := (step_move m.req _).trans (by
  simp only [Book.move, m.phase j hj]; exact if_pos (c := B.Usable j first (one.Names 0 0)) fun y hy => m.usable j hj y (one_names.1 hy).2)
/-- After the first step 3 no sum shows. -/
theorem opens_none (m : Mid ϰ (fun _ => w) sg t op B) (an : B.answers first = fun _ => none) (sp : B.spentFor first 1 = ∅) :
    Wire.opens (L := design) nine g Q key.pub B D 0 0 = Pure.pure (B, D) := by
  have c₀ : Book.common (crew.honest one.crew) (B.replies (0, 0)) = some w := common_both (all_honest.1 m.replies).1 (all_honest.1 m.replies).2
  have no (y) : ¬ (((∀ l ∈ crew.honest one.crew, y ∈ B.spentFor (0, 0) l) ∨ Book.common (crew.honest one.crew) (B.answers (0, 0)) ≠ none) ∧ y ∉ B.opened (0, 0)) := by
    rintro ⟨z | z, -⟩
    · simpa [sp] using (all_honest.1 z).2
    · exact z (dif_neg fun ⟨_, e⟩ => by simpa [an] using (all_honest.1 e).1)
  have low (b) : Book.step (L := design) nine g Q key.pub (.move 0 (.low 0 b)) B = Pure.pure (none, B) :=
    (step_move m.req _).trans (by simp only [Book.move, c₀, Option.elim_some]; exact if_neg (no _))
  have resp : Book.step (L := design) nine g Q key.pub (.move 0 (.resp 0)) B = Pure.pure (none, B) :=
    (step_move m.req _).trans (by simp only [Book.move, c₀, Option.elim_some]; exact if_neg (no _))
  simp only [Wire.opens, show List.finRange line.slots = [0, 1, 2] from rfl, List.foldlM, low, resp, stored_none m.req m.rounds m.replies, map_pure,
    LawfulMonad.pure_bind, Option.elim_none]
/-- After the second step 3 all sums show. -/
theorem opens_all {B₂ : Book line crew} (top : w.top = ϰ.top x) (m₂ : Mid ϰ (fun _ => w) sg (w.top, 0, 0) ∅ B₂) (bh : Behind key ϰ x s V)
    (th : ∀ l ∈ crew.honest (), l ∈ B₂.third first) (spent : ∀ y, items.Names y → ∀ l ∈ crew.honest (), y ∈ B₂.spentFor first l) :
    Gets g key (fun o _ => Shown ϰ w sg (ϰ.view x key.2 w.chal) o.1 ∧ o.2 = D ∧ ∀ j ∈ crew.honest (), o.1.phase j first = some (.before 0, w) ∧ j ∈ o.1.third first)
      (Wire.opens nine g Q key.pub B₂ D 0 0) (c, s, V) := by
    have names (b : line.Slot) : items.Names (.block (first, b)) := .inr ⟨b, rfl⟩
    simp only [Wire.opens, show List.finRange line.slots = [0, 1, 2] from rfl, List.foldlM, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine .seq (gets_low 0 m₂ bh (spent _ (names 0)) (by simp) fun B₃ s m bh e e' => .seq (gets_low 1 m bh (e ▸ spent _ (names 1)) (by simp)
      fun B₄ s m bh f f' => .seq (gets_low 2 m bh (f ▸ e ▸ spent _ (names 2)) (by simp) fun B₅ s m bh k k' => ?_)))
    obtain ⟨r0, r1⟩ := all_honest.1 m.replies
    have e₅ := (step_move (L := design) (Q := Q) (g := g) (key := key) m.req (.resp 0)).trans (by
      simp only [Book.move, show Book.common (crew.honest one.crew) (B₅.replies (0, 0)) = some w from common_both r0 r1, Option.elim_some]
      exact if_pos ⟨.inl (k ▸ f ▸ e ▸ spent _ (.inl rfl)), by simp [m.opened]⟩)
    refine Gets.seq ⟨_, e₅ ▸ mem_old (y := .resp first w.chal) (by simp) (z := (x.resp key.2 w.chal, V))
      (by rw [truly, direct_resp, opened_none bh.copies, bh.draw]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩), ?_⟩
    have sum (ψ' : Vec 6 Fq) : onSlot (p := line) 0 ψ' + onSlot (p := line) 1 ψ' + onSlot (p := line) 2 ψ' = ψ' := funext fun i => by
      exact (show ∀ (b : Fin 3) (y : Fq), (if b = 0 then y else 0) + (if b = 1 then y else 0) + (if b = 2 then y else 0) = y from fun b y => by
        fin_cases b <;> simp) _ _
    simp only [Option.elim_some]
    rw [stored_none (ϰ := ϰ) (w := w) (by exact m.req) (by exact m.rounds) (by exact m.replies)]
    refine .pure ⟨⟨m.req, m.rounds, m.signed, by simp [m.truth, sum, Scene.view, top], m.replies, ?_⟩, rfl,
      fun j hj => ⟨m.phase j hj, k' ▸ f' ▸ e' ▸ th j hj⟩⟩
    rintro y (rfl | ⟨b, rfl⟩)
    · simp [one_plan]
    · fin_cases b <;> simp [m.opened, items, NunatakCores.Plan.block]
theorem signing_ends {msg : Bytes} (h : Ready key ϰ x B s V) (sp : B.spentFor first 1 = ∅) (test : ϰ.Test nine key.pub.2 (chalOf g key.pub.pk msg (ϰ.top x)) (ϰ.view x key.2 (chalOf g key.pub.pk msg (ϰ.top x)))) :
    Can Q g key κ (fun o B D' _ R' => o = [0] ∧ B.signed = [msg] ∧ TrueRelease B first ∧ R' = R ∧
      D'.found = insert (.mask first eight) (insert (.cover first 1) (insert (.cover first 0) D.found)))
      (signing msg (ϰ.view x key.2 (chalOf g key.pub.pk msg (ϰ.top x)))) B D (c, s, V) R := by
  let w : Told := ⟨msg, ϰ.top x, chalOf g key.pub.pk msg (ϰ.top x), 0⟩
  obtain ⟨p0, p1⟩ := all_honest.1 h.phase
  refine Can.quiet (step_same (x := .top 0 0 msg) h.req ((act_top nine Q g _ one p0 h.rounds).trans
    (if_neg fun e => by simpa [h.tops] using (all_honest.1 e).2))) ?_
  refine Can.asks (y := .settle first msg ϰ.known) ((step_same (x := .top 0 1 msg) (by exact h.req)
    ((act_top (κ := ϰ) (v := { msg := [] }) nine Q g _ one (by simp only [NunatakCores.Plain.Book.setPhase, update_of_ne one_ne, p1]) (by exact h.rounds)).trans
      (if_pos (all_honest.2 (by simp))))).trans (lift_ask _)) (by simp) (z := ((w.top, w.chal), V))
    (by rw [truly, direct_settle, h.draw, h.scene]; simp only [PMF.mem_support_pure_iff, w]) ?_
  simp only [Option.elim_some]
  have bh : Behind key ϰ x (s.note (.settle first msg ϰ.known) (w.top, w.chal)) V :=
    ⟨h.copies, by rw [← h.scene]; simp only [Seen.note, Seen.scene, update_self], by simp only [← h.draw, Seen.draw, Seen.note, update_self]⟩
  generalize s.note (.settle first msg ϰ.known) (w.top, w.chal) = s at bh
  refine Can.quiet ((step_move (by exact h.req) _).trans (by simp only [Book.move, NunatakCores.Plain.Book.setPhase, update_self, update_of_ne (Ne.symm one_ne)]; rfl)) ?_
  refine Can.quiet ((step_move (by exact h.req) _).trans (by
    simp only [Book.move, Book.base, NunatakCores.Plain.Book.setPhase, update_of_ne one_ne, update_self]; rfl)) ?_
  generalize hB : Book.mk .. = B₀
  obtain ⟨m, sp₀, an₀⟩ : Mid ϰ (fun _ => w) [msg] (w.top, 0, 0) ∅ B₀ ∧ B₀.spentFor = B.spentFor ∧ B₀.answers first = (fun _ => none) := by
    subst hB
    exact ⟨⟨h.req, h.rounds, congrArg (msg :: ·) h.signed, by simp, all_honest.2 (by simp [chalOf, w, Scene.view]), all_honest.2 (by simp [chalOf, w, Scene.view]),
      fun j hj y hy => .inl (h.kept j hj y hy), h.opened, h.bared⟩, rfl, h.answers⟩
  refine Can.quiet (step_third m 0 (by decide)) ?_ id nofun (opens_none (ϰ := ϰ) (w := w) { m.spend 0 (one.Names 0 0) with } an₀
    (Set.eq_empty_iff_forall_notMem.2 fun y => by simp [Book.spend, sp₀, sp]))
  generalize hB₁ : Book.mk .. = B₁
  obtain ⟨m₁, t₁, s₁⟩ : Mid ϰ (fun _ => w) [msg] (w.top, 0, 0) ∅ B₁ ∧ 0 ∈ B₁.third first ∧ ∀ y, items.Names y → y ∈ B₁.spentFor first 0 := by
    subst hB₁; exact ⟨{ m.spend 0 (one.Names 0 0) with }, by simp, fun y hy => by simp [Book.spend, one_names, hy]⟩
  obtain ⟨⟨⟨B₆, _⟩, u⟩, hz, sh, rfl, ph⟩ := opens_all (Q := Q) (g := g) (D := D) (c := c) (B₂ := { B₁.spend 1 first (one.Names 0 0) with
      third := update B₁.third first (insert 1 (B₁.third first)) }) rfl { m₁.spend 1 (one.Names 0 0) with } bh (all_honest.2 (by simp [t₁]))
    fun y hy => all_honest.2 (by simp [Book.spend, one_names, hy, s₁ y hy])
  refine Can.takes id nofun (z := ((some (), _), c, s, V)) (by rw [step_third m₁ 1 (by decide)]; exact mem_lawWith_pure.2 rfl) nofun hz ?_
  dsimp only at sh ph ⊢
  rw [show w.chal = chalOf g key.pub.pk msg (ϰ.top x) by simp only [w]] at sh
  have top : (ϰ.view x key.2 (chalOf g key.pub.pk msg (ϰ.top x))).1 = w.top := by simp only [Scene.view, w]
  exact closing_ends sh top (by rw [← top]; simpa only [w] using test) ph

/-- **The run reaches a signature.** Nine of 25 holders sign, two of them honest, beside eight corrupt helpers of 25. Under each hash, short key, message and lock keys, some run takes a batch, all
hand-offs and steps 1 to 4, names both covers and the seed `o_a` of the hidden helper, and signs the message. The row of this helper and the value of `G` add to `8 m̂ + u` modulo `8 W`, and the stock
verifier accepts the triple for `8 m̂ + u`. This is one point of the support, on new items, where all streams and seeds are zero.
The caller is given the true view, guesses zero at each call of `G` and reads no message. -/
theorem plays (hQ : 0 < Q) (hs : Short key.2) (msg : Bytes) : let d := chalOf g key.pub.pk msg (middle.top mid); let v := middle.view mid key.2 d
    Can Q g key κ (fun o B D _ R => B.signed = [msg] ∧ TrueRelease B first ∧ .cover first 0 ∈ D.found ∧ .cover first 1 ∈ D.found ∧ .mask first eight ∈ D.found ∧ o = [0] ∧
      (R (0, .overMask first () eight)).map (·.2.1) = some (modq fun i => mid.release i % (8 * nine.W)) ∧
      accepted g key.pub.pk (msg, middle.signature nine key.1.2 key.pub.2 (take 48 (g (muOf g key.pub.pk msg ++ w1Encode v.1))) d v mid.release) = 1)
      (do batch 0 middle.known; signing msg v) {} {} (c, {}, {}) fun _ => none := by
  intro d v
  have ok : middle.Valid nine := valid (by norm_num) (by norm_num) (by simp)
  have t := mid_passes (k := 448) (m := fun _ => 431) (m' := fun _ => 44) (by norm_num) hs
    (g (take 48 (g (muOf g key.pub.pk msg ++ w1Encode (middle.top mid))))) key.pub.2
  have pass := (NunatakCores.Plain.stockPass line nine middle key.1.2 g key.2 (muOf g key.pub.pk msg) _ (row_ok _) hs mid (mid_mem _) (by
    unfold Scene.settled; dsimp only; rw [if_pos ⟨ok, t⟩])).1
  have e (mu y) : fixed (V := fun _ => Out) g (Nunatak.stockOn call key.1.2 key.2 mu y) = pure (Gyre.Online.passOut g key.1.2 key.2 mu y) := by
    simp only [Nunatak.stockOn, challengeOf, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]; rfl
  have good := Gyre.Online.passOut_valid (a := key.1) (m := msg) hs
    ((PMF.mem_support_pure_iff _ _).1 ((congrArg (_ ∈ PMF.support ·) ((e _ _).symm.trans pass)).mp ((PMF.mem_support_pure_iff _ _).2 rfl)))
  have fresh : (middle.own nine key.1.2, mid) ∈ ((middle.start.fresh >>= onItems nine).map fun x => (x.term key.1.2 0, x)).support := by
    rw [NunatakCores.Plain.behind]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_map_iff _ _ _).2 ⟨mid, mid_mem _, rfl⟩⟩
  obtain ⟨x', hx', e⟩ := (PMF.mem_support_map_iff _ _ _).1 fresh
  obtain ⟨term, e⟩ := Prod.mk.inj e
  rw [show x' = mid from e] at term hx'
  simp only [onItems, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx'
  obtain ⟨X, -, m, hm, u', -, hx'⟩ := hx'
  have arc : arcOf mid.items.1 () 0 = 0 := funext fun i => by
    simp only [arcOf, NunatakCores.Nonce.arc, NunatakCores.Plain.Witness.draw, NunatakCores.Witness.pick, Pi.zero_apply]; decide
  have := batch_reaches (g := g) (key := key) (κ := κ) (c := c) hQ (U := 0) (fun _ => by simp) ok.2 mid (by rw [hx']; exact hm)
  simp only [arc, term] at this
  rw [show middle.own nine key.1.2 + shift nine key.1.2 ⟨(), 0, 0⟩ middle.known = 0 from sub_add_cancel ..] at this
  refine Can.seq (this.mono ?_)
  rintro _ B D ⟨c, s, V⟩ R ⟨ready, sp, -, hd, row⟩
  refine (signing_ends (ϰ := middle) (x := mid) ready sp t).mono ?_
  rintro _ B D' _ _ ⟨rfl, sg, real, rfl, fd⟩
  refine ⟨sg, real, by simp [fd], by simp [fd], by simp [fd], rfl, row.trans (if_pos hd), ?_⟩
  rw [accepted]
  exact (congrArg (law · True) good).trans (by rw [Gyre.Online.law_pure]; exact PMF.pure_apply_self _)
/-- **The game is won for sure** by an adversary with no bound on its work and no call. -/
theorem winnable (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) :
    wins (C := all) (K := 1) nine H Q expandA (fun k => pure (0, NunatakCores.Plain.Witness.forge H (k 0))) = 1 := by
  simp only [wins, Shape.real, play, serve_seq, serve_sample, serve_pure, accepts_eq, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, mean_lawWith_map]
  refine (congrArg ENNReal.toReal ((mean_congr _ fun _ _ => (mean_each_update (fun _ => NunatakCores.Plain.newKey expandA) 0 _).trans
    ((mean_congr _ fun k hk => (mean_congr (g' := fun _ => 1) _ fun _ _ => ?_).trans (mean_const ..)).trans (mean_const _ 1))).trans (mean_const ..))).trans rfl
  simp only [NunatakCores.Plain.newKey, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
  obtain ⟨rho, -, s, hs, rfl⟩ := hk
  have := NunatakCores.Plain.Witness.forged_valid (g := H) (rho, expandA rho) hs
  rw [accepted_eq] at this
  simp only [update_self, ind_and]
  rw [ind_pos List.not_mem_nil, mul_one]; exact this
/-- Control, on the guard alone: with a hand-off missing, Take is a timeout. -/
theorem no_hand (z j a) (ha : a ∉ all.bad) (h : (0, a) ∉ D.handed) : step nine g Q key.pub z (0 : Fin 1) (.call (.move 0 (.take j))) (B, D) =
    step nine g Q key.pub z 0 (.call (.move 0 (.same (.fail j)))) (B, D) := by
  simp only [Wire.step, Replaced, if_false, if_true, if_neg fun e : ∀ a ∉ all.bad, (0, a) ∈ D.handed => h (e a ha)]; rfl
/-- **Both sides of the thresholds, on values.** The points of `C⁺` are the named ones for each value, and the points of all helpers of `R` give the value. The same holds for shares. -/
theorem sides (v : Vec 5 Fq) (ν : all.Helper → Vec 5 Fq) (ν' : Fin 25 → Vec 5 Fq) : (∀ a ∈ all.plus, point all.pt all.plus v ν a = ν a) ∧
    ∑ a ∈ all.R one 0, weightAt all.pt (all.R one 0) a • point all.pt all.plus v ν a = v ∧ (∀ j ∈ all.named, point all.holder all.named v ν' j = ν' j) ∧
    ∑ j ∈ crew.signers (), weightAt all.holder (crew.signers ()) j • point all.holder all.named v ν' j = v :=
  have p := all_ok.points
  ⟨fun _ h => point_named p.1 (fun a => (p.2.2.2.1 a).1) h .., by
    simpa [rest] using sum_points p.1 (fun a => (p.2.2.2.1 a).1) all_ok.helpers.2.1 (all_ok.helpers.2.2.1 one 0) (empty_subset _) v ν,
    fun _ h => point_named p.2.2.1 p.2.2.2.2 h .., by
    simpa [rest] using sum_points p.2.2.1 p.2.2.2.2 (h := 8) (by decide) (R := crew.signers ()) (by decide) (empty_subset _) v ν'⟩
/-- Control: the point or share of a party outside the named set fixes the value, so `sees` would show it. -/
theorem outside {k ι M : Type} [Field k] [AddCommGroup M] [Module k M] {pt : ι → k} (inj : Injective pt) (ne : ∀ a, pt a ≠ 0) {S : Finset ι} {a : ι} (ha : a ∉ S)
    (v v' : M) (ν : ι → M) (h : point pt S v ν a = point pt S v' ν a) : v = v' := by
  have d := point_sub (pt := pt) (C := S) v v' ν ν a
  rw [h, sub_self, point, sum_eq_single_of_mem none none_mem_insertNone (by rintro (_ | b) _ e; exact absurd rfl e; simp)] at d
  refine sub_eq_zero.1 ((smul_eq_zero.1 d).resolve_left ?_)
  rw [Lagrange.basis, Polynomial.eval_prod]
  refine prod_ne_zero_iff.2 ?_
  rintro (_ | b) hb
  · simp at hb
  · have hb' : b ∈ S := by simpa using hb
    have : pt a ≠ pt b := fun e => ha (inj e ▸ hb')
    simp [Lagrange.basisDivisor, ne b, sub_eq_zero, this]
/-- Control: if all helpers of `R` are corrupt, the label of step 3 reads no row, so a lone honest signer sends its input in clear (`clear`). -/
theorem bare {p Γ L} (C : Cast p Γ L) (K : ℕ) (k : Fin K) (α c m v) (R : Finset C.Helper) (h : R ⊆ C.bad) : (shape C K).rows (k, .resp α c m (R \ C.bad) v) = [] := by
  simp [Shape.rows, shape, sdiff_eq_empty_iff_subset.2 h]
end HelpersCores.Wire.Witness
