import NunatakCores.Plain.Witness.Ends
import NunatakCores.Plain.Witness.Attempt
/-! # An honest run: the parties, and a batch in which `D°` shows before `g` -/
noncomputable section
namespace NunatakCores.Plain.Witness
open Classical Finset Function Common Common.KeyOnly

/-- Nine of 25 holders sign, at `f = 8`. Seven signers are corrupt, and the signers 0 and 1 are honest. -/
abbrev crew : Parties := ⟨25, 8, 9, Unit, fun _ => univ.filter (·.val < 9), univ.filter fun j => 1 < j.val ∧ j.val < 9, fun _ => 0⟩
theorem crew_ok : crew.Ok := ⟨by decide, by decide, by decide⟩
theorem all_honest {P : Fin 25 → Prop} : (∀ l ∈ crew.honest (), P l) ↔ P 0 ∧ P 1 := by
  rw [show crew.honest () = {0, 1} by decide]; simp
/-- The profile of the run. -/
abbrev line : Profile := row 448
/-- A batch with one attempt on new items. -/
def one : Request line crew := ⟨(), [(none, fun _ => none)], []⟩
/-- The attempt and its items. -/
abbrev first : Name := (0, 0)
def items : Plan line := ⟨first, fun _ => first⟩
theorem one_plan : one.plan 0 0 = items := rfl
theorem one_names {i y} : one.Names 0 i y ↔ i = 0 ∧ items.Names y :=
  ⟨fun h => by obtain rfl : i = 0 := Nat.lt_one_iff.1 h.1; exact ⟨rfl, h.2⟩, by rintro ⟨rfl, h⟩; exact ⟨Nat.one_pos, h⟩⟩
theorem one_new {y} : one.New 0 y ↔ items.Names y := by
  constructor
  · rintro ⟨i, ⟨h, -, rfl⟩ | ⟨b, h, rfl⟩⟩
    · obtain rfl : i = 0 := Nat.lt_one_iff.1 h; exact .inl rfl
    · by_cases e : i < one.size
      · obtain rfl : i = 0 := Nat.lt_one_iff.1 e; exact .inr ⟨b, rfl⟩
      · rw [if_neg e] at h; simp [one] at h
  · rintro (rfl | ⟨b, rfl⟩)
    exacts [⟨0, .inl ⟨Nat.one_pos, rfl, rfl⟩⟩, ⟨0, .inr ⟨b, (if_pos Nat.one_pos).mpr rfl, rfl⟩⟩]
theorem one_carries (y) : ¬ one.Carries y := by
  rintro ⟨i, h, a, e⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.1 h
  rcases e with ⟨e, -⟩ | ⟨b, e, -⟩ <;> cases e

abbrev act (x : Act line crew) : Calling line crew (Option x.Shows) := ask (.act 0 x)
/-- The batch. The nonce is drawn early, `D°` shows, and then `g`. -/
def batch (U : Vec 5 ℤ) (ν : Known line) : Calling line crew Unit := do
  let _ ← ask (.propose one); let _ ← act (.join 0); let _ ← act (.join 1)
  let _ ← act (.early 0 ()); let _ ← act (.block 0 0 ()); let _ ← act (.block 0 1 ()); let _ ← act (.block 0 2 ())
  let _ ← act (.enter 0); let _ ← act (.arc 0 () U); let _ ← act (.round 0 ν)
  let _ ← act (.pass 0); let _ ← act (.pass 1)
  pure ()

variable {Q : ℕ} {g : Bytes → Out} {key : Key} {α β : Type} {B : Book line crew} {s : Seen line} {V : Vault line}
  {Φ : α × Book line crew → Seen line → Vault line → Prop} {M : Set (Item line)}
variable (Q g key) in
/-- Some run beside the functionality with no rule ends in `Φ`. -/
def Can (Φ : α × Book line crew → Seen line → Vault line → Prop) (A : Calling line crew α) (B : Book line crew) (s : Seen line)
    (V : Vault line) : Prop :=
  ∃ r ∈ (lawWith (keeper nine g key) (A.serve (Book.step nine g Q key.pub) B) (s, V)).support, Φ r.1 r.2.1 r.2.2
theorem Can.of_net {A : Calling line crew α} (h : Net nine Q g key Φ A B s V) : Can Q g key Φ A B s V :=
  let ⟨r, hr⟩ := PMF.support_nonempty _; ⟨r, hr, h r hr⟩
theorem Can.seq {Ψ : β × Book line crew → Seen line → Vault line → Prop} {A : Calling line crew α} {k : α → Calling line crew β}
    (h : Can Q g key (fun o s V => Can Q g key Ψ (k o.1) o.2 s V) A B s V) : Can Q g key Ψ (A >>= k) B s V := by
  obtain ⟨b, hb, r, hr, e⟩ := h
  exact ⟨r, by rw [serve_seq]; exact mem_lawWith_seq.2 ⟨b, hb, hr⟩, e⟩
/-- A call that the book answers alone. -/
theorem Can.quiet {x : Call line crew} {k : x.Reply → Calling line crew α} {o B'} (e : Book.step nine g Q key.pub x B = pure (o, B'))
    (h : Can Q g key Φ (k o) B' s V) : Can Q g key Φ (ask x >>= k) B s V :=
  Can.seq ⟨((o, B'), s, V), by rw [ask, serve_call, e]; exact (PMF.mem_support_pure_iff _ _).2 rfl, h⟩
/-- A call that the functionality answers by `z`. -/
theorem Can.asks {x : Call line crew} {k : x.Reply → Calling line crew α} {y : Ask line} {f : y.Reply → x.Reply × Book line crew}
    (e : Book.step nine g Q key.pub x B = f <$> vault y) (hy : ∀ a, y ≠ .release a) {z} (hz : z ∈ (truly nine g key y s V).support)
    (h : Can Q g key Φ (k (f (some z.1)).1) (f (some z.1)).2 (s.note y z.1) z.2) : Can Q g key Φ (ask x >>= k) B s V := by
  refine Can.seq ⟨(f (some z.1), s.note y z.1, z.2), ?_, h⟩
  rw [ask, serve_call, e, lawWith_map, vault, lawWith_call, keeper_eq hy, PMF.map_comp]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩
theorem step_act (hr : B.requests[0]? = some one) (x : Act line crew) :
    Book.step nine g Q key.pub (.act 0 x) B = B.act nine g Q key.pub 0 one x := by simp only [Book.step, hr]

/-- The book while the batch runs, with the items `M` made. -/
structure Running (B : Book line crew) (M : Set (Item line)) : Prop where
  (req : B.requests[0]? = some one) (sent : B.sent first = ∅) (signed : B.signed = [])
  (status : B.status 1 0 = .joined) (status' : B.status 0 0 = .joined) (spoiled : 0 ∉ B.spoiled) (made : B.made = M)
  (tops : B.tops first = fun _ => none) (opens : B.opens first = fun _ _ => none) (shown : B.shown = ∅)
theorem Running.on (h : Running B M) : ∀ j ∈ crew.honest one.crew, B.status j 0 ≠ .idle :=
  all_honest.2 ⟨by simp [h.status'], by simp [h.status]⟩
/-- The book before `D°` shows. -/
structure Early (B : Book line crew) (M : Set (Item line)) : Prop extends Running B M where
  (entered : B.entered first = none) (rounds : B.rounds first = none) (tries : B.tries = 0) (arcs : B.arcs first = none)
/-- The state after the batch: both signers hold the attempt as ready. -/
structure Ready (key : Key) (κ : Scene line) (x : Draw line) (B : Book line crew) (s : Seen line) (V : Vault line) : Prop where
  (req : B.requests[0]? = some one) (sent : B.sent first = ∅) (signed : B.signed = [])
  phase : ∀ j ∈ crew.honest (), B.phase j first = some (.ready, { msg := [] })
  kept : ∀ j ∈ crew.honest (), ∀ y, items.Names y → B.kept j y = some (.bound first)
  (rounds : B.rounds first = some κ) (tops : B.tops first = fun _ => none) (opens : B.opens first = fun _ _ => none)
  (copies : V.copies first = none) (scene : s.scene nine key.1.2 first κ.known = κ) (draw : s.draw V first = x)
/-- What a pass gives a signer. -/
theorem pass_ready (B : Book line crew) (j) : (B.pass 0 one j).phase j first = some (.ready, { msg := [] }) ∧
    ∀ y, items.Names y → (B.pass 0 one j).kept j y = some (.bound first) := by
  have whole : 0 < one.size ∧ ∀ y, one.Names 0 0 y → one.New 0 y ∨ B.kept j y = some (.locked 0) :=
    ⟨Nat.one_pos, fun y hy => .inl (one_new.2 (one_names.1 hy).2)⟩
  refine ⟨?_, fun y hy => ?_⟩ <;> simp only [Book.pass, update_self]
  · exact if_pos ⟨trivial, whole⟩
  · rw [dif_pos ⟨0, whole, one_names.2 ⟨rfl, hy⟩⟩]
    congr 3
    exact (one_names.1 (Exists.choose_spec (p := fun i => _ ∧ one.Names 0 i y) _).2).1
theorem can_passes {κ x} {k : Calling line crew α} (h : Running B M) (all : ∀ y, items.Names y → y ∈ M) (rd : B.rounds first = some κ)
    (c : V.copies first = none) (sc : s.scene nine key.1.2 first κ.known = κ) (dr : s.draw V first = x)
    (go : ∀ B', Ready key κ x B' s V → Can Q g key Φ k B' s V) :
    Can Q g key Φ (act (.pass 0) >>= fun _ => act (.pass 1) >>= fun _ => k) B s V := by
  have made (y) (hy : one.New 0 y) : y ∈ B.made := h.made ▸ all y (one_new.1 hy)
  have rounds (i) (hi : i < one.size) : B.rounds (0, i) ≠ none := by obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; simp [rd]
  have st1 : (B.pass 0 one 0).status 1 0 = .joined := (B.setStatus_status 0 0 .passed 1 0).trans ((if_neg (by decide)).trans h.status)
  have st0 : (B.pass 0 one 0).status 0 0 = .passed := (B.setStatus_status 0 0 .passed 0 0).trans (if_pos ⟨rfl, rfl⟩)
  refine Can.quiet ((step_act h.req _).trans (if_pos ⟨h.status', h.on, h.spoiled, made, rounds⟩)) ?_
  refine Can.quiet ((step_act (B := B.pass 0 one 0) h.req (.pass 1)).trans (if_pos ⟨st1, all_honest.2 ⟨by simp [st0], by simp [st1]⟩, h.spoiled, made, rounds⟩)) (go _ ?_)
  have ne : (0 : Fin 25) ≠ 1 := by decide
  have other (B : Book line crew) : (B.pass 0 one 1).phase 0 = B.phase 0 ∧ (B.pass 0 one 1).kept 0 = B.kept 0 := by
    simp only [Book.pass, update_of_ne ne, and_self]
  exact ⟨h.req, h.sent, h.signed, all_honest.2 ⟨(other _).1 ▸ (pass_ready B 0).1, (pass_ready _ 1).1⟩,
    all_honest.2 ⟨fun y hy => (other _).2 ▸ (pass_ready B 0).2 y hy, (pass_ready _ 1).2⟩, rd, h.tops, h.opens, c, sc, dr⟩
theorem can_block (b : line.Slot) (c : Core line) {k : Option Unit → Calling line crew α} (h : Early B M) (new : Item.block (first, b) ∉ M)
    (go : ∀ B', Early B' (insert (.block (first, b)) M) →
      Can Q g key Φ (k (some ())) B' (s.note (.block (first, b) ()) ()) { V with cores := update V.cores (first, b) c }) :
    Can Q g key Φ (act (.block 0 b ()) >>= k) B s V := by
  refine Can.asks ((step_act h.req _).trans (if_pos ⟨h.on, one_new.2 (.inr ⟨b, rfl⟩), h.made ▸ new⟩)) (by simp)
    ((PMF.mem_support_map_iff _ _ _).2 ⟨c, ?_, rfl⟩) (go _ { h with made := congrArg (insert (Item.block (first, b))) h.made })
  simp only [newCore, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨c.xi, PMF.mem_support_uniformOfFintype _, c.coins, PMF.mem_support_uniformOfFintype _, rfl⟩

/-- Each draw with masks in range is that of some run of the batch. -/
theorem batch_reaches (hQ : 0 < Q) {U : Vec 5 ℤ} (hU : nine.Others 7 U) {ν : Known line} (hν : ν.Valid nine) (x : Draw line)
    (hm : x.masks ∈ nine.masks.support) : let a : Arc line := ⟨(), U, arcOf x.items.1 () U⟩
    Can Q g key (fun o => Ready key ⟨(), a, fun _ => (), ν, x.term key.1.2 0 + shift nine key.1.2 a ν⟩ x o.2) (batch U ν) {} {} {} := by
  intro a
  refine Can.quiet rfl ?_
  refine Can.quiet ((step_act rfl _).trans (if_pos ⟨by decide, rfl, fun i i' y a b => (one_names.1 a).1.trans (one_names.1 b).1.symm,
    fun y c => absurd c (one_carries y)⟩)) ?_
  refine Can.quiet ((step_act rfl _).trans (if_pos ⟨by decide, rfl, fun i i' y a b => (one_names.1 a).1.trans (one_names.1 b).1.symm,
    fun y c => absurd c (one_carries y)⟩)) ?_
  generalize hB : Book.setStatus .. = B
  have h : Early B ∅ := by subst hB; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, id, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  refine Can.asks ((step_act h.req _).trans (if_pos ⟨h.on, one_new.2 (.inl rfl), by simp [h.made]⟩)) (by simp)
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
    · fin_cases b <;> simp [items, Plan.block]
  generalize hs : Seen.note .. = s
  generalize hV : Vault.mk .. = V
  have c : V.copies first = none := hV ▸ rfl
  have it : V.items items = x.items := by
    subst hV
    refine Prod.ext (by simp only [Vault.items, items, update_self]) (funext fun b => ?_)
    fin_cases b <;> simp [Vault.items, items, Plan.block]
  refine Can.asks ((step_act h.req _).trans (if_pos ⟨h.on, h.spoiled, Nat.one_pos, h.entered, h.tries ▸ hQ,
    fun y hy => h.made ▸ all y (one_names.1 hy).2⟩)) (by simp) (z := (x.term key.1.2 0, V.keep first x)) ?_ ?_
  · refine (PMF.mem_support_map_iff _ _ _).2 ⟨x, ?_, rfl⟩
    simp only [onItems, one_plan, it, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨x.masks, hm, x.dither, PMF.mem_support_uniformOfFintype _, rfl⟩
  have draw : (s.note (.enter first items) (x.term key.1.2 0)).draw (V.keep first x) first = x := by
    simp only [Seen.draw, Vault.keep, c, Seen.note, update_self, Option.getD_none]
    exact congrArg (Draw.mk · x.masks x.dither) it
  have hold : (s.note (.enter first items) (x.term key.1.2 0)).holder first = first := Seen.holder_eq (if_pos (.inl rfl))
  simp only [Option.elim_some, one_plan]
  refine Can.asks (y := .arc first () U) ((step_act (by exact h.req) (.arc 0 () U)).trans
    (if_pos ⟨by simp, by simp [h.shown], h.arcs, hU⟩)) (by simp) (z := (a.g, V.keep first x)) ?_ ?_
  · rw [truly, direct_arc, hold, if_pos (show (V.keep first x).copies first = none from c), draw]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  simp only [Option.elim_some]
  generalize hB' : Book.mk .. = B'
  obtain ⟨r, e1, e2, e3⟩ : Running B' _ ∧ B'.entered first = some (x.term key.1.2 0) ∧ B'.arcs (one.plan 0 0).nonce = some a ∧
      B'.rounds first = none := by subst hB'; exact ⟨{ h.toRunning with }, by simp, by simp [a], h.rounds⟩
  refine Can.quiet ((step_act r.req _).trans (by simp only [Book.act, e1, e2]; exact if_pos ⟨e3, hν⟩)) ?_
  refine can_passes { r with } all (by simp only [update_self]; rfl) c ?_ draw fun B' h' => Can.of_net (Net.pure h')
  simp only [Seen.scene, Seen.note, Seen.mark, items, update_self, Option.getD_some]
  rfl
end NunatakCores.Plain.Witness
