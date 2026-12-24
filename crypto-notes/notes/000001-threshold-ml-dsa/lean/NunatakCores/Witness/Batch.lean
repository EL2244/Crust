import NunatakCores.Witness.Ends
import NunatakCores.Proof.Reader.Invariant
import NunatakCores.Witness.Attempt
/-! # An honest run: the parties and the batch -/
noncomputable section
namespace NunatakCores.Witness
open Classical Finset Function Common Common.KeyOnly

/-- Three of five sign, and the holders 2 and 4 are corrupt. The signers 0 and 1 are honest. -/
abbrev five : Parties := ⟨5, 2, 3, Unit, fun _ => {0, 1, 2}, {2, 4}, fun _ => 0⟩
theorem five_ok : five.Ok := ⟨by decide, by decide, by decide⟩
/-- Thirteen of 25 sign, and twelve of them are corrupt. -/
abbrev many : Parties := ⟨25, 12, 13, Unit, fun _ => univ.filter (·.val < 13), univ.filter fun j => 0 < j.val ∧ j.val < 13, fun _ => 0⟩
theorem many_ok : many.Ok := ⟨by decide, by decide, by decide⟩
theorem all_honest {P : Fin 5 → Prop} : (∀ l ∈ five.honest (), P l) ↔ P 0 ∧ P 1 := by
  rw [show five.honest () = {0, 1} by decide]; simp

/-- A batch with one attempt on new items. -/
def one : Request row five := ⟨(), [(none, fun _ => none)], []⟩
/-- The attempt and its items. -/
abbrev first : Name := (0, 0)
def items : Plan row := ⟨first, fun _ => first⟩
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

abbrev act (x : Act row five) : Network row five (Option x.Shows) := ask (.act 0 x)
/-- Key generation and the batch. The network names `R` after `g`, and the values for step 4 after the cells. It stops at a void entry. -/
def batch (rest : Vec 5 (ZMod 8)) (R : Vec 5 (ZMod 8) → Vec 6 Fq) (ρ : Vec 6 ℕ → Round row) :
    Network row five (Vec 5 (ZMod 8) × Option (Vec 6 ℕ)) := do
  let _ ← ask .key; let _ ← ask (.propose one)
  let _ ← act (.join 0); let _ ← act (.join 1)
  let g ← act (.nonce 0 () rest)
  let _ ← act (.block 0 0 ()); let _ ← act (.block 0 1 ()); let _ ← act (.block 0 2 ())
  let own ← act (.enter 0 (R (g.getD 0)))
  (own.getD none).elim (pure (g.getD 0, none)) fun own => do
    let _ ← act (.round 0 (ρ own) false)
    let _ ← act (.pass 0); let _ ← act (.pass 1)
    pure (g.getD 0, some own)

variable {Q : ℕ} {g : Bytes → Out} {key : Key} {α : Type} {B : Book row five} {s : Seen row} {V : Vault row}
/-- What does not change after the request. -/
structure Base (key : Key) (B : Book row five) : Prop where
  (key : B.key = some key.pub) (req : B.requests[0]? = some one) (sent : B.sent first = ∅) (signed : B.signed = [])
/-- The book while the batch runs, with the items `M` made. -/
structure Running (key : Key) (B : Book row five) (M : Set (Item row)) : Prop extends Base key B where
  (status : B.status 1 0 = .joined) (status' : B.status 0 0 ≠ .idle) (spoiled : 0 ∉ B.spoiled) (made : B.made = M)
  (tops : B.tops first = fun _ => none) (opens : B.opens first = fun _ _ => none)
theorem Running.on {M} (h : Running key B M) : ∀ j ∈ five.honest one.crew, B.status j 0 ≠ .idle :=
  all_honest.2 ⟨h.status', by simp [h.status]⟩
/-- What a pass gives a signer. -/
theorem pass_ready (j) {ρ} (h : B.rounds first = some (ρ, false)) : (B.pass 0 one j).phase j first = some (.ready, { msg := [] }) ∧
    ∀ y, items.Names y → (B.pass 0 one j).kept j y = some (.bound first) := by
  have whole : 0 < one.size ∧ ¬ (B.rounds (0, 0)).map (·.2) = some true ∧
      ∀ y, one.Names 0 0 y → one.New 0 y ∨ B.kept j y = some (.locked 0) :=
    ⟨Nat.one_pos, by simp [h], fun y hy => .inl (one_new.2 (one_names.1 hy).2)⟩
  refine ⟨?_, fun y hy => ?_⟩ <;> simp only [Book.pass, update_self]
  · exact if_pos ⟨trivial, whole⟩
  · rw [dif_pos ⟨0, whole, one_names.2 ⟨rfl, hy⟩⟩]
    congr 3
    exact (one_names.1 (Exists.choose_spec (p := fun i => _ ∧ one.Names 0 i y) _).2).1

/-- The state after the batch: both signers hold the attempt as ready. -/
structure Ready (key : Key) (ρ : Round row) (B : Book row five) (s : Seen row) (V : Vault row) : Prop extends Base key B where
  phase : ∀ j ∈ five.honest (), B.phase j first = some (.ready, { msg := [] })
  kept : ∀ j ∈ five.honest (), ∀ y, items.Names y → B.kept j y = some (.bound first)
  (rounds : B.rounds first = some (ρ, false)) (tops : B.tops first = fun _ => none) (opens : B.opens first = fun _ _ => none)
  (copies : V.copies first = none) (plan : (s.tries first).plan = items)
/-- What the batch fixes of the attempt. -/
structure Entered (key : Key) (σ : Setting row) (own : Option (Vec 6 ℕ)) (s : Seen row) (V : Vault row) : Prop where
  setting : (s.tries first).setting = σ
  arc : (V.draw s first).items.1.arc () σ.birth.rest = σ.birth.g
  cells : row.cells ((V.draw s first).term key.1.2 σ.R) = own
  masks : Short (V.draw s first).masks

/-- The book before the entry. -/
structure Early (key : Key) (B : Book row five) (M : Set (Item row)) : Prop extends Running key B M where
  (joined : B.status 0 0 = .joined) (entered : B.entered first = none) (rounds : B.rounds first = none) (tries : B.tries = 0)
variable {Φ : α × Book row five → Seen row → Vault row → Prop} {M : Set (Item row)}
theorem net_block (b : row.Slot) {k : Option Unit → Network row five α} (h : Early key B M) (new : Item.block (first, b) ∉ M)
    (go : ∀ c B', Early key B' (insert (.block (first, b)) M) →
      Net Q g key Φ (k (some ())) B' (s.note (.block (first, b) ()) ()) { V with cores := update V.cores (first, b) c }) :
    Net Q g key Φ (act (.block 0 b ()) >>= k) B s V := by
  refine Net.asks h.key h.req (if_pos ⟨h.on, one_new.2 (.inr ⟨b, rfl⟩), h.made ▸ new⟩) (by simp) fun z hz => ?_
  obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  exact go c _ { h with made := congrArg (insert (Item.block (first, b))) h.made }
theorem net_nonce (rest) {k : Option (Vec 5 (ZMod 8)) → Network row five α} (h : Early key B M) (new : Item.nonce first ∉ M)
    (go : ∀ (x : Nonce row) B', Early key B' (insert (.nonce first) M) → Net Q g key Φ (k (some (x.arc () rest))) B'
      (s.note (.nonce first () rest) (x.arc () rest)) { V with nonces := update V.nonces first x }) :
    Net Q g key Φ (act (.nonce 0 () rest) >>= k) B s V := by
  refine Net.asks h.key h.req (if_pos ⟨h.on, one_new.2 (.inl rfl), h.made ▸ new⟩) (by simp) fun z hz => ?_
  obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  exact go c _ { h with made := congrArg (insert (Item.nonce first)) h.made }
theorem net_enter (hQ : 0 < Q) (R) {k : Option (Option (Vec 6 ℕ)) → Network row five α} (h : Early key B M) (all : ∀ y, items.Names y → y ∈ M)
    {rest γ} (c : V.copies first = none) (birth : s.births first = ⟨(), rest, γ⟩) (arc : (V.nonces first).arc () rest = γ)
    (go : ∀ own B' s' V', Running key B' M → B'.status 0 0 = .joined → B'.rounds first = none → B'.entered first = some own.isNone →
      Entered key ⟨⟨(), rest, γ⟩, fun _ => (), R⟩ own s' V' → V'.copies first = none → (s'.tries first).plan = items →
      Net Q g key Φ (k (some own)) B' s' V') : Net Q g key Φ (act (.enter 0 R) >>= k) B s V := by
  refine Net.asks h.key h.req (if_pos ⟨h.on, h.spoiled, Nat.one_pos, h.entered, h.tries ▸ hQ,
    fun y hy => h.made ▸ all y (one_names.1 hy).2⟩) (by simp) fun z hz => ?_
  rw [truly, direct_enter] at hz
  obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  simp only [onItems, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hd
  obtain ⟨m, hm, u', -, rfl⟩ := hd
  have draw (own) : (V.keep first ⟨V.items items, m, u'⟩).draw (s.note (.enter first items R) own) first = ⟨V.items items, m, u'⟩ := by
    simp only [Vault.draw, Vault.keep, c, Seen.note, update_self, Option.getD_none, Vault.items]
  refine go _ _ _ _ { h.toRunning with } h.joined h.rounds (by simp only [Option.elim_some, update_self]) ⟨?_, ?_, ?_, ?_⟩ c ?_
  · simp only [one_plan, Seen.note, update_self, Seen.setting, items, birth]
  · rw [one_plan, draw]; exact arc
  · rw [one_plan, draw]; simp only [Seen.setting]
  · rw [one_plan, draw]; exact Stock.key_short hm
  · simp only [one_plan, Seen.note, update_self]
theorem net_passes {ρ} {k : Network row five α} (h : Running key B M) (all : ∀ y, items.Names y → y ∈ M) (st : B.status 0 0 = .joined)
    (rd : B.rounds first = some (ρ, false)) (c : V.copies first = none) (pl : (s.tries first).plan = items)
    (go : ∀ B', Ready key ρ B' s V → Net Q g key Φ k B' s V) :
    Net Q g key Φ (act (.pass 0) >>= fun _ => act (.pass 1) >>= fun _ => k) B s V := by
  have made (y) (hy : one.New 0 y) : y ∈ B.made := h.made ▸ all y (one_new.1 hy)
  have rounds (i) (hi : i < one.size) : B.rounds (0, i) ≠ none := by obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; simp [rd]
  have st1 : (B.pass 0 one 0).status 1 0 = .joined := (B.setStatus_status 0 0 .passed 1 0).trans ((if_neg (by decide)).trans h.status)
  have st0 : (B.pass 0 one 0).status 0 0 = .passed := (B.setStatus_status 0 0 .passed 0 0).trans (if_pos ⟨rfl, rfl⟩)
  refine Net.quiet h.key h.req (if_pos ⟨st, h.on, h.spoiled, made, rounds⟩) ?_
  refine Net.quiet h.key h.req (if_pos ⟨st1, all_honest.2 ⟨by simp [st0], by simp [st1]⟩, h.spoiled, made, rounds⟩) (go _ ?_)
  have ne : (0 : Fin 5) ≠ 1 := by decide
  have other (B : Book row five) : (B.pass 0 one 1).phase 0 = B.phase 0 ∧ (B.pass 0 one 1).kept 0 = B.kept 0 := by
    simp only [Book.pass, update_of_ne ne, and_self]
  exact ⟨⟨h.key, h.req, h.sent, h.signed⟩,
    all_honest.2 ⟨(other _).1 ▸ (pass_ready 0 rd).1, (pass_ready (B := B.pass 0 one 0) 1 rd).1⟩,
    all_honest.2 ⟨fun y hy => (other _).2 ▸ (pass_ready 0 rd).2 y hy,
      (pass_ready (B := B.pass 0 one 0) 1 rd).2⟩, rd, h.tops, h.opens, c, pl⟩

theorem batch_ends (hQ : 0 < Q) (rest R ρ) (hρ : ∀ J, row.OnGrid (ρ J).J) : Net Q g key (fun o s V =>
    Entered key ⟨⟨(), rest, o.1.1⟩, fun _ => (), R o.1.1⟩ o.1.2 s V ∧ ∀ own, o.1.2 = some own → Ready key (ρ own) o.2 s V)
    (batch rest R ρ) {} {} {} := by
  refine Net.step (Ends.seq (Ends.vault (x := .key) (by simp) fun r hr => Ends.pure ?_))
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
  refine Net.step (Ends.pure ?_)
  refine Net.quiet rfl rfl (if_pos ⟨by decide, rfl, fun i i' y a b => (one_names.1 a).1.trans (one_names.1 b).1.symm,
    fun y c => absurd c (one_carries y)⟩) ?_
  refine Net.quiet rfl rfl (if_pos ⟨by decide, rfl, fun i i' y a b => (one_names.1 a).1.trans (one_names.1 b).1.symm,
    fun y c => absurd c (one_carries y)⟩) ?_
  refine net_nonce (M := ∅) rest ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, nofun, id, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ id fun x B h => ?_
  refine net_block 0 h (by simp) fun c₀ B h => net_block 1 h (by simp) fun c₁ B h => net_block 2 h (by simp) fun c₂ B h => ?_
  have all (y) (hy : items.Names y) : y ∈ insert (Item.block (first, 2)) (insert (.block (first, 1)) (insert (.block (first, 0))
      (insert (.nonce first) (∅ : Set (Item row))))) := by
    rcases hy with rfl | ⟨b, rfl⟩
    · simp [items]
    · fin_cases b <;> simp [items, Plan.block]
  refine net_enter hQ _ h all (rest := rest) (γ := x.arc () rest) rfl (by simp only [Seen.note, Seen.mark, update_self])
    (by simp only [update_self]) fun own B s V h st rd en e c pl => ?_
  cases own with
  | none => exact Net.pure ⟨e, nofun⟩
  | some own =>
    refine Net.quiet h.key h.req (if_pos ⟨rd, hρ _, .inl en⟩) ?_
    refine net_passes (M := _) (ρ := ρ own) { h with } all st (by simp only [update_self]) c pl fun B' h' => Net.pure ⟨e, ?_⟩
    rintro _ ⟨⟩; exact h'
end NunatakCores.Witness
