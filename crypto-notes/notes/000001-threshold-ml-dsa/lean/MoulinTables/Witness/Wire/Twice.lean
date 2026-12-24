import MoulinTables.Witness.Wire.Alone
import MoulinTables.Witness.Wire.Rings
import MoulinTables.Witness.Steady

/-! # Moves of one signer: items, Commit, showings, and the opening of a body -/
noncomputable section
namespace MoulinTables.Wire.Witness.Controls
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open MoulinTables.Witness (Same Steady made fresh step_act)
variable {p : Profile} {R : Rings p} {β : Type} {cut : Chain R → Chain R} {Q : ℕ} {g : (z : Table R) → z.Val} {H : Bytes → Out} {key : Key}
  {P : β → Desk R × Vault p → Prop} {W : Desk R} {V : Vault p} {j : p.Party} {l : Listing p} {c : Chal} {ε : ℝ}

theorem ends_then {α : Type} {T : α → Desk R × Vault p → Prop} {x : Player R α} {f : α → Player R β} {s} (h : Ends cut ∅ ∅ Q g H key T x s)
    (nx : ∀ a W V, T a (W, V) → Ends cut ∅ ∅ Q g H key P (f a) (W, V)) : Ends cut ∅ ∅ Q g H key P (x >>= f) s := ends_seq fun r hr => nx _ _ _ (h r hr)
theorem early_stays (x : Ask p) (h : Stays x) : lawWith (early H key) (vault x) V = Vault.answer key x V := (lawWith_call ..).trans (if_pos h)
theorem on_nonce {a known f} (h : W.book.key = some key.pub ∧ .attempt a ∉ W.book.made)
    (nx : ∀ r V', V'.kits = V.kits → Ends cut ∅ ∅ Q g H key P (f r) ({ W with book := made (.attempt a) W.book }, V')) :
    Ends cut ∅ ∅ Q g H key P (plain (.nonce a known) >>= f) (W, V) := ends_quiet trivial (fun _ _ => rfl) fun y hy => by
  simp only [step_act h.1, Book.act, if_neg h.2] at hy
  obtain ⟨r, hr, rfl⟩ := mem_lawWith_map.1 hy
  simp only [early_stays (.nonce a known) rfl, Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hr
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hr
  refine nx _ _ ?_; rfl
theorem on_coin {n f} (h : W.book.key = some key.pub ∧ .coin n ∉ W.book.made)
    (nx : ∀ r V', V'.kits = V.kits → Ends cut ∅ ∅ Q g H key P (f r) ({ W with book := made (.coin n) W.book }, V')) :
    Ends cut ∅ ∅ Q g H key P (plain (.coin n) >>= f) (W, V) := ends_quiet trivial (fun _ _ => rfl) fun y hy => by
  simp only [step_act h.1, Book.act, if_neg h.2] at hy
  obtain ⟨r, hr, rfl⟩ := mem_lawWith_map.1 hy
  simp only [early_stays (.coin n) rfl, Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hr
  obtain ⟨_, -, rfl⟩ := hr
  refine nx _ _ ?_; rfl
theorem kit_ends {κ known r} (h : W.book.key = some key.pub ∧ .kit κ ∉ W.book.made) :
    r ∈ (fixed (oracles g H) ((plain (.kit κ known)).serve (hostBy cut ∅ ∅ Q key) (W, V))).support ↔
      ∃ y ∈ (Vault.answer key (.kit κ known) V).support, r = ((some y.1, none), { W with book := made (.kit κ) W.book }, y.2) := by
  rw [plain, act, serve_call]
  refine (mem_quiet (cut := cut) (x := .kit κ known) trivial fun _ _ => rfl).trans ?_
  simp only [step_act h.1, Book.act, if_neg h.2, mem_lawWith_map, early_stays (.kit κ known) rfl]
  exact ⟨fun ⟨_, ⟨y, hy, e⟩, e'⟩ => ⟨y, hy, by rw [e', ← e]; rfl⟩, fun ⟨y, hy, e⟩ => ⟨_, ⟨y, hy, rfl⟩, by rw [e]; rfl⟩⟩
theorem on_hold {y f} (h : W.book.key = some key.pub ∧ j ∈ p.preparers ∧ y ∈ W.book.made ∧ W.book.mark j y = none) (nx : ∀ r N, Ends cut ∅ ∅ Q g H key P (f r)
      ({ W with book := W.book.setMarks j (update (W.book.mark j) y (some (fresh y))), named := N }, V)) :
    Ends cut ∅ ∅ Q g H key P (plain (.hold j y) >>= f) (W, V) := ends_quiet trivial (fun _ _ => rfl) fun r hr => by
  simp only [step_act h.1, Book.act, sdiff_empty, if_pos h.2] at hr
  rw [mem_lawWith_pure.1 hr]
  cases y <;> exact nx _ _
theorem on_take {a f} (h : W.book.key = some key.pub ∧ (j, a) ∈ W.committed ∧ W.book.mark j (.attempt a) = some .waits ∧ a ∈ W.book.committed)
    (nx : ∀ r, Ends cut ∅ ∅ Q g H key P (f r) ({ W with book := { W.book.setMarks j (update (W.book.mark j) (.attempt a) (some .free)) with
      took := update W.book.took j (update (W.book.took j) a 0) } }, V)) :
    Ends cut ∅ ∅ Q g H key P (plain (.take j a 0) >>= f) (W, V) := ends_quiet h.2.1 (fun _ _ => rfl) fun r hr => by
  simp only [step_act h.1, Book.act, if_pos h.2.2] at hr
  rw [mem_lawWith_pure.1 hr]; exact nx _
theorem on_commit {a f} (h : W.book.key = some key.pub ∧ W.Waits j a ∧ .attempt a ∈ W.book.made ∧ a ∉ W.book.committed ∧ W.book.tries < Q ∧
      ((W.at' (some (.attempt a))).split ∅ a).Sums ∅ a) (nx : ∀ r, Ends cut ∅ ∅ Q g H key P (f r)
      ({ W with book := { W.book with committed := insert a W.book.committed, tries := W.book.tries + 1 }, committed := insert (j, a) W.committed }, V)) :
    Ends cut ∅ ∅ Q g H key P (act (.commit j a) >>= f) (W, V) := ends_seq (ends_act fun r hr => by
  simp only [moveBy, move, if_pos h.2.1, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨_, hy, hr⟩ := hr
  rw [fixed_booked, step_act h.1] at hy
  simp only [Book.act, if_pos h.2.2] at hy
  obtain ⟨y, hz, rfl⟩ := mem_lawWith_map.1 hy
  rw [vault, lawWith_call] at hz
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
  simp only [Set.mem_insert_iff, true_or, if_true, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨_, -, _, -, hr⟩ := hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
  exact nx _)
theorem on_show {n i k f} {o : Open p} (h : W.book.key = some key.pub ∧ W.book.lists j n = some o ∧ i < o.sent)
    (hk : k = (W.at' (some (.kit (position o.view i).kit))).accept ∅ (g (.kitKeys (position o.view i).kit)) j)
    (nx : ∀ r, Ends cut ∅ ∅ Q g H key P (f r) ({ W with book := (W.book.leave j n fun y => W.book.mark j y = some (.listed n) ∧
      ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit) }, V)) :
    Ends cut ∅ ∅ Q g H key P (act (.show j n i k) >>= f) (W, V) := ends_seq (ends_act fun r hr => by
  have at' : W.kitAt j n i = some (position o.view i).kit := by simp [Desk.kitAt, h.2.1, h.2.2]
  simp only [moveBy, move, at', Option.elim_some] at hr
  change r ∈ (fixed _ (ite _ _ _)).support at hr
  simp only [if_pos (show k = Named.accept ∅ _ (oracles g H (.inr (.kitKeys _))) j from hk), booked, Book.step, h.1, Book.act, h.2.1, h.2.2, mem_univ, true_or,
    and_self, if_true] at hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact nx _)

/-- Opens the body of position `i` with the keys that the message names, and then its lock. It gives the seed and the response. -/
def openAt (j : p.Party) (r : View p × Sent R) (i : Fin 16) : Player R (R.K × Vec 5 Fq) := do
  let b : (p.Party → R.K) × Vec 5 Fq ← act (.hash (.body r.1 i j (named {j} r.2.1 j))); let k := r.2.1.2.2.2 i j - b.1 j
  let lock : Vec 5 Fq ← act (.hash (.lock r.1 i j k))
  pure (k, r.2.2 i - b.2 - lock)
theorem passes_on {v : View p} {i : ℕ} (hc : i < l.positions.length) (true : reported v i = (jobOn key W V l c).number v i)
    (h : V.Passes key (position v i) c) : (jobOn key W V l c).Passes v i := by
  have e : (jobOn key W V l c).number v i = statistic key.2 (V.nonces (position v i).attempt) c + (V.kits (position v i).kit).mask := by
    simp only [Job.number, jobOn, Desk.setting, values, statistic, List.getD_replicate _ hc]
    push_cast; simp only [mul_sum, mul_left_comm]
  refine if_pos ?_
  rw [true, e]
  simp only [Vault.Passes, Kit.Passes, Row.cells, cellOf, Fin.val_ofNat] at h ⊢
  omega
theorem on_open (ok : p.Ok) (hR : R.Ok ε) (hf : p.f = 0) (hT : p.T = 1) (hS : l.signers = {j}) (nd : l.items.Nodup) {r s s'} {i : Fin 16}
    (h : Served noReject g key j l c W V r s) (hi : i.val < l.positions.length) (pass : V.Passes key (position r.1 i) c) {f}
    (nx : Ends noReject ∅ ∅ Q g H key P (f ((W.at' (some (.kit (position r.1 i).kit))).accept ∅ (g (.kitKeys (position r.1 i).kit)) j,
      (V.nonces (position r.1 i).attempt).mask + scale c (modq key.2.1))) s') : Ends noReject ∅ ∅ Q g H key P (openAt j r i >>= f) s' := by
  obtain ⟨v, m⟩ := r
  obtain ⟨D, rfl⟩ : ∃ D, v = _ := h.view
  obtain rfl : m = sentBy noReject g ∅ ∅ (jobOn key W V l c) (release l (V.coins l.coin) l.positions.length D 0) j := h.message
  have fits := fits_on (key := key) (W := W) (V := V) (c := c) ok hR hf (by rw [hS, hT]; rfl) nd (v := release l (V.coins l.coin) l.positions.length D 0) rfl
    (by simp [release])
  have keys := named_true (cut := noReject) (g := g) fits (by omega) h.true i
  have b := passes_on hi (h.true i hi) pass
  have seed := seeds_open fits ((released_iff _).2 hi) keys (l := j) (by simp [release, hS])
  have resp (t : Fin (5 * 256)) := response_opens fits ((released_iff _).2 hi) keys b (x := t) (t := t) (s := ⟨0, by omega⟩) (by simp [hT, hf]) (by simp [hT, hf, Nat.mod_one])
  have hS' : (release l (V.coins l.coin) l.positions.length D 0).list.signers = {j} := hS
  rw [if_pos b] at seed
  simp only [show (jobOn key W V l c).coin = V.coins l.coin from rfl, responseAt, seedsAt, clear_one hS', hS', hS, sdiff_empty, sum_singleton, Points.weight, erase_singleton, prod_empty, one_mul, notMem_empty,
    if_false] at seed resp
  simp only [openAt, bind_assoc, pure_bind]
  refine ends_hash (ends_hash ?_)
  convert nx using 3
  · exact seed
  · exact funext fun t => (resp t).trans (by simp only [jobOn, Desk.setting, values, List.getD_replicate _ hi])

/-! ## One attempt is released twice -/
open MoulinTables.Witness (few one_ok top_passes sure_kit)
variable {R : Rings (few 0)}
def firstList (msg : Bytes) : Listing (few 0) := ⟨{0}, msg, 0, [⟨0, 0, 0⟩, ⟨1, 0, 1⟩]⟩
def secondList (msg : Bytes) : Listing (few 0) := ⟨{0}, msg, 1, [⟨1, 0, 2⟩]⟩
/-- Two lists on attempt 1, with a showing of the accept seed of position 0 between them. It gives the difference of what opens for this attempt. -/
def lists (msg msg' : Bytes) : Player R (Vec 5 Fq) := do
  let r ← serveOn 0 (firstList msg); let a ← openAt 0 r 0; let b ← openAt 0 r 1
  let _ ← act (.show 0 0 0 a.1)
  let r' ← serveOn 0 (secondList msg'); let b' ← openAt 0 r' 0
  pure (b.2 - b'.2)
def items : Player R Unit := do
  let _ ← plain (.coin 0); let _ ← plain (.coin 1); let _ ← plain (.nonce 0 0); let _ ← plain (.nonce 1 0)
  let _ ← plain (.hold 0 (.coin 0)); let _ ← plain (.hold 0 (.coin 1)); let _ ← plain (.hold 0 (.attempt 0)); let _ ← plain (.hold 0 (.attempt 1))
  let _ ← plain (.hold 0 (.kit 0)); let _ ← plain (.hold 0 (.kit 1)); let _ ← plain (.hold 0 (.kit 2))
  let _ ← act (.commit 0 0); let _ ← act (.commit 0 1); let _ ← plain (.take 0 0 0); let _ ← plain (.take 0 1 0)
/-- The key, three kits, two coins and two attempts with their Commits. -/
def stockUp : Player R Unit := do
  let _ ← plain .key; let _ ← plain (.kit 0 0); let _ ← plain (.kit 1 0); let _ ← plain (.kit 2 0)
  items
/-- The three tests pass on true values. -/
def Pass (key : Key) (V : Vault (few 0)) (c c' : Chal) : Prop := V.Passes key ⟨0, 0, 0⟩ c ∧ V.Passes key ⟨1, 0, 1⟩ c ∧ V.Passes key ⟨1, 0, 2⟩ c'
variable {msg msg' : Bytes} {c' : Chal} {W : Desk R} {V : Vault (few 0)} {g : (z : Table R) → z.Val}
  {cut : Chain R → Chain R}

theorem lists_show (hR : R.Ok ε) (hc : Steady H key msg c) (hc' : Steady H key msg' c') (pass : Pass key V c c') (hk : W.book.key = some key.pub)
    (free : ∀ y ∈ [Item.coin 0, .coin 1, .attempt 0, .attempt 1, .kit 0, .kit 1, .kit 2], W.book.mark 0 y = some .free) (took : ∀ a, W.book.took 0 a = 0) :
    Ends noReject ∅ ∅ 2 g H key (fun z _ => z = modq (scale c key.2.1) - modq (scale c' key.2.1)) (lists msg msg') (W, V) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at free
  have nd : (firstList msg).items.Nodup := by simp [firstList, Listing.items]
  unfold lists
  refine ends_then (on_serve (l := firstList msg) one_ok hR rfl hc hk rfl (by simp [firstList, Listing.items, free, took])) fun r W₁ V₁ s => ?_
  obtain ⟨D, hv⟩ := s.view; obtain ⟨chals, hl⟩ := s.list
  have p0 : position r.1 (0 : Fin 16).val = ⟨0, 0, 0⟩ := by rw [hv]; rfl
  have p1 : position r.1 (1 : Fin 16).val = ⟨1, 0, 1⟩ := by rw [hv]; rfl
  refine on_open one_ok hR rfl rfl rfl nd s (by simp [firstList]) (by rw [p0]; exact pass.1) ?_
  refine on_open one_ok hR rfl rfl rfl nd s (by simp [firstList]) (by rw [p1]; exact pass.2.1) ?_
  have named : W₁.named = W.named := s.desk.1
  have kept : W₁.book.lists 0 0 = some ⟨r.1, chals, 2⟩ := (congrFun hl 0).trans (update_self ..)
  refine on_show ⟨s.desk.2.1.trans hk, kept, two_pos⟩ (by simp only [Desk.at', named, Fin.val_zero]) fun _ => ?_
  have m : W₁.book.mark 0 = _ := s.marks
  have t : W₁.book.took = _ := s.desk.2.2
  refine ends_then (on_serve (l := secondList msg') one_ok hR rfl hc' (s.desk.2.1.trans hk) rfl (by
    simp [secondList, firstList, Listing.items, Book.leave, Book.setMarks, Book.In, m, t, free, took, hv, release])) fun r' W₂ V₂ s' => ?_
  obtain ⟨D', hv'⟩ := s'.view
  have q0 : position r'.1 (0 : Fin 16).val = ⟨1, 0, 2⟩ := by rw [hv']; rfl
  have same : Same V V₁ := s.same
  refine on_open one_ok hR rfl rfl rfl (by simp [secondList, Listing.items]) s' (by simp [secondList])
    (by rw [q0]; simpa only [Vault.Passes, same.1, same.2.1] using pass.2.2) (ends_pure ?_)
  simp only [p1, q0, same.1, add_sub_add_left_eq_sub, modq_scale]
/-- All items are free at the signer. -/
def Stocked (key : Key) (W : Desk R) : Prop := W.book.key = some key.pub ∧
  (∀ y ∈ [Item.coin 0, .coin 1, .attempt 0, .attempt 1, .kit 0, .kit 1, .kit 2], W.book.mark 0 y = some .free) ∧ ∀ a, W.book.took 0 a = 0
abbrev withKits (key : Key) : Desk R := { book := made (.kit 2) (made (.kit 1) (made (.kit 0) { key := some key.pub, keyed := True })) }
theorem sums_one (hR : R.Ok ε) (m : Named R) (a : Name) : (m.split ∅ a).Sums ∅ a := by
  have u : (univ : Finset (few 0).Party) = {0} := by decide
  exact ⟨fun i => by simp [Named.split, u, Points.weight, Points.phi, hR.linear.2.1], fun i => by simp [Named.split, u, Points.weight, Points.phi, hR.linear.2.2.2]⟩
theorem items_end (hR : R.Ok ε) : Ends cut ∅ ∅ 2 g H key (fun _ s => Stocked key s.1 ∧ s.2.kits = V.kits) items (withKits key, V) := by
  unfold items
  refine on_coin (by simp [made]) fun _ _ k₁ => on_coin (by simp [made]) fun _ _ k₂ => on_nonce (by simp [made]) fun _ _ k₃ =>
    on_nonce (by simp [made]) fun _ _ k₄ => ?_
  iterate 7 refine on_hold (by simp [made, Book.setMarks]) fun _ _ => ?_
  iterate 2 refine on_commit (by simp [made, Book.setMarks, Desk.Waits, fresh, sums_one hR]) fun _ => ?_
  iterate 2 refine on_take (by simp [made, Book.setMarks, fresh]) fun _ => ?_
  exact ends_pure ⟨by simp [Stocked, made, Book.setMarks, fresh], k₄.trans (k₃.trans (k₂.trans k₁))⟩
theorem key_ends (hk : KeyTest key.2) {r} : r ∈ (fixed (oracles g H) ((plain .key).serve (hostBy cut ∅ ∅ 2 key) (({} : Desk R), V))).support ↔
    r = ((some key.pub, none), { book := { key := some key.pub, keyed := True } }, V) := by
  rw [plain, act, serve_call]
  refine (mem_quiet (cut := cut) (x := .key) trivial fun _ _ => rfl).trans ?_
  simp only [Book.step, if_neg id, mem_lawWith_map, early_stays .key rfl, Vault.answer, if_pos hk, pure, PMF.mem_support_pure_iff, exists_eq_left, exists_eq_left']
  rfl

/-- **Played with no reject seed in the chains.** One holder signs alone, and two messages have the challenges `c` and `c'`. After each run of `stockUp` whose three
tests pass, each run of `lists` gives `c s₁ - c' s₁`. Some run of `stockUp` has all three pass. With no cut the moves are those of the game. -/
theorem reject_played (hR : R.Ok ε) (hk : KeyTest key.2) (hc : Steady H key msg c) (hc' : Steady H key msg' c') :
    let run := fixed (oracles g H) (played noReject ∅ ∅ 2 key stockUp)
    (few 0).Ok ∧ moveBy (R := R) id ∅ ∅ 2 key = move ∅ ∅ 2 key ∧ (∀ s ∈ run.support, Pass key s.2.2 c c' →
      ∀ r ∈ (fixed (oracles g H) ((lists msg msg').serve (hostBy noReject ∅ ∅ 2 key) s.2)).support, r.1 = modq (scale c key.2.1) - modq (scale c' key.2.1)) ∧
    ∃ s ∈ run.support, Pass key s.2.2 c c' := by
  refine ⟨one_ok, moveBy_id .., fun s hs pass => ?_, ?_⟩
  · have : Ends noReject ∅ ∅ 2 g H key (fun _ s => Stocked key s.1) stockUp ({}, {}) := by
      refine ends_seq fun r hr => ?_
      rw [(key_ends hk).1 hr]
      iterate 3
        refine ends_seq fun r hr => ?_
        obtain ⟨_, -, rfl⟩ := (kit_ends (by simp [made])).1 hr
      exact fun r hr => (items_end hR r hr).1
    exact lists_show hR hc hc' pass (this s hs).1 (this s hs).2.1 (this s hs).2.2
  · obtain ⟨y₀, h₀, -, K₀, e₀, t₀⟩ := sure_kit key 0 0 ({} : Vault (few 0))
    obtain ⟨y₁, h₁, -, K₁, e₁, t₁⟩ := sure_kit key 1 0 y₀.2
    obtain ⟨y₂, h₂, -, K₂, e₂, t₂⟩ := sure_kit key 2 0 y₁.2
    obtain ⟨s, hs⟩ := (fixed (oracles g H) (items.serve (hostBy noReject ∅ ∅ 2 key) (withKits key, y₂.2))).support_nonempty
    refine ⟨s, mem_seq.2 ⟨_, (key_ends hk).2 rfl, mem_seq.2 ⟨_, (kit_ends (by simp)).2 ⟨y₀, h₀, rfl⟩, mem_seq.2 ⟨_, (kit_ends (by simp [made])).2 ⟨y₁, h₁, rfl⟩,
      mem_seq.2 ⟨_, (kit_ends (by simp [made])).2 ⟨y₂, h₂, rfl⟩, hs⟩⟩⟩⟩, ?_⟩
    have k : s.2.2.kits = _ := (items_end hR s hs).2
    exact ⟨top_passes (by simp [k, e₂, e₁, e₀, t₀]) _, top_passes (by simp [k, e₂, e₁, t₁]) _, top_passes (by simp [k, e₂, t₂]) _⟩
/-- The premises of `reject_played` hold with a stock key, and the value that shows is not zero. -/
theorem played_met : ∃ (R : Rings (few 0)) (H : Bytes → Out) (key : Key) (m m' : Bytes) (c c' : Chal), R.Ok (MoulinCores.bits 256) ∧ key.2 ∈ Stock.key.support ∧
    KeyTest key.2 ∧ Steady H key m c ∧ Steady H key m' c' ∧ modq (scale c key.2.1) - modq (scale c' key.2.1) ≠ 0 :=
  let ⟨R, hR, _⟩ := rings_exist (few 0) 8 256 0 (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  let ⟨H, key, m, m', _, c, a, b, _, _, _, d, e, _, f⟩ := MoulinTables.Witness.steady_met
  ⟨R, H, key, m, m', c, -c, hR, a, b, d, e, f⟩

end MoulinTables.Wire.Witness.Controls
