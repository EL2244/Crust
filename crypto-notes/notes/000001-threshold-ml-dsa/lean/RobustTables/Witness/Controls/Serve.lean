import RobustTables.Witness.Controls.Late

/-! # Controls: one signer serves a list, and a body opens -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Witness (Same Steady)
open MoulinTables.Wire.Witness.Controls (oracles release sentBy Fits named drawn step_early values_same clear_one clear_eq fixed_sendBy sendBy_id
  named_true seeds_open response_opens released_iff chain_eq responseAt seedsAt noReject)
variable {p : Profile} {X : Firm p} {β : Type}

/-- The message of a later request. -/
abbrev Mail (X : Firm p) := Terms X.R × (Fin 16 → Vec 5 Fq)
def coinOf : Option (Message X.R × Tags) → X.R.K × X.R.K | some (⟨.list _, m, _⟩, _) => m | _ => 0
def mailOf : Option (Message X.R × Tags) → Mail X | some (⟨.step _, m⟩, _) => m | _ => 0
def releaseOn (j : p.Party) (l : Listing p) (n : ℕ) (toss : Toss) (D : List Fp) : X.Player (View p × Mail X) := do
  pure (release l toss n D 0, mailOf (← plain (.step j l.coin toss D 0)).2)
def testOn (j : p.Party) (l : Listing p) (n : ℕ) (toss : Toss) : X.Player (View p × Mail X) := do
  let m := mailOf (← plain (.step j l.coin toss [] n)).2
  releaseOn j l n toss ((List.range n).map fun i => m.1.2.1 (.ofNat 16 i))
/-- List, Mask on the first `n` positions and Release, with the values that the messages show. It gives the last view and message. -/
def serveOn (j : p.Party) (l : Listing p) (n : ℕ) : X.Player (View p × Mail X) := do testOn j l n (invFun X.R.enc (coinOf (← plain (.list j l)).2))
/-- The job of a list with `n` masked positions under the challenge `c`. -/
def jobOn (key : Key) (W : Desk X.R) (V : Vault p) (l : Listing p) (n : ℕ) (c : Chal) : Job X.R :=
  ⟨W.setting (List.replicate n c), values key V, V.coins l.coin, 0⟩
/-- Opens the first body with the keys that the message names, and then its lock. It gives the seed and the value under the lock. -/
def openFirst (j : p.Party) (y : View p × Mail X) : X.Player (X.R.K × Vec 5 Fq) := do
  let b : (p.Party → X.R.K) × Vec 5 Fq ← late (.hash (.body y.1 0 j (named {j} y.2.1 j))); let k := y.2.1.2.2.2 0 j - b.1 j
  let lock : Vec 5 Fq ← late (.hash (.lock y.1 0 j k))
  pure (k, y.2.2 0 - b.2 - lock)

/-- What the three calls leave. -/
structure Served (G : Fix X) (key : Key) (j : p.Party) (l : Listing p) (n : ℕ) (c : Chal) (F : X.Front) (W : X.Held) (V : Vault p)
    (y : View p × Mail X) (s : X.State) : Prop where
  front : s.1 = F
  same : Same V s.2.2
  desk : s.2.1.desk.named = W.desk.named ∧ s.2.1.desk.book.key = W.desk.book.key ∧ s.2.1.desk.book.took = W.desk.book.took
  view : ∃ D, y.1 = release l (V.coins l.coin) n D 0
  true : ∀ i < n, reported y.1 i = (jobOn key W.desk V l n c).number y.1 i
  message : y.2 = sentBy id G.table ∅ ∅ (jobOn key W.desk V l n c) y.1 j
  list : s.2.1.desk.book.lists j = update (W.desk.book.lists j) l.coin (some ⟨y.1, List.replicate n c, n⟩)
  seen : s.2.1.seen j = update (W.seen j) l.coin (some ⟨y.1, List.replicate n c, n⟩)
  holds : s.2.1.holds = insert (j, l.coin) W.holds
  answered : s.2.1.answered = W.answered
  marks : s.2.1.desk.book.mark j = fun x => if ∃ z ∈ l.positions.take n, x = .kit z.kit then some (.masked l.coin) else if x = .coin l.coin then some .spent
    else if x ∈ l.items then some (.listed l.coin) else W.desk.book.mark j x

variable {r : Rules X} {Q : ℕ} {G : Fix X} {key : Key} {P : β → X.State → Prop} {F : X.Front} {W : X.Held} {V : Vault p} {j : p.Party} {l : Listing p} {c : Chal}
  {ε : ℝ} {n : ℕ}
theorem fits_on (ok : p.Ok) (hR : X.R.Ok ε) (hf : p.f = 0) (hT : #l.signers = p.T) (nd : l.items.Nodup) {v : View p} (hv : v.list = l)
    (len : (v.steps.map (·.2)).sum ≤ l.positions.length) {D : Desk X.R} : Fits ∅ ∅ (jobOn key D V l n c) v ε :=
  by subst hv; exact ⟨ok, hR, Subset.rfl, hf.symm, ⟨hT, ⟨rfl, fun _ _ => by simp only [jobOn, values]; split_ifs <;> simp⟩, nd, len⟩⟩

theorem on_serve (ok : p.Ok) (hR : X.R.Ok ε) (hf : p.f = 0) (hc : Steady G.H key l.msg c) (hk : W.desk.book.key = some key.pub) (hS : l.signers = {j})
    (hn : 0 < n ∧ n ≤ l.positions.length) (crew : X.Allows (.list j l))
    (h : l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ j ∈ l.signers ∧ l.positions ≠ [] ∧ l.positions.length ≤ 16 ∧ l.items.Nodup ∧
      W.desk.book.mark j (.coin l.coin) = some .free ∧ (∀ y ∈ l.items, W.desk.book.mark j y = some .free) ∧
      ∀ x ∈ l.positions, W.desk.book.took j x.attempt = x.commit) :
    Ends r ∅ ∅ Q G key (Served G key j l n c F W V) (serveOn j l n) (F, W, V) := by
  refine ends_sends (j := j) (n := l.coin) rfl crew fun y hy => ?_
  obtain ⟨a, B, e, b₁, b₂, b₃, b₄⟩ : ∃ a B, y = ((some a, B), V) ∧ B.key = W.desk.book.key ∧ B.took = W.desk.book.took ∧
      B.lists j = update (W.desk.book.lists j) l.coin (some { view := { list := l } }) ∧
      B.mark j = fun y => if y = .coin l.coin then some .spent else if y ∈ l.items then some (.listed l.coin) else W.desk.book.mark j y := by
    simp only [Book.step, hk, Book.act, if_pos h] at hy
    split_ifs at hy
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
      rw [vault, lawWith_call] at hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
      exact ⟨_, _, rfl, by simp [Book.note, Book.send, Book.setMarks, hk]⟩
    · exact ⟨_, _, mem_lawWith_pure.1 hy, by simp [Book.send, Book.setMarks, hk]⟩
  subst e
  refine ⟨.list l, [], rfl, fun u hu => ?_⟩
  have : invFun X.R.enc (coinOf (some (⟨.list l, u.1⟩, u.2))) = V.coins l.coin := by
    rw [(PMF.mem_support_pure_iff _ _).1 (send_base hu)]
    refine (congrArg _ ?_).trans (leftInverse_invFun hR.enc _)
    simp [coinOf, Label.gather, term, streams, hS, Points.weight, Points.fill, Points.phi, values]
  suffices ∀ toss s, toss = V.coins l.coin → Ends r ∅ ∅ Q G key (Served G key j l n c F W V) (testOn j l n toss) (F, { W with
      desk := { W.desk with book := B }, seen := update W.seen j (update (W.seen j) l.coin s), holds := insert (j, l.coin) W.holds }, V) from this _ _ ‹_›
  rintro _ s rfl
  refine ends_sends (j := j) (n := l.coin) rfl trivial fun y hy => ?_
  obtain ⟨s₁, ne, k₁, t₁, l₁, m₁⟩ := step_early (o := { view := { list := l } }) (b₁.trans hk) (by simp [b₃]) rfl hc (by simpa using hn.symm) y hy
  obtain ⟨⟨r₁, B₁⟩, V₁⟩ := y
  obtain ⟨r₁, rfl⟩ := Option.ne_none_iff_exists'.1 ne
  dsimp only at s₁ k₁ t₁ l₁ m₁
  simp only [if_true, List.nil_append, List.length_nil, b₃, update_idem, List.drop_zero] at l₁ m₁
  refine ⟨.step ⟨l, V.coins l.coin, [([], n)]⟩, List.replicate n c, by simp [Desk.note, l₁], fun u hu => ?_⟩
  have set (B' : Book p) (e : B'.key = W.desk.book.key) (ch) : Desk.setting { W.desk with book := B' } ch = W.desk.setting ch := by simp [Desk.setting, Desk.at', e]
  replace hu := send_base hu
  rw [set _ (k₁.trans b₁), values_same s₁] at hu
  replace hu : u.1 = sentBy id G.table ∅ ∅ (jobOn key W.desk V l n c) ⟨l, V.coins l.coin, [([], n)]⟩ j :=
    (PMF.mem_support_pure_iff _ _).1 (fixed_sendBy id G.table ∅ ∅ _ _ G.H j ▸ hu)
  suffices ∀ (D : List Fp) s, D.length = n → (∀ i < n, ∀ v : View p, v.list = l → D.getD i 0 = (jobOn key W.desk V l n c).number v i) →
      Ends r ∅ ∅ Q G key (Served G key j l n c F W V) (releaseOn j l n (V.coins l.coin) D) (F, { W with
        desk := { W.desk with book := B₁ }, seen := update W.seen j (update (W.seen j) l.coin s), holds := insert (j, l.coin) W.holds }, V₁) by
    simp only [update_idem, update_self, Set.insert_eq_of_mem (Set.mem_insert _ _)]
    refine this _ _ (by simp) fun i hi v hv => ?_
    have f := fits_on (key := key) (D := W.desk) (V := V) (c := c) (n := n) ok hR hf h.2.1 h.2.2.2.2.2.1 (v := ⟨l, V.coins l.coin, [([], n)]⟩) rfl (by simpa using hn.2)
    have e := congrArg (fun m : Terms X.R => m.2.1 (.ofNat 16 i)) ((clear_one hS _ _).symm.trans (clear_eq (cut := id) (g := G.table) f))
    have v16 : (Fin.ofNat 16 i).val = i := Nat.mod_eq_of_lt (by have := h.2.2.2.2.1; omega)
    have mk : Masked (⟨l, V.coins l.coin, [([], n)]⟩ : View p) i := by simp [Masked, done, hi]
    simp only [Sums.keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_add, Prod.fst_add, Pi.add_apply, Job.total, Notes.total, v16, if_pos mk,
      Pi.zero_apply, add_zero] at e
    rw [Sums.notes_mask _ {} f.ready.2.2.1 (hi.trans_le hn.2)] at e
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    exact (congrArg (fun m : Mail X => m.1.2.1 (.ofNat 16 i)) hu).trans (e.trans (by simp only [Job.number, position, hv]))
  intro D s hD num
  refine ends_sends (j := j) (n := l.coin) rfl trivial fun y hy => ?_
  obtain ⟨s₂, ne, k₂, t₂, l₂, m₂⟩ := step_early (o := ⟨⟨l, V.coins l.coin, [([], n)]⟩, List.replicate n c, 0⟩)
    (k₁.trans (b₁.trans hk)) (by simp [l₁]) rfl hc (by simpa [hD] using hn.symm) y hy
  obtain ⟨⟨r₂, B₂⟩, V₂⟩ := y
  obtain ⟨r₂, rfl⟩ := Option.ne_none_iff_exists'.1 ne
  dsimp only at s₂ k₂ t₂ l₂ m₂
  simp only [l₁, update_idem, List.take_zero, List.not_mem_nil, false_and, exists_false, if_false, List.cons_ne_nil, List.replicate_zero, List.append_nil,
    List.length_replicate, List.cons_append, List.nil_append] at l₂ m₂
  refine ⟨.step (release l (V.coins l.coin) n D 0), List.replicate n c, by simp [Desk.note, l₂, release], fun u hu => ?_⟩
  replace hu := send_base hu
  rw [set _ (k₂.trans (k₁.trans b₁)), values_same (s₁.trans s₂)] at hu
  exact ends_pure ⟨rfl, s₁.trans s₂, ⟨rfl, k₂.trans (k₁.trans b₁), t₂.trans (t₁.trans b₂)⟩, ⟨D, rfl⟩,
    fun i hi => (show _ = D.getD i 0 by simp [reported, release]).trans (num i hi _ rfl),
    (PMF.mem_support_pure_iff _ _).1 (fixed_sendBy id G.table ∅ ∅ _ _ G.H j ▸ hu), l₂, by simp [l₂, release], by simp, rfl, by rw [m₂, m₁, b₄]⟩
theorem passes_iff {v : View p} {i : ℕ} {D : Desk X.R} (hc : i < n) (true : reported v i = (jobOn key D V l n c).number v i) :
    (jobOn key D V l n c).Passes v i ↔ V.Passes key (position v i) c := by
  have e : (jobOn key D V l n c).number v i = statistic key.2 (V.nonces (position v i).attempt) c + (V.kits (position v i).kit).mask := by
    simp only [Job.number, jobOn, Desk.setting, values, statistic, List.getD_replicate _ hc]
    push_cast; simp only [mul_sum, mul_left_comm]
  refine (show (ite _ (1 : X.R.K) 0 = 1) ↔ _ from ite_eq_left_iff.trans (by simp only [zero_ne_one, imp_false, not_not]; rfl)).trans ?_
  rw [true, e]
  simp only [Vault.Passes, Kit.Passes, Row.cells, cellOf, Fin.val_ofNat]
  omega
variable {y : View p × Mail X} {s : X.State}
theorem Served.fits (h : Served G key j l n c F W V y s) (ok : p.Ok) (hR : X.R.Ok ε) (hf : p.f = 0) (hT : p.T = 1) (hS : l.signers = {j}) (nd : l.items.Nodup)
    (hn : n ≤ l.positions.length) : Fits ∅ ∅ (jobOn key W.desk V l n c) y.1 ε := by
  obtain ⟨D, e⟩ := h.view
  exact fits_on ok hR hf (by rw [hS, hT]; rfl) nd (by rw [e]; rfl) (by simpa [e, release] using hn)
/-- The message names the chain of the first body. -/
theorem Served.chain (h : Served G key j l n c F W V y s) (ok : p.Ok) (hR : X.R.Ok ε) (hf : p.f = 0) (hT : p.T = 1) (hS : l.signers = {j}) (nd : l.items.Nodup)
    (hn : 0 < n ∧ n ≤ l.positions.length) : named {j} y.2.1 j = (W.desk.setting (List.replicate n c)).chain ∅ y.1 (drawn G.table y.1) 0 j := by
  have fits := h.fits ok hR hf hT hS nd hn.2
  obtain ⟨v, m⟩ := y
  obtain ⟨D, rfl⟩ : ∃ D, v = _ := h.view
  obtain rfl : m = sentBy id G.table ∅ ∅ (jobOn key W.desk V l n c) (release l (V.coins l.coin) n D 0) j := h.message
  have hS' : (release l (V.coins l.coin) n D 0).list.signers = {j} := hS
  have keys := named_true (cut := id) (g := G.table) fits hn.1 h.true 0 j (by simp [release, hS])
  simp only [show (jobOn key W.desk V l n c).coin = V.coins l.coin from rfl, clear_one hS', hS] at keys
  exact keys
/-- At a pass the first body shows the accept seed and the response. -/
theorem on_open (ok : p.Ok) (hR : X.R.Ok ε) (hf : p.f = 0) (hT : p.T = 1) (hS : l.signers = {j}) (nd : l.items.Nodup) (h : Served G key j l n c F W V y s)
    (hn : 0 < n ∧ n ≤ l.positions.length) (pass : V.Passes key (position y.1 0) c) {f F' W' V'}
    (nx : Ends r ∅ ∅ Q G key P (f (acceptOf G ∅ W.desk (position y.1 0).kit j, answer key V (position y.1 0).attempt c)) (F', W', V')) :
    Ends r ∅ ∅ Q G key P (openFirst j y >>= f) (F', W', V') := by
  have fits := h.fits ok hR hf hT hS nd hn.2
  have key₀ := h.chain ok hR hf hT hS nd hn
  have b : (jobOn key W.desk V l n c).Passes y.1 (0 : Fin 16).val := (passes_iff hn.1 (h.true 0 hn.1)).2 pass
  obtain ⟨v, m⟩ := y
  obtain ⟨D, rfl⟩ : ∃ D, v = _ := h.view
  obtain rfl : m = sentBy id G.table ∅ ∅ (jobOn key W.desk V l n c) (release l (V.coins l.coin) n D 0) j := h.message
  have hS' : (release l (V.coins l.coin) n D 0).list.signers = {j} := hS
  dsimp only at fits key₀ b nx
  have keys : ∀ i ∈ (release l (V.coins l.coin) n D 0).list.signers \ ∅, (fun _ => named {j} (sentBy id G.table ∅ ∅ (jobOn key W.desk V l n c)
      (release l (V.coins l.coin) n D 0) j).1 j) i = id ((jobOn key W.desk V l n c).setting.chain ∅ _ (drawn G.table _) 0 i) := fun i hi => by
    obtain rfl : i = j := by simpa [hS'] using hi
    exact key₀
  have seed := seeds_open fits ((released_iff _).2 hn.1) keys (l := j) (by simp [release, hS])
  have resp (t : Fin (5 * 256)) := response_opens fits ((released_iff _).2 hn.1) keys b (x := t) (t := t) (s := ⟨0, by omega⟩) (by simp [hT, hf])
    (by simp [hT, hf, Nat.mod_one])
  rw [if_pos b] at seed
  simp only [responseAt, seedsAt, clear_one hS', hS', sdiff_empty, sum_singleton, Points.weight, erase_singleton, prod_empty, one_mul, notMem_empty,
    if_false] at seed resp
  simp only [openFirst, bind_assoc, pure_bind]
  refine on_hash (on_hash ?_)
  convert nx using 3
  · exact seed
  · exact funext fun t => (resp t).trans (by simp only [jobOn, Desk.setting, values, answer, modq_scale, Fin.val_zero, List.getD_replicate _ hn.1])

end RobustTables.Witness.Controls
