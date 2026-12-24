import Refine.MoulinHelpedSealed.Proof.ValuesAlike
/-! # The deposit at fixed tables: its pad, its term and its bytes -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open MoulinHelped.Sessions (pairOf Mac)
open Refine.Helped (Tables Here Sound)
open Refine.Helped.Short (afterDeposit depositContext termField GuardIs)
open Moulin.Engine (nth)
variable {G : Setup} {V : Type} {H : Here G} {o o' keep : OutputShares} {p : ReadyBatch} {t : MoulinHelped.Task G} {i : Party G}

theorem OffPad.products (h : OffPad o o') : depositProducts t p o = depositProducts t p o' := by
  unfold depositProducts attemptProducts macTimes macOf imaged authenticated
  simp only [h .macKeys nofun, h .key nofun, fun τ => h (.cross τ) nofun, fun τ => h (.nonce τ) nofun, fun τ => h (.noise τ) nofun]
theorem OffPad.update (h : OffPad o o') (x : Output) (y : Vals) : OffPad (update o x y) (update o' x y) := fun z hz => by
  by_cases e : z = x
  · subst e; simp
  · rw [update_of_ne e, update_of_ne e, h z hz]
theorem off_pad (o : OutputShares) (y : Vals) : OffPad (update o .pad y) o := fun _ hz => update_of_ne hz ..
theorem OffPad.symm (h : OffPad o o') : OffPad o' o := fun x hx => (h x hx).symm
theorem OffPad.trans {o''} (h : OffPad o o') (h' : OffPad o' o'') : OffPad o o'' := fun x hx => (h x hx).trans (h' x hx)
theorem OffPad.share (h : OffPad o o') (y : Vals) : depositShare t i p (Function.update o .pad y) = depositShare t i p (Function.update o' .pad y) := by
  rw [depositShare, depositShare, ((off_pad o y).trans (h.trans (off_pad o' y).symm)).products, update_self, update_self]
theorem OffPad.additive (h : OffPad o o') : OffPad (additiveShares t i o) (additiveShares t i o') := fun x hx => by
  simp only [additiveShares, h x hx]
theorem OffPad.loaded (h : OffPad o o') {role b} (r : Refine.Helped.Sign.Loaded role b H o p) : Refine.Helped.Sign.Loaded role b H o' p :=
  have k : o .key = o' .key := h _ nofun
  ⟨r.ch, r.task, r.past, r.keyed, r.key, r.table, r.params, r.difference, k ▸ r.gram, k ▸ r.s1⟩
theorem OffPad.readyAs (h : OffPad o o') {role pub b} (r : Refine.Helped.Sign.ReadyAs role pub b H o p) : Refine.Helped.Sign.ReadyAs role pub b H o' p := by
  refine ⟨h.loaded r.toLoaded, r.count, r.beyond, fun τ u => ?_⟩
  have := r.attempts τ u
  generalize b.attempts.val[τ] = x, p.image τ = y at this
  cases this with
  | none => exact .none
  | some a =>
    have g : Refine.Helped.Gate.gateOf τ o = Refine.Helped.Gate.gateOf τ o' := by
      funext n; simp only [Refine.Helped.Gate.gateOf, h (.nonce τ) nofun, h (.cross τ) nofun]
    exact .some ⟨a.image, a.shared, g ▸ a.statistic, h (.noise τ) nofun ▸ a.coin, h (.nonce τ) nofun ▸ a.mask⟩
theorem OffPad.guard (h : OffPad o o') : GuardIs t o = GuardIs t o' := by
  funext τ g
  have a : macOf t τ o = macOf t τ o' := by rw [macOf, macOf, h .macKeys nofun]
  have b : depositOf t τ o = depositOf t τ o' := by rw [depositOf, depositOf, h .part nofun]
  exact propext ⟨fun u => ⟨a ▸ u.random, b ▸ u.term⟩, fun u => ⟨a ▸ u.random, b ▸ u.term⟩⟩
/-- A batch after its deposit does not read the output pad. -/
theorem OffPad.short (h : OffPad o o') {b} (r : Refine.Helped.Short.Ready b H o p) : Refine.Helped.Short.Ready b H o' p := by
  obtain ⟨pub, r, k⟩ := r
  have a : OffPad (additiveShares H.l.task H.l.party o) (additiveShares H.l.task H.l.party o') := h.additive
  refine ⟨pub, ⟨h.readyAs r.batch, r.live, a.guard ▸ r.guards, r.extra⟩, ?_⟩
  split_ifs at k ⊢ with m
  · refine ⟨⟨h.loaded k.1.toLoaded, k.1.signers, k.1.some, k.1.kind, fun x hx => ?_, a .macKeys nofun ▸ k.1.keys, a .part nofun ▸ k.1.products, k.1.lives⟩, k.2⟩
    simp only [additiveShares, if_neg hx, Refine.Helped.Short.weightAs, reduceCtorEq, if_false]
  · exact k
/-- The points after the deposit, where the pad on the identifier is the one that the points hold. -/
theorem after_part {X : Tables} {z} (h : Refine.Helped.Short.Batched X z H keep p) : OffPad (afterDeposit X H keep p)
    (update keep .part (depositShare H.l.task H.l.party p (update keep .pad (H.padsOnAt X H.l.task.parties (depositContext X H p))))) := by
  obtain ⟨pub, hb⟩ := h.ready
  have ex : keep .pad + (H.padsOnAt X H.l.task.parties (depositContext X H p) - H.padsOnAt X H.l.task.parties H.l.sid) =
      H.padsOnAt X H.l.task.parties (depositContext X H p) := by
    rw [h.pad, Refine.Helped.Short.pad_rid (H := H) hb.ch.group.sound h.named hb.toLoaded.old, add_sub_cancel]
  simp only [afterDeposit, ex]
  exact (off_pad keep _).update _ _
theorem slotted_length (d : ℕ → Moulin.Fp) : (slotted d).length = 15488 := by rw [slotted, Byte.pack_length]; rfl
/-- The bytes of the last message of a batch. -/
theorem deposit_code {N : Setting G V} {key} (hb : Refine.Helped.Prep.IsBatch t key) (sd : Sound t) {past : List (Broadcast G)}
    (hn : past.length + 1 = 19 + if t.slots = 0 then 0 else 1) (y : Inner G) : let u := t.afterCommit
    List.ofFn (N.wire.code t i past y) = (if i ∈ u.partyList.filter (· ∉ u.signers) then
      MoulinHelped.pack [(false, 512 + 2788 * u.attempts), (true, (8 + 8 * #u.signers) * u.attempts)] y.1.sum else []) ∧
    48 + (List.ofFn (N.wire.code t i past y)).length ≤ 2 ^ 25 := by
  intro u
  refine ⟨?_, by rw [List.length_ofFn]; exact N.wire.fits ..⟩
  obtain ⟨S, K, T, et⟩ := hb.after sd
  have af := Refine.Helped.Prep.after_facts hb
  have lk : (linkAt t (past.length + 1) i).task = u ∧ (linkAt t (past.length + 1) i).n = 19 := by
    simp only [linkAt]
    by_cases z : t.slots = 0
    · rw [if_pos z] at hn; simp only [z, ne_eq, not_true_eq_false, false_and, if_false]; exact ⟨(af.2.2.2.2 z).symm, hn⟩
    · rw [if_neg z] at hn; rw [if_pos ⟨z, by omega⟩, if_pos ⟨z, by omega⟩]; exact ⟨rfl, by omega⟩
  have fl : (linkAt t (past.length + 1) i).fields = [termField u] := by
    rw [Link.fields, if_pos (show (linkAt t (past.length + 1) i).attempts = 0 from rfl), lk.1, lk.2, show u = _ from et]; rfl
  have bd (b : Message G) (s tags) : body (linkAt t (past.length + 1) i) b s tags = if i ∈ u.partyList.filter (· ∉ u.signers) then
      MoulinHelped.pack [(false, 512 + 2788 * u.attempts), (true, (8 + 8 * #u.signers) * u.attempts)] b.sum else [] := by
    rw [body, fl, lk.1, show (linkAt t (past.length + 1) i).party = i from rfl]
    by_cases m : i ∈ u.partyList.filter (· ∉ u.signers)
    · rw [if_pos m, List.filter_cons_of_pos (by exact decide_eq_true m)]
      exact (List.append_nil _).trans (if_pos (by rw [show u = _ from et]; rfl))
    · rw [if_neg m, List.filter_cons_of_neg (by exact fun c => m (of_decide_eq_true c))]; rfl
  have h32 : u.attempts ≤ 32 := af.2.1 ▸ (hb.attempts sd).2
  have kl : #u.signers ≤ 128 := by have := Task.keepers_le sd.after.setup sd.after.task; have := sd.after.olds_le; omega
  have n2 : (8 + 8 * #u.signers) * u.attempts ≤ 1032 * 32 := Nat.mul_le_mul (by omega) h32
  have e : N.wire.size t i past = (body (linkAt t (past.length + 1) i) y.1 ((List.finRange 64).flatMap fun c => (y.2.1 c).elim [] List.ofFn) y.2.2).length := by
    show min _ _ = _
    rw [bd, bd]
    split
    · rw [Byte.pack_length, Byte.pack_length]
      refine min_eq_left ?_
      simp only [Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, if_false, if_true]
      omega
    · rfl
  rw [← bd y.1 ((List.finRange 64).flatMap fun c => (y.2.1 c).elim [] List.ofFn) y.2.2]
  refine List.ext_getElem (by rw [List.length_ofFn, e]) fun k h1 h2 => ?_
  rw [List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ h2
namespace Fixed
variable {F : Fixed G V}
theorem context_eq {rid : Dig} (sid : H.l.sid = List.ofFn rid) :
    List.ofFn (F.point (.hash (.deposit rid (slotted p.maskedKey)))) = depositContext F.X H p := by
  rw [point_deposit (by rw [slotted_length]; decide), depositContext, sid]; rfl
/-- The deposit of a ready batch. -/
theorem deposit_ready {a : Proc G} {c : Sessions.Phase G} (e : a.memory.phases 0 = some c) (r : c.result = some (some p)) :
    F.runs (a.deposit F.i F.D) = let v := F.point (.hash (.deposit a.rid (slotted p.maskedKey)))
    let term := depositShare c.transcript.task F.i p (update c.own .pad (F.padOn v a.t.holders))
    some (.sealed (F.asks (.close .view a.th (taggers a.t a.depth) true (a.bytes F.i F.D (if F.i ∈ a.t.signers then {} else { sum := term }) 0 0))),
      { a with memory.phases := update a.memory.phases 0 (some { c with own := update c.own .part term }) }) := by
  have : pool a.memory = some (c, p) := by simp [pool, e, r]
  simp only [Proc.deposit, this, runs_bind, runs_pure, runs_want]
  rw [asks_deposit, asks_hash, Hashed.raw]
end Fixed
end Refine.MoulinHelpedSealed
