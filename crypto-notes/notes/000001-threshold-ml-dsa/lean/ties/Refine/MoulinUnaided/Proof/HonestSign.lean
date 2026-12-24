import Refine.MoulinUnaided.Proof.HonestKeys
import Refine.MoulinUnaided.Proof.HonestZero
/-! # An honest request ends with the coordinator's signatures -/
noncomputable section
namespace Refine.MoulinUnaided.Wire.Run
open Common _root_.Moulin _root_.MoulinUnaided Classical
variable {O : Calls} {ps : Parties}

theorem sent_values {n j} (h : j ∈ ps.places .signers) : [Field.values n].flatMap (·.sent ps j) = [.mod P n] := by
  simp [Field.sent, Field.values, Field.entryOf, h]
theorem message_values {ch : Chan} (h : ch.place ∈ ch.parties.places .signers) (n y) : ch.message O ⟨[.values n], [y]⟩ = y := by
  simp [Chan.message, Field.values, h]
theorem fine_values {n} (h : n ≤ 2 ^ 28) : (Field.values n).Fine ps :=
  ⟨by simp [Field.values], by simp [Field.values], by simp [Field.values, Form.Sane, Form.mod, bitsOf_P]; exact ⟨h, by norm_num⟩, fun _ => rfl,
    fun _ _ e => by cases e⟩

theorem sums : Summed := by
  rintro O ch g dg ι n v same hf ⟨all, came⟩
  let u j := v j + (ch j).zero O "online" [le 1 ι, dg] P n
  have piece j (hj : j ∈ g.parties.places .signers) : g.piece 0 j = packMod (List.ofFn (u j)) := by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 fun e : g.came j = none => by
      have : j ∈ g.owing := List.mem_filter.2 ⟨by rw [hf]; exact hj, by simpa⟩
      simp [all] at this
    obtain ⟨e, fit, -⟩ := came j y hy
    obtain ⟨e1, e2, -, e4, -⟩ := same j (in_all hj)
    rw [hf, sent_values hj] at fit
    simp only [padded] at e
    rw [hf, message_values (by rw [e1, e2]; exact hj), e4] at e
    have : y = packMod (List.ofFn (u j)) := e.trans (congrArg _ (List.ext_getElem (by simp [Chan.pad]) fun i h1 h2 => by
      simp only [Chan.pad, List.getElem_ofFn, u, Pi.add_apply, Fin.getElem_fin]
      congr 1
      have l : (List.ofFn (v j)).length = n := List.length_ofFn
      have : ∀ k (e : k = n) (h : i < k), (ch j).zero O "online" [le 1 ι, dg] P k ⟨i, h⟩ =
          (ch j).zero O "online" [le 1 ι, dg] P n ⟨i, e ▸ h⟩ := by rintro _ rfl _; rfl
      exact this _ l _))
    rw [Gather.piece, hy, hf, Option.getD_some, ← this]
    simp only [List.map, cut, List.getD_cons_zero]
    exact List.take_of_length_le (by rw [fit.1]; simp [Field.sent, Field.values, Field.entryOf, hj])
  have zero := padsCancel O g.parties ch "online" [le 1 ι, dg] P n fun i hi =>
    let ⟨a, b, c, _, d⟩ := same i (in_all hi); ⟨a, b, c, fun j hj => d j (in_all hj)⟩
  have total : ((g.parties.places .signers).map u).sum = ((g.parties.places .signers).map v).sum := by
    simp only [u]; rw [List.sum_map_add, zero, add_zero]
  rw [← total, ← read_pack count_P (List.ofFn _), Landed.values, Gather.landed, hf]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.getD_cons_zero, Gather.common, Field.values, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Form.summed, Form.mod, show Moulin.P ≠ 0 by decide, if_false, add_zero, packMod]
  congr 2
  rw [Gather.sum, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  simp only [show Moulin.P ≠ 0 by decide, if_false, Function.comp]
  rw [List.map_congr_left (g := fun j => (u j i).val) fun j hj => ?_]
  · rw [← ZMod.val_natCast, Nat.cast_list_sum, List.map_map, show (List.map u _).sum i = Pi.evalAddMonoidHom (fun _ => Fp) i (List.map u _).sum from rfl,
      map_list_sum, List.map_map]
    simp [Function.comp_def]
  · have h : ∀ x ∈ (List.ofFn (u j)).map ZMod.val, x < 2 ^ bitsOf P := by simpa using fun x => val_lt_bits _
    have := unpack_pack h
    rw [List.length_map, List.length_ofFn] at this
    simp only [piece j hj, List.map, cut, List.getD_cons_zero, Form.read]
    rw [List.take_of_length_le (by simp [packMod, Form.len]), packMod, this]
    simp [List.getD_eq_getElem?_getD]

/-- The sums of n values over the signers. -/
def total (S : List ℕ) (v : ℕ → List Fp) (n : ℕ) : List Fp := List.ofFn fun i : Fin n => (S.map fun j => (v j).getD i 0).sum
theorem chunk_total {α} (S : List ℕ) (A : List α) {m} (f : ℕ → α → Fin m → Fp) {k} (hk : k < A.length) :
    chunk m (total S (fun j => A.flatMap fun a => List.ofFn (f j a)) (m * A.length)) k = (S.map fun j => f j A[k]).sum := by
  funext i
  have lt : m * k + i < m * A.length := by have := i.isLt; nlinarith
  have at' (j) : (A.flatMap fun a => List.ofFn (f j a)).getD (m * k + i) 0 = f j A[k] i := by
    clear lt
    induction A generalizing k with
    | nil => exact absurd hk (Nat.not_lt_zero _)
    | cons a A ih =>
      rw [List.flatMap_cons]
      cases k with
      | zero => rw [List.getD_append _ _ _ _ (by simp)]; simp
      | succ k => rw [List.getD_append_right _ _ _ _ (by simp; nlinarith), List.length_ofFn, show m * (k + 1) + i - m = m * k + i by
          rw [mul_add_one]; omega]; exact ih _
  rw [chunk, total, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_ofFn]
  simp only [at']
  induction S with
  | nil => rfl
  | cons j S ih => simp [ih]
theorem zip_flat {α β} (A : List α) (f : α × ℕ → List β) (g : α → List β) (h : ∀ k (hk : k < A.length), f (A[k], k) = g A[k]) :
    A.zipIdx.flatMap f = A.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def]
  exact congrArg _ (List.ext_getElem (by simp) fun k h1 _ => by simpa using h k (by simpa using h1))
theorem zip_map {α β} (A : List α) (f : α × ℕ → β) (g : α → β) (h : ∀ k (hk : k < A.length), f (A[k], k) = g A[k]) :
    A.zipIdx.map f = A.map g := List.ext_getElem (by simp) fun k h1 _ => by simpa using h k (by simpa using h1)
/-- The bytes ys are the padded shares of one round, whose sums are T. -/
def Adds (O : Calls) (ps : Parties) (n : ℕ) (ys : ℕ → Bytes) (T : List Fp) : Prop := ∃ chs dg ι, ∃ v : ℕ → List Fp, Alike ps dg chs ∧
  (∀ j ∈ ps.places .all, (v j).length = n ∧ (padded O (chs j) ι (v j)).data = [ys j]) ∧ T = total (ps.places .signers) v n
variable {σ : Type}
theorem take_all {ch st last fs} {ys : ℕ → Bytes} : ∀ (L : List ℕ) (came : ℕ → Option Bytes), L.Nodup →
    (∀ j ∈ L, j ∈ ps.places (senders fs) ∧ came j = none ∧ Fits (fs.flatMap (·.sent ps j)) (ys j)) →
    L.foldlM (fun (c : Coordinator σ) j => (fun _ => (c.take j (ys j)).2) <$> (c.take j (ys j)).1) ⟨ch, st, some ⟨fs, ps, came⟩, last⟩ =
      .ok ⟨ch, st, some ⟨fs, ps, fun j => if j ∈ L then some (ys j) else came j⟩, last⟩
  | [], _, _, _ => by simp; rfl
  | a :: L, came, nd, h => by
    obtain ⟨h1, h2, h3⟩ := h a (by simp)
    have e : (⟨fs, ps, came⟩ : Gather).take a (ys a) = .ok ⟨fs, ps, Function.update came a (some (ys a))⟩ := by
      rw [Gather.take, check, if_pos ⟨List.mem_filter.2 ⟨h1, by simpa using h2⟩, h3⟩]; rfl
    rw [List.foldlM_cons]
    simp only [Coordinator.take, e]
    have ne := List.nodup_cons.1 nd
    refine (take_all L _ ne.2 fun j hj => ?_).trans ?_
    · have := h j (by simp [hj]); rwa [Function.update_of_ne (by rintro rfl; exact ne.1 hj)]
    · congr 4; funext j
      by_cases c : j = a
      · subst c; simp [ne.1]
      · simp [c]
/-- One honest round of n values: the coordinator takes all messages, and each signer that waits reads the same sums and
moves to the same digest. -/
theorem round_of (fine : ps.Fine) (old : ps.new = 0) {n} (hn : n ≤ 2 ^ 28) {ys : ℕ → Bytes} (fit : ∀ j ∈ ps.places .all, Fits [.mod P n] (ys j))
    (ch st last) : ∃ g : Gather, g.owing = [] ∧ g.fields = [.values n] ∧ g.parties = ps ∧
      (⟨ch, st, some ⟨[.values n], ps, fun _ => none⟩, last⟩ : Coordinator σ).owing.foldlM
        (fun (c : Coordinator σ) j => (fun _ => (c.take j (ys j)).2) <$> (c.take j (ys j)).1) ⟨ch, st, some ⟨[.values n], ps, fun _ => none⟩, last⟩ =
        .ok ⟨ch, st, some g, last⟩ ∧ (∀ T, Adds O ps n ys T → (g.landed []).values P 0 = T) ∧
      ∀ chs dg, Alike ps dg chs → (∀ j ∈ ps.places .all, (chs j).task = none) → ∀ j ∈ ps.places .all, ∃ l,
        (chs j).receive O ⟨[.values n], [ys j]⟩ (g.reply [] O j) = .ok (l, { chs j with dg := (g.landed []).digest O dg }) ∧
        l.values P 0 = (g.landed []).values P 0 := by
  have all : ps.places .all = ps.places .signers := by simp [Parties.places, old]
  have owing : (⟨ch, st, some ⟨[.values n], ps, fun _ => none⟩, last⟩ : Coordinator σ).owing = ps.places .signers := by
    simp [Coordinator.owing, Gather.owing, senders, Field.values]
  refine ⟨⟨[.values n], ps, fun j => if j ∈ ps.places .signers then some (ys j) else none⟩, ?_, rfl, rfl, ?_, ?_, fun chs dg same task j hj => ?_⟩
  · simp [Gather.owing, senders, Field.values]
  · rw [owing]
    exact take_all _ _ List.nodup_range fun j hj => ⟨by simpa [senders, Field.values] using hj, rfl, sent_values hj ▸ fit j (all ▸ hj)⟩
  · rintro _ ⟨chs, dg, ι, v, same, hv, rfl⟩
    have back j (hj : j ∈ ps.places .all) : List.ofFn (fun i : Fin n => (v j).getD i 0) = v j :=
      List.ext_getElem (by simp [(hv j hj).1]) fun i h1 h2 => by simp [h2]
    rw [sums O chs _ dg ι n (fun j i => (v j).getD i 0) same rfl ⟨by simp [Gather.owing, senders, Field.values], fun i y e => ?_⟩]
    · refine congrArg List.ofFn (funext fun i => ?_)
      generalize ps.places .signers = S
      induction S with
      | nil => rfl
      | cons j S ih => simpa using ih
    dsimp only at e ⊢
    split_ifs at e with hi
    cases e
    obtain ⟨e1, e2, -⟩ := same i (all ▸ hi)
    have f := fit i (all ▸ hi)
    rw [back i (all ▸ hi), (hv i (all ▸ hi)).2]
    exact ⟨(message_values (by rw [e1, e2]; exact hi) ..).symm, sent_values hi ▸ f,
      .cons (fun _ _ => by rw [e1, e2, f.1]; simp [Field.values, Field.sent, Field.entryOf, hi]) .nil⟩
  obtain ⟨l, h1, h2, -, h3⟩ := takes O chs (fun j => [ys j]) ⟨[.values n], ps, fun j => if j ∈ ps.places .signers then some (ys j) else none⟩
    [] dg same fine (by simpa using fine_values hn) (by simp [Hands, Field.values]) ⟨by simp [Gather.owing, senders, Field.values], fun i y e => by
      dsimp only at e ⊢
      split_ifs at e with hi
      cases e
      obtain ⟨e1, e2, -⟩ := same i (all ▸ hi)
      have f := fit i (all ▸ hi)
      exact ⟨(message_values (by rw [e1, e2]; exact hi) ..).symm, sent_values hi ▸ f,
        .cons (fun _ _ => by rw [e1, e2, f.1]; simp [Field.values, Field.sent, Field.entryOf, hi]) .nil⟩⟩ j hj
  refine ⟨l, ?_, ?_⟩
  · rw [h1, Chan.absorb, task j hj]; dsimp only; rw [(same j hj).2.2.2.1, h2, task j hj]
  · rw [Landed.values, h3 0 _ rfl (.inl (by simpa [Parties.places, Parties.IsNew, old] using hj))]; rfl

variable {H : Bytes → Out}
def picked (H : Bytes → Out) (pk : PK) (msg : Bytes) (w : Digits) : Option Moulin.Pick := value H (pick call pk.A (value H (digest call pk msg)) w)
def table (H : Bytes → Out) : (z : IdealSigner.Oracle) → z.Answer | .hash y => H y | .expandA _ => 0 | .weights .. => default
theorem shareV_picked (f : Fixed) (msg t W') : ∃ v : Moulin.Pick → Fp,
    f.shareV H msg t W' = (picked H f.pk msg (Moulin.unpack W' + t.a.pub)).map fun p => (p, v p) := by
  obtain ⟨mu, hm⟩ := both_digest (g := table H) f.pk msg
  obtain ⟨x, hx⟩ := both_pick (g := table H) f.pk.A mu (Moulin.unpack W' + t.a.pub)
  obtain ⟨v, e⟩ := shareV_eq f msg t W' hm hx
  exact ⟨v, by rw [picked, value_eq (H := H) hm.2, value_eq (H := H) hx.2]; exact e⟩
theorem signature_accepted {f : Fixed} {msg c Z s} (h : s ∈ f.signature H msg c Z) : Gives H (accepts call 55 f.pk msg s) True := by
  obtain ⟨x, ha, ok⟩ := both_assemble (g := table H) f.pk msg c.p c.W' c.t.a.pub c.t.ypub Z
  exact ok s (value_eq (H := H) ha.2 ▸ h)
/-- What the first step makes of the attempts. -/
def tried (H : Bytes → Out) (f : Fixed) (msg : Bytes) (sums : List Fp) (l : List (Item × ℕ)) : List (Option (Chosen × Fp)) :=
  l.map fun (t, k) => (f.shareV H msg t (chunk 768 sums k)).map fun (p, v) => (Chosen.mk t (chunk 768 sums k) p, v)
def named : Option (Chosen × Fp) → Bytes | some (c, _) => le 2 c.p.offset ++ c.p.ct | none => []
theorem flat_length {α} (l : List (α × ℕ)) {n} (f : α × ℕ → Fin n → Fp) : (l.flatMap fun x => List.ofFn (f x)).length = n * l.length := by
  simp [List.length_flatMap, mul_comm]

/-- The signers wait for the reply to a round of n values, which they have sent, and the coordinator has opened it. -/
structure Wait (ps : Parties) (b : ℕ → Batch) (bc : Batch) (msg : Bytes) (n : ℕ) (p : ℕ → Option (Party Request)) (ys : ℕ → Bytes)
    (c : Coordinator Request) (fl : ℕ → Flight) (fc : Flight) : Prop where
  parties : ∃ chs : ℕ → Chan, Alike ps c.ch.dg chs ∧ ∀ j ∈ ps.places .all, (chs j).task = none ∧ (chs j).sid = (b j).ch.sid ∧
    p j = some ⟨chs j, ⟨msg, fl j⟩, ⟨[.values n], [ys j]⟩⟩ ∧ Fits [.mod P n] (ys j)
  coordinator : c.gather = some ⟨[.values n], ps, fun _ => none⟩ ∧ c.state = ⟨msg, fc⟩ ∧ c.ch.parties = ps ∧ c.ch.task = none ∧
    c.ch.sid = bc.ch.sid ∧ c.ch.place = bc.ch.place ∧ c.ch.party = bc.ch.party
theorem padded_eq (ch : Chan) (ι v) : ∃ y, padded O ch ι v = ⟨[.values v.length], [y]⟩ ∧ Fits [.mod P v.length] y :=
  ⟨_, rfl, by simpa [Chan.pad] using fits_pack (ch.pad O "online" [le 1 ι, ch.dg] v)⟩
variable {b : ℕ → Batch} {bc : Batch} {msg : Bytes} (fine : ps.Fine) (old : ps.new = 0)
  (seats : ∀ j ∈ ps.places .all, (b j).ch.place = j ∧ (b j).ch.party)
include fine old
/-- One turn of the network from such a state: both sides step on the same sums and the same digest. -/
theorem Wait.turn {n p ys c fl fc} (h : Wait ps b bc msg n p ys c fl fc) (hn : n ≤ 2 ^ 28) (k) :
    ∃ (chs : ℕ → Chan) (ch : Chan) (L : Landed) (reply : ℕ → Bytes), Alike ps ch.dg chs ∧ ch = { c.ch with dg := ch.dg } ∧
      (∀ T, Adds O ps n ys T → L.values P 0 = T) ∧
      (∀ j ∈ ps.places .all, (chs j).task = none ∧ (chs j).sid = (b j).ch.sid ∧ ∃ l : Landed, l.values P 0 = L.values P 0 ∧
        ∀ r r' ch' st, (signing O H (b j)).step (chs j) ⟨msg, fl j⟩ l = .ok (r, ch', st) → ch'.place = j → ch'.parties = ps →
          senders r'.fields = .signers →
          (r = .round r' → Party.round O (signing O H (b j)) (p j) (reply j) = (.ok (.send (ch'.message O r')), some ⟨ch'.sent, st, r'⟩)) ∧
          (r = .last r' → Party.round O (signing O H (b j)) (p j) (reply j) = (.ok (.last (ch'.message O r')), none))) ∧
      ∀ r ch' st, (signing O H bc).step ch ⟨msg, fc⟩ L = .ok (r, ch', st) →
        let on (r' : Round) (last : Bool) := relay O (fun i => signing O H (b i)) (signing O H bc) k
          (fun j => (Party.round O (signing O H (b j)) (p j) (reply j)).2) (fun j => spoken (Party.round O (signing O H (b j)) (p j) (reply j)).1)
          ⟨ch', st, some ⟨r'.fields, ch'.parties, fun _ => none⟩, last⟩
        relay O (fun i => signing O H (b i)) (signing O H bc) (k + 1) p ys c = match r with
          | .round r' | .store _ r' => on r' false | .last r' => on r' true | .done => (signing O H bc).atCoordinator st := by
  obtain ⟨⟨chs, same, hp⟩, h1, h2, h3, h4, -⟩ := h
  obtain ⟨ch, st, _, last⟩ := c
  dsimp only at *
  subst h1 h2
  obtain ⟨g, g1, g2, g3, fold, adds, hear⟩ := round_of (O := O) (σ := Request) fine old hn (fun j hj => (hp j hj).2.2.2) ch ⟨msg, fc⟩ last
  have all : ps.places .all = ps.places .signers := by simp [Parties.places, old]
  refine ⟨fun j => { chs j with dg := (g.landed []).digest O ch.dg }, { ch with dg := (g.landed []).digest O ch.dg }, g.landed [], g.reply [] O,
    fun i hi => let ⟨a, b, c, _, d⟩ := same i hi; ⟨a, b, c, rfl, d⟩, rfl, adds, fun j hj => ?_, fun r ch' st e => ?_⟩
  · obtain ⟨l, e, v⟩ := hear chs _ same (fun j hj => (hp j hj).1) j hj
    refine ⟨(hp j hj).1, (hp j hj).2.1, l, v, fun r r' ch' st s e1 e2 snd => ⟨?_, ?_⟩⟩ <;> rintro rfl <;>
      simp only [(hp j hj).2.2.1, Party.round, e, bind, Except.bind, s]
    rw [if_pos (by rw [e1, e2, snd]; exact all ▸ hj)]
  · have absorb : ch.absorb O (g.landed []) = { ch with dg := (g.landed []).digest O ch.dg } := by rw [Chan.absorb, h4]; dsimp only; rw [h4]
    rw [relay, fold]
    simp only [bind, Except.bind, Coordinator.close, g1, ne_eq, not_true, if_false, show (signing O H bc).handOut ch ⟨msg, fc⟩ g.products = [] from rfl,
      absorb, e]
    cases r <;> dsimp only
    cases (signing O H bc).atCoordinator st <;> rfl
omit fine old
theorem ok_bind' {ε α β} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
theorem pure_ok {ε α} (a : α) : (pure a : Except ε α) = .ok a := rfl
section Steps
variable {b : Batch} {ch : Chan} {l : Landed} (h : b.ch.sid = ch.sid ∧ b.ch.place = ch.place ∧ b.ch.party = ch.party)
include h
theorem step_w (ts) : let got := tried H b.fixed msg (l.values P 0) ts.zipIdx
    let ch' := { ch with dg := O.digest "pick" (ch.dg :: got.map named) }
    (signing O H b).step ch ⟨msg, .w ts⟩ l = if got.reduceOption = [] then .ok (.done, ch', ⟨msg, .over []⟩) else
      .ok (.round (padded O ch' 2 (got.reduceOption.map (·.2))), ch', ⟨msg, .v (got.reduceOption.map (·.1))⟩) := by
  simp only [signing, check, if_pos h]; rfl
theorem step_v (cs) : (signing O H b).step ch ⟨msg, .v cs⟩ l = .ok (.round (padded O ch 3
    (cs.zipIdx.flatMap fun x => List.ofFn (coords (b.fixed.shareCheck x.1 ((l.values P 0).getD x.2 0))))), ch, ⟨msg, .check cs⟩) := by
  simp only [signing, check, if_pos h]; rfl
theorem step_check (cs) (p : ch.party) : (signing O H b).step ch ⟨msg, .check cs⟩ l = .ok (.last (padded O ch 4
    (cs.zipIdx.flatMap fun x => List.ofFn (b.fixed.shareZ x.1 (coords.symm (chunk 3 (l.values P 0) x.2))))), ch, ⟨msg, .over []⟩) := by
  simp only [signing, check, if_pos h, if_pos p, ok_bind', pure_ok]
theorem step_wait (cs) (p : ¬ ch.party) :
    (signing O H b).step ch ⟨msg, .check cs⟩ l = .ok (.last ⟨[.values (1280 * cs.length)], [[]]⟩, ch, ⟨msg, .z cs⟩) := by
  simp only [signing, check, if_pos h, if_neg p]; rfl
theorem step_z (cs) : (signing O H b).step ch ⟨msg, .z cs⟩ l = .ok (.done, ch, ⟨msg, .over
    (cs.zipIdx.filterMap fun (c, k) => b.fixed.signature H msg c (chunk 1280 (l.values P 0) k))⟩) := by
  simp only [signing, check, if_pos h]; rfl
end Steps
include fine old seats
/-- A padded round that each signer sends opens the next state. -/
theorem next_wait {chs : ℕ → Chan} {ch : Chan} {fl fc n last ι} {v : ℕ → List Fp} {next : ℕ → Except Abort (Step Unit) × Option (Party Request)}
    (same : Alike ps ch.dg chs) (hc : ch.parties = ps ∧ ch.task = none ∧ ch.sid = bc.ch.sid ∧ ch.place = bc.ch.place ∧ ch.party = bc.ch.party)
    (h : ∀ j ∈ ps.places .all, (chs j).task = none ∧ (chs j).sid = (b j).ch.sid ∧ (v j).length = n ∧
      next j = (.ok (.send ((chs j).message O (padded O (chs j) ι (v j)))), some ⟨(chs j).sent, ⟨msg, fl j⟩, padded O (chs j) ι (v j)⟩)) :
    Wait ps b bc msg n (fun j => (next j).2) (fun j => spoken (next j).1) ⟨ch, ⟨msg, fc⟩, some ⟨[.values n], ch.parties, fun _ => none⟩, last⟩ fl fc ∧
      Adds O ps n (fun j => spoken (next j).1) (total (ps.places .signers) v n) := by
  have all : ps.places .all = ps.places .signers := by simp [Parties.places, old]
  have one j (hj : j ∈ ps.places .all) : ∃ y, padded O (chs j) ι (v j) = ⟨[.values n], [y]⟩ ∧ Fits [.mod P n] y ∧
      next j = (.ok (.send y), some ⟨(chs j).sent, ⟨msg, fl j⟩, ⟨[.values n], [y]⟩⟩) := by
    obtain ⟨-, -, rfl, e⟩ := h j hj
    obtain ⟨y, ey, fit⟩ := padded_eq (O := O) (chs j) ι (v j)
    obtain ⟨e1, e2, -⟩ := same j hj
    rw [ey, message_values (by rw [e1, e2]; exact all ▸ hj)] at e
    exact ⟨y, ey, fit, e⟩
  refine ⟨⟨⟨fun j => (chs j).sent, same, fun j hj => ?_⟩, by rw [hc.1], rfl, hc⟩, chs, _, ι, v, same, fun j hj => ?_, rfl⟩ <;>
    obtain ⟨y, ey, fit, e⟩ := one j hj
  · rw [e]; exact ⟨(h j hj).1, (h j hj).2.1, rfl, fit⟩
  · dsimp only; rw [e, ey]; exact ⟨(h j hj).2.2.1, rfl⟩
variable {κ : Type} {K : List κ} {cs : ℕ → κ → Chosen} {cc : κ → Chosen}
theorem from_check {p ys c T} {σ : κ → F} (h : Wait ps b bc msg (3 * K.length) p ys c (fun j => .check (K.map (cs j))) (.check (K.map cc)))
    (adds : Adds O ps (3 * K.length) ys T) (hσ : ∀ k (hk : k < K.length), coords.symm (chunk 3 T k) = σ K[k]) (hm : K.length < 256)
    (np : ¬ bc.ch.party) : relay O (fun i => signing O H (b i)) (signing O H bc) 2 p ys c = .ok (K.filterMap fun x =>
      bc.fixed.signature H msg (cc x) ((ps.places .signers).map fun j => (b j).fixed.shareZ (cs j x) (σ x)).sum) := by
  have all : ps.places .all = ps.places .signers := by simp [Parties.places, old]
  obtain ⟨chs, ch, L, reply, same, ech, sum, hp, hc⟩ := h.turn (O := O) (H := H) fine old (by omega) 1
  obtain ⟨-, -, c1, c2, c3, c4, c5⟩ := h.coordinator
  have own : bc.ch.sid = ch.sid ∧ bc.ch.place = ch.place ∧ bc.ch.party = ch.party := by rw [ech]; exact ⟨c3.symm, c4.symm, c5.symm⟩
  rw [hc _ _ _ (step_wait own _ (own.2.2 ▸ np))]
  dsimp only
  let v (j : ℕ) := K.flatMap fun x => List.ofFn ((b j).fixed.shareZ (cs j x) (σ x))
  have lv j : (v j).length = 1280 * K.length := by
    simp only [v, List.length_flatMap, List.length_ofFn, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  have said j (hj : j ∈ ps.places .all) : (padded O (chs j) 4 (v j)).data = [spoken (Party.round O (signing O H (b j)) (p j) (reply j)).1] ∧
      Fits [.mod P (1280 * K.length)] (spoken (Party.round O (signing O H (b j)) (p j) (reply j)).1) := by
    obtain ⟨-, s, l, hl, go⟩ := hp j hj
    obtain ⟨e1, e2, e3, -⟩ := same j hj
    have e := step_check (O := O) (H := H) (msg := msg) (l := l) ⟨s.symm, (seats j hj).1.trans e2.symm, (seats j hj).2.trans e3.symm⟩ (K.map (cs j)) e3
    rw [hl, sum _ adds, List.zipIdx_map, List.flatMap_map, zip_flat K _ (fun x => List.ofFn ((b j).fixed.shareZ (cs j x) (σ x)))
      fun k hk => by simp only [Function.comp, Prod.map, id, hσ k hk]] at e
    obtain ⟨y, ey, fit⟩ := padded_eq (O := O) (chs j) 4 (v j)
    rw [(go _ _ _ _ e e2 e1 rfl).2 rfl]
    change _ = [spoken (.ok (.last ((chs j).message O (padded O (chs j) 4 (v j)))))] ∧ Fits _ (spoken (.ok (.last ((chs j).message O (padded O (chs j) 4 (v j))))))
    rw [ey, spoken, message_values (by rw [e1, e2]; exact all ▸ hj), ← lv j]
    exact ⟨rfl, fit⟩
  obtain ⟨g, g1, -, -, fold, sum', -⟩ := round_of (O := O) (σ := Request) fine old (by omega) (fun j hj => (said j hj).2) ch ⟨msg, .z (K.map cc)⟩ true
  have par : ch.parties = ps := by rw [ech]; exact c1
  have task : ch.task = none := by rw [ech]; exact c2
  have absorb : ch.absorb O (g.landed []) = { ch with dg := (g.landed []).digest O ch.dg } := by rw [Chan.absorb, task]; dsimp only; rw [task]
  rw [par, List.length_map, relay, fold]
  simp only [bind, Except.bind, Coordinator.close, g1, ne_eq, not_true, if_false,
    show (signing O H bc).handOut ch ⟨msg, .z (K.map cc)⟩ g.products = [] from rfl, absorb,
    step_z (ch := { ch with dg := (g.landed []).digest O ch.dg }) own (K.map cc)]
  rw [sum' _ ⟨chs, _, 4, v, same, fun j hj => ⟨lv j, (said j hj).1⟩, rfl⟩, List.zipIdx_map, List.filterMap_map, List.filterMap_eq_flatMap_toList,
    List.filterMap_eq_flatMap_toList, zip_flat K _ (fun x => (bc.fixed.signature H msg (cc x)
      ((ps.places .signers).map fun j => (b j).fixed.shareZ (cs j x) (σ x)).sum).toList) fun k hk => by
      simp only [Function.comp, Prod.map, id, v]; rw [chunk_total _ K _ hk]]
  rfl
theorem from_v {p ys c T} {ν : κ → Fp} (h : Wait ps b bc msg K.length p ys c (fun j => .v (K.map (cs j))) (.v (K.map cc)))
    (adds : Adds O ps K.length ys T) (hν : ∀ k (hk : k < K.length), T.getD k 0 = ν K[k]) (hm : K.length < 256) (np : ¬ bc.ch.party) :
    relay O (fun i => signing O H (b i)) (signing O H bc) 3 p ys c = .ok (K.filterMap fun x => bc.fixed.signature H msg (cc x)
      ((ps.places .signers).map fun j => (b j).fixed.shareZ (cs j x) ((ps.places .signers).map fun i => (b i).fixed.shareCheck (cs i x) (ν x)).sum).sum) := by
  obtain ⟨chs, ch, L, reply, same, ech, sum, hp, hc⟩ := h.turn (O := O) (H := H) fine old (by omega) 2
  obtain ⟨-, -, c1, c2, c3, c4, c5⟩ := h.coordinator
  have own : bc.ch.sid = ch.sid ∧ bc.ch.place = ch.place ∧ bc.ch.party = ch.party := by rw [ech]; exact ⟨c3.symm, c4.symm, c5.symm⟩
  rw [hc _ _ _ (step_v (O := O) (H := H) (msg := msg) (l := L) own _)]
  simp only [padded, flat_length, List.length_zipIdx, List.length_map]
  let v (j : ℕ) := K.flatMap fun x => List.ofFn (coords ((b j).fixed.shareCheck (cs j x) (ν x)))
  obtain ⟨w, a⟩ := next_wait (O := O) (fl := fun j => .check (K.map (cs j))) (fc := .check (K.map cc)) (last := false) (ι := 3) (v := v)
    (n := 3 * K.length) (next := fun j => Party.round O (signing O H (b j)) (p j) (reply j)) fine old seats same
    (by rw [ech]; exact ⟨c1, c2, c3, c4, c5⟩) fun j hj => by
      obtain ⟨a, s, l, hl, go⟩ := hp j hj
      obtain ⟨e1, e2, e3, -⟩ := same j hj
      have e := step_v (O := O) (H := H) (msg := msg) (l := l) ⟨s.symm, (seats j hj).1.trans e2.symm, (seats j hj).2.trans e3.symm⟩ (K.map (cs j))
      rw [hl, sum _ adds, List.zipIdx_map, List.flatMap_map, zip_flat K _ (fun x => List.ofFn (coords ((b j).fixed.shareCheck (cs j x) (ν x))))
        fun k hk => by simp only [Function.comp, Prod.map, id, hν k hk]] at e
      exact ⟨a, s, by simp [v, List.length_flatMap, mul_comm], (go _ _ _ _ e e2 e1 rfl).1 rfl⟩
  refine from_check fine old seats w a (fun k hk => ?_) hm np
  rw [chunk_total _ K _ hk, map_list_sum, List.map_map]
  simp [Function.comp_def]
theorem from_w {α : Type} {A : List α} {t : ℕ → α → Item} {u : α → Item} {p ys c}
    (h : Wait ps b bc msg (768 * A.length) p ys c (fun j => .w (A.map (t j))) (.w (A.map u)))
    (adds : Adds O ps (768 * A.length) ys (total (ps.places .signers) (fun j => A.flatMap fun a => List.ofFn ((b j).fixed.shareW (t j a))) (768 * A.length)))
    (hm : A.length < 256) (twin : ∀ j ∈ ps.places .all, (b j).fixed.pk = bc.fixed.pk ∧ ∀ a ∈ A, (t j a).a.pub = (u a).a.pub)
    (np : ¬ bc.ch.party) : relay O (fun i => signing O H (b i)) (signing O H bc) 4 p ys c = .ok (A.filterMap fun a =>
      outcome H (ps.places .signers) (fun i => (b i).fixed) bc.fixed msg (t · a) (u a)) := by
  have all : ps.places .all = ps.places .signers := by simp [Parties.places, old]
  obtain ⟨chs, ch, L, reply, same, ech, sum, hp, hc⟩ := h.turn (O := O) (H := H) fine old (by omega) 3
  obtain ⟨-, -, c1, c2, c3, c4, c5⟩ := h.coordinator
  have own : bc.ch.sid = ch.sid ∧ bc.ch.place = ch.place ∧ bc.ch.party = ch.party := by rw [ech]; exact ⟨c3.symm, c4.symm, c5.symm⟩
  let W (a : α) := ((ps.places .signers).map fun j => (b j).fixed.shareW (t j a)).sum
  let pk (a : α) := picked H bc.fixed.pk msg (Moulin.unpack (W a) + (u a).a.pub)
  let val (f : Fixed) (x : Item) (a : α) := ((f.shareV H msg x (W a)).map (·.2)).getD 0
  let K := A.filterMap fun a => (pk a).map (a, ·)
  have share (f : Fixed) (x : Item) (a) (e : f.pk = bc.fixed.pk) (e' : x.a.pub = (u a).a.pub) :
      f.shareV H msg x (W a) = (pk a).map fun q => (q, val f x a) := by
    obtain ⟨v, ev⟩ := shareV_picked (H := H) f msg x (W a)
    simp only [val, ev, e, e', pk]
    cases picked H bc.fixed.pk msg (Moulin.unpack (W a) + (u a).a.pub) <;> rfl
  have got (f : Fixed) (x : α → Item) (e : f.pk = bc.fixed.pk) (e' : ∀ a ∈ A, (x a).a.pub = (u a).a.pub) :
      tried H f msg (L.values P 0) (A.map x).zipIdx = A.map fun a => (pk a).map fun q => (⟨x a, W a, q⟩, val f (x a) a) := by
    rw [tried, sum _ adds, List.zipIdx_map, List.map_map]
    refine zip_map A _ _ fun k hk => ?_
    simp only [Function.comp, Prod.map, id, chunk_total _ A _ hk]
    rw [share f _ _ e (e' _ (List.getElem_mem hk)), Option.map_map]; rfl
  have kept (f : Fixed) (x : α → Item) : (A.map fun a => (pk a).map fun q => ((⟨x a, W a, q⟩ : Chosen), val f (x a) a)).reduceOption =
      K.map fun y => (⟨x y.1, W y.1, y.2⟩, val f (x y.1) y.1) := by
    rw [List.reduceOption, List.filterMap_map, List.map_filterMap]
    exact List.filterMap_congr fun a _ => by simp only [Function.comp, id]; cases pk a <;> rfl
  have names (f : Fixed) (x : α → Item) : (A.map fun a => (pk a).map fun q => ((⟨x a, W a, q⟩ : Chosen), val f (x a) a)).map named =
      A.map fun a => ((pk a).map fun q => le 2 q.offset ++ q.ct).getD [] := by
    rw [List.map_map]; exact List.map_congr_left fun a _ => by simp only [Function.comp]; cases pk a <;> rfl
  have result : (A.filterMap fun a => outcome H (ps.places .signers) (fun i => (b i).fixed) bc.fixed msg (t · a) (u a)) =
      K.filterMap fun y => bc.fixed.signature H msg ⟨u y.1, W y.1, y.2⟩ ((ps.places .signers).map fun j => (b j).fixed.shareZ ⟨t j y.1, W y.1, y.2⟩
        ((ps.places .signers).map fun i => (b i).fixed.shareCheck ⟨t i y.1, W y.1, y.2⟩
          ((ps.places .signers).map fun i => val (b i).fixed (t i y.1) y.1).sum).sum).sum := by
    rw [List.filterMap_filterMap]
    refine List.filterMap_congr fun a _ => ?_
    rw [outcome]
    dsimp only
    rw [share bc.fixed (u a) a rfl rfl]
    cases pk a <;> rfl
  have few : K.length < 256 := (List.length_filterMap_le ..).trans_lt hm
  have e := step_w (O := O) (H := H) (msg := msg) (l := L) own (A.map u)
  dsimp only at e
  rw [got _ u rfl fun _ _ => rfl, kept, names] at e
  rw [result]
  split_ifs at e with none'
  · rw [hc _ _ _ e, List.map_eq_nil_iff.1 none']; rfl
  rw [hc _ _ _ e]
  simp only [padded, List.length_map, List.map_map]
  let d := O.digest "pick" (ch.dg :: A.map fun a => ((pk a).map fun q => le 2 q.offset ++ q.ct).getD [])
  obtain ⟨w, a⟩ := next_wait (O := O) (chs := fun j => { chs j with dg := d }) (ch := { ch with dg := d })
    (fl := fun j => .v (K.map fun y => ⟨t j y.1, W y.1, y.2⟩)) (fc := .v (K.map fun y => ⟨u y.1, W y.1, y.2⟩)) (last := false) (ι := 2)
    (v := fun j => K.map fun y => val (b j).fixed (t j y.1) y.1) (n := K.length)
    (next := fun j => Party.round O (signing O H (b j)) (p j) (reply j)) fine old seats
    (fun i hi => let ⟨a, b, c, _, d⟩ := same i hi; ⟨a, b, c, rfl, d⟩) (by rw [ech]; exact ⟨c1, c2, c3, c4, c5⟩) fun j hj => by
      obtain ⟨a, s, l, hl, go⟩ := hp j hj
      obtain ⟨e1, e2, e3, e4, -⟩ := same j hj
      have e := step_w (O := O) (H := H) (msg := msg) (l := l) ⟨s.symm, (seats j hj).1.trans e2.symm, (seats j hj).2.trans e3.symm⟩ (A.map (t j))
      dsimp only at e
      rw [hl, got _ (t j) (twin j hj).1 (twin j hj).2, kept, names, e4, if_neg (by simpa using none'), List.map_map, List.map_map] at e
      exact ⟨a, s, by simp, (go _ _ _ _ e e2 e1 rfl).1 rfl⟩
  refine from_v fine old seats w a (fun k hk => ?_) few np
  rw [total, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]
  exact congrArg _ (List.map_congr_left fun j _ => by rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map])
omit fine old seats
theorem rel_getD {α} {R : α → α → Prop} {l l' : List (Option α)} (h : List.Forall₂ (Option.Rel R) l l') (n) :
    Option.Rel R (l.getD n none) (l'.getD n none) := by
  induction h generalizing n with
  | nil => exact .none
  | cons r _ ih => cases n; exacts [r, ih _]
theorem finishes : Finishes := by
  rintro O H b bc ns msg c y ⟨fine, old, same, hs, hm, twin, req⟩ low sigs
  set ps := bc.ch.parties
  have all : ps.places .all = ps.places .signers := by simp [Parties.places, old]
  unfold Batch.request at req
  have np : ¬ bc.ch.party := fun h => by rw [if_pos h] at req; cases req
  have few : ¬ 256 ≤ ns.length := fun h => by rw [if_neg np, if_pos h] at req; cases req
  rw [if_neg np, if_neg few] at req
  unfold Batch.spend at req
  rcases er : rising (counted ns) with _ | ms <;> rw [er] at req <;> dsimp only at req
  · cases req
  split_ifs at req with ok
  swap; · cases req
  cases req
  have small : ms.length < 256 := by
    rw [counted, rising] at er
    split_ifs at er with c; cases er
    rw [List.length_map, ← c.1]; exact Fin.isLt _
  obtain rfl : ns = ms := by
    rw [counted, rising] at er
    split_ifs at er with c; cases er
    rw [List.map_map]
    exact (List.map_congr_left (g := id) fun n hn => Nat.mod_eq_of_lt (low n hn)).trans (List.map_id _) |>.symm
  let tss (x : Batch) := ns.filterMap (x.left.getD · none)
  let chs (i : ℕ) : Chan := { (b i).ch with dg := O.digest "sign" [(b i).ch.dg, counted ns, msg], task := none, next := 1 }
  let rd (i : ℕ) := padded O (chs i) 1 ((tss (b i)).flatMap fun t => List.ofFn ((b i).fixed.shareW t))
  have pairs i (hi : i ∈ ps.places .all) : List.Forall₂ (fun t u => t.a.pub = u.a.pub) (tss (b i)) (tss bc) := by
    refine List.rel_filterMap (R := Eq) (fun _ _ e => e ▸ rel_getD (twin i hi).2.2 _) (List.forall₂_same.2 fun _ _ => rfl)
  have start i (hi : i ∈ ps.places .all) : ((b i).start O (encode [bc.ch.sid, counted ns, msg]) msg).1 =
      .ok (⟨(chs i).sent, ⟨msg, .w (tss (b i))⟩, rd i⟩, (chs i).message O (rd i)) := by
    obtain ⟨e1, e2, e3, -⟩ := same i hi
    have here : ∀ n ∈ ns, ((b i).left.getD n none).isSome := fun n hn => by
      have r := rel_getD (twin i hi).2.2 n; have := ok.2 n hn
      generalize (b i).left.getD n none = x, bc.left.getD n none = z at r this
      cases r; exacts [rfl, this]
    rw [Batch.start, if_neg (not_not.2 e3), show 3 = [bc.ch.sid, counted ns, msg].length from rfl, decode_encode (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl)
      exacts [hs, by simp [counted]; omega, hm])]
    dsimp only
    rw [if_pos ⟨(twin i hi).1.symm, rfl⟩, Batch.spend, er]
    dsimp only
    rw [if_pos ⟨ok.1, here⟩]
    simp only [ok_bind', check, if_pos (show (b i).ch.place ∈ (b i).ch.parties.places .signers by rw [e1, e2]; exact all ▸ hi)]
    rfl
  have width (x : Batch) : ((tss x).flatMap fun t => List.ofFn (x.fixed.shareW t)).length = 768 * (tss x).length := by
    simp only [List.length_flatMap, List.length_ofFn, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  let A := ns.filterMap fun n => (bc.left.getD n none).map (n, ·)
  let t (i : ℕ) (a : ℕ × Item) := ((b i).left.getD a.1 none).getD a.2
  have eu : tss bc = A.map (·.2) := by
    rw [List.map_filterMap]; exact List.filterMap_congr fun n _ => by cases bc.left.getD n none <;> rfl
  have et i (hi : i ∈ ps.places .all) : tss (b i) = A.map (t i) ∧ ∀ a ∈ A, (t i a).a.pub = a.2.a.pub := by
    refine ⟨?_, fun a ha => ?_⟩
    · rw [List.map_filterMap]
      refine List.filterMap_congr fun n _ => ?_
      have r := rel_getD (twin i hi).2.2 n
      simp only [t, Option.map_map]
      generalize e : (b i).left.getD n none = x at r
      generalize bc.left.getD n none = z at r
      cases r <;> simp only [Option.map_none, Option.map_some, Function.comp, e, Option.getD_some]
    · obtain ⟨n, -, e⟩ := List.mem_filterMap.1 ha
      obtain ⟨x, ex, rfl⟩ := Option.map_eq_some_iff.1 e
      have r := rel_getD (twin i hi).2.2 n
      simp only [t]
      rw [ex] at r
      generalize (b i).left.getD n none = z at r
      cases r; assumption
  have lenA : (tss bc).length = A.length := by rw [eu, List.length_map]
  have one j (hj : j ∈ ps.places .all) : ∃ y, rd j = ⟨[.values (768 * A.length)], [y]⟩ ∧ Fits [.mod P (768 * A.length)] y ∧
      (chs j).message O (rd j) = y := by
    obtain ⟨e1, e2, -⟩ := same j hj
    obtain ⟨y, ey, fit⟩ := padded_eq (O := O) (chs j) 1 ((tss (b j)).flatMap fun t => List.ofFn ((b j).fixed.shareW t))
    rw [width, (pairs j hj).length_eq, lenA] at ey fit
    exact ⟨y, ey, fit, by simp only [rd, ey, message_values (ch := chs j) (by simp only [chs]; rw [e1, e2]; exact all ▸ hj)]⟩
  have alike : Alike ps (O.digest "sign" [bc.ch.dg, counted ns, msg]) chs :=
    fun i hi => let ⟨a, b, c, d, e⟩ := same i hi; ⟨a, b, c, by simp only [chs, d], e⟩
  have run := from_w (O := O) (H := H) (b := b) (bc := bc) (msg := msg) fine old (fun j hj => ⟨(same j hj).2.1, (same j hj).2.2.1⟩)
    (p := fun i => some ⟨(chs i).sent, ⟨msg, .w (tss (b i))⟩, rd i⟩) (ys := fun i => (chs i).message O (rd i)) (A := A) (t := t) (u := (·.2))
    (c := ⟨{ bc.ch with dg := O.digest "sign" [bc.ch.dg, counted ns, msg], task := none, next := 1 }, ⟨msg, .w (tss bc)⟩,
      some ⟨[.values (768 * A.length)], ps, fun _ => none⟩, false⟩)
    ⟨⟨fun i => (chs i).sent, alike, fun j hj => by
      obtain ⟨y, ey, fit, e⟩ := one j hj
      rw [e, ey, (et j hj).1]
      exact ⟨rfl, rfl, rfl, fit⟩⟩, rfl, by rw [eu], rfl, rfl, rfl, rfl, rfl⟩
    ⟨chs, _, 1, _, alike, fun j hj => by
      obtain ⟨y, ey, -, e⟩ := one j hj
      dsimp only
      rw [e, ← List.flatMap_map (t j) fun x => List.ofFn ((b j).fixed.shareW x), ← (et j hj).1, width, (pairs j hj).length_eq, lenA]
      exact ⟨rfl, congrArg Round.data ey⟩, rfl⟩
    ((List.length_filterMap_le ..).trans_lt small) (fun j hj => ⟨(twin j hj).2.1, (et j hj).2⟩) np
  have same' : sigs = A.filterMap fun a => outcome H (ps.places .signers) (fun i => (b i).fixed) bc.fixed msg (t · a) a.2 := by
    rw [List.filterMap_filterMap]
    exact List.filterMap_congr fun n _ => by cases bc.left.getD n none <;> rfl
  refine ⟨_, _, start, ?_, fun s hs => ?_⟩
  · rw [same', ← run, ← lenA, ← width]; rfl
  · obtain ⟨n, -, e⟩ := List.mem_filterMap.1 hs
    obtain ⟨u, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 e
    exact signature_accepted e
theorem possible : Possible := by
  refine ⟨⟨⟨fun _ => [], fun _ _ => some (List.replicate 1568 0, []), fun _ _ => some []⟩, fun _ _ => ⟨_, rfl, List.length_replicate, fun _ => rfl⟩⟩, fun O => ?_⟩
  let f : Fixed := ⟨true, true, .small, ⟨0, 0, 0⟩, default, 0⟩
  let t : Item := ⟨0, 0, (default : Fetched).attempt true .small 0 default⟩
  let b (p : Bool) (i : ℕ) : Batch := ⟨f, ⟨⟨false, [1, 2], 0⟩, i, fun _ => [], [], [], p, none, 0, none⟩, [some t], []⟩
  have r : rising (counted [0]) = some [0] := by simp [rising, counted]
  obtain ⟨c, y, e⟩ : ∃ c y, ((b false 0).request O [0] []).1 = .ok (c, y) := by
    rw [Batch.request, if_neg (by simp [b]), if_neg (by simp), Batch.spend, r]
    dsimp only
    rw [if_pos (by simp [b])]; exact ⟨_, _, rfl⟩
  refine ⟨fun _ => Moulin.Witness.answer, b true, b false 0, [0], [], c, y, ⟨by simp [Parties.Fine, b], rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, by simp [b],
    by simp, fun _ _ => ⟨rfl, rfl, .cons (.some rfl) .nil⟩, e⟩, by simp, rfl, ?_⟩
  have W : f.shareW t = 0 := by simp [Fixed.shareW, Attempt.openW, Fetched.attempt, t, f]; rfl
  have Z (p : Moulin.Pick) (x W') : f.shareZ ⟨t, W', p⟩ x = 0 := by
    have y : t.a.y = 0 := by
      show liftVec _ ((default : Fetched).nonce true default).1 0 = 0
      rw [show (default : Fetched).nonce true default = 0 from (add_zero _).trans (sub_zero _)]; exact Zero.lift_zero _
    have rows : t.a.rows = 0 := rfl
    rw [Fixed.shareZ, Attempt.respond, y, show f.ks = 0 from rfl, scale_zero, rows]
    funext n; simp [embed, Shares.cover, spread]
  obtain ⟨v, ev⟩ := shareV_picked (H := fun _ => Moulin.Witness.answer) f [] t 0
  rw [picked, value_eq (Zero.picked ..), Option.map_some] at ev
  obtain ⟨s, es⟩ := Zero.signs .small []
  have : outcome (fun _ => Moulin.Witness.answer) [0, 1] (fun _ => f) f [] (fun _ => t) t = some s := by
    simp only [outcome, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, W, Z, add_zero, ev, Option.bind_some]
    exact value_eq es
  exact fun e => Option.some_ne_none s (this.symm.trans (List.filterMap_eq_nil_iff.1 e 0 (by simp)))
theorem honestRun : HonestRun := ⟨takes, routed, sums, paired, gathers, finishes, possible⟩
end Refine.MoulinUnaided.Wire.Run
