-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPureChain`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPureField
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPureRead
open MoulinHelped.Adaptive.OnBytes.Linking.Keep
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Pure
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Adaptive.OnBytes.Linking.Keep
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ : Mach G} (F : Firm k g s σ) (ne : ¬ Excused σ)
variable {t t' : Task G} {p p' nb nb' : List Bytes} {rid rid' y : Bytes} {n n' tr tr' st st' : ℕ} {past past' : List (Broadcast G)}

theorem chain_base (h : Chain g s σ t p nb rid y n tr st past) :
    (nb.length ≤ 256 ∧ ∀ x ∈ nb, x.length = 64) ∧ Hashed σ "rid" (p ++ nb) rid := by
  induction h with
  | base a b => exact ⟨a, b⟩
  | view _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | wave _ _ _ _ _ _ _ _ _ ih => exact ih
  | pass _ _ _ ih => exact ih
theorem chain_ok (h : Chain g s σ t p nb rid y n tr st past) : t.Ok := by
  induction h with
  | base _ _ r => exact r.1
  | view _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | wave _ _ _ _ _ _ _ _ _ ih => exact ih
  | pass _ _ r => exact r
theorem chain_new (h : Chain g s σ t p nb rid y n tr st past) (w : tr ≠ 0) : t.receivers = ∅ := by
  induction h with
  | base a b => exact absurd rfl w
  | view _ _ _ _ _ _ _ _ _ _ _ ih => exact ih w
  | wave _ _ _ _ e => exact e
  | pass => exact absurd rfl w
theorem chain_packed (h : Chain g s σ t p nb rid y n tr st past) (hk : t.slots ≠ 0) : tr = 0 := by
  induction h with
  | view _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hk
  | wave _ _ _ _ _ _ _ _ z => exact absurd z hk
  | _ => rfl
theorem passAt_pos : 3 ≤ passAt t := by cases t <;> simp only [passAt] <;> first | omega | (split_ifs <;> omega)
theorem kind_inj {a b : Bool} (h : ([if a then 1 else 2] : Bytes) = [if b then 1 else 2]) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
theorem enc_last {a a' b b' : Bytes} (e : encode [a, b] = encode [a', b']) (n : b.length = b'.length) : a = a' ∧ b = b' := by
  have two (x y : Bytes) : encode [x, y] = encode [x] ++ encode [y] := by simp [encode_form]
  rw [two, two] at e
  obtain ⟨e1, e2⟩ := List.append_inj' e (by simp [encode_cons, encode_nil, le_length, n])
  exact ⟨enc_one e1, enc_one e2⟩
theorem chain_one {r : Broadcast G} (h : Chain g s σ t p nb rid y 1 0 0 [r]) : r.sid = (fun n : Fin 64 => rid.getD n 0) ∧
    ∃ b : Party G → Bytes, nb = (t.partyList ++ t.receiverList).map b ∧ ∀ j ∈ t.partyList ++ t.receiverList, Keep.Names s σ j (b j) (r.nonces j) := by
  generalize e1 : 1 = n at h; generalize e2 : [r] = past at h; generalize (0 : ℕ) = z at h
  generalize e3 : z = z' at h; revert h; nth_rewrite 1 [← e3]; intro h; clear e3
  cases h with
  | base a b => cases e1
  | pass => cases e1
  | view i live taken cs common nonces a b c d =>
    cases e2; rw [if_pos (by omega)] at d
    exact ⟨marked_rid .., _, d.1, fun j m => by have := d.2 j; rw [if_pos m] at this; rw [marked_nonces]; exact this⟩
  | wave ts msg a b => have := passAt_pos (t := t); omega
include ne in
theorem sealed_ne {c m y' w q} (h : Sealed σ t tr y c m y') (u : Hashed σ w q y') (hw : w ∈ labels := by decide)
    (n : w ≠ "view" ∧ w ≠ "mask" := by decide) : False := by
  cases m
  exacts [n.1 (hashed_inj ne u h.2 hw (by decide : "view" ∈ labels)).1, n.2 (hashed_inj ne u h.2 hw (by decide : "mask" ∈ labels)).1]
include ne in
theorem sealed_inj {z c c' m m' y'} (h : Sealed σ t tr y c m y') (h' : Sealed σ t' tr' z c' m' y') (a : Small y) (b : Small z) :
    y = z ∧ c = c' ∧ m = m' := by
  have v : "view" ∈ labels := by decide
  have w : "mask" ∈ labels := by decide
  rcases m with _ | p <;> rcases m' with _ | p'
  · obtain ⟨rfl, e⟩ := enc_cons a b (hashed_inj ne h.2 h'.2 v v).2
    exact ⟨rfl, enc_one e, rfl⟩
  · exact absurd (hashed_inj ne h.2 h'.2 v w).1 (by decide : "view" ≠ "mask")
  · exact absurd (hashed_inj ne h.2 h'.2 w v).1 (by decide : "mask" ≠ "view")
  · have s := (h.1 _ rfl).2; have s' := (h'.1 _ rfl).2
    obtain ⟨rfl, e⟩ := enc_cons a b (hashed_inj ne h.2 h'.2 w w).2
    obtain ⟨rfl, e'⟩ := enc_cons (show p.length < 2 ^ 100 by omega) (show p'.length < 2 ^ 100 by omega) e
    exact ⟨rfl, enc_one e', rfl⟩
theorem marked_inj {m m' : Option Bytes} {r r' : Broadcast G} {c c' : Bytes} (h : r.aux = c.map (·.val)) (h' : r'.aux = c'.map (·.val))
    (e : marked m r = marked m' r') : c = c' ∧ m = m' := by
  have inj : Injective (List.map fun x : Fin 256 => x.val) := List.map_injective_iff.2 Fin.val_injective
  have no (c : Bytes) : 256 ∉ c.map (·.val) := fun u => by obtain ⟨x, -, e⟩ := List.mem_map.1 u; have := x.2; omega
  have e := congrArg (·.aux) e
  rcases m with _ | p <;> rcases m' with _ | p' <;> simp only [marked, h, h'] at e
  · exact ⟨inj e, rfl⟩
  · exact (no c (e ▸ by simp)).elim
  · exact (no c' (e ▸ by simp)).elim
  · have n : (c.map (·.val)).length = (c'.map (·.val)).length := by
      have := congrArg (List.idxOf 256) e
      rwa [List.idxOf_append_of_notMem (no c), List.idxOf_append_of_notMem (no c'), List.idxOf_cons_self, List.idxOf_cons_self] at this
    obtain ⟨e1, e2⟩ := List.append_inj e n
    exact ⟨inj e1, congrArg some (inj (List.cons.inj e2).2)⟩
include F
theorem chain_length (h : Chain g s σ t p nb rid y n tr st past) : y.length = 64 := by
  induction h with
  | pass _ _ _ ih => exact ih
  | base a b => exact hashed_length F b
  | view _ _ _ _ _ _ _ _ c _ => exact hashed_length F c.2
  | wave _ _ _ _ _ _ _ c => exact hashed_length F c
theorem origin_eq {o o' : Link G} (h : o ∈ origins s) (h' : o' ∈ origins s) (e : o.first = o'.first) : o = o' := by
  have := (F.made o h).2 o' h'; rwa [if_pos e] at this
theorem origin_unlike {o o' : Link G} (h : o ∈ origins s) (h' : o' ∈ origins s) (e : o.first ≠ o'.first) : Unlike o o' := by
  have := (F.made o h).2 o' h'; rwa [if_neg e] at this
theorem names_fun {j b v v'} (h : Keep.Names s σ j b v) (h' : Keep.Names s σ j b v') : v = v' := by
  rcases h with ⟨l, m, a1, a2, rfl⟩ | ⟨rfl, c⟩ <;> rcases h' with ⟨l', m', b1, b2, rfl⟩ | ⟨rfl, c'⟩
  · by_contra u; exact (origin_unlike F m m' fun e => u (by rw [e])).1 (a2.trans b2.symm)
  · exact absurd a2 (c'.2 l m a1)
  · exact absurd b2 (c.2 l' m' b1)
  · rfl
include ne
theorem rid_inj (r : Reads s σ p t) (r' : Reads s σ p' t') {y'} (h : Chain g s σ t p nb rid y n tr st past)
    (h' : Chain g s σ t' p' nb' rid y' n' tr' st' past') : t = t' ∧ p = p' ∧ nb = nb' := by
  obtain ⟨a, b⟩ := chain_base h; obtain ⟨a', b'⟩ := chain_base h'
  have sm : ∀ x ∈ nb, Small x := fun x m => small_of (a.2 x m)
  have e := enc_inj (fun x m => (List.mem_append.1 m).elim (reads_small r x) (sm x)) (.inl ?_) (hashed_inj ne b b').2
  · obtain ⟨rfl, rfl⟩ := reads_split r r' e; exact ⟨reads_fun F ne r r', rfl, rfl⟩
  · have u := enc_len sm; have v := r.1; have w := a.1
    have : encode (p ++ nb) = encode p ++ encode nb := by simp [encode_form]
    rw [this, List.length_append]; omega
def turn (t : Task G) (n : ℕ) (past : List (Broadcast G)) : Task G × ℕ × List (Broadcast G) :=
  if t.slots ≠ 0 ∧ n = 18 then (t.afterCommit, 17, (Transcript.afterCommit ⟨t, past⟩).past) else (t, n, past)
omit F ne in
theorem turn_early (h : t.slots ≠ 0 → n < 18) : turn t n past = (t, n, past) := if_neg fun u => by have := h u.1; omega
omit F ne in
theorem turn_pass (h : t.slots ≠ 0) : turn t.afterCommit 17 (Transcript.afterCommit ⟨t, past⟩).past = turn t 18 past :=
  (turn_early fun _ => by omega).trans (if_pos ⟨h, rfl⟩).symm
theorem chain_turn (h : Chain g s σ t p nb rid y n tr st past) (h' : Chain g s σ t' p' nb' rid' y n' tr' st' past') :
    p = p' ∧ nb = nb' ∧ rid = rid' ∧ tr = tr' ∧ st = st' ∧ turn t n past = turn t' n' past' := by
  induction h generalizing t' n' tr' st' past' with
  | pass _ hk _ ih => rw [turn_pass hk]; exact ih h'
  | base a b r =>
    generalize e : rid = z at h'
    induction h' with
    | pass _ hk _ ih => rw [turn_pass hk]; exact ih e
    | base a' b' r' => subst e; obtain ⟨rfl, rfl, rfl⟩ := rid_inj F ne r.2 r'.2 (.base (g := g) a b r) (.base a' b' r'); simp
    | view _ _ _ _ _ _ _ _ c _ => exact (sealed_ne ne c (e ▸ b)).elim
    | wave _ _ _ _ _ _ _ c => exact absurd (hashed_inj ne b (e ▸ c)).1 (by decide)
  | view i live taken cs common nonces a b c d z ih =>
    induction h' with
    | pass _ hk _ ih' => rw [turn_pass hk]; exact ih' c
    | base a' b' => exact (sealed_ne ne c b').elim
    | wave _ _ _ _ _ _ _ c' => exact (sealed_ne ne c c').elim
    | view i' live' taken' cs' common' nonces' a' b' c' d' z' =>
      obtain ⟨rfl, rfl, rfl⟩ := sealed_inj ne c c' (small_of (chain_length F a)) (small_of (chain_length F a'))
      obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := ih a'
      rw [turn_early z, turn_early z'] at e; cases e
      obtain rfl := cs_same (chain_ok a) b b'
      obtain rfl : nonces = nonces' := by
        split_ifs at d d' with z
        · funext j
          have u := d.2 j; have u' := d'.2 j
          split_ifs at u u'
          exacts [names_fun F u u', u.trans u'.symm]
        · exact d.trans d'.symm
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | wave ts msg a _ _ _ l c z ih =>
    induction h' with
    | pass _ hk _ ih' => rw [turn_pass hk]; exact ih' c
    | base a' b' => exact absurd (hashed_inj ne c b').1 (by decide)
    | view _ _ _ _ _ _ _ _ c' _ => exact (sealed_ne ne c' c).elim
    | wave ts' msg' a' _ _ _ l' c' z' =>
      obtain ⟨rfl, e⟩ := enc_cons (small_of (chain_length F a)) (small_of (chain_length F a')) (hashed_inj ne c c').2
      obtain ⟨rfl, e'⟩ := enc_cons l.1 l'.1 e
      obtain ⟨rfl, e''⟩ := enc_last e' rfl
      obtain rfl := kind_inj e''
      obtain ⟨rfl, rfl, rfl, -, -, e⟩ := ih a'
      rw [turn_early (absurd z), turn_early (absurd z')] at e; cases e
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem chain_inj (z : t.slots ≠ 0 → n < 18) (z' : t'.slots ≠ 0 → n' < 18) (h : Chain g s σ t p nb rid y n tr st past)
    (h' : Chain g s σ t' p' nb' rid' y n' tr' st' past') :
    t = t' ∧ p = p' ∧ nb = nb' ∧ rid = rid' ∧ n = n' ∧ tr = tr' ∧ st = st' ∧ past = past' := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := chain_turn F ne h h'
  rw [turn_early z, turn_early z'] at e; cases e; simp

variable {l l' : Link G} {d d' : Transcript G} {r r' : Broadcast G}
omit ne in
theorem made_stat (h : stat l ∈ origins s) : Made k s σ l :=
  let m := (F.made _ h).1; ⟨m.ok, m.seat, m.reads, m.nonce, m.run, m.seeds, m.sent, m.own, m.owner⟩
omit ne in
theorem snap_ready (h : Snap σ l) : ∃ y ∈ σ.2.firsts, y.1 = l.first ∧ (y.2.2.party = l.party ∧ y.2.2.first = l.first ∧ Turn y.2.2.task l) ∧
    y.2.2.sid = l.sid ∧ y.2.2.keys = l.keys ∧ ∃ r, y.2.1 = ridOf y.2.2.task r ∧ Ready g s σ y.2.2 r :=
  let ⟨y, m, a, b, c, d, _, _, e⟩ := h; ⟨y, m, a, ⟨congrArg (·.party) b, congrArg (·.first) b, e⟩, c, d, (F.firsts.1 y m).2.2.1⟩
theorem digests_inj (m : l.task.slots ≠ 0 → l.n < 18) (m' : l'.task.slots ≠ 0 → l'.n < 18) (h : Digests g s σ l d) (h' : Digests g s σ l' d') (e : l.digest = l'.digest) :
    d = d' ∧ l.task = l'.task ∧ l.sid = l'.sid ∧ l.n = l'.n ∧ l.attempts = l'.attempts ∧ l.start = l'.start := by
  obtain ⟨a, -, nb, c⟩ := h; obtain ⟨a', -, nb', c'⟩ := h'
  obtain ⟨e1, -, -, e2, e3, e4, e5, e6⟩ := chain_inj F ne m m' c (e ▸ c')
  refine ⟨?_, e1, e2, e3, e4, e5⟩
  cases d; cases d'; simp_all
theorem digests_short (m : l.task.slots ≠ 0 → l.n < 18) (m' : l'.task.slots ≠ 0 → l'.n < 18) (h : Digests g s σ l d) (h' : Digests g s σ l' d') (e : l.digest = l'.digest) :
    l.fast = l'.fast := by
  obtain ⟨rfl, -, -, e1, e2, e3⟩ := digests_inj F ne m m' h h' e
  rw [h.2.1.2, h'.2.1.2, e1, e2, e3]
omit F in
theorem wave_not_rid {x} (h : Digests g s σ l d) (w : l.attempts ≠ 0) (u : Hashed σ "rid" x l.digest) : False := by
  obtain ⟨-, -, nb, c⟩ := h
  generalize l.task = t at c; generalize l.digest = y at c u; generalize l.attempts = tr at c w; generalize l.n = n at c
  generalize l.start = st at c; generalize d.past = past at c
  cases c with
  | base => exact w rfl
  | pass => exact w rfl
  | view _ _ _ _ _ _ _ _ c => exact sealed_ne ne c u
  | wave _ _ _ _ _ _ _ c => exact absurd (hashed_inj ne c u).1 (by decide)
omit F in
theorem seal_not_rid {x} (h : SealOk σ l) (u : Hashed σ "rid" x l.ctx) : False :=
  let ⟨_, ⟨_, _, c⟩, _⟩ := h; absurd (hashed_inj ne c u).1 (by decide)
omit F in
theorem seal_rid (h : SealOk σ l) (h' : SealOk σ l') (e : l.ctx = l'.ctx) : l.sid = l'.sid :=
  let ⟨a, ⟨_, _, c⟩, _⟩ := h; let ⟨a', ⟨_, _, c'⟩, _⟩ := h'; (enc_cons (small_of a) (small_of a') (hashed_inj ne c (e ▸ c')).2).1
theorem wave_not_seal (h : Digests g s σ l d) (w : l.attempts ≠ 0) (u : SealOk σ l') (e : l.digest = l'.ctx) : False := by
  obtain ⟨a, ⟨x, b, u⟩, -⟩ := u; rw [← e] at u
  obtain ⟨-, -, nb, c⟩ := h
  generalize l.task = t at c; generalize l.digest = y at c u; generalize l.attempts = tr at c w; generalize l.n = n at c
  generalize l.start = st at c; generalize d.past = past at c
  cases c with
  | base => exact w rfl
  | pass => exact w rfl
  | wave _ _ _ _ _ _ _ c => exact absurd (hashed_inj ne c u).1 (by decide)
  | view _ _ _ _ _ _ c₀ _ c =>
    obtain ⟨m, c⟩ : ∃ m, Sealed σ _ _ _ _ m y := ⟨_, c⟩
    rcases m with _ | p
    · exact absurd (hashed_inj ne c.2 u (by decide : "view" ∈ labels)).1 (by decide : "view" ≠ "mask")
    · have s := (c.1 _ rfl).2
      obtain ⟨-, e⟩ := enc_cons (small_of (chain_length F c₀)) (small_of a) (hashed_inj ne c.2 u (by decide : "mask" ∈ labels)).2
      have := congrArg List.length (enc_cons (show p.length < 2 ^ 100 by omega) b e).2
      simp [encode_cons, encode_nil] at this
theorem ready_rid (h : Ready g s σ l r) (h' : Ready g s σ l' r') (e : l.sid = l'.sid) :
    l.task = l'.task ∧ l.parts = l'.parts ∧ ridOf l.task r = ridOf l'.task r' := by
  obtain ⟨nb, y, c⟩ := h.chain; obtain ⟨nb', y', c'⟩ := h'.chain
  obtain ⟨e1, e2, rfl⟩ := rid_inj F ne (made_stat F h.origin).reads (made_stat F h'.origin).reads c (e ▸ c')
  obtain ⟨a, b, u, v⟩ := chain_one c; obtain ⟨a', b', u', v'⟩ := chain_one c'
  refine ⟨e1, e2, ?_⟩
  rw [← e1] at u' v' ⊢
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (by simp only [ridOf, a, a', e]))
  simp only [ridOf]; split_ifs with m
  · have m := mem_all.2 m
    rw [names_fun F (v j m) (List.map_inj_left.1 (u.symm.trans u') j m ▸ v' j m)]
  · rfl
omit ne in
theorem ridOf_inj (h : Ready g s σ l r) (h' : Ready g s σ l' r') (e : ridOf l.task r = ridOf l'.task r') :
    l.task = l'.task ∧ l.sid = l'.sid ∧ ∀ j ∈ l.task.parties ∪ l.task.receivers, r.nonces j = r'.nonces j := by
  obtain ⟨nb, y, c⟩ := h.chain; obtain ⟨nb', y', c'⟩ := h'.chain
  have e1 : l.task = l'.task := congrArg (·.1) e
  have a := hashed_length F (chain_base c).2; have a' := hashed_length F (chain_base c').2
  refine ⟨e1, List.ext_getElem (a.trans a'.symm) fun n u u' => ?_, fun j m => ?_⟩
  · have := congrFun (((chain_one c).1.symm.trans (congrArg (·.2.2) e)).trans (chain_one c').1) ⟨n, a ▸ u⟩
    simpa [u, u'] using this
  · have := congrFun (congrArg (·.2.1) e) j
    simp only [ridOf] at this; rw [if_pos m, if_pos (e1 ▸ m)] at this; exact Option.some.inj this
omit ne in
theorem same_first (h : Ready g s σ l r) (h' : Ready g s σ l' r') (e : ridOf l.task r = ridOf l'.task r') (u : l.party = l'.party) :
    l.first = l'.first := by
  have := (ridOf_inj F h h' e).2.2 _ (made_stat F h.origin).seat
  rw [h.own, u, h'.own] at this; exact Sum.inl.inj this
end MoulinHelped.Adaptive.OnBytes.Linking.Pure
