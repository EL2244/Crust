import Refine.GyreHelpedBatch.Witness.PlayBatch
/-! # The parties are made, and the batch begins -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg Own KeyDone KeyEnd DrawsKey Off relayKey)
open Refine.GyreHelped.Witness (Can)
variable {c : Scene} {key : Keys c} {α β : Type}
open _root_.GyreHelped.Engine.Witness (Desk signCrew)
open _root_.GyreHelped.Engine.Witness (rank rank_zero rank_succ rank_lt_card rank_inj rank_lt)
variable {ω : Table c.p lock} {r : Run c.p} {t : TaskNo c.p} {pk : Rho × Vec 6 Fq} {i : Fin c.N}
/-- The batch: an honest helper's nonce is the count of honest helpers before it. -/
def ridOf (r : Run c.p) (t : TaskNo c.p) : Rid c.p := ⟨r, t, fun j => nonceOf (ofFn (dig (rank c.Ch j)))⟩
theorem rank_small (j : Fin c.M) : rank c.Ch j ≤ 128 := ((card_le_univ _).trans (Fintype.card_fin _).le).trans c.valid.2.2.1.2
theorem rid_val (j : Fin c.M) : ((ridOf r t).nonces j).val = rank c.Ch j :=
  nonceOf_dig ((rank_small j).trans_lt (lt_of_lt_of_le (by decide : 128 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide))))
theorem rid_inj (a b : Fin c.M) (ha : a ∉ c.Ch) (hb : b ∉ c.Ch) (h : (ridOf r t).nonces a = (ridOf r t).nonces b) : a = b :=
  rank_inj ha hb (by rw [← rid_val (r := r) (t := t), h, rid_val])
def fresh (r : Run c.p) (t : TaskNo c.p) (s : GyreHelpedBatch.Stage) (j : Fin c.M) (pts : List Fq) : Entry c :=
  ⟨j, r, t, 0, { Helper.new c.g with stage := s }, pts, [], rank c.Ch j, task c⟩
variable (key ω r t pk i) in
/-- After key generation, with the first `m` helpers started and the signers `sg`. -/
structure Early (m : ℕ) (sg : Fin c.N → Run c.p → Option (Holder c)) (st : State c) : Prop where
  fine : Fine zero key calm ω st
  born : r ∈ st.record.born
  keys : ∀ j ∉ c.Ch, ∃ o, helperKey GyreHelped.expand slots ω st.record j r = some o ∧ (o.rho, o.t) = pk
  holder : (∃ share, holderKey GyreHelped.expand slots ω st.record i r = some (share, pk)) ∧ (c.shared = false → (i, r) ∈ st.book.stored)
  procs : ∀ j ∉ c.Ch, j.val < m → (st.code.procs (rank c.Ch j)).isSome ∧ st.book.procs (rank c.Ch j) = some (fresh r t .start j [])
  book : st.book.signers = sg ∧ st.book.labels = [] ∧ st.book.spoken = []
  nonces : (sg i r).all (·.issued = 0) → st.record.nonces = []
theorem Early.next {m m' sg sg' st} {st' : State c} (h : Early key ω r t pk i m sg st) (f : Fine zero key calm ω st') (x : Extends st.record st'.record)
    (s : st'.book.stored = st.book.stored) (p : ∀ j ∉ c.Ch, j.val < m' → (st'.code.procs (rank c.Ch j)).isSome ∧
      st'.book.procs (rank c.Ch j) = some (fresh r t .start j [])) (b : st'.book.signers = sg' ∧ st'.book.labels = [] ∧ st'.book.spoken = [])
    (n : (sg' i r).all (·.issued = 0) → st'.record.nonces = []) : Early key ω r t pk i m' sg' st' :=
  ⟨f, x.born.subset h.born, fun j hj => let ⟨o, e, e'⟩ := h.keys j hj
    ⟨o, helperKey_stable _ _ _ x (fun y hy => (h.fine.1.reach.core.key y hy).counted) e, e'⟩,
    ⟨let ⟨u, e⟩ := h.holder.1; ⟨u, Links.holderKey_stable h.fine.1.reach.core x e⟩, s ▸ h.holder.2⟩, p, b, n⟩
theorem early (hi : i ∉ c.Cs) {k K st} (done : KeyDone GyreHelped.expand slots (own c) ω r k K st.record) (quiet : Quiet zero key calm ω st) :
    Early key ω r t (k.2.2, image (GyreHelped.expand k.2.2) k.key) i 0 (fun _ _ => none) st ∧ st.record.batches = [] := by
  obtain ⟨f, -, -, e⟩ := done.holder
  have hk := (if_neg hi).mp (e i)
  refine ⟨⟨⟨quiet.good, quiet.fine⟩, by rw [done.rest]; simp, fun j hj => ?_, ⟨⟨_, hk⟩, fun hB => ?_⟩,
    fun _ _ h => absurd h (Nat.not_lt_zero _), by rw [quiet.book]; exact ⟨rfl, rfl, rfl⟩, fun _ => by rw [done.rest]; rfl⟩, by rw [done.rest]; rfl⟩
  · obtain ⟨o, e1, e2, -, e3⟩ := done.helper
    exact ⟨_, (if_neg hj).mp (e3 j), Prod.ext e1 e2⟩
  · unfold holderKey at hk
    dsimp only at hk
    rw [if_neg (by simp [hB])] at hk
    obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.1 hk
    have m := quiet.stored y (List.mem_of_find?_eq_some hy)
    obtain ⟨e1, e2⟩ : y.1 = i ∧ y.2.1 = r := by simpa using List.find?_some hy
    rwa [e1, e2] at m
theorem big {n : ℕ} (h : n ≤ 128) : n < 2 ^ 255 ∧ n < 2 ^ 512 :=
  ⟨h.trans_lt (lt_of_lt_of_le (by decide : 128 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide))),
    h.trans_lt (lt_of_lt_of_le (by decide : 128 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide)))⟩
theorem does_start {g} {s : Rec c} {j : Fin c.M} (hj : j ∉ c.Ch) {o} (ho : helperKey GyreHelped.expand slots ω s j r = some o)
    (len : s.batches.length ≤ 128) (t) : Does calm ω g (move (.start j r t)) s fun v s' =>
      v = some s.batches.length ∧ s'.batches.length = s.batches.length + 1 ∧ s'.nonces = s.nonces := by
  refine does_move ?_
  simp only [answerAt, answer, answerWith, ho]
  rw [if_pos ⟨hj, (big len).2⟩]
  exact ⟨rfl, List.length_append, rfl⟩
theorem nice_first (n : ℕ) (h : n = 1) : Nice ((skel c n).run []) 1 0 := by
  subst h
  rw [Plan.run_nil]
  have node : ∃ a s f, skel c 1 = .deal a s f := by
    have h1 : Circuit.size c.k ≤ 134872 := by rw [Circuit.size_eq]; split_ifs <;> norm_num
    have h2 : Circuit.shows c.k ≤ 136408 := by rw [Circuit.shows_eq]; split_ifs <;> norm_num
    unfold skel batch
    rw [if_neg (by omega)]
    exact ⟨_, _, _, rfl⟩
  obtain ⟨_, _, _, node⟩ := node
  exact (nice_skel c).one (by decide) (by simp [node]) (by simp [node])
theorem does_join {g s n b Ψ} {e e' : Entry c} {k} (st : e.y.stage = .nonces) (lb : b.length = 64 * c.M)
    (cj : (b.drop (64 * e.j)).take 64 = ofFn (nonceAt n e.given.2)) (he : e' = { e with
      ns := fun a => listed e.given.2 ((b.drop (64 * a)).take 64), y := { e.y with stage := .running, rid := z64, dg := z64 } })
    (h : ∀ s', Does calm ω g (send key n e k e' none) s' Ψ) : Does calm ω g (round zero key n e k b) s Ψ := by
  subst he
  unfold round
  simp only [st]
  rw [if_neg (not_not.2 lb), if_neg (not_not.2 cj)]
  exact does_any _ fun _ s' => h s'
variable (steps : ∀ a, Step zero key a) (hp : ∃ pub, IsPublic pub (c.setting r pk))
include steps hp
theorem starts (ht : t = c.size (task c)) : Leads zero key calm ω (fun st => Early key ω r t pk i 0 (fun _ _ => none) st ∧ st.record.batches = [])
    fun st => Early key ω r t pk i c.M (fun _ _ => none) st ∧ st.record.batches.length ≤ 128 := by
  refine ((Leads.of_le fun st a => ⟨a.1, by rw [a.2, rank_zero]; rfl⟩).trans (Leads.each (n := c.M)
    (fun m st => Early key ω r t pk i m (fun _ _ => none) st ∧ st.record.batches.length = rank c.Ch m) fun j => ?_)).trans
    (.of_le fun st a => ⟨a.1, a.2 ▸ ((card_le_univ _).trans (Fintype.card_fin _).le).trans c.valid.2.2.1.2⟩)
  by_cases hj : j ∈ c.Ch
  · refine .of_le fun st ⟨a, l⟩ => ⟨{ a with procs := fun b hb lt => a.procs b hb ?_ }, by rw [rank_succ, if_pos hj]; exact l⟩
    have : b.val ≠ j.val := fun e => hb (Fin.ext e ▸ hj)
    omega
  subst ht
  refine Answers.leads <| Answers.one (steps (.start j r (task c))) fun st g ⟨a, l⟩ => ⟨a.fine, ?_⟩
  obtain ⟨o, ho, rfl⟩ := a.keys j hj
  refine (does_start hj ho (l ▸ rank_small j) _).bind ?_
  rintro _ s' ⟨rfl, l', n'⟩
  rw [l]
  simp only [if_pos (big (rank_small j)).1]
  refine ⟨rfl, fun st' e1 e2 f s x y => ⟨a.next f (e2 ▸ x) (by rw [e1]) (fun b hb lt => ?_) (by rw [e1]; exact a.book)
    fun h => by rw [e2, n']; exact a.nonces h, by rw [e2, l', l, rank_succ, if_neg hj]⟩⟩
  rw [e1]
  by_cases e : b = j
  · subst e
    refine ⟨?_, update_self ..⟩
    obtain ⟨X, v, y⟩ := y (by simp)
    obtain ⟨pub, e3, -⟩ := some?_exists hp
    simp only [act, helperKey_stable _ _ _ x (fun y hy => (a.fine.1.reach.core.key y hy).counted) ho, e3] at y
    obtain ⟨_, -, y⟩ := bind_ok y
    obtain ⟨_, -, y⟩ := bind_ok y
    rw [← (Prod.mk.inj (ok_inj y)).2]; simp
  · have lt' : b.val < j.val := by have : b.val ≠ j.val := fun n => e (Fin.ext n); omega
    obtain ⟨p1, p2⟩ := a.procs b hb lt'
    exact ⟨s.1 _ p1, (update_of_ne (rank_lt hb lt').ne _ _).trans p2⟩
/-- The signers after `i` has been made. -/
def sole (i : Fin c.N) (r : Run c.p) (z : Holder c) : Fin c.N → Run c.p → Option (Holder c) :=
  update (fun _ _ => none) i (update (fun _ => none) r (some z))
theorem enrols (hi : i ∉ c.Cs) {m} :
    Answers zero key calm ω (.enrol i r) (fun st => Early key ω r t pk i m (fun _ _ => none) st ∧ st.record.batches.length ≤ 128)
    fun st => Early key ω r t pk i m (sole i r ⟨[], 0, []⟩) st ∧ (st.code.signers i r).isSome := by
  refine Answers.one (steps (.enrol i r)) fun st g ⟨a, l⟩ => ⟨a.fine, ?_⟩
  simp only [shim]
  rw [if_neg (by simp [hi, a.book.1])]
  have ite {γ δ : Type} {p : Prop} [Decidable p] {u v : Moves c γ} {f : γ → Moves c δ} :
      (if p then u >>= f else v >>= f) = (if p then u else v) >>= f := by split_ifs <;> rfl
  rw [ite]
  refine Does.bind (Φ := fun v s' => v = true ∧ s'.nonces = st.record.nonces) ?_ ?_
  · split_ifs with h1 h2
    · have hj : (⟨i, h2⟩ : Fin c.M) ∉ c.Ch := fun m => hi ((c.few.2.2 h1 _ i rfl).1 m)
      obtain ⟨o, ho, -⟩ := a.keys _ hj
      exact (does_start hj ho l 0).bind (f := fun v => pure (Option.isSome v)) fun v s' h => ⟨by rw [h.1]; rfl, h.2.2⟩
    · exact absurd (i.2.trans_eq (c.valid.2.2.2 h1).2.1.symm) h2
    · exact ⟨decide_eq_true (a.holder.2 (by simpa using h1)), rfl⟩
  rintro _ s' ⟨rfl, n'⟩
  refine ⟨rfl, fun st' e1 e2 f s x y => ⟨a.next f (e2 ▸ x) (by rw [e1]; rfl) (fun b hb lt => ⟨s.1 _ (a.procs b hb lt).1,
    by rw [e1]; exact (a.procs b hb lt).2⟩) (by rw [e1]; exact ⟨by simp [Book.put, sole, a.book.1], a.book.2⟩)
    fun _ => by rw [e2, n']; exact a.nonces rfl, ?_⟩⟩
  obtain ⟨X, v, y⟩ := y (by simp)
  obtain ⟨pub, e3, -⟩ := some?_exists hp
  obtain ⟨u, hu⟩ := a.holder.1
  simp only [act, Links.holderKey_stable a.fine.1.reach.core x hu, need, bind_tc_ok, Std.uncurry, e3] at y
  obtain ⟨_, -, y⟩ := bind_ok y
  obtain ⟨_, -, y⟩ := bind_ok y
  rw [← (Prod.mk.inj (ok_inj y)).2]; simp
omit hp
theorem nonces (hi : i ∉ c.Cs) {m} : Answers zero key calm ω (.nonce i r)
    (fun st => Early key ω r t pk i m (sole i r ⟨[], 0, []⟩) st ∧ (st.code.signers i r).isSome)
    fun st => Early key ω r t pk i m (sole i r ⟨[ofFn (dig 0)], 1, []⟩) st ∧ (st.code.signers i r).isSome := by
  refine Answers.one (steps (.nonce i r)) fun st g ⟨a, l⟩ => ⟨a.fine, ?_⟩
  have e0 : st.book.signers i r = some ⟨[], 0, []⟩ := by simp [a.book.1, sole]
  simp only [shim, toParty, e0, if_true]
  rw [if_neg (by simp [GyreHelped.Small])]
  refine (does_move (mv := .nonce i) (Φ := fun v _ => v = some 0) ?_).bind ?_
  · simp only [answerAt, answer, answerWith, a.nonces (by simp [sole])]
    rw [if_pos ⟨hi, (big (Nat.zero_le _)).2⟩]; rfl
  rintro _ s' rfl
  simp only [if_pos (big (Nat.zero_le _)).1]
  exact ⟨rfl, fun st' e1 e2 f s x _ => ⟨a.next f (e2 ▸ x) (by rw [e1]; rfl)
    (fun b hb lt => ⟨s.1 _ (a.procs b hb lt).1, by rw [e1]; exact (a.procs b hb lt).2⟩)
    (by rw [e1]; exact ⟨by simp [Book.put, sole, a.book.1], a.book.2⟩) (by simp [sole]), s.2 _ _ l⟩⟩
omit steps in
theorem Early.stands {z st} (b : Early key ω r t pk i c.M (sole i r z) st) (l : (st.code.signers i r).isSome) :
    Stands key ω (ridOf r t) pk (sole i r z) (fresh r t .start) st := by
  refine ⟨⟨b.fine, b.born, b.keys, fun j hj => rid_val (r := r) (t := t) j ▸ (b.procs j hj j.2).1, fun i' h => ?_, b.book⟩,
    fun j hj => ⟨[], rid_val (r := r) (t := t) j ▸ (b.procs j hj j.2).2⟩⟩
  obtain rfl : i' = i := by by_contra n; simp [sole, n] at h
  exact l
include hp in
/-- The helpers start, and one signer is made and gives a nonce. -/
theorem signer_ready (ht : t = c.size (task c)) (hi : i ∉ c.Cs) :
    Leads zero key calm ω (fun st => Early key ω r t pk i 0 (fun _ _ => none) st ∧ st.record.batches = [])
      (Stands key ω (ridOf r t) pk (sole i r ⟨[ofFn (dig 0)], 1, []⟩) (fresh r t .start)) :=
  ((starts steps hp ht).trans (enrols steps hp hi).leads).trans ((nonces steps hi).leads.trans (.of_le fun _ a => a.1.stands a.2))
theorem slice_nonces {M : ℕ} (f : Fin M → Bytes) (h : ∀ a, (f a).length = 64) (a : Fin M) : ((ofFn f).flatten.drop (64 * a)).take 64 = f a := by
  induction M with
  | zero => exact a.elim0
  | succ M ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun a => ?_) a
    · simp [← h 0]
    · rw [Fin.val_succ, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, ← h 0, List.drop_left, h 0]
      exact ih _ (fun _ => h _) a
attribute [local irreducible] Does send in
/-- **The batch passes.** -/
theorem batch_passes [Wide] (ht : t.val = 1) {sg} : Leads zero key calm ω (Stands key ω (ridOf r t) pk sg (fresh r t .start))
    (Done key ω (ridOf r t) pk sg fun D => ∃ o, Engine.Witness.OutsFor c.p.D₀ (Circuit.groups LinearMap.id t.val (GyreHelped.expand pk.1)
      ((own c).lanes ω c.k r (Engine.Witness.ridDealing (ridOf r t)) 0)).run.2 o ∧
      ∀ j, nodeOf GyreHelped.expand (own c) ω (ridOf r t) pk j D = .pass fun b => (o b).map (evalAt (helperPt j))) := by
  have first := sweep (key := key) (ω := ω) (rid := ridOf r t) (pk := pk) (sg := sg) (fun n b => steps _) rid_inj (e := fresh r t .start) (e' := fresh r t .nonces)
    (fun _ => True) (fun _ _ _ _ => trivial) (fun _ => ofFn (task c)) (fun _ => by simp [GyreHelped.Small]) fun j hj st pts g a _ e => by
      unfold round; simp only [fresh, if_true]; exact does_pure ⟨rfl, pts, _, rfl⟩
  obtain ⟨b, lb, cut⟩ : ∃ b : Bytes, b.length = 64 * c.M ∧ ∀ a : Fin c.M, (b.drop (64 * a)).take 64 = ofFn (nonceAt (rank c.Ch a) (task c)) :=
    ⟨(ofFn fun a : Fin c.M => ofFn (nonceAt (rank c.Ch a) (task c))).flatten, by simp [List.length_flatten, List.map_ofFn, List.sum_ofFn, Nat.mul_comm],
      slice_nonces steps _ fun _ => List.length_ofFn⟩
  have tr := trace_sign GyreHelped.expand (own c) ω c.ok (coin := coins (ridOf r t)) (fun _ _ => calm_off _) (rid := ridOf r t) ht pk
  refine ((Leads.of_le fun _ a => ⟨a, trivial⟩).trans first).trans ((Leads.of_le fun _ a => ⟨a, trivial⟩).trans
    ((drive (fun n b => steps _) rid_inj tr (fun _ h => by cases h) 0 (by simp [Engine.Witness.Desk.empty])).1
      (nice_first _ ht) _ (fun _ => True) (fun _ => b) (fun _ _ _ _ => trivial)
      (fun _ => by have := c.valid.2.2.1.2; show b.length < _; omega) fun j hj st pts g a _ e Ψ h => ?_))
  have ns : (fun a : Fin c.M => listed (task c) ((b.drop (64 * a)).take 64)) = (ridOf r t).nonces :=
    funext fun a => by rw [cut]; exact Fin.ext ((listed_own (big (rank_small a)).1 _).trans (rid_val a).symm)
  have cj := cut j
  rw [rid_val] at h ⊢
  refine does_join rfl lb cj ?_ fun s' => h s' none
  rw [show (fresh r t .nonces j pts).given.2 = task c from rfl, ns, ent, rid_val]
  generalize (ridOf r t).nonces = x
  simp only [fresh, ridOf, Engine.Witness.Desk.empty, Helper.new, List.map_nil]
end Refine.GyreHelpedBatch.Play.Witness
