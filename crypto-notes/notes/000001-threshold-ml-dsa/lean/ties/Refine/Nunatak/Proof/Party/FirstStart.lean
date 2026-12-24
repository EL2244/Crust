import Refine.Nunatak.Proof.Party.End
import Refine.Nunatak.Proof.ItemsFirst
import Refine.Nunatak.Proof.Steps
import Refine.Nunatak.Proof.Wipe
/-! # E₁ starts a set of attempts -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

variable {O : Oracles} {K : Keys} {p : Party} {x x' : nunatak.party.Party} {y y' : nunatak.party.Signing} {z z' : Session}
  {N N' : Notes} {st st' : MState}
/-- Attempt t may start in the session z. -/
def Free (n : Note) (z : Session) (t : ℕ) : Prop := t < n.attempts.length ∧ n.attempts[t]!.used = false ∧
  n.spent t = false ∧ n.busy t = false ∧ n.roles t = some z.roles
theorem picks_free (n : Note) (z : Session) : (∀ t ∈ picks n z, Free n z t ∧ z.width ≠ 0) ∧
    (picks n z).Pairwise (fun u t => n.attempts[u]!.nonce ≠ n.attempts[t]!.nonce) ∧ (picks n z).length ≤ n.attempts.length := by
  unfold picks
  suffices h : ∀ k ≤ n.attempts.length, let l := (List.range k).foldl (fun picked t =>
      if picked.length < z.width ∧ n.attempts[t]!.used = false ∧ n.spent t = false ∧ n.busy t = false ∧ ¬ n.Named t ∧
        n.roles t = some z.roles ∧ ∀ u ∈ picked, n.attempts[u]!.nonce ≠ n.attempts[t]!.nonce then picked ++ [t] else picked) []
      (∀ t ∈ l, Free n z t ∧ z.width ≠ 0) ∧ l.Pairwise (fun u t => n.attempts[u]!.nonce ≠ n.attempts[t]!.nonce) ∧
        l.length ≤ k from h _ le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, b, c⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split
    · rename_i o
      refine ⟨fun t ht => ?_, List.pairwise_append.2 ⟨b, by simp, fun u hu t ht => ?_⟩, by rw [List.length_append, List.length_singleton]; omega⟩
      · rcases List.mem_append.1 ht with e | e
        · exact a t e
        · obtain rfl : t = k := by simpa using e
          exact ⟨⟨hk, o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2.2.1⟩, by omega⟩
      · obtain rfl : t = k := by simpa using ht
        exact o.2.2.2.2.2.2 u hu
    · exact ⟨a, b, by omega⟩
theorem Free.use {n n' : Note} {t u : ℕ} (h : Free n z u) (e : n.attempts[t]!.nonce ≠ n.attempts[u]!.nonce)
    (a : n'.batches = n.batches) (b : n'.attempts = (n.use t).attempts) (c : n'.nonces = (n.use t).nonces)
    (d : z'.roles = z.roles) : Free n' z' u := by
  have ne : u ≠ t := fun w => e (w ▸ rfl)
  have g : n'.attempts[u]! = n.attempts[u]! := by rw [b, use_get, if_neg (fun w => ne w.1)]
  have g' : n'.nonces[n.attempts[u]!.nonce]? = n.nonces[n.attempts[u]!.nonce]? := by
    have : (n.use t).nonces = n.nonces.modify n.attempts[t]!.nonce ({ · with busy := true }) :=
      congrArg (List.modify _ · _) (use_nonce n t t)
    rw [c, this, List.getElem?_modify]; simp only [if_neg e]; cases n.nonces[n.attempts[u]!.nonce]? <;> rfl
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨by rw [b, use_length]; exact h₁, g ▸ h₂, ?_, ?_, ?_⟩
  · simpa only [Note.spent, g, g'] using h₃
  · simpa only [Note.busy, g, g'] using h₄
  · simpa only [Note.roles, g, a, d] using h₅
/-- In a session of width above zero the party is E₁. -/
theorem Placed.first {n M t m r k i} (S : Sound p n M st) (hz : n.session = some z) (w : z.width ≠ 0)
    (roles : n.roles t = some z.roles) (P : Placed p n M st t m r k i) : i = 0 ∧ IsRoles z.roles k.roles := by
  have e : m.roles = z.roles := Option.some.inj (P.roles.1.symm.trans roles)
  have a := (S.session z hz).2.1
  rw [if_neg w] at a
  have b := e ▸ P.roles.2.1
  exact ⟨signer_unique P.roles.2.2.2 (Fin.ext (b.2.1.symm.trans a)), b⟩
theorem Sound.caps {n M} (S : Sound p n M st) (m : Marks x n) : x.batches.val.length ≤ 2 ^ 20 ∧
    x.attempts.val.length ≤ 2 ^ 27 ∧ ∀ z ∈ n.session, z.steps.length ≤ 2 ^ 27 := by
  obtain ⟨b, -, c⟩ := S.counts
  obtain ⟨d, -, e⟩ := m.length
  have := List.countP_le_length (p := fun a : AttemptNote => a.used) (l := n.attempts)
  refine ⟨e ▸ c, by omega, fun z hz => ?_⟩
  have := (S.session z hz).2.2.2.1; omega
/-- The items that a call has made so far. -/
def Made (out : alloc.vec.Vec (alloc.vec.Vec U8)) (l : List Bytes) : Prop :=
  out.val.map (bytes ·.val) = l ∧ ∀ v ∈ out.val, v.val.length < 2 ^ 14
theorem Made.push {out out' l} {v : alloc.vec.Vec U8} (h : Made out l) (e : out'.val = out.val ++ [v])
    (s : v.val.length < 2 ^ 14) : Made out' (l ++ [bytes v.val]) :=
  ⟨by simp [e, h.1], fun w hw => by
    rcases List.mem_append.1 (e ▸ hw) with a | a
    exacts [h.2 w a, by rw [List.mem_singleton.1 a]; exact s]⟩
theorem Made.length {out l} (h : Made out l) : out.val.length = l.length := by simp [← h.1]
theorem Made.message {out l} (w : Words64) (h : Made out l) (s : l.length < 2 ^ 42) (new : Bool) :
    nunatak.party.items_message new out.deref ⦃ r => bytes r.val = frame (if new then 1 else 0) l ⦄ := by
  have := List.sum_le_card_nsmul (out.val.map (·.val.length)) (2 ^ 14) fun a ha => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha; exact (h.2 v hv).le
  have l := h.length
  have dv : out.deref.val = out.val := by simp
  refine WP.spec_mono (items_message_spec new out.deref ?_) fun r e => by rw [e, ← h.1, dv]
  simp only [List.length_map, smul_eq_mul] at this
  rw [room64 w, dv]; omega

theorem wiped_change {Z : Type} (i : zeroize.Zeroize Z) (x : Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i ⟨x⟩ = ok (x, fun y => ⟨y⟩) := rfl
theorem sat_add64 (x y : U64) : (core.num.U64.saturating_add x y).val = min (x.val + y.val) (2 ^ 64 - 1) := by
  show (BitVec.ofNat 64 (min (UScalar.max .U64) (x.val + y.val))).toNat = _
  have hm : UScalar.max .U64 = 2 ^ 64 - 1 := by simp; scalar_tac
  rw [BitVec.toNat_ofNat, hm, Nat.mod_eq_of_lt (by omega)]
  omega

variable [nunatak.Ext]
theorem start_one_spec (w : Words64) (R : Runs O) (h : Mid O K p x y z N st) (S : Sound p (N.party p) N.names st) (t : Usize)
    (f : Free (N.party p) z t.val) (width : z.width ≠ 0) {out l} (made : Made out l) (len : l.length < 2 ^ 42) :
    nunatak.party.Party.start_one x y t out ⦃ r x' y' out' => r = .Ok () ∧ Like x x' ∧ ∃ b z' N' st',
      sem (alone K) (startOne O.mac p z.msg t.val) N st = pure ((.ok b, N'), st') ∧ Mid O K p x' y' z' N' st' ∧
      Sound p (N'.party p) N'.names st' ∧ Made out' (l ++ [b]) ∧ (z'.msg = z.msg ∧ z'.roles = z.roles ∧ z'.width = z.width) ∧
      (N'.party p).batches = (N.party p).batches ∧ (N'.party p).attempts = ((N.party p).use t.val).attempts ∧
      (N'.party p).nonces = ((N.party p).use t.val).nonces ⦄ := by
  obtain ⟨lt, unused, unspent, idle, roles⟩ := f
  obtain ⟨m, r, k, i, P⟩ := S.placed lt
  obtain ⟨rfl, isRoles⟩ := P.first S h.note width roles
  obtain ⟨free, live⟩ := P.spent (by simpa only [Note.spent, P.note, Option.elim] using unspent)
  replace live := live (by simpa only [Note.busy, P.note, Option.elim] using idle)
  have E := startOne_eq (mac := O.mac) (msg := z.msg) (Answers.alone (K := K) P.find P.roles.2.2.2) (P.used unused) free live
  have F := startOut_fine (mac := O.mac) (c' := peer k 0) (K := K) S h.note lt unused roles P free live
  obtain ⟨c₁, c₂, c₄⟩ := S.caps h.base.marks
  have c₅ : y.steps.val.length ≤ 2 ^ 27 := h.session.steps.length_eq ▸ c₄ z h.note
  have room := room64 w
  have lx : t.val < x.attempts.val.length := h.base.marks.length.1 ▸ lt
  have rg := h.base.ranges S
  unfold nunatak.party.Party.start_one
  simp only [wiped_new, wiped_read, bind_tc_ok]
  step with vec_change x.attempts t lx as ⟨a, back, ea, e₁⟩
  replace e₁ := e₁ ({ · with used := true })
  generalize back _ = v at *
  have lv : t.val < v.val.length := by rw [e₁]; simpa using lx
  have gv : v.val[t.val] = { a with used := true } := by simp [e₁, ea]
  have ra := rg a (ea ▸ List.getElem_mem _)
  step as ⟨a₁, ea₁⟩
  rw [gv] at ea₁; subst ea₁
  step with vec_change x.nonces a.nonce ra.2 as ⟨nm, back₁, _, e₂⟩
  simp only [Std.lift, bind_tc_ok]
  have em := sat_add64 x.made 1#u64
  generalize core.num.U64.saturating_add x.made 1#u64 = made' at *
  replace e₂ := e₂ ({ · with busy := true })
  generalize back₁ _ = v₁ at *
  step as ⟨a₂, ea₂⟩
  rw [gv] at ea₂; subst ea₂
  obtain ⟨m₁, l₁⟩ := h.base.marks.used (x' := { x with attempts := v, made := made' }) e₁ rfl
  obtain ⟨m₂, l₂⟩ := m₁.mark (x' := { x with nonces := v₁, attempts := v, made := made' }) lv id (fun _ => true)
    (by rw [e₂, nonceAt_eq _ lv, gv]; rfl) rfl
  have like := l₁.trans l₂
  generalize ex : ({ x with nonces := v₁, attempts := v, made := made' } : nunatak.party.Party) = x₁ at *
  let N₁ := N.upd p fun n => { n.use t.val with made := min (n.made + 1) (2 ^ 64 - 1) }
  have m₃ : Marks x₁ (N₁.party p) := by
    rw [upd_party, ← h.base.marks.2.1, ← show made'.val = min (x.made.val + 1) (2 ^ 64 - 1) from em]; exact m₂
  have h₁ : Mid O K p x₁ y z N₁ st := h.keep like m₃ rfl rfl (.refl st none) (by rw [upd_party]; exact h.note) rfl
    ⟨rfl, rfl, rfl⟩ h.session.notes.2.2.2.1 (h.steps_keep like m₃ rfl (.refl st none) fun _ _ _ _ => by simp)
  have s₁ : Sited p (N₁.party p) N₁.names st t.val r k 0 := P.sited.like h.base.marks m₃ like lx
  have id₁ : (N₁.party p).id t.val = (N.party p).id t.val := id_of_marks h.base.marks m₃ like _
  have g₁ : x₁.attempts.val[t.val]? = some { a with used := true } := by rw [← ex, ← gv]; exact List.getElem?_eq_getElem lv
  step with session_batch_mid R h₁ (like.fields.2.2.2.2.2.2.1 ▸ c₁) g₁ s₁ as ⟨b, y₁, h₂, ey, e, he, hb, sid⟩
  obtain ⟨lb, ge⟩ := List.getElem?_eq_some_iff.1 he
  step as ⟨e₀, bh, ee⟩
  rw [ge] at ee; subst ee
  step with held_mid R h₁.base t (like.length.1 ▸ lx) s₁ as ⟨hd, hh, number⟩
  obtain ⟨hk, pk⟩ := h₂.holdsKey isRoles P.roles.2.2.2
  have fm : bytes y₁.formatted.deref.val = z.msg := by simpa using h₂.session.notes.1
  have lm : y₁.formatted.deref.val.length < 2 ^ 30 := by have := h₂.session.notes.2.2.2.2; rw [← fm] at this; simpa using this
  step with (steps (K.at r k) (N₁.linkAt O.mac p t.val) R.mac).start y₁.key bh hd _ hk hb hh lm as ⟨s, msg, res, er, em', hs, mt⟩
  subst er
  have link : N₁.linkAt O.mac p t.val = N.linkAt O.mac p t.val := by simp only [Notes.linkAt, id₁]; rfl
  rw [sid, number, fm, id₁, link] at em' hs
  have ys : y₁.steps = y.steps := by rw [← ey]
  step as ⟨v₂, ev₂⟩
  have h4 : ∀ y, (core.num.U32.to_le_bytes y).val.length = 4 := by simp
  step as ⟨a₃, ea₃⟩
  rw [gv] at ea₃; subst ea₃
  step as ⟨bt, eb⟩
  step as ⟨t₁, et₁⟩
  try (case h => simp [alloc.slice.Slice.into_vec, Array.make]; omega)
  step as ⟨a₄, ea₄⟩
  rw [gv] at ea₄; subst ea₄
  step as ⟨t₂, et₂⟩
  try (case h => simp [et₁, alloc.slice.Slice.into_vec, Array.make]; omega)
  have lmsg : msg.val.length = 832 := by simpa [step1] using congrArg List.length em'
  step as ⟨t₃, et₃⟩
  try (case h => simp [et₂, et₁, alloc.slice.Slice.into_vec, Array.make, lmsg]; omega)
  have lo := made.length
  step as ⟨out', eo⟩
  have idv : (N.party p).id t.val = (bytes bt.sid.val, a.number.val) := by
    have g := h.base.marks.get (List.getElem?_eq_getElem lx)
    have u : (N.party p).batches = _ := (congrArg (·.1) h.base.marks.1).symm
    rw [← ea] at g
    simp [Note.id, g, u, marks, ra.1, eb]
  have l64 : ((N.party p).id t.val).1.length = 64 := by simp [idv]
  have bytes₃ : bytes t₃.val = 0 :: (((N.party p).id t.val).1 ++ le 4 ((N.party p).id t.val).2 ++ le 4 msg.val.length ++
      bytes msg.val) := by
    rw [et₃, et₂, et₁, idv]
    simp [alloc.slice.Slice.into_vec, Array.make, u32_to_le, global_simps]
    rfl
  let log := header ((N.party p).id t.val).1 ((N.party p).id t.val).2 z.msg
  refine ⟨like, _, { z with steps := z.steps ++ [.started t.val (log ++ step1 (K.at r k) (N.linkAt O.mac p t.val) log)] }, _, _, E, ?_, F, ?_, rfl, rfl, rfl, by simp [startOut]; rfl,
    by simp [startOut]; rfl, by simp [startOut]; rfl⟩
  · have kp := Keeps.put P.find (r' := { r with message := update r.message 0 (some z.msg), sent1 := some (r.eta 0, (r.tag 0).2.2) })
      (k' := k.serve 0 (some (N.names.attempt ((N.party p).id t.val)))) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
      (if (peer k 0).At k.roles 2 then [(z.msg, none)] else []) none fun _ => rfl
    have m₄ : Marks x₁ ((startOut O.mac (peer k 0) K p r k N st z.msg t.val).1.2.party p) := by
      simp only [startOut, upd_party, N₁] at m₃ ⊢; exact m₃
    refine h₂.keep (.refl x₁) m₄ rfl rfl kp (by simp [startOut, Note.onSteps, Note.inSession, h.note, log]) rfl ⟨rfl, rfl, rfl⟩
      h₂.session.notes.2.2.2.1 ?_
    show List.Forall₂ _ v₂.val _
    rw [ev₂]
    refine List.rel_append (h₂.steps_keep (.refl x₁) m₄ rfl kp fun _ _ _ _ => by simp) (.cons (.inr ⟨t.val, rfl, ?_⟩) .nil)
    have id₄ := (id_of_marks m₃ m₄ (.refl x₁) t.val).trans id₁
    rw [id₄]
    refine ⟨_, find_put P.find rfl, rfl, ⟨by rw [mt.1, sid, id₁], by rw [mt.2, pk], ?_⟩, ?_⟩
    · simp [step1, log, l64]; omega
    · apply IsStarted.same (x := hs)
      exacts [⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩]
  · have := made.push eo (by have := congrArg List.length bytes₃; simp [l64, lmsg] at this; omega)
    rwa [bytes₃, ← bytes_length msg.val, em'] at this

theorem start_set_spec (w : Words64) (R : Runs O) (h : Mid O K p x y z N st) (S : Sound p (N.party p) N.names st) {out l}
    (made : Made out l) (len : l.length < 2 ^ 41) :
    nunatak.party.Party.start_set x y out ⦃ r x' y' out' => Like x x' ∧ ∃ l' z' N' st', (∃ c, r = .Ok c ∧ c.val = l'.length) ∧
      sem (alone K) (startSet O.mac p) N st = pure ((.ok l', N'), st') ∧ Mid O K p x' y' z' N' st' ∧
      Sound p (N'.party p) N'.names st' ∧ Made out' (l ++ l') ∧ l'.length ≤ 2 ^ 27 ∧ (l' = [] → x' = x ∧ N' = N ∧ st' = st) ⦄ := by
  obtain ⟨free, apart, count⟩ := picks_free (N.party p) z
  have c₂ := (S.caps h.base.marks).2.1
  rw [h.base.marks.length.1] at count
  unfold nunatak.party.Party.start_set startSet
  rw [sem_bind_ok _ _ _ (sem_me ..), h.note]
  step with picks_note x y _ z h.base.marks.1 h.base.marks.2.2 (h.base.ranges S) h.session.notes.2.1 h.session.notes.2.2.1 as ⟨y₁, picked, ey, ep⟩
  subst ey
  have lp : picked.val.length = (picks (N.party p) z).length := by simp [← ep]
  by_cases few : (picks (N.party p) z).length < z.width
  · rw [if_pos (by have := h.session.notes.2.1; scalar_tac)]
    exact WP.spec_ok _ |>.2 ⟨.refl x, [], z, N, st, ⟨_, rfl, rfl⟩, by simp only [if_pos few]; rfl, h, S, by simpa using made,
      by simp, fun _ => ⟨rfl, rfl, rfl⟩⟩
  rw [if_neg (by have := h.session.notes.2.1; scalar_tac)]
  simp only [if_neg few]
  generalize picks (N.party p) z = l₀ at *
  have loop : nunatak.party.Party.start_set_loop1 ⟨0#usize, picked.len⟩ x y₁ out picked true .Malformed ⦃ s =>
      s.2.2.2.1 = true ∧ Like x s.1 ∧ ∃ l' z' N' st', l'.length = l₀.length ∧
        sem (alone K) (l₀.mapM (startOne O.mac p z.msg)) N st = pure ((.ok l', N'), st') ∧ Mid O K p s.1 s.2.1 z' N' st' ∧
        Sound p (N'.party p) N'.names st' ∧ Made s.2.2.1 (l ++ l') ∧ (l' = [] → s.1 = x ∧ N' = N ∧ st' = st) ⦄ := by
    unfold nunatak.party.Party.start_set_loop1
    refine index_loop (fun s : Span × nunatak.party.Party × nunatak.party.Signing × alloc.vec.Vec (alloc.vec.Vec U8) × Bool × Abort =>
        nunatak.party.Party.start_set_loop1.body picked s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2)
      (fun i s => s.2.2.2.1 = true ∧ Like x s.1 ∧ ∃ l' z' N' st', l'.length = i ∧
        sem (alone K) ((l₀.take i).mapM (startOne O.mac p z.msg)) N st = pure ((.ok l', N'), st') ∧
        Mid O K p s.1 s.2.1 z' N' st' ∧ Sound p (N'.party p) N'.names st' ∧ Made s.2.2.1 (l ++ l') ∧
        (l' = [] → s.1 = x ∧ N' = N ∧ st' = st) ∧ (z'.msg = z.msg ∧ z'.roles = z.roles ∧ z'.width = z.width) ∧
        (∀ u : ℕ, (N'.party p).attempts[u]!.nonce = (N.party p).attempts[u]!.nonce) ∧ ∀ u ∈ l₀.drop i, Free (N'.party p) z' u)
      _ _ _ _ (by simp) ⟨rfl, .refl x, [], z, N, st, rfl, rfl, h, S, by simpa using made, fun _ => ⟨rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun u hu => (free u hu).1⟩ ?_ ?_
    · rintro i it it' ⟨x₁, y₂, o₁, b, why⟩ hi en ⟨rfl, like, l', z', N', st', ll, E, h', S', made', -, same, nonce, rest⟩
      have li : i.val < l₀.length := lp ▸ hi
      unfold nunatak.party.Party.start_set_loop1.body
      simp only [en, bind_tc_ok, if_true]
      step as ⟨t, et⟩
      have tv : t.val = l₀[i.val] := by simp [et, ← ep]
      have dr : l₀.drop i.val = t.val :: l₀.drop (i.val + 1) := by rw [tv, List.drop_eq_getElem_cons li]
      step with start_one_spec w R h' S' t (rest _ (dr ▸ .head _)) (same.2.2 ▸ (free _ (tv ▸ List.getElem_mem li)).2) made'
        (by simp; omega) as ⟨r, x₂, y₃, o₂, er, like', b, z'', N'', st'', E', h'', S'', made'', s₁, s₂, s₃, e₁, e₂, e₃⟩
      subst er
      refine WP.spec_ok _ |>.2 ⟨_, rfl, rfl, like.trans like', l' ++ [b], z'', N'', st'', by simp [ll], ?_, h'', S'',
        by simpa using made'', by simp, s₁.trans same.1, s₂.trans same.2.1, s₃.trans same.2.2,
        fun u => by rw [e₂, use_nonce, nonce], fun u hu => ?_⟩
      · rw [List.take_succ_eq_append_getElem li, sem_mapM_concat, sem_bind_ok _ _ _ E, ← tv, ← same.1, sem_bind_ok _ _ _ E']
        rfl
      · refine (rest u (dr ▸ .tail _ hu)).use ?_ e₁ e₂ e₃ s₂
        rw [nonce, nonce]
        have := (apart.sublist (List.drop_sublist i.val l₀))
        rw [dr] at this
        exact List.rel_of_pairwise_cons this hu
    · rintro it it' ⟨x₁, y₂, o₁, b, why⟩ en ⟨rfl, like, l', z', N', st', ll, E, h', S', made', none, -⟩
      unfold nunatak.party.Party.start_set_loop1.body
      simp only [en, bind_tc_ok]
      have e : picked.len.val = l₀.length := lp
      rw [e] at ll E
      exact WP.spec_ok _ |>.2 ⟨_, rfl, rfl, like, l', z', N', st', ll, by simpa using E, h', S', made', none⟩
  step with loop as ⟨x₁, y₂, o₁, b, why, eb, like, l', z', N', st', ll, E, h', S', made', none⟩
  subst eb
  exact WP.spec_ok _ |>.2 ⟨like, l', z', N', st', ⟨_, rfl, lp.trans ll.symm⟩, E, h', S', made', by omega, none⟩

end Refine.Nunatak
