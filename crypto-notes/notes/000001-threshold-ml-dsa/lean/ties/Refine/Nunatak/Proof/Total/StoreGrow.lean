import Refine.Nunatak.Proof.Party.Keep
/-! # The names and the model's records grow by a new batch -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

theorem look {α β : Type} [BEq α] [LawfulBEq α] {l m : List α} {s s' : List β} (len : l.length = s.length) {id : α} {r : β}
    (h : s[l.idxOf id]? = some r) : id ∈ l ∧ (l ++ m).idxOf id = l.idxOf id ∧ (s ++ s')[l.idxOf id]? = some r := by
  have lt := (List.getElem?_eq_some_iff.1 h).1
  have mem := List.idxOf_lt_length_iff.1 (len ▸ lt)
  exact ⟨mem, List.idxOf_append_of_mem mem, (List.getElem?_append_left lt).trans h⟩
theorem look_new {β : Type} {l : List Name} {s : List β} (len : l.length = s.length) {sid : Bytes} (new : ∀ id ∈ l, id.1 ≠ sid)
    {n j : ℕ} (hj : j < n) (f : ℕ → β) :
    (s ++ (List.range n).map f)[(l ++ (List.range n).map (sid, ·)).idxOf (sid, j)]? = some (f j) := by
  have d : ((List.range n).map (sid, ·)).Nodup := List.nodup_range.map fun _ _ e => (Prod.mk.inj e).2
  have e : ((List.range n).map (sid, ·)).idxOf (sid, j) = j := by
    have := d.idxOf_getElem j (by simpa)
    rwa [List.getElem_map, List.getElem_range] at this
  rw [List.idxOf_append_of_notMem fun h => new _ h rfl, e, len, List.getElem?_append_right (by omega)]
  simp [hj]
theorem nodup_new {l : List Name} (h : l.Nodup) {sid : Bytes} (new : ∀ id ∈ l, id.1 ≠ sid) (n : ℕ) :
    (l ++ (List.range n).map (sid, ·)).Nodup :=
  List.nodup_append.2 ⟨h, List.nodup_range.map fun _ _ e => (Prod.mk.inj e).2, fun a ha b hb e => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb; exact new a ha (by rw [e])⟩

/-- The notes with the names of a new batch of f fresh nonces and a attempts, and its link. -/
def Wire.Notes.more (N : Notes) (sid : Bytes) (ρ : Roles) (f a : ℕ) (v : Bytes) : Notes := { N with
  names := ⟨N.names.batches ++ [sid], N.names.nonces ++ (List.range f).map fun j => ((sid, j), ρ),
    N.names.attempts ++ (List.range a).map (sid, ·), N.names.plans⟩
  link := update N.link sid v }
/-- The state with the records of a new batch. -/
def moreRecords (st : MState) (B : BatchRec) (ns : List Protocol.NonceRec) (rs : List (Protocol.AttemptRec etaMac)) : MState :=
  { st with batches := st.batches ++ [B], nonces := st.nonces ++ ns, attempts := st.attempts ++ rs }
theorem more_nonces (N : Notes) (sid ρ f a v) :
    (N.more sid ρ f a v).names.nonces.map (·.1) = N.names.nonces.map (·.1) ++ (List.range f).map (sid, ·) := by
  simp [Notes.more, Function.comp_def]

variable {O : Oracles} {K : Keys} {p : Party} {x : nunatak.party.Party} {N : Notes} {st : MState}
theorem Tracks.more (T : Tracks O K p x N st) {sid : Bytes} {ρ : Roles} {f a : ℕ} (v : Bytes) (B : BatchRec)
    (F : ℕ → Protocol.NonceRec) (A : ℕ → Protocol.AttemptRec etaMac) (hF : ∀ j, (F j).roles = ρ ∧ ∀ i, (F j).live i = none)
    (nb : sid ∉ N.names.batches) (nn : ∀ id ∈ N.names.nonces.map (·.1), id.1 ≠ sid) (na : ∀ id ∈ N.names.attempts, id.1 ≠ sid) :
    Tracks O K p x (N.more sid ρ f a v) (moreRecords st B ((List.range f).map F) ((List.range a).map A)) := by
  obtain ⟨M, S⟩ := T
  obtain ⟨d₁, d₂, d₃, lb, ln', la⟩ := S.names
  have ln : (N.names.nonces.map (·.1)).length = st.nonces.length := by simpa using congrArg List.length ln'
  set N' := N.more sid ρ f a v
  set st' := moreRecords st B ((List.range f).map F) ((List.range a).map A)
  have hb {s b} (h : st.batches[N.names.batch s]? = some b) :
      st'.batches[N'.names.batch s]? = some b ∧ N'.link s = N.link s := by
    obtain ⟨u, w, z⟩ := look (m := [sid]) (s' := [B]) lb h
    exact ⟨(congrArg (st'.batches[·]?) w).trans z, update_of_ne (by rintro rfl; exact nb u) _ _⟩
  have hn {id k} (h : st.nonces[N.names.nonce id]? = some k) :
      N'.names.nonce id = N.names.nonce id ∧ st'.nonces[N'.names.nonce id]? = some k := by
    obtain ⟨-, w, z⟩ := look (m := (List.range f).map (sid, ·)) (s' := (List.range f).map F) ln h
    have e : N'.names.nonce id = N.names.nonce id := (congrArg (List.idxOf id) (more_nonces ..)).trans w
    exact ⟨e, e ▸ z⟩
  have ha {id r} (h : st.attempts[N.names.attempt id]? = some r) :
      N'.names.attempt id = N.names.attempt id ∧ st'.attempts[N'.names.attempt id]? = some r := by
    obtain ⟨-, w, z⟩ := look (m := (List.range a).map (sid, ·)) (s' := (List.range a).map A) la h
    exact ⟨w, (congrArg (st'.attempts[·]?) w).trans z⟩
  have hf {id r} (h : st.find (N.names.attempt id) = some r) :
      N'.names.attempt id = N.names.attempt id ∧ st'.find (N'.names.attempt id) = some r := by
    obtain ⟨u, w⟩ := find_iff.1 (show _ = some (r.1, r.2) from h)
    exact ⟨(ha u).1, find_iff.2 ⟨(ha u).2, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 w).1).trans w⟩⟩
  refine ⟨⟨M.number, M.pieces, M.key, M.marks, fun b h => ?_, fun m h => ?_, fun t m h => ?_, ?_⟩,
    ⟨?_, S.apart, S.counts, fun m h => ?_, fun t m h => ?_, fun z h => ?_, fun k r h i j u w => ?_⟩⟩
  · obtain ⟨C, e, i, H⟩ := M.batches b h
    exact ⟨C, (hb e).1, i, H.roles, H.tags, H.key, (hb e).2.trans H.link⟩
  · obtain ⟨k, e, H⟩ := M.nonces m h
    exact ⟨k, (hn e).2, H⟩
  · obtain ⟨b, u, r, e, w, H⟩ := M.attempts t m h
    exact ⟨b, u, r, (ha e).2, (hb w.symm).1.symm, H⟩
  · have s := M.session
    show match x.signing, (N.party p).session with | some y, some z => _ | none, none => True | _, _ => False
    rcases e₁ : x.signing with _ | s₁ <;> rcases e₂ : (N.party p).session with _ | z <;> simp only [e₁, e₂] at s ⊢
    refine ⟨s.notes, s.key, ⟨s.batches.1, fun u hu => ?_⟩, s.steps.imp fun _ _ h => h.imp_right ?_⟩
    · obtain ⟨b, e, w₁, w₂, w₃, w₄, w₅⟩ := s.batches.2 u hu
      obtain ⟨C, e', -⟩ := M.batches b (List.mem_of_getElem? e)
      exact ⟨b, e, w₁, w₂, w₃, w₄, w₅.trans (hb e').2.symm⟩
    · rintro ⟨t, ht, r, e, H⟩
      exact ⟨t, ht, r, (hf e).2, H⟩
  · refine ⟨List.nodup_append.2 ⟨d₁, by simp, fun u hu w hw e => nb (by rw [← List.mem_singleton.1 hw, ← e]; exact hu)⟩,
      by rw [more_nonces]; exact nodup_new d₂ nn f, nodup_new d₃ na a, by simp [N', st', Notes.more, moreRecords, lb], ?_,
      by simp [N', st', Notes.more, moreRecords, la]⟩
    simp [N', st', Notes.more, moreRecords, ln', Function.comp_def, fun j => (hF j).1]
  · obtain ⟨k, e, H⟩ := S.nonces m h
    exact ⟨k, (hn e).2, H⟩
  · obtain ⟨m', u, r, e, w₁, w₂, H⟩ := S.attempts t m h
    obtain ⟨k, e', -⟩ := S.nonces m' (List.mem_of_getElem? u)
    exact ⟨m', u, r, (ha e).2, w₁, w₂.trans (hn e').1.symm, H⟩
  · obtain ⟨w₁, w₂, w₃, w₄, w₅⟩ := S.session z h
    refine ⟨w₁, w₂, w₃, w₄, fun u hu t ht => ?_⟩
    obtain ⟨a₁, a₂, a₃, r, e, H⟩ := w₅ u hu t ht
    exact ⟨a₁, a₂, a₃, r, (hf e).2, (hf e).1 ▸ H⟩
  · by_cases lt : k < st.nonces.length
    · obtain ⟨z, hz, s, hs, t, ht, rfl, g⟩ := S.live k r ((List.getElem?_append_left lt).symm.trans h) i j u w
      obtain ⟨r', e, g⟩ := Option.map_eq_some_iff.1 g
      exact ⟨z, hz, s, hs, t, ht, (ha e).1.symm, by rw [← (ha e).1, (ha e).2]; exact congrArg some g⟩
    · have : r ∈ (List.range f).map F :=
        List.mem_of_getElem? ((List.getElem?_append_right (Nat.le_of_not_lt lt)).symm.trans h)
      obtain ⟨j', -, rfl⟩ := List.mem_map.1 this
      rw [(hF j').2] at w; cases w

theorem exists_roles {r : nunatak.Roles} (h : Valid r) : ∃ ρ : Roles, IsRoles r ρ := by
  obtain ⟨a, b, c, d, e, g⟩ := h
  have d' : r.dealer.val ≠ r.first.val := fun u => d (UScalar.eq_of_val_eq u)
  have e' : r.dealer.val ≠ r.second.val := fun u => e (UScalar.eq_of_val_eq u)
  have g' : r.first.val ≠ r.second.val := fun u => g (UScalar.eq_of_val_eq u)
  refine ⟨.ofBijective ![⟨_, a⟩, ⟨_, b⟩, ⟨_, c⟩] (Finite.injective_iff_bijective.1 fun u w => ?_), rfl, rfl, rfl⟩
  fin_cases u <;> fin_cases w <;> simp [Fin.ext_iff] <;> omega

/-- A batch with well-formed tags is prepared in a larger state of the model. -/
theorem prepared_more (T : Tracks O K p x N st) {y : nunatak.engine.Prepared} (hv : nunatak.engine.Plan.valid y.plan = ok true)
    (count : x.batches.val.length < 2 ^ 20) (cn : x.nonces.val.length ≤ 2 ^ 26) (ca : x.attempts.val.length ≤ 2 ^ 26)
    (role : y.plan.roles.first = x.number ∨ y.plan.roles.second = x.number)
    (lg : y.rounding.val.length = y.plan.fresh.val) (hg : ∀ g ∈ y.rounding.val, ∃ G : Vec 5 (ZMod 8), Rust.Below 8 g.val G)
    (lw : y.masked.val.length = y.plan.attempts.val.length)
    (hw : ∀ w ∈ y.masked.val, ∃ W : Vec 6 (ZMod 16), Rust.Below 16 w.val W) {U : Fin 256 → Tag} {τs : List (Tag × Tag × GF)}
    (lτ : τs.length = y.plan.attempts.val.length) (tags : bytes y.tags.val = (List.ofFn fun k => tagBytes (U k)).flatten ++
      τs.flatMap fun τ => fieldBytes τ.2.2 ++ tagBytes τ.1 ++ tagBytes τ.2.1)
    (nb : bytes y.sid.val ∉ N.names.batches) (nn : ∀ id ∈ N.names.nonces.map (·.1), id.1 ≠ bytes y.sid.val)
    (na : ∀ id ∈ N.names.attempts, id.1 ≠ bytes y.sid.val) (ob : bytes y.sid.val ∉ (N.party p).batches.map (·.1))
    (om : ∀ m ∈ (N.party p).nonces, m.id.1 ≠ bytes y.sid.val) :
    ∃ ρ v st' i B ns rs, let N' := N.more (bytes y.sid.val) ρ y.plan.fresh.val y.plan.attempts.val.length v
      Tracks O K p x N' st' ∧ IsPrepared O K p x N' st' y i B ns rs := by
  obtain ⟨ρ, hρ⟩ := exists_roles (plan_valid hv).1
  obtain ⟨i, hi⟩ : ∃ i, ρ (roleOf i) = p := by
    have := T.1.number
    rcases role with e | e
    exacts [⟨0, Fin.ext (hρ.2.1.symm.trans (e ▸ this))⟩, ⟨1, Fin.ext (hρ.2.2.symm.trans (e ▸ this))⟩]
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Vec 5 (ZMod 8), ∀ j < y.plan.fresh.val, Rust.Below 8 (y.rounding.val[j]!).val (G j) := by
    refine Classical.skolem (p := fun j G => j < y.plan.fresh.val → Rust.Below 8 (y.rounding.val[j]!).val G).1 fun j => ?_
    by_cases h : j < y.plan.fresh.val
    · obtain ⟨G, e⟩ := hg _ (List.getElem_mem (lg ▸ h))
      exact ⟨G, fun _ => by rw [getElem!_pos y.rounding.val j (lg ▸ h)]; exact e⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Vec 6 (ZMod 16), ∀ t < y.plan.attempts.val.length,
      Rust.Below 16 (y.masked.val[t]!).val (W t) := by
    refine Classical.skolem (p := fun t W => t < y.plan.attempts.val.length → Rust.Below 16 (y.masked.val[t]!).val W).1
      fun t => ?_
    by_cases h : t < y.plan.attempts.val.length
    · obtain ⟨W, e⟩ := hw _ (List.getElem_mem (lw ▸ h))
      exact ⟨W, fun _ => by rw [getElem!_pos y.masked.val t (lw ▸ h)]; exact e⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  set sid := bytes y.sid.val
  let k := K.pair (ρ (roleOf i.rev))
  let v : Bytes := .ofFn (O.link (K.pair (ρ 0)) sid)
  let N' := N.more sid ρ y.plan.fresh.val y.plan.attempts.val.length v
  let B : BatchRec := ⟨ρ, fun _ => (O.chi k sid, O.keyMasks k sid), fun _ => U⟩
  let F (j : ℕ) : Protocol.NonceRec :=
    ⟨ρ, fun J => O.nonce (K.pair (ρ (lacking J))) sid j, G j, fun _ => none, fun _ => false⟩
  let A (t : ℕ) : Protocol.AttemptRec etaMac :=
    ⟨B, N'.names.nonce (((List.range y.plan.fresh.val).map (sid, ·) ++ y.plan.old.val.map oldName)[
        (y.plan.attempts.val[t]!).val]!), fun J => O.attempt (K.pair (ρ (lacking J))) sid t, fun _ => O.eta k sid t, W t,
      fun _ => ((O.masks k sid t).1, (O.masks k sid t).2, O.etaKey k sid t), fun _ => τs.getD t (0, 0, 0), fun _ => none,
      fun _ => none, none, none, none, none, none, false⟩
  obtain ⟨-, -, -, lb, ln', la⟩ := T.2.names
  have ln : (N.names.nonces.map (·.1)).length = st.nonces.length := by simpa using congrArg List.length ln'
  refine ⟨ρ, v, _, i, B, (List.range y.plan.fresh.val).map F, (List.range y.plan.attempts.val.length).map A,
    T.more v B F A (fun _ => ⟨rfl, fun _ => rfl⟩) nb nn na, ⟨hv, ob, om, count, cn, ca⟩,
    ⟨?_, fun tg h => ⟨⟨hρ, hi⟩, h, rfl, update_self ..⟩⟩, ⟨by simp, by simp [lg], fun j n h => ?_⟩,
    ⟨by simp, by simp [lw], fun t r h => ?_⟩, ?_⟩
  · show (st.batches ++ [B])[(N.names.batches ++ [sid]).idxOf sid]? = some B
    rw [List.idxOf_append_of_notMem nb, lb]; simp
  · have hj : j.val < y.plan.fresh.val := by simpa using (List.getElem?_eq_some_iff.1 h).1
    obtain rfl : F j.val = n := by simpa [hj] using h
    refine ⟨?_, rfl, rfl, ⟨hρ, hi⟩, fun _ _ => rfl, hG _ hj⟩
    rw [Names.nonce, more_nonces]; exact look_new ln nn hj F
  · have ht : t.val < y.plan.attempts.val.length := by simpa using (List.getElem?_eq_some_iff.1 h).1
    obtain rfl : A t.val = r := by simpa [ht] using h
    refine ⟨look_new la na ht A, rfl, rfl, by simp [A, N', sid], fun m e₁ e₂ a b c => ?_⟩
    exact ⟨fun _ _ => by rw [e₁], by rw [e₁], by rw [e₁]; exact rfl, by rw [e₂]; exact hW _ ht, a, b, c⟩
  · have e : τs = (List.range y.plan.attempts.val.length).map (τs.getD · (0, 0, 0)) :=
      List.ext_getElem (by simp [lτ]) fun t a b => by simp [a]
    rw [tags, dealtTags, e, List.flatMap_map, List.flatMap_map]

end Refine.Nunatak
