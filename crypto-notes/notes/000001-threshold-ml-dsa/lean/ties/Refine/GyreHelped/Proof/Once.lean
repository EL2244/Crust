import Refine.GyreHelped.Proof.Sign
import Refine.GyreHelped.Witness.Encodings
/-! # Each name once -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP

variable (O : Oracles) {P : Setting}
/-- The names that a call adds, and those of a run. -/
def Signer.added (s : Signer P) (c : Call) : List Name := ((s.step O c).held.drop s.held.length).map (·.1.id)
def Signer.stored : Signer P → List Call → List Name
  | _, [] => []
  | s, c :: l => s.added O c ++ (s.step O c).stored l
/-- The nonce that a request names for a holder. -/
def Request.nonceOf (r : Request) (P : Setting) (j : Fin P.N) : Bytes := r.nonces.getD ((r.S P).idxOf j) []

theorem accept_cases (key : HolderKey P) (nonces : List Bytes) (b : Bytes) :
    ((∃ e, (accept O key nonces b).1 = .error e) ∧ (accept O key nonces b).2.Sublist nonces) ∨
    ∃ x l, read (takeBytes P.k) b = some x ∧ x.1.1.nonceOf P key.me ∈ nonces ∧
      accept O key nonces b = (.ok l, nonces.erase (x.1.1.nonceOf P key.me)) ∧ (l.map (·.id)).Nodup ∧
      ∀ a ∈ l, a.id.1 = labelOf O P x.1.2.1 x.1.1 x.1.2.2.1 := by
  unfold accept
  split
  · exact .inl ⟨⟨_, rfl⟩, .refl _⟩
  rename_i r rid shown given fits e
  split_ifs with c
  swap
  · exact .inl ⟨⟨_, rfl⟩, .refl _⟩
  split
  · exact .inl ⟨⟨_, rfl⟩, .refl _⟩
  rename_i lane _
  dsimp only
  split_ifs with c1 c2
  · exact .inl ⟨⟨_, rfl⟩, List.erase_sublist⟩
  swap
  · exact .inl ⟨⟨_, rfl⟩, .refl _⟩
  refine .inr ⟨_, _, e, c1, rfl, ?_, ?_⟩
  · have cut {n : ℕ} (h : n < 2 ^ 32) : (Fin.ofNat (2 ^ 32) n).val = n := Nat.mod_eq_of_lt h
    have hq (x : Fq) : x.val < 2 ^ 32 := x.val_lt.trans (by norm_num [q])
    have hk (s : Fin P.k) : s.val < 2 ^ 32 := by have := P.helpers; have := s.2; omega
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun p _ => ?_, (List.nodup_finRange _).pairwise_of_forall_ne fun p _ p' _ ne => ?_⟩
    · rw [List.map_map]
      refine ((List.nodup_finRange _).filter _).map fun s s' t => Fin.ext ?_
      have := congrArg (·.2.2.val) t
      simpa only [Function.comp, cut (hk _)] using this
    · simp only [Function.onFun, List.map_map, List.disjoint_left, List.mem_map, Function.comp]
      rintro _ ⟨s, -, rfl⟩ ⟨s', -, t⟩
      have := congrArg (·.2.1.val) t
      simp only [cut (hq _)] at this
      exact ne (Fin.ext (c.1.2.1.getElem_inj_iff.1 (ZMod.val_injective _ this)).symm)
  · simp only [List.mem_flatMap, List.mem_map]
    rintro _ ⟨p, -, s, -, rfl⟩
    rfl

/-- The value `v` is a nonce that one of the inputs gave. -/
def Issued (I : List (Bytes × List Bytes)) (v : Bytes) : Prop := ∃ x ∈ I, x.1 = label "signer-nonce" ∧ v = ofFn (O.digest x.1 x.2)
/-- What holds after calls that stored the names `St` and hashed the inputs `I`. -/
structure Kept (y : HolderKey P) (s : Signer P) (St : List Name) (I : List (Bytes × List Bytes)) : Prop where
  key : s.key = y
  counts : ∀ x ∈ I, x.1 = label "signer-nonce" → ∃ seed c, c < s.issued ∧ x.2 = [y.holder y.me, le 4 y.me, seed, le 8 c]
  apart : s.nonces.Nodup
  live : ∀ v ∈ s.nonces, Issued O I v
  names : ∀ n ∈ St, ∃ (r : Request) (rid shown : Bytes), r.Fits ∧ (label "label", [P.kid, rid, r.bytes, shown]) ∈ I ∧
    n.1 = labelOf O P rid r shown ∧ r.nonceOf P y.me ∉ s.nonces ∧ Issued O I (r.nonceOf P y.me)
  nodup : St.Nodup
  held : (s.held.map (·.1.id)).Sublist St

variable {O}
theorem Issued.mono {I J v} (h : Issued O I v) : Issued O (I ++ J) v := h.imp fun _ t => ⟨List.mem_append_left _ t.1, t.2⟩
theorem ids_kept {l : List (Attempt P × Stage)} {i a t} (t' : Stage) (h : l[i]? = some (a, t)) :
    (l.set i (a, t')).map (·.1.id) = l.map (·.1.id) := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_set]
  split_ifs with c
  · subst c; rw [e]
  · rfl
/-- A round adds no name, and keeps the key, the nonces and the count. -/
theorem round_keeps {s s' : Signer P} (h : s' = s ∨ (∃ i a t t', s.held[i]? = some (a, t) ∧ s' = { s with held := s.held.set i (a, t') }) ∨
    ∃ i, s' = { s with held := s.held.eraseIdx i }) : s'.key = s.key ∧ s'.nonces = s.nonces ∧ s'.issued = s.issued ∧
      s'.held.length ≤ s.held.length ∧ (s'.held.map (·.1.id)).Sublist (s.held.map (·.1.id)) := by
  rcases h with rfl | ⟨i, a, t, t', e, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨rfl, rfl, rfl, le_rfl, .refl _⟩
  · exact ⟨rfl, rfl, rfl, by simp, by rw [ids_kept t' e]⟩
  · exact ⟨rfl, rfl, rfl, List.length_eraseIdx_le _ _, (List.eraseIdx_sublist _ _).map _⟩

/-- Below the last count a call for a nonce gives one and hashes its input. -/
theorem nonce_below {s : Signer P} (few : s.issued + 1 < 2 ^ 64) (seed) : s.step O (.nonce seed) = (s.nonce O (bytes seed.val)).2 ∧
    s.input O (.nonce seed) = some (label "signer-nonce", [s.key.holder s.key.me, le 4 s.key.me, bytes seed.val, le 8 s.issued]) := by
  simp only [Signer.step, Signer.input, Signer.issue, if_pos few]; exact ⟨trivial, rfl⟩
/-- At the last count it changes and hashes nothing. -/
theorem nonce_last {s : Signer P} (last : ¬ s.issued + 1 < 2 ^ 64) (seed) : s.step O (.nonce seed) = s ∧ s.input O (.nonce seed) = none := by
  simp only [Signer.step, Signer.input, Signer.issue, if_neg last]; exact ⟨trivial, rfl⟩

theorem Kept.step {y : HolderKey P} {s St I} (h : Kept O y s St I) (c : Call)
    (ok : ¬ Clashes O (I ++ (s.input O c).toList)) :
    Kept O y (s.step O c) (St ++ s.added O c) (I ++ (s.input O c).toList) := by
  have same : ∀ x ∈ I ++ (s.input O c).toList, ∀ z ∈ I ++ (s.input O c).toList, x.1 = z.1 → O.digest x.1 x.2 = O.digest x.1 z.2 → x.2 = z.2 :=
    fun x hx z hz e t => by_contra fun ne => ok ⟨x, hx, z, hz, e, ne, t⟩
  have round (s' : Signer P) (e : s.step O c = s') (e' : s.input O c = none) (k : s'.key = s.key ∧ s'.nonces = s.nonces ∧ s'.issued = s.issued ∧
      s'.held.length ≤ s.held.length ∧ (s'.held.map (·.1.id)).Sublist (s.held.map (·.1.id))) :
      Kept O y (s.step O c) (St ++ s.added O c) (I ++ (s.input O c).toList) := by
    obtain ⟨k1, k2, k3, k4, k5⟩ := k
    rw [Signer.added, e, e', List.drop_of_length_le k4]
    simp only [List.map_nil, Option.toList_none, List.append_nil]
    exact ⟨k1.trans h.key, k3 ▸ h.counts, k2 ▸ h.apart, k2 ▸ h.live, k2 ▸ h.names, h.nodup, k5.trans h.held⟩
  cases c with
  | nonce seed =>
    by_cases few : s.issued + 1 < 2 ^ 64
    swap
    · exact round s (nonce_last few seed).1 (nonce_last few seed).2 ⟨rfl, rfl, rfl, le_rfl, .refl _⟩
    simp only [(nonce_below few seed).2, Option.toList_some, h.key] at same ⊢
    have fresh : ∀ v, Issued O I v → v ≠ ofFn (O.digest (label "signer-nonce") [y.holder y.me, le 4 y.me, bytes seed.val, le 8 s.issued]) := by
      rintro _ ⟨x, hx, e, rfl⟩ t
      obtain ⟨seed', c, lt, e'⟩ := h.counts x hx e
      have := same x (List.mem_append_left _ hx) _ (List.mem_append_right _ List.mem_cons_self) e (by rw [List.ofFn_injective t, e])
      simp only [e', List.cons.injEq, and_true, true_and] at this
      exact absurd (le_inj (by omega) (by omega) this.2) lt.ne
    simp only [Signer.added, (nonce_below few seed).1, Signer.nonce, List.drop_length, List.map_nil, List.append_nil, h.key]
    refine ⟨rfl, fun x hx e => ?_, ?_, fun v hv => ?_, fun n hn => ?_, h.nodup, h.held⟩
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨seed', c, lt, e'⟩ := h.counts x hx e
        exact ⟨seed', c, Nat.lt_succ_of_lt lt, e'⟩
      · exact ⟨_, _, Nat.lt_succ_self _, by rw [List.mem_singleton.1 hx]⟩
    · exact List.nodup_append.2 ⟨h.apart, List.nodup_singleton _, fun v hv w hw => List.mem_singleton.1 hw ▸ fresh v (h.live v hv)⟩
    · rcases List.mem_append.1 hv with hv | hv
      · exact (h.live v hv).mono
      · exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, List.mem_singleton.1 hv⟩
    · obtain ⟨r, rid, shown, f, m, e, out, i⟩ := h.names n hn
      exact ⟨r, rid, shown, f, List.mem_append_left _ m, e, fun t => (List.mem_append.1 t).elim out fun t => fresh _ i (List.mem_singleton.1 t), i.mono⟩
  | take b =>
    have counts : ∀ x ∈ I ++ (s.input O (.take b)).toList, x.1 = label "signer-nonce" →
        ∃ seed c, c < s.issued ∧ x.2 = [y.holder y.me, le 4 y.me, seed, le 8 c] := fun x hx e => by
      refine (List.mem_append.1 hx).elim (h.counts x · e) fun hx => ?_
      simp only [Signer.input, Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
      obtain ⟨_, -, _, -, rfl⟩ := hx
      exact absurd e (show label "label" ≠ _ by decide)
    have old (live : List Bytes) (sub : live.Sublist s.nonces) : ∀ n ∈ St, ∃ (r : Request) (rid shown : Bytes), r.Fits ∧
        (label "label", [P.kid, rid, r.bytes, shown]) ∈ I ++ (s.input O (.take b)).toList ∧ n.1 = labelOf O P rid r shown ∧
        r.nonceOf P y.me ∉ live ∧ Issued O (I ++ (s.input O (.take b)).toList) (r.nonceOf P y.me) := fun n hn => by
      obtain ⟨r, rid, shown, f, m, e, out, i⟩ := h.names n hn
      exact ⟨r, rid, shown, f, List.mem_append_left _ m, e, fun t => out (sub.subset t), i.mono⟩
    rcases accept_cases O s.key s.nonces (bytes b.val) with ⟨⟨err, e⟩, sub⟩ | ⟨x, l, rd, mem, e, nd, lab⟩
    · have st : s.step O (.take b) = { s with nonces := (accept O s.key s.nonces (bytes b.val)).2 } := by
        simp only [Signer.step, Signer.take]
        revert e; rcases accept O s.key s.nonces (bytes b.val) with ⟨r, live⟩; rintro rfl; rfl
      rw [Signer.added, st]
      simp only [List.drop_length, List.map_nil, List.append_nil]
      exact ⟨h.key, counts, h.apart.sublist sub, fun v hv => (h.live v (sub.subset hv)).mono, old _ sub, h.nodup, h.held⟩
    · have st : s.step O (.take b) = { s with nonces := s.nonces.erase (x.1.1.nonceOf P y.me), held := s.held ++ l.reverse.map (·, .held) } := by
        simp only [Signer.step, Signer.take, e]
        rw [← h.key]
      have inp : (label "label", [P.kid, x.1.2.1, x.1.1.bytes, x.1.2.2.1]) ∈ I ++ (s.input O (.take b)).toList :=
        List.mem_append_right _ (by simp [Signer.input, Signer.take, e, rd, Except.toOption])
      rw [h.key] at mem
      rw [Signer.added, st]
      simp only [List.drop_left, List.map_map, Function.comp_def]
      refine ⟨h.key, counts, h.apart.erase _, fun v hv => (h.live v (List.mem_of_mem_erase hv)).mono, fun n hn => ?_, ?_, ?_⟩
      · refine (List.mem_append.1 hn).elim (old _ List.erase_sublist n) fun hn => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
        exact ⟨_, _, _, x.2.1, inp, lab a (List.mem_reverse.1 ha), h.apart.not_mem_erase, (h.live _ mem).mono⟩
      · refine List.nodup_append.2 ⟨h.nodup, by rw [List.map_reverse]; exact List.nodup_reverse.2 nd, fun n hn n' hn' t => ?_⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn'
        obtain ⟨r, rid, shown, f, m, e1, out, -⟩ := h.names n hn
        have := same _ (List.mem_append_left _ m) _ inp rfl (by rw [t, lab a (List.mem_reverse.1 ha)] at e1; exact e1.symm)
        simp only [List.cons.injEq, and_true, true_and] at this
        exact out ((Witness.request_append_inj f x.2.1 (a := []) (b := []) (by rw [this.2.1])).1 ▸ mem)
      · simp only [List.map_append, List.map_map, Function.comp_def]
        exact h.held.append (.refl _)
  | round1 msg b =>
    refine round _ rfl rfl (round_keeps ?_)
    simp only [Signer.step, Signer.round1]
    split
    · exact .inl rfl
    split_ifs
    · exact .inl rfl
    split
    · exact .inr (.inl ⟨_, _, _, _, ‹_›, rfl⟩)
    · exact .inl rfl
  | round2 b =>
    refine round _ rfl rfl (round_keeps ?_)
    simp only [Signer.step, Signer.round2]
    split
    · exact .inl rfl
    split
    · exact .inr (.inl ⟨_, _, _, _, ‹_›, rfl⟩)
    · exact .inl rfl
  | round3 b =>
    refine round _ rfl rfl (round_keeps ?_)
    simp only [Signer.step, Signer.round3]
    split
    · exact .inl rfl
    split
    · exact .inr (.inr ⟨_, rfl⟩)
    · exact .inl rfl
  | restart m =>
    simp only [Signer.added, Signer.step, Signer.input, List.drop_nil, List.map_nil, Option.toList_none, List.append_nil]
    refine ⟨h.key, fun x hx e => ?_, .nil, by simp, fun n hn => ?_, h.nodup, List.nil_sublist _⟩
    · obtain ⟨seed, c, lt, e'⟩ := h.counts x hx e
      exact ⟨seed, c, lt.trans_le (le_max_left _ _), e'⟩
    · obtain ⟨r, rid, shown, f, m, e, -, i⟩ := h.names n hn
      exact ⟨r, rid, shown, f, m, e, List.not_mem_nil, i⟩
  | close l g t => exact round _ rfl rfl (round_keeps (.inr (.inr ⟨_, rfl⟩)))
  | forget v =>
    simp only [Signer.added, Signer.step, Signer.input, List.drop_length, List.map_nil, Option.toList_none, List.append_nil]
    refine ⟨h.key, h.counts, h.apart.erase _, fun v hv => h.live v (List.mem_of_mem_erase hv), fun n hn => ?_, h.nodup, h.held⟩
    obtain ⟨r, rid, shown, f, m, e, out, i⟩ := h.names n hn
    exact ⟨r, rid, shown, f, m, e, fun t => out (List.mem_of_mem_erase t), i⟩

/-! ## Answers -/
/-- The rounds that an attempt has answered. -/
def Stage.rank : Stage → ℕ | .held => 0 | .first _ => 1 | .second .. => 2
variable (O) in
/-- What a call answers, and what a run answers. -/
def Signer.says (s : Signer P) : Call → List (ℕ × Bytes)
  | .round1 msg b => ((s.round1 O (bytes msg.val) (bytes b.val)).1.toOption.map fun _ => (1, (bytes b.val).take 72)).toList
  | .round2 b => ((s.round2 O (bytes b.val)).1.toOption.map fun _ => (2, (bytes b.val).take 72)).toList
  | .round3 b => ((s.round3 O (bytes b.val)).1.toOption.map fun _ => (3, (bytes b.val).take 72)).toList
  | _ => []
variable (O) in
def Signer.answers : Signer P → List Call → List (ℕ × Bytes)
  | _, [] => []
  | s, c :: l => s.says O c ++ (s.step O c).answers l
/-- Each answer is on a stored name, and each attempt under that name has gone past it. -/
structure Answered (s : Signer P) (St : List Name) (An : List (ℕ × Bytes)) : Prop where
  past : ∀ x ∈ An, ∃ n ∈ St, x.2 = n.bytes ∧ ∀ a ∈ s.held, a.1.id = n → x.1 ≤ a.2.rank
  nodup : An.Nodup

theorem take_name {n : Name} {b rest : Bytes} (h : n.bytes ++ rest = b) : b.take 72 = n.bytes := by
  rw [← h, List.take_left' (Name.bytes_length n)]
/-- A round refuses and keeps the list, or moves the attempt under the name in the request one stage on, or drops it. -/
theorem round_cases (s : Signer P) (c : Call) : (s.says O c = [] ∧ ∀ a ∈ (s.step O c).held, a ∈ s.held ∨ a.1.id ∈ s.added O c) ∨
    ∃ n a t, s.held[s.place n]? = some (a, t) ∧ s.says O c = [(t.rank + 1, n.bytes)] ∧
      ((∃ t', t'.rank = t.rank + 1 ∧ (s.step O c).held = s.held.set (s.place n) (a, t')) ∨ (s.step O c).held = s.held.eraseIdx (s.place n)) := by
  cases c with
  | nonce seed =>
    refine .inl ⟨rfl, fun a ha => .inl ?_⟩
    by_cases few : s.issued + 1 < 2 ^ 64
    · rwa [(nonce_below few seed).1] at ha
    · rwa [(nonce_last few seed).1] at ha
  | restart m => exact .inl ⟨rfl, fun a ha => by simp [Signer.step] at ha⟩
  | close l g t => exact .inl ⟨rfl, fun a ha => .inl (List.mem_of_mem_eraseIdx ha)⟩
  | forget v => exact .inl ⟨rfl, fun a ha => .inl ha⟩
  | take b =>
    refine .inl ⟨rfl, fun a ha => ?_⟩
    simp only [Signer.added, Signer.step, Signer.take] at ha ⊢
    revert ha
    rcases accept O s.key s.nonces (bytes b.val) with ⟨_ | l, live⟩
    · exact fun ha => .inl ha
    · exact fun ha => (List.mem_append.1 ha).imp_right fun ha => by rw [List.drop_left]; exact List.mem_map_of_mem ha
  | round1 msg b =>
    simp only [Signer.says, Signer.step, Signer.round1]
    split
    · exact .inl ⟨rfl, fun a ha => .inl ha⟩
    rename_i n m rd
    have rd := take_name (n := n) (by simpa only [request1, List.append_assoc] using read_some rd)
    split_ifs
    · exact .inl ⟨rfl, fun a ha => .inl ha⟩
    split
    · exact .inr ⟨n, _, _, ‹_›, by rw [rd]; rfl, .inl ⟨.first _, rfl, rfl⟩⟩
    · exact .inl ⟨rfl, fun a ha => .inl ha⟩
  | round2 b =>
    simp only [Signer.says, Signer.step, Signer.round2]
    split
    · exact .inl ⟨rfl, fun a ha => .inl ha⟩
    rename_i n e rd
    have rd := take_name (n := n) (by simpa only [request2] using read_some rd)
    split
    · exact .inr ⟨n, _, _, ‹_›, by rw [rd]; rfl, .inl ⟨.second _ _, rfl, rfl⟩⟩
    · exact .inl ⟨rfl, fun a ha => .inl ha⟩
  | round3 b =>
    simp only [Signer.says, Signer.step, Signer.round3]
    split
    · exact .inl ⟨rfl, fun a ha => .inl ha⟩
    rename_i n psi psi' rd
    have rd := take_name (n := n) (by simpa only [request3, List.append_assoc] using read_some rd)
    split
    · split_ifs
      · exact .inr ⟨n, _, _, ‹_›, by rw [rd]; rfl, .inr rfl⟩
      · exact .inl ⟨rfl, fun a ha => .inl (List.mem_of_mem_eraseIdx ha)⟩
    · exact .inl ⟨rfl, fun a ha => .inl ha⟩

theorem Answered.step {y : HolderKey P} {s St I J An} (h : Kept O y s St I) (g : Answered s St An) (c : Call)
    (h' : Kept O y (s.step O c) (St ++ s.added O c) J) : Answered (s.step O c) (St ++ s.added O c) (An ++ s.says O c) := by
  rcases round_cases (O := O) s c with ⟨e, k⟩ | ⟨n, a, t, ha, e, k⟩
  · rw [e, List.append_nil]
    refine ⟨fun x hx => ?_, g.nodup⟩
    obtain ⟨n, hn, e1, e2⟩ := g.past x hx
    refine ⟨n, List.mem_append_left _ hn, e1, fun a ha id => (k a ha).elim (e2 a · id) fun t => ?_⟩
    exact absurd rfl ((List.nodup_append.1 h'.nodup).2.2 _ hn _ (id ▸ t))
  obtain ⟨lt, ea⟩ := List.getElem?_eq_some_iff.1 ha
  have idn : a.id = n := by
    have t : s.held[s.place n].1.id = n := of_decide_eq_true (List.findIdx_getElem (xs := s.held) (w := lt))
    rwa [ea] at t
  have mem : (a, t) ∈ s.held := ea ▸ List.getElem_mem lt
  have nd : (s.held.map (·.1.id)).Nodup := h.nodup.sublist h.held
  have alone (j) (hj : j < s.held.length) (id : s.held[j].1.id = n) : j = s.place n :=
    (List.Nodup.getElem_inj_iff nd (i := j) (j := s.place n) (hi := by simpa using hj) (hj := by simpa using lt)).1
      (by simp only [List.getElem_map, ea, idn, id])
  have now : ∀ b ∈ (s.step O c).held, (b ∈ s.held ∧ b.1.id ≠ n) ∨ (b.1.id = n ∧ b.2.rank = t.rank + 1) := fun b hb => by
    rcases k with ⟨t', r, k⟩ | k <;> rw [k] at hb
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      rw [List.getElem_set]
      split_ifs with c
      · exact .inr ⟨idn, r⟩
      · have hj' : j < s.held.length := by simpa using hj
        exact .inl ⟨List.getElem_mem hj', fun id => c (alone j hj' id).symm⟩
    · obtain ⟨j, hj, ne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 hb
      exact .inl ⟨List.getElem_mem hj, fun id => ne (alone j hj id)⟩
  rw [e]
  refine ⟨fun x hx => ?_, List.nodup_append.2 ⟨g.nodup, List.nodup_singleton _, fun x hx w hw t' => ?_⟩⟩
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨m, hm, e1, e2⟩ := g.past x hx
      refine ⟨m, List.mem_append_left _ hm, e1, fun b hb id => (now b hb).elim (fun k => e2 b k.1 id) fun k => ?_⟩
      have := e2 _ mem (idn.trans (k.1.symm.trans id))
      simp only at this; omega
    · rw [List.mem_singleton.1 hx]
      refine ⟨n, List.mem_append_left _ (idn ▸ h.held.subset (List.mem_map_of_mem (f := fun x : Attempt P × Stage => x.1.id) mem)), rfl,
        fun b hb id => (now b hb).elim (fun k => absurd id k.2) fun k => k.2.ge⟩
  · obtain ⟨m, -, e1, e2⟩ := g.past x hx
    rw [t', List.mem_singleton.1 hw] at e1 e2
    have := e2 _ mem (idn.trans (Name.bytes_append_inj (a := []) (b := []) (by simpa using e1)).1)
    simp only at this; omega

theorem Kept.run {y : HolderKey P} (l : List Call) : ∀ {s St I An}, Kept O y s St I → Answered s St An → s.Room O l →
    ¬ Clashes O (I ++ s.inputs O l) →
    Kept O y (l.foldl (Signer.step O) s) (St ++ s.stored O l) (I ++ s.inputs O l) ∧ (An ++ s.answers O l).Nodup := by
  induction l with
  | nil => intro s St I An h g _ _; simpa [Signer.stored, Signer.inputs, Signer.answers] using ⟨h, g.nodup⟩
  | cons c l ih =>
    intro s St I An h g room ok
    rw [Signer.inputs, ← List.append_assoc] at ok
    have h' := h.step c fun ⟨x, hx, z, hz, t⟩ => ok ⟨x, List.mem_append_left _ hx, z, List.mem_append_left _ hz, t⟩
    simpa only [Signer.stored, Signer.inputs, Signer.answers, List.foldl_cons, List.append_assoc] using ih h' (g.step h c h') room.2 ok

/-! ## The translated calls -/
/-- A name as bytes and numbers, from either side. -/
def Name.plain (n : Name) : Bytes × ℕ × ℕ := (ofFn n.1, n.2.1, n.2.2)
def plainOf (n : Array U8 64#usize × U32 × U32) : Bytes × ℕ × ℕ := (bytes n.1.val, n.2.1.val, n.2.2.val)
theorem Name.plain_injective : Function.Injective Name.plain := fun a b e => by
  simp only [Name.plain, Prod.mk.injEq] at e
  exact Prod.ext (List.ofFn_injective e.1) (Prod.ext (Fin.ext e.2.1) (Fin.ext e.2.2))
theorem plainOf_injective : Function.Injective plainOf := fun a b e => by
  simp only [plainOf, Prod.mk.injEq] at e
  exact Prod.ext (Aeneas.Std.Array.ext _ _ (bytes_injective e.1)) (Prod.ext (UScalar.eq_of_val_eq e.2.1) (UScalar.eq_of_val_eq e.2.2))
theorem IsSigner.names {x} {s : Signer P} (h : IsSigner O x s) :
    (x.attempts.val.map nameOf).map plainOf = (s.held.map (·.1.id)).map Name.plain := by
  have := h.held
  generalize x.attempts.val = u at this
  generalize s.held = v at this
  induction this with
  | nil => rfl
  | cons r _ ih =>
    obtain ⟨h1, h2, h3⟩ := r.share.id
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    exact Prod.ext h1 (Prod.ext h2 h3)

theorem said_eq {i b r} {z : Except Abort Bytes} (h : Gives Sent r z) :
    said i b r = (z.toOption.map fun _ => (i, (bytes b.val).take 72)).toList := by
  rcases r with v | e <;> rcases z with e' | v' <;> first | rfl | exact h.elim

variable [Wide] [X : Ext] {p : key.Public} (hX : Plays X O) (hp : IsPublic p P)
include hX hp
theorem code_spec {x} {s : Signer P} (h : IsSigner O x s) (c : Call) (fit : c.Fits) (h1 : Small s.nonces)
    (h3 : Small s.held) : c.code p x ⦃ x' out => IsSigner O x' (s.step O c) ∧ out = s.says O c ⦄ := by
  obtain ⟨-, ⟨-, i⟩, n, r⟩ := (signs O P p hX hp).2 x s h
  cases c with
  | nonce seed => exact spec_bind (n seed h1) fun _ k => (spec_ok _).2 ⟨k.2, rfl⟩
  | take b => exact spec_bind ((r b fit).1 h3) fun _ k => (spec_ok _).2 ⟨k.2, rfl⟩
  | round1 msg b => exact spec_bind ((r b fit).2.1 msg) fun _ k => (spec_ok _).2 ⟨k.2, said_eq k.1⟩
  | round2 b => exact spec_bind (r b fit).2.2.1 fun _ k => (spec_ok _).2 ⟨k.2, said_eq k.1⟩
  | round3 b => exact spec_bind (r b fit).2.2.2 fun _ k => (spec_ok _).2 ⟨k.2, said_eq k.1⟩
  | restart m =>
    refine spec_bind i fun n k => spec_bind (((signs O P p hX hp).1 _ _ h.key).2 _) fun _ t => (spec_ok _).2 ⟨?_, rfl⟩
    have : (if n < m then m else n).val = max s.issued m.val := by
      rw [← k]; split_ifs with c <;> rw [UScalar.lt_equiv] at c <;> omega
    rwa [this] at t
  | close l g t =>
    exact spec_bind ((drops O P x s h).1 l g t (fixed 64 l.val, .ofNat _ g.val, .ofNat _ t.val) (ofFn_fixed 64 _ (by simp)).symm
      (Nat.mod_eq_of_lt g.hBounds).symm (Nat.mod_eq_of_lt t.hBounds).symm) fun _ k => (spec_ok _).2 ⟨k.2, rfl⟩
  | forget v => exact spec_bind ((drops O P x s h).2.1 v) fun _ k => (spec_ok _).2 ⟨k.2, rfl⟩

theorem play_spec (l : List Call) : ∀ {x} {s : Signer P}, IsSigner O x s → (∀ c ∈ l, c.Fits) → s.Room O l →
    play p x l ⦃ x' out => IsSigner O x' (l.foldl (Signer.step O) s) ∧ out.1.map plainOf = (s.stored O l).map Name.plain ∧
      out.2 = s.answers O l ⦄ := by
  induction l with
  | nil => intro x s h _ _; exact (spec_ok _).2 ⟨h, rfl, rfl⟩
  | cons c l ih =>
    intro x s h fit room
    refine spec_bind (code_spec hX hp h c (fit c List.mem_cons_self) room.1.1 room.1.2) fun y h' => ?_
    refine spec_bind (ih h'.1 (fun d hd => fit d (List.mem_cons_of_mem _ hd)) room.2) fun r k => ?_
    refine (spec_ok _).2 ⟨k.1, ?_, congrArg₂ (· ++ ·) h'.2 k.2.2⟩
    rw [List.map_append, k.2.1, Signer.stored, List.map_append, Signer.added, List.map_drop, List.map_drop, h'.1.names, h.held.length_eq,
      List.map_drop, List.map_drop]

omit X hX hp in
theorem once : Once := by
  refine ⟨fun k => by simp [sign.Signer.resume, sign.Signer.new], fun O P p k y count calls hX hp hk fit room => ?_⟩
  let s : Signer P := ⟨y, [], [], count.val⟩
  refine spec_bind (((signs O P p hX hp).1 k y hk).2 count) fun x hx => ?_
  refine spec_mono (play_spec hX hp calls hx fit room) ?_
  rintro ⟨x', names, an⟩ ⟨h1, h2, h3⟩
  refine (Classical.em _).imp_right fun ok => ?_
  have start : Kept O y s [] [] := ⟨rfl, by simp, .nil, by simp [s], by simp, .nil, .refl _⟩
  obtain ⟨done, nd⟩ := start.run calls (An := []) ⟨by simp, .nil⟩ room ok
  rw [List.nil_append] at done nd
  refine ⟨.of_map plainOf (h2 ▸ done.nodup.map Name.plain_injective), ?_, h3 ▸ nd⟩
  have sub := done.held.map Name.plain
  rw [← h1.names, ← h2] at sub
  obtain ⟨l, hl, e⟩ := List.sublist_map_iff.1 sub
  exact List.map_injective_iff.2 plainOf_injective e ▸ hl
end Refine.GyreHelped
