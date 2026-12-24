import Block.Controls.Statement.WireRelay
import Block.Controls.Proof.Delivers
/-! # The channel code of an honest party whose partner is corrupt -/
noncomputable section
namespace Block.Controls.Wire
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Suite
open MoulinUnaided hiding Functions suite wireForgery
open Block.Wire (Functions suite wireForgery)
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)

variable {f : Functions} {α β : Type} (g : Table) {i n j : ℕ}
abbrev Tabs (f : Functions) := (suite f).Net × ((suite f).Handle → Option (suite f).K)
variable (i) in
def code (p : (suite f).Code α) (T : Tabs f) : PMF (α × Tabs f) :=
  fixed g (p.serve (Suite.serve (O' := Oracle) (RO' := Oracle.Answer) (suite f).keyed bad (some i)) T)
/-- No key was named. -/
def Plain (T : Tabs f) : Prop := T.1.named = fun _ _ _ => default
def Grows (T T' : Tabs f) : Prop :=
  T'.1.named = T.1.named ∧ (∀ x y, T.1.G x = some y → T'.1.G x = some y) ∧ ∀ h k, T.2 h = some k → T'.2 h = some k
variable {g} {T T' : Tabs f} {l : (suite f).Local} {e : (suite f).Proof} {p : Place}
theorem Grows.refl (T : Tabs f) : Grows T T := ⟨rfl, fun _ _ => id, fun _ _ => id⟩
theorem Grows.trans {T''} (h : Grows T T') (k : Grows T' T'') : Grows T T'' :=
  ⟨k.1.trans h.1, fun x y e => k.2.1 x y (h.2.1 x y e), fun x y e => k.2.2 x y (h.2.2 x y e)⟩
theorem Plain.grow (N : Plain T) (h : Grows T T') : Plain T' := h.1.trans N
theorem code_bind (p : (suite f).Code α) (k : α → (suite f).Code β) : code g i (p >>= k) T = (code g i p T).bind fun r => code g i (k r.1) r.2 :=
  (congrArg (fixed g) (serve_seq ..)).trans (fixed_bind' ..)
theorem code_then {p : (suite f).Code α} {a} (h : code g i p T = .pure (a, T')) (k : α → (suite f).Code β) :
    code g i (p >>= k) T = code g i (k a) T' := by rw [code_bind, h, PMF.pure_bind]
theorem code_map {p : (suite f).Code α} {a} (h : code g i p T = .pure (a, T')) (k : α → β) : code g i (k <$> p) T = .pure (k a, T') := by
  rw [map_eq_pure_bind, code_then h]; rfl
theorem mem_code {p : (suite f).Code α} {k : α → (suite f).Code β} {b} (h : b ∈ (code g i (p >>= k) T).support) :
    ∃ r ∈ (code g i p T).support, b ∈ (code g i (k r.1) r.2).support := (PMF.mem_support_bind_iff ..).1 (code_bind p k ▸ h)
theorem code_ask (y : (suite f).Prim) : code g i (.ask y .ret) T = fixed g (Suite.serve (suite f).keyed bad (some i) y T) :=
  congrArg (fixed g) (serve_call _ y T)
theorem stream_bad (G : Good i) (N : Plain T) (h : bad j) (x) : code g i (Suite.stream j x) T = .pure (stream x, T) := by
  rw [Suite.stream, code_ask]; simp only [Suite.serve, if_neg G.hon, if_pos h, show T.1.named = _ from N]; rfl
theorem mem_lookup {X Y : Type} [Fintype Y] [Nonempty Y] {U : X → Option Y} {x r}
    (h : r ∈ (fixed g (lookup (O' := Oracle) (RO' := Oracle.Answer) U x)).support) : r.2 x = some r.1 ∧ ∀ x y, U x = some y → r.2 x = some y := by
  unfold lookup at h; split at h
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨‹_›, fun _ _ => id⟩
  · obtain ⟨y, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact ⟨by simp, fun x' _ e => (update_of_ne (fun c => by simp_all) ..).trans e⟩
theorem stream_new (G : Good i) (G' : Good j) (x) {b} (h : b ∈ (code g i (Suite.stream j x) T).support) :
    Grows T b.2 ∧ ∃ k, b.2.2 ((suite f).handle i j x) = some k ∧ b.1 = f.prf k ((suite f).hashed x) := by
  rw [Suite.stream, code_ask] at h
  simp only [Suite.serve, if_neg G.hon, if_neg G'.hon, Suite.keyed, fixed_map, PMF.map_comp] at h
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨⟨rfl, fun _ _ => id, (mem_lookup hr).2⟩, _, (mem_lookup hr).1, rfl⟩
theorem stream_old (G : Good i) (G' : Good j) (x) {k} (h : T.2 ((suite f).handle i j x) = some k) :
    code g i (Suite.stream j x) T = .pure (f.prf k ((suite f).hashed x), T) := by
  rw [Suite.stream, code_ask]; simp only [Suite.serve, if_neg G.hon, if_neg G'.hon, Suite.keyed, lookup, h]; rfl
theorem mem_hash {who c j r b} (h : b ∈ (fixed g (Suite.serve (O' := Oracle) (RO' := Oracle.Answer) (suite f).keyed bad who (.G c j r) T)).support) :
    Grows T b.2 ∧ b.2.1.G (c, j, r) = some b.1 := by
  simp only [Suite.serve, fixed_map] at h
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨⟨rfl, (mem_lookup hr).2, fun _ _ => id⟩, (mem_lookup hr).1⟩
theorem hash_old {c j r y} (h : T.1.G (c, j, r) = some y) : code g i (hashG c j r) T = .pure (y, T) := by
  rw [hashG, code_ask]; simp only [Suite.serve, lookup, h]; rfl
theorem Good.next (G : Good i) : bad (i + 1) := by unfold Good at G; unfold bad; omega
theorem sort_erase (i : ℕ) : (({i, i + 1} : Finset ℕ).erase i).sort (· ≤ ·) = [i + 1] := by
  rw [show ({i, i + 1} : Finset ℕ).erase i = {i + 1} by ext; simp, sort_singleton]
theorem sort_pair (i : ℕ) : ({i, i + 1} : Finset ℕ).sort (· ≤ ·) = [i, i + 1] := by
  rw [sort_insert _ (by simp) (by simp), sort_singleton]
section
variable (G : Good i) (N : Plain T)
include G N
theorem zero_pair {M : Type} [AddCommGroup M] (read : (suite f).Stream → M) (lab v) :
    code g i (zeroShare i read lab v {i, i + 1}) T = .pure (read (stream (lab, i, i + 1, v)), T) := by
  rw [zeroShare, sort_erase, List.mapM_cons, List.mapM_nil]
  refine (code_map ((code_then (code_map (stream_bad G N (Good.next G) _) _) _).trans rfl) _).trans ?_
  simp
theorem tags_pair (lab v) : code g i (tagsTo i lab v {i, i + 1}) T = .pure ([(stream (lab, i, i + 1, v)).2.2], T) := by
  rw [tagsTo, sort_erase, List.mapM_cons, List.mapM_nil]
  exact (code_then (code_map (stream_bad G N (Good.next G) _) _) _).trans rfl
theorem tagged_pair {lab v tags} (hv : v.1.2 = {i, i + 1}) (h : tags (i + 1) = (stream (lab (i + 1), i + 1, i, v)).2.2) :
    code g i (tagged i lab v tags) T = .pure (True, T) := by
  rw [tagged, hv, listOf, sort_erase, List.mapM_cons, List.mapM_nil]
  refine (code_map ((code_then (code_map (stream_bad G N (Good.next G) _) _) _).trans rfl) _).trans ?_
  simp [h]
end
/-- Nothing is sent, used or held at the places from rank `k` on, and the runs after `n` have no history. -/
def Unused (l : (suite f).Local) (k n : ℕ) : Prop := (∀ a : rounds.At, k ≤ rankOf a.1 →
  ¬ l.sent a ∧ l.own a = none ∧ l.got a = none ∧ ¬ l.dead a ∧ (a.1.attempt = none → ¬ l.used (rounds.ctx a.1))) ∧ ∀ m, n < m → l.hist m = []
theorem Unused.mono {k k' n n'} (U : Unused l k n) (h : k ≤ k') (h' : n ≤ n') : Unused l k' n' :=
  ⟨fun a e => U.1 a (h.trans e), fun m e => U.2 m (h'.trans_lt e)⟩
theorem emit_send (hp : Owns i p) (N : Plain T) (U : Unused l j n) (r : rankOf p = j) (v) :
    code g i (emit i n e l (.send p.at v)) T = .pure ((.padded (v + (stream (.pad, i, i + 1, p.at, l.hist n)).1),
      l.after i n e (.send p.at v : Act rounds Val F)), T) ∧ Unused (l.after i n e (.send p.at v : Act rounds Val F)) (j + 1) n := by
  refine ⟨?_, fun a ha => ⟨fun x => x.elim (U.1 a (by omega)).1 fun x => ?_, (U.1 a (by omega)).2⟩, U.2⟩
  · rw [emit, if_pos ⟨hp.member, (U.1 _ r.ge).1⟩, show p.at.2 = {i, i + 1} from hp.2.1]; exact code_map (zero_pair hp.1 N ..) _
  · rw [x] at ha; exact absurd (r ▸ ha : rankOf p + 1 ≤ rankOf p) (by omega)
theorem mem_commit (hp : Owns i p) (N : Plain T) (U : Unused l j n) (r : rankOf p = j) (a : p.attempt = none) {b}
    (h : b ∈ (code g i (emit i n e l (.commit p.at 0)) T).support) : ∃ ρ y ts, Grows T b.2 ∧ b.2.1.G (rounds.ctx p, i, ρ) = some y ∧
      let c := (y.1, y.2 + shareBits (0 + (stream (.check, i, i + 1, p.at, l.hist n)).2.1)); b.1 = (.commitment c ts, l.vow n p.at c ρ) := by
  rw [emit, if_pos ⟨hp.member, (U.1 _ r.ge).2.2.2.2 a⟩, show p.at.2 = {i, i + 1} from hp.2.1, code_then (zero_pair hp.1 N ..)] at h
  obtain ⟨ρ, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨y, hy, h⟩ := mem_code (p := hashG _ _ _) h
  obtain ⟨gr, hy⟩ := mem_hash (code_ask (g := g) (i := i) _ ▸ hy)
  rw [code_then (tags_pair hp.1 (N.grow gr) ..)] at h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  exact ⟨ρ, y.1, _, gr, hy, rfl⟩
/-- The reply `e` lets party `i` pass the check at `a`, after which its run has the history `h`. -/
def Ready (g : Table) (i n : ℕ) (a : rounds.At) (l : (suite f).Local) (T : Tabs f) (e : (suite f).Proof) (h : (suite f).Hist) (k : ℕ) : Prop :=
  e.passes = some a ∧ ∃ l₁, code g i (hear i l e) T = .pure ((True, l₁), T) ∧ (l₁.after i n e (.passes a : Act rounds Val F)).hist n = h ∧
    Unused (l₁.after i n e (.passes a : Act rounds Val F)) k n
/-- The messages `ms` begin with the echo of party 0 to party 2, if it watches. -/
def Echoed (p : Place) (h : (suite f).Hist) (ms : List (suite f).Msg) (T : Tabs f) : Prop := rounds.watchers p = {2, 3} →
  ∃ k ts ms', ms = .passed ((f.prf k ((suite f).hashed (.passed, 0, 2, p.at, h))).2.2 :: ts) :: ms' ∧
    T.2 ((suite f).handle 0 2 (.passed, 0, 2, p.at, h)) = some k
def Watched (i : ℕ) (p : Place) : Prop := rounds.watchers p = ∅ ∨ i = 0 ∧ (rounds.watchers p = {0, 1} ∨ rounds.watchers p = {2, 3})
theorem mem_passes (hp : Owns i p) (W : Watched i p) (N : Plain T) {b} (h : b ∈ (code g i (emit i n e l (.passes p.at)) T).support) :
    Grows T b.2 ∧ b.1.2 = l.after i n e (.passes p.at : Act rounds Val F) ∧ ∀ ms, Echoed p (b.1.2.hist n) (b.1.1 :: ms) b.2 := by
  simp only [emit, if_pos hp.member.1, map_eq_pure_bind] at h
  obtain ⟨t, ht, h⟩ := mem_code h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  change t ∈ (code g i (tagsTo i .passed _ (rounds.watchers p)) T).support at ht
  rcases W with W | ⟨rfl, W | W⟩ <;> rw [W] at ht
  · rw [tagsTo, erase_empty, sort_empty] at ht
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ht
    exact ⟨.refl _, rfl, fun _ e => absurd (W.symm.trans e) (by decide)⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 (tags_pair (g := g) good0 N _ _ ▸ ht)
    exact ⟨.refl _, rfl, fun _ e => absurd (W.symm.trans e) (by decide)⟩
  · rw [tagsTo, show (({2, 3} : Finset ℕ).erase 0).sort (· ≤ ·) = [2, 3] by rw [erase_eq_of_notMem (by decide)]; exact sort_pair 2,
      List.mapM_cons, List.mapM_cons, List.mapM_nil, map_eq_pure_bind, LawfulMonad.bind_assoc] at ht
    obtain ⟨s, hs, ht⟩ := mem_code ht
    obtain ⟨gr, k, hk, es⟩ := stream_new good0 good2 _ hs
    rw [pure_bind, LawfulMonad.bind_assoc, code_then (code_map (stream_bad good0 (N.grow gr) (.inr rfl) _) _)] at ht
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ht
    exact ⟨gr, rfl, fun _ _ => ⟨k, _, _, by rw [es], hk⟩⟩
/-- Party 2 accepts the echo. -/
theorem ready_watch (hp : Owns 0 p) (W : rounds.watchers p = {2, 3}) (N : Plain T) {h ms k} (E : Echoed p h ms T) (U : Unused l k n)
    (r : k ≤ rankOf p) : Ready g 2 n p.at l T (passed p h ms) h k ∧ ∀ l, code g 2 (emit 2 n (passed p h ms) l (.passes p.at)) T =
      .pure ((.none, l.after 2 n (passed p h ms) (.passes p.at : Act rounds Val F)), T) := by
  obtain ⟨κ, ts, ms', rfl, hk⟩ := E W
  have S : p.at.2 = {0, 1} := hp.2.1
  have no : 2 ∉ p.at.2 := by rw [S]; decide
  refine ⟨⟨rfl, { l with dead := fun b => l.dead b ∨ b = p.at ∧ ¬ True }, ?_, update_self .., fun a ha => ?_, fun m hm => ?_⟩,
    fun l => by simp only [emit, if_neg no]; rfl⟩
  · rw [passed, hear, if_neg (by
      rw [show rounds.watchers p.at.1 = _ from W]
      exact not_or.2 ⟨no, not_or.2 ⟨by decide, not_or.2 ⟨by rw [S]; exact (by decide : ¬ 256 < #(({0, 1} : Finset ℕ) ∪ {2, 3})), (U.1 _ r).2.2.2.1⟩⟩⟩)]
    refine code_map (a := True) ?_ _
    rw [tagged, S, listOf, erase_eq_of_notMem (by decide), sort_pair 0, List.mapM_cons, List.mapM_cons, List.mapM_nil]
    refine (code_map ((code_then (code_map (stream_old good2 good0 _ hk) _) _).trans
      ((code_then ((code_then (code_map (stream_bad good2 N (.inl rfl) _) _) _).trans rfl) _).trans rfl)) _).trans ?_
    simp
  · simpa [Local.after, passed] using U.1 a ha
  · exact (update_of_ne hm.ne' ..).trans (U.2 m hm)
end Block.Controls.Wire
