import Cost.Proof.Nilas.Tools
/-! # Nilas on the machine: the fields of a run -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
variable {E : Library} {v w : Val} {c c' : Code} {b m m' L T : ℕ} {P : Params}

/-! ## Sizes -/
def listBits : ℕ := 2 ^ 25 + 1024
theorem size_committee {C : Committee (stock L).PK} (h : C.Ok) : (code C).size ≤ listBits := by
  obtain ⟨-, h1, h2, h3, h4⟩ := h
  have a := size_nat (x := C.t) (k := 8) (by omega); have b := size_nat (x := C.n) (k := 8) (by omega); have c := size_nat h3
  have d := size_list (l := C.keys) (k := 128) (b := 2 ^ 18 - 1) (by omega) fun x _ => by
    have := size_mat x.1.2; have := size_six x.2; have : (code x.1.1).size ≤ 258 := Small.out (α := Fin 32 → Fin 256) _
    change (code x.1.1).size + (code x.1.2).size + 1 + (code x.2).size + 1 ≤ _; omega
  change (code C.t).size + ((code C.n).size + ((code C.last).size + (code C.keys).size + 1) + 1) + 1 ≤ _
  unfold listBits; omega
def little (k : ℕ) : Rep Pair := fun s w => w = code s ∧ Little k s
def trm : Rep Terms := fun τ w => w = code τ ∧ τ.notBefore < 2 ^ 64 ∧ τ.notAfter < 2 ^ 64 ∧ τ.free.length ≤ 255
def opn : Rep Opened := fun o w => w = code o ∧ o.S.length ≤ 128 ∧ (∀ j ∈ o.S, j ≤ 128) ∧ o.ds.length ≤ 128 ∧
  o.terms.notBefore < 2 ^ 64 ∧ o.terms.notAfter < 2 ^ 64 ∧ o.terms.free.length ≤ 255
def bnd (T : ℕ) : Rep (Binding b) := fun β w => w = code β ∧ β.mu.length = 64 ∧ β.ds.length = T
def non (T : ℕ) : Rep (Nonce b) := fun e w => w = code e ∧ GoodNonce T e
theorem bound_rep {e : Nonce b} (h : GoodNonce T e) : maybe (bnd T) e.bound (code e.bound) := by
  have := h.2; revert this; cases e.bound; exacts [fun _ => rfl, fun u => ⟨rfl, rfl, u _ rfl⟩]
theorem size_pair {k : ℕ} {s : Pair} (h : Little k s) : (code s).size ≤ 2816 * (k + 1) + 3 := by
  have := size_fn h.1; have := size_fn h.2; change (code s.1).size + (code s.2).size + 1 ≤ _; omega
theorem size_terms {τ : Terms} (h : trm τ w) : (code τ).size ≤ 2174 := by
  have := size_nat h.2.1; have := size_nat h.2.2.1
  have := (sized_pack (y := τ.free) (a := 2042)).2 ⟨rfl, by have := h.2.2.2; omega⟩ |>.2
  change (code τ.notBefore).size + ((code τ.notAfter).size + (num (pack τ.free)).size + 1) + 1 ≤ _; omega
theorem size_digs {l : List Dig} (h : l.length ≤ 128) : (code l).size ≤ 65921 := size_list h fun x _ => dig_size x
theorem size_places {l : List ℕ} (h : l.length ≤ 128) (h' : ∀ j ∈ l, j ≤ 128) : (code l).size ≤ 1281 :=
  size_list h fun j hj => size_nat (k := 8) (by have := h' j hj; omega)
theorem size_opened {o : Opened} (h : opn o w) : (code o).size ≤ 2 ^ 17 := by
  have := size_places h.2.1 h.2.2.1; have := size_digs h.2.2.2.1; have := size_terms (w := code o.terms) ⟨rfl, h.2.2.2.2⟩
  have := size_six o.sum; have := dig_size o.kid; have := turns_size o.r; have : (code o.salt).size ≤ 258 := Small.out (α := Salt) _
  change (code o.S).size + ((code o.ds).size + ((code o.salt).size + ((code o.sum).size + ((code o.terms).size + ((code o.kid).size +
    (code o.r).size + 1) + 1) + 1) + 1) + 1) + 1 ≤ _; omega
theorem size_nonce (hb : b ≤ 16) (hT : T ≤ 128) {e : Nonce b} (h : GoodNonce T e) : (code e).size ≤ 2 ^ 18 - 8 := by
  have := size_pair h.1; have := dig_size e.cm; have : (code e.op).size ≤ 386 := Small.out (α := Seed) _
  have : (code e.bound).size ≤ 100000 := by
    have := h.2; revert this
    cases e.bound with
    | none => exact fun _ => show 1 ≤ _ by decide
    | some β =>
      intro u; obtain ⟨u1, u2⟩ := u β rfl
      have := (sized_pack (y := β.mu) (a := 514)).2 ⟨rfl, by omega⟩ |>.2
      have := size_digs (l := β.ds) (by omega); have := pad_size hb β.sum; have := turns_size β.g
      have : (code β.salt).size ≤ 258 := Small.out (α := Salt) _
      change 2 + ((num (pack β.mu)).size + ((code β.salt).size + ((code β.ds).size + ((code β.sum).size + (code β.g).size + 1) + 1) + 1) + 1) + 1 ≤ _
      omega
  change (code e.y).size + ((code e.op).size + ((code e.cm).size + (code e.bound).size + 1) + 1) + 1 ≤ _; omega

/-! ## Reading fields -/
variable [Ok P] {r : Party P L} {o : Opened} {τ : Terms} {e : Nonce b} {β : Binding b}
theorem opn_of (h : Good r) (ho : o ∈ r.opened) : opn o (code o) := by
  obtain ⟨⟨a1, -, a2, -⟩, a3, a4, a5, a6⟩ := h.opened o ho
  have := Ok.T (P := P); have := h.list.1.2.2.1; have := h.list.1.2.2.2.1
  exact ⟨rfl, by omega, fun j hj => by have := (a2 j hj).2; omega, by omega, by omega, by omega, a6⟩
theorem opened_rep (h : Good r) : maybe opn r.opened (code r.opened) := by
  have := fun o => opn_of (o := o) h; revert this; cases r.opened; exacts [fun _ => rfl, fun u => ⟨rfl, u _ rfl⟩]
theorem party_split (u : party r w) : ∃ y, w = pair (code (view r).1) y := by
  cases w with | num => cases u.1 | pair x y => exact ⟨y, congrArg (pair · y) u.1⟩
theorem at_p (u : party r w) : run E (.comp .fst .fst) w = pure (code r.p, 3) := by
  obtain ⟨y, rfl⟩ := party_split u; rfl
instance [h : Ev E v r party c m] : Ev E v r.p (sized 33) (.comp (.comp .fst .fst) c) (m + 3 + 1) :=
  h.comp fun _ u => ⟨_, _, at_p u, ⟨rfl, size_nat u.2.2.p⟩, le_rfl⟩
theorem code_p (h : Ev E v r party c m) : Ev E v r.p asCode (.comp (.comp .fst .fst) c) (m + 3 + 1) :=
  h.comp fun _ u => ⟨_, _, at_p u, rfl, le_rfl⟩
theorem at_L (u : party r w) : run E (.comp .fst (.comp .snd .fst)) w = pure (code r.L, 5) := by
  obtain ⟨y, rfl⟩ := party_split u; rfl
instance [h : Ev E v r party c m] : Ev E v r.L (sized listBits) (.comp (.comp .fst (.comp .snd .fst)) c) (m + 5 + 1) :=
  h.comp fun _ u => ⟨_, _, at_L u, ⟨rfl, size_committee u.2.2.list.1⟩, le_rfl⟩
theorem code_L (h : Ev E v r party c m) : Ev E v r.L asCode (.comp (.comp .fst (.comp .snd .fst)) c) (m + 5 + 1) :=
  h.comp fun _ u => ⟨_, _, at_L u, rfl, le_rfl⟩
theorem at_h (u : party r w) : run E (.comp .fst (.comp .snd (.comp .snd .fst))) w = pure (code r.h, 7) := by
  obtain ⟨y, rfl⟩ := party_split u; rfl
instance [h : Ev E v r party c m] : Ev E v r.h (sized 514) (.comp (.comp .fst (.comp .snd (.comp .snd .fst))) c) (m + 7 + 1) :=
  h.comp fun _ u => ⟨_, _, at_h u, ⟨rfl, dig_size _⟩, le_rfl⟩
theorem code_h (h : Ev E v r party c m) : Ev E v r.h asCode (.comp (.comp .fst (.comp .snd (.comp .snd .fst))) c) (m + 7 + 1) :=
  h.comp fun _ u => ⟨_, _, at_h u, rfl, le_rfl⟩
theorem at_i (u : party r w) : run E (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) w = pure (code r.i, 9) := by
  obtain ⟨y, rfl⟩ := party_split u; rfl
instance [h : Ev E v r party c m] : Ev E v r.i (sized 9) (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) c) (m + 9 + 1) :=
  h.comp fun _ u => ⟨_, _, at_i u, ⟨rfl, size_nat (k := 8) (by have := u.2.2.i.2; omega)⟩, le_rfl⟩
theorem code_i (h : Ev E v r party c m) : Ev E v r.i asCode (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) c) (m + 9 + 1) :=
  h.comp fun _ u => ⟨_, _, at_i u, rfl, le_rfl⟩
theorem at_s (u : party r w) : run E (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) w = pure (code r.s, 11) := by
  obtain ⟨y, rfl⟩ := party_split u; rfl
instance [h : Ev E v r party c m] : Ev E v r.s (little 24) (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) c) (m + 11 + 1) :=
  h.comp fun _ u => ⟨_, _, at_s u, ⟨rfl, u.2.2.s⟩, le_rfl⟩
theorem code_s (h : Ev E v r party c m) : Ev E v r.s asCode (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) c) (m + 11 + 1) :=
  h.comp fun _ u => ⟨_, _, at_s u, rfl, le_rfl⟩
theorem at_op (u : party r w) : run E (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))) w = pure (code r.op, 13) := by
  obtain ⟨y, rfl⟩ := party_split u; rfl
instance [h : Ev E v r party c m] : Ev E v r.op (sized 386) (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))) c) (m + 13 + 1) :=
  h.comp fun _ u => ⟨_, _, at_op u, ⟨rfl, Small.out (α := Seed) _⟩, le_rfl⟩
theorem code_op (h : Ev E v r party c m) : Ev E v r.op asCode (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))) c) (m + 13 + 1) :=
  h.comp fun _ u => ⟨_, _, at_op u, rfl, le_rfl⟩
theorem at_cm (u : party r w) : run E (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))) w = pure (code r.cm, 15) := by
  obtain ⟨y, rfl⟩ := party_split u; rfl
instance [h : Ev E v r party c m] : Ev E v r.cm (sized 514) (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))) c) (m + 15 + 1) :=
  h.comp fun _ u => ⟨_, _, at_cm u, ⟨rfl, dig_size _⟩, le_rfl⟩
theorem code_cm (h : Ev E v r party c m) : Ev E v r.cm asCode (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))) c) (m + 15 + 1) :=
  h.comp fun _ u => ⟨_, _, at_cm u, rfl, le_rfl⟩
theorem at_opened (u : party r w) : run E (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))) w = pure (code r.opened, 17) := by
  obtain ⟨y, rfl⟩ := party_split u; rfl
instance [h : Ev E v r party c m] : Ev E v r.opened (maybe opn) (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))) c) (m + 17 + 1) :=
  h.comp fun _ u => ⟨_, _, at_opened u, opened_rep u.2.2, le_rfl⟩
theorem code_opened (h : Ev E v r party c m) : Ev E v r.opened asCode (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))) c) (m + 17 + 1) :=
  h.comp fun _ u => ⟨_, _, at_opened u, rfl, le_rfl⟩
theorem at_key (u : party r w) : run E (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))))) w = pure (code r.key, 19) := by
  obtain ⟨y, rfl⟩ := party_split u; rfl
instance [h : Ev E v r party c m] : Ev E v r.key (maybe (sized 38401)) (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))))) c) (m + 19 + 1) :=
  h.comp fun _ u => ⟨_, _, at_key u, (by cases r.key; exacts [rfl, ⟨rfl, rfl, size_six _⟩]), le_rfl⟩
theorem code_key (h : Ev E v r party c m) : Ev E v r.key asCode (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))))) c) (m + 19 + 1) :=
  h.comp fun _ u => ⟨_, _, at_key u, rfl, le_rfl⟩
theorem at_made (u : party r w) : run E (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))))) w = pure (code r.made, 21) := by
  obtain ⟨y, rfl⟩ := party_split u; rfl
instance [h : Ev E v r party c m] : Ev E v r.made (sized 15) (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))))) c) (m + 21 + 1) :=
  h.comp fun _ u => ⟨_, _, at_made u, ⟨rfl, size_nat (k := 14) (by have := u.2.2.counts.1; have := Ok.cap (P := P); omega)⟩, le_rfl⟩
theorem code_made (h : Ev E v r party c m) : Ev E v r.made asCode (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))))) c) (m + 21 + 1) :=
  h.comp fun _ u => ⟨_, _, at_made u, rfl, le_rfl⟩
theorem at_count (u : party r w) : run E (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))))))) w = pure (code r.count, 23) := by
  obtain ⟨y, rfl⟩ := party_split u; rfl
instance [h : Ev E v r party c m] : Ev E v r.count (sized 15) (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))))))) c) (m + 23 + 1) :=
  h.comp fun _ u => ⟨_, _, at_count u, ⟨rfl, size_nat (k := 14) (by have := u.2.2.counts.2.1; have := Ok.cap (P := P); omega)⟩, le_rfl⟩
theorem code_count (h : Ev E v r party c m) : Ev E v r.count asCode (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))))))) c) (m + 23 + 1) :=
  h.comp fun _ u => ⟨_, _, at_count u, rfl, le_rfl⟩
theorem at_answered (u : party r w) : run E (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))))))) w = pure (code r.answered, 25) := by
  obtain ⟨y, rfl⟩ := party_split u; rfl
instance [h : Ev E v r party c m] : Ev E v r.answered (sized 15) (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))))))) c) (m + 25 + 1) :=
  h.comp fun _ u => ⟨_, _, at_answered u, ⟨rfl, size_nat (k := 14) (by have := u.2.2.counts; have := Ok.cap (P := P); omega)⟩, le_rfl⟩
theorem code_answered (h : Ev E v r party c m) : Ev E v r.answered asCode (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))))))) c) (m + 25 + 1) :=
  h.comp fun _ u => ⟨_, _, at_answered u, rfl, le_rfl⟩
theorem at_ledger (u : party r w) : run E (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))))))))) w = pure (code r.ledger, 27) := by
  obtain ⟨y, rfl⟩ := party_split u; rfl
instance [h : Ev E v r party c m] : Ev E v r.ledger (listed (sized 54)) (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))))))))) c) (m + 27 + 1) :=
  h.comp fun _ u => ⟨_, _, at_ledger u, ⟨_, code_listed r.ledger, fun j => ⟨rfl, size_nat (k := 53) (by have := u.2.2.ledger j; have := Ok.B (P := P); omega)⟩⟩, le_rfl⟩
theorem code_ledger (h : Ev E v r party c m) : Ev E v r.ledger asCode (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))))))))) c) (m + 27 + 1) :=
  h.comp fun _ u => ⟨_, _, at_ledger u, rfl, le_rfl⟩
theorem at_spent (u : party r w) : run E (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))))))))) w = pure (code r.spent, 27) := by
  obtain ⟨y, rfl⟩ := party_split u; rfl
instance [h : Ev E v r party c m] : Ev E v r.spent (asCode) (.comp (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))))))))) c) (m + 27 + 1) :=
  h.comp fun _ u => ⟨_, _, at_spent u, rfl, le_rfl⟩
theorem code_spent (h : Ev E v r party c m) : Ev E v r.spent asCode (.comp (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))))))))) c) (m + 27 + 1) :=
  h.comp fun _ u => ⟨_, _, at_spent u, rfl, le_rfl⟩
instance [h : Ev E v o opn c m] : Ev E v o.S (many (sized 9) 128) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨code o.S, _, by rw [u.1]; rfl, many_bound u.2.1 fun j hj => size_nat (k := 8) (by have := u.2.2.1 j hj; omega), le_rfl⟩
instance [h : Ev E v o opn c m] : Ev E v o.ds (many (sized 514) 128) (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ u => ⟨code o.ds, _, by rw [u.1]; rfl, many_small u.2.2.2.1, le_rfl⟩
instance [h : Ev E v o opn c m] : Ev E v o.salt (sized 258) (.comp (.comp .fst (.comp .snd .snd)) c) (m + 5 + 1) :=
  h.comp fun _ u => ⟨code o.salt, _, by rw [u.1]; rfl, ⟨rfl, Small.out (α := Salt) _⟩, le_rfl⟩
instance [h : Ev E v o opn c m] : Ev E v o.sum (sized 38401) (.comp (.comp .fst (.comp .snd (.comp .snd .snd))) c) (m + 7 + 1) :=
  h.comp fun _ u => ⟨code o.sum, _, by rw [u.1]; rfl, ⟨rfl, size_six _⟩, le_rfl⟩
instance [h : Ev E v o opn c m] : Ev E v o.terms (trm) (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd .snd)))) c) (m + 9 + 1) :=
  h.comp fun _ u => ⟨code o.terms, _, by rw [u.1]; rfl, ⟨rfl, u.2.2.2.2⟩, le_rfl⟩
instance [h : Ev E v o opn c m] : Ev E v o.kid (sized 514) (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))) c) (m + 11 + 1) :=
  h.comp fun _ u => ⟨code o.kid, _, by rw [u.1]; rfl, ⟨rfl, dig_size _⟩, le_rfl⟩
instance [h : Ev E v o opn c m] : Ev E v o.r (sized 1600) (.comp (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))) c) (m + 11 + 1) :=
  h.comp fun _ u => ⟨code o.r, _, by rw [u.1]; rfl, ⟨rfl, turns_size _⟩, le_rfl⟩
instance [h : Ev E v τ trm c m] : Ev E v τ.notBefore (sized 65) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨code τ.notBefore, _, by rw [u.1]; rfl, ⟨rfl, size_nat u.2.1⟩, le_rfl⟩
instance [h : Ev E v τ trm c m] : Ev E v τ.notAfter (sized 65) (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ u => ⟨code τ.notAfter, _, by rw [u.1]; rfl, ⟨rfl, size_nat u.2.2.1⟩, le_rfl⟩
instance [h : Ev E v τ trm c m] : Ev E v τ.free (sized 2042) (.comp (.comp .snd .snd) c) (m + 3 + 1) :=
  h.comp fun _ u => ⟨code τ.free, _, by rw [u.1]; rfl, sized_pack.2 ⟨rfl, by have := u.2.2.2; omega⟩, le_rfl⟩
instance [h : Ev E v e (non T) c m] : Ev E v e.y (little 24) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨code e.y, _, by rw [u.1]; rfl, ⟨rfl, u.2.1⟩, le_rfl⟩
instance [h : Ev E v e (non T) c m] : Ev E v e.op (sized 386) (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ u => ⟨code e.op, _, by rw [u.1]; rfl, ⟨rfl, Small.out (α := Seed) _⟩, le_rfl⟩
instance [h : Ev E v e (non T) c m] : Ev E v e.cm (sized 514) (.comp (.comp .fst (.comp .snd .snd)) c) (m + 5 + 1) :=
  h.comp fun _ u => ⟨code e.cm, _, by rw [u.1]; rfl, ⟨rfl, dig_size _⟩, le_rfl⟩
instance [h : Ev E v e (non T) c m] : Ev E v e.bound (maybe (bnd T)) (.comp (.comp .snd (.comp .snd .snd)) c) (m + 5 + 1) :=
  h.comp fun _ u => ⟨code e.bound, _, by rw [u.1]; rfl, bound_rep u.2, le_rfl⟩
instance [h : Ev E v β (bnd T) c m] : Ev E v β.mu (sized 514) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨code β.mu, _, by rw [u.1]; rfl, sized_pack.2 ⟨rfl, by have := u.2.1; omega⟩, le_rfl⟩
instance [h : Ev E v β (bnd T) c m] : Ev E v β.salt (sized 258) (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ u => ⟨code β.salt, _, by rw [u.1]; rfl, ⟨rfl, Small.out (α := Salt) _⟩, le_rfl⟩
instance [h : Ev E v β (bnd T) c m] : Ev E v β.ds (asCode) (.comp (.comp .fst (.comp .snd .snd)) c) (m + 5 + 1) :=
  h.comp fun _ u => ⟨code β.ds, _, by rw [u.1]; rfl, rfl, le_rfl⟩
instance [h : Ev E v β (bnd T) c m] : Ev E v β.sum (asCode) (.comp (.comp .fst (.comp .snd (.comp .snd .snd))) c) (m + 7 + 1) :=
  h.comp fun _ u => ⟨code β.sum, _, by rw [u.1]; rfl, rfl, le_rfl⟩
instance [h : Ev E v β (bnd T) c m] : Ev E v β.g (sized 1600) (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) c) (m + 7 + 1) :=
  h.comp fun _ u => ⟨code β.g, _, by rw [u.1]; rfl, ⟨rfl, turns_size _⟩, le_rfl⟩
instance [h : Ev E v r party c m] : Ev E v r.L.n (sized 9) (.comp (.comp (.comp .fst .snd) (.comp .fst (.comp .snd .fst))) c) (m + 9 + 1) :=
  h.comp fun _ u => evAfter (⟨_, _, rfl, ⟨rfl, size_nat (x := r.L.n) (k := 8) (by have := u.2.2.list.1.2.2.1; omega)⟩, le_rfl⟩ :
    Ev E (code r.L) r.L.n (sized 9) (.comp .fst .snd) 3) (at_L u)
instance [h : Ev E v r party c m] :
    Ev E v r.L.last (sized 65) (.comp (.comp (.comp .fst (.comp .snd .snd)) (.comp .fst (.comp .snd .fst))) c) (m + 11 + 1) :=
  h.comp fun _ u => evAfter (⟨_, _, rfl, ⟨rfl, size_nat u.2.2.list.1.2.2.2.1⟩, le_rfl⟩ :
    Ev E (code r.L) r.L.last (sized 65) (.comp .fst (.comp .snd .snd)) 5) (at_L u)
instance [h : Ev E v r party c m] : Ev E v r.nonces (table (maybe (non P.T))) (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, fun k => by
    rw [u.2.1 k]; have := u.2.2.nonces k; revert this; cases r.nonces k; exacts [fun _ => rfl, fun g => ⟨rfl, rfl, g _ rfl⟩], le_rfl⟩
theorem code_nonces (h : Ev E v r party c m) : Ev E v r.nonces (table asCode) (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.2.1, le_rfl⟩
/-- A run from the code of its fields and the table of its nonces. -/
theorem ev_party (h : Ev E v (view r).1 asCode c m) (h' : Ev E v r.nonces (table asCode) c' m') (g : Good r) :
    Ev E v r party (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, p, p'⟩ => by subst e; exact ⟨p, p', g⟩
theorem code_of_non (h : Ev E v e (non T) c m) : Ev E v e asCode c m := h.as fun _ u => u.1
theorem put_nonce {f : ℕ → Option (Nonce b)} {k j : ℕ} {y : Option (Nonce b)} {c'' m''} (h : Ev E v f (table asCode) c m) (h' : Ev E v k (sized j) c' m')
    (h'' : Ev E v y asCode c'' m'') : Ev E v (update f k y) (table asCode) (ap .put c (.pair c' c'')) (m + (m' + m'' + 1) + 1 + 2 * j + 1) := inferInstance
/-- The run with new values of the fields that steps change. -/
theorem ev_set {op opened key nonces made count answered ledger spent} {c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : Code} {m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ : ℕ}
    (h : Ev E v r party c m) (h₁ : Ev E v op asCode c₁ m₁) (h₂ : Ev E v opened asCode c₂ m₂) (h₃ : Ev E v key asCode c₃ m₃)
    (h₄ : Ev E v made asCode c₄ m₄) (h₅ : Ev E v count asCode c₅ m₅) (h₆ : Ev E v answered asCode c₆ m₆) (h₇ : Ev E v ledger asCode c₇ m₇)
    (h₈ : Ev E v spent asCode c₈ m₈) (h₉ : Ev E v nonces (table asCode) c₉ m₉)
    (g : Good (⟨r.p, r.L, r.h, r.i, r.s, op, r.cm, opened, key, nonces, made, count, answered, ledger, spent⟩ : Party P L)) :
    Ev E v (⟨r.p, r.L, r.h, r.i, r.s, op, r.cm, opened, key, nonces, made, count, answered, ledger, spent⟩ : Party P L) party
      (.pair (.pair (.comp (.comp .fst .fst) c) (.pair (.comp (.comp .fst (.comp .snd .fst)) c) (.pair (.comp (.comp .fst (.comp .snd (.comp .snd .fst))) c)
        (.pair (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) c) (.pair (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) c)
        (.pair c₁ (.pair (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))) c)
        (.pair c₂ (.pair c₃ (.pair c₄ (.pair c₅ (.pair c₆ (.pair c₇ c₈))))))))))))) c₉)
      (6 * m + m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + m₇ + m₈ + m₉ + 70) := by
  have x := code_pair (code_p h) (code_pair (code_L h) (code_pair (code_h h) (code_pair (code_i h) (code_pair (code_s h) (code_pair h₁
    (code_pair (code_cm h) (code_pair h₂ (code_pair h₃ (code_pair h₄ (code_pair h₅ (code_pair h₆ (code_pair h₇ h₈))))))))))))
  exact (ev_party (r := ⟨r.p, r.L, r.h, r.i, r.s, op, r.cm, opened, key, nonces, made, count, answered, ledger, spent⟩) x h₉ g).le (by omega)
end Cost.Nilas
