import Refine.Graupel.Proof.DeliverBase
/-! # The crate's coordinator does what the model's does, on replies of the right form -/
noncomputable section
namespace Refine.Graupel.Deliver
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Finset Function Common Common.Threshold Rust graupel _root_.Graupel Deployment
open _root_.Graupel.Control (digestOf request)
set_option maxRecDepth 20000

theorem fits {a b : ℕ} (h : a ≤ b) (h' : b ≤ 2 ^ 24 := by norm_num) : a + 321 ≤ Usize.max := by have := usize_big; omega
theorem byParty_short {I : Finset Attempt} {S : Finset Party} {o : Attempt → ByParty Opener}
    (h : ∀ a, On (fun j => j ∈ S ∧ a ∈ I) (o a)) : (byParty o).length + 321 ≤ Usize.max := by
  have hI : #I ≤ 56 := by simpa using I.card_le_univ
  rw [byParty_length h]; exact fits (Nat.mul_le_mul (Nat.mul_le_mul_left 48 hI) (card_le S))
theorem values_short (v : ByAttempt (Fin P4)) : (valuesBytes v).length + 321 ≤ Usize.max := by
  rw [Hash.valuesBytes_length]; exact fits (Nat.mul_le_mul_left 5 (Hash.entries_le v))
theorem bodies_short {t x} (h : Shaped t x) : (bodiesBytes t x).length + 321 ≤ Usize.max := by
  have := card_le t.signers; have := t.extra.2
  rw [bodiesBytes_length h]; exact fits (b := 56 * (64 * 128 + 2688)) (Nat.mul_le_mul (by omega) (by omega))
theorem picked_fst (O : Table') (A μ w j) : (picked O A μ w j).1 = bestOffset A w j := rfl
theorem below_pure {D : Deployment} {O : Table'} {msg : Bytes} {l l' : List Bytes} {w pk} (h : l = l') :
    Below D O msg pk (pure l) (run D (pure l') w) := h ▸ fun _ => le_rfl
attribute [local irreducible] livePicks unmasked closing opening Deployment.exchange run Below heard response
  Refine.Graupel.chosen openedW digestOf
variable {D : Deployment} {O : Table'} {t : Task} {msg : Bytes} {p : Secrets} {hp : D.Dealt O p} {hi : p.id.val < D.N}
  {I : Finset Attempt} {w : Record} {n : ℕ} {V : Bytes → Bytes → Seed → Vec 5 ℤ → Vec 6 (ZMod 16) → Option Bytes}
theorem below_closing (hc : Coordinators) (hV : Stock (D.X O) V) {st : coordinator.Picked} {m : alloc.vec.Vec U8} {x U rid} {o : Attempt → ByParty Opener}
    (h : At t w n .idle (.requested t rid I) none) (ho : ∀ a, On (fun j => j ∈ t.signers ∧ a ∈ I) (o a))
    (hm : bytes m.val = byParty o) (hid : dig st.id = rid) (hμ : bytes st.mu.val = digestOf O p.table.pk msg)
    (hs : (D.setting O p hp hi).Picked st t x U (livePicks O t msg p.table.pk I rid x o)) :
    Below D O msg p.table.pk (closing D.F D.T D.N O t msg V p.table.pk I rid x o) (run D
      (D.exchange t 1 (.inr (some (bytes m.val))) (coordinator.Picked.return_v st) fun y =>
        D.exchange t 1 (.inr (some (bytes y.2.val))) (@coordinator.Returned.finish (D.X O) y.1) fun z =>
        pure (z.2.val.map (bytes ·.val))) w) := by
  obtain ⟨-, -, -, -, -, -, -, c1, -, c2⟩ := (hc (D.setting O p hp hi)).2 V
  have ask := ask_message D t h.clean h.second nofun (byParty_short ho)
  rw [decode_opened ho] at ask
  unfold closing
  generalize livePicks O t msg p.table.pk I rid x o = live at hs ⊢
  rw [hm]
  refine below_exchange ask ?_
  rintro _ v ⟨rfl, hv⟩
  obtain ⟨r, e, sent⟩ := replies_listed t 0 (fun j => .valueShares (v j)) fun _ _ => rfl
  obtain ⟨_, e', -, out⟩ := spec_imp_exists (c1 st t x U live r hs)
  obtain ⟨m, rfl, hm⟩ := out v ⟨hv, sent⟩
  refine ⟨r, _, e, e', ?_⟩
  have hon : On (· ∈ support live) fun a => (live a).map fun _ => returned t v a := fun a => by simp [support]
  have h := h.next (p₀' := .idle) (p₁' := .told t rid (support live)) (b' := none) (cs := []) (r := 1) (x := .inr (.openers o))
    (f := fun j => .valueShares (v j)) (by simp) fun j _ w' a b _ => by
      have : support (v j) = support live := support_of_on fun a => (hv j a).trans (by simp [support])
      simp [Record.next, a, b, this]
  have ask := ask_message D t (y := valuesBytes fun a => (live a).map fun _ => returned t v a) h.clean h.second nofun (values_short _)
  rw [decode_returned hon] at ask
  dsimp only
  rw [hm]
  refine below_exchange ask ?_
  rintro _ z ⟨rfl, hz⟩
  obtain ⟨r, e, sent⟩ := replies_listed t #t.signers (fun j => .responseShares (z j)) fun _ _ => rfl
  obtain ⟨_, e', -, out⟩ := spec_imp_exists (c2 ⟨st⟩ t x U live r hV hs)
  obtain ⟨l, rfl, hl⟩ := out z ⟨hz, sent⟩
  refine ⟨r, _, e, e', below_pure ?_⟩
  dsimp only at hl ⊢
  rw [hl, hμ, hid]
  rfl

theorem below_opening (hc : Coordinators) (hV : Stock (D.X O) V) {b : coordinator.Batch} {l f : alloc.vec.Vec U8} {x rid}
    (h : At t w n (.bound t rid) .idle none) (small : n ≤ 800) (hS : t.signers.Nonempty) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
    (hl : bytes l.val = attemptBytes I) (hf : bytes f.val = msg) (short : msg.length + 321 ≤ Usize.max) (plain : msg.head? ≠ some 255)
    (hb : (D.setting O p hp hi).Collected b t x {a | t.Has a}) (hid : dig b.id = rid) :
    Below D O msg p.table.pk (opening D.F D.T D.N O t msg V p.table.pk I rid x) (run D
      (D.exchange t 0 (.inr (some (bytes b.reply.val))) (fun _ => @coordinator.Batch.request_formatted (D.X O) b l.deref f.deref) fun y =>
        if bytes y.2.val ≠ requestBytes (fixed 64 y.2.val) I then pure [] else
        D.exchange t 1 (.inl (.sign (request D.T D.N p.table.pk t (fixed 64 y.2.val) I msg)))
          (@coordinator.Requested.list_openers (D.X O) y.1) fun y =>
        D.exchange t 1 (.inr (some (bytes y.2.val))) (coordinator.Picked.return_v y.1) fun y =>
        D.exchange t 1 (.inr (some (bytes y.2.val))) (@coordinator.Returned.finish (D.X O) y.1) fun z =>
        pure (z.2.val.map (bytes ·.val))) w) := by
  have s1 : f.deref.length + 64 ≤ Usize.max := by rw [Slice.length, Rust.deref_val, ← bytes_length, hf]; omega
  have s2 : n + 128 ≤ 1000 := by omega
  obtain ⟨-, c1, -, -, -, -, c2, -⟩ := (hc (D.setting O p hp hi)).2 fun _ _ _ _ _ => none
  have shaped := hb.2.2.2.1
  have ask := ask_message D t h.clean h.first nofun (bodies_short shaped)
  rw [decode_bodies hS shaped] at ask
  unfold opening
  rw [hb.2.2.2.2.1]
  refine below_exchange ask ?_
  rintro _ _ rfl
  obtain ⟨r, e, -⟩ := replies_listed t 0 (fun _ => .done) fun _ _ => rfl
  obtain ⟨out, e', asks⟩ := spec_imp_exists (c1 b t x _ l.deref f.deref hb s1)
  rw [← Rust.deref_val] at hl hf
  have sub : I ⊆ ({a | t.Has a} : Finset Attempt) := fun a ha => by simpa using has a ha
  rcases out with ⟨st, m⟩ | k
  swap
  · simp only [Setting.Asks] at asks
    split at asks
    · rename_i u; obtain ⟨I', a, -, -, d⟩ := u
      exact (d (attemptBytes_inj (hl.symm.trans a) ▸ sub)).elim
    · exact (asks.2 I hl any sub).elim
  obtain ⟨I', a1, -, -, a2, a3, a4, a6, a5⟩ := asks
  obtain rfl := attemptBytes_inj (hl.symm.trans a1)
  rw [hf] at a5
  have a5 : bytes st.mu.val = digestOf O p.table.pk msg := by unfold digestOf; exact a5
  refine ⟨r, _, e, e', ?_⟩
  rw [hid] at a6
  have a7 : Rust.fixed 64 m.val = rid := funext fun i => by
    rw [Rust.fixed, fix, a6, requestBytes, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_ofFn]; exact i.2),
      List.getElem?_ofFn, dif_pos i.2]
    rfl
  dsimp only
  rw [a7, if_neg (not_not.2 a6)]
  have h := h.next (p₀' := .idle) (p₁' := .idle) (b' := some rid) (cs := []) (r := 0) (x := .inr (.bodies x))
    (f := fun _ => .done) (by simp) fun j _ w' a b _ => by simp [Record.next, a, b]
  have ask := ask_command D t (c := .sign (request D.T D.N p.table.pk t rid I msg)) h.second
    (fun j hj => ⟨by rw [h.ready j hj rid rfl]; rfl, short, fun u => (plain u).elim⟩) (h.few.trans s2)
  refine below_exchange ask ?_
  rintro _ y ⟨rfl, hy, fit⟩
  obtain ⟨r, e, sent⟩ := replies_listed t 0 (fun j => .openers
    (D.F.hash (.request (D.F.hash (.bodies rid x)) I (digestOf O p.table.pk msg))) (y j).1 (y j).2) fun _ _ => rfl
  obtain ⟨_, e', -, out⟩ := spec_imp_exists (c2 st t x _ I r a2 any has (a4 ▸ hl))
  have out := out y hy (by simp only [reply] at sent ⊢; exact sent)
  rw [a3, hid, a5] at out
  obtain ⟨st', m, rfl, hm, b1, b2, b3⟩ := (if_pos fit).mp out
  have b3 : (D.setting O p hp hi).Picked st' t x (({a | t.Has a} : Finset Attempt) \ I) (livePicks O t msg p.table.pk I rid x (unmasked O t
      (D.F.hash (.request (D.F.hash (.bodies rid x)) I (digestOf O p.table.pk msg))) y)) := by
    unfold livePicks; exact b3
  refine ⟨r, _, e, e', below_closing hc hV (h.next (cs := [_]) (by simp) fun j _ w' a b c => ?_) (fun a j => ?_) hm
    (by rw [show st'.id = _ from b3.2.1, b1, a3, hid]) (b2 ▸ a5) b3⟩
  · simp [Record.next, a, b, request, c rid rfl]
  · by_cases hj : j ∈ t.signers <;> simp [unmasked, hj, (hy j).1 a]

theorem below_spec (hc : Coordinators) (hV : Stock (D.X O) V) (tb : Table) (hA : tb.A = O (.expandA tb.ρ)) {C : Finset Party}
    (honest : D.Honest t C I msg) (h : At t w 0 .idle .idle none) :
    Below D O msg tb.pk (spec D.F D.T D.N O t msg V (D.F.hash (.sharing tb.toPublished D.T D.N)) tb.pk I)
      (run D (D.coordinate t (D.X O) tb I msg) w) := by
  obtain ⟨few, many, good, any, has, short, plain⟩ := honest
  have big := usize_big
  replace short : msg.length + 321 ≤ Usize.max := by omega
  have hS' := card_le t.signers; have := t.extra.2; have := D.sizes
  have hS : t.signers.Nonempty := card_pos.1 (by omega)
  have hI : #I ≤ 56 := by simpa using I.card_le_univ
  let p : Secrets := ⟨0, D.T, D.N, tb, D.F.hash (.sharing tb.toPublished D.T D.N), 0, 0⟩
  have hi : p.id.val < D.N := show 0 < D.N by omega
  have hp : D.Dealt O p := ⟨rfl, rfl, hA⟩
  have hg : (D.setting O p hp hi).HoldsGroup (D.group tb) := (D.stored O p rfl rfl hi hA rfl).1.1
  obtain ⟨s, es, hs⟩ := Refine.Graupel.GameStepW1.vector_bytes (numbers t.signers) (by rw [numbers_length]; omega)
  obtain ⟨l, el, hl⟩ := Refine.Graupel.GameStepW1.vector_bytes (attemptBytes I) (by rw [attemptBytes_length]; omega)
  obtain ⟨f, ef, hf⟩ := Refine.Graupel.GameStepW1.vector_bytes msg short
  have hb : (⟨.ofNat _ (t.extra + 1)⟩ : U8).val = t.extra + 1 := Nat.mod_eq_of_lt (show _ < 256 by omega)
  have s1 : s.deref.length + 65 ≤ Usize.max := by rw [Slice.length, Rust.deref_val, ← bytes_length, hs, numbers_length]; omega
  obtain ⟨c1, c2, c3, c4⟩ := (hc (D.setting O p hp hi)).1
  obtain ⟨out, e, started⟩ := spec_imp_exists (c1 _ ⟨.ofNat _ (t.extra + 1)⟩ s.deref hg s1)
  rw [← Rust.deref_val] at hs
  rcases out with ⟨st, m⟩ | k
  swap
  · exact (started.2 t hb hs ⟨many, fun j hj => (good j hj).1⟩).elim
  obtain ⟨t', started, -, b1, b2, b0⟩ := started
  obtain rfl : t = t' := by
    cases t; cases t'
    simp only [Task.mk.injEq]
    exact ⟨numbers_inj (hs.symm.trans b2), Fin.ext (Nat.succ_injective (hb.symm.trans b1))⟩
  simp only [coordinate, es, el, ef]
  erw [got_ok e, Option.elim_some, if_neg (not_not.2 (show bytes m.val = taskBytes (D.handle tb) t from b0))]
  unfold spec
  refine below_exchange (ask_command D t h.first (fun _ _ => trivial) (h.few.trans (by norm_num))) ?_
  rintro _ c rfl
  obtain ⟨r, e, sent⟩ := replies_listed t 0 (fun j => .coinCommitment (c j)) fun _ _ => rfl
  have listedSent {k : ℕ} (c : Party → Fin k → Fin 256) {r : Replies} (h : Sent r t.signers fun j => some (List.ofFn (c j))) :
      Sent r t.signers fun j => (listed t c j).map List.ofFn :=
    h.trans (List.map_congr_left fun j hj => by simp [listed, (mem_sort _).1 hj])
  obtain ⟨_, e', -, out⟩ := spec_imp_exists (c2 st t r started)
  obtain ⟨st₂, m, rfl, a1, hm, a2⟩ := out _ (on_listed c) (listedSent c sent)
  refine ⟨r, _, e, e', ?_⟩
  have h := h.next (p₀' := .committed t) (p₁' := .idle) (b' := none) (cs := [.other (.inl t)]) (r := 0) (x := .inl (.other (.inl t)))
    (f := fun j => .coinCommitment (c j)) (by simp) fun j _ w' a b _ => by simp [Record.next, a, b]
  have ask := ask_message D t (y := row (entries (listed t c))) h.clean h.first nofun (fits (Hash.row_entries_le _))
  rw [decode_commitments (on_listed c)] at ask
  dsimp only
  rw [hm]
  refine below_exchange ask ?_
  rintro _ o ⟨rfl, fit⟩
  obtain ⟨r, e, sent⟩ := replies_listed t 0 (fun j => .coinOpener (o j)) fun _ _ => rfl
  obtain ⟨_, e', -, out⟩ := spec_imp_exists (c3 st₂ t _ r (a1 ▸ started) (on_listed c) (a2 ▸ hm))
  have out := out _ (on_listed o) (listedSent o sent)
  rw [if_pos fun j v hv => by
    by_cases hj : j ∈ t.signers <;> simp only [listed, hj, if_true, if_false, Option.mem_def, reduceCtorEq, Option.some.injEq] at hv ⊢
    rw [a1, started.2.1, ← hv]; exact fit j hj] at out
  obtain ⟨m, rfl, hm⟩ := out
  refine ⟨r, _, e, e', ?_⟩
  have h := h.next (p₀' := .opened t) (p₁' := .idle) (b' := none) (cs := []) (r := 0) (x := .inr (.coinCommitments (listed t c)))
    (f := fun j => .coinOpener (o j)) (by simp) fun j _ w' a b _ => by simp [Record.next, a, b]
  have ask := ask_message D t (y := row (entries (listed t o))) h.clean h.first nofun (fits (Hash.row_entries_le _))
  rw [decode_coins (on_listed o)] at ask
  dsimp only
  rw [hm]
  refine below_exchange ask ?_
  rintro _ ⟨rid, y⟩ ⟨rfl, hy⟩
  obtain ⟨r, e, sent⟩ := replies_listed t 0 (fun j => .commitments rid (y j)) fun _ _ => rfl
  obtain ⟨_, e', -, out⟩ := spec_imp_exists (c4 ⟨st₂.started⟩ t r (a1 ▸ started))
  have out := out (fun _ => rid) y hy sent
  rw [if_pos fun _ _ _ _ => rfl] at out
  obtain ⟨b, _, rfl, hid, rfl, hb⟩ := out
  obtain ⟨j₀, m₀⟩ := id hS
  refine ⟨r, _, e, e', below_opening (p := p) hc hV (h.next (cs := []) (by simp) fun j _ w' a b _ => ?_) (by norm_num) hS any has hl hf
    short plain hb (hid j₀ m₀)⟩
  simp [Record.next, a, b]
end Refine.Graupel.Deliver
