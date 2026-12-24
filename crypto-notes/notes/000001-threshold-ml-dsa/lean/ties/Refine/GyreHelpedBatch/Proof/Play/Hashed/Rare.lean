import Refine.GyreHelpedBatch.Proof.Play.Hashed.RareAsks
/-! # Bad events are rare -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal
variable {c : Scene} {α : Type} {u : (s : Spot c) → s.V} (ω : Table c.p lock) (key : Keys c) (k : Notes c)

/-- At most `m` new digests and at most `l` long or locked streams. -/
def Few (u : (s : Spot c) → s.V) (m l : ℕ) (p : Traced c α) (Φ : α → Prop) : Prop := ∀ t a t', Go u false p t a t' →
  Φ a ∧ digs t' ≤ digs t + m ∧ locks t' ≤ locks t + l ∧ wide t'.named ≤ wide t.named + 3 * m + l
theorem Only.few {A X} {p : Traced c α} {Φ m l} (h : Only u (Among A X) p Φ) (hm : A.length ≤ m) (hl : X.toList.length ≤ l) : Few u m l p Φ :=
  fun _ _ _ g => let ⟨a, b⟩ := h _ _ _ g; let ⟨d1, d2, d3⟩ := b.counts; ⟨a, by omega, by omega, by omega⟩
theorem Few.bind {β : Type} {p : Traced c α} {f : α → Traced c β} {Φ Ψ m l m' l'} (h : Few u m l p Φ) (hf : ∀ a, Φ a → Few u m' l' (f a) Ψ) :
    Few u (m + m') (l + l') (p >>= f) Ψ := fun _ _ _ g =>
  let ⟨a, _, g1, g2⟩ := go_bind.1 g; let ⟨a1, a2, a3, a4⟩ := h _ _ _ g1; let ⟨b1, b2, b3, b4⟩ := hf a a1 _ _ _ g2
  ⟨b1, by omega, by omega, by omega⟩
theorem Few.mono {p : Traced c α} {Φ Φ' m l m' l'} (h : Few u m l p Φ) (hm : m ≤ m') (hl : l ≤ l') (i : ∀ a, Φ a → Φ' a) : Few u m' l' p Φ' :=
  fun _ _ _ g => let ⟨a1, a2, a3, a4⟩ := h _ _ _ g; ⟨i _ a1, by omega, by omega, by omega⟩
theorem only_probe {A X} (r z v) : Only u (Among A X) (probe r z v) Any := fun t a t' g => by
  unfold Go probe at g
  split_ifs at g
  · cases g; exact ⟨trivial, .same rfl rfl⟩
  · exact ((Only.use (P := Among A X) (s := .hid r (.mac z)) False.elim).bind fun _ _ => .flag _) t a t' g
def isTake : Query c → Bool | .inl ⟨.take .., _⟩ => true | _ => false
theorem few_probes (q) : Few u (isTake q).toNat 0 (probes key k q) Any := by
  have none : Few u (isTake q).toNat 0 (pure () : Traced c Unit) Any := (Only.pure (P := Among [] none) trivial).few (Nat.zero_le _) le_rfl
  unfold probes
  split
  · split
    · split_ifs
      · split
        · split
          · exact (only_probe (A := []) (X := .none) _ _ _).few le_rfl le_rfl
          · exact none
        · exact none
      · exact none
    · exact none
  · split
    · dsimp only
      split_ifs
      · split
        · refine Only.few (A := [_]) (X := .none) ((Only.use fun _ => List.mem_singleton_self _).bind fun _ _ =>
            (Only.mapM fun a _ => ?_).bind fun _ _ => only_probe _ _ _) le_rfl le_rfl
          cases decide (a ∉ c.Ch) <;> exact .map _ (Only.use False.elim).any
        · exact none
      · exact none
    · exact none
  · exact none
/-- A request that the counts `Q` or `a` read. -/
def counted (q : Query c) : Bool := q.isRight || isCode q
theorem few_served (q B) : Few u (3 * (isCode q).toNat + q.isRight.toNat - (isTake q).toNat) q.isRight.toNat (served ω key k q B)
    fun y => y.1.2.strange.length ≤ k.strange.length + 1024 * (counted q).toNat := by
  have run {q : Query c} {A m n} (hq : served ω key k q B = serveT (serve ω (whereOf key k q)) (shim key q k) B)
      (hw : (whereOf key k q).Only u (Among A none)) (h : Asks u (Among A none) (Long k n) (shim key q k)) (hm : A.length ≤ m) {l} :
      Few u m l (served ω key k q B) fun y => y.1.2.strange.length ≤ k.strange.length + n :=
    hq ▸ (Asks.served ω hw h B).few hm (Nat.zero_le _)
  rcases q with ⟨a, ha⟩ | z
  swap
  · rcases z with z | z | z
    · exact run (A := [.dig z]) rfl only_none ((Asks.hashed k fun _ => List.mem_singleton_self _).imp fun y s =>
        (congrArg List.length s.2).le.trans (Nat.le_add_right _ _)) le_rfl
    · exact run (A := []) rfl only_none (by
        refine Asks.map _ ((Asks.look (P := Among [] none) (z := .mac z) False.elim).imp fun _ _ => ?_); exact Nat.le_add_right _ _) (Nat.zero_le _)
    have hw : (whereOf key k (.inr (.val z))).Only u (Among [] (some z)) :=
      { only_none with lock := fun _ => .pure trivial, coin := fun _ _ => .pure trivial }
    refine Only.few (A := []) (X := some z) ?_ (Nat.zero_le _) le_rfl
    show Only u _ (streamAt ω key k z B) _
    unfold streamAt
    dsimp only
    split
    · exact (only_back ω hw _ _).bind fun _ _ => (Only.use fun _ => rfl).bind fun _ _ => .pure (Nat.le_add_right _ _)
    · refine (Asks.served ω hw (asks_coinAt k z) B).bind fun y s => (Only.use fun _ => rfl).bind fun _ _ => ?_
      split
      exacts [.pure s, .map _ ((Only.use fun _ => rfl).imp fun _ _ => s)]
  cases a with
  | model mv => exact run (A := []) rfl only_none (by
      refine Asks.map _ ((Asks.moves _).imp fun _ _ => ?_); exact Nat.le_add_right _ _) le_rfl
  | enrol i r => exact run (A := []) rfl only_none (by
      refine asks_ite (Nat.le_add_right _ _) (Asks.map _ ((Asks.moves _).imp fun _ _ => ?_)); exact Nat.le_add_right _ _) (Nat.zero_le _)
  | start j r t =>
    show Few u 3 0 (serveT _ (ite _ _ _) B) _
    split_ifs
    · refine Only.few (A := []) (X := none) (.pure ?_) (Nat.zero_le _) le_rfl; exact Nat.le_add_right _ _
    rw [serveT_bind]
    refine (((Asks.served ω (P := Among [] none) only_none (Asks.play _) B).few le_rfl le_rfl).bind (m' := 1) (l' := 0) fun y _ => ?_).mono
      (by simp) le_rfl fun _ h => h
    rcases y with ⟨_ | n, B'⟩
    · refine Only.few (A := []) (X := none) (.pure ?_) (Nat.zero_le _) le_rfl; exact Nat.le_add_right _ _
    · exact (Asks.served ω (P := Among [_] none) (Φ := Long k 1024) only_none
        ((Asks.keep fun _ => List.mem_singleton_self _).bind fun _ _ => Nat.le_add_right _ _) B').few le_rfl le_rfl
  | round n b =>
    rcases he : k.procs n with _ | e
    · exact run (A := []) rfl (by simp only [whereOf, he]; exact only_none) (asks_party k fun y m => by rw [he] at m; cases m) (Nat.zero_le _)
    refine run (A := [.dig (label "common", [e.y.dg, b]), .dig (label "batch", [ofFn (dig e.r), ofFn e.given.2, b])]) rfl ?_
      (asks_party k fun y m => ?_) (by simp [isCode, isTake])
    · simp only [whereOf, he]
      refine { only_none with rid := (Only.digAt fun _ => by simp).any, coin := fun _ _ => ?_ }
      dsimp only
      split <;> first | exact (Only.digAt fun _ => List.mem_cons_self).bind fun _ _ => .pure trivial |
        exact (Only.pure (Φ := Any) trivial).bind fun _ _ => .pure trivial
    · rw [he] at m; cases m
      exact asks_round key n e k b _ List.mem_cons_self (by simp)
  | handOff n b =>
    rcases he : k.procs n with _ | e
    · exact run (A := []) rfl (by simp only [whereOf, he]; exact only_none) (asks_party k fun y m => by rw [he] at m; cases m) (Nat.zero_le _)
    rcases hq : readRequest b with _ | q
    · exact run (A := []) rfl (by simp only [whereOf, he, hq]; exact only_none) (asks_party k fun y m => by
        rw [he] at m; cases m; exact asks_handOff key n e k b fun q m => by rw [hq] at m; cases m) (Nat.zero_le _)
    refine run (A := [.dig (label "label", handInput key e q)]) rfl ?_ (asks_party k fun y m => ?_) (by simp [isCode, isTake])
    · simp only [whereOf, he, hq]
      exact { only_none with label := .map _ (Only.use fun _ => List.mem_singleton_self _).any }
    · rw [he] at m; cases m
      exact asks_handOff key n e k b fun q' m => by rw [hq] at m; cases m; exact List.mem_singleton_self _
  | nonce i r =>
    rcases hz : k.signers i r with _ | z
    · exact run (A := []) rfl only_none (asks_party k fun y m => by rw [hz] at m; cases m) (Nat.zero_le _)
    refine run (A := [.hid r (.dig (label "signer-nonce", [ofFn (key r (.inr i) (.inr i)), le 4 i, ofFn (c.seed (.inr k.nonces)), le 8 z.issued]))])
      rfl only_none (asks_party k fun y m => ?_) (by simp [isCode, isTake])
    rw [hz] at m; cases m
    exact (Asks.play _).bind fun _ _ => (Asks.keep fun _ => List.mem_singleton_self _).bind fun _ _ => Nat.le_add_right _ _
  | take i r b =>
    exact run (A := (read (takeBytes c.k) b).toList.map fun x => .dig (label "label", [ofFn (dig r), x.1.2.1, x.1.1.bytes, x.1.2.2.1])) rfl only_none
      (asks_party k fun z _ => asks_take key k b i r z fun x m => List.mem_map.2 ⟨x, Option.mem_toList.2 m, rfl⟩)
      (by rw [List.length_map]; exact (Option.length_toList_le).trans (show 1 ≤ 2 by decide))
  | round1 i r msg b =>
    rcases hr : read request1 b with _ | ⟨n, nm⟩
    · exact run (A := []) rfl (by simp only [whereOf, hr]; exact only_none) (asks_party k fun z _ => by
        unfold round1; rw [hr]; exact Nat.le_add_right _ _) (Nat.zero_le _)
    refine run (A := linkSpots u n msg []) rfl ?_ (asks_party k fun z _ => ?_) (by simp [isCode, isTake, linkSpots])
    · simp only [whereOf, hr]
      exact { only_none with link := (only_linkAt among_link).any }
    · unfold round1; rw [hr]
      refine asks_ite (Nat.le_add_right _ _) ?_
      split
      exacts [asks_forward key k i r z fun _ m => m, Nat.le_add_right _ _]
  | round2 i r b =>
    rcases hz : k.signers i r with _ | z
    · exact run (A := []) rfl (by simp only [whereOf, hz]; split <;> first | exact only_none | contradiction)
        (asks_party k fun y m => by rw [hz] at m; cases m) (Nat.zero_le _)
    rcases hr : read request2 b with _ | ⟨n, e⟩
    · exact run (A := []) rfl (by simp only [whereOf, hr]; exact only_none) (asks_party k fun z _ => by
        unfold round2; rw [hr]; exact Nat.le_add_right _ _) (Nat.zero_le _)
    by_cases st : ∃ x S msg, z.held[z.place n]? = some (x, S, .first msg)
    · obtain ⟨x, S, msg, st⟩ := st
      refine run (A := linkSpots u n msg [ofFn e]) rfl ?_ (asks_party k fun y m => ?_) (show 2 ≤ 3 by decide)
      · simp only [whereOf, hr, hz, st]
        exact { only_none with link := (only_linkAt among_link).any }
      · rw [hz] at m; cases m
        unfold round2; rw [hr]; dsimp only; rw [st]
        cases k.attempt i r n
        exacts [Nat.le_add_right _ _, asks_forward key k i r z fun _ m => m]
    · refine run (A := []) rfl ?_ (asks_party k fun y m => ?_) (Nat.zero_le _)
      · simp only [whereOf, hr, hz]
        split
        exacts [absurd ⟨_, _, _, ‹_›⟩ st, only_none]
      · rw [hz] at m; cases m
        unfold round2; rw [hr]; dsimp only
        split
        exacts [absurd ⟨_, _, _, ‹_›⟩ st, Nat.le_add_right _ _]
  | round3 i r b =>
    rcases hz : k.signers i r with _ | z
    · exact run (A := []) rfl (by simp only [whereOf, hz]; split <;> first | exact only_none | contradiction)
        (asks_party k fun y m => by rw [hz] at m; cases m) (Nat.zero_le _)
    rcases hr : read request3 b with _ | ⟨n, psi, psi'⟩
    · exact run (A := []) rfl (by simp only [whereOf, hr]; exact only_none) (asks_party k fun z _ => by
        unfold round3; rw [hr]; exact Nat.le_add_right _ _) (Nat.zero_le _)
    by_cases st : ∃ x S msg e, z.held[z.place n]? = some (x, S, .second msg e)
    · obtain ⟨x, S, msg, e, st⟩ := st
      refine run (A := linkSpots u n msg [ofFn psi ++ ofFn psi', ofFn e]) rfl ?_ (asks_party k fun y m => ?_) (show 3 ≤ 3 by decide)
      · simp only [whereOf, hr, hz, st]
        exact { only_none with link := (only_linkAt among_link).any, lock := fun _ => .map _ (only_linkAt among_link).any }
      · rw [hz] at m; cases m
        unfold round3; rw [hr]; dsimp only; rw [st]
        cases k.attempt i r n
        exacts [Nat.le_add_right _ _, asks_forward key k i r z fun _ m => m]
    · refine run (A := []) rfl ?_ (asks_party k fun y m => ?_) (Nat.zero_le _)
      · simp only [whereOf, hr, hz]
        split
        exacts [absurd ⟨_, _, _, _, ‹_›⟩ st, only_none]
      · rw [hz] at m; cases m
        unfold round3; rw [hr]; dsimp only
        split
        exacts [absurd ⟨_, _, _, _, ‹_›⟩ st, Nat.le_add_right _ _]

/-- What one request adds to the counts. -/
theorem step_counts {q st t y t'} (g : Go u false (step ω key q st) t y t') :
    digs t' ≤ digs t + (3 * (isCode q).toNat + q.isRight.toNat) ∧ locks t' ≤ locks t + q.isRight.toNat ∧
      wide t'.named ≤ wide t.named + 2 ^ 11 * (counted q).toNat := by
  obtain ⟨_, t₁, g1, g⟩ := go_bind.1 g
  obtain ⟨z, t₂, g2, g⟩ := go_bind.1 g
  obtain ⟨_, t₃, g3, g⟩ := go_bind.1 g
  obtain ⟨_, t₄, g4, g⟩ := go_bind.1 g
  obtain ⟨-, rfl⟩ := go_pure.1 g
  obtain rfl := go_flag.1 g4
  obtain rfl := go_note.1 g3
  obtain ⟨-, a1, a2, a3⟩ := few_probes key st.1 q _ _ _ g1
  obtain ⟨b0, b1, b2, b3⟩ := few_served ω key st.1 q st.2 _ _ _ g2
  have w : wide (t₂.named ++ z.1.2.strange.drop st.1.strange.length) ≤ wide t₂.named + (z.1.2.strange.drop st.1.strange.length).length := by
    rw [wide, List.toFinset_append, filter_union]
    exact (card_union_le _ _).trans (add_le_add le_rfl ((card_filter_le _ _).trans (List.toFinset_card_le _)))
  rw [List.length_drop] at w
  have e : (isTake q).toNat ≤ (isCode q).toNat ∧ (counted q).toNat = (isCode q).toNat + q.isRight.toNat ∧ (counted q).toNat ≤ 1 := by
    rcases q with ⟨a, _⟩ | _
    · cases a <;> exact ⟨by simp [isTake, isCode], rfl, Bool.toNat_le _⟩
    · exact ⟨le_rfl, rfl, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · show digs t₂ ≤ _; omega
  · show locks t₂ ≤ _; omega
  · show wide (t₂.named ++ _) ≤ _; omega
theorem run_counts (B : Prog (Query c) Query.Reply α) {Q a : ℕ} (hQ : B.Calls Sum.isRight Q) (ha : B.Calls isCode a) {st t y t'}
    (g : Go u false (serveT (step ω key) B st) t y t') :
    digs t' ≤ digs t + (Q + 3 * a) ∧ wide t'.named ≤ wide t.named + 2 ^ 11 * (Q + a) ∧ locks t' ≤ locks t + Q := by
  induction B generalizing Q a st t with
  | ret b => obtain ⟨-, rfl⟩ := go_pure.1 g; omega
  | draw l f ih => obtain ⟨v, _, g1, g2⟩ := go_bind.1 g; obtain rfl := go_draw.1 g1; exact ih v (hQ v) (ha v) g2
  | ask x f ih =>
    obtain ⟨v, _, g1, g2⟩ := go_bind.1 g
    obtain ⟨a1, a2, a3⟩ := step_counts ω key g1
    obtain ⟨b1, b2, b3⟩ := ih v.1 (hQ.2 _) (ha.2 _) g2
    have h1 := hQ.1
    have h2 := ha.1
    have e : (counted x).toNat ≤ (isCode x).toNat + x.isRight.toNat := by unfold counted; cases x.isRight <;> cases isCode x <;> decide
    omega
/-- A result of `lawTwo` is a path under some function. -/
theorem two_runs {p : Reads c α} {T : Sheet c} {r} (h : r ∈ (lawTwo p T).support) :
    (∀ s v, T s = some v → r.2 s = some v) ∧ ∀ u : (s : Spot c) → s.V, (∀ s v, r.2 s = some v → u s = v) → Runs u false p r.1 := by
  induction p generalizing T with
  | ret a => cases (PMF.mem_support_pure_iff _ _).1 h; exact ⟨fun _ _ e => e, fun _ _ => rfl⟩
  | draw l f ih =>
    obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact ⟨(ih v h).1, fun u e => ⟨v, (ih v h).2 u e⟩⟩
  | ask x f ih =>
    obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨s, o⟩ := x
    cases o
    · obtain ⟨e1, e2⟩ := mem_ro Spot.law (z := s) hy
      refine ⟨fun s' v e => (ih _ h).1 s' v ?_, fun u e => ⟨y.1, fun _ => (e s _ ((ih _ h).1 s _ (by rw [e1, update_self]))).symm, (ih _ h).2 u e⟩⟩
      rw [e1]
      by_cases d : s' = s
      · subst d; rw [update_self, e2 v e]
      · rwa [update_of_ne d]
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact ⟨(ih _ h).1, fun u e => ⟨v, nofun, (ih _ h).2 u e⟩⟩
theorem two_go {p : Traced c α} {t T r} (h : r ∈ (lawTwo (p t) T).support) : ∃ u, Go u false p t r.1.1 r.1.2 :=
  ⟨fun s => (r.2 s).getD (s.law.support_nonempty.some), (two_runs h).2 _ fun s v e => by rw [e]; rfl⟩
variable {K : Caps}
theorem Safe.bind_of {β : Type} {p : Traced c α} {f : α → Traced c β} {Φ : α → Prop} {ε ε'} (h : Safe K p ε)
    (e : ∀ u t a t', Go u false p t a t' → Φ a) (hf : ∀ a, Φ a → Safe K (f a) ε') : Safe K (p >>= f) (ε + ε') := fun t T k => by
  have post {y} (hy : y ∈ (lawTwo (p t) T).support) := let ⟨u, g⟩ := two_go hy; hf _ (e u _ _ _ g) _ _ ((h t T k).1 y hy)
  rw [rare_bind, lawTwo, lawWith_seq]
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (post hy).1 r hr
  · rw [mean_bind]
    refine (mean_mono _ fun y hy => (post hy).2).trans ?_
    rw [mean_add_const, ← add_assoc]
    gcongr
    exact (h t T k).2
theorem safe_run (B : Prog (Query c) Query.Reply α) {Q a : ℕ} (hQ : B.Calls Sum.isRight Q) (ha : B.Calls isCode a) (st)
    (room : st.1.strange.length + 1024 * (Q + a) < 2 ^ 511) : Safe K (serveT (step ω key) B st) (a * (2 ^ 256)⁻¹) := by
  induction B generalizing Q a st with
  | ret b => exact (Safe.pure _).mono zero_le
  | draw l f ih => exact (safe_draw l).seq fun v => ih v (hQ v) (ha v) st room
  | ask x f ih =>
    have h1 := hQ.1
    have h2 := ha.1
    have e : (counted x).toNat ≤ (isCode x).toNat + x.isRight.toNat := by unfold counted; cases x.isRight <;> cases isCode x <;> decide
    have one : Safe K (step ω key x st) ((isCode x).toNat * (2 ^ 256)⁻¹) := by
      have := (safe_probes (K := K) key st.1 x).bind fun _ => (safe_served ω key st.1 x st.2).bind_of
        (fun u _ _ _ g => (few_served ω key st.1 x st.2 _ _ _ g).1) fun y hy => (safe_note (y.1.2.strange.drop st.1.strange.length)).seq fun _ =>
          (safe_flag (P := fun _ => 2 ^ 511 ≤ y.1.2.strange.length) fun _ => by omega).seq fun _ => Safe.pure (y.1.1, y.1.2, y.2)
      rw [add_zero, add_zero] at this; exact this
    refine (one.bind_of (Φ := fun y => y.2.1.strange.length ≤ st.1.strange.length + 1024 * (counted x).toNat) (fun u _ _ _ g => ?_)
      fun y hy => ih y.1 (hQ.2 _) (ha.2 _) y.2 (by omega)).mono ?_
    · obtain ⟨_, t₁, g1, g⟩ := go_bind.1 g
      obtain ⟨z, t₂, g2, g⟩ := go_bind.1 g
      obtain ⟨_, t₃, g3, g⟩ := go_bind.1 g
      obtain ⟨_, t₄, g4, g⟩ := go_bind.1 g
      obtain ⟨rfl, -⟩ := go_pure.1 g
      exact (few_served ω key st.1 x st.2 _ _ _ g2).1
    · rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' h2]

theorem rare : Rare := by
  intro c named count n B Q Qc Qb Rk E a hB
  have ha : B.Calls isCode a := hB.code.of_le fun x h => by rcases x with ⟨x, _⟩ | _ <;> first | (cases x <;> first | exact h | rfl) | exact h
  by_cases big : 1024 * (Q + a) < 2 ^ 511
  swap
  · refine (mean_ind_le_one _ _).trans (le_add_right (le_add_left ?_))
    have h1 : (1 : ℝ≥0∞) ≤ (Q + 3 * a : ℕ) := by exact_mod_cast (by omega)
    have h2 : (2 : ℝ≥0∞) ^ 512 ≤ (2 ^ 11 * (Q + a) : ℕ) := by exact_mod_cast (by omega)
    calc (1 : ℝ≥0∞) = 1 * 2 ^ 512 * (2 ^ 512)⁻¹ := by rw [one_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
      _ ≤ _ := by gcongr
  let K : Caps := ⟨Q + 3 * a, 2 ^ 11 * (Q + a), Q⟩
  have law : lawOf (lazyTwo (mid named count n B)) = (lawTwo (mid named count n B) fun _ => none).map Prod.fst := by
    rw [lazyTwo, lawOf, Env.law_map, show Env.closed.law _ = _ from lawOf_serve _ _ _]
    congr 2
    funext x T
    unfold twoHost
    split_ifs
    · rw [lawOf, Env.law_map, Env.law_sample]
    · exact lawOf_peek _ _ _
  rw [odds, law, mean_map, mid, lawTwo, mean_lawWith_sample_seq]
  refine mean_le _ fun ω _ => ?_
  rw [mean_lawWith_seq]
  have s := (safe_run (K := K) ω (keysOf named 0) B hB.hash ha (.empty, .empty) (by simpa [Notes.empty] using big) .empty (fun _ => none)
    fun _ h => absurd rfl h).2
  refine (mean_mono (g' := fun r => K.pot r.1.2) _ fun r hr => ?_).trans (s.trans ?_)
  · obtain ⟨u, g⟩ := two_go (p := serveT (step ω (keysOf named 0)) B (.empty, .empty)) hr
    obtain ⟨c1, c2, c3⟩ := run_counts ω _ B hB.hash ha g
    have h : K.Hold r.1.2 := ⟨by simpa [digs, Trace.empty] using c1, c2.trans_eq (Nat.zero_add _), by simpa [locks, Trace.empty] using c3⟩
    rw [Caps.pot, if_pos h]
    exact (mean_pure _ _).le.trans le_self_add
  · rw [Caps.pot]
    split_ifs
    · have e : pend (c := c) .empty = 0 := card_eq_zero.2 (filter_empty _)
      have e1 : digs (c := c) .empty = 0 := card_eq_zero.2 (filter_empty _)
      have e2 : locks (c := c) .empty = 0 := card_eq_zero.2 (filter_empty _)
      rw [Caps.rest, e, e1, e2, ind_neg (p := (Trace.empty (c := c)).bad) id, zero_add, Nat.sub_zero, Nat.sub_zero, Nat.add_zero, add_comm,
        ← add_assoc, mul_assoc]
      exact le_rfl
    · rw [zero_add]; exact le_add_right le_self_add
end Refine.GyreHelpedBatch.Play.Hashed
