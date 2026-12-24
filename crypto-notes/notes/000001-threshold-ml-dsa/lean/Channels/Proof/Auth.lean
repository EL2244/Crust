import Channels.Proof.Invariant
/-! Authentication: the invariant fails only when a fresh value repeats. -/
noncomputable section
namespace Channels
open Common Consensus Classical
open scoped ENNReal

variable {G : Setting} {n m N : ℕ} {st : State} {K : Store}

/-- A potential that no answer raises bounds its mean at the end of a run under two hosts. -/
theorem ex_serve₂_le {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} {Ψ : σ → τ → ℝ≥0∞}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {g : (x : Q') → τ → Closed (R' x × τ)}
    (step : ∀ x s t, ex ((h x s).serve g t) (fun r => Ψ r.1.2 r.2) ≤ Ψ s t) (p : Prog Q R α) (s : σ) (t : τ) :
    ex ((p.serve h s).serve g t) (fun r => Ψ r.1.2 r.2) ≤ Ψ s t := by
  induction p generalizing s t with
  | ret a => exact le_rfl
  | draw p k ih =>
    simp only [serve_draw, ex_draw]
    calc _ ≤ ∑' b, p b * Ψ s t := ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b s t
      _ = _ := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  | ask x k ih =>
    rw [serve_ask, serve_bind, ex_bind]
    exact le_trans (ex_mono _ fun r => ih r.1.1 r.1.2 r.2) (step x s t)

/-- A draw meets one of the listed values with probability at most γ each. -/
theorem hit_le {β : Type} (p : PMF β) (f : β → Option Bytes) {γ : ℝ≥0∞}
    (h : ∀ x, ∑' b, p b * Consensus.ind (f b = some x) ≤ γ) (xs : List Bytes) :
    ∑' b, p b * Consensus.ind (∃ x ∈ xs, f b = some x) ≤ xs.length * γ := by
  induction xs with
  | nil => simp [Consensus.ind]
  | cons y ys ih =>
    calc _ ≤ ∑' b, (p b * Consensus.ind (f b = some y) + p b * Consensus.ind (∃ x ∈ ys, f b = some x)) := by
          refine ENNReal.tsum_le_tsum fun b => ?_
          rw [← mul_add]; gcongr
          by_cases e : ∃ x ∈ y :: ys, f b = some x
          · obtain ⟨x, hx, e⟩ := e
            refine (Consensus.ind_le_one _).trans ?_
            rcases List.mem_cons.1 hx with rfl | hx
            · exact le_add_right (ind_true e).ge
            · exact le_add_left (ind_true ⟨x, hx, e⟩).ge
          · exact (ind_false e).le.trans zero_le
      _ ≤ γ + ys.length * γ := by rw [ENNReal.tsum_add]; exact add_le_add (h y) ih
      _ = _ := by simp [add_mul, add_comm]

theorem of_chance {β : Type} {p : PMF β} {P : β → Prop} {γ : ℝ} (h : chance (P <$> sample p) ≤ γ) :
    ∑' b, p b * Consensus.ind (P b) ≤ .ofReal γ := by
  rw [chance_map] at h
  exact (ENNReal.le_ofReal_iff_toReal_le (ex_ind_ne_top _ _) (ENNReal.toReal_nonneg.trans h)).2 h

/-- A request to sign or to show changes the log of the store alone. -/
theorem store_sign (i : ℕ) (msg : Bytes) (K : Store) :
    Leaves (fun r => r.2 = K ∨ r.2 = (K.1, .sign i msg :: K.2)) (store G.toSuite N (.sign i msg) K) := by
  obtain ⟨ks, log⟩ := K
  simp only [store]; split
  · exact fun _ => .inr rfl
  · exact .inl rfl
theorem Inv.signed {i : ℕ} {msg : Bytes} {K' : Store} (h : Inv G n m N st K) (w : Why st i msg)
    (e : K' = K ∨ K' = (K.1, .sign i msg :: K.2)) : Inv G n m N st K' := by
  rcases e with rfl | rfl
  · exact h
  · exact h.log _ (fun _ e => by cases e) fun _ _ e => by cases e; exact w

abbrev host (G : Setting) (n m : ℕ) (fake : Option Key) := answer G n m (Q := KeyCall) call (real G) fake
def Call.starts : Call → Prop
  | .dial .. | .listen .. => True
  | _ => False

/-- A call that starts no session keeps the invariant and the number of sessions. -/
theorem keeps (fake : Option Key) (c : Call) (hc : ¬ c.starts) (h : Inv G n m N st K) :
    Leaves (fun r => Inv G n m N r.1.2 r.2 ∧ r.1.2.sessions.length = st.sessions.length)
      ((host G n m fake c st).serve (store G.toSuite N) K) := by
  have stay : Leaves (fun r : (Option Bytes × State) × Store => Inv G n m N r.1.2 r.2 ∧
      r.1.2.sessions.length = st.sessions.length) ((pure (none, st) : Keyed _).serve (store G.toSuite N) K) := ⟨h, rfl⟩
  have show' : ∀ {a s}, st.sessions[a]? = some s → Inv G n m N (st.put a { s with shown := True }) K := fun {a s} hs =>
    have f := h.1.formed a s hs
    h.put hs ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => ⟨h, rfl, .rfl, .rfl⟩, fun _ => trivial⟩
      ⟨f.ek, f.ct, f.listener, f.accepted, f.ended⟩ (.inl ⟨rfl, rfl, rfl, rfl⟩)
  cases c with
  | dial | listen => exact absurd trivial hc
  | draw =>
    obtain ⟨ks, log⟩ := K
    simp only [host, answer, map_eq, call_eq, ask_bind, ret_bind, serve_ask, serve_ret, store]
    split
    · rename_i hk
      exact fun k => ⟨h.draw k hk, rfl⟩
    · exact ⟨by simpa using h, rfl⟩
  | synAck a ct sig confirm =>
    simp only [host, answer]; split
    · rename_i s hs
      split
      · rename_i ho
        have f := h.1.formed a s hs
        have later : ∀ ct k e acc, Later s { s with ct := ct, keys := k, ended := e, accepted := acc } := fun _ _ _ _ =>
          ⟨rfl, rfl, rfl, rfl, rfl, fun h => by simp [ho.1] at h, fun _ h => by simp [ho.2] at h, id⟩
        have na : ¬ s.accepted := fun x => f.accepted x ho.2
        have h1 := h.log (.shown (keyOf G s.peer sig) (s.signed listenerLabel ct) (bare G sig))
          (fun _ e => by cases e) fun _ _ e => by cases e
        simp only [bind_eq, call_eq, ask_bind, ret_bind, serve_ask, store, pure_eq]
        split
        · rename_i hv
          have formed : ∀ k acc, Formed G st.sessions.length a
              { s with ct := some ct, keys := k, ended := some st.sessions.length, accepted := acc } := fun _ _ =>
            ⟨f.ek, fun c e => by cases e; exact ⟨hv.1, hv.2.1, fun _ => by simp⟩, fun _ => by simp, fun _ => by simp,
              fun e x => by cases x; exact le_rfl⟩
          split
          · simp only [serve_ask, serve_ret]
            refine leaves_bind (store_sign _ _ _) fun r hr => ⟨Inv.signed (h1.put hs (later _ _ _ _) (formed _ _)
              (.inr ⟨rfl, fun sf _ ns => ?_⟩)) ?_ hr, put_length _⟩
            · have g := h1.2 sf
              obtain ⟨j, hj, c, u⟩ := g.safe a s hs ho.2 ns
              exact (link_dialer h1.1 g hs ho.1 hv.1 hv.2.1 (asked h.1 sf hv.2.2 hj c) u (later _ _ _ _) rfl rfl
                trivial).imp fun _ => .inl
            · exact .inr (.inl ⟨a, _, ct, _, put_self _ hs, ho.1, rfl, rfl, trivial, rfl⟩)
          · exact ⟨h1.put hs (later _ _ _ _) (formed _ _) (.inr ⟨rfl, fun _ x => absurd x na⟩), put_length _⟩
        · refine ⟨h1.put hs (later _ _ _ _) ⟨f.ek, fun c e => ?_, f.listener, fun _ => by simp,
            fun e x => by cases x; exact le_rfl⟩ (.inr ⟨rfl, fun _ x => absurd x na⟩), put_length _⟩
          exact ⟨(f.ct c e).1, (f.ct c e).2.1, fun _ => by simp⟩
      · exact stay
    · exact stay
  | ack a sig confirm =>
    simp only [host, answer]; split
    · rename_i s hs
      split
      · rename_i ct k hct hk
        split
        · rename_i ho
          have f := h.1.formed a s hs
          have d : s.dialer = false := by simpa using ho.1
          have later : ∀ e acc, Later s { s with ended := e, accepted := acc } := fun _ _ =>
            ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => by simp [ho.2] at h, id⟩
          have formed : ∀ acc, Formed G st.sessions.length a
              { s with ended := some st.sessions.length, accepted := acc } := fun _ =>
            ⟨f.ek, fun c e => ⟨(f.ct c e).1, (f.ct c e).2.1, fun _ => by simp⟩, f.listener, fun _ => by simp,
              fun e x => by cases x; exact le_rfl⟩
          have h1 := h.log (.shown (keyOf G s.peer sig) (s.signed dialerLabel ct) (bare G sig))
            (fun _ e => by cases e) fun _ _ e => by cases e
          simp only [bind_eq, call_eq, ask_bind, ret_bind, serve_ask, store, pure_eq]
          split
          · rename_i hv
            have lk := fun sf ns => (h1.2 sf).safe a s hs ho.2 ns |>.elim fun j x => link_listener h1.1 (h1.2 sf) hs d hct
              (asked h.1 sf hv.1 x.1 x.2.1) x.2.2 (later (some st.sessions.length) True)
            refine ⟨(h1.put hs (later _ _) (formed _) (.inr ⟨rfl, fun sf _ ns => (lk sf ns).imp fun _ => .inr⟩)).rush _
              fun sf x => x.elim (h1.2 sf).calm fun y => y.2 ?_, put_length _⟩
            obtain ⟨b, t, u, _, ht, hu, dt, p, acc, lt, -⟩ := lk sf y.1
            rw [put_ne _ lt.ne] at ht
            cases (put_self _ hs).symm.trans hu
            exact ⟨t, List.mem_of_getElem? ht, p, acc⟩
          · exact ⟨h1.put hs (later _ _) (formed _) (.inr ⟨rfl, fun _ x => absurd ho.2 (f.accepted x)⟩), put_length _⟩
        · exact stay
      · exact stay
    · exact stay
  | other i ns msg =>
    simp only [host, answer]; split
    · exact stay
    · rename_i hn
      simp only [map_eq, call_eq, ask_bind, ret_bind, serve_ask, serve_ret]
      exact leaves_bind (store_sign _ _ _) fun r hr => ⟨h.signed (.inr (.inr (.inl ⟨ns, msg, hn, rfl⟩))) hr, rfl⟩
  | use i msg =>
    simp only [host, answer]; split
    · rename_i hm
      simp only [map_eq, call_eq, ask_bind, ret_bind, serve_ask, serve_ret]
      refine leaves_bind (store_sign _ _ _) fun r hr => ⟨Inv.signed (h.spoil i st.corrupt ((i, msg) :: st.used)
        (fun _ x => x) (fun _ x => .inr x) (fun _ x => List.mem_cons_of_mem _ x)
        (fun _ x => (List.mem_cons.1 x).imp (fun e => by rw [e]) id) hm) (.inr (.inr (.inr List.mem_cons_self))) hr,
        spoil_length i⟩
    · exact stay
  | corrupt i =>
    have h1 := h.spoil i (i :: st.corrupt) st.used (fun _ x => List.mem_cons_of_mem _ x) (fun _ x => List.mem_cons.1 x)
      (fun _ x => x) (fun _ x => .inr x) h.1.uses
    obtain ⟨ks, log⟩ := K
    simp only [host, answer, map_eq, call_eq, ask_bind, ret_bind, serve_ask, serve_ret, store]
    split
    · exact ⟨h1.log (.leak i) (fun _ e => by cases e; exact List.mem_cons_self) (fun _ _ e => by cases e), spoil_length i⟩
    · exact ⟨h1, spoil_length i⟩
  | revealKey a =>
    simp only [host, answer]; split
    · rename_i s hs
      split
      · exact ⟨show' hs, put_length _⟩
      · exact stay
    · exact stay
  | revealState a =>
    simp only [host, answer]; split
    · rename_i s hs
      exact ⟨show' hs, put_length _⟩
    · exact stay
  | test a =>
    simp only [host, answer]; split
    · split
      · exact ⟨h.tested _, rfl⟩
      · exact stay
    · exact stay

theorem leaves_serve_fst {Q Q' α τ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α}
    (hp : Leaves P p) (g : (x : Q) → τ → Prog Q' R' (R x × τ)) (t : τ) : Leaves (fun r => P r.1) (p.serve g t) := by
  induction p generalizing t with
  | ret a => exact hp
  | draw p k ih => exact fun b => ih b (hp b) t
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (hp r.1) r.2

/-- The potential: failure so far, and the price of the sessions that may still start. -/
def potential (G : Setting) (n m N : ℕ) (γ : ℝ≥0∞) (st : State) (K : Store) : ℝ≥0∞ :=
  Consensus.ind (¬ Inv G n m N st K) + (n - st.sessions.length : ℕ) * ((n + m : ℕ) * γ)

theorem start_le {β : Type} {γ : ℝ≥0∞} (hn : st.sessions.length < n) (p : PMF β) (f : β → Bytes)
    (hf : ∀ x, ∑' b, p b * Consensus.ind (f b = x) ≤ γ) (xs : List Bytes) (hx : xs.length ≤ n + m)
    (k : β → Closed ((Option Bytes × State) × Store))
    (hk : ∀ b, Leaves (fun r => (f b ∉ xs → Inv G n m N r.1.2 r.2) ∧ r.1.2.sessions.length = st.sessions.length + 1) (k b)) :
    ex (.draw p k) (fun r => potential G n m N γ r.1.2 r.2) ≤ potential G n m N γ st K := by
  have hit := hit_le p (fun b => some (f b)) (γ := γ) (by simpa using hf) xs
  calc _ ≤ ∑' b, (p b * Consensus.ind (∃ x ∈ xs, some (f b) = some x) +
        p b * ((n - (st.sessions.length + 1) : ℕ) * ((n + m : ℕ) * γ))) := by
        refine ENNReal.tsum_le_tsum fun b => ?_
        rw [← mul_add]; gcongr
        refine (ex_le_of_leaves (hk b) fun r hr => ?_).trans (ex_const _ _).le
        unfold potential; rw [hr.2]; gcongr
        exact Consensus.ind_mono fun x => by_contra fun y => x (hr.1 fun z => y ⟨_, z, rfl⟩)
    _ ≤ (n + m : ℕ) * γ + (n - (st.sessions.length + 1) : ℕ) * ((n + m : ℕ) * γ) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
        gcongr
        exact hit.trans (by gcongr)
    _ = (n - st.sessions.length : ℕ) * ((n + m : ℕ) * γ) := by
        have : n - st.sessions.length = n - (st.sessions.length + 1) + 1 := by omega
        rw [this]; push_cast; ring
    _ ≤ _ := le_add_self

theorem step_le {γ : ℝ} (sp : G.Spread γ) (fake : Option Key) (c : Call) (st : State) (K : Store) :
    ex ((host G n m fake c st).serve (store G.toSuite N) K) (fun r => potential G n m N (.ofReal γ) r.1.2 r.2) ≤
      potential G n m N (.ofReal γ) st K := by
  by_cases h : Inv G n m N st K
  swap
  · refine (ex_le_of_leaves (leaves_serve_fst (answer_moves G n m _ _ fake c st) _ K) fun r hr => ?_).trans
      (ex_const _ _).le
    unfold potential
    rw [ind_true h]
    have := hr.length
    gcongr
    · exact Consensus.ind_le_one _
  by_cases hc : c.starts
  swap
  · refine (ex_le_of_leaves (keeps fake c hc h) fun r hr => ?_).trans (ex_const _ _).le
    unfold potential
    rw [hr.2, ind_false (not_not.2 hr.1), ind_false (not_not.2 h)]
  have few : ∀ {f : Session → Option Bytes} {g : ℕ × Bytes → Bytes},
      (st.sessions.filterMap f ++ st.used.map g).length ≤ n + m := by
    intro f g
    have := List.length_filterMap_le f st.sessions
    have := h.1.few
    have := h.1.uses
    simp only [List.length_append, List.length_map]; omega
  cases c with
  | dial i ns peer =>
    simp only [host, answer]; split
    · rename_i pk hp
      split
      · rename_i hn
        let pre := 0 :: 0 :: (varint (ns ++ listenerLabel).length ++ (ns ++ listenerLabel) ++ (peer ++ name G pk))
        refine start_le hn G.seeds G.pub (fun x => of_chance (sp.1 x))
          (st.sessions.filterMap (fun s => some s.ek) ++ st.used.map fun x => (x.2.drop pre.length).take G.ekLen) few _
          fun seed => ⟨fun fresh => ?_, add_length _⟩
        simp only [List.mem_append, List.mem_filterMap, List.mem_map, not_or, not_exists, not_and] at fresh
        refine h.add _ hn ⟨G.pub_len seed, by simp, by simp, by simp, by simp⟩ id id (fun x hx hh => ?_)
          (fun _ t ht e => fresh.1 t ht (congrArg some e)) (by simp)
        simp only [Holds, if_true, Session.signed, Session.body, frame] at hh
        obtain ⟨ct, e⟩ := hh
        refine fresh.2 x hx ?_
        have : x.2 = pre ++ (G.pub seed ++ ct) := by rw [e]; simp [pre]
        rw [this, List.drop_left, List.take_left' (G.pub_len seed)]
      · exact le_rfl
    · exact le_rfl
  | listen i ns peer ek =>
    simp only [host, answer]; split
    · rename_i pk hp
      split
      · rename_i hn
        let pre := 0 :: 0 :: (varint (ns ++ dialerLabel).length ++ (ns ++ dialerLabel) ++ (name G pk ++ peer ++ ek))
        refine start_le hn.1 G.coins (fun c => (G.enc ek c).1) (fun x => of_chance (sp.2 ek x))
          (st.sessions.filterMap (·.ct) ++ st.used.map fun x => x.2.drop pre.length) few _ fun c => ?_
        simp only [bind_eq, call_eq, ask_bind, ret_bind, pure_eq]
        refine leaves_bind (store_sign _ _ _) fun r hr => ⟨fun fresh => ?_, add_length _⟩
        simp only [List.mem_append, List.mem_filterMap, List.mem_map, not_or, not_exists, not_and] at fresh
        refine Inv.signed (h.add _ hn.1 ⟨hn.2.1, fun c' e => ?_, by simp, by simp, by simp⟩ id id (fun x hx hh => ?_)
          (by simp) fun _ t ht e => fresh.1 t ht e) (.inl ⟨_, _, _, add_new _, rfl, rfl, rfl⟩) hr
        · cases e; exact ⟨G.enc_len _ _, hn.2.2.1, by simp⟩
        · simp only [Holds, Bool.false_eq_true, if_false, Session.signed, Session.body, frame] at hh
          obtain ⟨ct, e', e⟩ := hh
          cases e'
          refine fresh.2 x hx ?_
          have : x.2 = pre ++ (G.enc ek c).1 := by rw [e]; simp [pre]
          rw [this, List.drop_left]
      · exact le_rfl
    · exact le_rfl
  | _ => exact hc.elim

theorem inv_start : Inv G n m N start ([], []) :=
  ⟨⟨rfl, Nat.zero_le _, by simp, by simp, by simp [start], Nat.zero_le _, Nat.zero_le _⟩,
    fun _ => ⟨by simp [start], by simp [start], by simp [start], by simp [start, Clean], id⟩⟩

theorem apart_le (p : Keyed (Prop × State)) :
    (ex (p.serve (store G.toSuite N) ([], [])) fun r => Consensus.ind (¬ Apart G r.2)).toReal ≤
      if G.digests then G.coll (finder G N p) else 0 := by
  split
  · have e : G.coll (finder G N p) = chance ((finder G N p).bind fun x =>
        .ret (x.1 ≠ x.2 ∧ G.hash x.1.1 x.1.2 = G.hash x.2.1 x.2.2)) := rfl
    rw [e, chance_eq, ex_bind, finder, bind_eq, ex_bind]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (ex_le_const fun _ => Consensus.ind_le_one _))
      (ex_mono _ fun r => Consensus.ind_mono fun h => ?_)
    simp only [Apart, not_forall] at h
    obtain ⟨-, x, hx, y, hy, e, ne⟩ := h
    show (fun z : (Bytes × Bytes) × Bytes × Bytes => z.1 ≠ z.2 ∧ G.hash z.1.1 z.1.2 = G.hash z.2.1 z.2.2)
      (((drawn r.2 ×ˢ seen r.2).find? fun x => x.1 ≠ x.2 ∧ G.hash x.1.1 x.1.2 = G.hash x.2.1 x.2.2).getD _)
    cases hz : (drawn r.2 ×ˢ seen r.2).find? fun x => x.1 ≠ x.2 ∧ G.hash x.1.1 x.1.2 = G.hash x.2.1 x.2.2 with
    | none =>
      have := List.find?_eq_none.1 hz (x, y) (List.pair_mem_product.2 ⟨hx, hy⟩)
      simp [ne, e] at this
    | some z => simpa using List.find?_some hz
  · rename_i d
    simp [Apart, d, Consensus.ind]

theorem authentication : Authentication := fun G N n m γ fake A sp => by
  have γ0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans (sp.1 [])
  let p := (run G n m fake A).serve (store G.toSuite N) ([], [])
  have h1 : ex p (fun r => Consensus.ind (¬ Inv G n m N r.1.2 r.2)) ≤ n * ((n + m : ℕ) * .ofReal γ) := by
    refine le_trans (ex_mono _ fun r => le_self_add) ((ex_serve₂_le (step_le sp fake) A start ([], [])).trans ?_)
    rw [potential, ind_false (not_not.2 inv_start), zero_add]; rfl
  have h2 : ex p (fun r => Consensus.ind (Broken r.1.2)) ≤ ∑ i ∈ Finset.range N, Consensus.wins G.toSuite
      (forger G.toSuite N i (run G n m fake A)) + (ex p (fun r => Consensus.ind (¬ Apart G r.2)) +
        n * ((n + m : ℕ) * .ofReal γ)) := by
    calc _ ≤ ex p fun r => ∑ i ∈ Finset.range N, Consensus.ind (Forged G.toSuite i r.2) +
          (Consensus.ind (¬ Apart G r.2) + Consensus.ind (¬ Inv G n m N r.1.2 r.2)) := by
          refine ex_mono _ fun r => ?_
          by_cases e : Broken r.1.2
          swap
          · exact (ind_false e).le.trans zero_le
          refine (Consensus.ind_le_one _).trans ?_
          by_cases a : Apart G r.2
          swap
          · exact le_add_left (le_add_right (ind_true a).ge)
          by_cases b : Inv G n m N r.1.2 r.2
          swap
          · exact le_add_left (le_add_left (ind_true b).ge)
          have : ∃ i < N, Forged G.toSuite i r.2 := by
            by_contra x
            exact (b.2 ⟨fun i hi f => x ⟨i, hi, f⟩, a⟩).whole e
          obtain ⟨i, hi, f⟩ := this
          refine le_add_right ?_
          rw [← ind_true f]
          exact Finset.single_le_sum (f := fun i => Consensus.ind (Forged G.toSuite i r.2)) (fun _ _ => zero_le)
            (Finset.mem_range.2 hi)
      _ ≤ _ := by
          rw [ex_add, ex_add, ex_sum]
          gcongr with i
          exact forged_le _ _ _ _
  have e : chance ((fun r => Broken r.2) <$> close G N (run G n m fake A)) =
      (ex p fun r => Consensus.ind (Broken r.1.2)).toReal := by
    rw [chance_map]; exact congrArg _ (ex_bind _ _ _)
  have fin : (n : ℝ≥0∞) * ((n + m : ℕ) * .ofReal γ) ≠ ⊤ := by finiteness
  rw [e]
  refine (real_of_le h2 (fun _ => wins_ne_top _ _) (ENNReal.add_ne_top.2 ⟨ex_ind_ne_top _ _, fin⟩)).trans ?_
  rw [ENNReal.toReal_add (ex_ind_ne_top _ _) fin, authBound, add_assoc]
  refine add_le_add (Finset.sum_le_sum fun i _ => (euf_eq _ _).ge) (add_le_add (apart_le _) (le_of_eq ?_))
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal γ0, mul_assoc]; push_cast; rfl

end Channels
