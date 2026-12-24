import Refine.Stateless.Proof.StartAdder
/-! # The adder of a session, made from the pieces of its items -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open _root_.Nunatak (NoncePiece)
open Refine.Nunatak (H IsMat IsNonce IsTag RustTag IsKey IsChallenge Clears vec_read slice_read vec_write set_at zeros vec_fill
  nats_iff ints_iff below_iff val_of_cast clone32 clone64 Q_val q_val)

variable [nunatak_stateless.Ext] {O : Oracles} {K : Keys} {e : Party} {k : keys.Keys}

/-- The values ξ' of the held pieces of an attempt. -/
def IsXi (L : Setting) (v : Std.Array (alloc.vec.Vec U32) 4#usize) (i : Item) : Prop :=
  ∀ j : Party, j ≠ L.me → Below q (v.val[j.val]!).val (itemPart L.a.2 (L.X i.1 j) (L.P i j)).low
/-- n shifts below 16 q, at an evaluator. -/
def Shifts (r : party.Run) (sh : alloc.vec.Vec U64) (n : ℕ) : Prop :=
  r.role ≠ .Dealer → sh.val.length = n ∧ ∀ y ∈ sh.val, y.val < 16 * q

theorem commit_summands_spec (R : Runs O) (hk : HoldsKeys K e k) {s : Listing} {g w1 dealt} {r : party.Run}
    (h : Holding s (setting O K s e g w1 dealt) r) (ha : s.attempts = true) (i : Usize) (hi : i.val < s.listed.length)
    (xs : Std.Array (alloc.vec.Vec U64) 4#usize) (sh : alloc.vec.Vec U64) (hx : Summed xs e (1536 * i.val) (16 * q))
    (hsh : Shifts r sh (1536 * i.val)) (hl : r.xi2.val.length = i.val) :
    party.Run.commit_summands r k i xs sh ⦃ r' xs' sh' => r' = { r with xi2 := r'.xi2 } ∧
      (∃ v, r'.xi2.val = r.xi2.val ++ [v] ∧ IsXi (setting O K s e g w1 dealt) v s.listed[i.val]) ∧
      Summed xs' e (1536 * (i.val + 1)) (16 * q) ∧ Shifts r sh' (1536 * (i.val + 1)) ⦄ := by
  obtain ⟨hs, hv, -, me, mu⟩ := h.session
  subst hs
  obtain ⟨li, l64, hat⟩ := items_at hv
  obtain ⟨e1, e2⟩ := hat i.val (by omega) hi
  have := usize_big
  unfold party.Run.commit_summands
  step as ⟨ν, a, ea⟩
  rw [← ea] at e1 e2
  step with h.place rfl i hi ν e1 as ⟨n, hn, hg, _⟩
  step with commit_loop R hk r.me me r.mu ν a xs _ (by omega) hx as ⟨k2, xs', v, ek, hx', hv'⟩
  subst ek
  rw [mu, e1, e2] at hv'
  step as ⟨x, ex⟩
  rw [role_ne, bind_tc_ok]
  split
  · rename_i c
    have c : r.role ≠ .Dealer := by simpa using c
    obtain ⟨ls, bs⟩ := hsh c
    step as ⟨y, ey⟩
    step with shift_spec k2.public.a y.g.deref hk.key.1.2.2 (by rw [deref_val, ey]; exact hg ha c) as ⟨u, hu⟩
    obtain ⟨lu, bu⟩ := below_lt hu
    step with extend_spec' _ clone64 sh u.deref (by rw [deref_val]; omega) as ⟨sh', es⟩
    refine ⟨⟨v, ex, hv'⟩, hx', fun _ => ⟨by simp only [es, deref_val, List.length_append]; omega, fun y hy => ?_⟩⟩
    rw [es, deref_val, List.mem_append] at hy
    exact hy.elim (bs y) (bu y)
  · rename_i c
    exact (spec_ok _).2 ⟨rfl, ⟨v, ex, hv'⟩, hx', fun d => absurd (by simpa using d) c⟩

/-- A fresh adder on the plan w, with the planes that the role holds. -/
def Fresh (a : adder.Adder) (w : ℕ) (r : party.Run) : Prop := IsPlan a.plan w ∧ a.role = r.role ∧ a.words = r.words ∧
  a.malformed = false ∧
  (∃ which sa sb, which.val = w ∧ adder.Adder.new which r.role r.words sa sb a.index_a a.index_b a.r = ok a) ∧
  (r.role ≠ .Second → Planes a.index_a.val ((planData w).1 + (planData w).2.1) r.words.val) ∧
  (r.role ≠ .First → Planes a.index_b.val ((planData w).1 + (planData w).2.1) r.words.val) ∧
  (r.role ≠ .Dealer → Planes a.r.val ((planData w).1 + (planData w).2.1) r.words.val)

theorem adder_tail (R : Runs O) {s : Listing} {L : Setting} {r : party.Run} (h : Holding s L r) (which e1 e2 n low width : Usize)
    (xs : Std.Array (alloc.vec.Vec U64) 4#usize) (sh : alloc.vec.Vec U64) (κ : ℕ) (wipe : Result Unit) (hw : wipe ⦃ _ => True ⦄)
    (hκ : κ = 8 ∧ low.val = 17 ∨ κ = 16 ∧ low.val = 15) (h1 : e1.val = s.E₁) (h2 : e2.val = s.E₂) (hn : n.val = 64 * r.words.val)
    (hb : r.words.val ≤ 2 ^ 20) (hd : width.val = (planData which.val).1 + (planData which.val).2.1) (h32 : width.val ≤ 32)
    (hx : Summed xs L.me n.val (κ * q))
    (hs : r.role ≠ .Dealer → r.session.kind = .Attempts → sh.val.length = n.val ∧ ∀ y ∈ sh.val, y.val < κ * q) : (do
      let b1 ← core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole r.role adder.Role.Second
      let ia ← if b1 then do
          let v1 ← Array.index_usize xs e2
          party.index_planes v1.deref n low width
        else ok (alloc.vec.Vec.new (alloc.vec.Vec U64))
      let b2 ← core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole r.role adder.Role.First
      let ib ← if b2 then do
          let v1 ← Array.index_usize xs e1
          party.index_planes v1.deref n low width
        else ok (alloc.vec.Vec.new (alloc.vec.Vec U64))
      let b3 ← core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole r.role adder.Role.Dealer
      let p ← if b3 then party.Run.shared_planes r xs sh.deref low width else ok (alloc.vec.Vec.new (alloc.vec.Vec U64))
      wipe
      let b4 ← core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole r.role adder.Role.Second
      let (keys2, seed_a) ← if b4 then do
          let seed_a1 ← Array.index_usize k.seeds e2
          ok (k, seed_a1)
        else ok (k, Array.repeat 32#usize 0#u8)
      let b5 ← core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole r.role adder.Role.First
      let seed_b ← if b5 then Array.index_usize keys2.seeds e1 else ok (Array.repeat 32#usize 0#u8)
      let a ← adder.Adder.new which r.role r.words seed_a seed_b ia ib p
      ok (a, r)) ⦃ a r' => r' = r ∧ Fresh a which.val r ⦄ := by
  obtain ⟨hs', hv, hp, me, -⟩ := h.session
  obtain ⟨v0, v1, v2, v3, v4, v5, -⟩ := id hv
  have role := h.role
  have plane (j : Usize) (hj : j.val < 4) (P : Prop) [Decidable P] (hP : ¬ P → j.val ≠ L.me.val) :
      (if (!decide P) = true then do
          let v1 ← Array.index_usize xs j
          party.index_planes v1.deref n low width
        else ok (alloc.vec.Vec.new (alloc.vec.Vec U64))) ⦃ v => ¬ P → Planes v.val width.val r.words.val ⦄ := by
    split
    · rename_i c
      obtain ⟨l, b⟩ := hx j.val hj (hP (by simpa using c))
      step as ⟨v, ev⟩
      rw [bang] at ev
      exact spec_mono (index_planes_spec _ n low width κ _ hκ hn (by rw [deref_val, ev, l]) (by rw [deref_val, ev]; exact b) h32)
        fun _ h _ => h
    · rename_i c
      exact (spec_ok _).2 fun h => absurd (by simpa using h) c
  simp only [role_ne, bind_tc_ok]
  refine spec_bind (plane e2 (by omega) _ fun c => ?_) fun ia ha => ?_
  · rcases role with ⟨_, e⟩ | ⟨_, e⟩ | ⟨e, _⟩
    exacts [by omega, by omega, absurd e c]
  refine spec_bind (plane e1 (by omega) _ fun c => ?_) fun ib hb' => ?_
  · rcases role with ⟨_, e⟩ | ⟨e, _⟩ | ⟨_, e⟩
    exacts [by omega, absurd e c, by omega]
  refine spec_bind (Pₘ := fun v => r.role ≠ .Dealer → Planes v.val width.val r.words.val) ?_ fun p hp' => ?_
  · split
    · rename_i c
      have c : r.role ≠ .Dealer := by simpa using c
      subst hs'
      refine spec_mono (shared_planes_spec r xs sh.deref low width κ hκ hv hp ?_ h32 hb (by rw [me, ← hn]; exact hx)
        fun a => by rw [deref_val, ← hn]; exact hs c a) fun _ h _ => h
      rcases role with ⟨e, _⟩ | ⟨_, e⟩ | ⟨_, e⟩
      exacts [absurd e c, .inl (by omega), .inr (by omega)]
    · rename_i c
      exact (spec_ok _).2 fun h => absurd (by simpa using h) c
  refine spec_bind hw fun _ _ => ?_
  refine spec_bind (Pₘ := fun x => x.1 = k) ?_ fun ⟨k2, sa⟩ e => ?_
  · split
    · step
    · exact (spec_ok _).2 rfl
  obtain rfl : k2 = k := e
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun _ => True) ?_ fun sb _ => ?_
  · split
    · step
    · exact (spec_ok _).2 trivial
  obtain ⟨a, ea, a1, a2, a3, a4, a5, a6, a7⟩ := spec_imp_exists (adder_new_spec R which r.role r.words sa sb ia ib p hb)
  rw [ea, bind_tc_ok]
  exact (spec_ok _).2 ⟨rfl, a1, a2, a3, a7, ⟨_, _, _, rfl, by rw [a4, a5, a6, ea]⟩, by rw [← hd, a4, a5, a6]; exact ⟨ha, hb', hp'⟩⟩

theorem make_adder_spec (R : Runs O) (hk : HoldsKeys K e k) {s : Listing} {g w1 dealt} {r : party.Run}
    (h : Holding s (setting O K s e g w1 dealt) r) (which : Usize)
    (hw : if s.attempts then which.val = 1 ∨ which.val = 3 else which.val = 0 ∨ which.val = 2)
    (hn : 64 * r.words.val = (if s.attempts then 1536 else 1280) * s.listed.length) :
    party.Run.make_adder r k which ⦃ a r' => r' = { r with xi2 := r'.xi2 } ∧ Fresh a which.val r ∧
      (s.attempts → List.Forall₂ (IsXi (setting O K s e g w1 dealt)) r'.xi2.val s.listed) ⦄ := by
  obtain ⟨hs, hv, hp, me, mu⟩ := h.session
  subst hs
  obtain ⟨li, l64, -⟩ := items_at hv
  have := usize_big
  have hb : r.words.val ≤ 2 ^ 20 := by split at hn <;> omega
  have zero (B : ℕ) : Summed (Array.make 4#usize [alloc.vec.Vec.new U64, alloc.vec.Vec.new U64, alloc.vec.Vec.new U64,
      alloc.vec.Vec.new U64]) e 0 B := fun j hj _ => by interval_cases j <;> simp
  unfold party.Run.make_adder adder.Plan.width
  step as ⟨plan, hplan⟩
  have pl : plan.low.val = (planData which.val).1 := by rw [← hplan]
  have pt : plan.top.val = (planData which.val).2.1 := by rw [← hplan]
  have pd : (planData which.val).1 = (if (listing r.session).attempts then 15 else 17) ∧ (planData which.val).2.1 ≤ 4 := by
    split at hw <;> rcases hw with hw | hw <;> simp [planData, *]
  step as ⟨e1, ee1⟩
  step as ⟨e2, ee2⟩
  have ee1 : e1.val = (listing r.session).E₁ := by rw [ee1, hp, bang]; rfl
  have ee2 : e2.val = (listing r.session).E₂ := by rw [ee2, hp, bang]; rfl
  have : plan.low.val ≤ 17 := by rw [pl, pd.1]; split <;> omega
  step as ⟨width, ew⟩
  step as ⟨n, en⟩
  rw [kind_eq, bind_tc_ok]
  split
  · rename_i c
    have ck : r.session.kind = .Attempts := of_decide_eq_true c
    have ha : (listing r.session).attempts = true := by simp [listing, ck]
    rw [if_pos ha] at hn pd
    unfold party.Run.make_adder_loop0
    refine spec_bind (index_loop _ (fun j (x : party.Run × Std.Array (alloc.vec.Vec U64) 4#usize × alloc.vec.Vec U64) =>
      x.1 = { r with xi2 := x.1.xi2 } ∧ List.Forall₂ (IsXi (setting O K (listing r.session) e g w1 dealt)) x.1.xi2.val
        ((listing r.session).listed.take j) ∧ Summed x.2.1 e (1536 * j) (16 * q) ∧ Shifts r x.2.2 (1536 * j))
      (fun x => x.1 = { r with xi2 := x.1.xi2 } ∧ List.Forall₂ (IsXi (setting O K (listing r.session) e g w1 dealt)) x.1.xi2.val
        (listing r.session).listed ∧ Summed x.2.1 e n.val (16 * q) ∧ Shifts r x.2.2 n.val) _ _ _ (by simp)
      ⟨rfl, by simp, zero _, fun _ => by simp⟩ ?_ ?_) ?_
    · rintro i it it' ⟨r1, xs, sh⟩ hi en' ⟨h1, h2, h3, h4⟩
      have hi : i.val < (listing r.session).listed.length := by simpa [li] using hi
      dsimp only at h1 h2 h3 h4
      simp only [party.Run.make_adder_loop0.body, vec_wipe, en', bind_tc_ok, Std.uncurry_apply_pair]
      rw [h1]
      step with commit_summands_spec R hk (r := { r with xi2 := r1.xi2 }) ⟨h.session, h.role, h.nonces⟩ ha i hi xs sh h3 h4
        (by rw [h2.length_eq]; simp; omega) as ⟨r2, xs', sh', g1, v, ev, hv', g3, g4⟩
      refine ⟨_, rfl, g1, ?_, g3, g4⟩
      rw [ev, List.take_add_one, List.getElem?_eq_getElem hi]
      exact List.rel_append h2 (.cons hv' .nil)
    · rintro it it' ⟨r1, xs, sh⟩ en' ⟨h1, h2, h3, h4⟩
      simp only [party.Run.make_adder_loop0.body, vec_wipe, en', bind_tc_ok, Std.uncurry_apply_pair]
      have : 1536 * (alloc.vec.Vec.len r.session.items).val = n.val := by rw [vec_len_val, li, en, hn]
      rw [this] at h3 h4
      exact (spec_ok _).2 ⟨_, rfl, h1, by rwa [List.take_of_length_le (by simp [li])] at h2, h3, h4⟩
    rintro ⟨r1, xs, sh⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    rw [h1]
    refine spec_mono (adder_tail R (r := { r with xi2 := r1.xi2 }) ⟨h.session, h.role, h.nonces⟩ which e1 e2 n plan.low width xs sh
      16 _ (wipe_loop _ xs fun _ _ => rfl) (.inr ⟨rfl, by omega⟩) ee1 ee2 en hb (by omega) (by omega) h3 fun c _ => h4 c) ?_
    rintro ⟨a, r2⟩ ⟨rfl, ha⟩
    exact ⟨rfl, ha, fun _ => h2⟩
  · rename_i c
    have ck : r.session.kind ≠ .Attempts := by simpa using c
    have ha : ¬ (listing r.session).attempts = true := by unfold listing; cases hc : r.session.kind <;> simp_all
    rw [if_neg ha] at hn pd
    unfold party.Run.make_adder_loop2
    refine spec_bind (index_loop _ (fun j xs => Summed xs e (1280 * j) (8 * q)) (fun xs => Summed xs e n.val (8 * q)) _ _ _
      (by simp) (zero _) ?_ ?_) fun xs hx => ?_
    · intro i it it' xs hi en' hx
      simp only [party.Run.make_adder_loop2.body, vec_wipe, en', bind_tc_ok, Std.uncurry_apply_pair]
      step with nonce_summands_spec h rfl i (by simpa [li] using hi) xs hx as ⟨xs', hx'⟩
      exact ⟨_, rfl, hx'⟩
    · intro it it' xs en' hx
      simp only [party.Run.make_adder_loop2.body, vec_wipe, en', bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [vec_len_val, li, ← hn, ← en] at hx⟩
    refine spec_mono (adder_tail R h which e1 e2 n plan.low width xs (alloc.vec.Vec.new U64) 8 _ (wipe_loop _ xs fun _ _ => rfl)
      (.inl ⟨rfl, by omega⟩) ee1 ee2 en hb (by omega) (by omega) hx fun _ a => absurd a ck) ?_
    rintro ⟨a, r2⟩ ⟨rfl, h'⟩
    exact ⟨rfl, h', fun a => absurd a ha⟩

end Refine.Stateless
