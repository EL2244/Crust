import Sylvanite.Proof.Impl.ReduceForgerHashKeeps
/-! The forger layer on hash calls, after a forgery, and at the end. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger
open Final Model Cost Scheme Trie Table Hash Hashes Privacy
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {u : U128} {s : forger.St}
  {H : Bytes → Block} {made : List (Named ℕ)} {f : S.Forging X} {c : ℕ}

/-- One step under `H`, with a result that meets the specification `Q`. -/
theorem Hashes.go_spec (hf : Few K u) {ph op} (hk : Keeps K u ph op) (hc : c < 2 ^ 111) (hs : Wf K u c ph)
    {m : List Bytes} {ws : List Word} (sm : Cost.Short m) (lw : ws.length < 2 ^ 31)
    (hi : ∀ m' w, ofMsg m' = m → w.val = u64s ws → In op m' w ph) {Q : _ → Prop}
    (hq : ∀ m' w, ofMsg m' = m → w.val = u64s ws →
      @forger.step (Hasher.oracle H) cx u ph op m' w ⦃ o => Q o ⦄) (n) :
    ∃ o, Q o ∧ Wf K u (c + bump op ph) o.1 ∧
      Eqv (fix H ((layerEnv (forgerProgram cx u) srvBelow).go (forgerProgram cx u)
      (n + 1) ph false (op, m) ws)) (next (forgerProgram cx u) srvBelow H n (some o)) := by
  obtain ⟨m', h1, h2⟩ := toMsg_some sm
  obtain ⟨w, h3, h4⟩ := toVec_some (l := u64s ws) (by simpa using lw)
  obtain ⟨o, e, q⟩ := WP.spec_imp_exists (hq m' w h2 h4)
  obtain ⟨o', e', k, -⟩ := WP.spec_imp_exists (hk c m' w H hc hs (hi m' w h2 h4))
  cases Result.ok_injective (e.symm.trans e')
  exact ⟨o, q, k, go_step _ srvBelow h1 h3 (fine hf hk hc hs (hi m' w h2 h4)) e⟩

/-- The machine returns the hash value and is ready. -/
def Hashed (K : ClientCode cx S L X E ε) (made : List (Named ℕ)) (c : ℕ) (a : Block × S.Forging X)
    (o : Option (forger.ForgerPhase × List Bytes)) : Prop :=
  ∃ s l, o = some (.Ready s, l) ∧ a.1 = block l ∧ StWf K c s ∧ Rep K made s a.2

theorem hashed_of {o l v n} (h : Replies s l o) (w : Wf K u c o.1) (e : v = block l) (r : Rep K made s f) :
    Sim Good (Hashed K made c) 0 (pure (v, f)) (next (forgerProgram cx u) srvBelow H n (some o)) := by
  obtain ⟨a, rfl, rfl⟩ := h
  exact Sim.pure ⟨s, _, rfl, e, w, r⟩

theorem patched (hf : Few K u) (hc : c < 2 ^ 111) (hs : StWf K c s) (r : Rep K made s f) {p : Triple}
    (hp : Fit p.1 p.2.1) {k v : alloc.vec.Vec U8} (hk : bv k = tripleKey p) (b) (hv : bv v = blk136 (H b))
    (w : Wf K u c (.Patch s k v)) (n) :
    Sim Good (Hashed K made c) 0
      (Comp.coin (S.rand p f.fn) >>= fun o => pure (L.patch b (H b) o.1, { f with fn := o.2 }))
      (next (forgerProgram cx u) srvBelow H (n + 1) (some (.Patch s k v, .Draw num(digestWords)#usize false))) := by
  rw [rand_eq K]
  refine Sim.bind0 (Sim.coin (Ψ := fun a ws => a = randAt p f.fn ws ∧ ws.length = num(digestWords))
    (Lift.map_left (Lift.refl _ fun ws h => ⟨rfl, length_wordLaw num(digestWords) ws h⟩))) ?_
  rintro _ ws ⟨rfl, lw⟩
  obtain ⟨o, ⟨t, y, ly, -, h1, h2⟩, h3, e⟩ := go_spec (H := H) hf (keeps_patch k v 0#u8) hc w (m := []) (ws := ws)
    ⟨by simp, by simp⟩ (by omega) (fun _ _ _ e => by simp [In, e, lw]) (fun m w₁ _ e => WP.spec_mono
      (step_patch K H u hs k v w.2.1 _ m w₁ (by simp [e, lw])) fun _ h => by rwa [e, wordsV_u64s, hk] at h) n
  obtain ⟨g1, g2⟩ := r.value hp h1
  refine Sim.congr (.refl _) e (hashed_of h2 h3 ?_ g2)
  rw [← g1, K.patch _ _ _ (by simpa using ly), hv]

theorem Rep.pay (r : Rep K made s f) (hn : f.forgery = none) {i t x y g} (hp : Fit i t)
    (h : Paid s.fun g (pairKey i t) (tripleKey (i, t, x)) x y (at0 s.fun.paid (pairKey i t)))
    (lt : at0 s.fun.paid (pairKey i t) < 2 ^ 128) :
    Rep K made { s with «fun» := g }
      { f with fn := { f.fn with used := (i, t, x) :: f.fn.used }, found := ((i, t, x), y) :: f.found } := by
  obtain ⟨n', e1, e2⟩ := h.paid
  obtain ⟨a, e3, e4⟩ := h.found
  have len := (r.paid i t hp).1.trans (r.paid i t hp).2.symm
  have ff : ∀ i' t', foundFor { f with
      fn := { f.fn with used := (i, t, x) :: f.fn.used }, found := ((i, t, x), y) :: f.found } i' t' =
      if (i', t') = (i, t) then (x, y) :: foundFor f i' t' else foundFor f i' t' := fun i' t' => by
    by_cases e : (i', t') = (i, t)
    · cases e; simp [foundFor]
    · rw [if_neg e, foundFor, List.filterMap_cons, if_neg (Ne.symm e)]; rfl
  refine { r with
    table := h.table ▸ r.table, used := fun p hq => ?_, paid := fun i' t' hq => ?_
    found := fun i' t' hq n ln hn => ?_, forgery := ?_ }
  · dsimp only
    rw [h.used, List.mem_cons, ← r.used p hq, ← tripleKey_inj hq (p' := (i, t, x)) hp]
    split <;> simp [*]
  · dsimp only
    rw [e2, ff, List.countP_cons]
    by_cases e : (i', t') = (i, t)
    · cases e; simpa [e1, at0, len] using (r.paid i t hp).2
    · simp [mt (pairKey_inj hq hp).1 e, e, Ne.symm e, r.paid i' t' hq]
  · dsimp only
    rw [ff] at hn ⊢
    rw [e4]
    by_cases e : (i', t') = (i, t)
    · cases e
      rw [if_pos rfl] at hn ⊢
      by_cases z : n = at0 s.fun.paid (pairKey i t)
      · simp [z, e3, at0, len]
      · have : n < (foundFor f i t).length := by
          simp only [List.length_cons] at hn; unfold at0 at z; omega
        rw [if_neg fun e => z (num_inj ln lt (pairKey_app hp hp e).2.2), r.found i t hp n ln this,
          List.reverse_cons, List.getElem?_append_left (by simpa using this)]
    · rw [if_neg e] at hn ⊢
      rw [if_neg fun z => e (by obtain ⟨rfl, rfl, -⟩ := pairKey_app hq hp z; rfl)]
      exact r.found i' t' hq n ln hn
  · have := r.forgery
    rw [hn] at this ⊢
    cases e : s.forgery with
    | none => exact .none
    | some _ => rw [e] at this; cases this

theorem replyOk_check {q : Srv} {l : List ℕ} {b : Bool} (h : clip (Reply.enc { leak := l, ok := b }) =
    Reply.enc { leak := l, ok := b }) : ReplyOk (Reply.enc { leak := l, ok := b }) := by
  have a := clip_short (Reply.enc { leak := l, ok := b })
  rw [h] at a
  have := a.2 _ List.mem_cons_self
  exact ⟨⟨by omega, fun x hx => (a.2 x hx).trans_lt (by norm_num)⟩, le_rfl, rfl,
    by simp [Reply.enc, size] at this ⊢; omega⟩

theorem hash_sim (hf : Few K u) (hc : c < 2 ^ 111) (hs : StWf K c s) (r : Rep K made s f)
    (hn : f.forgery = none) {b : Bytes} (lb : b.length < 2 ^ 30) (n) :
    Sim Good (Hashed K made c) 0 (fix H (S.forgeHash (M := timed) L X made b f))
      (fix H ((layerEnv (forgerProgram cx u) srvBelow).go (forgerProgram cx u)
      (n + 3) (.Ready s) false (1#u8, [b]) [])) := by
  have hn' : s.forgery = none := by
    have := r.forgery; rw [hn] at this
    cases e : s.forgery with
    | none => rfl
    | some _ => rw [e] at this; cases this
  obtain ⟨o, h, w, e⟩ := go_spec (H := H) hf keeps_hash hc (ph := .Ready s) hs (m := [b]) (ws := [])
    ⟨by simp, by simp; omega⟩ (by simp) (fun _ _ e _ => .inl ⟨.inl b, lb, by rw [e]; rfl⟩)
    (fun m w e _ => step_hash K H u hn' hs.keys.names m w e) (n + 2)
  refine Sim.congr (.refl _) e ?_
  rw [forgeHash, fix_bind]
  change Sim _ _ _ (fix H _) _
  dsimp only
  rcases h with ⟨h, hp⟩ | ⟨nm, t, x, i', m', q, hp, hi, l, rfl, h1, h2⟩
  · have k := hashed_of (H := H) (n := n + 2) h w (block_blk (H b)).symm r
    rcases e : L.parse b with _ | ⟨nm, t, x⟩
    · exact k
    · have := r.keys.names nm
      rw [hp _ e] at this
      dsimp only
      rw [Option.map_eq_none_iff.1 this.symm]
      exact k
  have hi' := r.keys.names nm
  rw [hi] at hi'
  obtain ⟨i, e1, e2⟩ := Option.map_eq_some_iff.1 hi'.symm
  have li : i < 2 ^ 128 := ((List.idxOf?_eq_some_iff.1 e1).1.trans_eq (List.length_map _)).trans r.keys.len
  have fit : Fit i t := ⟨li, by omega⟩
  rw [← e2, ← K.lastOut b] at h1 h2
  rw [hp]; dsimp only; rw [e1]; dsimp only
  simp only [next, h2]
  erw [show srvBelow.dec [[7], num i, t, x, L.out b (H b)] = some (.check i t x (L.out b (H b))) by
    rw [← unnum_num li, (num_unnum (length_num i)).2]; rfl]
  rw [fix_bind, fix_call, Option.elim_some]
  refine Sim.bind0 (Sim.ask _) ?_
  rintro ⟨l', ok⟩ _ ⟨rfl, g⟩
  obtain ⟨g1, g2, g3⟩ := g
  erw [g1]
  have ro := replyOk_check (q := .upkeep 0) g1
  obtain ⟨o, h, w', e'⟩ := go_spec (H := H) hf (keeps_checked m' 0#u8) hc w (ws := []) ro.1 (by simp)
    (fun _ _ e _ => e ▸ ro) (fun m w e _ => WP.spec_mono
      (step_checked K H u hs hc m' m _ w h1 (length_num i) (e ▸ ro)) fun _ h => by
        rwa [e, Reply.dec_enc ⟨l', _, _, _, ok⟩ g2] at h) (n + 1)
  refine Sim.congr (.refl _) e' ?_
  have lv := r.live i li
  have frg : ∀ {o}, Replies { s with forgery := some m' } [blk136 (H b)] o → Wf K u c o.1 →
      Sim Good (Hashed K made c) 0 (pure (H b, { f with
        forgery := some (i, t, (((i, t, x), L.out b (H b)) :: f.found).filterMap fun o =>
          if (o.1.1, o.1.2.1) = (i, t) then some (o.1.2.2, o.2) else none) }))
        (next (forgerProgram cx u) srvBelow H (n + 1) (some o)) := fun h w => hashed_of h w (block_blk _).symm
    { r with forgery := .some ⟨i, t, x, _, _, li, h1, by simp [foundFor]⟩ }
  have cor := r.corrupt i li
  have usd := r.used (i, t, x) fit
  have pd := (r.paid i t fit).1
  have cn := r.cnt i t fit
  change AfterTest s m' ok _ _ _ (pairKey i t) _ _ _ o at h
  dsimp only
  cases h with
  | no h1 h =>
    have : ok = false := by
      rcases h1 with h1 | h1
      · exact h1
      · cases ok
        · rfl
        · have := g3 _ _ _ _ rfl rfl; omega
    subst this
    exact hashed_of h w' (block_blk _).symm r
  | forge h1 _ _ h2 h =>
    subst h1
    rw [if_neg (show ¬ (!true) = true by decide)]
    rcases h2 with h2 | ⟨h2, h3, h4⟩
    · rw [← lv, Option.isSome_map, h2]; exact frg h w'
    · by_cases z : (f.live.getD i none).isSome
      · rw [if_pos z, limited, if_neg (by rw [← usd]; exact not_or.2 ⟨by simp [← cor, h2], Bool.eq_false_iff.1 h3⟩),
          if_neg (by dsimp only; rwa [← pd, ← cn])]
        exact frg h w'
      · rw [if_neg z]; exact frg h w'
  | free h1 h2 h3 h4 h5 =>
    subst h1
    rw [if_neg (show ¬ (!true) = true by decide)]
    rw [if_pos (show (f.live.getD i none).isSome by rwa [← lv, Option.isSome_map]), limited,
      if_pos (h3.imp cor.1 usd.1)]
    refine Sim.congr (fun τ h t' => ?_) (.refl _) (patched hf hc hs r (p := (i, t, x)) fit h4 b h5 w' n)
    rw [rand_eq K]
    refine (PMF.bind_map ..).trans (Eq.trans (congrArg _ (funext fun ws => ?_)) (PMF.bind_map ..).symm)
    have : (randAt (i, t, x) f.fn ws).2.used = f.fn.used := by unfold randAt; split <;> rfl
    generalize ea : randAt (i, t, x) f.fn ws = a at this
    simp only [Function.comp_apply, ea]
    exact congrArg (fun z => PMF.pure ((L.patch b (H b) a.1, { f with fn := a.2, found := z }), t')) (if_pos this)
  | pay h1 _ h2 h3 h4 h5 h6 h7 h8 =>
    subst h1
    rw [if_neg (show ¬ (!true) = true by decide)]
    have lt := paid_lt hs h5
    rw [if_pos (show (f.live.getD i none).isSome by rwa [← lv, Option.isSome_map]), limited,
      if_neg (by rw [← usd]; exact not_or.2 ⟨by simp [← cor, h3], Bool.eq_false_iff.1 h4⟩),
      if_pos (by dsimp only; rwa [← pd, ← cn])]
    refine Sim.congr (fun τ h t' => ?_) (.refl _)
      (patched hf hc w'.1 (r.pay hn fit h8 (by omega)) (p := (i, t, x)) fit h6 b h7 w' n)
    rw [rand_eq K]
    refine (PMF.bind_map ..).trans (Eq.trans (congrArg _ (funext fun ws => ?_)) (PMF.bind_map ..).symm)
    have : (randAt (i, t, x) { f.fn with used := (i, t, x) :: f.fn.used } ws).2.used ≠ f.fn.used := by
      unfold randAt; split <;> exact List.cons_ne_self _ _
    generalize ea : randAt (i, t, x) { f.fn with used := (i, t, x) :: f.fn.used } ws = a at this
    simp only [Function.comp_apply, ea]
    exact congrArg (fun z => PMF.pure ((L.patch b (H b) a.1, { f with fn := a.2, found := z }), t')) (if_neg this)

theorem fuel3 : Env.fuel = (2 ^ 64 - 3) + 3 := by norm_num [Env.fuel]

theorem answers_hash (hf : Few K u) (b : Bytes) : Answers K u (.inl b) := by
  rintro H made m f _ lb ⟨s, c, rfl, hs, hc, r⟩ hn
  simp only [Sum.elim_inl, zero_add, Nat.cast_zero, zero_mul] at hc ⊢
  erw [Env.answer, fix_map, fuel3]
  refine Sim.map_right ((hash_sim hf (by omega) hs r hn lb _).mono ?_ le_rfl)
  rintro a _ ⟨s', l, rfl, e, w, r'⟩
  exact ⟨e, s', c, rfl, w, hc, r'⟩

/-- What the forger answers once it has a forgery. -/
def afterAns (H : Bytes → Block) : ∀ q : Bytes ⊕ Srv, SumR (fun _ => Block) (Srv.Ans ℕ) q
  | .inl b => H b
  | .inr q => q.idle

theorem answers_forged (hf : Few K u) (q : Bytes ⊕ Srv) {m o} (sq : Small q)
    (h : Φ K u made m f o) (hn : f.forgery.isSome) :
    Sim Good (fun a b => a.1 = b.1 ∧ Φ K u made m a.2 b.2) 0 (pure (afterAns H q, f))
      (fix H ((layerEnv (forgerProgram cx u) srvBelow).answer (forgerProgram cx u) (srvCodec false) q o)) := by
  obtain ⟨s, c, rfl, hs, hc, r⟩ := h
  obtain ⟨g, hg⟩ : ∃ g, s.forgery = some g := by
    have := r.forgery
    cases e : s.forgery with
    | none => rw [e] at this; generalize f.forgery = z at this hn; cases this; cases hn
    | some g => exact ⟨g, rfl⟩
  have ops : ((srvCodec false).enc q).1 ≠ 255#u8 ∧ (((srvCodec false).enc q).1 = 1#u8 ↔ q.isLeft) := by
    rcases q with _ | (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [srvCodec, srvMsg]
  have sm : Cost.Short ((srvCodec false).enc q).2 := by
    rcases q with b | q
    · exact ⟨by simp [srvCodec], by have : b.length < 2 ^ 30 := sq; simp [srvCodec]; omega⟩
    · exact ⟨sq.1.trans (by norm_num), fun b hb => (sq.2.1 b hb).trans (by norm_num)⟩
  obtain ⟨_, ⟨a, rfl, ha⟩, w, e⟩ := go_spec (H := H) hf (keeps_forged hg ((srvCodec false).enc q).1) (by omega)
    (ph := .Ready s) hs (ws := []) sm (by simp) (fun _ _ e _ => .inl ⟨q, sq, by rw [e]⟩)
    (fun m w e _ => WP.spec_mono (step_forged H u hg _ m w ops.1 fun z => by
      obtain ⟨b, rfl⟩ := Sum.isLeft_iff.1 (ops.2.1 z); exact ⟨b, e⟩) fun _ h => by rwa [e] at h) (2 ^ 64 - 3 + 2)
  erw [Env.answer, fix_map, fuel3]
  refine Sim.map_right (Sim.congr (.refl _) e (Sim.pure ⟨?_, s, c, rfl, hs, by omega, r⟩))
  simp only [Option.elim_some, ha]
  rcases q with b | q
  · exact (block_blk _).symm
  · rw [if_neg (mt ops.2.1 (by simp))]
    cases q <;> rfl

/-! ### Reading the forgery -/

variable {α : Type}

theorem finish_step {n ph ph' l} (e : Eqv (fix H ((layerEnv (forgerProgram cx u) srvBelow).go (forgerProgram cx u)
      Env.fuel ph false (255#u8, []) [])) (pure (some (ph', l)))) :
    Eqv (fix H ((forgerLayer cx u α).finish [] (n + 1) ph))
      (if l = [] then pure (some []) else Option.map (l :: ·) <$> fix H ((forgerLayer cx u α).finish [] n ph')) := by
  erw [Layer.finish.eq_2, Env.andThen, fix_bind]
  refine (Eqv.bind e fun _ => .refl _).trans ?_
  change Eqv (fix H (if l = [] then _ else _)) _
  split
  · exact .refl _
  · erw [fix_map]; exact .refl _

theorem fuel1 : Env.fuel = (2 ^ 64 - 1) + 1 := by norm_num [Env.fuel]

theorem finish_found (hf : Few K u) (hc : c < 2 ^ 111) (hs : StWf K c s) (r : Rep K made s f) {i t}
    (fit : Fit i t) {p : alloc.vec.Vec U8} (hp : bv p = pairKey i t) (lp : p.length < 2 ^ 16 + 32) :
    ∀ k N (n : U128), n.val = k → k ≤ (foundFor f i t).length → k < N →
      Eqv (fix H ((forgerLayer cx u α).finish [] N (.Rest s p n)))
        (pure (some (((foundFor f i t).reverse.take k).reverse.map fun a => [a.1, a.2]))) := by
  intro k
  induction k with
  | zero =>
    rintro (_ | N) n hn - hN
    · omega
    obtain ⟨_, ⟨n', a, rfl, h, -⟩, -, e⟩ := go_spec (H := H) hf (keeps_rest p n 255#u8) hc ⟨hs, lp⟩ (m := []) (ws := [])
      ⟨by simp, by simp⟩ (by simp) (fun _ _ _ _ => trivial)
      (fun m w _ _ => step_rest H u p n (by omega) _ m w) (2 ^ 64 - 1)
    exact (finish_step (fuel1 ▸ e)).trans (by rw [if_pos (h hn)]; exact .refl _)
  | succ k ih =>
    rintro (_ | N) n hn hk hN
    · omega
    obtain ⟨_, ⟨n', a, rfl, -, h, -⟩, -, e⟩ := go_spec (H := H) hf (keeps_rest p n 255#u8) hc ⟨hs, lp⟩ (m := []) (ws := [])
      ⟨by simp, by simp⟩ (by simp) (fun _ _ _ _ => trivial)
      (fun m w _ _ => step_rest H u p n (by omega) _ m w) (2 ^ 64 - 1)
    have lk : k < (foundFor f i t).reverse.length := by simpa using hk
    have g := r.found i t fit k (by scalar_tac) hk
    rw [List.getElem?_eq_getElem lk] at g
    obtain ⟨z, g1, g2⟩ := Option.map_eq_some_iff.1 g
    obtain ⟨rfl, h'⟩ := h z (by omega) (by rw [hp, hn]; exact g1)
    refine (finish_step (fuel1 ▸ e)).trans ?_
    rw [g2, if_neg (by simp)]
    refine ((ih N n' (by omega) (by omega) (by omega)).map _).trans ?_
    rw [List.take_succ_eq_append_getElem lk]
    simp only [List.reverse_append, map_pure]
    exact .refl _

/-- At the end the machine hands over the forgery. -/
theorem finish_spec (hf : Few K u) {m ph} (h : Φ K u made m f (some ph)) :
    ∃ ms, Eqv (fix H ((forgerLayer cx u α).finish [] (2 ^ 128) ph)) (pure (some ms)) ∧
      readForgery ms = f.forgery.getD (0, [], []) := by
  obtain ⟨s, c, ⟨⟩, hs, hc, r⟩ := h
  have hc : c < 2 ^ 111 := by omega
  rw [show 2 ^ 128 = (2 ^ 128 - 2) + 1 + 1 by norm_num]
  have rf := r.forgery
  cases e : s.forgery with
  | none =>
    rw [e] at rf
    obtain ⟨_, rfl, -, e1⟩ := go_spec (H := H) hf keeps_end hc (ph := .Ready s) hs (m := []) (ws := [])
      ⟨by simp, by simp⟩ (by simp) (fun _ _ _ _ => .inr rfl)
      (Q := (· = (.Ready s, .Return (alloc.vec.Vec.new _))))
      (fun m w _ _ => by rw [step_none H u e]; exact (WP.spec_ok _).2 rfl) (2 ^ 64 - 1)
    refine ⟨[], finish_step (fuel1 ▸ e1), ?_⟩
    generalize f.forgery = z at rf; cases rf; rfl
  | some g =>
    rw [e] at rf
    generalize ez : f.forgery = z at rf
    rcases rf with ⟨i, t, x, y, v, li, hm, rfl⟩
    obtain ⟨_, ⟨a, rfl, ha⟩, w, e1⟩ := go_spec (H := H) hf keeps_end hc (ph := .Ready s) hs (m := []) (ws := [])
      ⟨by simp, by simp⟩ (by simp) (fun _ _ _ _ => .inr rfl)
      (fun m w _ _ => step_first H u e hm m w) (2 ^ 64 - 1)
    have lt : t.length < 65535 := by have := w.2.2.1; rwa [hm] at this
    obtain ⟨_, ⟨p, n, a', rfl, h1, h2, h3⟩, w', e2⟩ := go_spec (H := H) hf (keeps_last g 255#u8) hc w (m := []) (ws := [])
      ⟨by simp, by simp⟩ (by simp) (fun _ _ _ _ => trivial)
      (fun m w _ _ => step_last H u g hm (length_num i) (by omega) _ m w) (2 ^ 64 - 1)
    have fit : Fit i t := ⟨li, by omega⟩
    have hn : n.val = (foundFor f i t).length := by
      rw [h2, h1]; exact (r.paid i t fit).1.trans (r.paid i t fit).2.symm
    have : n.val ≤ 1024 * c := h2 ▸ at0_le hs.paid
    have e3 := finish_found (H := H) (α := α) hf hc hs r fit h1 w'.2 _ (2 ^ 128 - 2) n hn le_rfl (by omega)
    refine ⟨[num i, t] :: [x, y] :: (foundFor f i t).map fun a => [a.1, a.2], ?_, ?_⟩
    · refine (finish_step (fuel1 ▸ e1)).trans ?_
      rw [ha, if_neg (by simp)]
      refine (Eqv.map ((finish_step (fuel1 ▸ e2)).trans (c'' := pure (some ([x, y] :: _))) ?_) _).trans (.refl _)
      rw [h3, if_neg (by simp)]
      refine (e3.map _).trans ?_
      rw [List.take_of_length_le (by simp), List.reverse_reverse]
      exact .refl _
    · simp [readForgery, unnum_num li, Function.comp_def]

end Sylvanite.Impl.Forger
