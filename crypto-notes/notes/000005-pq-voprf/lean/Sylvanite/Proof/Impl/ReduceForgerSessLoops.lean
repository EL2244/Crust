import Sylvanite.Proof.Impl.ReduceForgerSessKeeps
import Sylvanite.Proof.Impl.ReduceForgerBase
/-! The loops of a session under the driver: attempts, the selector, and the outputs. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger.Sess
open Final Cost Scheme Trie Table Privacy
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {c : ℕ} {s : forger.St} {u : U128}
  {whole : Bool} {m : RMsg} {H : Bytes → Block} {β : Type} {i : ℕ} {t : Bytes} {sh : Bool} {xs : List Bytes}
  {Ψ : β → Option (forger.ForgerPhase × List Bytes) → Prop} {made : List (Named ℕ)} {f : S.Forging X}

variable (cx u H) in
noncomputable abbrev go (n : ℕ) (s : forger.ForgerPhase) (r : Bool) (m : Msg) (ws : List Word) :=
  fix H ((layerEnv (forgerProgram cx u) srvBelow).go (forgerProgram cx u) n s r m ws)

variable (cx u H) in
noncomputable abbrev nxt (n : ℕ) (o : forger.ForgerPhase × act.Act) :=
  next (forgerProgram cx u) srvBelow H n (some o)

/-- A draw from `p`, which calls no server, and the result of the program `c` are related by `Ψ` except with chance
`δ`. -/
abbrev Like (Ψ : β → Option (forger.ForgerPhase × List Bytes) → Prop) (δ : ℝ≥0∞) (p : PMF β)
    (c : Comp Srv (Srv.Ans ℕ) (Option (forger.ForgerPhase × List Bytes))) : Prop :=
  Sim Good Ψ δ (Comp.coin p) c

theorem eqv_coin_bind {G RG α β} (p : PMF α) (k : α → PMF β) :
    Eqv (Comp.coin (p.bind k) : Comp G RG β) (Comp.coin p >>= fun a => Comp.coin (k a)) :=
  fun _ _ _ => PMF.bind_bind ..

theorem Like.pure {a b} (h : Ψ a b) : Like Ψ 0 (PMF.pure a) (Pure.pure b) :=
  Sim.congr (Eqv.coin_pure a) (.refl _) (Sim.pure h)

theorem Like.bind {α γ : Type} {Φ : α → γ → Prop} {δ δ'} {p : PMF α} {q : PMF γ} {k : α → PMF β} {k'}
    (l : Lift Φ δ p q) (h : ∀ a b, Φ a b → Like Ψ δ' (k a) (k' b)) :
    Like Ψ (δ + δ') (p.bind k) (Comp.coin q >>= k') :=
  Sim.congr (eqv_coin_bind p k) (.refl _) (Sim.bind (k := fun a => Comp.coin (k a)) (Sim.coin l) h)

theorem nil_msg : ∃ m₀, toMsg [] = some m₀ := (toMsg_some (m := []) ⟨by simp, by simp⟩).imp fun _ h => h.1
theorem nil_words : ∃ w₀, toVec (u64s []) = some w₀ := (toVec_some (by simp)).imp fun _ h => h.1

theorem nxt_routed (n s) : Eqv (nxt cx u H n (s, .Draw 0#usize true)) (go cx u H n s true (0#u8, []) []) :=
  fun _ _ _ => PMF.pure_bind ..

variable (hF : Few K u) {d₀ : ℕ} (hR : (forgerProgram cx u).Routes notCoins d₀) (hc : c < 2 ^ 111)

include hF hc in
theorem step_to {s op} (hK : Keeps K u s op) (hw : Wf K u c s) {m ws m' w} (hm : toMsg m = some m')
    (hws : toVec (u64s ws) = some w) (hi : In op m' w s) {Q : forger.ForgerPhase × act.Act → Prop}
    (hs : @forger.step (Hasher.oracle H) cx u s op m' w ⦃ r => Q r ⦄) {δ p n}
    (h : ∀ o, Q o → Like Ψ δ p (nxt cx u H n o)) : Like Ψ δ p (go cx u H (n + 1) s false (op, m) ws) := by
  obtain ⟨o, e, q⟩ := WP.spec_imp_exists hs
  exact Sim.congr (.refl _) (go_step (forgerProgram cx u) srvBelow hm hws (fine hF hK hc hw hi) e) (h o q)

include hF hc in
/-- A step that reads neither a message nor words. -/
theorem step_nil {s} (hK : Keeps K u s 0#u8) (hw : Wf K u c s) (hi : ∀ m w, In 0#u8 m w s)
    {Q : forger.ForgerPhase × act.Act → Prop}
    (hs : ∀ m w, @forger.step (Hasher.oracle H) cx u s 0#u8 m w ⦃ r => Q r ⦄) {δ p n}
    (h : ∀ o, Q o → Like Ψ δ p (nxt cx u H n o)) : Like Ψ δ p (go cx u H (n + 1) s false (0#u8, []) []) := by
  obtain ⟨m₀, hm⟩ := nil_msg
  obtain ⟨w₀, hw₀⟩ := nil_words
  exact step_to hF hc hK hw hm hw₀ (hi _ _) (hs _ _) h

include hF hR hc in
theorem pick_like {s} (hK : Keeps K u s 0#u8) (hw : Wf K u c s) (hi : ∀ m w, In 0#u8 m w s) 
    {mk : alloc.vec.Vec U32 → forger.ForgerPhase}
    (hs : ∀ O m w, @forger.step (Hasher.oracle O) cx u s 0#u8 m w = (do
      let v ← @dummy.pick (Hasher.oracle O) cx
      Result.ok (mk v, act.Act.Echo (alloc.vec.Vec.new _)))) {k : K.Sel → PMF β} {n}
    (h : ∀ src x, K.Src src x → Like Ψ 0 (k x) (go cx u H n (mk src) false (0#u8, []) [])) :
    Like Ψ 0 (K.sel.bind k) (go cx u H (n + 1) s true (0#u8, []) []) := by
  obtain ⟨m₀, hm⟩ := nil_msg
  obtain ⟨w₀, hw₀⟩ := nil_words
  obtain ⟨p, e, hp⟩ := K.pick
  obtain ⟨q, l, g⟩ := go_routed_rel (H := H) (n := n) srvBelow hR hm hw₀ (fine hF hK hc hw (hi _ _)) (p := p)
    (Ψ := fun x o => ∃ src, K.Src src x ∧ o = (mk src, .Echo (alloc.vec.Vec.new _))) fun F => by
      obtain ⟨r, e, x, h1, h2⟩ := WP.spec_imp_exists (hp H F)
      exact ⟨_, x, (hs _ _ _).trans (by rw [e, bind_tc_ok]; rfl), h1, r, h2, rfl⟩
  refine Sim.congr (.refl _) g ((Like.bind (δ' := 0) (e ▸ l) ?_).mono (fun _ _ h => h) (by simp))
  rintro x _ ⟨_, rfl, src, h1, rfl⟩
  exact h src x h1

include hF hR hc in
theorem tries_like (h : StWf K c s) (hi : IsCall (sessionOp whole) m) (hm : IsSess whole m i t sh xs)
    (hl : m.length ≤ 1027) {key ck tw g} (hk : K.Key key ck) (hg : K.Tw tw t g)
    {G : ℕ × Option (Bytes × X.St) → PMF β} {N}
    (fail : ∀ r n, Ends whole s [0, 32] r → Like Ψ 0 (G (32, none)) (nxt cx u H n r))
    (ok : ∀ (a : U32) req d st n, a.val ≤ 32 → req.length < 2 ^ 24 → K.Dm d st → N ≤ n →
      Like Ψ 0 (G (a.val, some (bv req, st))) (go cx u H n (.Made s m whole key a req d) false (0#u8, []) [])) :
    ∀ k (a : U32) n, a.val + (k + 1) = 32 → N + k + 1 ≤ n → Like Ψ ((k + 1 : ℕ) * ε)
      ((triesLaw (K.att H ck t g) (k + 1)).bind fun r => G (a.val + r.1, r.2))
      (go cx u H n (.Trying s m whole key tw a) true (0#u8, []) []) := by
  obtain ⟨m₀, hm₀⟩ := nil_msg
  obtain ⟨w₀, hw₀⟩ := nil_words
  obtain ⟨v, hv, ev⟩ := tag_of hm
  obtain ⟨p, cl, hp⟩ := K.blind H key ck v.deref tw g hk (by rw [bs_deref, ev]; exact hg)
  rw [bs_deref, ev] at cl
  have one : ∀ k (a : U32) n, a.val + (k + 1) = 32 → N + k ≤ n → (∀ a' : U32, a'.val = a.val + 1 → a'.val < 32 →
      Like Ψ (k * ε) ((triesLaw (K.att H ck t g) k).bind fun r => G (a'.val + r.1, r.2))
        (go cx u H n (.Trying s m whole key tw a') true (0#u8, []) [])) → Like Ψ ((k + 1 : ℕ) * ε)
      ((triesLaw (K.att H ck t g) (k + 1)).bind fun r => G (a.val + r.1, r.2))
      (go cx u H (n + 1) (.Trying s m whole key tw a) true (0#u8, []) []) := by
    intro k a n ha hn ih
    have hw : Wf K u c (.Trying s m whole key tw a) :=
      ⟨h, hi, hl, ⟨_, hk⟩, ⟨g, by rw [hm.msg]; exact hg⟩, by omega⟩
    obtain ⟨q, l, e⟩ := go_routed_rel (H := H) (n := n) srvBelow hR hm₀ hw₀
      (fine hF (keeps_trying (op := 0#u8)) hc hw trivial) (p := p) (Ψ := fun x o => match x with
        | none => if a.val + 1 < 32 then ∃ n : U32, n.val = a.val + 1 ∧
            o = (.Trying s m whole key tw n, .Draw 0#usize true) else Ends whole s [0, 32] o
        | some y => ∃ req d, ∃ n : U32, n.val = a.val + 1 ∧ bv req = y.1 ∧ req.length < 2 ^ 24 ∧ K.Dm d y.2 ∧
            o = (.Made s m whole key n req d, .Echo (alloc.vec.Vec.new _))) fun F => by
      obtain ⟨o, e, r, ⟨x, h1, h2⟩, h3⟩ := WP.spec_imp_exists
        (trying_spec (whole := whole) _ h hc hv key tw a (by omega) (hp H F (Near.refl H)))
      refine ⟨o, x, e, h1, ?_⟩
      cases h2 with
      | none => exact h3
      | some y => obtain ⟨n, hn, rfl⟩ := h3; exact ⟨_, _, n, hn, y.1, y.2.1, y.2.2, rfl⟩
    rw [triesLaw, PMF.bind_bind]
    refine Sim.congr (.refl _) e ((Like.bind (δ' := k * ε) ((Lift.of_close cl).trans l) ?_).mono (fun _ _ h => h)
      (by push_cast; rw [add_zero, add_mul, one_mul, add_comm]))
    rintro x _ ⟨_, rfl, o, rfl, ho⟩
    rcases x with _ | ⟨r, st⟩
    · dsimp only at ho ⊢
      rw [PMF.bind_map]
      split at ho
      · obtain ⟨a', ha', rfl⟩ := ho
        refine Sim.congr (.refl _) (nxt_routed _ _) ?_
        have := ih a' ha' (by omega)
        simpa only [ha', Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using this
      · obtain rfl : k = 0 := by omega
        rw [triesLaw, PMF.pure_bind]
        have := fail o n ho
        simpa [show a.val = 31 by omega] using this
    · obtain ⟨req, d, a', ha', rfl, h1, h2, rfl⟩ := ho
      dsimp only
      rw [PMF.pure_bind, ← ha']
      exact (ok a' req d st n (by omega) h1 h2 (by omega)).mono (fun _ _ h => h) (by simp)
  intro k
  induction k with
  | zero =>
    intro a n ha hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact one 0 a n ha (by omega) fun a' h1 h2 => by omega
  | succ k ih =>
    intro a n ha hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact one (k + 1) a n ha (by omega) fun a' h1 h2 => ih a' n (by omega) (by omega)

include hF hc in
theorem outs_like (hi : IsCall 8#u8 m) (hm : IsSess true m i t sh xs) (hl : m.length ≤ 1027) {ans : RMsg} {r : Reply}
    (ho : ReplyOk (ofMsg ans)) (ha : ofMsg ans = r.enc) (hr : r.outs = none) :
    ∀ rest pre (s : forger.St) (f : S.Forging X) (ys : RMsg) (j : Usize) o n, xs = pre ++ rest →
      j.val = 3 + pre.length → ys.length ≤ j.val → (∀ y ∈ ys.val, y.length = num(digestBytes)) → StWf K c s → Rep K made s f →
      rest.length ≤ n → (if j.val < m.length then o = (.Outs s m ans ys j, .Draw num(digestWords)#usize false)
        else ∃ a, o = (.Ready s, .Return a) ∧ ofMsg a = Reply.enc { r with outs := some (ofMsg ys) }) →
      Like (fun a o => ∃ s', o = some (.Ready s', Reply.enc { r with outs := some (ofMsg ys ++ a.1) }) ∧
        StWf K c s' ∧ Rep K made s' { f with fn := a.2 }) 0 (S.rands i t rest f.fn) (nxt cx u H n o) := by
  have hl' : m.length = 3 + xs.length := by
    refine (len_ofMsg m).symm.trans ?_; rw [hm.msg]; simp [sessMsg]; omega
  intro rest
  induction rest with
  | nil =>
    rintro pre s f ys j o n rfl hj - - h rep - e
    rw [if_neg (by simp [hl', hj])] at e
    obtain ⟨a, rfl, e⟩ := e
    exact Like.pure ⟨s, by rw [e, List.append_nil]; rfl, h, rep⟩
  | cons x rest ih =>
    rintro pre s f ys j o n rfl hj hy h48 h rep hn e
    have hj' : j.val < m.length := by simp [hl', hj]
    rw [if_pos hj'] at e
    subst e
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    obtain ⟨m₀, hm₀⟩ := nil_msg
    rw [Scheme.rands, rand_eq K, PMF.bind_map]
    refine (Like.bind (δ' := 0) (Lift.refl (Φ := fun a b => a = b ∧ a.length = num(digestWords)) _
      fun a ha => ⟨rfl, length_wordLaw num(digestWords) a ha⟩) ?_).mono (fun _ _ h => h) (by simp)
    rintro ws _ ⟨rfl, h6⟩
    obtain ⟨w, hw, ew⟩ := toVec_some (l := u64s ws) (by simp [h6])
    have w6 : w.val.length = num(digestWords) := by simp [ew, h6]
    have hx : (ofMsg m)[j.val]? = some x := by
      rw [hm.msg, hj, Nat.add_comm]; simp [sessMsg]
    refine step_to hF hc keeps_outs ⟨h, hi, hl, ho, ⟨r, hr, ha⟩, hj', hy, h48⟩ hm₀ hw w6
      (out_spec h hm hl ha hr j hx (hm.inputs x (by simp)) hy w.deref (by simpa [Slice.length] using w6)) ?_
    rintro o ⟨s', y, ys', j', hv, hys, hj₁, e⟩
    have h' := hv.wf h
    obtain ⟨tb, -, ly, rfl, hv⟩ := hv
    rw [dval, ew, wordsV_u64s] at hv
    obtain ⟨ey, rep'⟩ := rep.value (p := (i, t, x)) ⟨hm.num, hm.tag.trans (by norm_num)⟩ hv
    have := ih (pre ++ [x]) _ _ ys' j' o n (by simp) (by simp; omega)
      (by simp only [alloc.vec.Vec.length, hys] at hy ⊢; simp; omega)
      (by simp only [hys, List.mem_append, List.mem_singleton]; rintro z (hz | rfl); exacts [h48 z hz, ly])
      h' rep' (by simpa using hn) e
    refine Sim.congr (c := Comp.coin _) (d := _ <$> Comp.coin _) (fun _ _ _ => PMF.bind_map ..) (.refl _)
      (Sim.map_left (this.mono ?_ le_rfl))
    rintro a o ⟨s', e, x⟩
    refine ⟨s', ?_, x⟩
    rw [e, ofMsg, hys]
    simp [ofMsg, ← ey]

end Sylvanite.Impl.Forger.Sess
