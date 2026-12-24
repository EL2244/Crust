import Meta.Num
import Sylvanite.Proof.Impl.ReduceStep
import Sylvanite.Proof.Impl.ReduceKeys
import Sylvanite.Gen.Reduce.Omu
import Sylvanite.Spec.Cost.Drive
import Sylvanite.Proof.Impl.HashInst
/-! Single steps of the state machine while it serves the adversary. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix Function
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash Cost

section
omit [Hashing 𝒪]
theorem one_spec (x : alloc.vec.Vec U8) : omu.one x ⦃ m => ofMsg m = [bytesV x.val] ⦄ := by
  unfold omu.one
  step as ⟨m, hm⟩
  simp [ofMsg, hm]

theorem wordsV_block (x : Std.Array U64 17#usize) : wordsV x.val = List.ofFn (blockV x) := by
  have l : x.val.length = 17 := by simp
  apply List.ext_getElem (by simp [wordsV])
  intro i h1 h2
  have : i < x.val.length := by simpa [wordsV] using h1
  simp [wordsV, blockV, List.getElem?_eq_getElem this, -List.ofFn_succ]

/-- The reply for a verdict. -/
def yes (b : Bool) : List Bytes := if b then [[]] else []

theorem verdict_spec (b : Bool) : omu.verdict b ⦃ a => ∃ m, a = .Return m ∧ ofMsg m = yes b ⦄ := by
  unfold omu.verdict
  cases b
  · exact (WP.spec_ok _).2 ⟨_, rfl, rfl⟩
  · rw [if_pos rfl]
    step with one_spec as ⟨m, hm⟩
    exact ⟨_, rfl, hm⟩

theorem judged_spec (sv : omu.Server) (b last : Bool) : omu.judged sv b last ⦃ ph a => ∃ m,
    ph = .Ready { sv with right := sv.right && (b || !last) } ∧ a = .Return m ∧ ofMsg m = yes b ⦄ := by
  unfold omu.judged
  obtain ⟨a, e, m, rfl, hm⟩ := WP.spec_imp_exists (verdict_spec b)
  rw [e]
  cases b <;> cases last <;> simp [hm]

theorem msg_at (m : RMsg) (i : Usize) {l : List Bytes} (h : ofMsg m = l) (hi : i.val < l.length) :
    m.index_usize i ⦃ v => bytesV v.deref.val = l[i.val] ⦄ := by
  subst h
  have : i.val < m.length := by simpa [ofMsg] using hi
  step as ⟨v, hv⟩
  simp [ofMsg, hv]

theorem enter_dead {T : serve.Tally} (h : T.ok = false) (x : Slice U8) :
    serve.enter T x ⦃ T' => T'.ok = false ⦄ := by
  unfold serve.enter
  rw [if_neg (by simp [h])]
  exact (WP.spec_ok _).2 h
end

/-- The action that gets the symbol at `x`. -/
def Asks {P : Params} (cf : omu.Conf) (k₀ x : P.F) (a : act.Act) : Prop :=
  ∃ m, if 1 < cf.kind.val then a = .Ask m ∧ ofMsg m = [encF x]
    else a = .Echo m ∧ ofMsg m = [encF (P.chi (k₀ + x))]

theorem ask_spec {cx P C} (h : Ctx.WF cx (P := P) C) (cf : omu.Conf) {k} {k₀ x : P.F} (hk : Fp.Rep P.p k k₀)
    (b : Slice U8) (hb : bytesV b.val = encF x) : omu.ask cf cx k b ⦃ Asks cf k₀ x ⦄ := by
  unfold omu.ask
  split
  · step with to_vec_gen core.clone.CloneU8 (fun _ => rfl) b as ⟨v, hv⟩
    step with one_spec as ⟨m, hm⟩
    exact ⟨m, by rw [if_pos (by scalar_tac), hm, hv, hb]; exact ⟨rfl, rfl⟩⟩
  · step with Reduce.symbol_spec h hk b hb as ⟨v, hv⟩
    step with one_spec as ⟨m, hm⟩
    exact ⟨m, by rw [if_neg (by scalar_tac), hm, hv]; exact ⟨rfl, rfl⟩⟩

variable {E : Env} {Ix} (cf : omu.Conf) {sv : omu.Server} {k : E.S.Pub} {k₀ : E.P.F}
  {k₁ : Fin E.P.e → E.P.F} {t : St E.S}

theorem on_hash_spec {X view} (I : E.ExtLink X view) (hs : E.StRep I.Ix sv.s k k₁ t) (m : RMsg) {b} (w)
    (hm : ofMsg m = [b]) :
    omu.step cf E.cx (.Ready sv) 1#u8 m w ⦃ ph a => ∃ s r, ph = .Ready { sv with s } ∧ a = .Return r ∧
      ofMsg r = [bytes (List.ofFn (𝒪 b))] ∧ E.StRep I.Ix s k k₁ (t.1, t.2.1, view b (𝒪 b) ++ t.2.2) ⦄ := by
  unfold omu.step omu.ready omu.on_hash params.HW
  simp only [if_true, alloc.vec.Vec.index_slice_index]
  step with msg_at m 0#usize hm (by simp) as ⟨v, hv⟩
  replace hv : bytesV v.deref.val = b := hv
  step with Hashing.new_spec as ⟨h0, e0⟩
  step with Hashing.absorb_spec _ _ v.deref e0 as ⟨h1, e1⟩
  step with Hashing.block_spec _ _ e1 as ⟨x, e2⟩
  replace e2 : blockV x = 𝒪 b := by rwa [hv] at e2
  step as ⟨s, hs'⟩
  step with words_to_bytes_spec' s (alloc.vec.Vec.new U8) (by simp [hs']; scalar_tac) as ⟨o, ho⟩
  step with hashed_spec I hs as ⟨s1, h1⟩
  step with one_spec as ⟨r, hr⟩
  refine ⟨_, _, rfl, rfl, ?_, by rwa [hv, e2] at h1⟩
  rw [hr, ho, hs', ← e2]
  exact congrArg (fun l => [bytes l]) (Array.val_to_slice x ▸ wordsV_block x)

/-- The data of a request whose symbols are being collected. -/
structure Mid (E : Env) (msg : RMsg) (sl : serve.Slots) (pts : RMsg) (tag : E.S.H.Tag) (rq : E.S.Request)
    (p) (xs : E.P.Slot → E.P.F) : Prop where
  msg : ofMsg msg = [tag.1.1, E.reqBytes rq]
  sl : SlotsRep (P := E.P) sl p
  pts : ofMsg pts = List.ofFn fun j => encF (xs j)

open Classical in
/-- The outcome of `asking` after `j` answers `a`. -/
def Asked (Ix : trie.Trie (alloc.vec.Vec U64) → E.S.cl.L → Prop) (cf : omu.Conf) (sv : omu.Server)
    (k : E.S.Pub) (k₀ : E.P.F) (k₁ : Fin E.P.e → E.P.F) (t : St E.S) (msg : RMsg) (sl : serve.Slots) (pts : RMsg)
    (tag : E.S.H.Tag) (rq : E.S.Request) (p : (E.P.Slot → E.P.F) × (E.P.Slot → E.P.F))
    (xs a : E.P.Slot → E.P.F) (j : ℕ) (ph : omu.Phase) (ac : act.Act) : Prop :=
  if h : j < E.P.nMain + E.P.nChk then ∃ ans j', ph = .Asking sv msg sl pts ans j' ∧ j'.val = j + 1 ∧
    bytesV ans.val = encTo a j ∧ Asks cf k₀ (xs ⟨j, h⟩) ac
  else ∃ s m r, ph = .Ready { sv with s } ∧ ac = .Return m ∧ ofMsg m = [E.C.encResponse E.N r] ∧
    (E.Z.lift (E.S.respondSym k.kid tag rq.ct fun j =>
      if p.1 j = 0 then E.P.chi (p.2 j) else E.P.chi (p.1 j) * a j)).val E.H = some r ∧
    E.StRep Ix s k k₁ (update t.1 tag.1.1 (t.1 tag.1.1 + 1),
      fun t' c => if t' = tag ∧ c = rq.ct then some p else t.2.1 t' c, t.2.2)

theorem asking_spec (hs : E.StRep Ix sv.s k k₁ t) (hk : Fp.Rep E.P.p sv.k0 k₀) {msg sl pts tag rq p xs}
    (hm : Mid E msg sl pts tag rq p xs) (hc : t.1 tag.1.1 < 2 ^ 64) (ans) (j : Usize) {a : E.P.Slot → E.P.F}
    (hj : j.val ≤ E.P.nMain + E.P.nChk) (ha : bytesV ans.val = encTo a j.val) :
    omu.asking cf E.cx sv msg sl pts ans j ⦃ ph ac =>
      Asked Ix cf sv k k₀ k₁ t msg sl pts tag rq p xs a j.val ph ac ⦄ := by
  have h := E.wf
  have hn := h.num.small
  have lp : pts.val.length = E.P.nMain + E.P.nChk := by simpa [ofMsg] using congrArg List.length hm.pts
  unfold omu.asking Asked
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hj' : j.val < E.P.nMain + E.P.nChk := by scalar_tac
    step with msg_at pts j hm.pts (by simpa using hj') as ⟨v, hv⟩
    step with ask_spec h cf hk v.deref (x := xs ⟨j.val, hj'⟩) (by simpa using hv) as ⟨ac, hac⟩
    step as ⟨j1, e1⟩
    rw [dif_pos hj']
    exact ⟨_, _, rfl, e1, ha, hac⟩
  · have hj' : j.val = E.P.nMain + E.P.nChk := by scalar_tac
    step with msg_at msg 0#usize hm.msg (by simp) as ⟨v, hv⟩
    step with msg_at msg 1#usize hm.msg (by simp) as ⟨v1, hv1⟩
    step with close_spec hs v.deref v1.deref ans.deref sl tag rq (a := a) (by simpa using hv) (by simpa using hv1)
      hm.sl (by rw [deref_val, ha, hj', encTo_all]) hc as ⟨s', y, r, e1, e2, e3⟩
    step with one_spec as ⟨m, e⟩
    rw [dif_neg (by omega)]
    exact ⟨_, _, r, rfl, rfl, by rw [e, e2], e1, e3⟩

theorem step_asking (hs : E.StRep Ix sv.s k k₁ t) (hk : Fp.Rep E.P.p sv.k0 k₀) {msg sl pts tag rq p xs}
    (hm : Mid E msg sl pts tag rq p xs) (hc : t.1 tag.1.1 < 2 ^ 64) (ans) (j : Usize) {a : E.P.Slot → E.P.F}
    {i} (hi : i < E.P.nMain + E.P.nChk) (hj : j.val = i + 1) (ha : bytesV ans.val = encTo a i) (o m w)
    (hr : ofMsg m = [encF (a ⟨i, hi⟩)]) :
    omu.step cf E.cx (.Asking sv msg sl pts ans j) o m w ⦃ ph ac =>
      Asked Ix cf sv k k₀ k₁ t msg sl pts tag rq p xs a (i + 1) ph ac ⦄ := by
  have hn := E.wf.num.small
  unfold omu.step params.HW
  simp only [alloc.vec.Vec.index_slice_index]
  step with msg_at m 0#usize hr (by simp) as ⟨v, hv⟩
  replace hv : bytesV v.deref.val = encF (a ⟨i, hi⟩) := by simpa using hv
  have l1 : ans.val.length = num(fpBytes) * i := by rw [← length_bytesV, ha, length_encTo _ hi.le]
  have l2 : v.deref.val.length = num(fpBytes) := by rw [← length_bytesV, hv, length_encF]
  step with extend8_spec ans v.deref (by scalar_tac) as ⟨a1, e1⟩
  rw [← hj]
  exact asking_spec cf hs hk hm hc a1 j (by omega) (by rw [e1, bytesV_append, ha, hv, hj, encTo_succ])

theorem step_eval {X view} (I : E.ExtLink X view) (wf : ∀ π, E.nz.wfCl π) (hs : E.StRep I.Ix sv.s k k₁ t)
    (hk : Fp.Rep E.P.p sv.k0 k₀) (m : RMsg) {info req} (w) (hm : ofMsg m = [info, req])
    (hc : t.1 info < 2 ^ 64) :
    omu.step cf E.cx (.Ready sv) 2#u8 m w ⦃ ph ac =>
      (ph = .Ready sv ∧ (∃ r, ac = .Return r ∧ ofMsg r = []) ∧ ∀ (tag : E.S.H.Tag) (rq : E.S.Request),
        info = tag.1.1 → req = E.reqBytes rq → ¬ E.Accepts ⟨k.kid, k.full⟩ tag rq) ∨
      ∃ sl pts tag rq h p, info = tag.1.1 ∧ req = E.reqBytes rq ∧ Opened X k t tag rq h p ∧
        Mid E m sl pts tag rq p (fun j => p.2 j / p.1 j + h ⬝ᵥ k₁) ∧ ∀ a,
        Asked I.Ix cf sv k k₀ k₁ t m sl pts tag rq p (fun j => p.2 j / p.1 j + h ⬝ᵥ k₁) a 0 ph ac ⦄ := by
  unfold omu.step omu.ready omu.on_eval params.HW
  simp only [alloc.vec.Vec.index_slice_index]
  rw [if_neg (by decide), if_pos trivial]
  step with msg_at m 0#usize hm (by simp) as ⟨v, hv⟩
  step with msg_at m 1#usize hm (by simp) as ⟨v1, hv1⟩
  replace hv : bytesV v.deref.val = info := by simpa using hv
  replace hv1 : bytesV v1.deref.val = req := by simpa using hv1
  step with open_spec I hs as ⟨o, ho⟩
  rw [hv, hv1] at ho
  rcases o with _ | ⟨sl, pts⟩
  · exact (WP.spec_ok _).2 (.inl ⟨rfl, ⟨_, rfl, rfl⟩, fun tag rq a b => ho tag rq a (wf _) b⟩)
  obtain ⟨tag, rq, h, p, e1, e2, h1, h2, h3⟩ := ho
  have hM : Mid E m sl pts tag rq p _ := ⟨e1 ▸ e2 ▸ hm, h2, h3⟩
  have all := fun a => asking_spec cf hs hk hM (e1 ▸ hc) (alloc.vec.Vec.new U8) 0#usize (a := a) (by simp) rfl
  obtain ⟨⟨ph, ac⟩, e, -⟩ := WP.spec_imp_exists (all 0)
  rw [e] at all
  refine (congrArg (WP.spec · _) e).mpr ?_
  exact (WP.spec_ok _).2 (.inr ⟨sl, pts, tag, rq, h, p, e1, e2, h1, hM, fun a => (WP.spec_ok (ph, ac)).1 (all a)⟩)

variable {β : Bridge Bytes Block E.Z.Q E.Z.R} (hH : E.H = β.typedFn 𝒪) (G : E.P.F → E.P.F)

/-- The outcome of `test` when the verdict is `b`. -/
def Tested (E : Env) (cf : omu.Conf) (sv : omu.Server) (k₀ : E.P.F) (G : E.P.F → E.P.F) (last b : Bool)
    (ph : omu.Phase) (ac : act.Act) : Prop :=
  (b = false ∧ ∃ m, ph = .Ready { sv with right := sv.right && !last } ∧ ac = .Return m ∧ ofMsg m = []) ∨
  ∃ info input out x, ph = .Judging sv info input out last ∧ Asks cf k₀ x ac ∧
    (info.val.length < 65535 ∧ input.val.length < 65535) ∧
    ∀ ans : Slice U8, bytesV ans.val = encF (G x) →
      serve.judge E.cx sv.s info.deref input.deref ans out ⦃ b' => b' = b ⦄

include hH in
theorem test_spec (hs : E.StRep Ix sv.s k k₁ t) (hk : Fp.Rep E.P.p sv.k0 k₀) (info) (input out : Slice U8)
    {d : Digest} (hd : bytesV out.val = encD d) (last) :
    omu.test cf E.cx sv info input out last ⦃ ph ac => Tested E cf sv k₀ G last
      (checkVal β (shifted G k₁) E.codec 𝒪 k.kid (bytesV info.val) (bytesV input.val) d) ph ac ⦄ := by
  unfold omu.test
  step with bytes_to_words_spec' as ⟨o, _, ho⟩
  obtain ⟨w, rfl, hw⟩ := ho _ hd
  have lw : w.val.length = num(digestWords) := by simpa [wordsV] using congrArg List.length hw
  obtain ⟨a1, ea, ha⟩ := WP.spec_imp_exists (digest_at_spec w.deref (by simp [lw]))
  rw [deref_val, hw, List.take_of_length_le (by simp)] at ha
  obtain rfl : digestV a1 = d := List.ofFn_injective ha
  dsimp only
  step with check_val hH G hs info.deref input a1 as ⟨o1, h1⟩
  rw [deref_val] at h1
  cases o1 with
  | none =>
    apply WP.spec_mono (judged_spec sv false last)
    rintro ⟨ph, ac⟩ ⟨m, e1, e2, e3⟩
    exact .inl ⟨h1, m, by simpa using e1, e2, e3⟩
  | some pt =>
    obtain ⟨l1, l2, x, hx, hj⟩ := h1
    dsimp only
    step with ask_spec E.wf cf hk pt.deref (by rwa [deref_val]) as ⟨ac, hac⟩
    step with to_vec_gen core.clone.CloneU8 (fun _ => rfl) input as ⟨v, hv⟩
    rw [ea]
    have : v.deref = input := Slice.ext _ _ (by rw [deref_val, hv])
    rw [bind_tc_ok, WP.spec_ok]
    exact (.inr ⟨info, v, a1, x, rfl, hac, ⟨l1, hv ▸ l2⟩, this ▸ hj⟩)

include hH in
theorem step_check (hs : E.StRep Ix sv.s k k₁ t) (hk : Fp.Rep E.P.p sv.k0 k₀) (m : RMsg) {info input}
    {d : Digest} (w) (hm : ofMsg m = [info, input, encD d]) :
    omu.step cf E.cx (.Ready sv) 3#u8 m w ⦃ ph ac => Tested E cf sv k₀ G false
      (checkVal β (shifted G k₁) E.codec 𝒪 k.kid info input d) ph ac ⦄ := by
  unfold omu.step omu.ready params.HW
  simp only [alloc.vec.Vec.index_slice_index]
  rw [if_neg (by decide), if_neg (by decide), if_pos trivial]
  step with msg_at m 0#usize hm (by simp) as ⟨v, hv⟩
  rw [clone_u8, bind_tc_ok]
  step with msg_at m 1#usize hm (by simp) as ⟨v1, hv1⟩
  step with msg_at m 2#usize hm (by simp) as ⟨v2, hv2⟩
  have := test_spec cf hH G hs hk v v1.deref v2.deref hv2 false
  rwa [← deref_val v, hv, hv1] at this

/-- The step that takes the answer, on which `judge` returns `b`. -/
theorem step_judging {cx} {info input : alloc.vec.Vec U8} {out last y b} (o m w) (hm : ofMsg m = [y])
    (hj : ∀ ans : Slice U8, bytesV ans.val = y →
      serve.judge cx sv.s info.deref input.deref ans out ⦃ b' => b' = b ⦄) :
    omu.step cf cx (.Judging sv info input out last) o m w ⦃ ph ac => ∃ r,
      ph = .Ready { sv with right := sv.right && (b || !last) } ∧ ac = .Return r ∧ ofMsg r = yes b ⦄ := by
  unfold omu.step params.HW
  simp only [alloc.vec.Vec.index_slice_index]
  step with msg_at m 0#usize hm (by simp) as ⟨v, hv⟩
  step with hj v.deref hv as ⟨b', e⟩
  subst e
  exact judged_spec sv _ last

theorem step_tag (hs : E.StRep Ix sv.s k k₁ t) (m : RMsg) {info} (w) (hm : ofMsg m = [info])
    (hc : t.1 info < 2 ^ 64) :
    omu.step cf E.cx (.Ready sv) 4#u8 m w ⦃ ph ac => ∃ tag count r,
      ph = .Ready { sv with tag, count, right := true } ∧ ac = .Return r ∧ ofMsg r = [] ∧
      bytesV tag.val = info ∧
      if info.length < 65535 then TallyRep count (t.1 info * E.P.nMain + 1) [] else count.ok = false ⦄ := by
  unfold omu.step omu.ready params.HW
  simp only [alloc.vec.Vec.index_slice_index]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial]
  step with msg_at m 0#usize hm (by simp) as ⟨v, hv⟩
  replace hv : bytesV v.deref.val = info := hv
  step with tally_spec hs v.deref (hv ▸ hc) as ⟨T, hT⟩
  rw [clone_u8, bind_tc_ok, WP.spec_ok]
  rw [← length_bytesV, hv] at hT
  exact ⟨_, _, _, rfl, rfl, rfl, deref_val v ▸ hv, hT⟩

theorem step_pair_dead {cx} (h : sv.count.ok = false) (m : RMsg) {x y} (w) (hm : ofMsg m = [x, y]) :
    omu.step cf cx (.Ready sv) 5#u8 m w ⦃ ph ac => ∃ count r,
      ph = .Ready { sv with count } ∧ ac = .Return r ∧ ofMsg r = [] ∧ count.ok = false ⦄ := by
  unfold omu.step omu.ready omu.on_pair params.HW
  simp only [alloc.vec.Vec.index_slice_index]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial]
  step with msg_at m 0#usize hm (by simp) as ⟨v, hv⟩
  step with enter_dead h as ⟨T, hT⟩
  rw [clone_u8, bind_tc_ok, if_neg (by simp [hT]), WP.spec_ok]
  exact ⟨_, _, rfl, rfl, rfl, hT⟩

include hH in
open Classical in
theorem step_pair (hs : E.StRep Ix sv.s k k₁ t) (hk : Fp.Rep E.P.p sv.k0 k₀) {n done}
    (hT : TallyRep sv.count n done) (m : RMsg) {x} {d : Digest} (w) (hm : ofMsg m = [x, encD d]) :
    omu.step cf E.cx (.Ready sv) 5#u8 m w ⦃ ph ac => ∃ count,
      if done.length < n ∧ x.length < 65535 ∧ x ∉ done then TallyRep count n (x :: done) ∧
        Tested E cf { sv with count } k₀ G true
          (checkVal β (shifted G k₁) E.codec 𝒪 k.kid (bytesV sv.tag.val) x d) ph ac
      else ∃ r, ph = .Ready { sv with count } ∧ ac = .Return r ∧ ofMsg r = [] ∧ count.ok = false ⦄ := by
  unfold omu.step omu.ready omu.on_pair params.HW
  simp only [alloc.vec.Vec.index_slice_index]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial]
  step with msg_at m 0#usize hm (by simp) as ⟨v, hv⟩
  replace hv : bytesV v.deref.val = x := hv
  step with enter_spec hT as ⟨T, h1⟩
  rw [← length_bytesV, hv] at h1
  rw [clone_u8, bind_tc_ok]
  split_ifs at h1 with c
  · rw [if_pos h1.ok]
    step with msg_at m 1#usize hm (by simp) as ⟨v1, hv1⟩
    apply WP.spec_mono (test_spec (sv := { sv with count := T }) cf hH G hs hk sv.tag v.deref v1.deref hv1 true)
    rintro ⟨ph, ac⟩ h2
    exact ⟨T, by rw [if_pos c]; exact ⟨h1, hv ▸ h2⟩⟩
  · rw [if_neg (by simp [h1]), WP.spec_ok]
    exact ⟨T, by rw [if_neg c]; exact ⟨_, rfl, rfl, rfl, h1⟩⟩

theorem step_end {cx} (m w) :
    omu.step cf cx (.Ready sv) 6#u8 m w ⦃ ph ac => ∃ r, ph = .Ready sv ∧ ac = .Return r ∧
      ofMsg r = yes (sv.count.ok && decide (sv.count.left.val = 0) && sv.right) ⦄ := by
  unfold omu.step omu.ready params.HW
  dsimp only
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  step with full_spec as ⟨b, hb⟩
  rw [← hb]
  cases b
  · obtain ⟨a, e, r, rfl, hr⟩ := WP.spec_imp_exists (verdict_spec false)
    simp [e, hr]
  · obtain ⟨a, e, r, rfl, hr⟩ := WP.spec_imp_exists (verdict_spec sv.right)
    simp [e, hr]

end Sylvanite.Impl
