import Sylvanite.Proof.Impl.ReduceForgerHand
import Sylvanite.Proof.Impl.ReduceDummySized
import Sylvanite.Proof.Impl.ReduceForger
/-! The step bounds of forger.rs, from those of the steps that depend on the suite. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger
open Final Cost Leak Leak.Bound Trie Table

/-- A step that returns has at most `σ` events and hashes at most `h` strings of `b` bytes in all. -/
def Takes (cx : params_ctx.Ctx) (u : U128) (O : Bytes → Block) (s : forger.ForgerPhase) (op : U8) (x : RMsg)
    (w : alloc.vec.Vec U64) (σ h b : ℕ) : Prop :=
  ∀ r, @forger.step (Hasher.oracle O) cx u s op x w = .ok r →
    let t := @Of.sylvanite_reduce.forger.step.tr (Hasher.oracle O) oracleTr cx u s op x w
    t.length ≤ σ ∧ (asked t).length ≤ h ∧ ((asked t).map List.length).sum ≤ b

theorem Takes.of {cx u O s op x w P c σ h b} (k : @B Wt.steps _ (@forger.step (Hasher.oracle O) cx u s op x w)
    (@Of.sylvanite_reduce.forger.step.tr (Hasher.oracle O) oracleTr cx u s op x w) P c)
    (e : c.s ≤ σ ∧ c.h ≤ h ∧ c.b ≤ b) : Takes cx u O s op x w σ h b := fun _ r =>
  have := (k.within r).2
  ⟨this.steps.trans e.1, this.calls.trans e.2.1, this.bytes.trans e.2.2⟩

abbrev Fields (m : RMsg) (l : ℕ) : Prop := All (fun v => v.val.length ≤ l) m.val
abbrev Values (t : trie.Trie (alloc.vec.Vec U8)) (l : ℕ) : Prop := All (fun v => v.val.length ≤ l) (vals t)

/-- The steps that depend on the suite. -/
structure Heavy {cx : params_ctx.Ctx} (Z : Sizes cx) : Prop where
  evaluated : ∀ u O s m op x w l, Fields m l → Takes cx u O (.Evaluated s m) op x w (5273 * l + 2 ^ 26) 0 0
  tested : ∀ u O s m op x (w : alloc.vec.Vec U64) l, Fields m l → Values s.fun.table num(digestBytes) → w.val.length ≤ num(digestWords) →
    Takes cx u O (.Tested s m) op x w (5273 * l + 2 ^ 28) (2 ^ 7) (2 ^ 23)
  ready5 : ∀ u O s (x : RMsg) w l, x.val.length ≤ 3 → Fields x l → Values s.cl.replies 1048576 →
    Takes cx u O (.Ready s) 5#u8 x w (5273 * l + 2 ^ 33) (2 ^ 23) (l + 2 ^ 29)
  ready6 : ∀ u O s x w l, Fields x l → Takes cx u O (.Ready s) 6#u8 x w (5273 * l + 2 ^ 28) (2 ^ 7) (2 ^ 23)
  ready8 : ∀ u O s (x : RMsg) w l, Fields x l →
    Takes cx u O (.Ready s) 8#u8 x w (195 * l + 7 * x.val.length + 2 ^ 33) (2 ^ 23) (2 ^ 29)
  ready9 : ∀ u O s (x : RMsg) w l, Fields x l →
    Takes cx u O (.Ready s) 9#u8 x w (195 * l + 7 * x.val.length + 2 ^ 33) (2 ^ 23) (2 ^ 29)
  made : ∀ u O s m whole key a (r : alloc.vec.Vec U8) y op x w l, Fields m l → Z.PK key →
    r.val.length ≤ 16777216 → Z.PD y →
    Takes cx u O (.Made s m whole key a r y) op x w (5273 * l + 2 ^ 36) (2 ^ 18) (l + 2 ^ 25)
  picking : ∀ u O s m ans y op x w, Takes cx u O (.Picking s m ans y) op x w (2 ^ 20) (2 ^ 5) (2 ^ 11)
  opening : ∀ u O s m op x w, Takes cx u O (.Opening s m) op x w (2 ^ 20) (2 ^ 5) (2 ^ 11)
  closing : ∀ u O s m (ans : RMsg) y src op x w, ans.val.length ≤ 4 → Z.PD y → Z.PS src →
    Takes cx u O (.Closing s m ans y src) op x w (2 ^ 37) (2 ^ 6) (2 ^ 22)
  finishing : ∀ u O (s : forger.St) m src op x w l, Fields m l →
    All (fun o => ∀ y, o = some y → Z.PD y) (vals s.cl.sessions) → Z.PS src →
    Takes cx u O (.Finishing s m src) op x w (5273 * l + 2 ^ 37) (2 ^ 6) (2 ^ 22)
  blind : ∀ O key (info : Slice U8) tw, Z.PK key → info.val.length ≤ 65535 → Z.PT tw →
    @B Wt.steps _ (@dummy.blind (Hasher.oracle O) cx key info tw)
      (@Of.sylvanite_reduce.dummy.blind.tr (Hasher.oracle O) oracleTr cx key info tw) (fun _ => True)
      ⟨2 ^ 40, 2 ^ 23, 2 ^ 33, 2 ^ 39⟩

/-- The numbers, common to all suites. -/
def nums : Nums where
  s | 0 => 2 ^ 36 | 1 => 2 ^ 15 | 2 => 2 ^ 29 | 5 | 8 | 9 => 2 ^ 33 | 6 | 16 => 2 ^ 28 | 12 => 2 ^ 18
    | 14 => 2 ^ 26 | 17 => 2 ^ 40 + 2 ^ 7 | 18 => 2 ^ 36 | 20 | 23 => 2 ^ 37 | 19 | 22 => 2 ^ 20 | 21 => 2 ^ 17
    | 24 => 2 ^ 25 | 25 => 2 ^ 24 | 255 => 2 ^ 19 | _ => 2 ^ 14
  h | 1 => 1 | 5 | 8 | 9 => 2 ^ 23 | 6 | 16 => 2 ^ 7 | 17 => 2 ^ 33 | 18 => 2 ^ 18 | 19 | 22 => 2 ^ 5
    | 20 | 23 => 2 ^ 6 | _ => 0
  b | 5 | 8 | 9 => 2 ^ 29 | 6 | 16 => 2 ^ 23 | 17 => 2 ^ 39 | 18 => 2 ^ 25 | 19 | 22 => 2 ^ 11
    | 20 | 23 => 2 ^ 22 | _ => 0
  per := 5273

section
variable [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) {cx : params_ctx.Ctx} (u : U128) (w : alloc.vec.Vec U64)
include hb

theorem trying_b (s) (m : RMsg) (whole key tw a op x) {c} (h : ∀ v : alloc.vec.Vec U8, m.val[1]? = some v →
      B (dummy.blind cx key v.deref tw) (Of.sylvanite_reduce.dummy.blind.tr d cx key v.deref tw) (fun _ => True) c) :
    B (forger.step cx u (.Trying s m whole key tw a) op x w)
      (Of.sylvanite_reduce.forger.step.tr d cx u (.Trying s m whole key tw a) op x w) (fun _ => True)
      (c.add ⟨2 ^ 7, 2 ^ 7, 0, 0⟩) := by
  unfold forger.step Of.sylvanite_reduce.forger.step.tr
  refine (B.arm 9 (B.call (c := c.add ⟨100, 128, 0, 0⟩) ?_)).cost
    (by simp only [Cost.Le, Cost.add, one, Nat.max]; omega)
  unfold forger.trying Of.sylvanite_reduce.forger.trying.tr
  refine (B.bind (B.ofV (P := fun v => m.val[1]? = some v) (fun v e => ?_) (W.see _)) fun v hv =>
    B.bind (h v hv).call (d := ⟨90, 128, 0, 0⟩) ?_).cost (by simp only [Cost.Le, Cost.add, one, Nat.max]; omega)
  · simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at e
    split at e
    · exact absurd e fail_not_ok
    · cases Result.ok_injective e; assumption
  rintro (_ | ⟨req, y⟩) -
  · exact (B.arm 0 (B.bind (B.any _ W.op) fun i _ => B.bind (B.any _ W.op) fun _ _ =>
      B.ite (fun _ => B.arm 0 (B.any _ W.op)) fun _ => B.arm 1 (B.bind (Bounds.Forger.leak2 d hb i).call fun v _ =>
        B.bind (Bounds.Forger.reply d hb v).call fun v2 _ => (Bounds.Forger.unstarted d hb s whole v2).call))).cost
      (by simp only [Cost.Le, Cost.add, Cost.max, one, Nat.max]; omega)
  · exact (B.arm 1 (B.bind (B.any _ W.op) fun _ _ => B.any _ W.op)).cost
      (by simp only [Cost.Le, Cost.add, one, Nat.max]; omega)

theorem plain1_b (ks bk cl fn) (x : RMsg) {l} (hx : Fields x l) (hn : Values ks.names 16)
    (hp : ∀ b, books.parse cx b ⦃ o => ∀ x ∈ o, x.2.1.length + x.2.2.length ≤ b.length ⦄) :
    B (forger.step cx u (.Ready ⟨ks, bk, cl, fn, none⟩) 1#u8 x w)
      (Of.sylvanite_reduce.forger.step.tr d cx u (.Ready ⟨ks, bk, cl, fn, none⟩) 1#u8 x w) (fun _ => True)
      ⟨142 * l + 2 ^ 15, 8 * l + 2 ^ 10, 1, l⟩ := by
  unfold forger.step Of.sylvanite_reduce.forger.step.tr
  dsimp only
  unfold forger.ready Of.sylvanite_reduce.forger.ready.tr
  dsimp only
  unfold forger.call Of.sylvanite_reduce.forger.call.tr params.HW
  rw [if_pos rfl, if_pos rfl]
  refine (B.arm 2 (B.call (B.arm 0 (B.call (B.arm 0 (B.bind (B.ofV (LV.alloc.vec.Vec.index.usize _ hx) (W.see _))
    (d := ⟨142 * l + 2 ^ 14 + 2, 8 * l + 2 ^ 10, 1, l⟩) fun v hv =>
    (on_hash_b d hb cx _ v.deref hn (hp _)).call.cost ?_)))))).cost ?_
  all_goals simp only [Cost.Le, Cost.add, one, Nat.max, dval] at *; omega

theorem plain2_b (ks bk cl fn) (x : RMsg) {l} (hx : Fields x l)
    (hn : All (fun v => size (ofMsg v) ≤ 2 ^ 26) (vals ks.made)) :
    B (forger.step cx u (.Ready ⟨ks, bk, cl, fn, none⟩) 2#u8 x w)
      (Of.sylvanite_reduce.forger.step.tr d cx u (.Ready ⟨ks, bk, cl, fn, none⟩) 2#u8 x w) (fun _ => True)
      ⟨1394 * l + 2 ^ 29, 2 * l + 2 ^ 31, 0, 0⟩ := by
  unfold forger.step Of.sylvanite_reduce.forger.step.tr
  dsimp only
  unfold forger.ready Of.sylvanite_reduce.forger.ready.tr
  dsimp only
  unfold forger.call Of.sylvanite_reduce.forger.call.tr params.HW
  rw [if_neg (by decide), if_pos rfl, if_neg (by decide), if_pos rfl]
  exact (B.arm 2 (B.call (B.arm 0 (B.call (B.arm 1 (B.arm 0 (on_key_b d hb _ x hx hn).call)))))).cost
    (by simp only [Cost.Le, Cost.add, one, Nat.max]; omega)
end

variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {Z : Sizes cx} {u : U128}

theorem fields_of {m : RMsg} {l} (h : ∀ b ∈ ofMsg m, b.length ≤ l) : Fields m l := fun v hv => by
  simpa using h _ (List.mem_map_of_mem hv)

theorem len_msg (m : RMsg) : (ofMsg m).length = m.val.length := List.length_map _

theorem IsCall.fields {op m} (h : IsCall op m) : ∀ b ∈ ofMsg m, b.length < 2 ^ 30 := by
  obtain ⟨q, hq, e⟩ := h
  rw [← show ((srvCodec false).enc q).2 = ofMsg m from congrArg Prod.snd e]
  rcases q with b | q
  · exact List.forall_mem_singleton.2 hq
  · exact hq.2.1

/-- `l` bounds the strings of the call. -/
def Room (l : ℕ) (x : RMsg) : forger.ForgerPhase → Prop
  | .Ready _ => Fields x l ∧ 7 * x.val.length ≤ 5000 * l
  | .Patch _ k _ => k.val.length ≤ l
  | .Checked _ m | .Evaluated _ m | .Valued _ m | .Tested _ m | .Made _ m .. | .Outs _ m ..
  | .Finishing _ m _ => Fields m l
  | _ => True

theorem brief {m} (h : Found m) (h' : Brief m) : m.val.length ≤ 5 ∧ Fields m 65535 := by
  obtain ⟨i, t, x, y, v, e, h1, -, -, h2, h3⟩ := h
  simp only [Brief, e, List.getD_cons_succ, List.getD_cons_zero] at h'
  exact ⟨by rw [← len_msg, e]; exact le_rfl, fields_of (by simp only [e, List.forall_mem_cons]; simp; omega)⟩

theorem bare {m} (h : Bare m) : m.val.length ≤ 4 := by
  obtain ⟨r, h1, h2⟩ := h
  rw [← len_msg, h2]; simp [Reply.enc, h1]

theorem takes (hv : Heavy Z) {c s op x w l} (O) (wf : Wf (K.refine Z) u c s) (hi : In op x w s)
    (hl : Room l x s) (h17 : kind op s ≠ 17) : Takes cx u O s op x w (nums.s (kind op s) + 5273 * l) (nums.h (kind op s))
      (nums.b (kind op s) + if kind op s = 1 ∨ kind op s = 5 ∨ kind op s = 18 then l else 0) := by
  have up : ∀ {s op σ h b σ' h' b'}, Takes cx u O s op x w σ h b → σ ≤ σ' ∧ h ≤ h' ∧ b ≤ b' →
      Takes cx u O s op x w σ' h' b' := fun k e r a =>
    ⟨(k r a).1.trans e.1, (k r a).2.1.trans e.2.1, (k r a).2.2.trans e.2.2⟩
  have tb : ∀ {t}, StWf (K.refine Z) c t → Values t.fun.table num(digestBytes) := fun h =>
    all_vals h.ok.2.2.2.2.2.1 fun b v e => (h.table b v e).le
  letI := Wt.steps
  letI := Hasher.oracle O
  have hb := HB.oracle O
  let s₀ : forger.St := ⟨⟨.Empty, .Empty, u, .Empty, .Empty⟩, ⟨.Empty, .Empty, .Empty⟩, ⟨u, .Empty, .Empty⟩,
    ⟨.Empty, .Empty, .Empty, .Empty⟩, none⟩
  cases s with
  | Ready t =>
    obtain ⟨ks, bk, cl, fn, fg⟩ := t
    rcases hi with ⟨q, hq, e⟩ | rfl
    · obtain ⟨rfl, e2⟩ : ((srvCodec false).enc q).1 = op ∧ ((srvCodec false).enc q).2 = ofMsg x := Prod.ext_iff.1 e
      have one : ∀ {i}, [num i] = ofMsg x → x.val.length ≤ 1 ∧ Fields x 16 := fun e =>
        ⟨by rw [← len_msg, ← e]; exact le_rfl, fields_of (by simp [← e])⟩
      have k2 : Takes cx u O (.Ready ⟨ks, bk, cl, fn, fg⟩) 2#u8 x w (2 ^ 29 + 5273 * l) 0 0 := by
        cases fg with
        | none =>
          exact .of (plain2_b _ hb u w _ _ _ _ x hl.1 (all_vals wf.keys.ok.1 fun b v e =>
            (wf.keys.made b v e).2.2.2)) (by dsimp only; omega)
        | some f =>
          exact .of (Bounds.Forger.forged2 _ hb cx u (⟨ks, bk, cl, fn, none⟩) _ _ _ _ f 0#u8 x w l) (by dsimp only; omega)
      have := hl.2
      rcases q with b | (_ | _) | i | i | ⟨i, t, r⟩ | _ | _ | _ | _ | _
      · cases fg with
        | none =>
          exact .of (plain1_b _ hb u w _ _ _ _ x hl.1 (all_vals wf.keys.ok.2.1 fun b v e =>
            (wf.keys.names b v e).le) fun b => WP.spec_mono (K.parse b) fun _ h => h.2)
            (by simp [kind, nums, srvCodec, srvMsg]; omega)
        | some f =>
          exact .of (Bounds.Forger.forged1 _ hb cx u s₀ _ _ _ _ f 0#u8 x w l hl.1)
            (by simp [kind, nums, srvCodec, srvMsg]; omega)
      · exact up k2 (by simp [kind, nums, srvCodec, srvMsg])
      · exact up k2 (by simp [kind, nums, srvCodec, srvMsg])
      · exact .of (Bounds.Forger.ready3 _ hb cx u _ 0#u8 x w l (one e2).1 (one e2).2)
          (by simp [kind, nums, srvCodec, srvMsg]; omega)
      · exact .of (Bounds.Forger.ready4 _ hb cx u _ 0#u8 x w l (one e2).1 (one e2).2)
          (by simp [kind, nums, srvCodec, srvMsg]; omega)
      · exact up (hv.ready5 u O _ x w l (by rw [← len_msg, ← e2]; exact le_rfl) hl.1
          (all_vals wf.ok.2.2.2.2.1 fun b v e => (wf.replies b v e).le))
          (by simp [kind, nums, srvCodec, srvMsg]; omega)
      · exact up (hv.ready6 u O _ x w l hl.1) (by simp [kind, nums, srvCodec, srvMsg]; omega)
      · exact .of (Bounds.Forger.ready7 _ hb cx u _ 0#u8 x w l)
          (by simp [kind, nums, srvCodec, srvMsg]; omega)
      · exact up (hv.ready8 u O _ x w l hl.1) (by simp [kind, nums, srvCodec, srvMsg]; omega)
      · exact up (hv.ready9 u O _ x w l hl.1) (by simp [kind, nums, srvCodec, srvMsg]; omega)
      · exact .of (Bounds.Forger.ready10 _ hb cx u _ 0#u8 x w l hl.1)
          (by simp [kind, nums, srvCodec, srvMsg]; omega)
    · cases fg with
      | none =>
        exact .of (Bounds.Forger.plain255 _ hb cx u s₀ _ _ _ _ 0#u8 x w l)
          (by simp [kind, nums, srvCodec, srvMsg]; omega)
      | some f =>
        exact .of (Bounds.Forger.forged255 _ hb cx u s₀ _ _ _ _ f 0#u8 x w l
          (brief (wf.forgery f rfl).1 (wf.forgery f rfl).2))
          (by simp [kind, nums, srvCodec, srvMsg]; omega)
  | Trying =>
    exact absurd rfl h17
  | Fresh =>
    exact .of (Bounds.Forger.fresh _ hb cx u s₀ op x w l) (by simp [kind, nums]; omega)
  | Making k n =>
    exact .of (Bounds.Forger.making _ hb cx u s₀ k n op x w l
      ((all_size x).mono fun _ h => h.trans (hi.2.2.2.trans (by norm_num)))) (by simp [kind, nums]; omega)
  | Relay t =>
    exact .of (Bounds.Forger.relay _ hb cx u t op x w l) (by simp [kind, nums]; omega)
  | Checked t m =>
    exact .of (Bounds.Forger.checked _ hb cx u t m op x w l hl) (by simp [kind, nums]; omega)
  | Patch t k v =>
    have : k.val.length ≤ l := hl
    exact .of (Bounds.Forger.patch _ hb cx u t k v op x w l (tb wf.1) wf.2.1.le hi.le) (by simp [kind, nums]; omega)
  | Valued t m =>
    exact .of (Bounds.Forger.valued _ hb cx u t m op x w l hl (tb wf.1) hi.le) (by simp [kind, nums]; omega)
  | Outs t m ans ys j =>
    obtain ⟨h1, -, h2, -, h3, h4, h5, h6⟩ := wf
    exact .of (Bounds.Forger.outs _ hb cx u t m ans ys j op x w l hl (tb h1) hi.le (h5.trans (h4.le.trans h2))
      (fun y hy => (h6 y hy).le) (bare h3)) (by simp [kind, nums]; omega)
  | Last t m =>
    exact .of (Bounds.Forger.last _ hb cx u t m op x w l (brief wf.2.1 wf.2.2)) (by simp [kind, nums]; omega)
  | Rest t p n =>
    refine .of (Bounds.Forger.rest _ hb cx u t p n op x w l wf.2.le (all_vals wf.1.ok.2.2.2.2.2.2.2.2 fun b v e => ?_))
      (by simp [kind, nums]; omega)
    obtain ⟨y, z, e, h1, h2⟩ := wf.1.found b v e
    exact ⟨by rw [← len_msg, e]; simp, fields_of (by simp only [e, List.forall_mem_cons]; simp; omega)⟩
  | Evaluated t m =>
    exact up (hv.evaluated u O t m op x w l hl) (by simp [kind, nums]; omega)
  | Tested t m =>
    exact up (hv.tested u O t m op x w l hl (tb wf.1) hi.le) (by simp [kind, nums]; omega)
  | Made t m whole key a r y =>
    obtain ⟨-, -, -, ⟨_, h1⟩, -, h2, _, h3⟩ := wf
    exact up (hv.made u O t m whole key a r y op x w l hl h1.2 h2.le h3.2) (by simp [kind, nums]; omega)
  | Picking t m ans y =>
    exact up (hv.picking u O t m ans y op x w) (by simp [kind, nums])
  | Opening t m =>
    exact up (hv.opening u O t m op x w) (by simp [kind, nums])
  | Closing t m ans y src =>
    obtain ⟨-, -, -, -, h1, ⟨_, h2⟩, _, h3⟩ := wf
    exact up (hv.closing u O t m ans y src op x w (bare h1) h2.2 h3.2) (by simp [kind, nums])
  | Finishing t m src =>
    obtain ⟨h1, -, _, h2⟩ := wf
    exact up (hv.finishing u O t m src op x w l hl (all_vals h1.ok.2.2.2.1 fun b v e y ey =>
      (h1.sessions b y (ey ▸ e)).choose_spec.2) h2.2) (by simp [kind, nums]; omega)

theorem length_le_size (m : List Bytes) : m.length ≤ size m := by
  simpa [size] using List.sum_le_sum (l := m) (f := fun _ => 1) (g := (·.length + 1)) (by simp)

theorem le_total {l : List Bytes} {b} (h : b ∈ l) : b.length ≤ (l.map List.length).sum :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)

/-- **Step bounds** for a client code whose values have the sizes `Z`. -/
theorem stepBounds (hv : Heavy Z) : StepBounds (K.refine Z) u nums := by
  refine ⟨fun k => by unfold nums Env.fuel; dsimp only; split <;> norm_num, fun c s op x w O hc wf hi => ?_⟩
  obtain ⟨r, e, -⟩ := WP.spec_imp_exists (keeps s op c x w O hc wf hi)
  by_cases h17 : kind op s = 17
  · have : ∃ t m whole key tw a, s = .Trying t m whole key tw a := by
      cases s <;> simp only [kind] at h17 <;> first | omega | exact ⟨_, _, _, _, _, _, rfl⟩ | skip
      rcases hi with ⟨q, -, e⟩ | rfl
      · obtain rfl : ((srvCodec false).enc q).1 = op := congrArg Prod.fst e
        rcases q with b | (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [srvCodec, srvMsg] at h17
      · simp at h17
    obtain ⟨t, m, whole, key, tw, a, rfl⟩ := this
    obtain ⟨-, -, -, ⟨_, h1⟩, ⟨_, h2⟩, -⟩ := wf
    have := ((@trying_b Wt.steps (Hasher.oracle O) _ (HB.oracle O) cx u w t m whole key tw a op x _ fun v hv' =>
      hv.blind O key v.deref tw h1.2 (by
        have := h2.2.2
        simp only [ofMsg, List.getD_eq_getElem?_getD, List.getElem?_map, hv', Option.map_some,
          Option.getD_some, len_bytesV] at this
        rwa [dval]) h2.2.1).within e).2
    exact ⟨this.steps.trans (by simp [kind, nums, Cost.add]), this.calls.trans (by simp [kind, nums, Cost.add]),
      this.bytes.trans (by simp [kind, nums, Cost.add]),
      fun b h => (this.each b h).trans_lt (by simp only [Cost.add, Nat.max]; omega)⟩
  have ld : Room (load x s true) x s := by
    cases s <;> first | trivial | exact all_size _ | exact le_rfl | skip
    have := length_le_size (ofMsg x)
    exact ⟨all_size x, by rw [len_msg] at this; simp only [load, if_true]; omega⟩
  obtain ⟨a1, a2, a3⟩ := takes hv O wf hi ld h17 r e
  have nb : nums.b (kind op s) ≤ 2 ^ 29 := by
    generalize kind op s = k at h17
    unfold nums; dsimp only; split <;> first | omega | norm_num
  refine ⟨a1, a2, a3.trans (Nat.add_le_add_left ?_ _), fun b h => ?_⟩
  · split
    · rename_i h
      rw [if_neg (by cases s <;> simp_all [kind, isRouted])]
    · exact Nat.zero_le _
  by_cases k : kind op s = 1 ∨ kind op s = 5 ∨ kind op s = 18
  · have sm : ∀ {op m}, IsCall op m → Fields m (2 ^ 30) := fun h => fields_of fun b hb => (h.fields b hb).le
    have : Room (2 ^ 30) x s := by
      cases s with
      | Ready t =>
        rcases hi with hi | rfl
        · refine ⟨sm hi, ?_⟩
          obtain ⟨q, hq, e⟩ := hi
          rw [← len_msg, ← show ((srvCodec false).enc q).2 = ofMsg x from congrArg Prod.snd e]
          rcases q with b | q
          · simp [srvCodec]
          · have : (srvMsg q).2.length < 2 ^ 30 := hq.1
            change 7 * (srvMsg q).2.length ≤ _; omega
        · simp [kind] at k
      | Made =>
        exact sm wf.2.1
      | _ => simp [kind] at k
    have := (takes hv O wf hi this h17 r e).2.2
    rw [if_pos k] at this
    exact ((le_total h).trans this).trans_lt (by omega)
  · rw [if_neg k] at a3
    exact ((le_total h).trans a3).trans_lt (by omega)

end Sylvanite.Impl.Forger
