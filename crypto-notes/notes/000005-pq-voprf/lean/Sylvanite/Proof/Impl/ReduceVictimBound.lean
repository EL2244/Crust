import Sylvanite.Proof.Impl.ReduceVictimStep
import Sylvanite.Proof.Math.Cost.LayerMain
/-! The cost of the victim layer on all paths, in any weight that is at most linear in steps and in hashed bytes. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Impl.Victim
open Final Final.Model Cost Scheme Trie Table Layer Leak
open Sylvanite.Comp hiding pure

theorem bound_of_cost {Q α} {R : Q → Type} {w w' : Q → ℕ} {c : Comp Q R α} {n m P} (h : c.Bound w n P)
    (h' : c.Cost w' m) : c.Bound w' m P := by
  induction c generalizing n m with
  | pure a => exact h
  | query q k ih => exact ⟨h'.of_query.1, fun r => ih r (h.2 r) (h'.of_query.2 r)⟩
  | sample p k ih => exact fun b => ih b (h b) (h'.of_sample b)

theorem routes (cx) : (victimProgram cx).Routes pub 16 where
  val s := by obtain ⟨_, e, rfl⟩ := WP.spec_imp_exists (shared_spec s); exact e
  long b h := by
    have : ¬ b.length = num(digestBytes + 24) := by omega
    have : ¬ b.length < 2 ^ 31 := by omega
    simp only [pub, Impl.notCoins, *, decide_false, Bool.false_and, Bool.and_false, Bool.not_false, Bool.and_self]
  steps s := by
    show (Of.sylvanite_reduce.victim.shared.tr s).length ≤ 16
    unfold Of.sylvanite_reduce.victim.shared.tr Of.sylvanite_reduce.layer.not_coins.tr
    simp only [Tr.seq, Tr.call, Tr.arm, Tr.after, Prim.Slice.index_usize]
    repeat' split
    all_goals simp

section routed
variable {G' α : Type} {RG' : G' → Type} {P : Program} (D : Below G' RG') {pb : Bytes → Bool} {d : ℕ}
  (hr : P.Routes pb d) {w : (timed.E ⊕ Bytes) ⊕ G' → ℕ}
include hr

/-- Only the public strings count. -/
theorem routed_public {v : Bytes → ℕ} (hu : ∀ n : ℕ, w (.inl (.inl n)) = 0)
    (hv : ∀ b, pb b → w (.inl (.inr b)) ≤ v b) {f : Code α} (hf : f.Fine Env.fuel) {W}
    (hW : ∀ H, ((f H).asked.map v).sum ≤ W) : ((layerEnv P D).run true f).Cost w W := by
  let v' := fun b => w (.inl (.inr b))
  have b := (Upper.lift_tree hf.seq hf.total (g := routed P) (w := Sum.elim (fun _ => 0) v') (u := 0)
    (fun k => by simp) (c := v) (fun b => by
      simpa using routed_cost hr (w := Sum.elim (fun _ => 0) v') (u := 0) (fun k => by simp) b
        (c := v b) (hv b) fun _ _ => Nat.zero_le _)
    hf.few (by simpa using hW) (P := fun _ => True) fun _ => trivial).cost
  have z : ∀ {β} {B : Machine Bytes (fun _ => Block) β}, B.Calls 0 → B.Cost (Sum.elim (fun _ => 0) v') 0 := by
    intro β B h
    unfold Machine.Calls at h
    induction B with
    | pure a => exact .pure _ _
    | query q k ih =>
      obtain ⟨h1, h2⟩ := h.of_query
      rcases q with q | q
      · exact Cost.query' (fun r => ih r (by simpa using h2 r)) (by simp)
      · simp at h1
    | sample p k ih => exact .sample _ _ _ fun b => ih b (h.of_sample b)
  refine Cost.subst (w := Sum.elim (fun _ => 0) v') ?_ ((Cost.sim ?_ b _).map _)
  · rintro ((n | _) | b)
    · exact (Comp.Cost.ask _).mono (hu n).le
    · exact ((Comp.Cost.ask _).mono (hu 1).le).bind (m := 0) fun _ => Cost.coin _ _
    · exact Comp.Cost.ask _
  · rintro (q | x) s
    exacts [z (table_calls q s), (Comp.Cost.ask _).map _]

theorem routed_bound {u v₀ v₁ : ℕ} (hu : ∀ n : ℕ, w (.inl (.inl n)) ≤ u * n)
    (hv : ∀ b : Bytes, pb b → b.length < 2 ^ 30 → w (.inl (.inr b)) ≤ v₀ + v₁ * b.length) {f : Code α}
    (hf : f.Fine Env.fuel) {s h l} {Q : Option α → Prop}
    (hW : ∀ H, (f H).steps ≤ s ∧ (f H).asked.length ≤ h ∧ ((f H).asked.map List.length).sum ≤ l ∧
      ∀ x ∈ (f H).asked, x.length < 2 ^ 30) (hQ : ∀ H, Q (f H).val) :
    ((layerEnv P D).run true f).Bound w (u * (s + h * (d + 8267) + 697 * l) + (v₀ * h + v₁ * l)) Q := by
  have sum : ∀ (a b : ℕ) H, ((f H).asked.map fun x => a + b * x.length).sum ≤ a * h + b * l := fun a b H => by
    rw [List.sum_map_add, List.sum_map_mul_left]
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm _ a]
    have := hW H; gcongr; exacts [this.2.1, this.2.2.1]
  let w₁ : (timed.E ⊕ Bytes) ⊕ G' → ℕ := Sum.elim (Sum.elim (fun n : ℕ => n) fun _ => 0) fun _ => 0
  let w₂ : (timed.E ⊕ Bytes) ⊕ G' → ℕ := Sum.elim (Sum.elim (fun _ => 0) fun b => w (.inl (.inr b))) fun _ => 0
  let w₃ : (timed.E ⊕ Bytes) ⊕ G' → ℕ := Sum.elim (fun _ => 0) fun g => w (.inr g)
  have a := routed_ticks D hr (w := w₁) (fun _ => le_rfl) (fun _ => Nat.zero_le _) hf
    (W := s + h * (d + 8267) + 697 * l) (fun H => by
      have := sum (d + 8267) 697 H
      have e : (fun b : Bytes => d + opCost (.priv b)) = fun x => d + 8267 + 697 * x.length := by
        funext b; simp [opCost]; omega
      rw [e, mul_comm h, add_assoc]; exact add_le_add (hW H).1 this) hQ
  have b := routed_public D hr (w := w₂) (fun _ => rfl) (v := fun b =>
      if b.length < 2 ^ 30 then v₀ + v₁ * b.length else w (.inl (.inr b)))
    (fun b e => by split; exacts [hv b e ‹_›, le_rfl]) hf (W := v₀ * h + v₁ * l) fun H => by
      rw [List.map_congr_left fun x hx => if_pos ((hW H).2.2.2 x hx)]; exact sum _ _ H
  have c := routed_public D hr (w := w₃) (fun _ => rfl) (v := fun _ => 0) (fun _ _ => le_rfl) hf (W := 0)
    (by simp)
  refine bound_of_cost a ((((a.cost.smul u).add b).add c).mono_weight ?_)
  rintro ((n | b) | g)
  · exact (hu n).trans (Nat.le_refl _)
  · simp [w₁, w₂, w₃]
  · simp [w₁, w₂, w₃]
end routed

variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ENNReal} {K : ClientCode cx S L X E ε} {n : Nums}

noncomputable abbrev env (cx) := layerEnv (victimProgram cx) srvBelow
noncomputable abbrev goV (cx k s r m) := (env cx).go (victimProgram cx) k s r m []
abbrev stepO (O cx s op m w) := @victim.step (Hasher.oracle O) cx s op m w

theorem fine_plain {s} (h : routedAt s = false) (op m w) :
    ((victimProgram cx).code s op m w).Fine Env.fuel ∧ ∀ O, ((victimProgram cx).code s op m w O).steps ≤ 5 ∧
      ((victimProgram cx).code s op m w O).asked = [] := by
  have : ∀ O, ((victimProgram cx).code s op m w O).val.isSome ∧
      ((victimProgram cx).code s op m w O).steps ≤ 5 ∧ ((victimProgram cx).code s op m w O).asked = [] := by
    intro O
    cases s <;> first | cases h | skip
    all_goals exact ⟨by rw [code_val (by rfl)]; rfl, by first | exact le_rfl | exact (by decide : 2 ≤ 5), rfl⟩
  exact ⟨⟨(victimProgram cx).seq _ _ _ _, fun O => (this O).1, fun O => by simp [(this O).2.2]⟩,
    fun O => (this O).2⟩

theorem fine_routed (St : Steps K n) {c s} (hc : c < 2 ^ 127) (hw : Wf K c s) (hr : routedAt s) {m w}
    {p : (Bytes → Block) → _ → Prop} (sp : ∀ O, WP.spec (stepO O cx s 0#u8 m w) (p O)) :
    ((victimProgram cx).code s 0#u8 m w).Fine Env.fuel :=
  have t := code_total sp
  ⟨(victimProgram cx).seq _ _ _ _, t, fun O => (St.step c s m w O hc hw hr (t O)).2.1.trans (St.fuel s)⟩

theorem nil_msg : ∃ m₀, toMsg [] = some m₀ := (toMsg_some (m := []) ⟨by simp, by simp⟩).imp fun _ h => h.1
theorem nil_words : ∃ w₀, toVec (u64s []) = some w₀ := (toVec_some (by simp)).imp fun _ h => h.1

/-- The call of the servers that a call sets off, if the password is `x`. -/
def sent (k : ℕ) (x : Bytes) : Told → Option Srv
  | .pw (.srv g) => some g
  | .pw (.steal i t) => some (.value i t x)
  | .pw (.watch i t) => some (.session i t (List.replicate k x) false)
  | .pw (.start i t) => some (.start i t (List.replicate k x))
  | _ => none

/-- A bound on the size of an answer from below (`size_ans`). -/
def ans : Srv → ℕ
  | .session .. => 2 ^ 10 * (2 ^ 24 + 1)
  | .corrupt _ => 2 ^ 24 + 8
  | _ => 2 ^ 26

theorem size_cons (b : Bytes) (m) : size (b :: m) = b.length + 1 + size m := rfl

theorem size_ans (g r) : size (Cost.clip (srvBelow.enc g r)) ≤ ans g := by
  have k : ∀ m : List Bytes, size (Cost.clip m) ≤ 2 ^ 10 * (2 ^ 24 + 1) := fun m => by
    have := clip_short m
    exact (List.sum_le_card_nsmul _ (2 ^ 24 + 1) (by
      simp only [List.mem_map]; rintro _ ⟨b, hb, rfl⟩; have := this.2 b hb; omega)).trans
      (by rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ this.1)
  cases g <;> first | exact k _ | (simp [srvBelow, Reply.enc, Reply.of, Cost.clip, size, ans] <;> omega)

theorem dec_srv {g} (h : Forger.Small (.inr g)) :
    srvBelow.dec ([(srvMsg g).1.bv] :: (srvMsg g).2) = some g ∧ (srvMsg g).1.val ≤ 10 := by
  obtain ⟨-, -, h⟩ := h
  have k : ∀ {i} (f : ℕ → Srv), i < 2 ^ 128 → some (f (unnum (num i))) = some (f i) := fun f h => by
    rw [unnum_num h]
  rcases g with (_ | ⟨j, l⟩) | i | i | ⟨i, t, x⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | ⟨i, t, xs, _ | _⟩ | ⟨i, t, x⟩ | ⟨i, t⟩ <;>
    refine ⟨?_, by simp [srvMsg]⟩
  exacts [rfl, k (fun j => .key (some (j, l))) (h _ rfl), k .corrupt h, k .upkeep h, k (.eval · t x) h,
    k (.value · t x) h, k (.check · t x y) h, k (.session · t xs false) h, k (.session · t xs true) h,
    k (.start · t x) h, k (.finish · t) h]

abbrev pwMsg (cx : params_ctx.Ctx) (op : U8) (i t x : Bytes) : List Bytes :=
  if op = 12#u8 then [[6], i, t, x] else if op = 13#u8 then
    [8] :: i :: t :: [0] :: List.replicate cx.s.n_main.val x
  else [9] :: i :: t :: List.replicate cx.s.n_main.val x

theorem dec_pw {i} (hi : i < 2 ^ 128) (t x) :
    srvBelow.dec (pwMsg cx 12#u8 (num i) t x) = some (.value i t x) ∧
    srvBelow.dec (pwMsg cx 13#u8 (num i) t x) =
      some (.session i t (List.replicate cx.s.n_main.val x) false) ∧
    srvBelow.dec (pwMsg cx 14#u8 (num i) t x) = some (.start i t (List.replicate cx.s.n_main.val x)) := by
  have e := unnum_num hi
  generalize num i = b at e
  subst e
  rw [pwMsg, pwMsg, pwMsg, if_pos rfl, if_neg (by decide), if_pos rfl, if_neg (by decide), if_neg (by decide)]
  generalize List.replicate cx.s.n_main.val x = l
  exact ⟨rfl, rfl, rfl⟩

/-- One routed step. -/
def rt (n : Nums) (u v₀ v₁ : ℕ) (x : ℕ × ℕ × ℕ) (sz : ℕ) : ℕ :=
  u * (x.1 + n.b * sz + x.2.1 * (16 + 8267) + 697 * x.2.2) + (v₀ * x.2.1 + v₁ * x.2.2)

def rest (n : Nums) (u v₀ v₁ sz : ℕ) : Told → ℕ
  | .pw (.srv g) => u * (sz + 2) + u * (2 * ans g + 5)
  | .pw (.steal ..) => u * (sz + 65538) + u * (2 * 2 ^ 26 + 5)
  | .pw (.watch ..) | .pw (.start ..) => u * (sz + 4 + 2 ^ 26) + u * (2 * (2 ^ 10 * (2 ^ 24 + 1)) + 5)
  | .pw (.cli (.start ..)) => 32 * rt n u v₀ v₁ n.attempt sz + u * (2 ^ 24 + 9)
  | .pw (.cli (.finish ..)) => rt n u v₀ v₁ n.close sz + u * 9
  | _ => u * num(digestBytes + 10)

/-- What the layer adds to a call, when a step weighs `u` and a hash of `l` bytes `v₀ + v₁ l`. -/
def toll (n : Nums) (u v₀ v₁ : ℕ) (q : Told) : ℕ :=
  let sz := size (toldMsg q).2
  u * (sz + 5) + rt n u v₀ v₁ (n.first (toldMsg q).1) sz + rest n u v₀ v₁ sz q

abbrev Idle (K : ClientCode cx S L X E ε) (c : ℕ) (o : Option (victim.VictimPhase × List Bytes)) : Prop :=
  ∃ s m, o = some (.Ready s, m) ∧ HeldWf K c s

theorem HeldWf.mono {c c' s} (h : HeldWf K c s) (e : c ≤ c') : HeldWf K c' s :=
  { h with loads := h.loads.trans e, starts := h.starts.trans e }

theorem HeldWf.loaded {c s k ck t} (h : HeldWf K c s) (hk : Option.Rel K.Key k ck) (e : Loaded S s k ck t) :
    HeldWf K (c + 1) t := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -⟩ := e
  refine ⟨⟨e5, e6, e2 ▸ h.ok.2.2⟩, e1 ▸ h.pw, by have := h.loads; omega, by have := h.starts; rw [e3]; omega,
    fun b x hx => ?_, e2 ▸ h.sessions⟩
  rw [e7] at hx
  split at hx
  · cases hk with
    | none => exact h.keys b x hx
    | some y => cases hx; exact ⟨_, y⟩
  · exact h.keys b x hx

theorem HeldWf.bumped {c s t} (h : HeldWf K c s) (e : Bumped s t) : HeldWf K (c + 1) t := by
  obtain ⟨i, hi, rfl⟩ := e
  exact { h.mono (Nat.le_succ c) with starts := by have := h.starts; dsimp only; omega }

theorem HeldWf.stored {c c' s j d k t} (h : HeldWf K c s) (e : Stored s j d k t) (hc : c ≤ c') (hk : k ≤ c')
    (hd : ∀ x ∈ d, ∃ st, K.Dm x st) : HeldWf K c' t := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
  refine ⟨⟨e2 ▸ h.ok.1, e4 ▸ h.ok.2.1, e6⟩, e1 ▸ h.pw, e3 ▸ h.loads.trans hc, e5 ▸ hk, e2 ▸ h.keys,
    fun b x hx => ?_⟩
  rw [e7] at hx
  split at hx
  · exact hd x (Option.some.inj hx)
  · exact h.sessions b x hx

theorem size_ref {k ck} (h : Option.Rel K.Key k ck) : size (Reply.enc { leak := [0], a := ck.map S.cref }) ≤ num(digestBytes + 10) := by
  cases h with
  | none => exact (by decide : size (Reply.enc { leak := [0] }) ≤ num(digestBytes + 10))
  | some h =>
    obtain ⟨r, -, e, l⟩ := WP.spec_imp_exists (K.reference _ _ h)
    simp [size, Reply.enc, ← e, bytesV] at l ⊢; omega

theorem wf_empty {c} : HeldWf K c ⟨none, .Empty, 0#u128, .Empty, .Empty, 0#u128⟩ :=
  ⟨⟨trivial, trivial, trivial⟩, nofun, Nat.zero_le _, Nat.zero_le _, nofun, nofun⟩

theorem called_routed (s op m) : routedAt (.Called s op m) = true := rfl
theorem called_eq (O s op m m' w) : stepO O cx (.Called s op m) 0#u8 m' w =
    @victim.ready (Hasher.oracle O) cx s op m := rfl

theorem wf_end {c s m} (hs : HeldWf K c s) (e : ofMsg m = []) : Wf K (c + 1) (.Called s 255#u8 m) :=
  And.intro hs (And.intro (Nat.succ_pos c) (Or.inr (And.intro (Eq.refl _) e)))

theorem pair_msg {m : RMsg} {i t} (e : ofMsg m = [num i, t]) (ht : t.length < 2 ^ 30) : Pair m := by
  obtain ⟨a, b, h, x, y⟩ := pair_of e
  exact ⟨a, b, h, by simpa [bytesV] using congrArg List.length x,
    by have := congrArg List.length y; simp only [bytesV, List.length_map] at this; exact this.trans_lt ht⟩

theorem short_told {q} (h : Small q) : Cost.Short (toldMsg q).2 := by
  rcases q with (g | _ | _ | _ | _ | (⟨_, _ | _⟩ | _) | _ | _) | _
  · exact ⟨h.1.trans (by norm_num), fun b hb => (h.2.1 b hb).trans (by norm_num)⟩
  all_goals simp only [Small] at h; simp [Cost.Short, toldMsg] at h ⊢
  all_goals omega

theorem blend_self (O : Bytes → Block) : blend Impl.notCoins O O = O := by funext b; simp [blend]

variable {w : (timed.E ⊕ Bytes) ⊕ Srv → ℕ} {u v₀ v₁ : ℕ} (hu : ∀ k : ℕ, w (.inl (.inl k)) ≤ u * k)
include hu

theorem plain_bound {s} (h : routedAt s = false) {op m} (hm : Cost.Short m) {k c post}
    {o : RMsg → _} (e : ∀ O m' w, stepO O cx s op m' w = .ok (o m'))
    (hk : ∀ m', ofMsg m' = m → ((env cx).next (victimProgram cx) k (o m')).Bound w c post) :
    (goV cx (k + 1) s false (op, m)).Bound w (u * (size m + 5) + c) post := by
  obtain ⟨m', e1, e2⟩ := toMsg_some hm
  obtain ⟨w₀, e3⟩ := nil_words
  obtain ⟨f, g⟩ := fine_plain (cx := cx) h op m' w₀
  refine (congrArg (Comp.Bound w · _ _) (Env.go_succ _ _ (m := (op, m)) e1 e3)).mpr ?_
  refine Bound.bind (n := u * size m) (m := u * 5 + c) (P := fun _ => True)
    ⟨hu _, fun _ => trivial⟩ (fun _ _ => ?_) (by rw [mul_add]; omega)
  refine (run_bound _ _ hu (v := fun b => w (.inl (.inr b))) (fun _ => le_rfl) f (W := u * 5)
    (Q := (· = some (o m'))) (fun O => ?_) fun O => code_val (e O m' w₀)).bind (m := c) ?_ le_rfl
  · erw [(g O).2]; simpa using Nat.mul_le_mul_left u (g O).1
  · rintro _ rfl; exact hk m' e2

theorem ret_bound {P r o k c} {post : _ → Prop} (h : Ret P r o) (hc : size r.enc ≤ c)
    (hp : ∀ s, P s → post (some (.Ready s, r.enc))) :
    ((env cx).next (victimProgram cx) k o).Bound w (u * c) post := by
  obtain ⟨s, m, rfl, e, x⟩ := h
  exact ⟨(hu _).trans (by rw [e]; gcongr), fun _ => e ▸ hp s x⟩

theorem ask_bound {c s a g k z} (hs : HeldWf K c s) (e : srvBelow.dec (ofMsg a) = some g)
    (hz : size (ofMsg a) ≤ z) : ((env cx).next (victimProgram cx) (k + 1) (.Passing s, .Ask a)).Bound w
      (u * z + u * (2 * ans g + 5) + w (.inr g)) (Idle K c) := by
  refine Bound.bind (n := u * z) (m := w (.inr g) + u * (2 * ans g + 5)) (P := fun _ => True)
    ⟨(hu _).trans (by gcongr), fun _ => trivial⟩ (fun _ _ => ?_) (by omega)
  change Comp.Bound w (Env.andThen ((srvBelow.dec (ofMsg a)).elim _ _) _) _ _
  rw [e]
  refine ⟨by omega, fun r => ?_⟩
  have sz := size_ans g r
  have sh : Cost.Short (Cost.clip (srvBelow.enc g r)) :=
    ⟨(clip_short _).1.trans_lt (by norm_num), fun b hb => ((clip_short _).2 b hb).trans_lt (by norm_num)⟩
  refine (plain_bound hu (s := .Passing s) rfl sh (o := fun m => (.Ready s, .Return m)) (fun _ _ _ => rfl)
    (c := u * ans g) (post := Idle K c) fun m e => ⟨(hu _).trans (by rw [e]; gcongr), fun _ => ⟨_, _, rfl, hs⟩⟩).mono ?_ fun _ h => h
  have := Nat.mul_le_mul_left u sz
  simp only [Nat.add_sub_cancel_left]; ring_nf at this ⊢; omega

variable (St : Steps K n)
  (hv : ∀ b : Bytes, pub b → b.length < 2 ^ 30 → w (.inl (.inr b)) ≤ v₀ + v₁ * b.length)
include St hv

theorem step_bound {c s} (hc : c < 2 ^ 127) (hw : Wf K c s) (hr : routedAt s) {k z post}
    {p : (Bytes → Block) → _ → Prop} (sp : ∀ O m w, WP.spec (stepO O cx s 0#u8 m w) (p O))
    (hk : ∀ O o, p O o → ((env cx).next (victimProgram cx) k o).Bound w z post) :
    (goV cx (k + 1) s true (0#u8, [])).Bound w (rt n u v₀ v₁ (n.lim s) (held s) + z) post := by
  obtain ⟨m', e1⟩ := nil_msg
  obtain ⟨w₀, e3⟩ := nil_words
  have f := fine_routed St hc hw hr fun O => sp O m' w₀
  refine (congrArg (Comp.Bound w · _ _) (Env.go_succ _ _ (m := (0#u8, [])) e1 e3)).mpr ?_
  refine Bound.bind (n := 0) (P := fun _ => True) ⟨hu _, fun _ => trivial⟩ (fun _ _ => ?_) (zero_add _).le
  refine (routed_bound _ (routes cx) hu hv f (fun O => St.step c s m' w₀ O hc hw hr (f.total O))
    (Q := fun r => ∃ O o, r = some o ∧ p O o) fun O => ?_).bind (m := z) ?_ le_rfl
  · obtain ⟨o, e, h⟩ := WP.spec_imp_exists (sp O m' w₀)
    exact ⟨O, o, code_val e, h⟩
  · rintro _ ⟨O, o, rfl, h⟩; exact hk O o h

omit hu St hv in
theorem draw_bound {s k z post} (h : (goV cx k s true (0#u8, [])).Bound w z post) :
    ((env cx).next (victimProgram cx) k (s, .Draw 0#usize true)).Bound w z post := h

theorem tries_bound {c s m i t tw} (hc : c + 1 < 2 ^ 127) (hs : HeldWf K c s) (hm : ofMsg m = [num i, t])
    (ht : t.length < 2 ^ 30) {g} (hg : K.Tw tw t g) : ∀ k (a : U32) j, a.val + (k + 1) = 32 → k + 1 ≤ j →
    (goV cx j (.Trying s m tw a) true (0#u8, [])).Bound w
      ((k + 1) * rt n u v₀ v₁ n.attempt (size (ofMsg m)) + u * (2 ^ 24 + 9)) (Idle K (c + 1)) := by
  have one : ∀ k (a : U32) j, a.val + (k + 1) = 32 → (∀ b : U32, b.val = a.val + 1 → b.val < 32 →
      (goV cx j (.Trying s m tw b) true (0#u8, [])).Bound w
        (k * rt n u v₀ v₁ n.attempt (size (ofMsg m)) + u * (2 ^ 24 + 9)) (Idle K (c + 1))) →
      (goV cx (j + 1) (.Trying s m tw a) true (0#u8, [])).Bound w
        ((k + 1) * rt n u v₀ v₁ n.attempt (size (ofMsg m)) + u * (2 ^ 24 + 9)) (Idle K (c + 1)) := by
    intro k a j ha ih
    refine (step_bound hu St hv (s := .Trying s m tw a) hc ⟨hs, by omega, pair_msg hm ht, by omega, g, by rw [hm]; exact hg⟩
      rfl (z := k * rt n u v₀ v₁ n.attempt (size (ofMsg m)) + u * (2 ^ 24 + 9))
      (fun O _ _ => trying_spec O s m hm (by have := hs.starts; omega) hs.ok.2.2 tw a (by omega)
        (Φ := fun r => ∀ x ∈ r, x.1.length < 2 ^ 24 ∧ ∃ st, K.Dm x.2 st) (fun _ => nofun) ?_) ?_).mono
      (by simp only [Nums.lim, held]; ring_nf; omega) fun _ h => h
    · intro key info e ei
      obtain ⟨ck, hk⟩ := hs.keys _ _ e
      obtain ⟨p, -, hp⟩ := K.blind O key ck info tw g hk (ei ▸ hg)
      have := hp O O (Near.refl O)
      rw [blend_self] at this
      refine WP.spec_mono this ?_
      rintro r ⟨o, -, h⟩ x hx
      obtain rfl : r = some x := hx
      cases h with | some y => exact ⟨y.2.1, _, y.2.2⟩
    rintro O o ⟨_ | x, h1, h2⟩
    · dsimp only at h2
      split at h2
      · obtain ⟨b, hb, rfl⟩ := h2; exact ih b hb (by omega)
      · exact (ret_bound hu h2 (c := 9) (by decide) fun t e => ⟨_, _, rfl, hs.bumped e⟩).mono
          (by ring_nf; omega) fun _ h => h
    · refine (ret_bound hu h2 (c := 2 ^ 24 + 9) ?_ fun t e => ⟨_, _, rfl, hs.stored e (by omega)
        (by have := hs.starts; omega) (by rintro _ ⟨⟩; exact (h1 x rfl).2)⟩).mono (by omega) fun _ h => h
      have := (h1 x rfl).1
      simp [size, Reply.enc, bytesV] at this ⊢; omega
  intro k
  induction k with
  | zero => intro a j ha hj; obtain ⟨j, rfl⟩ : ∃ x, j = x + 1 := ⟨j - 1, by omega⟩
            exact one 0 a j ha fun b _ _ => by omega
  | succ k ih => intro a j ha hj; obtain ⟨j, rfl⟩ : ∃ x, j = x + 1 := ⟨j - 1, by omega⟩
                 exact one _ a j ha fun b _ _ => ih b j (by omega) (by omega)

theorem called_bound {c s m q k} (hc : c + 1 < 2 ^ 127) (hs : HeldWf K c s) (hq : Small q)
    (hm : ofMsg m = (toldMsg q).2) {ps : ℕ}
    (hp : ∀ x g, x.length < 65535 → sent S.nOut x q = some g → w (.inr g) ≤ ps) :
    (goV cx (k + 33) (.Called s (toldMsg q).1 m) true (0#u8, [])).Bound w
      (rt n u v₀ v₁ (n.first (toldMsg q).1) (size (toldMsg q).2) +
        (rest n u v₀ v₁ (size (toldMsg q).2) q + ps)) (Idle K (c + 1)) := by
  have wf : Wf K (c + 1) (.Called s (toldMsg q).1 m) := ⟨hs, by omega, .inl ⟨q, hq, by rw [hm]⟩⟩
  have up := hs.mono (Nat.le_succ c)
  have l1 : s.loads.val < 2 ^ 127 := by have := hs.loads; omega
  have l2 : s.starts.val < 2 ^ 127 := by have := hs.starts; omega
  have nm : cx.s.n_main.val ≤ 1024 := K.nOut.1 ▸ K.nOut.2
  let Goal := (goV cx (k + 33) (.Called s (toldMsg q).1 m) true (0#u8, [])).Bound w
      (rt n u v₀ v₁ (n.first (toldMsg q).1) (size (toldMsg q).2) +
        (rest n u v₀ v₁ (size (toldMsg q).2) q + ps)) (Idle K (c + 1))
  have go : ∀ {p : (Bytes → Block) → _ → Prop},
      (∀ O m' w, WP.spec (stepO O cx (.Called s (toldMsg q).1 m) 0#u8 m' w) (p O)) →
      (∀ O o, p O o → ((env cx).next (victimProgram cx) (k + 32) o).Bound w
        (rest n u v₀ v₁ (size (toldMsg q).2) q + ps) (Idle K (c + 1))) → Goal := fun sp hk =>
    (step_bound hu St hv hc wf rfl (k := k + 32) sp hk).mono (by rw [held, hm]; exact le_rfl) fun _ h => h
  have ret : ∀ {P r o z}, Ret P r o → size r.enc ≤ z → (∀ t, P t → HeldWf K (c + 1) t) →
      u * z ≤ rest n u v₀ v₁ (size (toldMsg q).2) q →
      ((env cx).next (victimProgram cx) (k + 32) o).Bound w (rest n u v₀ v₁ (size (toldMsg q).2) q + ps)
        (Idle K (c + 1)) := fun h e x y =>
    (ret_bound hu h e fun t y => ⟨_, _, rfl, x t y⟩).mono (by omega) fun _ h => h
  have uses : ∀ {op : U8} {i t} (g : Bytes → Srv) (z y), toldMsg q = (op, [num i, t]) →
      12 ≤ op.val ∧ op.val ≤ 14 → (∀ x, sent S.nOut x q = some (g x)) →
      (∀ x : Bytes, x.length < 65535 → srvBelow.dec (pwMsg cx op (num i) t x) = some (g x) ∧
        size (pwMsg cx op (num i) t x) ≤ z ∧ ans (g x) ≤ y) → 8 ≤ z →
      rest n u v₀ v₁ (size (toldMsg q).2) q = u * z + u * (2 * y + 5) → Goal := fun g z y e o1 o2 o3 o4 o5 =>
    go (fun O _ _ => by have := ready_uses O s m _ o1 (hm.trans (congrArg _ e)) nm; rw [e]; exact this) (by
      intro O o h
      rcases hx : s.pw with _ | x <;> rw [hx] at h
      · exact ret h (z := 8) (by decide) (fun _ e => e ▸ up) (by have := Nat.mul_le_mul_left u o4; omega)
      obtain ⟨a, rfl, ea⟩ := h
      have lx : (bv x).length < 65535 := by simpa [bytesV] using hs.pw x hx
      obtain ⟨p1, p2, p3⟩ := o3 _ lx
      refine (ask_bound hu up ((congrArg _ ea).trans p1) ((congrArg size ea).trans_le p2)).mono ?_ fun _ h => h
      have := hp _ _ lx (o2 _)
      have := Nat.mul_le_mul_left u (show 2 * ans (g (bv x)) + 5 ≤ 2 * y + 5 by omega)
      omega)
  have rep : ∀ x : Bytes, x.length < 65535 →
      size (List.replicate cx.s.n_main.val x) ≤ 2 ^ 26 := fun x hx => by
    simp only [size, List.map_replicate, List.sum_replicate, smul_eq_mul]
    exact (Nat.mul_le_mul nm (show x.length + 1 ≤ 65536 by omega)).trans (by norm_num)
  show Goal
  clear_value Goal
  rcases q with (g | _ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨i, t⟩ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨i, t, _⟩ | ⟨j, r⟩) | x
  · obtain ⟨d, o⟩ := dec_srv hq
    refine go (fun O _ _ => ready_srv O s m _ o (by
      have := (short_told hq).1; rw [← hm] at this; simpa [ofMsg] using this)) ?_
    rintro O _ ⟨a, rfl, ea⟩
    refine (ask_bound hu up (z := size (srvMsg g).2 + 2) (by rw [ea, hm]; exact d)
      (by rw [ea, hm]; simp [size, toldMsg]; omega)).mono ?_ fun _ h => h
    have := hp [] g (by simp) rfl
    simp only [rest, toldMsg]; omega
  · refine go (fun O _ _ => ready_end O s m) ?_
    rintro O _ ⟨a, rfl, ea⟩
    exact ⟨(hu _).trans (by rw [ea]; simp [size]), fun _ => ⟨_, _, rfl, up⟩⟩
  · refine uses (.value i t ·) _ _ rfl (by decide) (fun _ => rfl) (fun x hx => ⟨?_, ?_, le_rfl⟩) (by omega) rfl
    · exact (dec_pw hq.1 t x).1
    · simp [pwMsg, size, toldMsg]; omega
  · refine uses (fun x => .session i t (List.replicate S.nOut x) false) _ _ rfl (by decide) (fun _ => rfl)
      (fun x hx => ⟨?_, ?_, le_rfl⟩) (by omega) rfl
    · rw [K.nOut.1]; exact (dec_pw hq.1 t x).2.1
    · have := rep x hx; rw [pwMsg, if_neg (by decide), if_pos rfl]
      simp only [size_cons, toldMsg, List.length_singleton, show size [] = 0 from rfl]; omega
  · refine uses (fun x => .start i t (List.replicate S.nOut x)) _ _ rfl (by decide) (fun _ => rfl)
      (fun x hx => ⟨?_, ?_, by simp [ans]⟩) (by omega) rfl
    · rw [K.nOut.1]; exact (dec_pw hq.1 t x).2.2
    · have := rep x hx; rw [pwMsg, if_neg (by decide), if_neg (by decide)]
      simp only [size_cons, toldMsg, List.length_singleton, show size [] = 0 from rfl]; omega
  · refine go (fun O _ _ => ready_full K O s m hm ⟨hs.ok.1, hs.ok.2.1⟩ l1) ?_
    rintro O o ⟨key, ck, -, h1, h2⟩
    exact ret h2 (size_ref h1) (fun t e => hs.loaded h1 e) le_rfl
  · refine go (fun O _ _ => ready_short K O s m hm ⟨hs.ok.1, hs.ok.2.1⟩ l1) fun O o h => ?_
    split at h
    · obtain ⟨key, ck, -, h1, h2⟩ := h
      exact ret h2 (size_ref h1) (fun t e => hs.loaded h1 e) le_rfl
    · exact ret h (z := num(digestBytes + 10)) (by decide) (fun t e => hs.loaded .none e) le_rfl
  · have few : u * 9 ≤ rest n u v₀ v₁ (size [num i, t]) (.pw (.cli (.start i t ()))) := by
      simp only [rest]; ring_nf; omega
    rcases e : lookB s.keys (num i) with _ | key
    · refine go (fun O _ _ => ready_start_none O s m hm l2 e) fun O o h => ?_
      exact ret h (z := 9) (by decide) (fun t e => hs.bumped e) few
    obtain ⟨ck, hk⟩ := hs.keys _ _ e
    refine go (fun O _ _ => ready_start K O s m hm l2 e hk) ?_
    rintro O o (⟨-, h⟩ | ⟨tw, x, h, -, rfl⟩)
    · exact ret h (z := 9) (by decide) (fun t e => hs.bumped e) few
    · exact (tries_bound hu St hv hc hs hm hq.2 h 31 0#u32 _ rfl (by omega)).mono
        (by rw [hm]; exact Nat.le_add_right _ _) fun _ h => h
  · have few : u * 9 ≤ rest n u v₀ v₁ (size [num j, r]) (.pw (.cli (.finish j r))) := Nat.le_add_left _ _
    obtain ⟨p, -, hp⟩ := K.pick
    refine go (fun O _ _ => ready_finish O s m hm (Φ := fun x => ∃ y, K.Src x y) (by
      have := hp O O; rw [blend_self] at this
      exact WP.spec_mono this fun _ ⟨y, _, h⟩ => ⟨y, h⟩)) fun O o h => ?_
    split at h
    · exact ret h (z := 9) (by decide) (fun t e => e ▸ up) few
    · exact ret h (z := 9) (by decide) (fun t e => e ▸ up) few
    obtain ⟨x, ⟨y, hy⟩, rfl⟩ := h
    refine (step_bound hu St hv (s := .Picked s m x) hc ⟨up, pair_msg hm hq.2, y, hy⟩ rfl (z := u * 9)
      (fun O _ _ => picked_spec O s m hm hs.ok.2.2 x (Φ := fun _ => True) (fun _ => trivial) fun d resp e _ => ?_)
      ?_).mono (by simp only [Nums.lim, held, hm]; exact Nat.le_add_right _ _) fun _ h => h
    · obtain ⟨st, hd⟩ := hs.sessions _ _ e
      exact WP.spec_mono (K.accepts O d st x y resp hd hy) fun _ _ => trivial
    · rintro O o ⟨b, -, h⟩
      exact ret_bound hu h (by cases b <;> decide) fun t e =>
        ⟨_, _, rfl, up.stored e le_rfl up.starts nofun⟩
  · refine go (fun O _ _ => ready_set O s m hm) fun O o h => ?_
    refine ret h (z := num(digestBytes + 10)) (by decide) ?_ le_rfl
    rintro _ ⟨v, ev, rfl⟩
    refine { up with pw := fun y hy => ?_ }
    rcases hx : s.pw with _ | z <;> rw [hx] at hy <;> cases hy
    · have : (bv v).length < 65535 := ev ▸ hq
      simpa [bytesV] using this
    · exact hs.pw _ hx

theorem call_bound {c s q} (hc : c + 1 < 2 ^ 127) (hs : HeldWf K c s) (hq : Small q) {ps : ℕ}
    (hp : ∀ x g, x.length < 65535 → sent S.nOut x q = some g → w (.inr g) ≤ ps) :
    (goV cx Env.fuel (.Ready s) false (toldMsg q)).Bound w (toll n u v₀ v₁ q + ps) (Idle K (c + 1)) := by
  rw [show Env.fuel = 2 ^ 64 - 34 + 33 + 1 by norm_num [Env.fuel]]
  exact (plain_bound (cx := cx) hu (s := .Ready s) rfl (short_told hq)
    (o := fun m => (.Called s (toldMsg q).1 m, .Draw 0#usize true)) (fun _ _ _ => rfl)
    fun m e => draw_bound (called_bound hu St hv hc hs hq e hp)).mono (by simp only [toll]; omega) fun _ h => h

open Classical in
/-- Calls that the layer cannot take. -/
noncomputable def big (q : Told) : ℕ := if Small q then 0 else 1

theorem finish_bound {c s} (hc : c + 1 < 2 ^ 127) (hs : HeldWf K c s) {α} :
    ((victimLayer cx α).finish [] (2 ^ 128) (.Ready s)).Bound w (toll n u v₀ v₁ (.pw (.enrol (.pure []))))
      (· = some []) := by
  rw [show 2 ^ 128 = 2 ^ 128 - 1 + 1 by norm_num]
  erw [Layer.finish]
  rw [show Env.fuel = 2 ^ 64 - 2 + 1 + 1 by norm_num [Env.fuel]]
  generalize 2 ^ 64 - 2 = k
  have c1 : ∀ m, ofMsg m = [] → (goV cx (k + 1) (.Called s 255#u8 m) true (0#u8, [])).Bound w
      (rt n u v₀ v₁ (n.first 255#u8) (size [])) fun o => ∃ s, o = some (s, []) := fun m e => by
    refine (step_bound hu St hv (s := .Called s 255#u8 m) hc (wf_end hs e) (called_routed s _ m) (z := 0)
      (fun O _ _ => called_eq O s _ m _ _ ▸ ready_end O s m) ?_).mono
      (by simp only [held, e, Nums.lim, Nat.add_zero, le_refl]) fun _ h => h
    rintro O _ ⟨a, rfl, ea⟩
    exact ⟨(hu _).trans (by rw [ea]; simp [size]), fun _ => ⟨.Ready s, by rw [ea]⟩⟩
  refine Bound.bind (m := 0) (plain_bound (cx := cx) hu (s := .Ready s) rfl (m := []) ⟨by simp, by simp⟩
    (o := fun m => (.Called s 255#u8 m, .Draw 0#usize true)) (fun _ _ _ => rfl)
    fun m e => draw_bound (c1 m e)) ?_ (by simp only [toll, toldMsg]; omega)
  rintro _ ⟨s, rfl⟩; rfl

/-- **Cost of the victim.** The adversary's ticks and hash calls keep their weight; `ps q` bounds the weight
of the call that `q` sets off. Fewer than 2^126 calls, all `Small`, are never refused. -/
theorem run_bound {α} {A : Unit → timed.Adv Told Told.Ans (Option α)} {t m : ℕ} {ps : Told → ℕ}
    (hp : ∀ q x g, x.length < 65535 → sent S.nOut x q = some g → w (.inr g) ≤ ps q)
    (hA : ∀ x, (A x).Bound (Sum.elim (fun q => w (.inl q)) fun q => toll n u v₀ v₁ q + ps q) t
      fun o => ∃ a, o = some a ∧ True) (hm : m < 2 ^ 126) (hn : ∀ x, Calls (A x) (fun _ => 1) m)
    (hl : ∀ x, Calls (A x) big 0) :
    ((victimLayer cx α).run A ()).Bound w (u * 5 + t + toll n u v₀ v₁ (.pw (.enrol (.pure []))))
      fun o => ∃ b, o = some b ∧ True := by
  refine Layer.run_bound (victimLayer cx α) (fun k s => k ≤ m ∧ ∃ h, s = victim.VictimPhase.Ready h ∧ HeldWf K (m - k) h) ?_ ?_ ?_ ?_ hA hn hl
  · rintro k k' _ e ⟨a, h, rfl, b⟩; exact ⟨by omega, h, rfl, b.mono (by omega)⟩
  · rw [show Env.fuel = 2 ^ 64 - 1 + 1 by norm_num [Env.fuel]]
    exact plain_bound (cx := cx) hu (s := .Fresh) rfl (m := []) ⟨by simp, by simp⟩ (c := 0) (fun _ _ _ => rfl)
      fun _ _ => ⟨hu _, fun _ => ⟨_, _, rfl, le_rfl, _, rfl, wf_empty⟩⟩
  · rintro ((q | q) | q) _ k hq ⟨a, h, rfl, b⟩
    · exact ⟨le_rfl, fun _ => ⟨_, rfl, by simpa using a, h, rfl, by simpa using b⟩⟩
    · exact ⟨le_rfl, fun _ => ⟨_, rfl, by simpa using a, h, rfl, by simpa using b⟩⟩
    · have a : 1 + k ≤ m := a
      refine (call_bound hu St hv (by omega) b (by by_contra e; simp [big, e] at hq) (hp q)).map _ ?_
      rintro _ ⟨s, r, rfl, e⟩
      exact ⟨_, rfl, by omega, s, rfl, e.mono (show m - (1 + k) + 1 ≤ _ by omega)⟩
  · rintro a _ - ⟨-, h, rfl, b⟩
    exact (finish_bound hu St hv (by omega) b).mono le_rfl fun _ e => ⟨_, e, trivial⟩

end Sylvanite.Impl.Victim
