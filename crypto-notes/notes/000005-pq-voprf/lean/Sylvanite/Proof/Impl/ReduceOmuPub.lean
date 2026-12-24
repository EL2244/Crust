import Sylvanite.Proof.Math.Cost.GuessFlag
import Sylvanite.Proof.Impl.ReduceOmuServe
import Sylvanite.Proof.Impl.ReducePubTry
import Sylvanite.Proof.Impl.ReduceDriveCost
/-! The driver, from the state `Undone` on, plays `Cost.after` under fixed functions. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix Function

namespace Sylvanite.Impl
open Params Hash Cost Nizk Consts Seeding _root_.Sylvanite.Comp
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {b₀ : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C b₀))] [Fintype (Kx e b₀)]
  {c : ClientCfg P (Kx e b₀)} {kc : KeyCfg P} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c kc}
  (F : Links wf h f) (cf : omu.Conf) (k₀ : P.F) (k₁ : Fin P.e → P.F) (M : P.MatA) (mat : P.PubMat)

structure ConfOk : Prop where
  lo : 1 ≤ cf.bits.val
  hi : cf.bits.val ≤ 28
  len : cf.cs.val.length ≤ 64
  /-- The Gaussian's coins fit a vector. -/
  fit : kc.J * (2048 * (cf.cs.val.length + 1)) < 2 ^ 31 ∧ kc.nCoins * 5 < 2 ^ 31 ∧ num(digestWords) * (2 * 2 ^ kc.logD) < 2 ^ 31

variable (C c kc) in
/-- The components for the constants `cf`. -/
noncomputable abbrev partsOf : Cost.Parts (C.full c kc) :=
  C.parts c kc (kc.J * (2048 * (cf.cs.val.length + 1)))
    (gaussZ P.q (kc.J + 0) (cf.cs.val.map (·.val)) cf.bits.val)

/-- The server after the last `put`. -/
def server (st : keys.Start) (s : serve.State) : omu.Server :=
  ⟨st.k0, s, alloc.vec.Vec.new U8, ⟨false, 0#u128, .Empty⟩, true⟩

/-- The outcome of `putting`. -/
def Put (st : keys.Start) (p : publish.Published) (i : ℕ) (ph : omu.Phase) (ac : act.Act) : Prop :=
  if h : i < p.entries.val.length then ∃ j, ph = .Putting st p j ∧ j.val = i + 1 ∧
    ac = .Put p.entries.val[i].1 p.entries.val[i].2
  else ∃ m, ph = .Ready (server st ⟨p.key, st.k1, .Empty, .Empty, .Empty⟩) ∧ ac = .Return m ∧
    ofMsg m = [bytesV p.pk.val]

theorem putting_spec (st p) (i : Usize) : omu.putting st p i ⦃ ph ac => Put st p i.val ph ac ⦄ := by
  unfold omu.putting Put
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have : i.val < p.entries.val.length := by scalar_tac
    step as ⟨v, a, hv⟩
    rw [clone_u8, bind_tc_ok]
    step as ⟨j, hj⟩
    rw [dif_pos this]
    exact ⟨j, rfl, hj, by rw [← hv]⟩
  · simp only [serve.begin, bind_tc_ok]
    step with one_spec as ⟨m, hm⟩
    rw [dif_neg (by scalar_tac)]
    exact ⟨m, rfl, rfl, hm⟩

variable {F cf k₀ k₁ M mat}

theorem words_at (F : Links wf h f) (ok : ConfOk (kc := kc) cf) :
    publish.words cx cf.cs.deref ⦃ a => ∀ i (hi : i < a.val.length),
      (partsOf C c kc cf).sizes[i]? = some a.val[i].val ⦄ := by
  apply WP.spec_mono (Reduce.words_spec (c := c) wf F.pa
    (gaussZ P.q (kc.J + 0) (cf.cs.val.map (·.val)) cf.bits.val) cf.cs.deref (by simpa using ok.len))
  intro a ha i hi
  simp only [Slice.length, deref_val] at ha
  rw [← ha, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl

theorem step_undone [Hasher] (F : Links wf h f) (ok : ConfOk (kc := kc) cf) (st o m w) :
    omu.step cf cx (.Undone st) o m w ⦃ ph ac => ∃ n, ph = .Coins st (alloc.vec.Vec.new _) ∧
      ac = .Draw n false ∧ (partsOf C c kc cf).sizes[0]? = some n.val ⦄ := by
  unfold omu.step params.HW
  dsimp only
  step with words_at F ok as ⟨a, ha⟩
  step as ⟨n, hn⟩
  exact ⟨n, rfl, hn ▸ ha _ _⟩

theorem step_coins [Hasher] (F : Links wf h f) (ok : ConfOk (kc := kc) cf) (st) (cs : alloc.vec.Vec (alloc.vec.Vec U64)) (o m w)
    (hl : cs.val.length < 4) :
    omu.step cf cx (.Coins st cs) o m w ⦃ ph ac => ∃ cs' n, ph = .Coins st cs' ∧ cs'.val = cs.val ++ [w] ∧
      ac = .Draw n false ∧ (partsOf C c kc cf).sizes[cs.val.length + 1]? = some n.val ⦄ := by
  unfold omu.step omu.coins params.HW
  dsimp only
  step as ⟨c1, h1⟩
  have l : c1.len.val = cs.val.length + 1 := by simp [h1]
  rw [if_pos (by scalar_tac)]
  step with words_at F ok as ⟨a, ha⟩
  step as ⟨n, hn⟩
  exact ⟨_, n, rfl, h1, rfl, l ▸ hn ▸ ha _ _⟩

theorem step_publish (ok : ConfOk (kc := kc) cf) (O) {st} (hst : Reduce.StartRep wf st k₀ k₁ M mat)
    (cs : alloc.vec.Vec (alloc.vec.Vec U64)) (o m w)
    (hl : (cs.val ++ [w]).map (·.val.length) = (partsOf C c kc cf).sizes) :
    ∃ r, ((C.seeded c kc).lift ((partsOf C c kc cf).publish M mat ((cs.val ++ [w]).map fun v => wordsV v.val))).val
        ((bridge h (proofBytes h f)).typedFn O) = some r ∧
      @omu.step (Hasher.oracle O) cf cx (.Coins st cs) o m w ⦃ ph ac =>
        (r = none ∧ ∃ m, ph = .Dead ∧ ac = .Return m ∧ ofMsg m = []) ∨
        ∃ p x, r = some x ∧ @Published _ _ _ _ _ _ _ _ O (Hashing.oracle O) _ _ _ _ (F.L O) M mat p x ∧
          Put st p 0 ph ac ⦄ := by
  let _ := Hashing.oracle O
  have l4 : cs.val.length = 4 := by simpa [Consts.parts] using congrArg List.length hl
  obtain ⟨c0, c1, c2, c3, ec⟩ := List.length_eq_four.1 l4
  rw [ec] at hl ⊢
  obtain ⟨r, e1, e2⟩ := Reduce.publishOk (F.L O) F.pa F.po st k₀ k₁ M mat cf.cs.deref cf.bits c0.deref c1.deref
    c2.deref c3.deref w.deref hst ok.lo ok.hi (by simpa using ok.len)
    (by simp only [Slice.length, deref_val]; exact hl)
  simp only [deref_val] at e1
  refine ⟨r, e1, ?_⟩
  unfold omu.step omu.coins params.HW
  simp only [alloc.vec.Vec.index_slice_index]
  step as ⟨v, hv⟩
  rw [ec] at hv
  have l : v.val.length = 5 := by simp [hv]
  rw [if_neg (by scalar_tac)]
  step as ⟨v0, h0⟩
  step as ⟨v1, h1⟩
  step as ⟨v2, h2⟩
  step as ⟨v3, h3⟩
  step as ⟨v4, h4⟩
  simp only [hv] at h0 h1 h2 h3 h4
  obtain rfl : v0 = c0 := h0
  obtain rfl : v1 = c1 := h1
  obtain rfl : v2 = c2 := h2
  obtain rfl : v3 = c3 := h3
  obtain rfl : v4 = w := h4
  step with e2 as ⟨x, hx⟩
  rcases x with _ | p <;> rcases r with _ | y
  · exact (WP.spec_ok _).2 (.inl ⟨rfl, _, rfl, rfl, rfl⟩)
  · exact hx.elim
  · exact hx.elim
  · exact WP.spec_mono (putting_spec st p 0#usize) fun _ hp => .inr ⟨p, y, rfl, hx, hp⟩

theorem step_dead [Hasher] (o m w) : omu.step cf cx .Dead o m w ⦃ ph ac =>
    ∃ m, ph = .Dead ∧ ac = .Return m ∧ ofMsg m = [] ⦄ := (WP.spec_ok _).2 ⟨_, rfl, rfl, rfl⟩

/-! ### Under fixed functions -/

variable (cf wf k₀ k₁ M mat) in
/-- States and words of the steps between `Undone` and `Ready`, and in `Dead`. -/
inductive PubInv : omu.Phase → List Word → Prop
  | undone {st} : Reduce.StartRep wf st k₀ k₁ M mat → PubInv (.Undone st) []
  | coins {st} {cs : alloc.vec.Vec (alloc.vec.Vec U64)} {ws} : Reduce.StartRep wf st k₀ k₁ M mat → cs.val.length ≤ 4 →
      cs.val.map (·.val.length) ++ [ws.length] = (partsOf C c kc cf).sizes.take (cs.val.length + 1) →
      PubInv (.Coins st cs) ws
  | putting {st p i} : p.entries.val.length ≤ 2 ^ 23 → (∀ e ∈ p.entries.val, e.1.val.length ≤ 2 ^ 24) →
      p.pk.val.length ≤ 2 ^ 25 → PubInv (.Putting st p i) []
  | dead : PubInv .Dead []

theorem PubInv.total (F : Links wf h f) (ok : ConfOk (kc := kc) cf) {s ws} (i : PubInv (c := c) (kc := kc) wf cf k₀ k₁ M mat s ws)
    (o m w) (hw : wordsV w.val = ws) : ((omuProgram cf cx).code s o m w).Total := by
  refine code_total (p := fun _ _ => True) fun O => ?_
  let _ := Hasher.oracle O
  cases i with
  | undone => exact WP.spec_mono (step_undone F ok _ o m w) fun _ _ => trivial
  | putting => exact WP.spec_mono (putting_spec _ _ _) fun _ _ => trivial
  | dead => exact WP.spec_mono (step_dead (cf := cf) (cx := cx) o m w) fun _ _ => trivial
  | coins hst h4 hl =>
    rcases h4.lt_or_eq with h4 | h4
    · exact WP.spec_mono (step_coins F ok _ _ o m w h4) fun _ _ => trivial
    · obtain ⟨_, -, e⟩ := step_publish (F := F) ok O hst _ o m w (by
        rw [h4] at hl; simpa [← hw, wordsV, Consts.parts] using hl)
      exact WP.spec_mono e fun _ _ => trivial

variable {X : Type} {RX : X → Type} {dec : List Bytes → Option X} {enc : ∀ x, RX x → List Bytes}
  {Gx : ∀ x, RX x} {G : P.F → P.F}

variable (cf wf c kc k₀ k₁ M mat) in
def PubFine : Prop := ∀ s o m w O, PubInv (c := c) (kc := kc) wf cf k₀ k₁ M mat s (wordsV w.val) → Cost.Short (ofMsg m) →
  ((omuProgram cf cx).code s o m w O).asked.length ≤ Env.fuel

variable (F) (ok : ConfOk (kc := kc) cf) (hP : PubFine c kc wf cf k₀ k₁ M mat)
include F ok hP

theorem pub_step (H : Fun2) {s ws} (i : PubInv (c := c) (kc := kc) wf cf k₀ k₁ M mat s ws) {o l} (hl : Cost.Short l)
    (hw : ws.length < 2 ^ 31) {p : alloc.vec.Vec U64 → omu.Phase × act.Act → Prop}
    (hp : ∀ m w, wordsV w.val = ws → WP.spec (@omu.step (Hasher.oracle H.1) cf cx s o m w) (p w)) :
    ∃ w x, wordsV w.val = ws ∧ p w x ∧ ∀ j, ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) (j + 1) s false
      (o, l) ws).run (semF Gx) H = nextF cf dec enc Gx cx H j x := by
  obtain ⟨m, e1, e2⟩ := toMsg_some hl
  obtain ⟨w, e3, e⟩ := toVec_some (l := u64s ws) (by simpa using hw)
  have ew : wordsV w.val = ws := by rw [e, wordsV_u64s]
  obtain ⟨x, e4, e5⟩ := WP.spec_imp_exists (hp m w ew)
  exact ⟨w, x, ew, e5, fun j => runF_go (omuProgram cf cx) (m := (o, l)) Gx e1 e3 (i.total F ok o m w ew) H (hP s o m w H.1 (ew ▸ i) (e2 ▸ hl)) e4⟩

theorem go_dead (H : Fun2) (j) {m : Msg} (hm : Cost.Short m.2) :
    goF cf dec enc Gx cx H (j + 1) .Dead m = PMF.pure (some (.Dead, []), H) := by
  let _ := Hasher.oracle H.1
  obtain ⟨_, ⟨_, _⟩, -, ⟨r, rfl, rfl, e⟩, e'⟩ := pub_step (dec := dec) (enc := enc) (Gx := Gx) F ok hP H .dead
    (o := m.1) hm (by simp) fun m w _ => step_dead _ m w
  exact (e' j).trans ((next_return ..).trans (by rw [e]))

theorem go_puts {st} {p : publish.Published} (h1 : p.entries.val.length ≤ 2 ^ 23)
    (h2 : ∀ e ∈ p.entries.val, e.1.val.length ≤ 2 ^ 24) (h3 : p.pk.val.length ≤ 2 ^ 25) (d : ℕ) :
    ∀ i x j (H : Fun2), i + d = p.entries.val.length → d ≤ j → Put st p i x.1 x.2 →
      nextF cf dec enc Gx cx H j x = PMF.pure (some (.Ready (server st ⟨p.key, st.k1, .Empty, .Empty, .Empty⟩),
        [bytesV p.pk.val]), (putAll ((p.entries.val.drop i).map entV) H.1, H.2)) := by
  induction d with
  | zero =>
    rintro i ⟨ph, ac⟩ j H e - h
    obtain ⟨m, rfl, rfl, e'⟩ := (dif_neg (by omega)).mp h
    rw [next_return, e', List.drop_of_length_le (by omega)]; rfl
  | succ d ih =>
    rintro i ⟨ph, ac⟩ j H e hj h
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hi : i < p.entries.val.length := by omega
    obtain ⟨i', rfl, e1, rfl⟩ := (dif_pos hi).mp h
    obtain ⟨_, x, -, hx, e'⟩ := pub_step (dec := dec) (enc := enc) (Gx := Gx) F ok hP
      (update H.1 (entV p.entries.val[i]).1 (entV p.entries.val[i]).2, H.2) (.putting (st := st) (i := i') h1 h2 h3)
      (o := 0#u8) (l := []) ⟨by simp, by simp⟩ (by simp) (p := fun _ x => Put st p i'.val x.1 x.2)
      fun m w _ => putting_spec st p i'
    rw [List.drop_eq_getElem_cons hi]
    refine Eq.trans ?_ ((e' j).trans (ih (i + 1) x j _ (by omega) (by omega) (e1 ▸ hx)))
    simp only [nextF, Env.next, run_andThen]
    exact (congrArg (PMF.bind · _) ((run_map ..).trans ((congrArg (PMF.map _) (run_ask ..)).trans
      (PMF.pure_map ..)))).trans (PMF.pure_bind ..)

omit F ok hP in
/-- Both sides draw the same words. -/
theorem draw_bind {X' : Type} {RX' : X' → Type} {α} {G' : ∀ x : X', RX' x} (H : Fun2) (n : ℕ)
    {k : List Word → Upper X RX α} {k' : List Word → Upper X' RX' α}
    (e : ∀ ws, ws.length = n → (k ws).outF Gx H = (k' ws).outF G' H) :
    Upper.outF Gx (Cost.draw n >>= k) H = Upper.outF G' (Cost.draw n >>= k') H := by
  induction n generalizing k k' with
  | zero => exact e [] rfl
  | succ n ih =>
    have a : ∀ {X : Type} {RX : X → Type} (G : ∀ x, RX x) (k : List Word → Upper X RX α),
        Upper.outF G (Cost.draw (n + 1) >>= k) H = (PMF.uniformOfFintype Word).bind fun w =>
          Upper.outF G (Cost.draw n >>= fun ws => k (w :: ws)) H := fun G k => by
      simp only [Cost.draw, bind_assoc, bind_map_left, Upper.outF]
      rw [Comp.run_bind, Cost.op, run_ask]
      simp only [semF, PMF.bind_map, PMF.map_bind, Function.comp_def]
    rw [a, a]
    exact congrArg _ (funext fun w => ih fun ws l => e (w :: ws) (by simp [l]))

omit F ok hP in
theorem outF_congr {α β} {a b : Upper X RX α} {H} (e : a.run (semF Gx) H = b.run (semF Gx) H) (k : α → Upper X RX β) :
    Upper.outF Gx (a >>= k) H = Upper.outF Gx (b >>= k) H := by
  rw [Upper.outF, Upper.outF, Comp.run_bind, Comp.run_bind, e]

omit F ok hP in
theorem outF_pure {α β} {a : Upper X RX α} {H x H'} (e : a.run (semF Gx) H = PMF.pure (x, H')) (k : α → Upper X RX β) :
    Upper.outF Gx (a >>= k) H = (k x).outF Gx H' := by
  rw [Upper.outF, Upper.outF, Comp.run_bind, e, PMF.pure_bind]

/-- The part of `after` that follows the draws. -/
noncomputable def afterDraws {S : Suite} {Z : Seeding S} (β : Bridge Bytes Block Z.Q Z.R)
    (Y : Cost.Parts S) (D : S.Pub → U S Bool) (M : S.P.MatA) (mat : S.P.PubMat) (ws : List (List Word)) : U S Bool := do
  let some (pk, π, E) ← lower β (Suite.OwnM.hon (Y.publish M mat ws)) | Pure.pure false
  E.reverse.forM (setQ β)
  let kid ← lower β (Suite.OwnM.hon (Suite.hash (.kid pk π)))
  D ⟨pk, π, kid, M⟩

variable {D : (C.full c kc).Pub → U (C.full c kc) Bool} {K : Option ((omuProgram cf cx).σ × List Bytes) → Upper X RX (Option Bool)}
  (hD : ∀ H, (K (some (.Dead, []))).outF Gx H = PMF.pure (some false))
  (hK : ∀ (k : (C.full c kc).Pub) sv H, F.Sv k k₀ k₁ sv (fun _ => 0, fun _ _ => none, []) → sv.count.ok = false →
    (K (some (.Ready sv, [(wc C c kc).pk (k.pk, k.π)]))).outF Gx H = Upper.outF (shifted G k₁) (some <$> D k) H)
include hD hK

theorem go_coins {st} (hst : Reduce.StartRep wf st k₀ k₁ M mat) (H : Fun2) (d : ℕ) :
    ∀ (cs : alloc.vec.Vec (alloc.vec.Vec U64)) (ws : List Word) j, cs.val.length + d = 4 → 2 ^ 23 + d < j →
      cs.val.map (·.val.length) ++ [ws.length] = (partsOf C c kc cf).sizes.take (cs.val.length + 1) →
      Upper.outF Gx ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) j (.Coins st cs) false (0#u8, []) ws >>= K) H =
      Upper.outF (shifted G k₁) (draws ((partsOf C c kc cf).sizes.drop (cs.val.length + 1)) >>= fun r =>
        some <$> afterDraws (bridge h (proofBytes h f)) (partsOf C c kc cf) D M mat
          (cs.val.map (fun v => wordsV v.val) ++ ws :: r)) H := by
  have sz : ∀ n ∈ (partsOf C c kc cf).sizes, n < 2 ^ 31 := by
    have := ok.fit; simp only [Consts.parts, List.forall_mem_cons]; simp; omega
  have short : ∀ {cs : alloc.vec.Vec (alloc.vec.Vec U64)} {ws : List Word}, cs.val.map (·.val.length) ++ [ws.length] =
      (partsOf C c kc cf).sizes.take (cs.val.length + 1) → ws.length < 2 ^ 31 :=
    fun e => sz _ (List.mem_of_mem_take (by rw [← e]; simp))
  let _ := Hashing.oracle H.1
  induction d with
  | succ d ih =>
    intro cs ws j e hj hl
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨w, ⟨_, _⟩, ew, ⟨cs', n, rfl, e1, rfl, e2⟩, e'⟩ := pub_step (dec := dec) (enc := enc) (Gx := Gx) F ok hP H
      (.coins hst (by omega) hl) (o := 0#u8) (l := []) ⟨by simp, by simp⟩ (short hl)
      fun m w _ => step_coins F ok st cs _ m w (by omega)
    obtain ⟨lt, e2⟩ := List.getElem?_eq_some_iff.1 e2
    refine (outF_congr (e' j) K).trans ?_
    rw [List.drop_eq_getElem_cons lt, e2]
    simp only [Env.next, words_eq, draws, bind_assoc, bind_map_left]
    refine draw_bind H n.val fun ws' l => ?_
    have := ih cs' ws' j (by simp [e1]; omega) (by omega) (by
      rw [e1, List.length_append, List.length_singleton, List.take_succ_eq_append_getElem lt, ← hl, e2, ← l, ← ew]
      simp [wordsV])
    simpa only [e1, List.length_append, List.length_singleton, List.map_append, List.map_singleton, ew,
      List.append_assoc, List.singleton_append] using this
  | zero =>
    intro cs ws j e hj hl
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have l4 : cs.val.length = 4 := e
    obtain ⟨w, ⟨ph, ac⟩, ew, ⟨r, er, hx⟩, e'⟩ := pub_step (dec := dec) (enc := enc) (Gx := Gx) F ok hP H
      (.coins hst (by omega) hl) (o := 0#u8) (l := []) ⟨by simp, by simp⟩ (short hl)
      (p := fun w x => ∃ r, ((C.seeded c kc).lift ((partsOf C c kc cf).publish M mat
        ((cs.val ++ [w]).map fun v => wordsV v.val))).val ((bridge h (proofBytes h f)).typedFn H.1) = some r ∧
        ((r = none ∧ ∃ m, x.1 = .Dead ∧ x.2 = .Return m ∧ ofMsg m = []) ∨
        ∃ p y, r = some y ∧ Published (F.L H.1) M mat p y ∧ Put st p 0 x.1 x.2))
      fun m w hw => by
        obtain ⟨r, er, hs⟩ := step_publish (F := F) ok H.1 hst cs 0#u8 m w (by
          rw [l4] at hl; simpa [← hw, wordsV, Consts.parts] using hl)
        exact WP.spec_mono hs fun x hx => ⟨r, er, hx⟩
    rw [List.map_append, List.map_singleton, ew] at er
    have e1 := runF_lower_val (bridge h (proofBytes h f)) (shifted G k₁) (Suite.OwnM.hon _) H
      (((Seeding.val_lift _ _).trans (Suite.val_at_hon ..)).trans ((Seeding.val_lift _ _).symm.trans er))
    rw [l4, show (partsOf C c kc cf).sizes.drop (4 + 1) = [] from rfl, draws, pure_bind]
    unfold afterDraws
    rw [_root_.map_bind]
    refine (outF_congr (e' j) K).trans (Eq.trans ?_ (outF_pure e1 _).symm)
    rcases hx with ⟨rfl, m, rfl, rfl, e2⟩ | ⟨p, ⟨pk, π, E⟩, rfl, hp, hx⟩
    · refine (outF_pure (next_return ..) K).trans ?_
      rw [e2]; exact (hD H).trans (PMF.pure_map Prod.fst (some false, H)).symm
    · refine (outF_pure (go_puts F ok hP hp.count hp.short hp.pkLen _ 0 (ph, ac) j H (zero_add _)
        (by have := hp.count; omega) hx) K).trans ?_
      rw [List.drop_zero, hp.puts, hp.pk]
      have e2 := runF_lower_val (bridge h (proofBytes h f)) (shifted G k₁) (Suite.OwnM.hon (Suite.hash (.kid pk π)))
        (setAll (bridge h (proofBytes h f)) E H.1, H.2)
        (((Seeding.val_lift _ _).trans (Suite.val_at_hon ..)).trans ((Seeding.val_lift _ _).symm.trans hp.kid))
      simp only [_root_.map_bind]
      refine Eq.trans ?_ ((outF_pure (run_setAll _ _ E H) _).trans (outF_pure e2 _)).symm
      obtain rfl : pk.mat = mat := hp.mat_eq
      refine hK ⟨pk, π, digestV p.key.kid, M⟩ _ _ ⟨.of (O := H.1) ?_, hst.k0⟩ rfl
      exact (WP.spec_ok (⟨p.key, st.k1, .Empty, .Empty, .Empty⟩ : serve.State)).1 (begin_spec (E := F.env H.1) (k := ⟨pk, π, digestV p.key.kid, M⟩)
        (extLink F.ha (F.L H.1) (F.ok _) 0 (.pure 0)) hp.key hst.k1)

/-- **From `Undone` on, the driver plays `afterK`**, for a continuation `K` that rejects after
`Dead` and serves after `Ready`. -/
theorem go_undone {st} (hst : Reduce.StartRep wf st k₀ k₁ M mat) (H : Fun2) {j} (hj : 2 ^ 24 ≤ j) :
    Upper.outF Gx ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) j (.Undone st) false (0#u8, []) [] >>= K) H =
    Upper.outF (shifted G k₁) (some <$> afterK (bridge h (proofBytes h f)) (partsOf C c kc cf) D M mat) H := by
  let _ := Hashing.oracle H.1
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨w, ⟨_, _⟩, -, ⟨n, rfl, rfl, e2⟩, e'⟩ := pub_step (dec := dec) (enc := enc) (Gx := Gx) F ok hP H
    (.undone hst) (o := 0#u8) (l := []) ⟨by simp, by simp⟩ (by simp) fun m w _ => step_undone F ok st _ m w
  obtain ⟨lt, e2⟩ := List.getElem?_eq_some_iff.1 e2
  have a : afterK (bridge h (proofBytes h f)) (partsOf C c kc cf) D M mat =
      draws ((partsOf C c kc cf).sizes.drop 0) >>= afterDraws (bridge h (proofBytes h f)) (partsOf C c kc cf) D M mat := by
    simp only [afterK, ← lower_hon]; rfl
  refine (outF_congr (e' j) K).trans ?_
  rw [a, List.drop_eq_getElem_cons lt, e2]
  simp only [Env.next, words_eq, draws, bind_assoc, bind_map_left, _root_.map_bind]
  refine draw_bind H n.val fun ws l => ?_
  exact go_coins F ok hP hD hK hst H 4 (alloc.vec.Vec.new _) ws j rfl (by omega) (by
    rw [l, ← e2]; rfl)

end Sylvanite.Impl
