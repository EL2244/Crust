import Meta.Num
import Sylvanite.Proof.Impl.ReduceOmuStep
import Sylvanite.Proof.Impl.ReduceExt
import Sylvanite.Proof.Impl.ReducePub
/-! An invariant of the serving phases that does not depend on the hash function. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix Function

namespace Sylvanite.Impl
open Params Hash Cost Nizk Consts
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {b₀ : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C b₀))] [Fintype (Kx e b₀)]
  {c : ClientCfg P (Kx e b₀)} {kc : KeyCfg P} (wf : Ctx.WF cx C) (h : C.Fits) (f : ProofFits c kc)

/-- A link for every hash function, all reading the key matrix in the same way. -/
structure Links where
  L : ∀ O, @Link O (Hashing.oracle O) _ _ _ _ _ _ _ _ _ wf h f
  ha : ClAgrees cx.s c
  pa : PkAgrees cx.s suites.COS_T kc
  po : PkLinkOk C kc
  ok : ∀ O, letI := Hashing.oracle O; Link.MxOk (L O)
  mx : ∀ O mx K, KeyMat C.logN wf.rg.root cx.pa.shape mx (keyM K) →
    @NizkLink.Mx O (Hashing.oracle O) _ _ _ _ _ _ _ (@Link.nz O (Hashing.oracle O) _ _ _ _ _ _ _ _ _ _ _ _ (L O)) mx K

variable {wf h f} (F : Links wf h f)

noncomputable abbrev Links.env (O) : @Env O (Hashing.oracle O) := @Link.env O (Hashing.oracle O) _ _ _ _ _ _ _ _ _ _ _ _ (F.L O)

theorem Links.hH (O) : @Env.H O (Hashing.oracle O) (F.env O) = (bridge h (proofBytes h f)).typedFn O := rfl

variable (cf : omu.Conf) (k : (C.full c kc).Pub) (k₀ : P.F) (k₁ : Fin P.e → P.F)

def Links.St (s : serve.State) (t : St (C.full c kc)) : Prop :=
  ∀ O, @Env.StRep O (Hashing.oracle O) (F.env O) (Ix C c kc) s k k₁ t

variable {F k k₁} in
theorem Links.St.of {O s t} (r : @Env.StRep O (Hashing.oracle O) (F.env O) (Ix C c kc) s k k₁ t) :
    F.St k k₁ s t := fun O' => by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, r2, r3, r4, r5, r6, r7, r8⟩ := r
  let _ := Hashing.oracle O'
  exact ⟨⟨a1, a2, a3, a4, a5, F.mx O' _ _ (F.ok O _ _ a6)⟩, r2, r3, r4, r5, r6, r7, r8⟩

theorem Links.req (O O') (rq) : @Env.reqBytes O (Hashing.oracle O) (F.env O) rq =
    @Env.reqBytes O' (Hashing.oracle O') (F.env O') rq := by
  have := fun O => @Link.encCl O (Hashing.oracle O) _ _ _ _ _ _ _ _ _ _ _ _ (F.L O)
  exact congrArg (fun g => Consts.encRequest rq.ct (g rq.π)) ((this O).trans (this O').symm)

/-- A server between two calls: its state represents `t` and its `k0` represents `k₀`. -/
structure Links.Sv (sv : omu.Server) (t : Cost.St (C.full c kc)) : Prop where
  st : F.St k k₁ sv.s t
  k0 : Fp.Rep P.p sv.k0 k₀

/-- Counters are at most `n`, and at most `l` more pairs of the forgery will be tested. -/
def Links.Good (n l : ℕ) (sv : omu.Server) : Prop :=
  (∃ t, F.Sv k k₀ k₁ sv t ∧ ∀ b, t.1 b ≤ n) ∧ (sv.count.ok = false ∨
    (sv.tag.val.length < 65535 ∧ sv.count.left.val ≤ l ∧ ∃ m done, TallyRep sv.count m done))

/-- State and input during a call that raises the counters by at most `d`, leaves at most `l` pairs
to test and has at most `r` steps left. -/
inductive Links.Inv (n : ℕ) : ℕ → ℕ → ℕ → omu.Phase → U8 → List Bytes → Prop
  | hash {l sv b} : F.Good k k₀ k₁ n l sv → Inv n l 0 1 (.Ready sv) 1#u8 [b]
  | eval {l sv info req} : F.Good k k₀ k₁ n l sv → n < 2 ^ 64 →
      Inv n l 1 (P.nMain + P.nChk + 1) (.Ready sv) 2#u8 [info, req]
  | check {l sv info input d} : F.Good k k₀ k₁ n l sv → Inv n l 0 2 (.Ready sv) 3#u8 [info, input, encD d]
  | tag {l sv info} : F.Good k k₀ k₁ n l sv → n < 2 ^ 64 → Inv n (n * P.nMain + 1) 0 1 (.Ready sv) 4#u8 [info]
  | pair {l sv x d} : F.Good k k₀ k₁ n (l + 1) sv → Inv n l 0 2 (.Ready sv) 5#u8 [x, encD d]
  | late {sv x d} : F.Good k k₀ k₁ n 0 sv → Inv n 0 0 1 (.Ready sv) 5#u8 [x, encD d]
  | done {l sv m} : F.Good k k₀ k₁ n l sv → Inv n l 0 1 (.Ready sv) 6#u8 m
  | asking {l sv msg sl pts ans} {j : Usize} {tag : (C.full c kc).H.Tag} {rq : (C.full c kc).Request}
      {p : (P.Slot → P.F) × (P.Slot → P.F)} {xs a : P.Slot → P.F} {i} (hi : i < P.nMain + P.nChk) {o} :
      F.Good k k₀ k₁ n l sv → n < 2 ^ 64 →
      (∀ O, @Mid O (Hashing.oracle O) (F.env O) msg sl pts tag rq p xs) → j.val = i + 1 →
      bytesV ans.val = encTo a i →
      Inv n l 1 (P.nMain + P.nChk - i) (.Asking sv msg sl pts ans j) o [encF (a ⟨i, hi⟩)]
  | judging {l sv} {info input : alloc.vec.Vec U8} {out last o} {y : P.F} : F.Good k k₀ k₁ n l sv →
      info.val.length < 65535 ∧ input.val.length < 65535 →
      Inv n l 0 1 (.Judging sv info input out last) o [encF y]

/-- The call returns, or asks for a symbol and goes on with any answer. -/
def Links.Next (n l d r : ℕ) (ph : omu.Phase) (ac : act.Act) : Prop :=
  (∃ sv m, ph = .Ready sv ∧ ac = .Return m ∧ F.Good k k₀ k₁ (n + d) l sv ∧ size (ofMsg m) ≤ 137 + d * 2 ^ 17) ∨
  ∃ x r', r' < r ∧ Asks cf k₀ x ac ∧ (∀ sv, ph ≠ .Ready sv) ∧ ∀ y : P.F, F.Inv k k₀ k₁ n l d r' ph 0#u8 [encF y]

variable {F cf k k₀ k₁}

theorem encTo_update {n} (a : Fin n → P.F) {i} (hi : i < n) (y) : encTo (update a ⟨i, hi⟩ y) i = encTo a i := by
  unfold encTo
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have : j < i := by simp at h1; omega
  simp only [List.getElem_take, List.getElem_ofFn]
  exact update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega) ..

theorem Links.mid {O msg sl pts tag rq p xs} (m : @Mid O (Hashing.oracle O) (F.env O) msg sl pts tag rq p xs) (O') :
    @Mid O' (Hashing.oracle O') (F.env O') msg sl pts tag rq p xs := by
  obtain ⟨a, b, d⟩ := m
  let _ := Hashing.oracle O'
  exact ⟨F.req O O' rq ▸ a, b, d⟩

theorem Links.asked {O n l sv t msg sl pts tag rq p xs a j ph ac} (g : F.Good k k₀ k₁ n l sv) (hn : n < 2 ^ 64)
    (ht : ∀ b, t.1 b ≤ n) (m : @Mid O (Hashing.oracle O) (F.env O) msg sl pts tag rq p xs)
    (h : @Asked O (Hashing.oracle O) (F.env O) (Ix C c kc) cf sv k k₀ k₁ t msg sl pts tag rq p xs a j ph ac) :
    F.Next cf k k₀ k₁ n l 1 (P.nMain + P.nChk + 1 - j) ph ac := by
  unfold Asked at h
  split_ifs at h with hj
  · obtain ⟨ans, j', rfl, e1, e2, e3⟩ := h
    refine .inr ⟨_, P.nMain + P.nChk - j, ?_, e3, nofun, fun y => ?_⟩; rotate_left
    · have := Links.Inv.asking (P := P) (F := F) (a := update (β := fun _ => P.F) (α := P.Slot) a ⟨j, hj⟩ y)
        (o := 0#u8) hj g hn (F.mid m) e1 (e2.trans (encTo_update (P := P) a hj y).symm)
      exact (update_self (β := fun _ => P.F) (α := P.Slot) ⟨j, hj⟩ y a) ▸ this
    · change j < P.nMain + P.nChk at hj; omega
  · obtain ⟨s, m, r, rfl, rfl, e1, -, e2⟩ := h
    obtain ⟨⟨t', g1, -⟩, g2⟩ := g
    refine .inl ⟨_, _, rfl, rfl, ⟨⟨_, ⟨.of e2, g1.k0⟩, fun b => ?_⟩, g2⟩, ?_⟩
    · dsimp only; rw [update_apply]; split_ifs
      exacts [Nat.succ_le_succ (ht _), (ht _).trans (Nat.le_succ _)]
    · have := wf.num.small
      rw [e1]
      simp only [size, Consts.encResponse, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_append, length_encFs]
      have l : ∀ o : Option Digest, ((o.map fun d => encD d).getD []).length ≤ num(digestBytes) := fun o => by cases o <;> simp
      exact le_trans (b := num(fpBytes) * P.nMain + num(digestBytes) + 1) (Nat.succ_le_succ (Nat.add_le_add_left (l r.hc) _)) (by omega)

theorem Links.tested {O n l sv G last b ph ac} (g : F.Good k k₀ k₁ n l sv)
    (h : @Tested O (Hashing.oracle O) (F.env O) cf sv k₀ G last b ph ac) : F.Next cf k k₀ k₁ n l 0 2 ph ac := by
  rcases h with ⟨-, m, rfl, rfl, e⟩ | ⟨info, input, out, x, rfl, h, hl, -⟩
  · obtain ⟨⟨t, g1, g2⟩, g3⟩ := g
    exact .inl ⟨_, _, rfl, rfl, ⟨⟨t, ⟨g1.st, g1.k0⟩, g2⟩, g3⟩, by simp [e, size]⟩
  · exact .inr ⟨x, 1, by omega, h, nofun, fun y => .judging g hl⟩

theorem size_yes (b) : size (yes b) ≤ 137 + 0 * 2 ^ 17 := by cases b <;> simp [size, yes]

/-- Under every hash function a step does not panic and ends in `Next`. -/
theorem Links.Inv.step {n l d r s o ms} (h : F.Inv k k₀ k₁ n l d r s o ms) (O) (m : RMsg) (hm : ofMsg m = ms) (w) :
    @omu.step (Hasher.oracle O) cf cx s o m w ⦃ ph ac => F.Next cf k k₀ k₁ n l d r ph ac ⦄ := by
  let _ := Hashing.oracle O
  cases h with
  | hash g =>
    obtain ⟨⟨t, g1, g2⟩, g3⟩ := g
    refine WP.spec_mono (on_hash_spec cf (extLink F.ha (F.L O) (F.ok O) 0 (.pure 0)) (g1.st O) m w hm) ?_
    rintro ⟨ph, ac⟩ ⟨s, r, rfl, rfl, e1, e2⟩
    exact .inl ⟨_, _, rfl, rfl, ⟨⟨_, ⟨.of e2, g1.k0⟩, g2⟩, g3⟩, by simp [e1, size, length_bytes]⟩
  | eval g hn =>
    obtain ⟨t, g1, g2⟩ := g.1
    refine WP.spec_mono (step_eval cf (extLink F.ha (F.L O) (F.ok O) 0 (.pure 0)) (F.L O).wfCl (g1.st O) g1.k0 m w hm
      ((g2 _).trans_lt hn)) ?_
    rintro ⟨ph, ac⟩ (⟨rfl, ⟨r, rfl, e⟩, -⟩ | ⟨sl, pts, tag, rq, hv, p, -, -, -, h1, h2⟩)
    · exact .inl ⟨_, _, rfl, rfl, ⟨⟨t, g1, fun b => (g2 b).trans (Nat.le_succ _)⟩, g.2⟩, by simp [e, size]⟩
    · exact F.asked g hn g2 h1 (h2 0)
  | check g =>
    obtain ⟨t, g1, g2⟩ := g.1
    exact WP.spec_mono (step_check (E := F.env O) cf (F.hH O) id (g1.st O) g1.k0 m w hm)
      fun _ => F.tested g
  | tag g hn =>
    obtain ⟨t, g1, g2⟩ := g.1
    refine WP.spec_mono (step_tag (E := F.env O) cf (g1.st O) m w hm ((g2 _).trans_lt hn)) ?_
    rintro ⟨ph, ac⟩ ⟨tag, count, r, rfl, rfl, e1, e2, e3⟩
    refine .inl ⟨_, _, rfl, rfl, ⟨⟨t, ⟨g1.st, g1.k0⟩, g2⟩, ?_⟩, by simp [e1, size]⟩
    split_ifs at e3 with c
    refine .inr ⟨by rwa [← e2, length_bytesV] at c, ?_, _, _, e3⟩
    · exact (Nat.le_add_right _ _).trans (e3.left.trans_le (Nat.succ_le_succ (Nat.mul_le_mul_right _ (g2 _))))
    · exact .inl e3
  | @pair _ sv _ _ g =>
    obtain ⟨⟨t, g1, g2⟩, g3 | ⟨g4, g5, n', done, g3⟩⟩ := g
    · refine WP.spec_mono (step_pair_dead cf g3 m w hm) ?_
      rintro ⟨ph, ac⟩ ⟨count, r, rfl, rfl, e1, e2⟩
      exact .inl ⟨_, _, rfl, rfl, ⟨⟨t, ⟨g1.st, g1.k0⟩, g2⟩, .inl e2⟩, by simp [e1, size]⟩
    · refine WP.spec_mono (step_pair (E := F.env O) cf (F.hH O) id (g1.st O) g1.k0 g3 m w hm) ?_
      rintro ⟨ph, ac⟩ ⟨count, e⟩
      split_ifs at e
      · exact F.tested (sv := { sv with count }) ⟨⟨t, ⟨g1.st, g1.k0⟩, g2⟩, .inr ⟨g4, by
          have := e.1.left; have := g3.left; simp at *; omega, _, _, e.1⟩⟩ e.2
      · obtain ⟨r, rfl, rfl, e1, e2⟩ := e
        exact .inl ⟨_, _, rfl, rfl, ⟨⟨t, ⟨g1.st, g1.k0⟩, g2⟩, .inl e2⟩, by simp [e1, size]⟩
  | late g =>
    obtain ⟨⟨t, g1, g2⟩, g3 | ⟨g4, g5, n', done, g3⟩⟩ := g
    · refine WP.spec_mono (step_pair_dead cf g3 m w hm) ?_
      rintro ⟨ph, ac⟩ ⟨count, r, rfl, rfl, e1, e2⟩
      exact .inl ⟨_, _, rfl, rfl, ⟨⟨t, ⟨g1.st, g1.k0⟩, g2⟩, .inl e2⟩, by simp [e1, size]⟩
    · refine WP.spec_mono (step_pair (E := F.env O) cf (F.hH O) id (g1.st O) g1.k0 g3 m w hm) ?_
      rintro ⟨ph, ac⟩ ⟨count, e⟩
      rw [if_neg (by have := g3.left; omega)] at e
      obtain ⟨r, rfl, rfl, e1, e2⟩ := e
      exact .inl ⟨_, _, rfl, rfl, ⟨⟨t, ⟨g1.st, g1.k0⟩, g2⟩, .inl e2⟩, by simp [e1, size]⟩
  | done g =>
    refine WP.spec_mono (step_end cf m w) ?_
    rintro ⟨ph, ac⟩ ⟨r, rfl, rfl, e⟩
    exact .inl ⟨_, _, rfl, rfl, g, e ▸ size_yes _⟩
  | asking hi g hn hM hj ha =>
    obtain ⟨t, g1, g2⟩ := g.1
    refine WP.spec_mono (step_asking (E := F.env O) cf (g1.st O) g1.k0 (hM O) ((g2 _).trans_lt hn) _ _ hi hj ha _ m w hm) ?_
    rintro ⟨ph, ac⟩ h
    have := F.asked g hn g2 (hM O) h
    rwa [Nat.add_sub_add_right] at this
  | judging g _ =>
    obtain ⟨⟨t, g1, g2⟩, g3⟩ := g
    refine WP.spec_mono (step_judging cf _ m w hm fun ans ha =>
      judge_spec (E := F.env O) (g1.st O) _ _ ans _ ha) ?_
    rintro ⟨ph, ac⟩ ⟨r, rfl, rfl, e⟩
    exact .inl ⟨_, _, rfl, rfl, ⟨⟨t, ⟨g1.st, g1.k0⟩, g2⟩, g3⟩, e ▸ size_yes _⟩

end Sylvanite.Impl
