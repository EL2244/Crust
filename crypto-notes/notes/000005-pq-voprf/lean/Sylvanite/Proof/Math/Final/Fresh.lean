import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Final.Setting
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Protocol.Bytes.Kid
/-! Two keys from fresh seeds have different references, unless two digests collide. -/
open ENNReal PMF
namespace Sylvanite.Final
open Suite Seeding Privacy Model
open _root_.Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

namespace Fresh

abbrev Ent (C : Consts P) (N : Proofs P C.hashes) := Σ q, (C.seeding N).XR q

/-- The digest in an answer on which the key id depends. -/
def dig : Ent C N → Option Digest
  | ⟨.kid0 .., r⟩ => some r
  | ⟨.kid1 _, r⟩ => some r
  | ⟨.kseed .., r⟩ => some r
  | ⟨.ktape _, r⟩ => some r.1
  | _ => none

def Coll (X : List (Ent C N)) : Prop :=
  ∃ e ∈ X, ∃ e' ∈ X, e.1 ≠ e'.1 ∧ dig e ≠ none ∧ dig e = dig e'

def wX : (C.seeding N).Q → ℕ := Sum.elim (fun _ => 0) fun _ => 1

theorem pr_dig (x : (C.seeding N).XQ) (l : List Digest) :
    Pr (unif (C.seeding N).XR x) (fun r => ∃ d ∈ l, dig ⟨x, r⟩ = some d) ≤
      l.length / (Fintype.card Digest : ℝ≥0∞) := by
  have h := pr_mem_le l
  cases x
  case ktape σ =>
    rw [← Sample.uniform_map_fst (β := Consts.KeyId P → Strm C.B), Pr_map] at h
    exact (Pr_mono _ fun r _ ⟨d, hd, e⟩ => by cases e; exact hd).trans h
  case kid0 | kid1 | kseed => exact (Pr_mono _ fun r _ ⟨d, hd, e⟩ => by cases e; exact hd).trans h
  all_goals exact (pr_eq_zero fun r _ ⟨d, _, e⟩ => by cases e).le.trans zero_le

theorem coll_le {α} {c : (C.seeding N).M α} {n : ℕ} (hc : c.Cost wX n) :
    Pr (c.run (C.seeding N).rom (C.seeding N).noLogs) (fun o => Coll o.2.2) ≤
      n * (n / (Fintype.card Digest : ℝ≥0∞)) := by
  refine run_hazard (fun m (u : (C.seeding N).Logs) => u.2.length + m ≤ n) (fun u => Coll u.2)
    ?_ ?_ hc hc _ (by simp) (by simp [Coll])
  · rintro (q | x) m u hI - o ho <;> refine .inr ?_
    · rw [rom_b, mem_support_map_iff] at ho
      obtain ⟨a, -, rfl⟩ := ho; simpa [wX] using hI
    · rw [rom_x, mem_support_map_iff] at ho
      obtain ⟨a, ha, rfl⟩ := ho
      have := run_ro_length (unif (C.seeding N).XR) (Cost.ask (w := fun _ => 1) x) u.2 a
        (by simpa using ha)
      simp only [wX, Sum.elim_inr] at hI; dsimp only; omega
  · rintro (q | x) m u hI hb
    · rw [rom_b, Pr_map]; exact (pr_eq_zero fun _ _ => hb).le.trans zero_le
    rw [rom_x, Pr_map]
    cases e : u.2.get x with
    | some r =>
      rw [ro_of_some _ e]
      exact (pr_eq_zero fun o ho => by simp at ho; subst ho; exact hb).le.trans zero_le
    | none =>
      rw [ro_of_none _ e, Pr_map]
      refine (Pr_mono _ fun r _ hr => ?_).trans ((pr_dig x (u.2.filterMap dig)).trans ?_)
      · obtain ⟨a, ha, b, hb', hne, h0, hd⟩ := hr
        obtain ⟨d, hd0⟩ := Option.ne_none_iff_exists'.1 h0
        rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hb' with rfl | hb'
        · exact absurd rfl hne
        · exact ⟨d, List.mem_filterMap.2 ⟨b, hb', hd ▸ hd0⟩, hd0⟩
        · exact ⟨d, List.mem_filterMap.2 ⟨a, ha, hd0⟩, hd ▸ hd0⟩
        · exact absurd ⟨a, ha, b, hb', hne, h0, hd⟩ hb
      · have := List.length_filterMap_le dig u.2
        simp only [wX, Sum.elim_inr, Nat.cast_one, one_mul]
        gcongr; omega

/-- Notes the extra queries with their answers. -/
noncomputable def note : ∀ q : (C.seeding N).Q, List (Ent C N) →
    (C.seeding N).M ((C.seeding N).R q × List (Ent C N))
  | .inl q, l => (·, l) <$> ask (Q := (C.seeding N).Q) (R := (C.seeding N).R) (.inl q)
  | .inr x, l => (fun r => (r, ⟨x, r⟩ :: l)) <$> extra x

theorem note_sub {α} (c : (C.seeding N).M α) (u : (C.seeding N).Logs) :
    ∀ o ∈ ((c.sim note []).run (C.seeding N).rom u).support, o.1.2 ⊆ o.2.2 := by
  intro o ho
  rw [run_sim, mem_support_map_iff] at ho
  obtain ⟨a, ha, rfl⟩ := ho
  refine run_inv _ (fun s : List (Ent C N) × (C.seeding N).Logs => s.1 ⊆ s.2.2) ?_ c _
    (List.nil_subset _) a ha
  rintro (q | x) s hs o ho
  · simp only [compose, note, run_map, run_ask, rom_b, mem_support_map_iff] at ho
    obtain ⟨_, ⟨_, ⟨b, -, rfl⟩, rfl⟩, rfl⟩ := ho; exact hs
  · simp only [compose, note, extra, run_map, run_ask, rom_x, mem_support_map_iff] at ho
    obtain ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩ := ho
    exact List.cons_subset.2 ⟨Log.mem_of_get (ro_get _ hb), List.Subset.trans hs (ro_suffix _ hb).subset⟩

abbrev Made (C : Consts P) (N : Proofs P C.hashes) := Option (Fin P.keyTries × (C.suite N).ServerKey)

/-- The queries that lead from the seed to the key id, asked again. -/
noncomputable def chain (s : Digest) : Made C N → (C.seeding N).M Unit
  | none => pure ()
  | some (a, k) => do
    let σ ← extra (Z := C.seeding N) (.kseed a s)
    let _ ← extra (Z := C.seeding N) (.ktape σ)
    let d ← extra (Z := C.seeding N) (.kid1 k.pk)
    let d' ← extra (Z := C.seeding N) (.kid2 k.π)
    let _ ← extra (Z := C.seeding N) (.kid0 d d')
    pure ()

noncomputable def two (s s' : Digest) : (C.seeding N).M (Bool × List (Ent C N)) := do
  let k ← (C.seeding N).keyGen s
  let k' ← (C.seeding N).keyGen s'
  (fun o => (decide (s = s'), o.2)) <$> (chain s k >>= fun _ => chain s' k').sim note []

noncomputable def pair : (C.seeding N).M (Bool × List (Ent C N)) := do
  let s ← coin (uniformOfFintype Digest)
  let s' ← coin (uniformOfFintype Digest)
  two s s'

theorem cost_x (x : (C.seeding N).XQ) : (extra x).Cost wX 1 := Cost.ask (w := wX) (.inr x)

theorem cost_chain (s) (k : Made C N) : (chain s k).Cost wX 5 := by
  rcases k with _ | ⟨a, k⟩
  · exact .pure _ _
  exact (cost_x _).bind (m := 4) fun _ => (cost_x _).bind (m := 3) fun _ =>
    (cost_x _).bind (m := 2) fun _ => (cost_x _).bind (m := 1) fun _ =>
    (cost_x _).bind (m := 0) fun _ => .pure _ _

def wKid : (C.suite N).Q → ℕ | .inl (.kid ..) => 3 | _ => 0

theorem cost_firstSome {Q R T α} {w : Q → ℕ} {c : T → Comp Q R (Option α)} {m}
    (h : ∀ t, (c t).Cost w m) (l : List T) : (firstSome c l).Cost w (l.length * m) := by
  induction l with
  | nil => exact .pure _ _
  | cons t l ih =>
    refine .bind' (m := l.length * m) (h t) (fun o => ?_) (by simp [Nat.succ_mul, add_comm])
    cases o
    exacts [ih, .pure _ _]

theorem cost_keyGen (s) : ((C.seeding N).keyGen s).Cost wX (5 * P.keyTries) := by
  refine .bind' (n := P.keyTries * 1 + P.keyTries * 1)
    (m := (List.finRange P.keyTries).length * 3)
    (.bind (cost_forFin fun _ => cost_x _) fun _ => cost_forFin fun _ => cost_x _)
    (fun ts => Cost.subst (w := wKid) (fun q => ?_) (cost_firstSome (fun a => Cost.map ?_ _) _))
    (by simp; omega)
  · rcases q with (_ | _ | _ | _ | _ | _) | q
    case inl.kid =>
      exact (cost_x _).bind (m := 2) fun _ => (cost_x _).bind (m := 1) fun _ => cost_x _
    all_goals exact Cost.ask (w := wX) (.inl _)
  refine .bind' (m := 3) (Cost.ask (w := wKid) _) (fun r => ?_) le_rfl
  dsimp only
  split
  · split_ifs
    · split
      · refine .bind' (m := 3) (Cost.subst (w := fun _ => 0) (fun _ => Cost.ask (w := wKid) (.inr (.inr _))) (Cost.zero _)) (fun π => ?_) le_rfl
        split
        exacts [.bind' (Cost.ask (w := wKid) _) (fun _ => .pure _ 0) le_rfl, .pure _ _]
      · exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

theorem cost_pair : (pair (C := C) (N := N)).Cost wX (10 * P.keyTries + 10) := by
  refine .sample _ _ _ fun s => .sample _ _ _ fun s' => ?_
  show (two s s').Cost _ _
  unfold two
  refine .bind' (m := 5 * P.keyTries + 10) (cost_keyGen s) (fun k => (cost_keyGen s').bind fun k' =>
    Cost.map (Cost.sim (w := wX) ?_ ((cost_chain s k).bind fun _ => cost_chain s' k') _) _) (by omega)
  rintro (q | x) l
  exacts [(Cost.ask (w := wX) (.inl q)).map _, (cost_x x).map _]

theorem pair_le : Pr ((pair (C := C) (N := N)).run (C.seeding N).rom (C.seeding N).noLogs)
    (fun o => o.1.1 = true ∨ Coll o.1.2) ≤
    (1 + (10 * P.keyTries + 10 : ℕ) ^ 2) / 2 ^ num(digestBits) := by
  refine (Pr_or ..).trans ?_
  rw [ENNReal.add_div, ← Nizk.KeyCfg.card_digest, sq, mul_div_assoc]
  refine add_le_add ?_ (le_trans (Pr_mono _ fun o ho h => ?_) (coll_le cost_pair))
  · refine Pr_bind_le _ _ _ fun s _ => le_trans (Pr_bind_le_add _ _ _ (· ∈ [s]) (ε := 0)
      (pr_mem_le [s]) fun s' hs => (pr_eq_zero fun o ho h => ?_).le) (by rw [add_zero, List.length_singleton, Nat.cast_one])
    change o ∈ ((two s s').run _ _).support at ho
    simp only [two, run_bind, run_map, mem_support_bind_iff, mem_support_map_iff] at ho
    obtain ⟨_, -, _, -, _, -, rfl⟩ := ho
    exact hs (by simpa [eq_comm] using h)
  · simp only [pair, run_bind, run_coin, two, run_map, mem_support_bind_iff,
      mem_support_map_iff] at ho
    obtain ⟨_, -, _, -, _, -, _, -, a, ha, rfl⟩ := ho
    obtain ⟨e, he, e', he', h⟩ := h
    exact ⟨e, note_sub _ _ a ha he, e', note_sub _ _ a ha he', h⟩

variable (T : Setting C N)
include T

theorem det_keyGen (s) : ((C.seeding N).keyGen s).Det := by
  have hf : ∀ {α τ} {c : τ → (C.suite N).M (Option α)} (_ : ∀ t, (c t).Det) l,
      (firstSome c l).Det := fun h l => by
    induction l with
    | nil => exact .pure _
    | cons t l ih => exact (h t).bind fun o => by cases o; exacts [ih, .pure _]
  have hx : ∀ x : (C.seeding N).XQ, (extra x).Det := fun _ => .ask _
  have ht : ((C.seeding N).keyTapes s).Det :=
    Det.bind (det_forFin fun a => hx (.kseed a s)) fun σ => det_forFin fun a => hx (.ktape (σ a))
  refine Det.bind ht fun ts => Det.subst (hf (fun a => Det.map ?_ _) _) fun q => ?_
  · refine Det.bind (.ask _) fun r => ?_
    dsimp only
    split
    · split_ifs
      · split
        · refine Det.bind (Det.subst (T.detPk ..) fun q => .ask (Q := (C.suite N).Q) (R := (C.suite N).R) (.inr (.inr q)))
            fun π => ?_
          cases π
          exacts [.pure _, Det.bind (.ask _) fun _ => .pure _]
        · exact .pure _
      · exact .pure _
    · exact .pure _
  · rcases q with (_ | _ | _ | _ | _ | _) | q
    case inl.kid => exact Det.bind (.ask _) fun _ => Det.bind (.ask _) fun _ => .ask _
    all_goals exact .ask _

omit T in
theorem seed_eq {H s a sk} (h : ((C.seeding N).keyGen s).val H = some (some (a, sk))) :
    sk.pk.seed = (keyTapeOf H s a).1 := by
  rw [val_keyGen] at h
  replace h := mem_of_val_firstSome h
  obtain ⟨a', -, h⟩ := h
  simp only [val_map, Option.map_eq_some_iff] at h
  obtain ⟨_, h, sk', rfl, e⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  generalize keyTapeOf H s a' = t at h ⊢
  simp only [Seeding.keyAttempt, val_bind, val_hash, Option.bind_some] at h
  split at h
  · split_ifs at h with hc
    · split at h
      · simp only [val_bind, val_liftPk, Option.bind_eq_some_iff] at h
        obtain ⟨_ | π, hπ, h⟩ := h
        · simp at h
        · simp at h; subst h; rfl
      · simp at h
    · simp at h
  · simp at h

/-- Equal ids from different seeds show a collision. -/
theorem two_val {H s s' a a' k k'} (h : ((C.seeding N).keyGen s).val H = some (some (a, k)))
    (h' : ((C.seeding N).keyGen s').val H = some (some (a', k'))) (e : k.kid = k'.kid) :
    ∃ o, (two s s').val H = some o ∧ (o.1 = true ∨ Coll o.2) := by
  let en : (C.seeding N).XQ → Ent C N := fun x => ⟨x, H (.inr x)⟩
  let l := fun s a (k : (C.suite N).ServerKey) =>
    [en (.kid0 (H (.inr (.kid1 k.pk))) (H (.inr (.kid2 k.π)))), en (.kid2 k.π), en (.kid1 k.pk),
      en (.ktape (H (.inr (.kseed a s)))), en (.kseed a s)]
  refine ⟨(decide (s = s'), l s' a' k' ++ l s a k), by simp only [two, val_bind, h, h', Option.bind_some]; rfl, ?_⟩
  by_contra hn
  obtain ⟨hs, hn⟩ := not_or.1 hn
  simp only [Coll, not_exists, not_and] at hn
  have key := fun x y hx hy d (h1 : dig x = some d) (h2 : dig y = some d) =>
    not_not.1 fun c => hn x hx y hy c (h1 ▸ nofun) (h1.trans h2.symm)
  have e0 := key (en (.kid0 (H (.inr (.kid1 k.pk))) (H (.inr (.kid2 k.π)))))
    (en (.kid0 (H (.inr (.kid1 k'.pk))) (H (.inr (.kid2 k'.π))))) (by simp [l]) (by simp [l]) _ rfl
    (congrArg some ((keyFacts T.supported h').kid.symm.trans (e.symm.trans (keyFacts T.supported h).kid)))
  have e1 := key (en (.kid1 k.pk)) (en (.kid1 k'.pk)) (by simp [l]) (by simp [l]) _ rfl
    (congrArg some (XQ.kid0.inj e0).1.symm)
  have e2 := key (en (.ktape (H (.inr (.kseed a s))))) (en (.ktape (H (.inr (.kseed a' s')))))
    (by simp [l]) (by simp [l]) _ rfl (congrArg some ((seed_eq h').symm.trans
      ((congrArg PubKey.seed (XQ.kid1.inj e1)).symm.trans (seed_eq h))))
  have e3 := key (en (.kseed a s)) (en (.kseed a' s')) (by simp [l]) (by simp [l]) _ rfl
    (congrArg some (XQ.ktape.inj e2).symm)
  exact hs (decide_eq_true (XQ.kseed.inj e3).2)

end Fresh
open Fresh

theorem eval_liftR' {α} (H : ∀ q, TR C N q) (c : (C.seeding N).M α) :
    (liftR c : Comp (TQ C N) (TR C N) α).eval H = c.eval fun q => H (.inr q) :=
  eval_subst_of _ _ _ (fun _ => rfl) c

/-- **Fresh keys have different references**, except with this probability. -/
theorem Setting.freshCore (T : Setting C N) {Leak} (Y : Parties C N Leak)
    (hY : ∀ s H, ((Y.keyGen s).eval H).map Prod.snd = ((C.seeding N).keyGen s).eval H) :
    (typed T.W Y T.Good).FreshCore T.model ((1 + (10 * P.keyTries + 10 : ℕ) ^ 2) / 2 ^ num(digestBits)) := by
  refine (T.pointwise.pr_le (c' := hon (liftR pair)) (E' := fun o => o.1 = true ∨ Coll o.2) (ε := 0)
    fun H _ τ e t => ?_).trans ?_
  swap
  · rw [add_zero, romT_typed, flat_hon, liftR_raise, Functor.map_map, Pr_map]
    simpa using pair_le
  have mem : ∀ s l a, (l, some a) ∈ (((typed T.W Y T.Good).keyGen (encD s)).eval H).support →
      ∃ i, ((C.seeding N).keyGen s).val (fun q => H (.inr q)) = some (some (i, a.1.1)) := by
    intro s l a h
    simp only [typed, Function.partialInv_left encD_injective, eval_liftR', eval_bind] at h
    obtain ⟨⟨l', _ | ⟨i, k⟩⟩, h1, h⟩ := (mem_support_bind_iff ..).1 h
    · simp at h
    obtain ⟨v, hv⟩ := (det_keyGen T s).eval_pure fun q => H (.inr q)
    have : some (i, k) ∈ (PMF.pure v).support := by
      rw [← hv, ← hY]; exact (mem_support_map_iff ..).2 ⟨_, h1, rfl⟩
    obtain rfl : some (i, k) = v := (mem_support_pure_iff ..).1 this
    simp [extra] at h
    obtain rfl := Option.some.inj h.2
    exact ⟨i, (det_keyGen T s).val_of_eval hv⟩
  rw [at_run_hon, at_run_hon, add_zero, eval_liftR', pair]
  simp only [eval_bind, eval_coin]
  rw [show (typed T.W Y T.Good).seed = uniformDigest from rfl, PMF.bind_map, PMF.bind_bind, pr_bind_ex,
    pr_bind_ex]
  refine ex_mono _ fun s _ => Pr_bind_le _ _ _ fun k hk => ?_
  rw [PMF.bind_bind, pr_bind_ex, pr_bind_ex]
  refine ex_mono _ fun s' _ => Pr_bind_le _ _ _ fun k' hk' => ?_
  by_cases hE : ∃ a b, (k.2, k'.2) = (some a, some b) ∧
      (typed T.W Y T.Good).ref a.1 = (typed T.W Y T.Good).ref b.1
  · obtain ⟨a, b, h, hr⟩ := hE
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨i, hi⟩ := mem s k.1 a (h1 ▸ hk)
    obtain ⟨j, hj⟩ := mem s' k'.1 b (h2 ▸ hk')
    obtain ⟨o, ho, hc⟩ := two_val T hi hj (encD_injective (List.cons.inj hr).2)
    rw [eval_of_val ho]
    exact (Pr_le_one _ _).trans_eq (by simp [Pr, hc])
  · exact (pr_eq_zero fun o ho => by simp at ho; subst ho; exact hE).le.trans zero_le

theorem attempts_keyGen (W : (C.suite N).Codec) (s H) :
    (((attempts W).keyGen s).eval H).map Prod.snd = ((C.seeding N).keyGen s).eval H := by
  refine (congrArg _ (eval_map ..)).trans ((PMF.map_comp ..).trans (PMF.map_id _))

theorem Setting.freshCore_closed (T : Setting C N) (h : P.keyTries = 256) {Leak}
    (Y : Parties C N Leak)
    (hY : ∀ s H, ((Y.keyGen s).eval H).map Prod.snd = ((C.seeding N).keyGen s).eval H) :
    (typed T.W Y T.Good).FreshCore T.model (1 / 2 ^ num(digestBits - 23)) := by
  refine (T.freshCore Y hY).trans ?_
  rw [h, show (2 : ℝ≥0∞) ^ num(digestBits) = 2 ^ 23 * 2 ^ num(digestBits - 23) from pow_add 2 23 num(digestBits - 23),
    ← ENNReal.mul_div_mul_left 1 (2 ^ num(digestBits - 23)) (c := 2 ^ 23) (by simp) (by simp)]
  gcongr
  norm_cast

end Sylvanite.Final

namespace Sylvanite.Suites
open Final
protected theorem _root_.Sylvanite.SuiteId.freshCore (s : SuiteId) : (typed s.setting.W (attempts s.setting.W) s.setting.Good).FreshCore
    s.setting.model (1 / 2 ^ num(digestBits - 23)) :=
  s.setting.freshCore_closed (by cases s <;> rfl) _ (attempts_keyGen _)
end Sylvanite.Suites
