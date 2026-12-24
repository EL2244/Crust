import Sylvanite.Proof.Impl.ReduceCache
import Sylvanite.Proof.Math.Cost.LayerMain
import Sylvanite.Proof.Math.Final.LawsKey
/-! The cache layer acts as the wrapper `cache`. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Function ENNReal

namespace Sylvanite.Impl.Cache
open Cost Final Final.Model Scheme Layer Privacy
open Seeding (induced WOQ WOR WForgery wireOmuAdv)
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {cx : params_ctx.Ctx}
  (K : Core T cx)

/-- The states that the machine reaches. -/
def Sound : cache.CachePhase → Prop
  | .Ready h | .Checking h | .Waiting h _ => ∃ ck pk c, Held K h ck pk c
  | _ => True

def extra : cache.CachePhase → ℕ
  | .Waiting _ k => k.val.length
  | _ => 0

/-- Steps that neither load a key, nor test a request, nor copy the public key. -/
def Light (s : cache.CachePhase) (op : U8) : Prop :=
  (op = 7#u8 ∧ ∃ h, s = .Ready h) ∨ op = 8#u8 ∨ op = 255#u8 ∨ match s with | .Fresh | .Ready _ => False | .Dead => True | _ => op = 0#u8

/-- If the run returns: at most `s` steps and `h` hashes of `l` bytes in all, each below 2^31. -/
def Le {α} (r : Run α) (s h l : ℕ) : Prop :=
  r.val.isSome → r.steps ≤ s ∧ r.asked.length ≤ h ∧ (r.asked.map List.length).sum ≤ l ∧
    ∀ b ∈ r.asked, b.length < 2 ^ 31

/-- Steps, hashes and bytes hashed at the start and for a request; steps of a light call; steps per byte. -/
structure Nums where
  (s₀ h₀ l₀ s₁ h₁ l₁ a b : ℕ)

/-- Bounds on the steps of the machine. -/
structure Steps (n : Nums) : Prop where
  fuel : n.h₀ ≤ Env.fuel ∧ n.h₁ ≤ Env.fuel
  start : ∀ O m w, size (ofMsg m) ≤ 2 ^ 24 + 1 →
    Le ((cacheProgram cx).code .Fresh 0#u8 m w O) n.s₀ n.h₀ n.l₀
  heavy : ∀ O h op m w, Sound K (.Ready h) → op = 5#u8 ∨ op = 4#u8 → (ofMsg m).length ≤ 3 →
    (∀ b ∈ ofMsg m, b.length < 2 ^ 30) →
    Le ((cacheProgram cx).code (.Ready h) op m w O) (n.s₁ + n.b * size (ofMsg m)) n.h₁
      (n.l₁ + size (ofMsg m))
  light : ∀ O s op m w, Light s op → (ofMsg m).length ≤ 3 →
    Le ((cacheProgram cx).code s op m w O) (n.a + n.b * (size (ofMsg m) + extra s)) 0 0

noncomputable abbrev env (cx) := (cacheLayer (N := N) cx).env
noncomputable abbrev goC (cx n s op m) := (env (N := N) cx).go (cacheProgram cx) n s false (op, m) []

section step
variable {s op m a h l} {p : (Bytes → Block) → cache.CachePhase × act.Act → Prop} (hm : Cost.Short m)
  (sp : ∀ O m' w, ofMsg m' = m → WP.spec (stepO O cx s op m' w) (p O))
  (le : ∀ O m' w, ofMsg m' = m → Le ((cacheProgram cx).code s op m' w O) a h l) (hf : h ≤ Env.fuel)
include sp le hf

theorem fine {m' w} (e : ofMsg m' = m) : ((cacheProgram cx).code s op m' w).Fine Env.fuel :=
  have t := code_total fun O => sp O m' w e
  ⟨(cacheProgram cx).seq _ _ _ _, t, fun O => (le O m' w e (t O)).2.1.trans hf⟩

include hm
theorem step_fix (H n) : ∃ o, p H o ∧
    Eqv (fix H (goC (N := N) cx (n + 1) s op m)) (next (cacheProgram cx) woqBelow H n (some o)) := by
  obtain ⟨m', e1, e2⟩ := toMsg_some hm
  obtain ⟨w, e3, -⟩ := toVec_some (l := u64s []) (by simp)
  obtain ⟨o, e, h⟩ := WP.spec_imp_exists (sp H m' w e2)
  exact ⟨o, h, go_step _ _ e1 e3 (fine sp le hf e2) e⟩

theorem step_bound {w' : _ → ℕ} {u v₀ v₁} (hu : ∀ n : ℕ, w' (.inl (.inl n)) ≤ u * n)
    (hv : ∀ b : Bytes, b.length < 2 ^ 31 → w' (.inl (.inr b)) ≤ v₀ + v₁ * b.length) {n c post}
    (k : ∀ O o, p O o → ((env (N := N) cx).next (cacheProgram cx) n o).Bound w' c post) :
    (goC (N := N) cx (n + 1) s op m).Bound w' (u * (size m + a) + v₀ * h + v₁ * l + c) post := by
  obtain ⟨m', e1, e2⟩ := toMsg_some hm
  obtain ⟨w, e3, -⟩ := toVec_some (l := u64s []) (by simp)
  have f := fine sp le hf (w := w) e2
  refine (congrArg (Comp.Bound w' · _ _) (Env.go_succ _ _ (m := (op, m)) e1 e3)).mpr ?_
  refine Bound.bind (n := u * size m) (m := u * a + v₀ * h + v₁ * l + c) (P := fun _ => True)
    ⟨hu _, fun _ => trivial⟩ (fun _ _ => ?_) (by rw [mul_add]; omega)
  refine (run_bound _ _ hu (fun _ => le_rfl) f (W := u * a + v₀ * h + v₁ * l) (Q := fun r => ∃ O o, r = some o ∧ p O o)
    (fun O => ?_) fun O => ?_).bind (m := c) ?_ le_rfl
  · obtain ⟨h1, h2, h3, h4⟩ := le O m' w e2 (f.total O)
    refine (Nat.add_le_add_left (List.sum_le_sum fun b hb => hv b (h4 b hb)) _).trans ?_
    rw [List.sum_map_add, List.sum_map_mul_left]
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm _ v₀, add_assoc]
    gcongr
  · obtain ⟨o, e, h⟩ := WP.spec_imp_exists (sp O m' w e2)
    exact ⟨O, o, code_val e, h⟩
  · rintro _ ⟨O, o, rfl, h⟩; exact k O o h
end step

variable {K} {n : Nums} (S : Steps K n) {H : Bytes → Block}

theorem next_ret {s a m k} (h : Returns a m) : next (cacheProgram cx) (woqBelow (N := N)) H k (some (s, a)) =
    pure (some (s, m)) := by obtain ⟨_, rfl, rfl⟩ := h; rfl

theorem next_ask {s a m k g} (h : Asks a m) (e : (woqBelow (N := N)).dec m = some g) :
    next (cacheProgram cx) woqBelow H k (some (s, a)) = Comp.ask g >>= fun r =>
      fix H (goC cx k s 0#u8 (clip (woqBelow.enc g r))) := by
  obtain ⟨_, rfl, rfl⟩ := h; simp only [next, e]; rfl

theorem fuel_eq : Env.fuel = (Env.fuel - 2 + 1) + 1 := by decide

theorem short_clip (m : List Bytes) : Cost.Short (clip m) :=
  ⟨(clip_short m).1.trans_lt (by norm_num), fun b h => ((clip_short m).2 b h).trans_lt (by norm_num)⟩

theorem to_rep (q : Srv) (a b ok) : (Reply.dec (rep a b ok).enc).to q = (rep a b ok).to q := by
  rw [Reply.dec_enc _ (by simp)]

/-- Calls with a string of 2^30 bytes or more. -/
def long (q : One) : ℕ := if ∀ b ∈ (oneCodec.enc (.inr q)).2, b.length < 2 ^ 30 then 0 else 1

theorem short_of' {q} (h : long q = 0) : ∀ b ∈ (oneCodec.enc (.inr q)).2, b.length < 2 ^ 30 := by
  by_contra e; rw [long, if_neg e] at h; cases h

theorem few (q) : (oneCodec.enc (.inr q)).2.length ≤ 3 := by cases q <;> simp [oneCodec]

theorem short_of {q} (h : long q = 0) : Cost.Short (oneCodec.enc (.inr q)).2 :=
  ⟨(few q).trans_lt (by norm_num), fun b hb => (short_of' h b hb).trans (by norm_num)⟩

include S in
theorem call_sim {h ck pk c} (hh : Held K h ck pk c) (q : One) (hq : long q = 0) :
    Sim (fun _ _ => True) (fun o o' => o.1 = o'.1 ∧ ∃ h', o'.2 = some (.Ready h') ∧ Held K h' ck pk o.2) 0
      (cachedW T H ck pk q c) (fix H ((env cx).answer (cacheProgram cx) oneCodec (.inr q) (some (.Ready h)))) := by
  have sh := short_of hq
  have so : Sound K (.Ready h) := ⟨_, _, _, hh⟩
  refine (congrArg (Sim _ _ _ _) (fix_map ..)).mpr (Sim.map_right ?_)
  rw [fuel_eq]
  have ret : ∀ {s a b ok r}, Returns a (rep b none ok).enc → s = .Ready h → r = (rep b none ok).to q.srv →
      Sim (fun _ _ => True) (fun o o' => o.1 = oneCodec.dec (.inr q) (o'.elim [] Prod.snd) ∧
        ∃ h', o'.map Prod.fst = some (.Ready h') ∧ Held K h' ck pk o.2) 0 (pure (r, c))
        (next (cacheProgram cx) (woqBelow (N := N)) H (Env.fuel - 2 + 1) (some (s, a))) := fun e1 e2 e3 => by
    erw [next_ret e1]; exact Sim.pure ⟨e3.trans (to_rep ..).symm, h, congrArg some e2, hh⟩
  rcases q with ⟨t, r⟩ | ⟨t, x, y⟩ | _
  · obtain ⟨⟨s, a⟩, p, e⟩ := step_fix sh (fun O m w e => step_eval hh O e (sh.2 t (by simp [oneCodec])) w)
      (fun O m w e => e ▸ S.heavy O h _ m w so (.inl rfl) (e ▸ few _) (e ▸ short_of' hq)) S.fuel.2 H _
    refine Sim.congr (.refl _) e ?_
    simp only [cachedW]
    split_ifs at p ⊢ with hl
    · exact ret p.2 p.1 rfl
    rcases el : List.lookup (t, r.take (8 * P.ctWords)) c with _ | y <;> rw [el] at p <;> dsimp only at p ⊢
    · obtain ⟨k, rfl, ek, em⟩ := p
      erw [next_ask em (g := .eval t r) rfl]
      refine (Sim.ask _).bind0 ?_
      rintro o _ ⟨rfl, -⟩
      obtain ⟨⟨s, a⟩, ⟨h', p0, p1, p2⟩, e⟩ := step_fix (s := .Waiting h k) (op := 0#u8) (short_clip o.toList)
        (fun O m w e => e ▸ step_waiting hh O k ek (by rw [List.length_take]; omega) m w
          (e ▸ (clip_short _).2))
        (fun O m w e => e ▸ S.light O (.Waiting h k) 0#u8 m w (by simp [Light])
          (by rw [e]; cases o <;> simp [Cost.clip])) (Nat.zero_le _) H _
      dsimp only at p0 p2
      subst p0
      refine Sim.congr (.refl _) (e.trans (fun _ _ _ => congrArg (Comp.run _ · _) (next_ret p2))) ?_
      refine Sim.pure ⟨Eq.trans ?_ (to_rep ..).symm, h', rfl, ?_⟩
      · cases o <;> rfl
      · cases o <;> exact p1
    · obtain ⟨-, b, e1, e2, e3⟩ := p
      rw [e1]
      exact Sim.congr ((Eqv.coin_pure b).map _) (.refl _) (ret e3 e2 rfl)
  · obtain ⟨⟨s, a⟩, p, e⟩ := step_fix sh (fun O m w e => step_check (h := h) O e w)
      (fun O m w e => e ▸ S.light O _ _ m w (.inl ⟨rfl, _, rfl⟩) (e ▸ few _)) (Nat.zero_le _) H _
    refine Sim.congr (.refl _) e ?_
    simp only [cachedW]
    split_ifs at p ⊢
    swap; · exact ret p.2 p.1 rfl
    obtain ⟨p0, em⟩ := p
    dsimp only at p0 em
    subst p0
    erw [next_ask em (g := .check t x (readDigest y)) rfl]
    refine (Sim.ask _).bind0 ?_
    rintro o _ ⟨rfl, -⟩
    obtain ⟨⟨s, a⟩, ⟨p0, p2⟩, e⟩ := step_fix (s := .Checking h) (op := 0#u8)
      (short_clip (if o then [[]] else [])) (fun O m w e => e ▸ step_checking (h := h) O m w)
      (fun O m w e => e ▸ S.light O (.Checking h) 0#u8 m w (by simp [Light])
          (by rw [e]; cases o <;> simp [Cost.clip])) (Nat.zero_le _) H _
    dsimp only at p0 p2
    subst p0
    refine Sim.congr (.refl _) (e.trans (fun _ _ _ => congrArg (Comp.run _ · _) (next_ret p2))) ?_
    refine Sim.pure ⟨Eq.trans ?_ (to_rep ..).symm, h, rfl, hh⟩
    cases o <;> rfl
  · obtain ⟨⟨s, a⟩, p, e⟩ := step_fix sh (fun O m w _ => step_upkeep hh O m w)
      (fun O m w e => e ▸ S.heavy O h _ m w so (.inr rfl) (e ▸ few _) (e ▸ short_of' hq)) S.fuel.2 H _
    exact Sim.congr (.refl _) e (ret p.2 p.1 rfl)

include S in
theorem finish_fix (s) (ms : List (List Bytes)) (hm : ∀ m ∈ ms, Cost.Short m ∧ m.length ≤ 3) (k) :
    Eqv (fix H ((cacheLayer (N := N) cx).finish (ms.map (8#u8, ·)) (k + 1) s)) (pure (some ms)) := by
  induction ms with
  | nil =>
    obtain ⟨⟨_, a⟩, ⟨p0, p⟩, e⟩ := step_fix (N := N) (m := []) ⟨by simp, by simp⟩ (fun O m w _ => step_end O s m w)
      (fun O m w e => e ▸ S.light O _ _ m w (.inr (.inr (.inl rfl))) (by simp [e])) (Nat.zero_le _) H (Env.fuel - 2 + 1)
    rw [List.map_nil]
    erw [Layer.finish]
    rw [Env.andThen, fix_bind, fuel_eq]
    dsimp only at p0 p
    subst p0
    erw [next_ret p] at e
    exact (e.bind fun _ => .refl _).trans (.refl _)
  | cons m ms ih =>
    obtain ⟨⟨_, a⟩, ⟨p0, p⟩, e⟩ := step_fix (N := N) (hm m (by simp)).1 (fun O m' w e => e ▸ step_echo O s m' w)
      (fun O m w e => e ▸ S.light O _ _ m w (.inr (.inl rfl)) (e ▸ (hm _ (by simp)).2)) (Nat.zero_le _) H (Env.fuel - 2 + 1)
    rw [List.map_cons]
    erw [Layer.finish]
    rw [Env.andThen, fix_bind, fuel_eq]
    dsimp only at p0 p
    subst p0
    erw [next_ret p] at e
    refine (e.bind fun _ => .refl _).trans ?_
    exact (congrArg (Eqv · _) (fix_map ..)).mpr ((ih fun x hx => hm x (by simp [hx])).map _)

theorem bound_support {Q α σ} {R : Q → Type} {w} {c : Comp Q R α} {k p} (hc : c.Bound w k p)
    (h : ∀ q, σ → PMF (R q × σ)) (s : σ) : ∀ o ∈ (c.run h s).support, p o.1 := by
  induction c generalizing k s with
  | pure a => intro o ho; obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact hc
  | query q f ih =>
    intro o ho
    obtain ⟨x, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih _ (hc.2 _) _ o ho
  | sample p f ih =>
    intro o ho
    obtain ⟨x, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih _ (hc _) _ o ho

/-- The strings of a forgery are shorter than 2^30 bytes. -/
def ShortOut (f : Bytes × List (Bytes × Bytes)) : Prop :=
  f.1.length < 2 ^ 30 ∧ ∀ io ∈ f.2, io.1.length < 2 ^ 30 ∧ io.2.length < 2 ^ 30

/-- The strings in which a forgery is written. -/
def parts (f : Bytes × List (Bytes × Bytes)) : List (List Bytes) := [f.1] :: f.2.map fun io => [io.1, io.2]

theorem out_eq (f) : (cacheLayer (N := N) cx).out f = (parts f).map (8#u8, ·) := by
  simp [cacheLayer, parts]

theorem result_parts (f) : (cacheLayer (N := N) cx).result (parts f) = outW f := by
  simp [cacheLayer, parts]

theorem ShortOut.parts {f} (h : ShortOut f) : ∀ m ∈ parts f, Cost.Short m ∧ m.length ≤ 3 := by
  simp only [Cache.parts, List.mem_cons, List.mem_map]
  rintro _ (rfl | ⟨io, hio, rfl⟩)
  · exact ⟨⟨by simp, by simpa using h.1.trans (by norm_num)⟩, by simp⟩
  · exact ⟨⟨by simp, by simpa using ⟨(h.2 io hio).1.trans (by norm_num), (h.2 io hio).2.trans (by norm_num)⟩⟩, by simp⟩

/-- A handler that also answers ticks and hash calls. -/
def upH {G G' σ} {RG : G → Type} {RG' : G' → Type} (H : Bytes → Block) (k : ∀ q, σ → Comp G' RG' (RG q × σ)) :
    ∀ q : (timed.E ⊕ Bytes) ⊕ G, σ → Comp G' RG' (SumR (SumR timed.RE fun _ => Block) RG q × σ)
  | .inl q, s => pure (untick H q, s)
  | .inr g, s => k g s

theorem sim_fix {G G' σ α} {RG : G → Type} {RG' : G' → Type} (k : ∀ q, σ → Comp G' RG' (RG q × σ))
    (A : timed.Adv G RG α) (s : σ) : (fix H A).sim k s = A.sim (upH H k) s := by
  rw [fix, sim_subst]; congr 1; funext q s
  rcases q with q | q
  exacts [rfl, sim_ask ..]

/-- A refusal is an empty forgery. -/
abbrev orNone {G RG α} (c : timed.Adv G RG (Option (Bytes × List α))) := (·.getD ([], [])) <$> c

variable {A : List ℕ × Option (Bytes × Bytes) → timed.Adv One (fun q => q.srv.Ans ℕ) (Option _)}
  (hl : ∀ k, Calls (A k) long 0)
  (ho : ∀ k, (A k).Bound (fun _ => 0) 0 fun o => ∃ f, o = some f ∧ ShortOut f)

include S hl ho in
theorem caches (hT : CacheHyp T) {seed a sk}
    (hk : some (a, sk) ∈ (((C.seeding N).keyGen seed).eval (T.β.typedFn H)).support) :
    Caches (T := T) H (fun k => orNone (A k)) (fun pk => orNone ((cacheLayer cx).run A pk)) sk := by
  obtain ⟨hA, hid⟩ := keyGen_public _ hk
  have len : (T.W.pk (sk.pk, sk.π)).length ≤ 2 ^ 24 := by
    obtain ⟨v, hv⟩ := (T.det_keyGen seed).eval_pure (T.β.typedFn H)
    obtain rfl : some (a, sk) = v := by simpa [hv] using hk
    have := hT.lens.pk _ _ _ _ ((T.det_keyGen seed).val_of_eval hv)
    rw [Final.cut] at this
    split_ifs at this
    · omega
    · rw [← this]; simp
  have ec : clip [T.W.pk (sk.pk, sk.π)] = [T.W.pk (sk.pk, sk.π)] := clip_eq (by simp) (by simpa using len)
  obtain ⟨⟨s, x⟩, ⟨-, p⟩, e⟩ := step_fix (N := N) (s := .Fresh) (op := 0#u8) (ec ▸ short_clip _)
    (fun O m w e => step_start K O e len w) (fun O m w e => S.start O m w (by rw [e]; simp only [size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))
    S.fuel.1 H (Env.fuel - 2 + 1)
  obtain ⟨h, p0, p1, p2⟩ := p _ _ _ rfl hA
  dsimp only at p0 p2
  subst p0
  rw [← hid] at p1 p2
  erw [next_ret p2] at e
  have eg : (cacheLayer (N := N) cx).give (rep (some (T.W.pk (sk.pk, sk.π))) (some (kref C sk.kid)) false).enc =
    ([0], some (T.W.pk (sk.pk, sk.π), kref C sk.kid)) := to_rep (.key none) ..
  have main := Sim.sim (good := fun _ _ => True) (ε := 0) (w := fun _ => 0) (v := fun _ => 0)
    (k := upH H (cachedW T H ⟨sk.kid, sk.full⟩ (T.W.pk (sk.pk, sk.π))))
    (k' := fun q s => fix H ((env (N := N) cx).serve (cacheProgram cx) oneCodec q s))
    (fun _ c s => ∃ h', s = some (.Ready h') ∧ Held K h' ⟨sk.kid, sk.full⟩ (T.W.pk (sk.pk, sk.π)) c)
    (fun _ _ _ _ _ h => h) (by
      rintro ((q | q) | q) _ c _ hq ⟨h', rfl, hh⟩
      · exact Sim.pure ⟨rfl, _, rfl, hh⟩ _
      · exact Sim.pure ⟨rfl, _, rfl, hh⟩ _
      · exact (call_sim S hh q hq).mono (fun _ _ h => h) (by simp))
    (Comp.Cost.zero _) (Comp.Cost.zero _) (hl ([0], some (T.W.pk (sk.pk, sk.π), kref C sk.kid))) ⟨h, rfl, p1⟩
  rw [Nat.cast_zero, zero_mul] at main
  unfold Caches
  rw [fix_map, fix_map, sim_map, Functor.map_map, sim_fix]
  refine Sim.map ?_
  rw [Layer.run, Env.andThen, fix_bind]
  refine Sim.congr (.refl _) (Eqv.bind (k' := _)
    ((congrArg (fun m => Eqv (fix H (goC cx _ _ _ m)) _) ec).mpr e) fun _ => .refl _) ?_
  refine (congrArg (Sim _ _ _ _) (fix_bind ..)).mpr ?_
  rw [← bind_pure (Comp.sim _ _ _), fix_sim]
  erw [eg]
  refine Sim.bind0 (Ψ := fun o o' => (∃ f, o.1 = some f ∧ ShortOut f) ∧ o.1 = o'.1 ∧
    ∃ s, o'.2 = some s ∧ Sound K s) (fun τ g I hI t ht => (main τ g I hI t ht).mono_support ?_) ?_
  · rintro o m o' - ⟨⟨e1, h', e2, hh⟩, e3⟩
    exact ⟨⟨(bound_support (Bound.sim' (w' := fun _ => 0) (fun _ => True)
      (fun _ _ _ => Bound.of_cost (Comp.Cost.zero _)) (ho _) trivial) g t o m).1, e1,
      _, e2, _, _, _, hh⟩, e3⟩
  · rintro ⟨_, c⟩ ⟨_, _⟩ ⟨⟨f, rfl, sf⟩, rfl, s, rfl, so⟩
    refine Sim.congr (.refl _) ((congrArg (Eqv · _) (fix_map ..)).mpr
      ((out_eq (N := N) f ▸ finish_fix S s _ sf.parts (2 ^ 128 - 1)).map _)) ?_
    exact Sim.pure (b := some _) (result_parts (cx := cx) f).symm

include S hl ho in
/-- **The cache as code.** -/
theorem one_le (hT : CacheHyp T) : (freshS T).omuAdv (one fun k => orNone (A k)) ≤
    wireOmuAdv T.W T.β (eraseW fun pk => orNone ((cacheLayer cx).run A pk)) :=
  one_le_wire hT _ _ fun _ _ _ _ hk => caches S hl ho hT hk

end Sylvanite.Impl.Cache
