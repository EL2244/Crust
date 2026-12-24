import Sylvanite.Spec.Math.Cost.Pub
import Sylvanite.Proof.Math.Cost.PubSim
import Sylvanite.Proof.Math.Cost.SampLaw
import Sylvanite.Proof.Math.Cost.SampRepl
import Sylvanite.Proof.Math.Protocol.Final
import Sylvanite.Proof.Math.Protocol.Bytes.Proofs
import Sylvanite.Proof.Math.Cost.Goals
import Sylvanite.Proof.Math.Protocol.Bytes.Full
/-! `publish` is the start of the typed reduction. -/
open ENNReal
namespace Sylvanite.Cost
open Privacy Sylvanite.Comp Suite Nizk Consts

section
variable {S : Suite} {α : Type}

theorem outS_pk (c : S.M α) (L : S.Logs) :
    outS c L = out (unif S.pk.R) (Prod.fst <$> c.sim outPk (L.1, L.2.1)) L.2.2 := by
  rw [outS, run_outPk, out, run_map, PMF.map_comp, PMF.map_comp]; rfl

theorem outS_same (c : S.M α) {a a' : Log S.HQ S.HR} (h : a.Same a') (r) :
    outS c (a, r) = outS c (a', r) := by
  refine run_fst_eq (fun s s' : S.Logs => s.1.Same s'.1 ∧ s.2 = s'.2) ?_ c ⟨h, rfl⟩
  rintro (q | q) ⟨s, t⟩ ⟨s', _⟩ ⟨h, rfl⟩
  · exact Lift.map_iff fun f g hf hfg => ro_same _ q s s' h f g hf fun o o' e => hfg _ _ ⟨e.1, e.2, rfl⟩
  · exact Lift.map_iff (Lift.refl _ fun _ _ => ⟨rfl, h, rfl⟩)

theorem foldr_add (E : S.pk.L) (x : Log S.Q S.R) (L : S.Logs) :
    (E.map (fun e => (⟨.inr (.inr e.1), e.2⟩ : Σ q, S.R q)) ++ x).foldr Logs.add L =
      ((x.foldr Logs.add L).1, (x.foldr Logs.add L).2.1, E ++ (x.foldr Logs.add L).2.2) := by
  induction E with
  | nil => rfl
  | cons e E ih => rw [List.map_cons, List.cons_append, List.foldr_cons, ih]; rfl

theorem run_pub {β γ} (q : S.HQ) (c : Comp S.pk.Q S.pk.R α) (g : S.HR q → α → β)
    (F : β × S.Logs → PMF γ) (T : S.Logs) :
    ((hash q >>= fun x => liftPk c >>= fun r => Pure.pure (g x r)).run S.rom T).bind F =
      (ro (unif S.HR) q T.1).bind fun o => (c.run S.pk.ro T.2.2).bind fun o' =>
        F (g o.1 o'.1, o.2, T.2.1, o'.2) := by
  simp only [Comp.run_bind, run_hash_rom, run_liftPk, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, pure_def, run_pure, PMF.pure_bind]

theorem supp_pub {β} {q : S.HQ} {c : Comp S.pk.Q S.pk.R α} {g : S.HR q → α → β} {T : S.Logs} {o}
    (h : o ∈ ((hash q >>= fun x => liftPk c >>= fun r => Pure.pure (g x r)).run S.rom T).support) :
    ∃ x r, o.1 = g x r := by
  simp only [Comp.run_bind, pure_def, run_pure, PMF.mem_support_bind_iff, PMF.support_pure,
    Set.mem_singleton_iff] at h
  obtain ⟨x, -, r, -, rfl⟩ := h
  exact ⟨_, _, rfl⟩

theorem same_shadow (q : S.HQ) (r r') (L : Log S.HQ S.HR) :
    Log.Same (⟨q, r⟩ :: ⟨q, r'⟩ :: L) (⟨q, r⟩ :: L) := fun x => by
  by_cases e : x = q
  · subst e; simp
  · simp only [Log.get_cons_ne e]

theorem bind_law {β γ} {p : PMF α} {g : α → β} {q : PMF β} (h : p.map g = q) (F : β → PMF γ) :
    (p.bind fun a => F (g a)) = q.bind F := by rw [← h, PMF.bind_map]; rfl

theorem onList_law {p : Sampler α} {n} (h : p.Reads n) :
    (Sampler.words n).dist.map (onList p) = p.dist := by
  rw [Sampler.dist_words, PMF.map_comp, ← h.uniform_run le_rfl]
  congr 1; funext w
  exact h.run_congr fun i hi => by simp [Sampler.extend, hi]

theorem digests_law (n : ℕ) :
    ((Sampler.words (num(digestWords) * n)).dist.map fun ws (i : Fin n) => digestOf ws i) = Nizk.U (Fin n → Digest) := by
  rw [Sampler.dist_words, PMF.map_comp, mul_comm, Nizk.U, ← uniform_map_equiv (rowsOf n num(digestWords))]
  congr 1; funext w i j
  have : num(digestWords) * i.val + j.val < n * num(digestWords) := by omega
  simp only [Function.comp, digestOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn, this]
  exact congrArg w (Fin.ext (by simp [add_comm]))

theorem digest_law : ((Sampler.words num(digestWords)).dist.map fun ws => digestOf ws 0) = Nizk.U Digest := by
  rw [Nizk.U, ← uniform_map_equiv (Equiv.funUnique (Fin 1) Digest), ← Nizk.U, ← digests_law, PMF.map_comp]
  rfl
end

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {lam a nZ : ℕ} {zS : Sampler (Fin (k.J + 0) → ZMod P.q)}

noncomputable local instance {St Msg Leaf D : Type} : DecidableEq (Nizk.Q St Msg Leaf D) :=
  Classical.decEq _

section
variable (M : P.MatA) (mat : P.PubMat)
  (D : PubKey C.hashes → (C.full c k).pk.Proof → (C.full c k).M Bool) (T : (C.full c k).Logs)

/-- The rest of the game as a program over the key proof's oracle. -/
noncomputable def rest (seed : Digest) (raw : C.hashes.RA) (π : (C.full c k).pk.Proof) :=
  Prod.fst <$> (D ⟨seed, mat⟩ π).sim outPk
    (⟨.expA seed, fun ij => replStrm C (M ij.1 ij.2) (raw ij)⟩ :: T.1, T.2.1)

noncomputable def pubL (seed : Digest) (z : Fin (k.J + 0) → ZMod P.q) (r : k.Coins)
    (tree : Fin (2 * 2 ^ k.logD) → Digest) (hs : Fin 4 → Digest) : PMF Bool :=
  (ro (unif (C.full c k).HR) (.expA seed) T.1).bind fun o =>
    (((pkIop C k M).lazySim (pkView C k ⟨seed, mat⟩ M z r) ⟨seed, mat⟩ tree (at' hs)).run
      (C.full c k).pk.ro T.2.2).bind fun o' => o'.1.1.elim (PMF.pure false) fun π =>
        outS (D ⟨seed, mat⟩ π)
          (⟨.expA seed, fun ij => replStrm C (M ij.1 ij.2) (o.1 ij)⟩ :: o.2, T.2.1, List.append o'.1.2 o'.2)

noncomputable def pubR (seed : Digest) (z : Fin (k.J + 0) → ZMod P.q) (r : k.Coins)
    (tree : Fin (2 * 2 ^ k.logD) → Digest) (hs : Fin 4 → Digest) : PMF Bool :=
  (Nizk.U C.hashes.RA).bind fun raw => ((C.full c k).pk.ro (.inl (.init ⟨seed, mat⟩)) T.2.2).bind fun o =>
    (Nizk.U (Fin 3 → Raw k.B)).bind fun xs => (Nizk.U (Fin (2 ^ 32) → Raw k.B)).bind fun y =>
      Iop.thenK (rest M mat D T seed raw) ((pkIop C k M).asm (pkView C k ⟨seed, mat⟩ M z r)
        ⟨seed, mat⟩ o.1 (tree, hs, xs, y)) o.2

theorem pubL_eq {seed : Digest} (z r tree) {hs : Fin 4 → Digest} (h1 : T.1.get (.expA seed) = none)
    (h2 : (pkIop C k M).Fresh (at' hs) T.2.2) :
    pubL M mat D T seed z r tree hs = pubR M mat D T seed z r tree hs := by
  rw [pubL, pubR, ro_of_none _ h1, PMF.bind_map]
  congr 1; funext raw
  have e : (fun i : Fin 4 => at' hs i) = hs := funext fun i => dif_pos i.2
  have := (pkIop C k M).lazySim_eq (pkView C k ⟨seed, mat⟩ M z r) ⟨seed, mat⟩
    (rest M mat D T seed raw) tree (at' hs) h2
  erw [e] at this
  refine Eq.trans ?_ (this.trans (by rfl))
  refine congrArg (PMF.bind _) (funext fun ⟨⟨o, E⟩, L⟩ => ?_)
  cases o with
  | none => rfl
  | some π =>
    exact (outS_same (S := C.full c k) _ (same_shadow _ _ _ _) _).trans
      (outS_pk _ (_, T.2.1, List.append E L))

theorem published_eq (hz : zS.Reads nZ) :
    published (C.parts c k nZ zS) M mat D T = (Nizk.U Digest).bind fun seed => zS.dist.bind fun z =>
      (modS P.q k.nCoins).dist.bind fun v => (Nizk.U _).bind fun tree => (Nizk.U _).bind fun hs =>
        pubL M mat D T seed z (k.coinsOf v) tree hs := by
  rw [← bind_law digest_law]
  simp only [← bind_law (onList_law hz), ← bind_law (onList_law (reads_modS P.q k.nCoins)),
    ← bind_law (digests_law (2 * 2 ^ k.logD)), ← bind_law (digests_law 4)]
  simp only [published, parts, wordsLaw, PMF.bind_bind, PMF.bind_map, PMF.pure_bind,
    Function.comp_def]
  congr 1; funext w0; congr 1; funext w1; congr 1; funext w2; congr 1; funext w3
  congr 1; funext w4
  have e : ∀ st vw tree, (pkIop C k M).lazySim vw st tree (at' fun i : Fin 4 => digestOf w4 i) =
      (pkIop C k M).lazySim vw st tree (digestOf w4) := fun st vw tree => by
    have a : ∀ i < 4, at' (fun i : Fin 4 => digestOf w4 i) i = digestOf w4 i := fun i h => dif_pos h
    unfold Iop.lazySim
    rw [a (pkIop C k M).n (by decide : 3 < 4)]
    have a3 : ∀ i : Fin (pkIop C k M).n, _ := fun i => a i (i.2.trans (by decide : 3 < 4))
    have a4 : ∀ i : Fin ((pkIop C k M).n + 1), _ := fun i => a i i.2
    simp only [a3, a4]
  rw [pubL]; erw [e]
  refine (run_pub (S := C.full c k) _ _ _ _ _).trans (congrArg (PMF.bind _) (funext fun o => ?_))
  refine congrArg (PMF.bind _) (funext fun ⟨⟨o', E⟩, L⟩ => ?_)
  cases o' with
  | none => rfl
  | some π => exact congrArg (outS _) (foldr_add (S := C.full c k) E _ _)

theorem typed_eq (hk : k.Ok lam a) (Zl : PMF (Fin (k.J + 0) → ZMod P.q))
    (G : Digest → C.hashes.RA → Option (C.full c k).pk.Proof × (C.full c k).pk.L → PMF Bool)
    (g0 : ∀ s r L, G s r (none, L) = PMF.pure false)
    (g1 : ∀ s r π L, G s r (some π, L) = outS (D ⟨s, mat⟩ π) (⟨.expA s, r⟩ :: T.1, T.2.1, L)) :
    ((PMF.uniformOfFintype (C.full c k).H.Seed).bind fun seed => (resample C M).bind fun raw =>
      (KeyCfg.sim hk C.hashes).Dchal.bind fun ρ => Zl.bind fun z =>
        ((KeyCfg.sim hk C.hashes).sim ⟨seed, mat⟩ M ρ z T.2.2).bind (G seed raw)) =
    (Nizk.U Digest).bind fun seed => Zl.bind fun z => (Nizk.U k.Coins).bind fun r =>
      (Nizk.U _).bind fun tree => (Nizk.U _).bind fun hs => pubR M mat D T seed z r tree hs := by
  congr 1; funext seed
  let F := fun raw z (r : k.Coins) (o : Digest × (C.full c k).pk.L)
      (t : (pkIop C k M).Tape Digest) =>
    Iop.thenK (rest M mat D T seed raw) ((pkIop C k M).asm (pkView C k ⟨seed, mat⟩ M z r)
      ⟨seed, mat⟩ o.1 t) o.2
  let I := (C.full c k).pk.ro (.inl (.init ⟨seed, mat⟩)) T.2.2
  trans (Nizk.U C.hashes.RA).bind fun raw => (Nizk.U (Raw k.B)).bind fun ρ => Zl.bind fun z => I.bind fun o =>
    (Nizk.U _).bind fun t => (Nizk.U k.Coins).bind fun r => F raw z r o ((pkIop C k M).setX t ρ)
  · rw [resample, PMF.bind_map]
    congr 1; funext raw
    refine congrArg (PMF.bind _) (funext fun ρ => congrArg (PMF.bind _) (funext fun z => ?_))
    simp only [KeyCfg.sim, Hvzk.sysSim, Hvzk.simulate, Hvzk.program, Hvzk.comap, TailB.hvzk,
      PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine (PMF.bind_bind ..).trans (congrArg (PMF.bind _) (funext fun o => (PMF.bind_bind ..).trans
      (congrArg (PMF.bind _) (funext fun t => (PMF.bind_map ..).trans
        (congrArg (PMF.bind _) (funext fun r => ?_))))))
    dsimp only [Function.comp]
    have key : ∀ x : Option (C.full c k).pk.Proof × (C.full c k).pk.L,
        G seed (fun ij => replStrm C (M ij.1 ij.2) (raw ij)) (x.1, List.append x.2 o.2) =
        Iop.thenK (rest M mat D T seed raw) x o.2 := by
      rintro ⟨_ | π, E⟩
      exacts [g0 .., (g1 ..).trans (outS_pk _ (_, T.2.1, List.append E o.2))]
    exact key ((pkIop C k M).asm (pkView C k ⟨seed, mat⟩ M z r) ⟨seed, mat⟩ o.1
      ((pkIop C k M).setX t ρ))
  have tape : ∀ G : (pkIop C k M).Tape Digest → PMF Bool,
      ((Nizk.U (Raw k.B)).bind fun ρ => (Nizk.U _).bind fun t => G ((pkIop C k M).setX t ρ)) =
      (Nizk.U _).bind fun tree => (Nizk.U _).bind fun hs => (Nizk.U _).bind fun xs => (Nizk.U _).bind fun y =>
        G (tree, hs, xs, y) := fun G => by
    have := congrArg (PMF.bind · G) ((pkIop C k M).resample_setX (D := Digest) (by decide : 2 ≤ 3))
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at this
    rw [this]
    simp only [Nizk.U, uniform_prod, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  trans Zl.bind fun z => (Nizk.U k.Coins).bind fun r => (Nizk.U C.hashes.RA).bind fun raw => I.bind fun o =>
    (Nizk.U (Raw k.B)).bind fun ρ => (Nizk.U _).bind fun t => F raw z r o ((pkIop C k M).setX t ρ)
  · simp only [PMF.bind_comm (Nizk.U (Raw k.B)) Zl, PMF.bind_comm (Nizk.U C.hashes.RA) Zl]
    congr 1; funext z
    simp only [PMF.bind_comm (Nizk.U ((pkIop C k M).Tape Digest)) (Nizk.U k.Coins),
      PMF.bind_comm I (Nizk.U k.Coins), PMF.bind_comm (Nizk.U (Raw k.B)) (Nizk.U k.Coins),
      PMF.bind_comm (Nizk.U C.hashes.RA) (Nizk.U k.Coins), PMF.bind_comm (Nizk.U (Raw k.B)) I]
  congr 1; funext z; congr 1; funext r
  simp only [tape]
  simp only [PMF.bind_comm I (Nizk.U (Fin (2 * 2 ^ (pkIop C k M).logN) → Digest)),
    PMF.bind_comm (Nizk.U C.hashes.RA) (Nizk.U (Fin (2 * 2 ^ (pkIop C k M).logN) → Digest)),
    PMF.bind_comm I (Nizk.U (Fin ((pkIop C k M).n + 1) → Digest)),
    PMF.bind_comm (Nizk.U C.hashes.RA) (Nizk.U (Fin ((pkIop C k M).n + 1) → Digest))]
  rfl
end

/-- The error of `publish` from tables of `T₀` entries. -/
noncomputable def pubErr (k : KeyCfg P) (T₀ : ℕ) : ℝ≥0∞ :=
  2 * T₀ / 2 ^ num(digestBits) + k.nCoins * (P.q / 2 ^ 320)

theorem pubHyp (hk : k.Ok lam a) (hz : zS.Reads nZ) :
    PubHyp (C.parts c k nZ zS) (KeyCfg.sim hk C.hashes) zS.dist (resample C) (pubErr k) where
  only M mat ws :=
    .bind' (n := 0) (m := 0) ((Cost.ask _).mono (by simp [IsKey])) (fun _ =>
      .bind' (n := 0) (m := 0) (Cost.subst (fun q => (Cost.ask _).mono (by simp [IsKey]))
        (Cost.zero _)) (fun _ => .pure _ _) le_rfl) le_rfl
  keys M mat ws L pk π E L' h := by
    obtain ⟨o, o', h⟩ := supp_pub (S := C.full c k) h
    obtain ⟨π', -, h⟩ := Option.map_eq_some_iff.1 h.symm
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 he; trivial
    · rw [List.mem_singleton.1 he]; trivial
  close T₀ T hT M mat D := by
    refine (published_eq (P := P) M mat D T hz).symm ▸ ?_
    refine (Close.trans ?_ (Close.of_eq (ε := 0) (typed_eq (P := P) M mat D T hk zS.dist _
      (fun _ _ _ => rfl) fun _ _ _ _ => rfl).symm)).mono (add_zero _).le
    have cd : (Fintype.card Digest : ℝ≥0∞) = 2 ^ num(digestBits) := KeyCfg.card_digest
    have b1 : Pr (Nizk.U Digest) (fun s => T.1.get (.expA s) ≠ none) ≤ T₀ / 2 ^ num(digestBits) :=
      (pr_seed_used T.1).trans (by
        rw [show (Fintype.card (C.full c k).H.Seed : ℝ≥0∞) = 2 ^ num(digestBits) from KeyCfg.card_digest]
        gcongr; exact hT.2.1)
    have b2 : Pr (Nizk.U (Fin 4 → Digest)) (fun h => ¬ (pkIop C k M).Fresh (at' h) T.2.2)
        ≤ T₀ / 2 ^ num(digestBits) :=
      ((pkIop C k M).pr_not_fresh T.2.2).trans (by rw [cd]; gcongr; exact hT.2.2.2)
    refine (Close.bind_of_bad _ b1 (ε := k.nCoins * (P.q / 2 ^ 320) + (0 + T₀ / 2 ^ num(digestBits)))
      fun seed hs => Close.bind_left fun z _ => ?_).mono (le_of_eq ?_)
    · rw [← bind_law (uniform_map_equiv k.coinsOf)]
      exact (modS_close _ _).bind fun v => Close.bind_left fun tree _ => Close.bind_of_bad _ b2
        fun h hh => Close.of_eq (pubL_eq (P := P) M mat D T _ _ _ (not_not.1 hs) (not_not.1 hh))
    · rw [pubErr, two_mul, ENNReal.add_div]; ring

theorem fits (h : C.Fits) (f : ProofFits c k) :
    Fits (Consts.bridge h (proofBytes h f)) (C.parts c k nZ zS) where
  single := by
    rintro (q | q) hq
    exacts [inferInstanceAs (Subsingleton Unit), by cases hq]
  shared := by
    rintro ((q | q | q) | q) i <;> simp only [parts, decide_eq_true_eq, Sum.inl.injEq,
      exists_eq_left', reduceCtorEq, false_and, exists_false, iff_false]
    · have hx := C.hTag_mem _ (⟨q, i⟩ : Σ q, C.HI (proofs C.hashes c k) q)
      have e := kindOf_eq h.id (by have := hx.1; simp at this; omega) hx.2
        (C.wordAt_hEnc _ (proofBytes h f).w ⟨q, i⟩)
      erw [e]
      cases q <;> first | (cases i <;> simp [hTag, IsKey]; done) | simp [hTag, IsKey]
    · have := (proofBytes h f).kcl ⟨q, i⟩
      change kindOf ((proofBytes h f).cl.enc _) = _ ∨ _ ≤ kindOf ((proofBytes h f).cl.enc _) ∧ _ ↔
        False
      rw [iff_false]; omega
    · exact iff_of_true (.inr ((proofBytes h f).kpk ⟨q, i⟩)) trivial
    · have := kindOf_xEnc (w := (proofBytes h f).w) _ h ⟨q, i⟩
      change ¬ (kindOf (C.xEnc _ (proofBytes h f).w ⟨q, i⟩) = _ ∨
        _ ≤ kindOf (C.xEnc _ (proofBytes h f).w ⟨q, i⟩) ∧ kindOf (C.xEnc _ (proofBytes h f).w ⟨q, i⟩) ≠ _)
      simp at this; omega

section
variable {S : Suite} {Z : Seeding S} (W : S.Codec) (β : Bridge Bytes Block Z.Q Z.R) (Y : Parts S)

theorem public_onPub {α} (c : Comp Bytes (fun _ => Block) α) : Public (S := S) (onPub c) :=
  Cost.subst (fun _ => Cost.ask _) (Cost.zero c)

theorem Public.bind {α γ} {c : U S α} {f : α → U S γ} (h : Public c) (hf : ∀ a, Public (f a)) :
    Public (c >>= f) := Cost.bind' h hf le_rfl

theorem public_lower {α} (c : S.OwnM α) : Public (lower β c) :=
  Cost.subst (by rintro (q | q); exacts [public_onPub _, Cost.ask _]) (Cost.zero c)

theorem public_forM {α} (l : List α) {f : α → U S Unit} (h : ∀ a, Public (f a)) :
    Public (l.forM f) := by
  induction l with
  | nil => exact .pure _ _
  | cons a l ih => exact (h a).bind fun _ => ih

theorem public_draw (n : ℕ) : Public (S := S) (draw n) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih => exact Public.bind (Cost.ask _) fun _ => ih.map _

theorem public_draws (l : List ℕ) : Public (S := S) (draws l) := by
  induction l with
  | nil => exact .pure _ _
  | cons n l ih => exact (public_draw n).bind fun _ => ih.map _

theorem public_setQ (e) : Public (S := S) (setQ β e) :=
  (public_onPub _).bind fun _ => public_forM _ fun _ => Cost.ask _

theorem public_check (kid info input o) : Public (check W β kid info input o) := by
  unfold check; split
  exacts [public_lower β _, .pure _ _]

theorem public_allC (l : List (U S Bool)) (h : ∀ c ∈ l, Public c) : Public (allC l) := by
  induction l with
  | nil => exact .pure _ _
  | cons c l ih =>
    exact (h c (by simp)).bind fun _ => (ih fun c hc => h c (by simp [hc])).bind fun _ => .pure _ _

theorem public_serve (A : Adv S) (k) : Public (serve W β Y A k) := by
  refine Public.bind (Cost.sim (w := fun _ => 0) ?_ (Cost.zero _) _) fun o => ?_
  · rintro ((n | b) | ⟨i, r⟩ | ⟨i, x, o⟩) s
    · exact (Cost.ask _).map _
    · exact (Cost.ask _).map _
    · simp only [handler]; split
      exacts [(public_lower β _).map _, .pure _ _]
    · exact (public_check W β ..).map _
  · dsimp only; split_ifs
    · refine public_allC _ fun c hc => ?_
      obtain ⟨io, -, rfl⟩ := List.mem_map.1 hc
      exact public_check W β ..
    · exact .pure _ _

theorem public_after (A : Adv S) (M mat) : Public (after W β Y A M mat) := by
  refine (public_draws _).bind fun ws => (public_lower β _).bind fun o => ?_
  rcases o with _ | ⟨pk, π, E⟩
  · exact .pure _ _
  · exact (public_forM _ (public_setQ β)).bind fun _ => (public_lower β _).bind fun _ =>
      public_serve W β Y A _
end

end Sylvanite.Cost
