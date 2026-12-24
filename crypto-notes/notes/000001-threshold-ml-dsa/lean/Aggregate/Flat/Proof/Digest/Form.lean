import Aggregate.Flat.Statement.DigestGames
import Aggregate.Main
open Aggregate.Iop.Compile

/-! # Flat aggregates with a digest: the bounds from extraction at each table -/

noncomputable section
namespace Aggregate.Flat
open Classical Common Finset Aggregate.Iop Aggregate.Form Digest.Family
open Fips204 (real Bound ml65 verifyInternal)

variable {b : Bound} {S : ProofSystem (Table × Shown)} {read : S.Wit → ℕ → Digits flatRing}

theorem under_cut (T : Table) (x : Shown) : Under T (x.cut T, x) := fun i hi =>
  if_pos (List.mem_map_of_mem ((mem_sort _).2 hi))

theorem mem_places {x : Shown} {α} : α ∈ x.places ↔ ∃ i ∈ x.signers, addr (x.key i) = α := by
  simp [Shown.places]

theorem digest_faithful (hS : ∀ y w, S.rel y w → y.2.Holds y.1 (read w)) : (byDigest b S).Faithful := by
  intro X s lists (x : Shown) w e ⟨h1, inj, long⟩ hr he
  let T : Table := Streams.matrices Ring.source X
  obtain ⟨⟨ho, ho'⟩, hv⟩ := hS _ _ hr
  replace ho' : ∀ t g u, ∀ a ∈ allowance flatRing t g u, ∃ τ : ℕ, τ ≤ a ∧ x.value t g u + τ =
      (∑ i ∈ x.signers, T (addr (x.key i)) * red flatRing (read w i)) t g u := by
    rw [← sum_congr rfl fun i hi => by rw [← show x.cut T _ = T _ from under_cut T x i hi]]
    exact ho'
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  replace hj := (mem_sort _).1 hj
  let idx : Addr → ℕ := Function.invFunOn (fun i => addr (x.key i)) x.signers
  have hidx : ∀ i ∈ x.signers, idx (addr (x.key i)) = i := fun i hi => inj.leftInvOn_invFunOn hi
  refine ⟨mem_image_of_mem _ hj, card_image_le.trans h1, fun α => read w (idx α),
    ⟨fun α hα => long α (mem_places.2 (mem_image.1 hα)), fun α hα => ?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hα
    show InRange flatRing (read w (idx (addr (x.key i))))
    rw [hidx i hi]; exact ho i hi
  · have e : ∑ α ∈ x.signers.image fun i => addr (x.key i), T α * red flatRing (read w (idx α)) =
        ∑ i ∈ x.signers, T (addr (x.key i)) * red flatRing (read w i) :=
      (sum_image inj).trans (sum_congr rfl fun i hi => by rw [hidx i hi])
    intro t g u a ha
    obtain ⟨τ, h1, h2⟩ := ho' t g u a ha
    exact ⟨τ, h1, h2.trans (congrFun (congrFun (congrFun e.symm t) g) u)⟩
  · show ∃ b', verifyInternal ml65 real b' _ _ (unpack _ _ (read w (idx (addr (x.key j))))) = _
    rw [hidx j hj]
    exact hv j hj

theorem extraction_faithful (hS : ∀ y w, S.rel y w → y.2.Holds y.1 (read w)) (T) : (byExtraction b S read T).Faithful := by
  intro _ s lists (x : Shown) w e _ hr he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have := Nat.sInf_mem (s := {j | j ∈ x.signers ∧ (x.key j, x.message j) = (x.key i, x.message i)})
    ⟨i, (mem_sort _).1 hi, rfl⟩
  refine ⟨mem_singleton_self _, le_rfl, fun _ => _, rfl, ?_⟩
  have h := (show x.Holds T (read w) from hS _ _ hr).2 _ this.1
  dsimp only at h
  rw [(Prod.mk.inj this.2).1, (Prod.mk.inj this.2).2] at h
  exact h

section Shape
variable {Γ : Scheme} [Inhabited Γ.Sig] {D : DigestScheme Addr} {ι : Type} {F : Form Γ D} {G : ι → Form Γ (noDigest Γ.Sig)}
  {place : Γ.PK → Addr} {tail : ℝ} {lwe : (D.Table → Closed Prop) → ℝ}
variable (F place tail) in
/-- What the bounds by the digest ask of a form. -/
structure FormOk : Prop where
  place : ∀ o e, F.place o e = place e.1
  shown : ∀ o w w' e, F.digest o w e = F.digest o w' e
  binds : ∃ narrow, D.Binds narrow ∧ D.wide narrow ≤ tail
  faithful : F.Faithful
variable (h : FormOk F place tail)
include h

theorem FormOk.gaps {ε} (hE : ∀ T s, (F.at T s).Extracts ε) {U n} (A : F.Adversary U) (hA : Hashes A n) :
    let aim (u : Fin U) (pk : Fin U → Γ.PK) := place (pk u)
    let gap (u : Fin U) (good) := D.gap (tester A.machine (aim u) (· = u) good)
    let uf (u : Fin U) := Γ.euf .closed (forger A.machine (aim u) (· = u) u)
    (advantage A.machine ≤ ε n + ∑ u, (gap u F.proof.rel + uf u + tail)) ∧
    advantage A.machine ≤ ∑ u, (gap u ⊤ + uf u + (ε n + tail)) :=
  have t := atEachTable _ _ _ _ U A n ε hE hA
  let ⟨_, c, w⟩ := h.binds
  ⟨(paidOnce _ _ _ _ U A.machine place h.place _ c h.faithful).trans
      (add_le_add t.1 (sum_le_sum fun _ _ => add_le_add_right w _)),
    (flatDigest _ _ _ _ U A.machine place h.place h.shown _ c h.faithful).trans
      (sum_le_sum fun _ _ => add_le_add_right (add_le_add (t.2 _) w) _)⟩

theorem FormOk.classically (hl : ∀ t, D.gap t ≤ lwe t) (hG : ∀ T, (G T).Faithful) {ε} (hE : ∀ T s, (F.at T s).Extracts ε)
    (hE' : ∀ T T' s, ((G T).at T' s).Extracts ε) : Classically F G place tail lwe ε := fun U n =>
  ⟨fun A hA => have t := h.gaps hE A hA
    ⟨t.1.trans (add_le_add_right (sum_le_sum fun _ _ => add_le_add_left (add_le_add_left (hl _) _) _) _),
      t.2.trans (sum_le_sum fun _ _ => add_le_add_left (add_le_add_left (hl _) _) _)⟩,
    fun T A hA => (flat _ U _ A.machine (hG T)).trans (add_le_add_left (atEachTable _ _ _ _ U A n ε (hE' T) hA).1 _)⟩

theorem FormOk.lazily {P : Lazy.Pointwise D} {names L written} (hP : P.Lawful) (loc : Lazy.Local (F := F) names)
    (hw : ∀ test, Lazy.gap P.make test ≤ ∑ r, Lazy.lwe flatRing (Lazy.mix flatRing r (written test)) ∧
      ∀ r m, test.Calls (fun _ => true) m → (Lazy.mix flatRing r (written test)).Calls (fun _ => true) (flatRing.width * m))
    {ε} (hE : ∀ T s, (F.at T s).Extracts ε) : Lazily F place tail P names L written ε := by
  intro U n t B hB aim test uf
  have s := fun aim users good u => Lazy.same Addr U P names B hP loc aim users good u
  obtain ⟨t1, t2⟩ := h.gaps hE B.whole hB
  refine ⟨t1.trans (add_le_add_right (sum_le_sum fun u _ => ?_) _), t2.trans (sum_le_sum fun u _ => ?_), fun hR u =>
    ⟨fun good r => calls_mono ((hw _).2 r _ ((s _ _ good u).2 t L hR).1) (one_mul _).le, ((s _ _ ⊤ u).2 t L hR).2.1⟩⟩
  · exact add_le_add_left (add_le_add ((s (aim u) (· = u) F.proof.rel u).1.1.trans_le (hw _).1)
      (s (aim u) (· = u) ⊤ u).1.2.1.le) _
  · exact add_le_add_left (add_le_add ((s (aim u) (· = u) ⊤ u).1.1.trans_le (hw _).1) (s (aim u) (· = u) ⊤ u).1.2.1.le) _

theorem FormOk.quantumly [Fintype F.proof.In] [AddCommGroup F.proof.Out] [∀ T, Fintype (G T).proof.In]
    [∀ T, AddCommGroup (G T).proof.Out] (hl : ∀ t, D.gap t ≤ lwe t) (hG : ∀ T, (G T).Faithful) {ext ext' ε}
    (hE : ∀ T s, Quantum.QExtracts (F.at T s) ext ε) (hE' : ∀ T T' s, Quantum.QExtracts ((G T).at T' s) (ext' T) ε) :
    Quantumly F G place tail lwe ext ext' ε := fun U W _ N q d n =>
  let ⟨_, c, w⟩ := h.binds
  ⟨fun A hA => ⟨((Quantum.shown F U W N A ext ε q d n place h.place h.shown hE hA).2 _ c h.faithful).1.trans
        (add_le_add_right (sum_le_sum fun _ _ => add_le_add (add_le_add_left (hl _) _) w) _),
      (flatDigest _ _ _ _ U A.shadow.machine place h.place h.shown _ c h.faithful).trans (sum_le_sum fun u _ =>
        add_le_add (add_le_add_left (hl _) _) (add_le_add ((Quantum.atEachTable _ U W N A ext ε q d n hE hA).2 _) w))⟩,
    fun T A hA => (Quantum.unchanged _ U W N A _ q d n hA).trans_le ((flat _ U _ _ (hG T)).trans
      (add_le_add_left (Quantum.atEachTable _ U W N A _ ε q d n (hE' T) hA).1 _))⟩
end Shape

theorem carried : Streams.Carries Ring.source Addr := Streams.carries _ _
theorem tails : streamed.Binds (Streams.narrow Ring.source) ∧ streamed.wide (Streams.narrow Ring.source) ≤ 1 / 2 ^ 276 :=
  ⟨carried.1 fun _ _ _ => by show (2 ^ 41 - 1318911) / 128 * (127 + 1) ≤ 2 ^ 41 - 1318911; decide,
    carried.2.1.trans (ringTails Addr (by simp) (flatRing, 276) (by simp)).2⟩
theorem matrices_congr {T T' : streamed.Table} {α} (h : T α = T' α) :
    Streams.matrices Ring.source T α = Streams.matrices Ring.source T' α := by
  unfold Streams.matrices; rw [h]

theorem on_mono {St : Type} {S : ProofSystem St} {ok ok' : St → Prop} (h : ∀ y, ok' y → ok y) {ε}
    (hE : (S.on ok).Extracts ε) : (S.on ok').Extracts ε := fun n P hP => by
  refine le_trans ?_ (hE n P hP)
  simp only [ProofSystem.cheats, chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  simp only [bind_eq, pure_eq, wp_bind, wp_ret]
  exact wp_mono _ fun _ => wp_mono _ fun _ => ind_mono fun a => ⟨a.1, fun c => a.2 fun o => c (h _ o)⟩
theorem on_mono' {St : Type} {S : ProofSystem St} [Fintype S.In] [AddCommGroup S.Out] {ok ok' : St → Prop}
    (h : ∀ y, ok' y → ok y) {ext ε} (hE : Quantum.QExtracts (S.on ok) ext ε) : Quantum.QExtracts (S.on ok') ext ε := by
  intro W _ K P ψ q d n hP hψ
  refine le_trans ?_ (hE W K P ψ q d n hP hψ)
  simp only [chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  simp only [bind_eq, pure_eq, wp_bind, wp_ret]
  exact wp_mono _ fun _ => ind_mono fun a => ⟨a.1, fun c => a.2 fun o => c (h _ o)⟩
theorem under_whole (T) (y : Table × Shown) (h : ∃ x, y = (T, x)) : Under T y := by
  obtain ⟨x, rfl⟩ := h; exact fun _ _ => rfl

theorem digest_local : Lazy.Local (F := byDigest b S) Shown.places := by
  intro T T' (x : Shown) h
  refine ⟨fun _ => Prod.ext (funext fun α => ite_congr rfl (fun a => matrices_congr (h α a)) fun _ => rfl) rfl,
    fun _ => and_congr_right' (and_congr_right' (forall₂_congr fun α a => by rw [h α a])), fun K w e _ => ?_⟩
  refine congrArg (fun G => unpack e.1 e.2 (decode flatRing K G x.value)) (sum_congr rfl fun β hβ => matrices_congr (h β ?_))
  exact mem_places.2 (mem_image.1 hβ)

theorem blind : Blind b S := fun U M w aim users =>
  ⟨funext fun T => by simp only [tester, play, bind_eq, pure_eq, serve_bind, serve_ret, bind_assoc', ret_bind]; rfl,
    fun u => funext fun pk => by
      simp only [forger, play, bind_eq, pure_eq, serve_bind, serve_ret, bind_assoc', ret_bind]; rfl⟩

section
variable (hS : ∀ y w, S.rel y w → y.2.Holds y.1 (read w))
include hS
theorem fit : FormOk (byDigest b S) addr (1 / 2 ^ 276) := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, ⟨_, tails⟩, digest_faithful hS⟩
omit hS in
theorem under_stmt (T) (y) (h : ∃ o, y = (byDigest b S).stmt T () o) : Under (Streams.matrices Ring.source T) y := by
  obtain ⟨_, e⟩ := h; rw [e]; exact under_cut _ _

theorem digestBounds {ε} (h : ∀ T, (S.on (Under T)).Extracts ε) : DigestBounds b S read ε :=
  (fit hS).classically carried.2.2.1 (extraction_faithful hS) (fun T _ => on_mono (under_stmt T) (h _))
    fun T _ _ => on_mono (under_whole T) (h T)
theorem digestOnDemand {ε} (h : ∀ T, (S.on (Under T)).Extracts ε) : DigestOnDemand b S ε :=
  (fit hS).lazily carried.2.2.2.1 digest_local carried.2.2.2.2 fun T _ => on_mono (under_stmt T) (h _)
theorem digestQuantumBounds [Fintype S.In] [AddCommGroup S.Out] {ext ε}
    (h : ∀ T, Quantum.QExtracts (S.on (Under T)) ext ε) : DigestQuantumBounds b S read ext ε :=
  (fit hS).quantumly carried.2.2.1 (extraction_faithful hS) (fun T _ => on_mono' (under_stmt T) (h _))
    fun T _ _ => on_mono' (under_whole T) (h T)
end

/-! ## The words that a game reads depend on its trees alone -/

theorem flat_congr {T : Sorts} {G G' : Compile.Game T} (hd : G.dig = G'.dig) (hc : G.cv = G'.cv) (hl : G.len = G'.len)
    (hf : G.fill = G'.fill) (hV : ∀ c, (G.V c).commits = (G'.V c).commits ∧ (G.V c).depth = (G'.V c).depth ∧
      (G.V c).rowLen = (G'.V c).rowLen ∧ (G.V c).root = (G'.V c).root ∧ (G.V c).kd = (G'.V c).kd) : G.flat = G'.flat := by
  have key : G.key = G'.key := by funext c u; cases c <;> simp only [Game.key, hd, hc]
  have field : G.field = G'.field := by
    funext c l; cases c <;> cases l <;> simp only [Game.field, (hV _).1, (hV _).2.1, (hV _).2.2.2.1, (hV _).2.2.2.2]
  have fits : G.Fits = G'.Fits := by funext ch c; cases c <;> simp only [Game.Fits, hl, (hV _).2.2.1]
  funext D ch
  have reads : G.Reads D ch = G'.Reads D ch := funext fun c => propext ⟨fun h => by
      induction h with
      | own h => exact .own h
      | down _ a b e ih => exact .down ih (fits ▸ a) b (field ▸ key ▸ e), fun h => by
      induction h with
      | own h => exact .own h
      | down _ a b e ih => exact .down ih (fits ▸ a) b (field ▸ key ▸ e)⟩
  have pick : ∀ {c c' : Prop} {r r' : T.Row → Prop} {f f' : T.Row} {i : Decidable (c ∧ ∃ row, r row)}
      {i' : Decidable (c' ∧ ∃ row, r' row)}, c = c' → r = r' → f = f' →
      (@dite _ _ i (fun h => h.2.choose) fun _ => f) = @dite _ _ i' (fun h => h.2.choose) fun _ => f' := by
    rintro _ _ _ _ _ _ i i' rfl rfl rfl
    rw [Subsingleton.elim i i']
  exact congrArg (Flat.mk ch.msg) (funext₂ fun t x => pick (by rw [(hV _).1]) (by rw [reads]) hf)

theorem holds_under {T T' : Table} {x : Shown} (h : Under T (T', x)) {d} (hx : x.Holds T d) : x.Holds T' d := by
  refine ⟨⟨hx.1.1, fun t g u a ha => ?_⟩, hx.2⟩
  have e : ∑ i ∈ x.signers, T' (addr (x.key i)) * red flatRing (d i) = ∑ i ∈ x.signers, T (addr (x.key i)) * red flatRing (d i) :=
    sum_congr rfl fun i hi => congrArg (· * _) (h i hi)
  obtain ⟨τ, h1, h2⟩ := hx.1.2 t g u a ha
  exact ⟨τ, h1, h2.trans (congrFun (congrFun (congrFun e.symm t) g) u)⟩

end Aggregate.Flat
