import Gyre.Engine.Proof.ProgressBatch
import Gyre.Engine.Proof.ProgressTasks
/-! # The coordinator's run on fixed coins and oracles -/
noncomputable section
namespace Gyre.Engine.Progress
open Common Gyre.Circuit Classical Finset Polynomial Witness Strong
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {g : Oracle p} {J : Finset (Party p)}

/-- A process has read the challenge zero. -/
def ZeroCoin (s : State p) : Prop := ∃ x ∈ s.procs, .coin 0 ∈ x.view
theorem zero_of {b : Bat p} {s : State p} {U U' : View p} (hJ : b.D.Nonempty) (h : .coin 0 ∈ U) (hp : U <+: U')
    (a : At b.M s b.D (b.proc U')) : ZeroCoin s := by
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨n, -, hn, -⟩ := a j hj
  exact ⟨_, List.mem_of_getElem? hn, List.mem_cons_of_mem _ (hp.subset h)⟩
theorem inClear_run (b : Bat p) (U : View p) : inClear H E ω b U =
    ((programIn gyre H E (size b.sid b.D) (fun i => (b.task.keyPoly gyre H E ω i).eval 0) (tapeClear ω b.M b.D b.h) b.task).run U).1 :=
  congrArg Prod.fst (clear_at b U)
theorem count_listing (J : Finset (Party p)) (base) : ({i | (listing J base i).isSome} : Finset (Party p)) = J := by
  ext i; by_cases hi : i ∈ J <;> simp [listing, hi]
abbrev blank : State p := ⟨[], [], [], [], []⟩
theorem key_spec {B} (h : Enough J B) (m : Bytes) (n : ℕ) (hn : 23 ≤ n) {k : Material Fq}
    (hk : (keyPrepare fun i => tapeClear ω (listing J 0) J (batOf ω g J 0 .keygen).h (2944 + i)).run.2 = some k) :
    let y := go H E ω g (batchOf H E J 0 .keygen m n) blank
    ZeroCoin y.2 ∨ ∃ rho t s1, outline H E (.keygen, listing J 0) J y.1.2.1 = .store rho t s1 ∧
      let name : Name p := ⟨listing J 0, .dealt J y.1.1 :: y.1.2.1, rho, t⟩
      (rho, t) = (keyFinish E k).run.2 ∧ (fun i => (keyPoly gyre H E ω name i).eval 0) = k.s1 ∧
      (∀ w B, Keyed gyre H E ω (.sign name w B) J y.2) ∧ opened y.2 = 0 ∧ y.2.procs.length = #J := by
  intro y
  obtain ⟨h1, mo, h3, -, ⟨U', h4, h5⟩, h6, h7⟩ := batch_spec (H := H) (E := E) (ω := ω) (g := g) (s := blank) h.ok h.honest h.count.1 h.count.2.1
    .keygen m n .refl (by have := h.count.2.2; simp; omega) nofun
  set b := batOf ω g J 0 .keygen
  change y.1 = (b.h, trail (coinAt g b) m n (inClear H E ω b []) []) at h1
  change Mono gyre H E ω blank y.2 at mo
  have hq := h.ok.2.1.trans h.count.1
  obtain ⟨j₀, hj₀⟩ : J.Nonempty := card_pos.1 (by omega)
  have ec (U) : inClear H E ω b U = ((keygen E (tapeClear ω b.M b.D b.h)).run U).1 := by
    rw [inClear_run]
    exact congrArg (fun c : Plan Fq => (c.run U).1) (if_pos (by simpa only [size, rowsOf, b, batOf, Bat.sid, count_listing] using h.key))
  have e0 : inClear H E ω b [] = keygen E (tapeClear ω b.M b.D b.h) := ec []
  simp only [show batOf ω g J (blank : State p).procs.length .keygen = b from rfl, e0] at h1 h4 h5 h6 h7
  rcases trail_key (E := E) (coinAt g b) m (tapeClear ω b.M b.D b.h) hk n hn with z | ⟨W, z1, z2, z3⟩
  · exact .inl (zero_of (b := b) ⟨j₀, hj₀⟩ z h4 h5)
  right
  rw [← ec] at z3
  generalize hc : (shared H E ω b W).1 = c
  rw [inClear, hc] at z3
  obtain ⟨v, nt, c, rfl⟩ : ∃ v n c', c = .show v n c' := by cases c <;> first | exact ⟨_, _, _, rfl⟩ | cases z3
  simp only [Plan.map, Plan.show.injEq] at z3
  have z4 := congrFun z3.2.2 (tVec E k (rhoVec k))
  generalize hd : c (tVec E k (rhoVec k)) = d at z4
  obtain ⟨rho, t, s1, rfl⟩ : ∃ rho t s1, d = .store rho t s1 := by cases d <;> first | exact ⟨_, _, _, rfl⟩ | cases z4
  simp only [Plan.map, Plan.store.injEq] at z4
  have e : (shared H E ω b y.1.2.1).1 = .store rho t s1 := by
    rw [h1, z1, shared, sharing_snoc, hc, Plan.after_eq]; simp only [Plan.pre, hd]; rfl
  have ho := outline_eq (H := H) (E := E) (ω := ω) b y.1.2.1
  rw [e] at ho
  change (outline H E (.keygen, listing J 0) J y.1.2.1).map _ = _ at ho
  generalize outline H E (.keygen, listing J 0) J y.1.2.1 = o at ho
  obtain ⟨s', rfl⟩ : ∃ s', o = .store rho t s' := by
    cases o <;> simp only [Plan.map, reduceCtorEq, Plan.store.injEq] at ho
    exact ⟨_, by rw [ho.1, ho.2.1]⟩
  refine ⟨rho, t, s', rfl, ?_⟩
  intro name
  have eh : y.1.1 = b.h := by rw [h1]
  have ek : keyPoly gyre H E ω name = s1 := by
    have e' := e
    simp only [shared, sharing, Bat.sid, b, batOf, Task.keyPoly] at e'
    simp only [keyPoly, name, eh, b, batOf, e']
  refine ⟨?_, by rw [ek]; exact z4.2.2, ?_, by rw [show opened y.2 = _ from h6, z2]; rfl, by simpa using h3⟩
  · rw [keyFinish_eq]
    simp only [Circ.run, Round.value, List.map_nil, List.nil_append, z4.1, z4.2.1]
  rintro w B _ _ _ ⟨⟩
  refine ⟨ek ▸ (e ▸ (node_at b gyreGood (s := y.2) (J := J) nofun hj₀ _).2 : (Plan.store rho t s1).Low p.f), fun j hj => ?_⟩
  obtain ⟨x, hx⟩ := h7 W _ rho t s1 z1 (by rw [hc]; exact hd) j hj
  obtain ⟨v, hv⟩ : ∃ v, y.2.stored j name = some v := by
    have : (y.2.disk.find? fun x => x.1 = j ∧ x.2.1 = name).isSome := List.find?_isSome.2 ⟨_, hx, by simp [name, h1]; rfl⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 this
    exact ⟨_, by rw [State.stored, hv]; rfl⟩
  rw [hv]
  exact congrArg some ((mo.right _ (stored_mem hv)).resolve_left nofun)
theorem prepared_eq (name : Name p) (B) (τ : ℕ → Fq) {U : View p} (h : (prepareAll gyre (E name.rho) B τ).run.1.map .sums <+: U) :
    prepared E name B U = some (readyIn (prepareAll gyre (E name.rho) B τ).run.2).length := by
  obtain ⟨X, rfl⟩ := h
  have e := prepareAll_map (forget Fq) gyreGood (E name.rho) B τ
  have e' : together true 10 (List.replicate B (prepare (E name.rho) (0 : Tape PUnit))) = prepareAll gyre (E name.rho) B (forget Fq ∘ τ) := by
    unfold prepareAll
    exact congrArg _ ((congrArg (List.replicate · _) List.length_range.symm).trans (List.map_const' ..).symm)
  have f (l : List (List Fq)) (φ : Event p → Option (List Fq)) (hφ : ∀ o, φ (.sums o) = some o) : (l.map .sums).filterMap φ = l := by
    simp [List.filterMap_map, hφ]
  unfold prepared
  rw [e', e, List.filterMap_append, f _ _ fun _ => rfl]
  erw [fed_more]
  refine congrArg some (Eq.trans ?_ ((congrArg List.length (readyIn_image (forget Fq) (gyreGood.map (forget Fq)) _)).trans (List.length_map _)))
  refine congrArg List.length (congrArg (List.filterMap · _) (funext fun c => ?_))
  cases c <;> rfl
def endOf : Circ PUnit (Option Sig) → Option Sig | .ret σ => σ | _ => none
theorem signature_at (b : Bat p) (name : Name p) (W : View p) (o₁ o₂ o) {v note} (h : (inClear H E ω b W).front = (3, v, note)) :
    signature H E name b.sid b.D (W ++ [.shown o₁, .shown o₂]) o = (accepted H E name note o₁ o₂).bind fun i =>
      endOf (fed (publicPart H E name (note.getD i ([], []))) (pieces o₁ o₂ i ++ [o])) := by
  have ho := congrArg Plan.front (outline_eq (H := H) (E := E) (ω := ω) b W)
  rw [inClear, Plan.front_map] at h
  rw [Plan.front_map, Plan.front_map] at ho
  unfold signature
  rw [show List.dropLast (List.dropLast (W ++ [Event.shown o₁, Event.shown o₂])) = W by
      rw [show W ++ [Event.shown o₁, Event.shown o₂] = W ++ [Event.shown o₁] ++ [Event.shown o₂] by simp, List.dropLast_concat, List.dropLast_concat],
    show List.drop (List.length (W ++ [Event.shown o₁, .shown o₂]) - 2) (W ++ [Event.shown o₁, .shown o₂]) = [.shown o₁, .shown o₂] by simp]
  generalize outline H E b.sid b.D W = c at ho
  simp only [Prod.mk.injEq] at h ho
  rw [h.1, h.2.2] at ho
  cases c <;> simp only [Plan.front, Nat.reduceEqDiff, false_and, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat] at ho
  rw [ho.2.2]
  refine congrArg (Option.bind _) (funext fun i => ?_)
  cases fed (publicPart H E name (note.getD i ([], []))) (pieces o₁ o₂ i ++ [o]) <;> rfl
attribute [local irreducible] List.ofFn finish prepare keyPrepare accepted publicPart fed pieces Circ.run in
/-- The run ends well, unless the key's tape is void or a challenge is zero. -/
theorem honest_spec {B} (h : Enough J B) (w : ℕ) (m : Bytes) {k : Material Fq}
    (hk : (keyPrepare fun i => tapeClear ω (listing J 0) J (batOf ω g J 0 .keygen).h (2944 + i)).run.2 = some k) :
    let y := go H E ω g (honest H E J w B m) blank
    ZeroCoin y.2 ∨ ∃ name σ n, y.1 = some (name, σ, some n) ∧ name.rho = (keyFinish E k).run.2.1 ∧
      n = (readyIn (prepareAll gyre (E name.rho) B
        (tapeClear ω (listing J #J) J (batOf ω g J #J (.sign name w B)).h)).run.2).length ∧
      (∀ j ∈ J, (y.2.stored j name).isSome ∧ ∃ i ∈ listing J #J j, ∃ x ∈ y.2.procs[i]?,
        (node gyre H E ω y.2 (.sign name w B, listing J #J) j x.view).2) ∧
      σ.elim (opened y.2 = n) (Valid H (name.rho, E name.rho) name.t m) := by
  intro y
  set y₁ := go H E ω g (batchOf H E J 0 .keygen m (40 + 4 * B)) blank with hy₁
  rcases key_spec (H := H) (E := E) h m (40 + 4 * B) (by omega) hk with ⟨x, hx, z⟩ | ⟨rho, t, s', e1, e2, e3, kd, e4, e5⟩
  · obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
    have : Later gyre H E ω y₁.2 y.2 := by simp only [y, honest, go_bind, ← hy₁]; exact go_later _ _
    obtain ⟨x', h1, -, -, -, h2, -⟩ := ((reaches p gyre gyreGood H E ω h.ok).1 _ _ this).1.procs n x hn
    exact .inl ⟨x', List.mem_of_getElem? h1, h2.subset z⟩
  rw [← hy₁] at e1 e3 kd e4 e5
  set name : Name p := ⟨listing J 0, .dealt J y₁.1.1 :: y₁.1.2.1, rho, t⟩ with hname
  obtain ⟨h1, mo, -, -, ⟨U', h4, h5⟩, h6, -⟩ := batch_spec (H := H) (E := E) (ω := ω) (g := g) (s := y₁.2) h.ok h.honest h.count.1 h.count.2.1
    (.sign name w B) m (40 + 4 * B) (go_later _ _) (by have := h.count.2.2; omega) (kd w B)
  rw [e5] at h1 mo h4 h5 h6
  set b := batOf ω g J #J (.sign name w B)
  set y₂ := go H E ω g (batchOf H E J #J (.sign name w B) m (40 + 4 * B)) y₁.2 with hy₂
  have ey : y = (some (name, signature H E name b.sid b.D y₂.1.2.1 y₂.1.2.2, prepared E name B y₂.1.2.1), y₂.2) := by
    simp only [y, honest, go_bind, ← hy₁, e1, ← hname, ← hy₂, go_pure]; rfl
  have hq := h.ok.2.1.trans h.count.1
  have hs : 2944 + 137077 * B ≤ size b.sid b.D := by simpa only [size, rowsOf, b, batOf, Bat.sid, count_listing] using h.attempts.1
  have ec (U) : inClear H E ω b U = ((sign gyre H (rho, E rho) t k.s1 w B (tapeClear ω b.M b.D b.h)).run U).1 := by
    rw [inClear_run, ← e3]
    refine congrArg (fun c : Plan Fq => (c.run U).1) ((if_pos (by omega)).trans ?_)
    rw [show min B ((size b.sid b.D - 2944) / gyre.len) = B from
      min_eq_left ((Nat.le_div_iff_mul_le (by decide)).2 (show B * 137077 ≤ size b.sid b.D - 2944 by omega))]; rfl
  have e0 : inClear H E ω b [] = _ := ec []
  simp only [Plan.run_nil] at e0
  rw [e0] at h1 h4 h6
  rw [ey]
  rcases trail_sign (H := H) (coinAt g b) m (rho, E rho) t k.s1 w B (tapeClear ω b.M b.D b.h) h.attempts.2 _ le_rfl with z | ⟨⟨z0, zl⟩, z⟩
  · exact .inl (zero_of (b := b) (card_pos.1 (by show 0 < #J; omega)) z h4 h5)
  have ep : prepared E name B y₂.1.2.1 = some (readyIn (prepareAll gyre (E rho) B (tapeClear ω b.M b.D b.h)).run.2).length := by
    rw [h1]; exact prepared_eq name B _ z0
  rw [ep]
  refine .inr ⟨name, _, _, rfl, congrArg Prod.fst e2, rfl,
    fun j hj => ⟨by rw [((kd w B).mono mo _ _ _ rfl).2 j hj]; rfl, ?_⟩, ?_⟩
  · obtain ⟨i, hi, hx, -⟩ := h5 j hj
    refine ⟨i, hi, _, hx, ?_⟩
    have e₁ := congrArg Prod.snd (node_at b gyreGood ((kd w B).mono mo) hj U').1
    have e₂ := congrArg Prod.snd (clear_at (H := H) (E := E) (ω := ω) b U')
    have e₃ : programIn gyre H E (size b.sid b.D) (fun i => (b.task.keyPoly gyre H E ω i).eval 0) (tapeClear ω b.M b.D b.h) b.task =
        sign gyre H (rho, E rho) t k.s1 w B (tapeClear ω b.M b.D b.h) := (inClear_run b []).symm.trans e0
    rw [e₃] at e₂
    exact e₁.trans (e₂.trans (Plan.locked_mono _ h4 zl))
  rw [h1, h6, e4, zero_add]
  dsimp only
  rcases z with ⟨z1, z2, V₀, o, z3⟩ | ⟨W, n', rs', z1, z2, z3, z4, z5, z6⟩
  · have : signature H E name b.sid b.D (V₀ ++ [.echoed, .shown o]) = fun _ => none := by
      funext x; unfold signature
      rw [show List.drop (List.length (V₀ ++ [Event.echoed, .shown o]) - 2) (V₀ ++ [Event.echoed, .shown o]) = [.echoed, .shown o] by simp]
      split; · rename_i e; cases e
      rfl
    rw [z2, z3, this]
    exact (congrArg List.length z1).symm
  have f0 := ((set_true (p := p) gyreGood H (.of (rho, E rho) t) t k.s1 w n' m z1).1 0 (by decide)).2
  rw [show (joined _ 0 : View p) = [] from rfl, Plan.run_nil, ← z3, ← ec, if_pos rfl] at f0
  have j2 (os) : (joined os 2 : View p) = [.shown (os.flatMap (·.getD 0 [])), .shown (os.flatMap (·.getD 1 []))] := by
    simp [joined, List.range_succ]
  rw [z4, j2]
  rcases set_sig (H := H) (E := E) name k.s1 (rs'.take (w + 1)) m with ⟨x1, x2⟩ | ⟨i, r, o₃, σ, x1, x2, -, x3, x4, x5⟩
  · refine (congrArg (Option.elim · _ _) ((signature_at b name W _ _ _ f0).trans (congrArg (Option.bind · _) x2))).mpr ?_
    have := z6 x1
    rw [z4, j2] at this
    exact this
  · rw [z5.trans (congrArg (·.getD []) x3), Option.getD_some]
    refine (congrArg (Option.elim · _ _) ((signature_at b name W _ _ _ f0).trans
      ((congrArg (Option.bind · _) x4).trans (congrArg endOf x5)))).mpr ?_
    have hr : r ∈ readyIn (prepareAll gyre (E rho) B (tapeClear ω b.M b.D b.h)).run.2 :=
      z2.subset (List.mem_of_mem_take (List.mem_of_getElem? x1))
    obtain ⟨c, hc, hcr⟩ := List.mem_filterMap.1 hr
    have := together_run_snd gyre.rounds ((List.range B).map fun a => gyre.prepare (E rho) fun i => tapeClear ω b.M b.D b.h (2944 + gyre.len * a + i))
    have mem := List.mem_map_of_mem (f := fun c : Circ Fq (Option (gyre.Ready Fq)) => c.run.2) hc
    rw [show List.map _ (prepareAll gyre (E rho) B (tapeClear ω b.M b.D b.h)).run.2 = _ from this, List.map_map] at mem
    obtain ⟨a, -, ha⟩ := List.mem_map.1 mem
    have hv := Main.signs H E _ (fun i => tapeClear ω b.M b.D b.h (2944 + 137077 * a + i)) k r m σ hk
    rw [← e2] at hv
    refine hv (ha.trans ?_) x2
    cases c
    · rw [Circ.run]; exact hcr
    · cases hcr
end Gyre.Engine.Progress
