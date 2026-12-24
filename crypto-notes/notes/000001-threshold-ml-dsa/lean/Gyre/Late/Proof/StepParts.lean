import Gyre.Late.Proof.StepGrow
import Gyre.Late.Proof.Translate
/-! # The step for parts -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

theorem serve_mapM_p {X α β ι : Type} {Y : X → Type} (K : (x : X) → List β → Prog Q R (Y x × List β)) (f : ι → Prog X Y α)
    (a : ι → α) (e : ι → List β) (h : ∀ i l, (f i).serve K l = pure (a i, e i ++ l)) (L : List ι) (l : List β) :
    (L.mapM f).serve K l = pure (L.map a, L.reverse.flatMap e ++ l) := by
  induction L generalizing l with
  | nil => rfl
  | cons i L ih => simp [List.mapM_cons, serve_seq, h, ih]
theorem serve_foldlM_p {X α ι τ : Type} {Y : X → Type} (K : (x : X) → τ → Prog Q R (Y x × τ)) (f : α → ι → Prog X Y α)
    (v : α → ι → α) (t : τ) (h : ∀ a i, (f a i).serve K t = pure (v a i, t)) (L : List ι) (a : α) :
    (L.foldlM f a).serve K t = pure (L.foldl v a, t) := by
  induction L generalizing a with
  | nil => rfl
  | cons i L ih => simp [List.foldlM_cons, serve_seq, h, ih]
theorem via_foldlM_p {X α ι : Type} {Y : X → Type} (K : (x : X) → Prog Q R (Y x)) (f : α → ι → Prog X Y α)
    (v : α → ι → α) (h : ∀ a i, (f a i).via K = pure (v a i)) (L : List ι) (a : α) : (L.foldlM f a).via K = pure (L.foldl v a) := by
  induction L generalizing a with
  | nil => rfl
  | cons i L ih => simp [List.foldlM_cons, via_bind, h, ih]
theorem via_mapM_p {X α ι : Type} {Y : X → Type} (K : (x : X) → Prog Q R (Y x)) (f : ι → Prog X Y α) (a : ι → α)
    (h : ∀ i, (f i).via K = pure (a i)) (L : List ι) : (L.mapM f).via K = pure (L.map a) := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [List.mapM_cons, via_bind, h, ih]
def fold (j : Party p) (G : Finset (Party p)) (y : Party p → Fq) (a : Fq) : Fq :=
  (G.erase j).toList.foldl (fun a i => if j < i then a + y i else a - y i) (weight G j * a)
def padAt (T : (x : In κ) → x.Out) (x : Proc κ) (sid d : κ.Digest) (u : κ.Slot) (i : Party p) : Fq :=
  T (.pad (if i ∈ p.C then some (x.pads i) else none) sid d u (min i x.party) (max i x.party))
variable (F) in
def itemVal (T : (x : In κ) → x.Out) (x : Proc κ) (sid : κ.Digest) (V : Seen κ) (g : ℕ → Option (Finset (Party p))) (v : List Fq) (i : ℕ) : Fq :=
  match g i with
  | some G => if x.party ∈ G then fold x.party G (padAt T x sid (digest F T (.group V.V G)) (F.slot v.length #V.D i)) (v.getD i 0) else 0
  | none => 0
variable (F) in
def itemLog (T : (x : In κ) → x.Out) (j : Party p) (V : κ.Digest) (g : ℕ → Option (Finset (Party p))) (i : ℕ) : List (Entry κ) :=
  match g i with
  | some G => if j ∈ G then [.datum (.group V G) (digest F T (.group V G))] else []
  | none => []
variable (F) in
def PartsOk (V : Seen κ) (g : ℕ → Option (Finset (Party p))) (n : ℕ) : Prop :=
  (∀ i < n, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * p.f + 1) ∧ Set.InjOn (F.slot n #V.D) (Set.Iio n)
theorem late_parts (hook : Hook κ Q R σ) (ω : Draws κ) {n : ℕ} {s : State κ} {x : Proc κ} (hx : s.procs[n]? = some x) {b} (hb : x.batch = some b)
    (hh : x.halted = false) {V} (hV : x.seen = some V) {v k} (hc : (place Γ H E s x).1 = .sum v k) {g} (ok : PartsOk F V g v.length) (z : σ)
    (T : (x : In κ) → x.Out) (l : List (Entry κ)) : (drive F Γ H E hook ω (.parts n g) s z).serve (resolveT F T) l =
      pure (((List.range v.length).map (itemVal F T x b.1 V g v), s, z), (List.range v.length).reverse.flatMap (itemLog F T x.party V.V g) ++ l) := by
  simp only [drive, Move.proc, hx, hb, Option.elim, step, hh, hV, hc]
  rw [if_pos (by exact ok), serve_map, serve_mapM_p _ _ (itemVal F T x b.1 V g v) (itemLog F T x.party V.V g)]
  · rfl
  intro i l
  unfold itemVal itemLog
  cases g i with
  | none => rfl
  | some G =>
    dsimp only
    split
    · simp only [part, hash, serve_seq, serve_call, resolveT_datum, pure_bind]
      exact serve_foldlM_p _ _ _ _ (fun _ _ => rfl) _ _
    · rfl
theorem late_parts_no (hook : Hook κ Q R σ) (ω : Draws κ) {n : ℕ} {s : State κ} {g}
    (no : ∀ x b V v k, s.procs[n]? = some x → x.batch = some b → x.halted = false → x.seen = some V → (place Γ H E s x).1 = .sum v k →
      ¬ PartsOk F V g v.length) (z : σ) (T : (x : In κ) → x.Out) (l : List (Entry κ)) :
    (drive F Γ H E hook ω (.parts n g) s z).serve (resolveT F T) l = pure (([], s, z), l) := by
  cases hx : s.procs[n]? with
  | none => simp only [drive, Move.proc, hx]; rfl
  | some x =>
    cases hb : x.batch with
    | none => simp only [drive, Move.proc, hx, hb, Option.elim]; rfl
    | some b =>
      simp only [drive, Move.proc, hx, hb, Option.elim, step]
      cases hh : x.halted with
      | true => rfl
      | false =>
        cases hV : x.seen with
        | none => rfl
        | some V =>
          rcases hc : (place Γ H E s x).1 with ⟨v, k⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> try rfl
          dsimp only
          rw [if_neg (by exact no x b V v k hx hb hh hV hc)]; rfl
theorem engine_parts (g₀ : Tables κ) (hook : Engine.Hook p Q R σ') (ω : Coins p) {n : ℕ} {s : Engine.State p} {x : Engine.Proc p}
    (hx : s.procs[n]? = some x) {M} (hM : x.members = some M) (hh : x.halted = false) {v k D h rest} (hV : x.view = .dealt D h :: rest)
    (hc : (Engine.node Γ H E ω s (x.task, M) x.party x.view).1 = .sum v k) {g : ℕ → Option (Finset (Party p))}
    (ok : ∀ i < v.length, ∀ G ∈ g i, G ⊆ D ∧ #G = 2 * p.f + 1) (z : σ') :
    engineHost (κ := κ) (Γ := Γ) (H := H) (E := E) g₀ hook ω (.inl (.parts n g)) (s, z) = pure ((List.range v.length).map fun i => match g i with
      | some G => if x.party ∈ G then fold x.party G (fun a => g₀.1 (.inr ((x.task, M), x.view, G, i, min a x.party, max a x.party))) (v.getD i 0) else 0
      | none => 0, s, z) := by
  simp only [engineHost, Engine.answer, Engine.Move.proc, hx, hM, Option.elim, Engine.step, hc, hh]
  rw [hV]
  simp only [Bool.false_eq_true, if_false, if_pos ok, via_map]
  rw [via_mapM_p]
  · rfl
  intro i
  cases g i with
  | none => rfl
  | some G =>
    dsimp only
    split
    · exact via_foldlM_p _ _ _ (fun _ _ => rfl) _ _
    · rfl
theorem node_len (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) {s : State κ} (hi : Inv ν s) (hu : Under ρ s) {x y : Proc κ}
    (hx : x ∈ s.procs) (hy : y ∈ ρ.procs) (hg : x.blank.Grows y) {b} (hb : x.batch = some b) (D rest) :
    (node Γ H E ρ y D rest).1.front.2.1.length = (node Γ H E s x D rest).1.front.2.1.length := by
  have hby : y.batch = some b := (hg.2.2.2.1 b hb).1
  have hj : y.job = x.job := hg.2.1
  have hk : (ρ.key y).1 = (s.key x).1 ∧ (ρ.key y).2.1 = (s.key x).2.1 := by
    obtain ⟨obj, l₁, -⟩ := hi.joined x hx b.1 b.2 hb
    obtain ⟨obj', l₂, -⟩ := hS.2.1.joined y hy b.1 b.2 hby
    have e := (list_unique hS.2.2.1 l₂ (log_sub hu l₁)).2.2.2
    unfold State.named at e
    rw [hj] at e
    cases h : x.job with
    | keygen => simp only [State.key, hj, h, and_self]
    | sign c a w B => rw [h] at e; simpa using e
  simp only [node, hby, hb, hj, hk.1, hk.2]
  exact front_len G H E _ _ _ _ _ _ _
theorem step_parts (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ) (g₀ : Tables κ)
    (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Engine.Hook p Q R σ') {Z : State κ → σ → σ' → Prop} {s : State κ} {s' : Engine.State p}
    {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel ρ ω s s') (hZ : Z s z z')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z') (n : ℕ)
    (g : ℕ → Option (Finset (Party p))) :
    Twin (StepRel ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g₀) hook (ω, ν) (.inr (.parts n g)) (s, z))
      (hostE F Γ H E ρ g₀ hook' (ω, ν) (.inr (.parts n g)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq]
  simp only [translate, serve_seq]
  rw [shadow_move hF g₀ ν _ (fun y t => engine_own g₀ hook' ω y t) (fun y t => engine_hash g₀ hook' ω y t)]
  by_cases yes : ∃ x b V v k, s.procs[n]? = some x ∧ x.batch = some b ∧ x.halted = false ∧ x.seen = some V ∧ (place Γ H E s x).1 = .sum v k ∧
      PartsOk F V g v.length
  swap
  · rw [late_parts_no hook _ fun x b V v k a₁ a₂ a₃ a₄ a₅ a₆ => yes ⟨x, b, V, v, k, a₁, a₂, a₃, a₄, a₅, a₆⟩,
      late_parts_no _ _ fun x' b V v k a₁ a₂ a₃ a₄ a₅ a₆ => yes ?_]
    · simp only [serve_pure, map_pure, pure_bind, Move.proc, faces_blank G, if_true]
      exact .ret fun _ => ⟨rfl, by simp [State.blank], hr, hZ⟩
    · obtain ⟨x, hx, rfl⟩ : ∃ x, s.procs[n]? = some x ∧ x' = x.blank := by simpa [State.blank, eq_comm] using a₁
      obtain ⟨v', k', c, l⟩ := (shape_cases (place_blank (H := H) (E := E) G s x).1).1 v k a₅
      exact ⟨x, b, V, v', k', hx, a₂, a₃, a₄, c, l ▸ a₆⟩
  obtain ⟨x, b, V, v, k, hx, hb, hh, hV, hc, ok⟩ := yes
  obtain ⟨v', k', hc', hl⟩ := (shape_cases (place_blank (H := H) (E := E) G s x).1.symm).1 v k hc
  rw [late_parts hook _ hx hb hh hV hc ok, late_parts _ _ (blank_at hx) hb hh hV hc' (hl ▸ ok)]
  have el : itemLog F (table0 F ρ Γ H E g₀) x.blank.party V.V g = itemLog F (table ρ F Γ H E g₀) x.party V.V g := rfl
  simp only [serve_pure, map_pure, pure_bind, Move.proc, faces_blank G, el, hl, List.map_eq_nil_iff, List.range_eq_nil]
  have rest : ∀ l, s.log <:+ l → Rel ρ ω { s with log := l } s' ∧ Z { s with log := l } z z' := fun l h =>
    ⟨rel_log hr l, hZm _ h fun m y hy => ⟨y, hy, .refl_s y⟩⟩
  split
  · rename_i h0
    simp only [h0, serve_pure, map_pure]
    exact .ret fun _ => ⟨rfl, by simp [State.blank], rest _ (List.suffix_append _ _)⟩
  have hxm := List.mem_of_getElem? hx
  have hB := hS.2.2.1
  obtain ⟨ch, -, -, h, u, hfirst, -⟩ := hi.tested x hxm b hb V hV
  obtain ⟨obj, hlist, -⟩ := hi.joined x hxm b.1 b.2 hb
  have hview : (proc' ρ x).view = .dealt V.D (fun i => (h i).map (header' ρ b.1 i)) :: V.rest := by
    rw [proc'_view, hV]; exact hf.view_eq _ _ _ _ _ _ (log_sub hu hfirst)
  simp only [serve_map, move, serve_call]
  rw [engine_parts g₀ hook' ω (engine_at hr hx) (M := members ρ b.1) (by simp [hb]) hh hview
    ((congrArg Prod.fst (engine_node hf hr hu hi hB hx hb)).trans hc) ok.1]
  refine .ret fun und => ⟨Prod.ext (List.map_congr_left fun i hi' => ?_) rfl, by simp [State.blank], rest _ (List.suffix_append _ _)⟩
  have hsub : ∀ e ∈ (List.range v.length).reverse.flatMap (itemLog F (table ρ F Γ H E g₀) x.party V.V g) ++ s.log, e ∈ ρ.log :=
    fun e he => und.elim (fun a => a.1.subset he) fun a => a.1.subset he
  unfold itemVal
  cases hg : g i with
  | none => rfl
  | some G' =>
    simp only [proc'_party]
    by_cases hj : x.party ∈ G'
    swap; · exact (if_neg hj).trans (if_neg hj).symm
    refine (if_pos hj).trans (Eq.trans ?_ (if_pos hj).symm)
    refine List.foldl_ext _ _ _ fun acc a ha => ?_
    suffices e : padAt (table ρ F Γ H E g₀) x b.1 (digest F (table ρ F Γ H E g₀) (.group V.V G')) (F.slot v.length #V.D i) a =
      g₀.1 (.inr (((proc' ρ x).task, members ρ b.1), (proc' ρ x).view, G', i, min a x.party, max a x.party)) by rw [e]
    obtain ⟨y, hy, gr⟩ := hu.2 n x hx
    obtain ⟨W, hW, wD, wh, wr, -, wp⟩ := gr.2.2.2.2 V hV
    have len : (node Γ H E ρ y W.D V.rest).1.front.2.1.length = v.length := by
      rw [node_len G hS hi hu hxm (List.mem_of_getElem? hy) gr hb, wD]
      have : (node Γ H E s x V.D V.rest).1 = .sum v k := by simpa [place, hV] using hc
      rw [this]; rfl
    have pd : Pads ρ F Γ H E (if a ∈ p.C then some (x.pads a) else none) b.1 (digest F (table ρ F Γ H E g₀) (.group V.V G'))
        (F.slot v.length #V.D i) (min a x.party) (max a x.party) (sid' ρ b.1, view ρ V.head V.rest, G', i, min a x.party, max a x.party) := by
      refine ⟨x.party, (y, n), hf.member_eq _ _ n y hy gr.1 (by rw [(gr.2.2.2.1 b hb).1]; rfl), W, hW, V.rest, V.V, G', i, a,
        mem_toList.1 ha, hj, rfl, rfl, wr, wh ▸ ch.mono_s fun _ => log_sub hu, hsub _ (List.mem_append_left _ ?_), by rw [wp]; rfl, ?_⟩
      · exact List.mem_flatMap.2 ⟨i, List.mem_reverse.2 hi', by simp [itemLog, hg, hj]⟩
      · dsimp only
        rw [len, wD, wh]
        exact ⟨List.mem_range.1 hi', ok.2, rfl, rfl⟩
    rw [padAt, table, hf.routeP_eq _ _ _ _ _ _ _ pd, sid'_eq hf (log_sub hu hlist), proc'_view, hV]; rfl
end Gyre.Late
