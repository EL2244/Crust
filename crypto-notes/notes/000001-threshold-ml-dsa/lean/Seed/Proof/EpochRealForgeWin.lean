import Seed.Proof.EpochRealForgeLike
/-! # A forged post wins the game of EUF-CMA security for a phase key -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Exec
open scoped ENNReal
variable {w : World}

/-- The adversary's calls, answered through the outer layer. -/
def outer {σ : Type} (h : (x : w.Inner) → σ → x.Reply × σ) (x : w.Call) (u : (Option w.Run × Bool) × σ) :
    x.Reply × (Option w.Run × Bool) × σ := let o := exec h (front x u.1) u.2; (o.1.1, o.1.2, o.2)
abbrev after (h : (x : w.Inner) → w.State → x.Reply × w.State) (xs : List w.Call) :=
  run (outer h) ((none, false), ([], {})) xs
abbrev lax (seeds : Bool) (y : w.Seeds × w.KeysDraws) := host seeds (phaseKeys y.1.1) y.1.1 y.1.2 y.2
section
variable {seeds : Bool} {pk : w.Pr → w.VK} {ψ : w.Pr → w.Ss} {d : w.SeedDraws} {e : w.KeysDraws}
theorem inv_after (hl : w.keys.keys.limit = w.f) (xs : List w.Call) :
    Inv pk d (after (host seeds pk ψ d e) xs).1.1 (after (host seeds pk ψ d e) xs).2 := by
  induction xs with
  | nil => exact ⟨fun _ => ⟨rfl, fun _ _ _ => List.not_mem_nil⟩, nofun⟩
  | cons x xs ih => exact inv_front hl ih x
theorem host_suffix (u : w.Inner) (σ : w.State) : σ.1 <:+ (host seeds pk ψ d e u σ).2.1 := by
  cases u with
  | seed y => exact List.suffix_cons _ _
  | keys y =>
    cases y with
    | act a => simp only [host]; split <;> exact List.suffix_rfl
    | _ => exact List.suffix_rfl
  | _ => exact List.suffix_rfl
theorem after_suffix {xs ys : List w.Call} (h : ys <:+ xs) :
    (after (host seeds pk ψ d e) ys).2.1 <:+ (after (host seeds pk ψ d e) xs).2.1 := by
  induction xs with
  | nil => rw [List.suffix_nil.1 h]
  | cons x xs ih =>
    rcases List.suffix_cons_iff.1 h with rfl | h
    · exact List.suffix_rfl
    · exact exec_inv (I := fun σ : w.State => _ <:+ σ.1) (fun u _ σ i => i.trans (host_suffix u σ))
        (only_all x _) (ih h)
theorem host_log (u : w.Inner) {σ : w.State} (h : σ.2.named ≠ none) : (host seeds pk ψ d e u σ).2.2.named ≠ none ∧
    σ.2.keys.log ⊆ (host seeds pk ψ d e u σ).2.2.keys.log := by
  cases u with
  | begin => simp only [host, KeysOpen.serve, if_neg h]; exact ⟨h, List.Subset.refl _⟩
  | keys y =>
    cases y with
    | act a =>
      simp only [host]
      split
      swap
      · exact ⟨h, List.Subset.refl _⟩
      refine ⟨h, ?_⟩
      cases a with
      | round j x => exact (act_round _ _ j x).2.2.2.2.1
      | corrupt j => simp only [act, Phase.Host.step]; split_ifs <;> exact List.Subset.refl _
      | _ => exact List.Subset.refl _
    | _ => exact ⟨h, List.Subset.refl _⟩
  | _ => exact ⟨h, List.Subset.refl _⟩
end

variable (seeds : Bool) (π : w.Pr) (u : w.Ss × w.Seeds × w.KeysDraws)
/-- The draws with the challenge's seed in π's place. -/
abbrev moved : w.Seeds × w.KeysDraws := ((Function.update u.2.1.1 π u.1, u.2.1.2), u.2.2)
theorem keys_moved : Function.update (phaseKeys u.2.1.1) π (w.key.keygen u.1).1 = phaseKeys (moved π u).1.1 := by
  funext b
  by_cases e : b = π
  · subst e; simp [phaseKeys]
  · simp [phaseKeys, Function.update_of_ne e]
abbrev own := host seeds (phaseKeys (moved π u).1.1) u.2.1.1 u.2.1.2 u.2.2
/-- The reduction's inner answers under the signer, with the signer's log. -/
def signing' (found : Option (w.Signable × w.Sg)) : (v : w.Inner) → (w.State × List w.Signable) × List w.Signable →
    v.Reply × (w.State × List w.Signable) × List w.Signable
  | .sign ρ m c, t => if ρ = π ∧ found = none then (w.key.sign (w.key.keygen u.1).2 m c, (t.1.1, m :: t.1.2), m :: t.2)
      else ((own seeds π u (.sign ρ m c) t.1.1).1, t)
  | v, t => ((own seeds π u v t.1.1).1, ((own seeds π u v t.1.1).2, t.1.2), t.2)
abbrev Hold (w : World) := ((Option w.Run × Bool) × (w.State × List w.Signable) × Option (w.Signable × w.Sg)) ×
  List w.Signable
def noted (x : w.Call) (s : Hold w) : Option (w.Signable × w.Sg) := s.1.2.2 <|> (s.1.1.1.map (offered · π x)).bind
  (·.find? fun o => w.key.verify (w.key.keygen u.1).1 o.1 o.2 ∧ o.1 ∉ s.1.2.1.2)
def forging (x : w.Call) (s : Hold w) : x.Reply × Hold w :=
  let o := exec (signing' seeds π u (noted π u x s)) (front x s.1.1) (s.1.2.1, s.2)
  (o.1.1, (o.1.2, o.2.1, noted π u x s), o.2.2)
abbrev held (xs : List w.Call) := run (forging seeds π u) (((none, false), (([], {}), []), none), []) xs
def Won (xs : List w.Call) : Prop :=
  ∃ y ∈ (held seeds π u xs).1.2.2, w.key.verify (w.key.keygen u.1).1 y.1 y.2 ∧ y.1 ∉ (held seeds π u xs).2
instance : Fintype (w.Ss × w.Seeds × w.KeysDraws) := .ofFinite _
/-- One answer of the reduction, as toEuf writes it. -/
def answerE (key : w.VK) (y : w.Seeds × w.KeysDraws) (x : w.Call)
    (s : (Option w.Run × Bool) × (w.State × List w.Signable) × Option (w.Signable × w.Sg)) :
    Prog (Option (w.Signable × w.Rn)) (Sig.Reply w.VK w.Sg)
      (x.Reply × (Option w.Run × Bool) × (w.State × List w.Signable) × Option (w.Signable × w.Sg)) :=
  let h := host seeds (Function.update (phaseKeys y.1.1) π key) y.1.1 y.1.2 y.2
  let found := s.2.2 <|> (s.1.1.map (offered · π x)).bind (·.find? fun o => w.key.verify key o.1 o.2 ∧ o.1 ∉ s.2.1.2)
  (fun a => (a.1.1, a.1.2, a.2, found)) <$> (front x s.1).serve (fun u (t : w.State × List w.Signable) => match u with
    | .sign ρ m c => if ρ = π ∧ found = none then
        (fun g : w.Sg => (g, t.1, m :: t.2)) <$> call (R := Sig.Reply w.VK w.Sg) (some (m, c))
      else pure ((h (.sign ρ m c) t.1).1, t)
    | u => pure ((h u t.1).1, (h u t.1).2, t.2)) s.2.1
theorem euf_eq (𝒜 : w.Adversary) : w.key.euf (toEuf seeds π 𝒜) =
    (Tree.prob (fun u xs x => (forging seeds π u x (held seeds π u xs)).1) 𝒜
      fun _ u xs => Won seeds π u xs).toReal := by
  unfold Sig.euf
  refine chance_joined _ _ [] (fun s y => answerE seeds π (w.key.keygen s).1 y)
    (fun _ => ((none, false), (([], {}), []), none)) (fun _ r => r.2.2.2) (forging seeds π)
    (fun u x s t => ?_) 𝒜 _ (fun s => ?_) _
  swap
  · unfold toEuf
    rw [lawWith_call_seq, PMF.pure_bind]
    rfl
  unfold answerE
  dsimp only
  rw [lawWith_map, law_serve_exec _ _ (signing' seeds π u (noted π u x (s, t))) (fun v a b => ?_) (only_all x _),
    PMF.pure_map]
  · rfl
  rw [keys_moved]
  cases v with
  | sign ρ m c =>
    simp only [signing']
    change lawWith _ (if ρ = π ∧ noted π u x (s, t) = none then _ else _) _ = _
    split_ifs
    · rw [lawWith_map, lawWith_call, PMF.pure_map]
    · rfl
  | _ => rfl

variable {seeds π u} {xs : List w.Call} {x : w.Call}
theorem held_log : (held seeds π u xs).1.2.1.2 = (held seeds π u xs).2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    refine exec_inv (I := fun t : (w.State × List w.Signable) × List w.Signable => t.1.2 = t.2) (fun v _ t i => ?_)
      (only_all x _) ih
    cases v with
    | sign ρ m c => simp only [signing']; split_ifs; exacts [congrArg _ i, i]
    | _ => exact i
theorem won_of {y} (h1 : noted π u x (held seeds π u xs) = some y) (h2 : w.key.verify (w.key.keygen u.1).1 y.1 y.2)
    (h3 : y.1 ∉ (held seeds π u xs).2) : Won seeds π u (x :: xs) := by
  refine ⟨y, h1, h2, exec_inv (I := fun t : (w.State × List w.Signable) × List w.Signable => y.1 ∉ t.2)
    (fun v _ t i => ?_) (only_all x _) h3⟩
  cases v with
  | sign ρ m c =>
    simp only [signing']
    split_ifs with a
    · exact nomatch h1.symm.trans a.2
    · exact i
  | _ => exact i
theorem won_later {zs} (hz : xs <:+ zs) (h : Won seeds π u xs) : Won seeds π u zs := by
  induction zs with
  | nil => rwa [← List.suffix_nil.1 hz]
  | cons x zs ih =>
    refine (List.suffix_cons_iff.1 hz).elim (fun e => e ▸ h) fun e => ?_
    obtain ⟨y, h1, h2, h3⟩ := ih e
    exact won_of (by rw [noted, Option.mem_def.1 h1]; rfl) h2 h3
/-- The signer's log holds posts that were made. -/
def Posted (t : (w.State × List w.Signable) × List w.Signable) : Prop :=
  (∀ m ∈ t.2, m ∈ t.1.1.2.keys.log) ∧ (t.1.1.2.named = none → t.2 = [])
theorem posted_step {found v} (hv : ∀ ρ m c, v ≠ .sign ρ m c) (t) (h : Posted t) :
    Posted (signing' seeds π u found v t).2 := by
  have e : (signing' seeds π u found v t).2 = (((own seeds π u v t.1.1).2, t.1.2), t.2) := by
    cases v <;> first | rfl | exact absurd rfl (hv _ _ _)
  rw [e]
  by_cases c : t.1.1.2.named = none
  · exact ⟨fun m g => absurd (h.2 c ▸ g) List.not_mem_nil, fun _ => h.2 c⟩
  · exact ⟨fun m g => (host_log v c).2 (h.1 m g), fun g => absurd g (host_log v c).1⟩
theorem posted_front {found} (x : w.Call) (s t) (h : Posted t) :
    Posted (exec (signing' seeds π u found) (front x s) t).2 := by
  by_cases c : ∀ j y sg c, x ≠ .round j y sg c
  · exact exec_inv (fun v => posted_step) (only_front x (fun _ => nofun) (fun _ _ _ => nofun) (fun _ => ⟨nofun, nofun⟩)
      (fun _ _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun) (fun j y sg g a => absurd a (c j y sg g))
      (fun _ _ => nofun) s) h
  obtain ⟨o, n⟩ := s
  cases x with
  | round j y sg g =>
    cases o with
    | none => exact h
    | some r =>
      simp only [front, exec_bind, exec_pure]
      replace h := exec_inv (h := signing' seeds π u found) (fun v => posted_step) (only_listed (fun _ => nofun) r) h
      generalize exec (signing' seeds π u found) (listed r) t = a at h
      have k := posted_step (seeds := seeds) (π := π) (u := u) (found := found)
        (v := .keys (.act (.round j (verified a.1 y sg)))) nofun _ h
      have p : let b := signing' seeds π u found (.keys (.act (.round j (verified a.1 y sg)))) a.2
          ∀ z, b.1 = some (some (some z)) → b.2.1.1.2.named ≠ none ∧ (j, z.1, z.2.1) ∈ b.2.1.1.2.keys.log := by
        simp only [signing', own, host]
        split
        · rename_i m hm
          exact fun z hz => ⟨by simp [hm], ((act_round _ _ j _).2.2.2.2.2 z (Option.some.inj hz)).1⟩
        · nofun
      simp only [ask, exec_call]
      generalize signing' seeds π u found (.keys (.act (.round j (verified a.1 y sg)))) a.2 = b at k p
      rcases b with ⟨_ | _ | _ | z, b⟩
      iterate 3 exact k
      refine (exec_inv (I := fun t => Posted t ∧ t.1.1.2.named ≠ none ∧ (j, z.1, z.2.1) ∈ t.1.1.2.keys.log)
        (P := fun v => (∃ y, v = .seed y) ∨ ∃ ρ, v = .sign ρ (j, z.1, z.2.1) g) (fun v hv t i => ?_)
        (only_signPost r j z g (fun _ _ => .inl ⟨_, rfl⟩) fun _ => .inr ⟨_, rfl⟩) ⟨k, p z rfl⟩).1
      rcases hv with ⟨y, rfl⟩ | ⟨ρ, rfl⟩
      · exact i
      · simp only [signing']
        split_ifs
        · exact ⟨⟨fun m a => (List.mem_cons.1 a).elim (· ▸ i.2.2) (i.1.1 m), fun a => absurd a i.2.1⟩, i.2⟩
        · exact i
  | _ => exact absurd nofun c
theorem same_front (x : w.Call) (s t) (h : π ∉ (bk (phaseKeys (moved π u).1.1) u.2.1.2 t.1.1.1).exposedTail) :
    (exec (signing' seeds π u none) (front x s) t).1 = (exec (lax seeds (moved π u)) (front x s) t.1.1).1 ∧
      (exec (signing' seeds π u none) (front x s) t).2.1.1 = (exec (lax seeds (moved π u)) (front x s) t.1.1).2 := by
  by_cases c : x = .phaseSeed π
  · subst c
    have e : (lax seeds (moved π u) (.seed (onGame (.bared π))) t.1.1).1 = some false :=
      (if_neg id).trans (congrArg some (@decide_eq_false _ (_) h))
    have e' : (signing' seeds π u none (.seed (onGame (.bared π))) t).1 = some false := e
    simp only [front, exec_bind, ask, exec_call, e, e', Option.some.injEq, Bool.false_eq_true, if_false, exec_pure]
    exact ⟨trivial, rfl⟩
  refine exec_rel (Rel := fun (t : (w.State × List w.Signable) × List w.Signable) σ => t.1.1 = σ)
    (P := fun v => v ≠ .secret π) (fun v hv t σ i => ?_)
    (only_front x (fun _ => nofun) (fun _ _ _ => nofun) (fun _ => ⟨nofun, nofun⟩) (fun _ _ _ => nofun)
      (fun _ _ => nofun) (fun _ => nofun) (fun _ _ _ _ _ => ⟨fun _ => nofun, fun _ _ => nofun⟩)
      (fun ρ a b => c (by cases b; exact a)) s) rfl
  subst i
  cases v with
  | sign ρ m g =>
    by_cases a : ρ = π
    · subst a; simp [signing', lax, host]
    · simp [signing', lax, own, host, a]
  | secret ρ => exact ⟨(Function.update_of_ne (fun a : ρ = π => hv (a ▸ rfl)) ..).symm, rfl⟩
  | keys y => cases y <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

variable (seeds π) in
/-- A call of the path hands in a forged post under π's key. -/
def Hit (y : w.Seeds × w.KeysDraws) (zs : List w.Call) : Prop := ∃ x ys, x :: ys <:+ zs ∧
  Forged (phaseKeys y.1.1) y.1.2 π (after (lax seeds y) ys).1.1 (after (lax seeds y) ys).2 x
theorem forged_le (𝒜 : w.Adversary) :
    Tree.val (fun xs x => (outer (lax seeds (moved π u)) x (after (lax seeds (moved π u)) xs)).1)
      (fun _ zs => if Hit seeds π (moved π u) zs then 1 else 0) 𝒜 [] ≤
    Tree.val (fun xs x => (forging seeds π u x (held seeds π u xs)).1)
      (fun _ zs => if Won seeds π u zs then 1 else 0) 𝒜 [] := by
  refine Tree.val_couple _ _ _ _ (fun xs => (held seeds π u xs).1.2.2 = none ∧
    (held seeds π u xs).1.1 = (after (lax seeds (moved π u)) xs).1 ∧
    (held seeds π u xs).1.2.1.1 = (after (lax seeds (moved π u)) xs).2 ∧
    Posted ((held seeds π u xs).1.2.1, (held seeds π u xs).2) ∧
    π ∉ (bk (phaseKeys (moved π u).1.1) u.2.1.2 (after (lax seeds (moved π u)) xs).2.1).exposedTail ∧
    ¬ Hit seeds π (moved π u) xs) (fun xs h e => absurd e h.2.2.2.2.2) (fun xs x ⟨h1, h2, h3, h4, h5, h6⟩ => ?_) 𝒜 []
    ⟨rfl, rfl, rfl, ⟨nofun, fun _ => rfl⟩, notMem_empty _, fun ⟨_, _, h, _⟩ => by simp at h⟩
  rcases hf : noted π u x (held seeds π u xs) with _ | o
  swap
  · refine .inr (.inl fun zs hz => won_later hz ?_)
    have g := hf
    rw [noted, h1] at g
    obtain ⟨l, -, g⟩ := Option.bind_eq_some_iff.1 (show Option.bind _ _ = some o from g)
    have := List.find?_some g
    simp only [decide_eq_true_eq] at this
    exact won_of hf this.1 (held_log ▸ this.2)
  have h7 : ¬ Hit seeds π (moved π u) (x :: xs) := by
    rintro ⟨y, ys, hy, g⟩
    rcases List.suffix_cons_iff.1 hy with c | c
    swap
    · exact h6 ⟨y, ys, c, g⟩
    cases c
    obtain ⟨-, r, hr, o, o1, o2, o3⟩ := g
    rw [noted, h1, h2, Option.mem_def.1 hr] at hf
    refine List.find?_eq_none.1 (show List.find? _ _ = none from hf) o o1 (decide_eq_true ⟨?_, fun a => o3 ?_⟩)
    · simpa [phaseKeys] using o2
    · exact h3 ▸ h4.1 _ (held_log ▸ a)
  by_cases h8 : π ∈ (bk (phaseKeys (moved π u).1.1) u.2.1.2 (after (lax seeds (moved π u)) (x :: xs)).2.1).exposedTail
  · refine .inr (.inr fun zs hz ⟨y, ys, hy, g⟩ => ?_)
    rcases List.suffix_or_suffix_of_suffix hy hz with c | c
    · exact h7 ⟨y, ys, c, g⟩
    · rcases List.suffix_cons_iff.1 c with c | c
      · cases c; exact h7 ⟨_, _, List.suffix_rfl, g⟩
      · exact g.1 ((bk_grows (after_suffix c)).1 h8)
  obtain ⟨a1, a2⟩ := same_front (seeds := seeds) x (held seeds π u xs).1.1
    ((held seeds π u xs).1.2.1, (held seeds π u xs).2) (h3 ▸ h5)
  have e1 : held seeds π u (x :: xs) = (forging seeds π u x (held seeds π u xs)).2 := rfl
  have e2 : after (lax seeds (moved π u)) (x :: xs) =
    (outer (lax seeds (moved π u)) x (after (lax seeds (moved π u)) xs)).2 := rfl
  refine .inl ⟨⟨hf, ?_, ?_, ?_, h8, h7⟩, ?_⟩
  · simp only [e1, e2, forging, outer, hf, ← h2, ← h3, a1]
  · simp only [e1, e2, forging, outer, hf, ← h2, ← h3, a2]
  · exact posted_front x _ _ h4
  · simp only [forging, outer, hf, ← h2, ← h3, a1]
theorem hit_le (seeds : Bool) (𝒜 : w.Adversary) : (Tree.prob (fun y xs x => (outer (lax seeds y) x
    (after (lax seeds y) xs)).1) 𝒜 fun _ y xs => ∃ π, Hit seeds π y xs).toReal ≤ forge seeds 𝒜 := by
  set rep := fun (y : w.Seeds × w.KeysDraws) xs x => (outer (lax seeds y) x (after (lax seeds y) xs)).1
  have one : ∀ π, (Tree.prob rep 𝒜 fun _ y xs => Hit seeds π y xs).toReal ≤ w.key.euf (toEuf seeds π 𝒜) := fun π => by
    let e : w.Ss × w.Seeds × w.KeysDraws ≃ (w.Seeds × w.KeysDraws) × w.Ss :=
      ⟨fun u => (moved π u, u.2.1.1 π), fun v => (v.1.1.1 π, (Function.update v.1.1.1 π v.2, v.1.1.2), v.1.2),
        fun u => by simp, fun v => by simp [moved]⟩
    rw [euf_eq, ← Tree.prob_comp e]
    exact ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_le_of_equiv (Equiv.refl _) _ _ 𝒜 _ _
      fun u => forged_le 𝒜)
  refine le_trans (Tree.toReal_mono' _ _ fun _ y xs ⟨π, h⟩ => ⟨π, mem_univ _, h⟩)
    ((ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => Tree.prob_ne_top _ _ _)
      (Tree.prob_exists_le rep 𝒜 univ fun π _ y xs => Hit seeds π y xs)).trans
    ((ENNReal.toReal_sum fun _ _ => Tree.prob_ne_top _ _ _).trans_le (sum_le_sum fun π _ => one π)))
end Seed.EpochReal.World
