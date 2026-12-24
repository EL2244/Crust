import Rime.Proof.OpenSessions.BoxBind
open Common.Hop
noncomputable section
namespace Rime.Sess.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {g : Table ℓ W} {C' : PieceSet (setting ℓ W)} {y : ℕ → Ghost ℓ W} {s : State ℓ W} {L : Links ℓ W}
  {won free : Bool} {b : Tries.State ℓ} {G : Group (setting ℓ W)} {E : PieceSet (setting ℓ W) → Pair} {l : Parties ℓ × ℕ × ℕ}
  {off : Option (Off ℓ)} {o o' : Other ℓ W} {K K' : Kept ℓ W} {α : Type}
theorem each_support {n : ℕ} {f : Fin n → M ℓ W (Low ℓ W) α} (I : Kept ℓ W → Prop) (P : Fin n → α → Kept ℓ W → Prop)
    (mono : ∀ i a K K', P i a K → Ext C' K K' → P i a K')
    (one : ∀ i K, I K → ∀ r ∈ (fixed g (f i K)).support, I r.2 ∧ Ext C' K r.2 ∧ P i r.1 r.2) :
    ∀ K, I K → ∀ r ∈ (fixed g (each (M := M ℓ W (Low ℓ W)) n f K)).support, I r.2 ∧ Ext C' K r.2 ∧ ∀ i, P i (r.1 i) r.2 := by
  induction n with
  | zero => intro K h r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, Ext.refl _, nofun⟩
  | succ n ih =>
    intro K h r hr
    rw [each_succ, run_bind, fixed_bind] at hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rw [run_bind, fixed_bind] at hr
    obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    obtain ⟨a1, a2, a3⟩ := one 0 K h a ha
    obtain ⟨v1, v2, v3⟩ := ih (fun i => P i.succ) (fun i => mono i.succ) (fun i => one i.succ) a.2 a1 v hv
    exact ⟨v1, a2.trans v2, fun i => Fin.cases (mono _ _ _ _ a3 v2) v3 i⟩
def cellAt (g : Table ℓ W) (T : Cells ℓ W) (gid : Dig) (j : Parties ℓ) (S : Set ℓ W) (sd : Seed) : Dig × Wraps ℓ :=
  (T (.cm gid j S, sd)).getD ((g (.inr (.h (.cm gid j S sd)))).1, g (.inr (.pad gid j S (g (.inr (.h (.cm gid j S sd)))).1)))
theorem look_cm (gid j S sd) : fixed g (look (left ℓ W) (.cm gid j S sd) K) =
    .pure (cellAt g K.cells gid j S sd, K.note (.inl (.cm gid j S sd)) (cellAt g K.cells gid j S sd).1) := by
  have : fixed g ((left ℓ W).h (.cm gid j S sd) K) = .pure (cellAt g K.cells gid j S sd) := by
    show fixed g ((K.cells (.cm gid j S, sd)).elim _ _) = _
    unfold cellAt; cases K.cells (.cm gid j S, sd) <;> rfl
  rw [run_look, fixed_map, this, PMF.pure_map]; rfl
theorem looks_pad {i : Parties ℓ} {k : Tok ℓ W} {c n B} (w : Waits g C' G E K B y i k c n) (good : Good C' K) (sd : Parties ℓ → Seed) {r}
    (hr : r ∈ (fixed g (each (M := M ℓ W (Low ℓ W)) ℓ.n (fun j =>
      if j ∈ k.S.1 then look (left ℓ W) (.cm G.gid j k.S (sd j)) else pure (c.cms j, 0)) K)).support)
    (pass : ∀ j, (r.1 j).1 = c.cms j) (ap : r.2.Apart) : ∑ j, (r.1 j).2 = ∑ j, pads g G i k.S c j + Tok.pad k := by
  obtain ⟨-, a, P⟩ := each_support (C' := C') (·.cells = K.cells) (fun j (v : Dig × Wraps ℓ) K' => if j ∈ k.S.1 then
      v = cellAt g K.cells G.gid j k.S (sd j) ∧ (.inl (.cm G.gid j k.S (sd j)), v.1) ∈ K'.log else v.2 = 0)
    (fun j v K₁ K₂ h e => by
      split at h <;> rename_i m
      · rw [if_pos m]; exact ⟨h.1, e.log h.2⟩
      · rwa [if_neg m])
    (fun j K₁ e r hr => by
      by_cases m : j ∈ k.S.1
      · rw [if_pos m, look_cm, e] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨e, ext_note .., by rw [if_pos m]; exact ⟨rfl, List.mem_cons_self⟩⟩
      · rw [if_neg m] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨e, Ext.refl _, by rw [if_neg m]⟩) K rfl r hr
  have one (j) : (r.1 j).2 = pads g G i k.S c j + if j = i then Tok.pad k else 0 := by
    have p := P j; have t := pass j; unfold pads
    by_cases e : j = i
    · subst e
      rw [if_pos w.hidden.mem.1] at p
      have z := ap.1 _ p.2 _ (a.log (good.1 _ _ w.cell).1) (t.trans w.cm)
      simp only [Stem.pt, Sum.inl.injEq, Point.cm.injEq, true_and] at z
      rw [if_neg (notMem_erase _ _), if_pos rfl, zero_add, p.1, cellAt, z, w.cell]; rfl
    · rw [if_neg e, add_zero]
      by_cases m : j ∈ k.S.1
      · rw [if_pos m] at p
        have z : K.cells (.cm G.gid j k.S, sd j) = none := by_contra fun z => e ((good.2 _ _ _ _ z).eq w.hidden)
        rw [if_pos (mem_erase.2 ⟨e, m⟩), ← t, p.1, cellAt, z]; rfl
      · rw [if_neg m] at p; rw [if_neg fun z => m (mem_of_mem_erase z), p]
  simp only [one, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
def given (e : Tries.Bound ℓ) (dv : Pair) (u : Fin ℓ.K → B 8 × B 8) : Results ℓ := fun m =>
  (e.picks m).map fun p => (p, Tries.result e.P p.c e.N (e.x m) (dither dv (live ℓ.K e.pick m)) (u m).1 (u m).2)
theorem noDraw_picks (G : Group (setting ℓ W)) (c pad) : NoDraw (picks G call c pad : P _) := noDraw_each fun _ => noDraw_steer _ _ _ _ _
theorem results_left (i ks k c U) {β : Type} (f : Results ℓ → M ℓ W (Low ℓ W) β) :
    fixed g ((up ((left ℓ W).results G ⟨i, ks, E⟩ k c (∑ j, pads g G i k.S c j + Tok.pad k) U) >>= f) K) =
    (sampLaw (2 ^ 32 - 16, 1) (2 ^ 28, 1)).bind fun dv => (unif _).bind fun u => fixed g (f (given (entry g G E i k c) dv u) K) := by
  show PMF.bind _ _ = _
  congr 1; funext dv
  show PMF.bind _ _ = _
  congr 1; funext u
  show fixed g ((_ <$> (_ <$> picks G fips _ _)) >>= _) = _
  rw [fixed_bind, fixed_map, fixed_map, picks_via, fixed_via (t := hash g) fun _ => rfl, fixed_eval _ (noDraw_picks _ _ _), PMF.pure_map,
    PMF.pure_map, PMF.pure_bind]
  rfl
theorem results_right {n e} (h : b.bound[n]? = some e) (un : e.signed = false) (a k x c pad U) {β : Type}
    (f : Results ℓ → M ℓ W (Up ℓ W) β) : lawWith (host g) ((up (caller.results G a (Tok.with k x n) c pad U) >>= f) K) (b, won) =
    (sampLaw (2 ^ 32 - 16, 1) (2 ^ 28, 1)).bind fun dv => (unif _).bind fun u => lawWith (host g) (f (given e dv u) K)
      ({ b with bound := b.bound.set n { e with signed := true } }, won) := by
  show lawWith _ ((_ <$> (_ <$> above (Tries.Call.sign n))) >>= _) _ = _
  rw [with_bind, with_map, with_map, with_above]
  show PMF.bind (PMF.map _ (PMF.map _ (fixed _ (_ <$> Prog.via call (Tries.answer W (.sign n) b))))) _ = _
  rw [via_self]; unfold Tries.answer
  simp only [h, un, Bool.false_eq_true, if_false, fixed_bind, fixed_map, fixed_draw, fixed_ret, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp]
  rfl
theorem twin_pass (p) : Twin g (host g) (modify fun K => { K with passed := p :: K.passed } : M ℓ W (Low ℓ W) Unit)
    (modify fun K => { K with passed := p :: K.passed }) := fun K n t =>
  (PMF.pure_map (fun r : Unit × Kept ℓ W => ((r.1, r.2.at n), t)) ((), { K with passed := p :: K.passed })).symm
theorem Asked.signed {k c x n lost sig} (h : Asked g C' y s L b G E l off (some (k, some c)) (some (k.with x n, some c)))
    (w : Waits g C' G E s.kept b.bound y l.1 k c n) (a : Ext C' s.kept K) (nd : K.shown.Nodup) (pass : (k.S, c.ct, sig) ∈ K.passed)
    (dv u) : Core g C' y (after s l ⟨off, none⟩ [.answer c.ct (points c.pick fun j => (given (entry g G E l.1 k c) dv u j).map (·.1))] lost K)
      (update L l ⟨off, none⟩) { b with bound := b.bound.set n { entry g G E l.1 k c with signed := true } } := by
  have lt := (List.getElem?_eq_some_iff.1 w.entry).1
  refine h.core.next h.group a nd (by simp) (by rw [contents_quiet (by simp)]; exact h.body.few) (fun m e z => ?_)
    (by simpa using h.body.inj) (fun l' ne m sl => ⟨List.getElem?_set_ne fun e => ne ?_, rfl, nofun⟩) rfl (.inl ⟨rfl, plain_none _⟩)
  · by_cases c' : n = m
    · subst c'
      rw [List.getElem?_set_self lt] at z; cases z
      have z := (h.body.entries n _ w.entry).mono a (List.subset_append_right [(l.1, Note.answer c.ct (points c.pick fun j =>
        (given (entry g G E l.1 k c) dv u j).map (·.1)))] _)
      refine ⟨z.hidden, z.mu, z.bind, z.logged, z.cm, z.shown, z.head, fun _ => ⟨⟨sig, by rwa [w.set, w.cont]⟩, ?_⟩⟩
      rw [w.seat, w.cont]
      refine List.mem_cons.2 (.inl ?_)
      simp only [given, Option.map_map]; congr 3; funext j; exact Option.map_id'.symm
    · rw [List.getElem?_set_ne c'] at z; exact (h.body.entries m e z).mono a (List.subset_append_right _ _)
  · exact h.body.slots _ _ m sl ⟨k.with x n, c, by rw [h.link'], w.hidden, e⟩
theorem steps_sign (h : Asked g C' y s L b G E l off o o') (u sd sig) : Steps g C' s L b won G E l off o o' free (.sign u sd sig) := by
  have pre {k : Tok ℓ W} {c : Cont ℓ} := Twin.each (g := g) (h := host g) fun j : Parties ℓ =>
    Twin.ite (c := j ∈ k.S.1) (twin_look g (.cm G.gid j k.S (sd j))) (Twin.pure (c.cms j, 0))
  have fl {c : Cont ℓ} := Twin.each (g := g) (h := host g) fun j => twin_ask g (.floor c.ct l.1 (live ℓ.K c.pick j))
  have fl' {c : Cont ℓ} : Grows C' (each (M := M ℓ W (Low ℓ W)) ℓ.K fun j => ask (left ℓ W) (.floor c.ct l.1 (live ℓ.K c.pick j))) :=
    fun _ => Post.each fun _ => Post.ask _ _
  rcases h.pairs with ⟨rfl, pl⟩ | ⟨k, c, x, n, rfl, rfl, w⟩
  · rcases o' with _ | ⟨k, _ | c⟩
    · exact h.stay
    · exact h.stay
    have hid := pl k c rfl
    refine runs_ite (fun _ => pre.then ?_) fun _ => h.stay
    rintro ⟨v, K₁⟩ h₁; have a₁ := grown (grows_looks G k c sd) (Ext.refl (C' := C') _) h₁
    refine runs_ite (fun _ => (twin_pass _).then ?_) fun _ => h.gone a₁
    rintro ⟨_, K₂⟩ h₂; obtain ⟨⟩ := (PMF.mem_support_pure_iff _ _).1 h₂
    refine fl.then ?_
    rintro ⟨f, K₃⟩ h₃; have a₃ := grown fl' (a₁.trans (ext_pass _ _)) h₃
    dsimp only; rw [if_neg hid, if_neg hid]
    refine (Twin.up (same_eager g G _ _ _ _ k c _ _ (share_plain (blind_ne _ E) hid))).then ?_
    rintro ⟨r, K₄⟩ h₄; have a₄ := grown (fun _ => Post.up _) a₃ h₄
    refine runs_ite (fun _ => (twin_outcomes g G _ _ _ _ k k.x k.slot c f r).then fun z hz => Le.pure ?_) fun _ => Le.pure ?_
    · exact h.quiet (grown (grows_outcomes G _ _ _ _ _) a₄ hz) (by simp) (.inr ⟨rfl, plain_none _⟩)
    · exact h.quiet a₄ (by simp) (.inr ⟨rfl, plain_none _⟩)
  · refine runs_ite (fun _ => pre.then ?_) fun _ => h.stay
    rintro ⟨v, K₁⟩ h₁; have a₁ := grown (grows_looks G k c sd) (Ext.refl (C' := C') _) h₁
    refine runs_ite (fun ok => (twin_pass _).then ?_) fun _ => h.gone a₁
    rintro ⟨_, K₂⟩ h₂; obtain ⟨⟩ := (PMF.mem_support_pure_iff _ _).1 h₂
    refine fl.then ?_
    rintro ⟨f, K₃⟩ h₃; have a₃ := grown fl' (Ext.refl (C' := C') _) h₃
    have a₂ := (ext_pass (C' := C') K₁ (k.S, c.ct, sig)).trans a₃
    dsimp only; rw [if_pos w.hidden, if_pos (show Hidden C' l.1 (k.with x n).S from w.hidden)]
    by_cases ap : K₁.Apart
    · rw [looks_pad w h.core.good sd h₁ ok.1 ap, results_left, results_right w.entry rfl]
      refine Le.bind fun dv _ => Le.bind fun z _ => runs_ite (fun _ => (twin_outcomes g G _ _ _ _ k x n c f _).then fun z hz => Le.pure ?_)
        fun _ => Le.pure ?_
      · have a₄ := grown (grows_outcomes G _ _ _ _ _) (Ext.refl (C' := C') _) hz
        exact (Classical.em _).symm.imp id fun ap => ⟨rfl, rfl, by simp, y,
          h.signed w ((a₁.trans a₂).trans a₄) ap.2 (a₄.passed (a₃.passed List.mem_cons_self)) _ _⟩
      · exact (Classical.em _).symm.imp id fun ap => ⟨rfl, rfl, by simp, y,
          h.signed w (a₁.trans a₂) ap.2 (a₃.passed List.mem_cons_self) _ _⟩
    · refine Le.dead _ fun z hz e => ap ((grown (C' := C') (fun K => (Post.up _).bind fun _ => ?_) a₂ hz).apart e)
      exact Post.ite (fun _ => (grows_outcomes G _ _ _ _ _ K).bind fun _ => grows_pure _ K) fun _ => grows_pure _ K
end Rime.Sess.Box
