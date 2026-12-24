import EarnedProperties.Keygen.Witness.Claims
import EarnedProperties.Keygen.Proof.Top
/-! # The witnesses hold -/
noncomputable section
namespace EarnedProperties.Seeds.Wit
open Classical Finset Function Common RimeCapped RimeCapped.Keygen RimeEarned RimeCapped.Counts
open Rime.Live (ev_pointOf)

theorem met : Met := fun x hx => by
  obtain ⟨r, hr, n, a, F, E, ⟨D, S, W, N, P, -, q, u, v⟩, y⟩ := Keys.Main.met x hx
  exact ⟨r, hr, n, a, F, E, ⟨D, S, W, N, P, q.ge, u, v⟩, y⟩
theorem metFree : MetFree := fun C => by
  obtain ⟨D, S, W, N, P, -, q, u⟩ := Keys.Main.metFree C
  exact ⟨D, S, W, N, P, q.ge, u⟩

/-! ## A fall inside key generation -/
section
variable {G : Setting} {T : Signer G} {α β ι : Type}
/-- The code does not fail, and its result meets P. -/
def Always (P : α → Prop) (x : Y T α) : Prop := Leaves (fun o => ∃ a, o = some a ∧ P a) x.run
theorem always_H (x : Point G) : Always (T := T) (fun _ => True) (H x) := fun _ => ⟨_, rfl, trivial⟩
theorem always_bind {P : β → Prop} {x : Y T α} {f : α → Y T β} (h : Always (fun _ => True) x) (h' : ∀ a, Always P (f a)) : Always P (x >>= f) := by
  rw [Always, OptionT.run_bind, Option.elimM]
  exact leaves_bind (leaves_mono h fun _ ⟨a, e, _⟩ => e ▸ h' a)
theorem always_mapM {f : ι → Y T α} (h : ∀ a, Always (fun _ => True) (f a)) : ∀ l : List ι, Always (fun _ => True) (l.mapM f)
  | [] => ⟨_, rfl, trivial⟩
  | a :: l => by rw [List.mapM_cons]; exact always_bind (h a) fun _ => always_bind (always_mapM h l) fun _ => ⟨_, rfl, trivial⟩
theorem log_grows (p : X T α) (k : List (Ora T)) : Leaves (fun r => k <:+ r.2) (p.serve (fun c k => (·, c :: k) <$> call c) k) :=
  Counts.leaves_serve (I := (k <:+ ·)) (fun c _ h => leaves_map (leaves_all (fun _ => h.trans (List.suffix_cons c _)) _)) p (List.suffix_refl k)
theorem shows : Shows := fun G T s i hd => by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hd
  have one : Always (T := T) (fun r => ∃ sigma rs e, r = (.one e, .one sigma rs e)) (Keygen.start p (s.seed i) i) :=
    always_bind (always_H _) fun _ => always_bind (fun _ => ⟨_, rfl, trivial⟩) fun _ => always_bind (always_H _) fun _ => always_bind (always_H _) fun _ =>
      always_bind (always_H _) fun _ => always_bind (always_H _) fun _ => always_bind (always_H _) fun _ =>
      always_bind (always_mapM (fun j => always_bind (always_mapM (fun C => always_H (.dealDraw _ (.seed C))) (sent i j)) fun y => always_H (.dealDigest _ i j y)) _) fun _ => ⟨_, rfl, _, _, _, rfl⟩
  have two : Leaves (fun r => ∃ pid x l c, r.2 = l ++ Ora.h (.run (s.seed i) pid x) :: c :: s.calls i) ((Keygen.start (T := T) p (s.seed i) i).run.serve (fun c k => (·, c :: k) <$> call c)
      (s.calls i)) := fun pid x _ => leaves_mono (log_grows _ _) fun _ ⟨l, h⟩ => ⟨pid, x, l, _, h.symm⟩
  simp only [startThenFall, serve_seq, serve_call, serve_pure, answer, hp, act, Option.elim_some, serve_map, Functor.map_map, bind_map_left, pure_bind]
  refine leaves_bind (leaves_mono (leaves_and (leaves_logged _ one _) two) ?_)
  rintro ⟨_, k⟩ ⟨⟨_, rfl, sigma, rs, e, rfl⟩, h⟩
  exact ⟨rfl, ⟨sigma, rs, e, rfl, by simp⟩, by simpa only [update_self] using h, mem_insert_self _ _⟩
end
theorem showsCommit : ShowsCommit := fun ρ pr S W D s i n g a u h => by
  simp only [answer, act, h, Option.elim_some]
  refine leaves_map (leaves_mono (P := fun r => ∃ x l, r.2 = l ++ Ora.s (T := Form pr S W D W) (.token g.gid a.i x) :: s.calls i) ?_ fun r hr => by
    simpa only [update_self] using hr)
  intro x y
  exact leaves_mono (log_grows _ _) fun _ ⟨l, h⟩ => ⟨x, l, h.symm⟩

/-! ## Places with keys of their own -/
section
variable {ρ : Row} (pr : Price) (S : Samplers ρ) (D : RimeCapped.Draws ρ) (C : Finset (Fin ρ.T)) (h : Fin ρ.T) (K : Kem) (F : Prf) (a b : ℕ) (J : Finset (Fin ρ.T))
abbrev loosely : World ρ.T := ⟨C, h, Keygen.Wit.loose, K, F, a, b⟩
def names (vk : Fin ρ.T → Key ⊕ ℕ) : Description (At S (loosely C h K F a b) (loosely C h K F a b)) := ⟨[], fun j => if j ∈ J then .inr j else vk j⟩
def data : RecoveryData (At S (loosely C h K F a b) (loosely C h K F a b)) :=
  ⟨0, ⟨0, 0, fun j => (0, List.replicate (Keygen.above j).length 0, none), 0⟩, fun j => ((List.replicate (secretSize j) 0, 0), ())⟩
def forger : Attacker (Form pr S (loosely C h K F a b) D (loosely C h K F a b)) := fun vk =>
  .ask (.name (names S C h K F a b J vk)) fun _ => .ret ⟨data S C h K F a b, [], [], Rime.Live.forged 0⟩
def table : (z : Ora (Form pr S (loosely C h K F a b) D (loosely C h K F a b))) → z.Ans
  | .f _ => 0
  | z => z.law.support_nonempty.some
theorem table_mem (z) : table pr S D C h K F a b z ∈ (Ora.law z).support := by
  cases z
  case f => exact PMF.mem_support_uniformOfFintype _
  all_goals exact Set.Nonempty.some_mem _
end
theorem won : Won := by
  rintro ρ pr cp S D ⟨C, h, _, K, F, a, b⟩ R₀ J rfl hJ
  refine ⟨forger pr S D C h K F a b J, ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun w e => ⟨fun he => ?_, fun he => ?_⟩⟩
  · rw [chance, game, Hop.chance_on]
    refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
    let g := table pr S D C h K F a b
    refine (?_ : Rime.Live.ev g _ = true) ▸ Keygen.Wit.ev_mem_lazy (table_mem pr S D C h K F a b) _ (fun _ => none) (by simp)
    simp only [Hop.play, Rime.Live.ev_bind, Rime.Live.ev_pure, Keygen.Wit.ev_each]
    generalize Rime.Live.ev g (sample _) = seed
    generalize hv : (fun i => Rime.Live.ev g (keyOf (seed i))) = vk
    have left (j) : ∃ k, vk j = .inl k := ⟨_, (congrFun hv j).symm⟩
    have ad : (fresh (T := Form pr S (loosely C h K F a b) D (loosely C h K F a b)) ∅ seed vk).Admits (names S C h K F a b J vk) := ⟨rfl, fun _ => nofun, fun j l q => by
      obtain ⟨_, ej⟩ := left j; obtain ⟨_, el⟩ := left l
      change (if j ∈ J then Sum.inr j.val else vk j) = if l ∈ J then Sum.inr l.val else vk l at q
      rw [ej, el] at q
      split_ifs at q with c d d
      exacts [Fin.ext (Sum.inr.inj q), card_le_one.1 hJ j (mem_compl.2 c) l (mem_compl.2 d)]⟩
    have ck : ∃ G', Keygen.Wit.val g (check (names S C h K F a b J vk) (data S C h K F a b)) = some G' := by
      rw [check, Keygen.Wit.val_bind, Keygen.Wit.val_test _ _ (by intro j; simp [data, Listed])]
      simp only [Option.bind_some, Keygen.Wit.val_bind, Keygen.Wit.val_H]
      rw [Keygen.Wit.val_all _ _ _ fun j => by simp only [Keygen.Wit.val_bind, Keygen.Wit.val_H, Option.bind_some]; exact Keygen.Wit.val_test _ _ rfl]
      exact ⟨_, rfl⟩
    obtain ⟨G', ck⟩ := ck
    obtain ⟨x, hx⟩ := ev_pointOf g (hash := fun y => call (Ora.f y)) (o := 0) (fun _ => rfl) G'.pk (format [] [])
    simp only [forger, Prog.ask_eq, ← Prog.pure_eq, serve_seq, serve_call, serve_pure, answer, if_pos ad, pure_bind, Rime.Live.ev_pure]
    show Rime.Live.ev g ((check _ _).run >>= _) = true
    rw [Rime.Live.ev_bind, show Rime.Live.ev g (check _ _).run = some G' from ck]
    simp only [Option.elim_some, verdict, Rime.Live.ev_bind, Rime.Live.ev_pure, hx, decide_eq_true_eq]
    refine ⟨by simp, x, rfl, (card_le_card fun j hj => ?_).trans he⟩
    by_contra c
    refine mem_compl.1 hj (mem_clear.2 ⟨fun q => (mem_union.1 q).elim (notMem_empty _) fun q => (mem_filter.1 q).2 (if_neg c), Nat.zero_le _, ⟨Nat.zero_le _, Nat.zero_le _⟩, ?_⟩)
    cases w <;> simp [fresh, RimeEarned.start]
  · rw [chance_eq, worth_dead]; · rfl
    rw [playWith]
    refine leaves_bind (leaves_all (fun seed => leaves_bind (leaves_mono (leaves_each (P := fun _ v => ∃ k, v = Sum.inl k) fun _ =>
      leaves_map (leaves_all (fun _ => ⟨_, rfl⟩) _)) fun vk hv => ?_)) _)
    simp only [forger, Prog.ask_eq, ← Prog.pure_eq, serve_seq, serve_call, serve_pure, answer, pure_bind]
    show Leaves _ ((· = true) <$> ending _ _ _)
    rw [ending]
    split_ifs
    swap; · exact nofun
    simp only [Option.elim_some, _root_.map_bind]
    refine leaves_bind (leaves_all (fun g => ?_) _)
    cases g with
    | none => exact nofun
    | some g =>
      rw [Option.elim_some, verdict_true]
      refine leaves_bind (leaves_all (fun a ⟨_, x, _, c⟩ => he.not_ge ((card_le_card fun j hj => mem_compl.2 fun q => (mem_clear.1 q).1 ?_).trans c)) _)
      obtain ⟨k, z⟩ := hv j
      exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, fun q => nomatch ((if_pos hj).symm.trans q).trans z⟩)

/-! ## A fall uses up e -/
section
variable {ρ : Row} (pr : Price) (S : Samplers ρ) (D : RimeCapped.Draws ρ) (C : Finset (Fin ρ.T)) (h : Fin ρ.T) (K : Kem) (F : Prf) (a b : ℕ) (j : Fin ρ.T)
def faller : Attacker (Form pr S (loosely C h K F a b) D (loosely C h K F a b)) := fun vk =>
  .ask (.name ⟨[], vk⟩) fun _ => .ask (.corrupt j) fun _ => .ret ⟨data S C h K F a b, [], [], Rime.Live.forged 0⟩
def table' : (z : Ora (Form pr S (loosely C h K F a b) D (loosely C h K F a b))) → z.Ans
  | .f _ => 0
  | .h (.identity s) => s
  | z => z.law.support_nonempty.some
theorem table_mem' (z) : table' pr S D C h K F a b z ∈ (Ora.law z).support := by
  cases z
  case f => exact PMF.mem_support_uniformOfFintype _
  case h x => cases x <;> first | exact Set.Nonempty.some_mem _ | exact PMF.mem_support_uniformOfFintype _
  all_goals exact Set.Nonempty.some_mem _
theorem falls_some (seed : Fin ρ.T → Key) (hs : Injective seed) (R₀ cp w e) (he : 1 ≤ e) : 0 < chance R₀ cp w ∅ e (faller pr S D C h K F a b j) := by
  rw [chance, game, Hop.chance_on]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  let g := table' pr S D C h K F a b
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨seed, PMF.mem_support_uniformOfFintype _, ?_⟩
  refine (?_ : Rime.Live.ev g _ = true) ▸ Keygen.Wit.ev_mem_lazy (table_mem' pr S D C h K F a b) _ (fun _ => none) (by simp)
  refine (Rime.Live.ev_bind g _ _).trans ?_
  have hf : Rime.Live.ev g (do
      let vk ← each ρ.T fun l => keyOf (T := Form pr S (loosely C h K F a b) D (loosely C h K F a b)) (seed l)
      pure (vk, (fresh ∅ seed vk : State (Form pr S (loosely C h K F a b) D (loosely C h K F a b))))) = (fun l => Sum.inl (seed l), fresh ∅ seed fun l => Sum.inl (seed l)) := by
    refine (Rime.Live.ev_bind g _ _).trans ?_
    erw [Keygen.Wit.ev_each]; rfl
  erw [hf]
  have ad : (fresh (T := Form pr S (loosely C h K F a b) D (loosely C h K F a b)) ∅ seed fun l => Sum.inl (seed l)).Admits ⟨[], fun l => Sum.inl (seed l)⟩ :=
    ⟨rfl, fun _ => nofun, fun x y q => hs (Sum.inl.inj q)⟩
  have ck : ∃ G', Keygen.Wit.val g (check ⟨[], fun l => Sum.inl (seed l)⟩ (data S C h K F a b)) = some G' := by
    rw [check, Keygen.Wit.val_bind, Keygen.Wit.val_test _ _ (by intro j; simp [data, Listed])]
    simp only [Option.bind_some, Keygen.Wit.val_bind, Keygen.Wit.val_H]
    rw [Keygen.Wit.val_all _ _ _ fun j => by simp only [Keygen.Wit.val_bind, Keygen.Wit.val_H, Option.bind_some]; exact Keygen.Wit.val_test _ _ rfl]
    exact ⟨_, rfl⟩
  obtain ⟨G', ck⟩ := ck
  obtain ⟨x, hx⟩ := ev_pointOf g (hash := fun y => call (Ora.f y)) (o := 0) (fun _ => rfl) G'.pk (format [] [])
  simp only [faller, Prog.ask_eq, ← Prog.pure_eq, serve_seq, serve_call, serve_pure, answer, if_pos ad, pure_bind, Rime.Live.ev_pure]
  show Rime.Live.ev g ((check _ _).run >>= _) = true
  rw [Rime.Live.ev_bind, show Rime.Live.ev g (check _ _).run = some G' from ck]
  simp only [Option.elim_some, verdict, Rime.Live.ev_bind, Rime.Live.ev_pure, hx, decide_eq_true_eq]
  refine ⟨by simp, x, rfl, (card_le_card (t := {j}) fun l hl => ?_).trans (by simpa using he)⟩
  by_contra c
  refine mem_compl.1 hl (mem_clear.2 ⟨fun q => (mem_insert.1 q).elim (fun q => c (mem_singleton.2 q)) fun q => (mem_union.1 q).elim (notMem_empty _) fun q => (mem_filter.1 q).2 rfl,
    Nat.zero_le _, ⟨Nat.zero_le _, Nat.zero_le _⟩, ?_⟩)
  cases w <;> simp [fresh, RimeEarned.start]
theorem forger_some (J : Finset (Fin ρ.T)) (seed : Fin ρ.T → Key) (hs : Injective seed) (R₀ cp w e) (he : #J ≤ e) : 0 < chance R₀ cp w ∅ e (forger pr S D C h K F a b J) := by
  rw [chance, game, Hop.chance_on]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  let g := table' pr S D C h K F a b
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨seed, PMF.mem_support_uniformOfFintype _, ?_⟩
  refine (?_ : Rime.Live.ev g _ = true) ▸ Keygen.Wit.ev_mem_lazy (table_mem' pr S D C h K F a b) _ (fun _ => none) (by simp)
  refine (Rime.Live.ev_bind g _ _).trans ?_
  have hf : Rime.Live.ev g (do
      let vk ← each ρ.T fun l => keyOf (T := Form pr S (loosely C h K F a b) D (loosely C h K F a b)) (seed l)
      pure (vk, (fresh ∅ seed vk : State (Form pr S (loosely C h K F a b) D (loosely C h K F a b))))) = (fun l => Sum.inl (seed l), fresh ∅ seed fun l => Sum.inl (seed l)) := by
    refine (Rime.Live.ev_bind g _ _).trans ?_
    erw [Keygen.Wit.ev_each]; rfl
  erw [hf]
  have ad : (fresh (T := Form pr S (loosely C h K F a b) D (loosely C h K F a b)) ∅ seed fun l => Sum.inl (seed l)).Admits (names S C h K F a b J fun l => Sum.inl (seed l)) :=
    ⟨rfl, fun _ => nofun, fun j l q => by
      change (if j ∈ J then Sum.inr j.val else Sum.inl (seed j) : Key ⊕ ℕ) = if l ∈ J then Sum.inr l.val else Sum.inl (seed l) at q
      split_ifs at q with c d d
      exacts [Fin.ext (Sum.inr.inj q), hs (Sum.inl.inj q)]⟩
  have ck : ∃ G', Keygen.Wit.val g (check (names S C h K F a b J fun l => Sum.inl (seed l)) (data S C h K F a b)) = Option.some G' := by
    rw [check, Keygen.Wit.val_bind, Keygen.Wit.val_test _ _ (by intro j; simp [data, Listed])]
    simp only [Option.bind_some, Keygen.Wit.val_bind, Keygen.Wit.val_H]
    rw [Keygen.Wit.val_all _ _ _ fun j => by simp only [Keygen.Wit.val_bind, Keygen.Wit.val_H, Option.bind_some]; exact Keygen.Wit.val_test _ _ rfl]
    exact ⟨_, rfl⟩
  obtain ⟨G', ck⟩ := ck
  obtain ⟨x, hx⟩ := ev_pointOf g (hash := fun y => call (Ora.f y)) (o := 0) (fun _ => rfl) G'.pk (format [] [])
  simp only [forger, Prog.ask_eq, ← Prog.pure_eq, serve_seq, serve_call, serve_pure, answer, if_pos ad, pure_bind, Rime.Live.ev_pure]
  show Rime.Live.ev g ((check _ _).run >>= _) = true
  rw [Rime.Live.ev_bind, show Rime.Live.ev g (check _ _).run = Option.some G' from ck]
  simp only [Option.elim_some, verdict, Rime.Live.ev_bind, Rime.Live.ev_pure, hx, decide_eq_true_eq]
  refine ⟨by simp, x, rfl, (card_le_card fun j hj => ?_).trans he⟩
  by_contra c
  refine mem_compl.1 hj (mem_clear.2 ⟨fun q => (mem_union.1 q).elim (notMem_empty _) fun q => (mem_filter.1 q).2 (if_neg c), Nat.zero_le _, ⟨Nat.zero_le _, Nat.zero_le _⟩, ?_⟩)
  cases w <;> simp [fresh, RimeEarned.start]
theorem falls_none (R₀ cp w) : chance R₀ cp w ∅ 0 (faller pr S D C h K F a b j) = 0 := by
  rw [chance_eq, worth_dead]; · rfl
  rw [playWith]
  refine leaves_bind (leaves_all (fun seed => leaves_bind (leaves_all (fun vk => ?_) _)) _)
  simp only [faller, Prog.ask_eq, ← Prog.pure_eq, serve_seq, serve_call, serve_pure, answer, pure_bind]
  show Leaves _ ((· = true) <$> ending _ _ _)
  rw [ending]
  split_ifs
  swap; · exact nofun
  simp only [Option.elim_some, _root_.map_bind]
  refine leaves_bind (leaves_all (fun g => ?_) _)
  cases g with
  | none => exact nofun
  | some g =>
    rw [Option.elim_some, verdict_true]
    refine leaves_bind (leaves_all (fun a ⟨_, x, _, c⟩ => ?_) _)
    exact notMem_empty j (card_eq_zero.1 (Nat.le_zero.1 c) ▸ mem_compl.2 fun q => (mem_clear.1 q).1 (mem_insert_self _ _))
end
theorem falls : Falls := by
  rintro ρ pr cp S D ⟨C, h, _, K, F, a, b⟩ R₀ j rfl hT
  obtain ⟨seed⟩ : Nonempty (Fin ρ.T ↪ Key) := Function.Embedding.nonempty_of_card_le (by simpa using hT)
  refine ⟨⟨data S C h K F a b, [], [], Rime.Live.forged 0⟩, fun w => ⟨falls_some pr S D C h K F a b j seed seed.injective R₀ cp w, falls_none .., ?_⟩⟩
  have := forger_some pr S D C h K F a b ∅ seed seed.injective R₀ cp w 0 le_rfl
  have e : forger pr S D C h K F a b ∅ = fun vk => .ask (.name ⟨[], vk⟩) fun _ => .ret ⟨data S C h K F a b, [], [], Rime.Live.forged 0⟩ := by
    funext vk
    have : names S C h K F a b ∅ vk = ⟨[], vk⟩ := congrArg (Description.mk []) (funext fun l => if_neg (notMem_empty l))
    rw [forger, this]
  rwa [e] at this
end EarnedProperties.Seeds.Wit
