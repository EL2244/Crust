import MoulinMajority.Sealed.Adaptive.Keys.Proof.SealsChest
/-! # Calls that touch no seal, what closes keep true, and closes under names in use -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Adaptive.Sealed.Seal
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β A : Type} {W : Gear G}

/-- The parties that have fallen so far. -/
abbrev now (s : Mid G) : Bad := Bad.of s.vault.fallen.toFinset
abbrev gone (s : Mid G) : Finset (Party G) := @Setup.corrupt (now s) G
abbrev Whole (s : Mid G) := @Mid.Out G s (now s)
theorem mem_gone {s : Mid G} {j : Party G} : j ∈ gone s ↔ j ∈ s.vault.fallen := by
  simp only [Setup.corrupt, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk, e⟩ => Fin.ext e ▸ List.mem_toFinset.1 hk, fun h => ⟨j, List.mem_toFinset.2 h, rfl⟩⟩
/-- The calls that touch no seal and no tag under one. -/
def flat : Svc G → Bool
  | .ask _ | .wish _ (.old _ (.pub _)) | .wish _ (.old _ (.close ..)) | .wish _ (.old _ (.due ..)) | .wish _ (.old _ (.expects ..)) => false
  | _ => true
theorem not_flat {x : Svc G} (h : ¬ flat x) : (∃ y, x = .ask y) ∨ ∃ i κ, (∃ y, x = .wish i (.old κ (.pub y))) ∨
    (∃ l v S last m, x = .wish i (.old κ (.close l v S last m))) ∨ (∃ v S y, x = .wish i (.old κ (.due v S y))) ∨
    ∃ v j y, x = .wish i (.old κ (.expects v j y)) := by
  rcases x with z | x | x | z | j | j | ⟨i, x⟩
  any_goals exact (h rfl).elim
  · exact .inl ⟨_, rfl⟩
  cases x with
  | old κ x => cases x with
    | pub x => exact .inr ⟨i, κ, .inl ⟨_, rfl⟩⟩
    | close => exact .inr ⟨i, κ, .inr (.inl ⟨_, _, _, _, _, rfl⟩)⟩
    | due => exact .inr ⟨i, κ, .inr (.inr (.inl ⟨_, _, _, rfl⟩))⟩
    | expects => exact .inr ⟨i, κ, .inr (.inr (.inr ⟨_, _, _, rfl⟩))⟩
    | _ => exact (h rfl).elim
  | _ => exact (h rfl).elim
/-- The state t follows s, with the same seals. -/
structure After (s t : Mid G) : Prop where
  grows : Grows s.toChest t.toChest
  tidy : Tidy t.toChest
  formed : t.formed = s.formed
  fresh : t.fresh = s.fresh
  held : t.held = s.held
/-- After a call for streams, the name is in use. -/
def Enters (c : Chest G) : Svc G → Prop | .wish i (.flow j h ..) => i ∈ c.vault.fallen ∨ Entered c i j h | _ => True
variable {s t : Mid G} {l l' : Label} {v v' : Dig} {S : Finset (Party G)} {i i' j : Party G} {κ : Ring G} {o : Option (Handle G)}
theorem After.gone (a : After s t) (h : j ∈ gone s) : j ∈ gone t := mem_gone.2 (a.grows.fallen (mem_gone.1 h))
theorem After.gave (a : After s t) : t.Gave l v i ↔ s.Gave l v i := by unfold Mid.Gave; rw [a.formed]
theorem After.met (a : After s t) : t.Met l v i j o ↔ s.Met l v i j o := by unfold Mid.Met; rw [a.formed]
theorem under_plain (c : Chest G) (i j o) {u : Keyed G} (h : ∀ l a b v, u ≠ .mark l a b v) : Only Plain (c.under W look peek true (seen c) i j o u) :=
  only_mono (under_only ..).1 fun _ w => w.resolve_right fun ⟨_, _, _, _, _, e, _⟩ => h _ _ _ _ e
theorem plain_streams [Bad] (b : Bool) (s : Mid G) (y a c) : Only Plain (s.answer W true b (.streams y a c)) := by
  show Only Plain ((s.flows.lookup (y, a, c)).elim (look (.base (.streams y a c))) pure)
  cases s.flows.lookup (y, a, c)
  exacts [⟨trivial, fun _ => trivial⟩, trivial]
theorem obeys_weak {Z : Type} {V : Z → Type} {P P' : Z → Prop} {L L' : α → Prop} {p : Prog Z V α} (h : Obeys P L p) (u : ∀ z, P z → P' z) (w : ∀ a, L a → L' a) :
    Obeys P' L' p := by
  induction p with
  | ret a => exact w a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨u z h.1, fun y => ih y (h.2 y)⟩
theorem flat_obeys' {x : Svc G} (h : flat x) (b : Bool) (s : Mid G) :
    Obeys Plain (fun r => Tidy s.toChest → After s r.2 ∧ Enters r.2.toChest x) (mid W true true b x s) := by
  have same {t : Mid G} (k : Tidy s.toChest) (a : t.vault.keys = s.vault.keys := by rfl) (b : t.vault.fallen = s.vault.fallen := by rfl) (c : t.named = s.named := by rfl)
      (d : t.opened = s.opened := by rfl) (e : t.formed = s.formed := by rfl) (f : t.fresh = s.fresh := by rfl) (g : t.held = s.held := by rfl) : After s t :=
    ⟨.same a b c d, k.same b c d, e, f, g⟩
  rcases x with z | x | x | z | j | j | ⟨i, x⟩
  · exact ⟨trivial, fun _ => fun k => ⟨same k, trivial⟩⟩
  · cases h
  · exact .map (.any (one_more _ x).only.1 fun _ => fun k => ⟨same k, trivial⟩)
  · exact ⟨trivial, fun _ => fun k => ⟨same k, trivial⟩⟩
  · exact fun k => ⟨same k, trivial⟩
  · simp only [mid]; split_ifs
    · exact fun k => ⟨same k, trivial⟩
    refine Obeys.bind (L := fun _ => True) ?_ fun _ _ => .map ?_
    · exact .any (only_mapM fun _ _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial
    have := fell_obeys s.toChest j (ref := fun rid a => do pure (← peek (.flow rid j a), ← peek (.flow rid a j))) (wide := fun u th => peek (.wide j u th))
      (fun _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩) fun _ _ => ⟨trivial, fun _ => trivial⟩
    rw [← bind_pure (Chest.fell ..)]
    exact this.bind fun c u k => ⟨⟨(u k).1, (u k).2, rfl, rfl, rfl⟩, trivial⟩
  simp only [mid]; split_ifs with r
  · refine fun k => ⟨same k, ?_⟩
    cases x with
    | flow => exact .inl (r.resolve_right id)
    | _ => trivial
  cases x with
  | cts => exact ⟨trivial, fun _ => fun k => ⟨same k, trivial⟩⟩
  | send u t j =>
    refine .map ?_
    unfold Chest.send
    cases s.sends.lookup (i, u, t, j)
    · exact ⟨trivial, fun _ k => ⟨by dsimp only; split_ifs <;> exact same k, trivial⟩⟩
    · exact fun k => ⟨same k, trivial⟩
  | wide => simp only [Mid.wish]; split_ifs; exacts [fun k => ⟨same k, trivial⟩, ⟨trivial, fun _ => fun k => ⟨same k, trivial⟩⟩]
  | flow j o rid out =>
    have en (k : Tidy s.toChest) := k.enter (W := W) i j o
    have e := (enter_spec (W := W) s.toChest i j o).1
    have jd (c : Chest G) : (c.judge i j o rid).2.vault = c.vault ∧ (c.judge i j o rid).2.named = c.named ∧ (c.judge i j o rid).2.opened = c.opened := by
      unfold Chest.judge; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    obtain ⟨j₁, j₂, j₃⟩ := jd (s.toChest.enter W i j o)
    have fin (k : Tidy s.toChest) : After s { s.note rid true with toChest := ((s.toChest.enter W i j o).judge i j o rid).2 } ∧
        (i ∈ ((s.toChest.enter W i j o).judge i j o rid).2.vault.fallen ∨ Entered ((s.toChest.enter W i j o).judge i j o rid).2 i j o) :=
      let ⟨g, k'⟩ := en k; ⟨⟨⟨by rw [← g.keys, ← j₁], by rw [j₁]; exact g.fallen, by rw [j₂]; exact g.named, by rw [j₃]; exact g.opened⟩, k'.same (by rw [j₁]) j₂ j₃, rfl, rfl, rfl⟩,
        .inr fun h m => j₂ ▸ e h m⟩
    simp only [Mid.wish]
    split_ifs
    any_goals first | exact fun k => ⟨⟨(en k).1, (en k).2, rfl, rfl, rfl⟩, .inr e⟩ | exact ⟨trivial, fun _ => fin⟩ | exact ⟨trivial, fun _ => ⟨trivial, fun _ => fin⟩⟩ | skip
    all_goals exact (Obeys.any (L := fun _ => True) (under_plain _ i j o (u := .run rid (pairOf i j)) nofun) fun _ => trivial).bind fun _ _ =>
      (Obeys.any (L := fun _ => True) (@plain_streams G W (now s) ..) fun _ => trivial).bind fun _ _ => fun k => ⟨⟨(en k).1, (en k).2, rfl, rfl, rfl⟩, .inr e⟩
  | old κ x => cases x with
    | pub | close | due | expects => cases h
    | seeds => simp only [Mid.wish, Mid.want]; split_ifs; exacts [fun k => ⟨same k, trivial⟩, ⟨trivial, fun _ => fun k => ⟨same k, trivial⟩⟩]
    | runKey =>
      simp only [Mid.wish, Mid.want]; split_ifs
      exacts [fun k => ⟨same k, trivial⟩, .map (.any (under_plain _ _ _ _ nofun) fun _ => fun k => ⟨same k, trivial⟩), .map (.any (under_plain _ _ _ _ nofun) fun _ => fun k => ⟨same k, trivial⟩)]
    | tag => exact .map (.any (under_plain _ _ _ _ nofun) fun _ => fun k => ⟨same k, trivial⟩)
    | check => simp only [Mid.wish, Mid.want]; split_ifs; exacts [.map (.any (under_plain _ _ _ _ nofun) fun _ => fun k => ⟨same k, trivial⟩), fun k => ⟨same k, trivial⟩]
    | _ => exact ⟨trivial, fun _ => fun k => ⟨same k, trivial⟩⟩
theorem flat_obeys {x : Svc G} (h : flat x) (b : Bool) (k : Tidy s.toChest) :
    Obeys Plain (fun r => After s r.2 ∧ Enters r.2.toChest x) (mid W true true b x s) := obeys_weak (flat_obeys' h b s) (fun _ => id) fun _ u => u k
abbrev Pads (G : Setup) := List ((Label × Dig × Party G) × Mark × Stream)
/-- They neither read nor change the streams of seals. -/
theorem flat_held {x : Svc G} (h : flat x) (b b' : Bool) (s : Mid G) (u : Pads G) : mid W true true b x { s with held := u } =
    (fun y => (y.1, { y.2 with held := u })) <$> mid W true true b' x s := by
  rcases x with z | x | x | z | j | j | ⟨i, x⟩
  · rfl
  · cases h
  · simp only [mid, Functor.map_map]
  · rfl
  · rfl
  · simp only [mid]; split_ifs
    · rfl
    · simp only [_root_.map_bind, Functor.map_map]
  simp only [mid]; split_ifs
  · rfl
  cases x with
  | cts => rfl
  | send => simp only [Mid.wish, Functor.map_map]
  | wide => simp only [Mid.wish, Mid.Crossed]; split_ifs <;> rfl
  | flow =>
    simp only [Mid.wish, apply_ite (Functor.map _)]
    refine if_congr Iff.rfl rfl (if_congr Iff.rfl (if_congr Iff.rfl rfl rfl) ?_)
    simp only [_root_.map_bind]; rfl
  | old κ x => cases x with
    | pub | close | due | expects => cases h
    | seeds => simp only [Mid.wish, Mid.want, Mid.Crossed]; split_ifs <;> rfl
    | runKey => simp only [Mid.wish, Mid.want, Mid.Crossed]; split_ifs <;> first | rfl | (rw [Functor.map_map]; rfl)
    | tag => simp only [Mid.wish, Mid.want, Functor.map_map]; rfl
    | check => simp only [Mid.wish, Mid.want]; split_ifs <;> first | rfl | (rw [Functor.map_map]; rfl)
    | _ => rfl
/-- Such a call of a standing party is not refused. -/
theorem mid_want (b : Bool) (s : Mid G) (i : Party G) (κ : Ring G) {x : Want G} (h : flat (.wish i (.old κ x)) = false) :
    mid W true true b (.wish i (.old κ x)) s = if i ∈ gone s then pure ((Wish.old κ x).junk, s) else @Mid.want G W s (now s) true true b i κ x :=
  if_congr ⟨fun u => u.elim mem_gone.2 fun w => (by cases x <;> first | cases w | cases h), fun u => .inl (mem_gone.1 u)⟩ rfl rfl
theorem answer_plain [Bad] (b : Bool) (s : Mid G) {x : Point G} (h : sealed x = false) : s.answer W true b x = seen s.toChest x :=
  ask_congr _ (by cases x <;> first | rfl | cases h)
theorem answer_real [Bad] (s : Mid G) (x : Point G) : s.answer W true false x = seen s.toChest x := by
  refine ask_congr _ ?_
  cases x with
  | cover | markHash => simp only [Bool.false_eq_true, false_and, if_false]; split <;> rfl
  | _ => rfl

/-! ## Closes -/
/-- The standing parties among S whose tags for i on v, under the names κ, have not left. -/
def news (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : List (Party G) :=
  (others S i).filter fun j => j ∉ gone s ∧ ¬ s.Met l v j i (κ j)
/-- The state after the first close of party i. -/
def formedBy (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) (held : Pads G) : Mid G :=
  { s with formed := ((l, v, i), S, κ) :: s.formed, fresh := (news s l v S i κ).map (v, ·, i) ++ s.fresh, held := held ++ s.held }
/-- The close agrees with those before it, and its names are in use. -/
def Fine (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : Prop :=
  s.Agrees l v S i κ ∧ ∀ j ∈ others S i, Entered s.toChest i j (κ j)
theorem close_eq (b : Bool) (t : Mid G) (last m) : @Mid.close G W t (now t) b i κ l v S last m =
    ((others S i).mapM fun j => tagOf W t.toChest i κ l j true v) >>= fun give => ((others S i).mapM fun j => tagOf W t.toChest i κ l j false v) >>= fun due =>
    (if t.Gave l v i then pure t else formedBy t l v S i κ <$> (if b ∧ news t l v S i κ ≠ [] then
      (fun c => [((l, v, i), total due, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) >>= fun s =>
    (if last then ((others S i).zip due).mapM fun y => if b ∧ (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else
      look (.base (.markHash v y.1 i y.2)) else pure []) >>= fun hashes =>
    (s.held.lookup (l, v, i)).elim (look (.base (.cover l (total due) v i))) (pure ·.2) >>= fun pad =>
    pure ((give, hashes, under pad (List.replicate 48 0 ++ m)), s) := by
  unfold Mid.close
  refine congrArg _ (funext fun give => congrArg _ (funext fun due => ?_))
  simp only [ne_eq, List.map_eq_nil_iff]
  by_cases a : t.Gave l v i <;> by_cases c : b ∧ ¬ news t l v S i κ = [] <;> cases last <;> simp only [a, news] at c ⊢ <;>
    simp only [c, if_true, if_false, not_false_eq_true, Bool.false_eq_true, bind_map_left, map_pure, pure_bind, formedBy, news, and_self] <;> rfl
/-- What closes and other calls keep true. -/
structure Kept (s : Mid G) : Prop where
  tidy : Tidy s.toChest
  fine : ∀ y ∈ s.formed, Fine s y.1.1 y.1.2.1 y.2.1 y.1.2.2 y.2.2
  fresh : ∀ v j i, (v, j, i) ∈ s.fresh → ∃ l S, s.formed.lookup (l, v, i) = some S ∧ j ∈ others S.1 i ∧ (s.held.lookup (l, v, i)).isSome
  old : ∀ l v i S, s.formed.lookup (l, v, i) = some S → ∀ j ∈ others S.1 i, j ∉ gone s → s.Met l v j i (S.2 j) ∨ (v, j, i) ∈ s.fresh
  held : ∀ l v i, (s.held.lookup (l, v, i)).isSome → s.Gave l v i
/-- The state at the start. -/
abbrev start (K : Keys G) (x : Party G → Dig) : Mid G := { vault := { keys := K }, ring := { seeds := x } }
theorem kept_start (K : Keys G) (x) : Kept (start K x) := ⟨⟨nofun, nofun⟩, nofun, nofun, nofun, nofun⟩
theorem Kept.after (k : Kept s) (a : After s t) : Kept t := by
  refine ⟨a.tidy, fun y m => ?_, fun v j i m => ?_, fun l v i S e j m u => ?_, fun l v i h => a.gave.2 (k.held _ _ _ (a.held ▸ h))⟩
  · rw [a.formed] at m
    exact ⟨by unfold Mid.Agrees; rw [a.formed]; exact (k.fine y m).1, fun j u => ((k.fine y m).2 j u).grows a.grows⟩
  · rw [a.formed, a.held]; exact k.fresh _ _ _ (a.fresh ▸ m)
  · rw [a.met, a.fresh]; exact k.old _ _ _ _ (a.formed ▸ e) j m fun w => u (a.gone w)
theorem mem_news : j ∈ news s l v S i κ ↔ j ∈ others S i ∧ j ∉ gone s ∧ ¬ s.Met l v j i (κ j) := by simp [news]
theorem mem_others : j ∈ others S i ↔ j ∈ S.erase i := Finset.mem_sort _
section
variable {held : Pads G}
theorem formedBy_lookup : (formedBy s l v S i κ held).formed.lookup (l', v', i') =
    if (l', v', i') = (l, v, i) then some (S, κ) else s.formed.lookup (l', v', i') := by
  simp only [formedBy, List.lookup_cons]; split_ifs with c
  · rw [c, BEq.rfl]
  · rw [beq_false_of_ne c]
theorem gave_formedBy : (formedBy s l v S i κ held).Gave l' v' i' ↔ (l', v', i') = (l, v, i) ∨ s.Gave l' v' i' := by
  unfold Mid.Gave; rw [formedBy_lookup]; split_ifs with c <;> simp [c]
theorem gave_of {y} (e : s.formed.lookup (l, v, i) = some y) : s.Gave l v i := by unfold Mid.Gave; rw [e]; rfl
theorem met_of (e : s.formed.lookup (l, v, i) = some (S, κ)) (j : Party G) : s.Met l v i j (κ j) := ⟨_, e, rfl⟩
theorem met_up (g : ¬ s.Gave l v i) (m : s.Met l' v' i' j o) : (formedBy s l v S i κ held).Met l' v' i' j o := by
  obtain ⟨x, e, u⟩ := m
  exact ⟨x, by rw [Option.mem_def, formedBy_lookup, if_neg fun c => g (by cases c; exact gave_of e)]; exact e, u⟩
theorem formed_new : (formedBy s l v S i κ held).formed.lookup (l, v, i) = some (S, κ) := by rw [formedBy_lookup, if_pos rfl]
/-- All who gave on a hash did so under one label and among one set. -/
theorem Kept.same (k : Kept s) {y y'} (h : s.formed.lookup (l, v, i) = some y) (h' : s.formed.lookup (l', v, i') = some y') :
    l' = l ∧ y'.1 = y.1 ∧ (i' = i → y'.2 = y.2) := (k.fine _ (lookup_mem h)).1 _ (lookup_mem h') rfl
theorem own_set (ag : Fine s l v S i κ) (g : s.Gave l v i) : s.formed.lookup (l, v, i) = some (S, κ) := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨-, a, b⟩ := ag.1 _ (lookup_mem e) rfl
  exact e.trans (congrArg some (Prod.ext a (b rfl)))
theorem Kept.formed (k : Kept s) (ag : Fine s l v S i κ) (new : ¬ s.Gave l v i)
    (hh : if news s l v S i κ = [] then held = [] else ∃ z, held = [((l, v, i), z)]) : Kept (formedBy s l v S i κ held) := by
  have up {a} (h : (s.held.lookup a).isSome) : ((held ++ s.held).lookup a).isSome := by
    obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 h; exact lookup_of_mem (List.mem_append_right _ (lookup_mem e))
  refine ⟨k.tidy, fun y m => ⟨fun z m' e => ?_, (List.mem_cons.1 m).elim (fun e => e ▸ ag.2) fun m => (k.fine y m).2⟩, fun w j a m => ?_,
    fun l' v' i' S' e j m u => ?_, fun l' v' i' h => ?_⟩
  · rcases List.mem_cons.1 m with rfl | m <;> rcases List.mem_cons.1 m' with rfl | m'
    · exact ⟨rfl, rfl, fun _ => rfl⟩
    · exact ag.1 z m' e
    · have := ag.1 y m e.symm
      exact ⟨this.1.symm, this.2.1.symm, fun c => (this.2.2 c.symm).symm⟩
    · exact (k.fine y m).1 z m' e
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨j', mj, e⟩ := List.mem_map.1 m
      cases e
      rw [if_neg (List.ne_nil_of_mem mj)] at hh
      obtain ⟨z, rfl⟩ := hh
      exact ⟨l, _, formed_new, (mem_news.1 mj).1, lookup_of_mem (.head _)⟩
    · obtain ⟨l', S', e, mj, h⟩ := k.fresh w j a m
      refine ⟨l', S', ?_, mj, up h⟩
      rw [formedBy_lookup, if_neg fun c => new (by cases c; exact gave_of e), e]
  · rw [formedBy_lookup] at e
    split_ifs at e with c
    · cases c; cases e
      by_cases g : s.Met l v j i (κ j)
      exacts [.inl (met_up new g), .inr (List.mem_append_left _ (List.mem_map.2 ⟨j, mem_news.2 ⟨m, u, g⟩, rfl⟩))]
    · exact (k.old _ _ _ _ e j m u).imp (met_up new) (List.mem_append_right _)
  · obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 h
    rcases List.mem_append.1 (lookup_mem e) with m | m
    · split_ifs at hh
      · subst hh; cases m
      · obtain ⟨z, rfl⟩ := hh; cases List.mem_singleton.1 m; exact gave_formedBy.2 (.inl rfl)
    · exact gave_formedBy.2 (.inr (k.held _ _ _ (lookup_of_mem m)))
end

/-! ## The host that refuses a close under a name that is not in use -/
def wary (W : Gear G) (b : Bool) : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)
  | .wish i (.old κ (.close l v S last m)), s => if i ∈ gone s ∨ ¬ Fine s l v S i κ then pure (([], [], []), s) else @Mid.close G W s (now s) b i κ l v S last m
  | x, s => mid W true true b x s
def isClose : Svc G → Bool := (· matches .wish _ (.old _ (.close ..)))
theorem wary_other {x : Svc G} (h : isClose x = false) (b : Bool) (s : Mid G) : wary W b x s = mid W true true b x s := by
  rcases x with z | x | x | z | j | j | ⟨i, x⟩
  iterate 6 rfl
  cases x with
  | old κ x => cases x <;> first | rfl | cases h
  | _ => rfl
theorem flat_other {x : Svc G} (h : flat x) : isClose x = false := by
  rcases x with z | x | x | z | j | j | ⟨i, x⟩
  iterate 6 rfl
  cases x with
  | old κ x => cases x <;> first | rfl | cases h
  | _ => rfl
/-- The verdict. -/
def won (b : Bool) (s : Mid G) : Bool := b && decide ((if true then s.Apart else s.Sound) ∧ (true → s.Clean))
def begin (G : Setup) : Low G (Mid G) := .draw (unif (Keys G)) fun K => .draw (unif (Party G → Dig)) fun x => .ret (start K x)
/-- The game with the host h. -/
def hosted (h : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (belowLaw G) (((), ·) <$> begin G) h fun b s => pure (won b s)
theorem hosted_eq (h : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)) (B : Caller (Svc.Ans (G := G))) : (hosted h).chance B =
    (lazy (belowLaw G) (.draw (unif (Keys G)) fun K => (Prog.draw (unif (Party G → Dig)) fun x => (B ()).serve h (start K x)) >>= fun r => pure (won r.1 r.2))
      (fun _ => none) true).toReal := by
  rw [hosted, chance_on]; rfl
theorem Sim.self {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {P : Z → Prop} {L : α → Prop} {p : Prog Z V α} (h : Obeys P L p) :
    ∀ T, Sim ν ν p T p T fun a T a' T' => a = a' ∧ T = T' ∧ L a := by
  induction p with
  | ret a => exact fun T => .pure ⟨rfl, rfl, h⟩
  | draw q k ih => exact fun T => .draw q fun b _ => ih b (h b) T
  | ask z k ih => exact fun T => Sim.ask (fun y => y) (PMF.map_id _) Option.map_id' fun y => ih y (h.2 y) _
theorem only_true {Z : Type} {V : Z → Type} (p : Prog Z V α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ⟨trivial, ih⟩
theorem mid_grows (b : Bool) (x : Svc G) (k : Tidy s.toChest) :
    Obeys (fun _ => True) (fun r => Grows s.toChest r.2.toChest ∧ Tidy r.2.toChest ∧ Enters r.2.toChest x) (mid W true true b x s) := by
  by_cases f : flat x
  · exact obeys_weak (flat_obeys f b k) (fun _ _ => trivial) fun _ u => ⟨u.1.grows, u.1.tidy, u.2⟩
  have me : Grows s.toChest s.toChest ∧ Tidy s.toChest ∧ True := ⟨.same rfl rfl rfl rfl, k, trivial⟩
  have any {γ} (p : Low G γ) : Obeys (fun _ => True) (fun _ => True) p := .any (only_true p) fun _ => trivial
  rcases not_flat f with ⟨x, rfl⟩ | ⟨i, κ, ⟨x, rfl⟩ | ⟨l, v, S, last, m, rfl⟩ | ⟨v, S, y, rfl⟩ | ⟨v, j, y, rfl⟩⟩
  · exact .map (.any (only_true _) fun _ => me)
  all_goals rw [mid_want _ _ _ _ rfl]; simp only [Mid.want]; split_ifs
  any_goals first | exact me | exact .map (.any (only_true _) fun _ => me)
  rw [close_eq]
  refine (any _).bind fun _ _ => (any _).bind fun _ _ => Obeys.bind (L := fun t => t.toChest = s.toChest) ?_ fun t e =>
    (any _).bind fun _ _ => (any _).bind fun _ _ => by show Grows _ t.toChest ∧ Tidy t.toChest ∧ True; rw [e]; exact me
  split_ifs
  exacts [rfl, .map (.any (only_true _) fun _ => rfl), rfl]
/-- The names in n are in use, or their holder has fallen. -/
def Using (s : Mid G) (n : List (Party G × Party G × Handle G)) : Prop := ∀ i j h, (i, j, h) ∈ n → i ∈ s.vault.fallen ∨ Entered s.toChest i j (some h)
theorem wary_serve (b : Bool) (h h' : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)) (hh : h = mid W true true b ∧ h' = wary W b ∨ h = wary W b ∧ h' = mid W true true b)
    (p : Served G Bool) : ∀ q n s T, Owned p q n → Tidy s.toChest → Using s n →
    Sim (belowLaw G) (belowLaw G) (p.serve h s) T (p.serve h' s) T fun a _ a' _ => a = a' := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ _ => .pure rfl
  | draw d k ih => exact fun q n s T w t u => .draw d fun c m => ih c q n s T (w c m) t u
  | ask x k ih =>
    intro q n s T w t u
    have e : wary W b x s = mid W true true b x s := by
      by_cases c : isClose x
      swap; · exact wary_other (eq_false_of_ne_true c) ..
      rcases not_flat (fun f => by rw [flat_other f] at c; cases c) with ⟨x, rfl⟩ | ⟨i, κ, ⟨x, rfl⟩ | ⟨l, v, S, last, m, rfl⟩ | ⟨v, S, y, rfl⟩ | ⟨v, j, y, rfl⟩⟩
      any_goals cases c
      rw [mid_want _ _ _ _ rfl]; simp only [wary, Mid.want, true_and]
      by_cases hi : i ∈ gone s
      · rw [if_pos (.inl hi), if_pos hi]; rfl
      rw [if_neg hi]
      exact if_congr ⟨fun a c => a.elim hi fun a => a ⟨c, fun j m h e => (u i j h (w.1 j m h e)).resolve_left (fun y => hi (mem_gone.2 y)) h rfl⟩,
        fun a => .inr fun c => a c.1⟩ rfl rfl
    have e' : h x s = mid W true true b x s ∧ h' x s = mid W true true b x s := by
      rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨rfl, e⟩, ⟨e, rfl⟩]
    show Sim _ _ (h x s >>= _) T (h' x s >>= _) T _
    rw [e'.1, e'.2]
    refine (Sim.self (mid_grows b x t) T).bind ?_
    rintro r T _ _ ⟨rfl, rfl, g, t', en⟩
    have u' : Using r.2 n := fun i j h m => (u i j h m).imp (g.fallen ·) (·.grows g)
    rcases x with z | x | x | z | j | j | ⟨i, x⟩
    iterate 6 exact ih _ q n _ T (w _) t' u'
    cases x with
    | old => exact ih _ q n _ T (w.2 _) t' u'
    | send => exact ih _ _ n _ T (w.2 _) t' u'
    | flow j o =>
      refine ih _ q _ _ T (w.2 _) t' fun i' j' h m => (List.mem_append.1 m).elim (fun m => ?_) (u' _ _ _)
      obtain ⟨h', m, e⟩ := List.mem_map.1 m
      cases e; cases Option.mem_toList.1 m; exact en
    | _ => exact ih _ q n _ T (w _) t' u'
theorem wary_le (b : Bool) {B : Caller (Svc.Ans (G := G))} (w : Owns B) :
    (staged W true true b true true).chance B ≤ (hosted (wary W b)).chance B ∧ (hosted (wary W b)).chance B ≤ (staged W true true b true true).chance B := by
  rw [show staged W true true b true true = hosted (mid W true true b) from rfl, hosted_eq, hosted_eq]
  exact ⟨lazy_of_sim _ fun K => .draw _ fun x _ => (wary_serve b _ _ (.inl ⟨rfl, rfl⟩) _ _ _ _ _ w (kept_start K x).tidy nofun).mono fun _ _ _ _ e => by rw [e],
    lazy_of_sim _ fun K => .draw _ fun x _ => (wary_serve b _ _ (.inr ⟨rfl, rfl⟩) _ _ _ _ _ w (kept_start K x).tidy nofun).mono fun _ _ _ _ e => by rw [e]⟩
end MoulinMajority.Adaptive.Sealed.Keys.Seal
